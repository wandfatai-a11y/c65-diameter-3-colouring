"""Run the same tagged controller ROM for each source fixture."""
import argparse
import csv
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
TAGS = {"ordinary": "00", "gain": "01", "identity": "10"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--fuel", type=int, default=10_000_000)
    parser.add_argument("--timeout", type=int, default=45)
    parser.add_argument("--prefix", default="")
    parser.add_argument("--grouped", action="store_true")
    args = parser.parse_args()
    print("ROM_SHA256", sha256(args.rom.read_bytes()).hexdigest(), flush=True)
    print("FUEL", args.fuel, "TIMEOUT_SECONDS_PER_CASE", args.timeout, flush=True)
    runner = "replay_grouped.cjs" if args.grouped else "replay_rom.cjs"
    print("RUNNER", runner, flush=True)
    with (ROOT/"expected.tsv").open(encoding="utf-8-sig", newline="") as f:
        cases = list(csv.DictReader(f, delimiter="\t"))
    cases = [case for case in cases if case["id"].startswith(args.prefix)]
    if not cases:
        raise ValueError("no selected fixtures")
    with args.output.open("w", encoding="utf-8", newline="") as f:
        cols = ["id", "status", "output_bits", "transitions", "seconds", "diagnostics"]
        writer = csv.DictWriter(f, fieldnames=cols, delimiter="\t")
        writer.writeheader()
        for case in cases:
            start = time.perf_counter()
            word = TAGS[case["program"]] + case["input_bits"]
            job = ["node", str(ROOT/runner), str(args.rom), word, str(args.fuel)]
            try:
                run = subprocess.run(job, text=True, capture_output=True, timeout=args.timeout)
                if run.returncode:
                    status, result = "process_error", {"stderr": run.stderr, "exit": run.returncode}
                else:
                    result = json.loads(run.stdout)
                    status = ("fault" if result["fault_bits"] else
                              "fuel" if not result["halted"] else
                              "dirty_halt" if not result.get("clean", False) else "halted")
            except subprocess.TimeoutExpired:
                status, result = "host_timeout", {}
            seconds = round(time.perf_counter() - start, 3)
            writer.writerow({"id": case["id"], "status": status,
                             "output_bits": result.get("output_bits", ""),
                             "transitions": result.get("transitions", ""),
                             "seconds": seconds, "diagnostics": json.dumps(result)})
            f.flush()
            print(case["id"], status, result.get("transitions"), seconds, flush=True)


if __name__ == "__main__":
    sys.exit(main())

