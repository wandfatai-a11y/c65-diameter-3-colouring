"""Reproduce the twelve test cases with the cycle-checked test replayer."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import time

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("rom", type=Path)
parser.add_argument("out", type=Path)
parser.add_argument("--fuel", type=int, default=500_000_000_000)
parser.add_argument("--timeout", type=int, default=120)
parser.add_argument("--workers", type=int, default=3)
parser.add_argument("--fixtures", type=Path, default=here / "expected.tsv")
args = parser.parse_args()
tags = {"ordinary": "00", "gain": "01", "identity": "10"}
print("ROM SHA-256", sha256(args.rom.read_bytes()).hexdigest(), flush=True)
with args.fixtures.open(encoding="utf-8-sig", newline="") as f:
    cases = list(csv.DictReader(f, delimiter="\t"))

def run(case):
    started = time.perf_counter()
    cmd = ["node", str(here / "replay_grouped.cjs"), str(args.rom),
           tags[case["program"]] + case["input_bits"], str(args.fuel)]
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=args.timeout)
    except subprocess.TimeoutExpired:
        result = {"outcome": "timeout"}
    else:
        if proc.returncode:
            result = {"outcome": "process_error", "output": proc.stderr, "exit": proc.returncode}
        else:
            result = json.loads(proc.stdout)
            if not result["halted"]:
                result["outcome"] = "fuel"
            elif result["output_bits"] == case["expected_output_bits"] and result["clean"]:
                result["outcome"] = "match"
                result["finite_tm2_steps"] = result["transitions"] + 1
            else:
                result["outcome"] = "mismatch"
    result["seconds"] = round(time.perf_counter() - started, 3)
    result["id"] = case["id"]
    print(json.dumps(result), flush=True)
    return result

with ThreadPoolExecutor(max_workers=args.workers) as pool:
    results = list(pool.map(run, cases))
args.out.write_text(json.dumps({"fuel": args.fuel, "timeout": args.timeout,
    "results": results}, indent=2) + "\n", encoding="utf-8")
raise SystemExit(any(row["outcome"] != "match" for row in results))

