"""Compare captured FinTM2 runs with source fixtures.

Candidate TSV must contain id, status, output_bits, transitions. A row with a
status other than halted is reported as a failure. A missing row cannot pass.
"""
import argparse
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def read_table(path):
    with path.open(encoding="utf-8-sig", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    indexed = {row["id"]: row for row in rows}
    if len(rows) != len(indexed):
        raise ValueError(f"Duplicate fixture id in {path}")
    return indexed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--expected", type=Path, default=ROOT / "expected.tsv")
    args = parser.parse_args()
    reference = read_table(args.expected)
    results = read_table(args.candidate)
    passed = 0
    for fixture_id, expected in reference.items():
        run = results.get(fixture_id)
        if run is None:
            print(f"{fixture_id}\tMISSING")
            continue
        step_text = run.get("transitions", "")
        if run.get("status") != "halted" or not step_text.isdigit():
            print(f"{fixture_id}\tUNSUCCESSFUL\t{run}")
            continue
        if run.get("output_bits") != expected["expected_output_bits"]:
            print(f"{fixture_id}\tMISMATCH\t{run}")
            continue
        passed += 1
        print(f"{fixture_id}\tPASS\t{step_text}")
    extra = sorted(results.keys() - reference.keys())
    print(f"Matched {passed} of {len(reference)} fixture runs.")
    if extra:
        print(f"Unexpected ids: {', '.join(extra)}")
    return 0 if passed == len(reference) and not extra else 1


if __name__ == "__main__":
    raise SystemExit(main())
