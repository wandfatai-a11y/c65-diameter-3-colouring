"""Short-prefix differential replay on all published-variant selectors."""
import csv
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parent
rom = root / "common.rom"
with (root/"expected.tsv").open(encoding="utf-8-sig", newline="") as f:
    rows = list(csv.DictReader(f,delimiter="\t"))
selected = [(tag + row["input_bits"], row["id"]) for tag, row in zip(
    ("00","01","10"), (r for r in rows if r["category"]=="empty"))]
selected.extend([("11","invalid-selector"),("001","missing-pair-operands")])
fields = ["halted","transitions","output_bits","fault_bits","pc","clean"]
for bits, name in selected:
    results = [json.loads(subprocess.check_output(["node", str(root/script), str(rom), bits,
        "100000000"], text=True)) for script in ("replay_rom.cjs","replay_grouped.cjs")]
    assert all(results[0][k]==results[1][k] for k in fields), (name,results)
    print(json.dumps({"case":name, **{k:results[0][k] for k in fields}}),flush=True)
