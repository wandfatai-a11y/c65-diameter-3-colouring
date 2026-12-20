"""Verify archived fixture evidence and replay bounded cross-platform smoke cases."""
import csv
from hashlib import sha256
import io
import json
from pathlib import Path
import subprocess
import sys
import time

here = Path(__file__).resolve().parent
tests = here/"round26/tests"
logs, rom = map(Path,sys.argv[1:])
provenance = json.loads((here/"SOURCE_PROVENANCE.json").read_text(encoding="utf-8"))
rom_raw = rom.read_bytes()
assert sha256(rom_raw.replace(b"\r\n",b"\n")).hexdigest()==provenance["archived_rom"]["sha256"]

def rows(text):
    return list(csv.DictReader(io.StringIO(text), delimiter="\t"))

expected = rows((tests/"expected.tsv").read_text(encoding="utf-8-sig"))
additional = rows((tests/"expected_additional.tsv").read_text(encoding="utf-8-sig"))
fixture_output = (logs/"fixture-reference.log").read_text(encoding="utf-8")
fixture_lines = fixture_output.splitlines()
fixture_header = "id\tprogram\tinput_bits\texpected_output_bits\tcategory\tvertices"
assert fixture_lines.count(fixture_header)==1
header_at = fixture_lines.index(fixture_header)
assert rows("\n".join(fixture_lines[header_at:header_at+len(expected)+1]))==expected
assert rows((logs/"expected-additional.tsv").read_text(encoding="utf-8-sig"))==additional
fixtures = {row["id"]:row for row in expected+additional}

published = [row for filename in ("grouped_final.json","grouped_additional.json") for row in
    json.loads((tests/filename).read_text(encoding="utf-8"))["results"]]
assert len(published)==len({r["id"] for r in published})==len(fixtures)==21
matched = [row for row in published if row["outcome"]=="match"]
assert len(matched)==8 and all(row["outcome"] in {"match","fuel","timeout"} for row in published)
assert all(row["clean"] and row["output_bits"]==fixtures[row["id"]]["expected_output_bits"]
           and row["finite_tm2_steps"]==row["transitions"]+1 for row in matched)

tags = {"ordinary":"00","gain":"01","identity":"10"}
for row in matched:
    case = fixtures[row["id"]]
    start = time.monotonic()
    command = ["node",str(tests/"replay_grouped.cjs"),str(rom),
        tags[case["program"]]+case["input_bits"],str(row["finite_tm2_steps"]+1)]
    result = json.loads(subprocess.check_output(command,text=True,timeout=180))
    assert result["halted"] and result["clean"] and not result["fault_bits"], result
    assert result["output_bits"]==row["output_bits"] and result["transitions"]==row["transitions"],result
    print(case["id"],row["finite_tm2_steps"],row["output_bits"],round(time.monotonic()-start,3),flush=True)

