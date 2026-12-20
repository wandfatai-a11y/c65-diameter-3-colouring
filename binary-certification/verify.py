"""Build the published binary extension using the repository's pinned Lean project."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import argparse
import json
import os
import re
import subprocess
import sys
import time

extension = Path(__file__).resolve().parent
root = extension.parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--cache", type=Path, required=True)
parser.add_argument("--logs", type=Path, required=True)
parser.add_argument("--integrity-only", action="store_true")
parser.add_argument("--build-public", action="store_true")
parser.add_argument("--tests", action="store_true")
args = parser.parse_args()

def hashes(file, directory):
    entries = {}
    for line in file.read_text(encoding="utf-8").splitlines():
        digest, path = line.split(maxsplit=1)
        candidate = directory / path
        assert directory in candidate.resolve().parents and path not in entries, path
        assert sha256(candidate.read_bytes()).hexdigest() == digest, path
        entries[path] = digest
    return entries

manifest = hashes(extension/"MANIFESTO.sha256", extension)
prov = json.loads((extension/"SOURCE_PROVENANCE.json").read_text(encoding="utf-8"))
expected_by_round = {"round23":27,"round24":17,"round25":12,"round26":12}
assert Counter(row["path"].split("/")[0] for row in prov["modules"]) == expected_by_round
assert all(manifest[r["path"]]==r["sha256"] for r in prov["modules"])
subprocess.run([sys.executable,str(root/"scripts/verify_integrity.py")],check=True,cwd=root)
if args.integrity_only:
    raise SystemExit(0)

cache = args.cache.resolve()
logs = args.logs.resolve()
assert cache != root and root not in cache.parents, "Keep build outputs outside the checkout."
assert logs != root and root not in logs.parents, "Keep logs outside the checkout."
cache.mkdir(parents=True)
logs.mkdir(parents=True)
env = os.environ | {"LEAN_PATH":str(cache)}
records = []

def run(name, *command):
    dest = logs/(name+".log")
    start = time.monotonic()
    with dest.open("w",encoding="utf-8") as output:
        output.write(json.dumps(command)+"\n")
        output.flush()
        result = subprocess.run(command,cwd=root,env=env,stdout=output,stderr=subprocess.STDOUT)
        elapsed = round(time.monotonic()-start,3)
        output.write(f"\nEXIT {result.returncode} SECONDS {elapsed}\n")
    print(name,result.returncode,elapsed,flush=True)
    records.append({"name":name,"exit":result.returncode,"seconds":elapsed})
    (logs/"commands.json").write_text(json.dumps(records,indent=2)+"\n",encoding="utf-8")
    result.check_returncode()
    return dest.read_text(encoding="utf-8",errors="replace")

assert "version 4.19.0" in run("lean-version","lean","--version")
run("lake-version","lake","--version")
lake_manifest = json.loads((root/"lake-manifest.json").read_text(encoding="utf-8"))
for pkg in lake_manifest["packages"]:
    got = run("dependency-"+pkg["name"],"git","-C",str(root/".lake/packages"/pkg["name"]),"rev-parse","HEAD")
    assert pkg["rev"] in got

files = {Path(r["path"]).stem:extension/r["path"] for r in prov["modules"]}
assert len(files)==68
def imports(source):
    return re.findall(r"^import\s+(\S+)",source.read_text(encoding="utf-8-sig"),re.M)

public = sorted({name for f in files.values() for name in imports(f) if name.startswith("SmallDiameterColoring.")})
if args.build_public:
    run("public-import-closure","lake","build",*public)

allowed = {"Classical.choice","Quot.sound","propext"}
audited = {}
done = set()
def check(name, visiting=()):
    if name in done:
        return
    assert name not in visiting, visiting
    f = files[name]
    for dep in imports(f):
        if dep in files:
            check(dep,(*visiting,name))
        elif dep.startswith("Round"):
            raise RuntimeError(f"{name} imports missing {dep}")
    output = run(name,"lake","env","lean","-s","65536","-j","1",
        "--root="+str(f.parent),"-o",str(cache/(name+".olean")),str(f))
    for key, raw in re.findall(r"'([^\r\n]+?)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",output):
        deps = {piece.strip() for piece in raw.split(",") if piece.strip()}
        assert deps <= allowed, (key,deps)
        audited[key] = sorted(deps)
    done.add(name)

for module in sorted(files):
    check(module)
for audit in ("Round23Axioms","Round24Audit","Round25Audit","Round26Audit"):
    assert any(x["name"]==audit and x["exit"]==0 for x in records)
assert len(audited)>270
(logs/"axioms.json").write_text(json.dumps(dict(sorted(audited.items())),indent=2)+"\n",encoding="utf-8")

if args.tests:
    test = extension/"round26/tests"
    run("test-emitter","lake","env","lean","-s","65536","-j","1","--run",
        str(extension/"round26/lean/Round26OutputTests.lean"))
    run("test-nested","lake","env","lean","-s","65536","-j","1","--run",str(test/"NestedController.lean"))
    run("fixture-reference","lake","env","lean","-s","65536","-j","1",str(test/"GenerateQuickFixtures.lean"))
    run("fixture-reference-additional","lake","env","lean","-s","65536","-j","1","--run",
        str(test/"AdditionalFixtures.lean"),str(logs/"expected-additional.tsv"))
    run("compile-rom-exporter","lake","env","lean","-s","65536","-j","1",
        "--root="+str(test),"-o",str(cache/"RunController.olean"),str(test/"RunController.lean"))
    rom = logs/"common.rom"
    run("export-rom","lake","env","lean","-s","131072","-j","1","--run",
        str(test/"ControllerCLI.lean"),"rom","common",str(rom))
    run("verify-tested-outputs",sys.executable,str(extension/"check_tests.py"),str(logs),str(rom))
print(f"{len(done)} modules, {len(audited)} distinct theorem axiom reports",flush=True)

