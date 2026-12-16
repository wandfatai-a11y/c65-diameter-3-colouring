"""Read-only verification of the frozen publication candidate."""
from pathlib import Path
import hashlib,json,sys,os

ROOT=Path(__file__).resolve().parents[1]
IGNORED={'.lake','.git','__pycache__'}
def included_files():
    found=set()
    for directory,dirs,names in os.walk(ROOT):
        dirs[:]=[d for d in dirs if d not in IGNORED]
        for name in names:
            rel=(Path(directory)/name).relative_to(ROOT).as_posix()
            if not rel.startswith('verification/generated/') and rel!='SHA256SUMS.txt':found.add(rel)
    return found

def verify():
    expected={}
    for line in (ROOT/'SHA256SUMS.txt').read_text(encoding='utf-8').splitlines():
        digest,name=line.split(maxsplit=1)
        assert name not in expected,'Duplicate manifest path: '+name
        target=(ROOT/name).resolve()
        assert ROOT in target.parents,'Manifest path escapes package: '+name
        expected[name]=digest
    actual=included_files()
    bad=[name for name,digest in expected.items() if not (ROOT/name).is_file() or hashlib.sha256((ROOT/name).read_bytes()).hexdigest()!=digest]
    result={'verification_passed':not bad and actual==set(expected),'manifest_entries':len(expected),'bad_hashes':bad,'extra':sorted(actual-set(expected)),'missing':sorted(set(expected)-actual)}
    return result

if __name__=='__main__':
    result=verify();print(json.dumps(result,indent=2));sys.exit(0 if result['verification_passed'] else 1)
