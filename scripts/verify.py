"""Reproduce C65 with an existing pinned Lean installation; no installations."""
from pathlib import Path
import argparse,datetime,hashlib,json,os,re,shutil,subprocess,sys,time
from verify_integrity import verify

ROOT=Path(__file__).resolve().parents[1]
parser=argparse.ArgumentParser()
parser.add_argument('--bin',type=Path,help='Existing Lean/Lake binary directory')
parser.add_argument('--packages',type=Path,help='Existing official pinned package checkout/cache directory')
parser.add_argument('--require-clean',action='store_true',help='Require no own .lake/build cache at invocation')
args=parser.parse_args()
integrity=verify();assert integrity['verification_passed'],integrity
own_empty=not (ROOT/'.lake/build').exists()
assert own_empty or not args.require_clean,'Own build cache exists; use a fresh extraction for a clean run.'
env=os.environ.copy()
if args.bin:env['PATH']=str(args.bin.resolve())+os.pathsep+env.get('PATH','')
if args.packages:
    source=args.packages.resolve();target=ROOT/'.lake/packages'
    assert source.is_dir(),'Pinned package directory missing'
    if not target.exists():
        target.parent.mkdir(exist_ok=True)
        def link_or_copy(a,b):
            try:os.link(a,b)
            except OSError:shutil.copy2(a,b)
            return b
        prefix='\\\\?\\' if os.name=='nt' else ''
        shutil.copytree(prefix+str(source),prefix+str(target),copy_function=link_or_copy)

stamp=datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')
logs=ROOT/'verification/generated'/stamp;logs.mkdir(parents=True)
records={}
def run(label,cmd):
    executable=(args.bin/(cmd[0]+('.exe' if os.name=='nt' else ''))) if args.bin else cmd[0]
    actual=[str(executable)]+cmd[1:]
    start=time.perf_counter()
    p=subprocess.run(actual,cwd=ROOT,env=env,capture_output=True,text=True,encoding='utf-8',errors='replace')
    record={'command':cmd,'cwd':'.','exit_code':p.returncode,'stdout':p.stdout,'stderr':p.stderr,'seconds':time.perf_counter()-start}
    (logs/(label+'.json')).write_text(json.dumps(record,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    records[label]=record;print(label,p.returncode,flush=True)
    assert p.returncode==0,'Command failed; inspect generated full output: '+label
    return p.stdout

version=run('lean_version',['lean','--version']);assert 'version 4.19.0' in version
run('lake_version',['lake','--version'])
lock=json.loads((ROOT/'lake-manifest.json').read_text(encoding='utf-8'))
dependency_checks=[]
for entry in lock['packages']:
    p=subprocess.run(['git','-C',str(ROOT/'.lake/packages'/entry['name']),'rev-parse','HEAD'],capture_output=True,text=True)
    check={'package':entry['name'],'expected':entry['rev'],'actual':p.stdout.strip(),'match':p.returncode==0 and p.stdout.strip()==entry['rev']}
    dependency_checks.append(check)
assert len(dependency_checks)==9 and all(x['match'] for x in dependency_checks),dependency_checks
source_manifest=json.loads((ROOT/'verification/SOURCE_MANIFEST.json').read_text(encoding='utf-8'))
for source in source_manifest['sources']:
    p=ROOT/source['file'];assert hashlib.sha256(p.read_bytes()).hexdigest()==source['sha256'],source['file']
    text=p.read_text(encoding='utf-8')
    forbidden=re.findall(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|native_decide|implemented_by|extern)\b|skipKernelTC|#eval!',text)
    assert not forbidden,(source['file'],forbidden)
# Sequential prebuilds avoid repeating historically failed concurrent OS processes.
for label,module in [('heap','HeapControlMachine14'),('input','InputInitialization15'),('capacity','CapacityAssignment15'),('b3','C65OrdinaryB3Dest20')]:
    run('prebuild_'+label,['lake','build','SmallDiameterColoring.'+module])
for label,target in [('main_build','C65TimeBound20'),
                     ('gain_build','C65GainTimeBound21'),
                     ('identity_build','C65IdentityTimeBound22')]:
    run(label,['lake','build','SmallDiameterColoring.'+target])
run('main_statement',['lake','env','lean','-s','65536','-j','1','ReleaseStatements.lean'])
output=run('individual_axioms',['lake','env','lean','-s','65536','-j','1','ReleaseAxioms.lean'])
found={}
for m in re.finditer(r"'([^']+)' does not depend on any axioms",output):found[m[1]]=[]
for m in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",output):found[m[1]]=[a.strip() for a in m[2].split(',') if a.strip()]
expected=json.loads((ROOT/'verification/EXPECTED_AXIOMS.json').read_text(encoding='utf-8'))
assert set(found)==set(expected),'Axiom query coverage differs from exact source name set'
allowed={'propext','Classical.choice','Quot.sound'}
for name in ['SmallDiameterColoring.D3C65.c65_time_bound','SmallDiameterColoring.D3C65.Gain.c65g_time_bound','SmallDiameterColoring.D3C65.c65_identity_time_bound22']:
    assert name in found,'Main theorem missing from the axiom audit: '+name
assert all(set(found[name])==set(expected[name]) and set(found[name])<=allowed for name in expected)
summary={'verification_passed':True,'own_cache_absent_at_start':own_empty,'official_dependency_cache_reused':True,'platform':sys.platform,'commands':{k:v['exit_code'] for k,v in records.items()},'dependency_checks':dependency_checks,'source_modules':len(source_manifest['sources']),'public_theorems':len(found),'axiom_coverage_exact':True,'main_axioms':{name:found[name] for name in ['SmallDiameterColoring.D3C65.c65_time_bound','SmallDiameterColoring.D3C65.Gain.c65g_time_bound','SmallDiameterColoring.D3C65.c65_identity_time_bound22']},'model':'Declared tariffed RAM; no native compiler or complete binary-machine certification'}
(logs/'summary.json').write_text(json.dumps(summary,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
print(json.dumps(summary,ensure_ascii=False,indent=2))
