"""From a fresh checkout: python3 -IB verify.py /absolute/path/to/new/logs"""
import sys, os, re, subprocess as sp, hashlib, json
from pathlib import Path
os.environ['LEAN_NUM_THREADS']='1'
out=Path(sys.argv[1]).resolve()
out.mkdir()
os.chdir(Path(__file__).resolve().parent/'lean')
assert not Path('.lake').exists(), 'Use a fresh checkout'
assert json.loads(Path('lake-manifest.json').read_bytes())['packages']==[]
src=sorted(Path('Rake').glob('*.lean'))+[Path(x+'.lean') for x in ['Rake','Contract','Audit']]
mods={'.'.join(p.with_suffix('').parts):p for p in src}
def digests():
    return {'lean/'+str(f):hashlib.sha256(f.read_bytes()).hexdigest() for f in
            src+list(map(Path,['lean-toolchain','lakefile.toml','lake-manifest.json']))}
pins=digests()
lib=Path('.lake/build/lib/lean')
(lib/'Rake').mkdir(parents=True)
os.environ['LEAN_PATH']=str(lib.resolve())
def execute(log,*args):
    print('$',' '.join(map(str,args)),file=log,flush=True)
    run=sp.run(
        args,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    print(run.stdout,end='',file=log)
    print('exit',run.returncode,file=log,flush=True)
    run.check_returncode()
    return run.stdout
seen=[]
with (out/'build.log').open('x') as build:
    execute(build,'lean','--version')
    execute(build,'lake','--version')
    def visit(m):
        if m in seen or m=='Std':return
        f=mods[m]
        for dep in re.findall(r'^import (\S+)',f.read_text(),re.M):visit(dep)
        data=execute(build,'lean','-j1','-DwarningAsError=true','-o',str(lib/f.with_suffix('.olean')),str(f))
        if m=='Audit':
            wanted=re.findall(r'^#print axioms (\S+)',f.read_text(),re.M)
            checks=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",data,re.M)
            assert [x for x,_ in checks]==wanted and len(wanted)==len(set(wanted))
            for name,x in checks:
                assert set(y.strip() for y in x.split(',') if y.strip()) <= {'propext','Classical.choice','Quot.sound'},name
            print('checked declarations',len(checks),file=build)
        seen.append(m)
    visit('Audit')
    assert set(seen)==set(mods)
with (out/'kernel.log').open('x') as kernel:
    for m in seen:
        data=execute(kernel,'leanchecker','--verbose',m)
        assert 'replaying '+m in data.splitlines(),m
assert pins==digests()
(out/'result.json').write_text(json.dumps({'inputs':pins,'modules':seen,'exit_code':0},indent=2)+'\n')
print('Verified',len(seen),'modules')
