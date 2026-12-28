#!/usr/bin/env python3
"""Clean Lean build, catalogue of theorem types and axiom sets, and kernel replay."""
from pathlib import Path
import argparse, os, re, shutil, subprocess, tempfile
if not __debug__:
    raise SystemExit('Run with Python assertions enabled.')
root=Path(__file__).resolve().parent
args=argparse.ArgumentParser()
args.add_argument('--fresh', action='store_true', help='also reconstruct the entire PlanarTopTwo dependency closure in a fresh kernel')
cfg=args.parse_args()
work=Path(tempfile.mkdtemp(prefix='build-',dir=root))
src=root/'proof'
oleans=work/'olean'
oleans.mkdir()
env=os.environ.copy()
env['LEAN_PATH']=str(oleans)
env['LEAN_NUM_THREADS']='2'
lean=shutil.which('lean')
checker=shutil.which('leanchecker')
if not lean or not checker: raise SystemExit('Place the Lean 4.37.1 bin directory on PATH.')
def run(cmd,cwd=src):
    cp=subprocess.run(cmd,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if cp.returncode:
        print(cp.stdout,flush=True)
        raise SystemExit('failed: '+' '.join(map(str,cmd)))
    return cp.stdout
version=run([lean,'--version'])
if 'version 4.37.1,' not in version or '6be762c4573d467cf3159beda61a8e74cc269a36' not in version: raise SystemExit('Expected Lean 4.37.1')
print('Directory for this replay:',work)
print(version,end='')
mods='Finite Core Incidence Localization SingleCross MatchBound Balance Rows Tour Pins Census Gate TopTwo Quantitative ShortMinor Sparse FiveMinor Raw Forests Threshold HostCycle Host Stability Construction Main Orientation RemovePair LowPair Rare Atoms Extract Loss Transfer Score Segment CutRing Chains Growth Reversal DiscretePath Thin IntegerExtremum Tolerance Almost NextStep Traces HeavyPath HeavyRing Deficit Weighted SparseStability Branches Clusters Volume Density TriangleModels ForkModels Prune Peel SmallCore Fan PlanarTopTwo'.split()
assert set(p.stem for p in src.glob('*.lean'))==set(mods)
names=[]
inventory=['module\tline\tdeclaration']
for mod in mods:
    code=(src/(mod+'.lean')).read_text()
    if re.search(r'\b(sorry|admit|unsafe|native_decide|sorryAx)\b|^\s*axiom\b',code,re.M):
        raise SystemExit('manual review required in '+mod)
    scopes=[]
    for n,line in enumerate(code.splitlines(),1):
        if line.startswith('namespace '): scopes.append(line.split()[1])
        if line.startswith('noncomputable section'): scopes.append('')
        if line=='end' or line.startswith('end '): scopes.pop()
        match=re.match(r'^(?:@\[[^]]*\]\s+)?theorem\s+(\S+)',line)
        if match:
            name='.'.join([x for x in scopes if x]+[match.group(1)])
            names.append(name)
            inventory.append(f'{mod}\t{n}\t{name}')
    assert not scopes
    print('Compiling',mod,flush=True)
    report=run([lean,'-DwarningAsError=true','-o',oleans/(mod+'.olean'),mod+'.lean'])
    if 'warning:' in report or 'sorryAx' in report: raise SystemExit(report)
    if report: print(report,end='',flush=True)
assert len(names)==len(set(names))==471
assert names[-1]=='Even.planarTopTwo'
(work/'theorems.tsv').write_text('\n'.join(inventory)+'\n')
audit=work/'Audit.lean'
audit.write_text('import PlanarTopTwo\nexample : ∀ k : Nat, 3 ≤ k → ∃ N : Nat, ∀ n : Nat, N ≤ n → ∃ p : Even.Profile, Even.TopTwo Even.Host.planar k n p := Even.planarTopTwo\n'+''.join('#check '+x+'\n#print axioms '+x+'\n' for x in names))
report=run([lean,'Audit.lean'],work)
(work/'declarations.txt').write_text(report)
axlines=[q for q in report.splitlines() if ('depends on axioms:' in q or 'does not depend on any axioms' in q)]
(work/'axioms.txt').write_text('\n'.join(axlines)+'\n')
assert len(axlines)==len(names),(len(axlines),len(names))
for name,line in zip(names,axlines):
    assert line.startswith(f"'{name}' "),line
    if 'depends on axioms:' in line:
        axioms=set(a.strip() for a in line.split('[')[-1].rstrip(']').split(','))
        assert axioms<={'propext','Classical.choice','Quot.sound'},line
print(axlines[-1])
print(len(names),'named theorems. All axiom lists within propext, Classical.choice and Quot.sound.')
for i in range(0,len(mods),4):
    group=mods[i:i+4]
    log=run([checker,'-v',*group])
    for name in group:
        if 'replaying '+name not in log: raise SystemExit(log)
    print(log,end='',flush=True)
if cfg.fresh:
    print('Reconstructing the PlanarTopTwo closure from the empty environment.',flush=True)
    print(run([checker,'-v','--fresh','PlanarTopTwo']),end='',flush=True)
print('All requested checks passed.')
