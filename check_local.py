from pathlib import Path
import tempfile, subprocess, os, sys, json, re
os.chdir(Path(__file__).parent)
def main():
    conf=json.loads(Path('comparator.json').read_text())
    lean=os.environ.get('LEAN','lean')
    c=Path('Challenge.lean').read_text(encoding='utf8')
    s=Path('Solution.lean').read_text(encoding='utf8')
    assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b',s)
    assert c.count('sorry')==5 and len(c.splitlines())<=1000
    assert conf['theorem_names']==['Separation.exactSeparation', 'Separation.liftedPartition', 'Separation.rationalBand', 'Separation.primalBridge', 'Separation.primalPartition']
    assert all(x.startswith('module\n') for x in [c,s])
    with tempfile.TemporaryDirectory() as tmp:
        def check(file,*args):
            p=subprocess.run([lean,'-j2',*args,file],capture_output=True,encoding='utf8')
            if p.returncode: raise RuntimeError(p.stdout+p.stderr)
            return p.stdout
        check('Challenge.lean')
        check('Solution.lean','-o',str(Path(tmp)/'Solution.olean'))
        proof=c.replace('module\n','import Solution\n').replace('public import','import').replace('@[expose] public section','section')
        proof=proof.replace('namespace Separation','namespace Verification').replace('end Separation','end Verification')
        proof=proof.replace('sorry','exact Separation.exactSeparation R a hr ha total',1)
        proof=proof.replace('sorry','exact Separation.liftedPartition items B R positive bp total hr pos tiny',1)
        proof=proof.replace('sorry','exact Separation.rationalBand B bp',1)
        proof=proof.replace('sorry','exact Separation.primalBridge R a t x total ha hx',1)
        proof=proof.replace('sorry','exact Separation.primalPartition items B positive bp total',1)
        for t in conf['theorem_names']: proof+='\n#print axioms '+t+'\n'
        src=Path(tmp)/'Check.lean'
        src.write_text(proof,encoding='utf8')
        os.environ['LEAN_PATH']=tmp+os.pathsep+os.environ.get('LEAN_PATH','')
        out=check(str(src))
        assert out.count('depends on axioms')==5 and 'sorryAx' not in out
        for line in out.splitlines():
            if 'depends on axioms' in line:
                assert set(line.split('[')[1].split(']')[0].split(', '))==set(conf['permitted_axioms'])
                print(line)
        print('PASS local Lean statement replay. This does not run Comparator.')
if __name__=='__main__':
    if not __debug__: raise RuntimeError("Enable assertions")
    main()
