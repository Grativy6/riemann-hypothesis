"""Rebuild the imports, then check the three research modules in a fresh directory."""

from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import sys

here = Path(__file__).resolve().parent
names = ['PowerTransport','QuadraticTwist','QuadraticExample']

def run_inside(tmp):
    env = dict(os.environ)
    env['LEAN_PATH'] = str(tmp) + os.pathsep + env.get('LEAN_PATH','')
    for name in names:
        subprocess.run(['lean','-R',str(here),'-o',str(tmp/(name+'.olean')),str(here/(name+'.lean'))],
                       cwd=here,env=env,check=True)
    audit = tmp/'Assumptions.lean'
    targets = ['New.Selmer.PowerTransport.exists_prime_part_lift',
               'New.Selmer.TwistPolynomials.sum_ellVal_twist_pow_tameGenerator_eq',
               'New.Selmer.TwistPolynomials.isSmallTwist_twist_of_total',
               'New.Selmer.TwistPolynomials.not_isSmallTwist_zero',
               'New.Selmer.PowerTransport.Seven.exists_quadratic_zero_cost']
    audit.write_text('import PowerTransport\nimport QuadraticExample\n' +
                     ''.join('#print axioms '+n+'\n' for n in targets),'utf8')
    out = subprocess.check_output(['lean',str(audit)],cwd=tmp,env=env,text=True)
    for target in targets:
        assert target in out, target
    if 'sorryAx' in out:
        raise RuntimeError(out)
    print(out,end='')
    subprocess.run([sys.executable,str(here/'integer_board.py')],check=True)

def main():
    if len(sys.argv)==3 and sys.argv[1]=='--inside':
        run_inside(Path(sys.argv[2]))
        return
    if len(sys.argv)!=2:
        sys.exit('Usage: python3 replay.py /path/to/the/community/repository')
    repo = Path(sys.argv[1]).resolve()
    subprocess.run(['lake','build','New.Congruences.Selmer.GeneralTheorem',
                    'New.Congruences.Selmer.AuxiliaryPrimes','Lib.General.NumberTheory.ImaginaryQuadraticField'],
                   cwd=repo,check=True)
    with TemporaryDirectory() as tmp:
        subprocess.run(['lake','env',sys.executable,str(Path(__file__).resolve()),'--inside',tmp],
                       cwd=repo,check=True)

if __name__=='__main__':
    main()
