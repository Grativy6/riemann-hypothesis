"""Replay this branch's mathematical examples against a built community checkout."""

from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MODULES = [
    'SupportFacts', 'TestSystem', 'PlacePair', 'OrderCosts', 'ExactLocalCost',
    'WitnessData', 'Measurement', 'LevelWindow', 'MatchedWitness', 'AllPowers',
    'MarkedPowers', 'ConcreteComparison',
]
THEOREMS = [
    'New.IsFromU1.notMem_of_ramified',
    'New.Selmer.exists_anticyclotomic_twist',
    'New.Selmer.SupportAudit.finite_budget_iff',
    'New.Selmer.SupportAudit.trivial_smallTwist_of_isEmpty',
    'New.Selmer.SupportAudit.Seventeen.Experiment.measured',
    'New.Selmer.SupportAudit.Seventeen.Experiment.mixed_power_iff',
    'New.Selmer.SupportAudit.Seventeen.Experiment.square_hits_at_nine',
    'New.Selmer.SupportAudit.Seventeen.window_at_every_level',
    'New.Selmer.SupportAudit.Seventeen.Experiment.window_iff',
    'New.Selmer.SupportAudit.Seventeen.Concrete.two_characters_one_test',
    'New.Selmer.SupportAudit.Seventeen.Concrete.sharp_for_each_level',
]

def compile_examples(tmp):
    env = dict(os.environ)
    env['LEAN_PATH'] = str(tmp) + os.pathsep + env.get('LEAN_PATH', '')
    for name in MODULES:
        subprocess.run(['lean', '-R', str(HERE), '-o', str(tmp/(name+'.olean')), str(HERE/(name+'.lean'))],
                       cwd=HERE, env=env, check=True)
    audit = tmp/'Assumptions.lean'
    audit.write_text('import MarkedPowers\nimport ConcreteComparison\n'
                     + ''.join('#print axioms '+name+'\n' for name in THEOREMS), encoding='utf8')
    output = subprocess.check_output(['lean', str(audit)], cwd=tmp, env=env, text=True)
    if any(name not in output for name in THEOREMS) or 'sorryAx' in output:
        raise RuntimeError(output)
    print(output, end='', flush=True)
    subprocess.run([sys.executable, str(HERE/'board.py')], check=True)

def main():
    if len(sys.argv)==3 and sys.argv[1]=='--inside':
        compile_examples(Path(sys.argv[2]))
        return
    if len(sys.argv)!=2:
        sys.exit('Usage: python3 replay.py /path/to/checkout-containing-PR-9980')
    root = Path(sys.argv[1]).resolve()
    subprocess.run(['lake', 'build', 'New.Congruences.Selmer.TwistingTheorem',
                    'New.Congruences.Selmer.AuxiliaryPrimes', 'Lib.General.NumberTheory.ImaginaryQuadraticField'],
                   cwd=root, check=True)
    with TemporaryDirectory() as tmp:
        subprocess.run(['lake', 'env', sys.executable, str(Path(__file__).resolve()), '--inside', tmp],
                       cwd=root, check=True)

if __name__=='__main__':
    main()
