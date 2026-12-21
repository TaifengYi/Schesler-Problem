"""Compare the two unconditional results and run the 114-target regression test.

Use lake build followed by lake build Challenge LegacyChallenge, then
lake env python3 verify_extended.py. The --primary, --legacy and --extended
flags each select just one test. The optional --legacy test compares the
104 historical targets against Solution alone.

This script uses Lean's exporter and con-ron in verified mode. It does not
invoke the Palomar service or replace the registry's protected checks.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PRIMARY = json.loads((ROOT / 'comparator.json').read_text(encoding='utf-8'))
LEGACY = json.loads((ROOT / 'legacy-comparator.json').read_text(encoding='utf-8'))
extra = {
    'Schesler.brown_input': 'DyadicAction.BrownInput',
    'Schesler.Circle.lift_all': 'AllF Circle.T',
    'Schesler.graph_wreath': 'GraphWreathInput',
    'Schesler.central_action': 'CentralActionInput',
    'Schesler.f_index': 'Circle.FIndexInput',
    'Schesler.sigma_index': 'Circle.SigmaIndexInput',
    'Schesler.comparison_input': 'Circle.ComparisonInput',
    'Schesler.seven_inputs': '''
    DyadicAction.BrownInput ∧ AllF Circle.T ∧ GraphWreathInput ∧ CentralActionInput ∧
    Circle.FIndexInput ∧ Circle.SigmaIndexInput ∧ Circle.ComparisonInput''',
    'Schesler.Circle.extension_unconditional': '''
    ∀ {d : ℕ}, 0 < d → ∃ (J : Type) (_ : Group J) (p : J →* Multiplicative (Vec d)),
    Circle.VerifiedPart p ∧ Circle.AllDegrees p''',
    'Schesler.Circle.full_solution': '''
    ∃ (J : Type) (_ : Group J) (p : J →* Multiplicative (Vec 2)),
    Circle.VerifiedPart p ∧ Circle.AllDegrees p ∧ ThreeProperties J''',
}
primitives = ['Nat.add', 'Nat.sub', 'Nat.mul', 'Nat.div', 'Nat.mod', 'Nat.pow',
              'Nat.gcd', 'Nat.beq', 'Nat.ble', 'Nat.land', 'Nat.lor', 'Nat.xor',
              'Nat.shiftLeft', 'Nat.shiftRight', 'String.mk', 'String.ofList', 'Char.ofNat']


def compare(test):
    config = PRIMARY if test == 'primary' else LEGACY
    challenge = config['challenge_module']
    solution = config['solution_module']
    names = config['theorem_names'].copy()
    if test == 'extended':
        challenge = 'ExtendedChallenge'
        solution = PRIMARY['solution_module']
        names.extend(extra)
    if len(names) != {'primary': 2, 'legacy': 104, 'extended': 114}[test] or len(names) != len(set(names)):
        raise ValueError('Unexpected count or duplicate targets')
    if set(config['permitted_axioms']) != {'propext', 'Classical.choice', 'Quot.sound'}:
        raise ValueError('Unexpected axiom list')
    targets = names + config['permitted_axioms'] + primitives
    print(f'Comparing {challenge} with {solution} ({len(names)} targets)', flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        env = os.environ.copy()
        dirs = [str(Path(d).resolve()) for d in env['LEAN_PATH'].split(os.pathsep) if d]
        env['LEAN_PATH'] = os.pathsep.join([str(work)] + dirs)

        def run(*cmd, **kwargs):
            return subprocess.run(cmd, cwd=work, env=env, check=True, **kwargs)

        if test == 'extended':
            src = f"module\npublic import {LEGACY['challenge_module']}\n@[expose] public section\nopen Schesler\n"
            src += ''.join(f'theorem {name} : {ty} := by sorry\n' for name, ty in extra.items())
            (work / 'ExtendedChallenge.lean').write_text(src, encoding='utf-8')
            run('lean', '-o', 'ExtendedChallenge.olean', 'ExtendedChallenge.lean')
        for module in (challenge, solution):
            print('Exporting', module, flush=True)
            with (work / f'{module}.ndjson').open('wb') as out:
                run('leanexport', module, '--', *targets, stdout=out)
        try:
            report = run('con-ron', '--verified', '--jobs=4', '--compare',
                         f'{challenge}.ndjson', f'{solution}.ndjson',
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True).stdout
        except subprocess.CalledProcessError as error:
            print(error.stdout, flush=True)
            raise
        print(report, end='', flush=True)
        confirmed = re.findall(r'^con-ron: theorem (\S+) justified by the solution$', report, re.M)
        if sorted(confirmed) != sorted(names):
            raise RuntimeError('The con-ron report did not justify exactly the requested theorems')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    for name in ('primary', 'legacy', 'extended'):
        group.add_argument('--' + name, action='store_const', const=name, dest='test')
    selected = parser.parse_args().test
    for name in ([selected] if selected else ['primary', 'extended']):
        compare(name)
