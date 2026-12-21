"""Run after lake build and lake build Challenge, with lake env python3 verify_extended.py.

Check the original comparison targets plus seven individual inputs, their
conjunction and the two unconditional existential conclusions. The additional
statement-only targets are generated in a temporary directory. No statement
module is imported into Geometry.
"""
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
config = json.loads((ROOT / 'comparator.json').read_text(encoding='utf-8'))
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
names = config['theorem_names'] + list(extra)
assert len(names) == len(set(names)) == 114
primitives = ['Nat.add', 'Nat.sub', 'Nat.mul', 'Nat.div', 'Nat.mod', 'Nat.pow',
              'Nat.gcd', 'Nat.beq', 'Nat.ble', 'Nat.land', 'Nat.lor', 'Nat.xor',
              'Nat.shiftLeft', 'Nat.shiftRight', 'String.mk', 'String.ofList', 'Char.ofNat']
targets = names + config['permitted_axioms'] + primitives
with tempfile.TemporaryDirectory() as tmp:
    t = Path(tmp)
    env = os.environ.copy()
    dirs = [str(Path(d).resolve()) for d in env['LEAN_PATH'].split(os.pathsep) if d]
    env['LEAN_PATH'] = os.pathsep.join([str(t)] + dirs)
    src = 'module\npublic import Challenge\n@[expose] public section\nopen Schesler\n'
    src += ''.join(f'theorem {name} : {ty} := by sorry\n' for name, ty in extra.items())
    (t/'ExtendedChallenge.lean').write_text(src,encoding='utf-8')
    def run(cmd, **kwargs):
        subprocess.run(cmd, cwd=t, env=env, check=True, **kwargs)
    print('Preparing 10 statement-only goals using the original Challenge definitions',flush=True)
    run(['lean','-o','ExtendedChallenge.olean','ExtendedChallenge.lean'])
    for module in ('ExtendedChallenge','Geometry'):
        print('Exporting',module,flush=True)
        with (t/f'{module}.ndjson').open('wb') as out:
            run(['leanexport',module,'--',*targets],stdout=out)
    run(['con-ron','--verified','--jobs=4','--compare','ExtendedChallenge.ndjson','Geometry.ndjson'])
