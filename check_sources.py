"""Local, project-specific source checks. Run with Python 3.11+ in the repository root.

The Lean builds, kernel replays and verified comparisons are separate.
Palomar makes its own decisions on the public commit with protected tools.
"""
import json
from pathlib import Path
import re
import tomllib


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def source_files(root):
    for item in sorted(root.iterdir()):
        if item.name in ('.git', '.lake'):
            continue
        require(not item.is_symlink(), f"Unexpected symlink {item}")
        if item.is_dir():
            yield from source_files(item)
        elif item.suffix == '.lean':
            yield item


def lines(path):
    data = path.read_bytes()
    return data.count(b'\n') + int(bool(data) and not data.endswith(b'\n'))


counts = {}
for file in source_files(Path('.')):
    counts[file] = lines(file)
    require(counts[file] <= 10000, f"Over 10,000 lines in {file}")
    # All headers here are bare or follow one ordinary copyright comment.
    src = file.read_text(encoding='utf-8')
    require(re.match(r'\s*(?:/-(?![!/]).*?-/\s*)?module[ \t]*\n', src, re.S),
            f"Inspect module header in {file}")
    if file.name not in ('Challenge.lean', 'LegacyChallenge.lean'):
        require(not re.search(r'\b(sorry|admit|native_decide|sorryAx|ofReduceBool)\b', src),
                f"Inspect untrusted token in {file}")
largest = max(counts, key=counts.get)
print(f"{len(counts)} Lean files with module headers. Largest is {largest} at {counts[largest]} lines.")
for required in ('formalization.yaml', 'lean-toolchain', 'LICENSE', 'lakefile.toml',
                 'lake-manifest.json', 'comparator.json', 'README.md'):
    require(Path(required).is_file(), f"Missing {required}")
require(not Path('lakefile.lean').exists(), "Multiple Lake configurations")
project = tomllib.loads(Path('lakefile.toml').read_text())
config = json.loads(Path('comparator.json').read_text())
require(config == {
    'challenge_module': 'Challenge', 'solution_module': 'Geometry',
    'theorem_names': ['Schesler.Circle.extension_unconditional', 'Schesler.Circle.full_solution'],
    'permitted_axioms': ['propext', 'Classical.choice', 'Quot.sound']
}, "Unexpected comparison settings")
require(set(project['defaultTargets']) == {'Solution', 'Geometry'}, "Check the proof targets")
challenge = Path('Challenge.lean')
size = challenge.stat().st_size
require(counts[challenge] <= 1000 and size <= 102400, "Challenge exceeds the source limits")
src = challenge.read_text()
imports = [line for line in src.splitlines() if re.search(r'\bimport\b', line)]
require(imports and all(i.startswith('public import Mathlib.') for i in imports),
        "Inspect the statement imports")
require(src.count('by sorry') == 2, "Inspect Challenge placeholders")

# Comparator compares generated helpers too, including intAt._proof_2. Catch
# source drift early. Only lake comparator checks the elaborated declarations.
def int_at(source):
    start = source.index('def intAt ')
    return source[start:source.index('\n/--', start)].strip()


for module in ('Solution.lean', 'LegacyChallenge.lean'):
    require(int_at(Path(module).read_text(encoding='utf-8')) == int_at(src),
            f"Check the intAt definition and its proof fields in {module} against Challenge.lean")

for name in config['theorem_names']:
    statement = 'theorem ' + name.split('.')[-1]
    require(statement in src and statement in Path('Geometry.lean').read_text(),
            f"Missing declaration {name}")
print(f"Challenge has {counts[challenge]} lines, {size} bytes and {len(imports)} direct Mathlib imports.")
print("Default comparison names both unconditional theorems and permits the three standard axioms.")
manifest = json.loads(Path('lake-manifest.json').read_text())
for pkg in manifest['packages']:
    require(pkg['type'] == 'git' and pkg['url'].startswith('https://github.com/')
            and re.fullmatch('[a-f0-9]{40}', pkg['rev']), f"Check pin for {pkg['name']}")
mathlib = next(p for p in manifest['packages'] if p['name'] == 'mathlib')
toolchain = Path('lean-toolchain').read_text().strip()
require(mathlib['rev'] == '58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf'
        and toolchain == 'leanprover/lean4:v4.37.1', "Review changes to the verified pins")
print(f"{toolchain}, {len(manifest['packages'])} Git pins, Mathlib {mathlib['rev']}.")
print("Local source checks passed.")
