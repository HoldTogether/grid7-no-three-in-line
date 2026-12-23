"""Check the annotated Lean files against the original unannotated hashes."""
from pathlib import Path
import hashlib
import re

root = Path(__file__).resolve().parent
lines = (root / 'BASELINE.sha256').read_text(encoding='ascii').splitlines()
checked = set()
for line in lines:
    digest, name = line.split('  ', 1)
    path = (root / name).resolve()
    if name in checked or root not in path.parents or path.suffix != '.lean':
        raise ValueError(name)
    data = path.read_bytes()
    original, count = re.subn(rb'(?m)^-- EN \| [^\n]*\n', b'', data)
    if count == 0 or hashlib.sha256(original).hexdigest() != digest:
        raise ValueError('Unmatched original source: ' + name)
    checked.add(name)
location = root / 'src' if (root / 'src').is_dir() else root
if checked != {f.relative_to(root).as_posix() for f in location.glob('*.lean')}:
    raise ValueError('Unexpected Lean module list')
print('Recovered the original bytes of all', len(checked), 'Lean modules.')
