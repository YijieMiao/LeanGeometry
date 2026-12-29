"""Include prior Euclidean modules. Use lake objects for modules shared with the root."""
from pathlib import Path
import sys
out=Path(sys.argv[1]).resolve()
src=Path(sys.argv[2]).resolve()
for f in (src/'DifferentialGeometry').rglob('*'):
 if not f.is_file() or not f.name.endswith(('.olean','.ir','.olean.server','.olean.private')):continue
 dst=out/f.relative_to(src)
 if dst.exists():continue
 dst.parent.mkdir(exist_ok=True,parents=True)
 dst.symlink_to(f)
