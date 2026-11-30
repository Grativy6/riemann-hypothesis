"""Run with lake env python3 from the pinned project. Nothing is installed by this script."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

source = Path(__file__).resolve().parent
with TemporaryDirectory(prefix='frame-products-') as work:
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join([work, env.get('LEAN_PATH', '')])
    options = ['lean', '-DautoImplicit=false', '-DwarningAsError=true']
    for module in ['FrameFiber', 'Arithmetic', 'Community']:
        subprocess.run([*options, '-o', str(Path(work) / (module + '.olean')), module + '.lean'],
                       cwd=source, env=env, check=True)
        print(module + ' checked',flush=True)
subprocess.run([sys.executable, str(source / 'count.py')], check=True)
