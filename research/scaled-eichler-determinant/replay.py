"""Run from the pinned checkout with lake env python3 research/scaled-eichler-determinant/replay.py."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

src = Path(__file__).resolve().parent
with TemporaryDirectory(prefix='scaled-eichler-') as output:
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join([output, env.get('LEAN_PATH', '')])
    flags = ['lean', '-DautoImplicit=false', '-DwarningAsError=true']
    for module in ['ScaledEichler', 'CommunityEichler']:
        subprocess.run([*flags, '-o', str(Path(output)/(module+'.olean')), module+'.lean'],
                       env=env, cwd=src, check=True)
        print(module+' checked', flush=True)
subprocess.run([sys.executable, str(src/'phase.py')], check=True)
