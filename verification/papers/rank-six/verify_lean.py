"""Build the rank-six proof modules in a clean output directory against the pinned Lake project."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PROOF_DIRS = ('sparse', 'prefix', 'twoends')


def modules():
    return {file.stem: file for directory in PROOF_DIRS
            for file in sorted((HERE / directory).glob('*.lean'))}


def imports(file):
    return {module for line in file.read_text(encoding='utf-8').splitlines()
            if line.startswith('import ') for module in line.split()[1:]}


def compile_supplement(files, jobs):
    version = subprocess.check_output(['lean', '--version'], text=True).strip()
    if 'version 4.19.0,' not in version:
        raise SystemExit(f'This release requires Lean 4.19.0. Found {version}')
    print(version, flush=True)
    deps = TopologicalSorter({name: imports(file) & files.keys() for name, file in files.items()})
    deps.prepare()
    lookup = [str(Path(p).resolve()) for p in os.environ.get('LEAN_PATH', '').split(os.pathsep) if p]
    with TemporaryDirectory(prefix='rank-six-lean-') as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *lookup]))

        def check(name):
            file = files[name]
            cmd = ['lean', '-j1', '-s', '65536', '-o', str(Path(tmp) / (name + '.olean')), str(file)]
            proc = subprocess.run(cmd, cwd=file.parent, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True)
            if proc.returncode or 'sorryAx' in proc.stdout or "declaration uses 'sorry'" in proc.stdout:
                raise RuntimeError(f'{name} failed\n{proc.stdout}')
            return name, proc.stdout.strip()

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            while deps.is_active():
                ready = sorted(deps.get_ready())
                for name, report in pool.map(check, ready):
                    print(f'{name} passed', flush=True)
                    if report:
                        print(report, flush=True)
                    deps.done(name)
    print(f'All {len(files)} supplement modules passed.', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--project-root', type=Path, default=HERE.parents[1])
    parser.add_argument('--environment-ready', action='store_true',
                        help='Use the active pinned Lean environment with all baseline imports already built.')
    parser.add_argument('--jobs', type=int, default=3)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    files = modules()
    if args.environment_ready:
        compile_supplement(files, args.jobs)
        return
    root = args.project_root.resolve()
    if not (root / 'lakefile.toml').exists():
        parser.error('Supply the cubic-posa-exchange-distance checkout with --project-root.')
    required = sorted({imp for file in files.values() for imp in imports(file)
                       if imp not in files and (root / (imp + '.lean')).is_file()})
    subprocess.run(['lake', 'build', *['+' + imp for imp in required]], cwd=root, check=True)
    cmd = ['lake', 'env', sys.executable, '-B', str(HERE / 'verify_lean.py'),
           '--environment-ready', '--jobs', str(args.jobs)]
    subprocess.run(cmd, cwd=root, check=True)


if __name__ == '__main__':
    main()
