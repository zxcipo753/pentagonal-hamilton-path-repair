"""Rebuild the finite calculations in a temporary directory and check the saved results."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
exchange, sparse = here / "exchange", here / "sparse"
sys.path.insert(0, str(sparse))
import real_remaining


def run(args):
    return subprocess.run(args, check=True, capture_output=True, text=True).stdout


def same_file(first, second):
    def digest(path):
        return hashlib.sha256(path.read_bytes()).hexdigest()
    if digest(first) != digest(second):
        raise ValueError(f"Different results: {first.name} and {second.name}")


def exclude_residual(paths):
    rows = []
    for path in sorted(paths):
        for line in path.read_text().splitlines():
            fields = line.split()
            core, detail = tuple(fields[:8]), fields[9:]
            marks, pairs = real_remaining.parse(core)
            words = list(real_remaining.possible_words(marks))
            if any(w[:3] == w[3:] for w, _ in words):
                raise ValueError(f"Period-three candidate: {line}")
            for p in (31, 41, 61):
                for r in range(2, p):
                    if pow(r, 5, p) != 1:
                        continue
                    for word, orientation in words:
                        for gate in (1, -1):
                            for turn in ((1, -1) if detail[0] == 'explicit' else (1,)):
                                result = real_remaining.check(marks, pairs, p, r, word,
                                                              orientation, gate, detail, turn)
                                if result == 'possible':
                                    raise ValueError(f"Realizable candidate: {line}")
            rows.append(dict(core=' '.join(core), detail=detail, candidates=[]))
    if len(rows) != 40 or len({row['core'] for row in rows}) != 5:
        raise ValueError("Unexpected residual size")
    if rows != json.loads((sparse / 'real-remaining-results.json').read_text()):
        raise ValueError("Exceptional-prime table disagrees")


def main():
    with TemporaryDirectory(prefix="rank-six-recheck-") as folder:
        build = Path(folder)
        sources = [sparse / 'all_portals.cpp', sparse / 'explicit_defects.cpp',
                   here / 'prefix' / 'clean_certificates.cpp',
                   exchange / 'sparse_layouts.cpp', exchange / 'sparse_exchanges.cpp']

        def compile_one(source):
            run(['c++', '-O3', '-std=c++17', str(source), '-o', str(build / source.stem)])

        with ThreadPoolExecutor(max_workers=3) as pool:
            list(pool.map(compile_one, sources))

        def nonsparse():
            clean = build / 'clean.tsv'
            counts = run([build / 'all_portals', '0', '7776', clean])
            if counts != (sparse / 'clean-portals-counts.txt').read_text():
                raise ValueError("Nonsparse filter counts differ")
            same_file(clean, sparse / 'clean-portals-results.tsv')
            replay = build / 'clean-replays.txt'
            run([build / 'clean_certificates', clean, replay])
            same_file(replay, here / 'prefix' / 'clean-replays.txt')
            results = build / 'explicit.tsv'
            run([build / 'explicit_defects', clean, '0', '7776', results, build / 'counts.txt'])
            same_file(results, sparse / 'explicit-defect-results.tsv')
            return "Nonsparse: 17,904 clean replay scripts and 64,548 expanded outcomes reproduced"

        def sparse_branch(number):
            name = 'one' if number == 1 else 'two'
            pending, residual = build / f'{name}.pending', build / f'{name}.residual'
            counts = run([build / 'sparse_layouts', str(number), '0', '1', pending])
            if counts != (exchange / f'sparse-{name}-counts.txt').read_text():
                raise ValueError(f"Layout counts differ in {name}-sparse branch")
            same_file(pending, exchange / f'sparse-{name}-pending.txt')
            counts = run([build / 'sparse_exchanges', pending, residual, '0'])
            if counts != (exchange / f'sparse-{name}-budget-counts.txt').read_text():
                raise ValueError(f"Repair counts differ in {name}-sparse branch")
            same_file(residual, exchange / f'sparse-{name}-unrepaired.txt')
            return f"{name.capitalize()} sparse: layouts, repairs and residual table reproduced"

        with ThreadPoolExecutor(max_workers=3) as pool:
            tasks = [pool.submit(nonsparse), pool.submit(sparse_branch, 1), pool.submit(sparse_branch, 2)]
            for task in tasks:
                print(task.result(), flush=True)
        exclude_residual([build / 'one.residual', build / 'two.residual'])
        print("Exceptional-prime check: all 40 residual rows in five cores excluded")


if __name__ == '__main__':
    main()
