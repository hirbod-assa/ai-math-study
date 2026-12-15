"""Run the exact analyser on every law 0 = x_1 < ... < x_k <= 20 (no gcd or reflection
reduction), k = 1..7, in itertools.combinations order (= the Lean enumeration `incl`).
Output: out/k{K}.jsonl, one JSON object per law (Fractions as strings).
usage: nice python3 runall.py K [procs]"""
import sys, os, json, itertools, time
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from solve import analyse

def job(rest):
    x = [0] + list(rest)
    r = analyse(x)
    if 'gap' in r:
        r['gap'] = str(r['gap'])
    return json.dumps(r)

if __name__ == '__main__':
    K = int(sys.argv[1]); P = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    os.makedirs('out', exist_ok=True)
    laws = list(itertools.combinations(range(1, 21), K - 1))
    t0 = time.time()
    with Pool(P) as pool, open(f'out/k{K}.jsonl', 'w') as f:
        for i, line in enumerate(pool.imap(job, laws, chunksize=20)):
            f.write(line + '\n')
            if i % 2000 == 0:
                print(K, i, len(laws), round(time.time() - t0), flush=True)
    print('done', K, len(laws), round(time.time() - t0), flush=True)
