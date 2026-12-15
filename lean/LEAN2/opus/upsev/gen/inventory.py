"""opus/upsev inventory (12 Dec 2026).  Exact rational arithmetic only; no solver runs.

1. Regenerates the R2 random cavex w (H12team/R2/r2_j3_random.py, seeds 1 (K=6) and 2 (K=12)) with R2's own
   generator and seed, and checks the slopes against the recorded output files.
2. Reads the recorded node lists of the X2 runs (a4 nohrdu seed 31: n = 3, gamma < 1/3; a11 seed 1: n = 4,
   gamma in [1/4,1/3)) and of the named w (P2 grid MILP, R2 cell MILP).
3. For every w: cavex?, IsWeight?, gamma(w) exactly (contact set of the upper hull), weighting-function checks.
4. For the gamma < 1/3 runs: at every lambda of the recorded lambda list, is the Lean-proved mixed stacking bound
   (JnCore.mixed_bound: two agents exact, the others with wbar; any pair) equal to h(lambda)?  Counts only.
Verifies gen/instances.json (used by the Lean generators).
Run: python3 -I inventory.py to check the local snapshot without H12team.
Run: python3 -I inventory.py --archive to compare the snapshot with the archive.
"""
import json, os, random, re, sys
from fractions import Fraction as Fr
from itertools import product, combinations

H12 = '<PROOF>/LEAN2/../PROOF/H12team'
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'instances.json')


sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from inventory_lib import PL, h_val, mixed_val


def parse_plw(s):
    return [(Fr(a), Fr(b)) for a, b in re.findall(r'\(([-0-9/]+),\s*([-0-9/]+)\)', s)]


# ---------------------------------------------------------------- 1. R2 random (seed-reproducible)
def r2_random_cavex(rng, K):
    while True:
        pc = rng.randint(2, K - 1)
        s1 = sorted([rng.randint(1, 40) for _ in range(pc)], reverse=True)
        s2 = sorted([rng.randint(1, 40) for _ in range(K - pc)])
        if s2[0] > s1[-1]:
            s2[0] = s1[-1]
        sl = [Fr(x) for x in s1 + s2]
        tot = sum(sl) / K
        ys = [Fr(0)]
        for x in sl:
            ys.append(ys[-1] + x / K / tot)
        nodes = [(Fr(k, K), ys[k]) for k in range(K + 1)]
        w = PL(nodes)
        # R2's filter: is_cavex and beta >= 1/3 (beta = penultimate upper-hull vertex)
        if w.is_cavex() and w.hull()[-2][0] >= Fr(1, 3):
            return nodes


def r2_recorded(path):
    rec = []
    for line in open(path):
        m = re.match(r"w#(\d+) beta=(\S+) slopes=\[(.*?)\]", line)
        if m:
            rec.append([Fr(s.strip(" '")) for s in m.group(3).split(',')])
    return rec


def lam_grid(n, M):
    return [tuple(Fr(x, M) for x in c) for c in product(range(M + 1), repeat=n) if sum(c) == M]


lams3 = [l for l in lam_grid(3, 12) if min(l) > 0]
for L in [5, 20, 100, 1000]:
    for b in [(L, 1, 1), (L, L, 1), (L, 3, 1), (L, 2, 1), (L, L, 2), (L, L - 1, 1)]:
        lams3.append(tuple(Fr(x, sum(b)) for x in b))
lams4 = [l for l in lam_grid(4, 8) if min(l) > 0]
for L in [5, 20, 100]:
    for b in [(L, 1, 1, 1), (L, L, 1, 1), (L, L, L, 1), (L, 3, 2, 1), (L, L, 2, 1)]:
        lams4.append(tuple(Fr(x, sum(b)) for x in b))


def closed_by_mixed(w, lam):
    h = h_val(w, lam)[0]
    n = len(lam)
    for b, t in combinations(range(n), 2):
        if mixed_val(w, lam, b, t) == h:
            return True
    return False


def check_archive():
    inst = {'r2_random': [], 'named': {}, 'x2_n3': [], 'x2_n4': []}
    print('== R2 random cavex w (cell MILP m = 6), regenerated from seeds')
    for seed, K, fn in [(1, 6, 'r2_j3_random_s1_K6_m6.out.txt'), (2, 12, 'r2_j3_random_s2_K12_m6.out.txt')]:
        rec = r2_recorded(os.path.join(H12, 'R2', fn))
        rng = random.Random(seed)
        for j, sl in enumerate(rec):
            nodes = r2_random_cavex(rng, K)
            w = PL(nodes)
            assert w.slopes() == sl, (seed, j)
            g = w.gamma()
            assert w.is_weight() and w.is_cavex() and g >= Fr(1, 3)
            inst['r2_random'].append({'name': 'r2s%dw%d' % (seed, j), 'nodes': [[str(a), str(b)] for a, b in nodes],
                                      'gamma': str(g)})
        print('  seed %d K %d: %d w recorded, all regenerated identically; gamma min %s' % (
            seed, K, len(rec), min(Fr(d['gamma']) for d in inst['r2_random'] if d['name'].startswith('r2s%d' % seed))))
    print('  total R2 random w:', len(inst['r2_random']), '(the document and R2_report say 37 = 23 + 14; the s1 file lists 25)')

    # Named weights
    NAMED = {
        'cav3c': [(0, 0), (Fr(1, 3), Fr(1, 2)), (Fr(1, 2), Fr(13, 20)), (Fr(2, 3), Fr(7, 10)), (Fr(5, 6), Fr(4, 5)), (1, 1)],
        'hrdu2': [(Fr(k, 10), Fr(y, 1504)) for k, y in enumerate([0, 230, 420, 600, 750, 880, 930, 951, 1012, 1213, 1504])],
        'cavex2': [(0, 0), (Fr(1, 2), Fr(7, 10)), (Fr(3, 5), Fr(3, 4)), (Fr(4, 5), Fr(17, 20)), (1, 1)],
        'cavex3': [(0, 0), (Fr(1, 3), Fr(1, 2)), (Fr(2, 5), Fr(13, 25)), (Fr(7, 10), Fr(16, 25)), (1, 1)],
        'kink3': [(0, 0), (Fr(1, 6), Fr(3, 10)), (Fr(1, 3), Fr(1, 2)), (Fr(1, 2), Fr(11, 20)), (Fr(5, 6), Fr(13, 20)), (1, 1)],
        'smallbeta': [(0, 0), (Fr(1, 6), Fr(2, 5)), (Fr(1, 3), Fr(9, 20)), (Fr(1, 2), Fr(1, 2)), (Fr(5, 6), Fr(3, 5)), (1, 1)],
    }
    print('== named w (P2 grid MILP M = 12, 91 directions: smallbeta cavex3 kink3 hrdu2 cavex2 (+ wS, wT);'
          ' R2 cell MILP m = 6/8: cav3c hrdu2 cavex3 kink3 cavex2)')
    for nm, nodes in NAMED.items():
        w = PL(nodes)
        g = w.gamma()
        print('  %-9s weight=%s cavex=%s gamma=%s' % (nm, w.is_weight(), w.is_cavex(), g))
        inst['named'][nm] = {'nodes': [[str(a), str(b)] for a, b in nodes], 'gamma': str(g)}

    # ---------------------------------------------------------------- 3. X2 recorded runs
    for key, fn, lams, n in [('x2_n3', 'X2/a4_nohrdu_s31.out.txt', lams3, 3), ('x2_n4', 'X2/a11_n4_s1.out.txt', lams4, 4)]:
        ws = []
        for line in open(os.path.join(H12, fn)):
            if line.startswith('w#'):
                m = re.search(r'gamma=(\S+)', line)
                g = Fr(m.group(1))
                if key == 'x2_n3' and g == 0:
                    continue
                ws.append((line.split()[0], parse_plw(line[line.index('PLW['):])))
        print('== %s: %d recorded w (%d lambdas each)' % (key, len(ws), len(lams)))
        tot_open = 0; per_w = []
        for nm, nodes in ws:
            w = PL(nodes)
            g = w.gamma()
            assert w.is_weight() and w.is_cavex() and 0 < g < Fr(1, 3)
            if n == 4:
                assert g >= Fr(1, 4)
            op = [lam for lam in lams if not closed_by_mixed(w, lam)]
            tot_open += len(op)
            per_w.append(len(op))
            inst[key].append({'name': nm, 'nodes': [[str(a), str(b)] for a, b in nodes], 'gamma': str(g),
                              'open': [[str(x) for x in lam] for lam in op]})
        eq1 = tuple(Fr(1, n) for _ in range(n))
        print('  lambdas NOT closed by the Lean-proved mixed bound: total %d of %d; per w min %d max %d' % (
            tot_open, len(ws) * len(lams), min(per_w), max(per_w)))
        if n == 3:
            print('  w open at lambda = (1,1,1)/3: %d of %d' % (sum(1 for d in inst[key] if ['1/3'] * 3 in d['open']), len(ws)))

    # smallbeta on P2's 91 directions (all lambda >= 0 on the 1/12 grid)
    w = PL(NAMED['smallbeta'])
    op = [lam for lam in lam_grid(3, 12) if not closed_by_mixed(w, lam)]
    print('== smallbeta, 91 directions of P2: %d not closed by the mixed bound: %s' % (len(op), [tuple(map(str, l)) for l in op]))
    inst['named']['smallbeta']['open91'] = [[str(x) for x in l] for l in op]

    with open(OUT) as src:
        assert inst == json.load(src), "Archive differs from local snapshot"
    print('Archive matches', OUT)


def check_snapshot(inst):
    for seed, K, count in [(1, 6, 25), (2, 12, 14)]:
        rng = random.Random(seed)
        runs = [d for d in inst['r2_random'] if d['name'].startswith(f'r2s{seed}w')]
        assert len(runs) == count
        for j, d in enumerate(runs):
            assert d['name'] == f'r2s{seed}w{j}'
            nodes = [(Fr(a), Fr(b)) for a, b in d['nodes']]
            assert nodes == r2_random_cavex(rng, K)
            w = PL(nodes)
            assert w.is_weight() and w.is_cavex() and Fr(d['gamma']) == w.gamma() >= Fr(1, 3)
        print(f'R2 seed {seed}: {count} weighting functions regenerated exactly')
    assert len(inst['r2_random']) == 39

    for d in inst['named'].values():
        w = PL(d['nodes'])
        assert w.is_weight() and w.is_cavex() and w.gamma() == Fr(d['gamma'])
    assert len([d for d in inst['named'].values() if Fr(d['gamma']) >= Fr(1, 3)]) == 5

    def check_directions(key, entries, lams, count, field, lo):
        assert len(entries) == count
        open_count = 0
        for d in entries:
            w = PL(d['nodes'])
            g = w.gamma()
            assert w.is_weight() and w.is_cavex() and g == Fr(d['gamma'])
            assert lo <= g < Fr(1, 3) and g > 0
            remaining = [[str(x) for x in lam] for lam in lams if not closed_by_mixed(w, lam)]
            assert d[field] == remaining, (key, d.get('name'))
            open_count += len(remaining)
        total = count * len(lams)
        print(f'{key}: {total - open_count}/{total} directions closed, {open_count} remain')

    check_directions('X2 n=3', inst['x2_n3'], lams3, 47, 'open', Fr(0))
    check_directions('X2 n=4', inst['x2_n4'], lams4, 40, 'open', Fr(1, 4))
    check_directions('P2 smallbeta', [inst['named']['smallbeta']], lam_grid(3, 12), 1, 'open91', Fr(0))


if __name__ == '__main__':
    if sys.argv[1:] == ['--archive']:
        check_archive()
    elif not sys.argv[1:]:
        with open(OUT) as src:
            check_snapshot(json.load(src))
    else:
        sys.exit('usage: inventory.py [--archive]')
