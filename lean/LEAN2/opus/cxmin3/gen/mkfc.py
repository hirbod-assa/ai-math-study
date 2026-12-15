# generator for FcBase, FcA<a>_<j>, CxFamilyCount (branch-wise family counts)
# usage: python3 mkfc.py <outdir>
import sys
from math import gcd, comb
from functools import reduce
OUT = sys.argv[1]
T = 400      # max candidate leaves of a directly evaluated node
CH = 40      # max kernel evaluations per module
def keepC(l):
    g = reduce(gcd, l, 0)
    r = [l[-1] - x for x in reversed(l)]
    return g == 1 and l <= r
def cnt(p, lo, r):
    if r == 0: return 1 if keepC(p) else 0
    return sum(cnt(p + [a], a + 1, r - 1) for a in range(lo, 21))
def PE(p):
    e = "[0]"
    for a in p[1:]: e = f"({e} ++ [{a}])"
    return e
def LE(p): return "1" if len(p) == 1 else f"({p[-1]} + 1)"
def nm(p, r): return "fc_" + "_".join(map(str, p)) + f"_{r}"

base = """import CxEnum

namespace CxMin3

def famCount (p : List ℕ) (lo r : ℕ) : ℕ :=
  (((incl lo 20 r).map (p ++ ·)).filter keepC).length

theorem famCount_step (p : List ℕ) (lo r : ℕ) :
    famCount p lo (r + 1) =
      ((List.range' lo (21 - lo)).map (fun a => famCount (p ++ [a]) (a + 1) r)).sum := by
  simp only [famCount, incl, List.map_flatMap, List.filter_flatMap, List.length_flatMap,
    List.map_map, Function.comp_def, List.append_assoc, List.singleton_append]

/-- the same count, by recursion without building lists -/
def famCnt (p : List ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => if keepC p = true then 1 else 0
  | r + 1 => ((List.range' lo (21 - lo)).map (fun a => famCnt (p ++ [a]) (a + 1) r)).sum

theorem famCnt_succ (p : List ℕ) (lo r : ℕ) :
    famCnt p lo (r + 1) = ((List.range' lo (21 - lo)).map (fun a => famCnt (p ++ [a]) (a + 1) r)).sum := by
  rw [famCnt]

theorem famCount_eq : ∀ (r : ℕ) (p : List ℕ) (lo : ℕ), famCount p lo r = famCnt p lo r
  | 0, p, lo => by
    by_cases h : keepC p = true <;> simp [famCount, famCnt, incl, h]
  | r + 1, p, lo => by
    rw [famCount_step, famCnt]
    congr 1
    exact List.map_congr_left fun a _ => famCount_eq r _ _

/-- assembly of a node from its children; `f` is abstract, so nothing is evaluated here -/
"""
for k in range(1, 21):
    hyps = " ".join(f"(h{a} : f (p ++ [{a}]) ({a} + 1) r = v{a})" for a in range(k, 21))
    vs = " ".join(f"v{a}" for a in range(k, 21))
    terms = " + (".join(f"f (p ++ [{a}]) ({a} + 1) r" for a in range(k, 21)) + " + 0" + ")" * (20 - k)
    rhs = " + (".join(f"v{a}" for a in range(k, 21)) + " + 0" + ")" * (20 - k)
    rws = ", ".join(f"h{a}" for a in range(k, 21))
    base += f"""theorem asm_{k} (f : List ℕ → ℕ → ℕ → ℕ) (p : List ℕ) (lo r : ℕ) (hlo : lo = {k})
    ({vs} : ℕ) {hyps} :
    ((List.range' lo (21 - lo)).map (fun a => f (p ++ [a]) (a + 1) r)).sum = {rhs} := by
  subst hlo
  show {terms} = _
  rw [{rws}]

"""
base += "end CxMin3\n"
open(f"{OUT}/FcBase.lean", "w").write(base)

def node_text(p, r, v, kids):
    n = nm(p, r)
    pe, le = PE(p), LE(p)
    s = [f"theorem {n} : famCnt {pe} {le} {r} = {v} := by"]
    if kids is None:
        s.append("  decide +kernel")
    else:
        lo = p[-1] + 1
        args = " ".join(kids)
        s.append(f"  exact (famCnt_succ _ _ _).trans ((asm_{lo} famCnt {pe} {le} {r-1} rfl " + " ".join("_" for _ in kids) + f" {args}).trans (by rfl))")
    return s

def gen(out, done, p, r):
    n = nm(p, r)
    if n in done: return n
    lo = p[-1] + 1
    v = cnt(p, lo, r)
    if r == 0 or lo > 20 or comb(21 - lo, r) <= T:
        out.append(node_text(p, r, v, None))
    else:
        kids = [gen(out, done, p + [a], r - 1) for a in range(lo, 21)]
        out.append(node_text(p, r, v, kids))
    done.add(n)
    return n

mods = ["FcBase"]
last = {}
for a in range(1, 21):
    thms = []; done = set()
    for r in (3, 4, 5):
        gen(thms, done, [0, a], r)
    chunks = []; cur = []; dec = 0
    for t in thms:
        d = sum(1 for x in t if "decide +kernel" in x)
        if cur and dec + d > CH:
            chunks.append(cur); cur = []; dec = 0
        cur.append(t); dec += d
    if cur: chunks.append(cur)
    prev = "FcBase"
    for j, ch in enumerate(chunks):
        mname = f"FcA{a}_{j}"
        body = [f"import {prev}", "", "namespace CxMin3", "", "set_option maxRecDepth 10000", ""]
        for t in ch: body += t
        body += ["", "end CxMin3"]
        open(f"{OUT}/{mname}.lean", "w").write("\n".join(body) + "\n")
        mods.append(mname); prev = mname
    last[a] = prev

fin = ["""/-
CxFamilyCount (opus/cxmin3): the sizes of the reduced family of the search.
`famCount p lo r` = number of laws p ++ x (x increasing of length r, entries in [lo,20])
with `keepC` (gcd 1, reflection representative).  Evaluated branch by branch (modules
FcA<a>_<j>, kernel computation), assembled here: 2325, 7732, 19329 for 5, 6, 7 atoms.
-/""", "import FcBase"]
for a in range(1, 21): fin.append(f"import {last[a]}")
fin += ["", "namespace CxMin3", "set_option maxRecDepth 10000", ""]
for k, r in ((5, 4), (6, 5), (7, 6)):
    tot = cnt([0], 1, r)
    kids = " ".join(nm([0, a], r - 1) for a in range(1, 21))
    fin.append(f"theorem famCount_{k} : famCount [0] 1 {r} = {tot} := by")
    fin.append("  rw [famCount_eq]")
    fin.append(f"  exact (famCnt_succ _ _ _).trans ((asm_1 famCnt [0] 1 {r-1} rfl " + " ".join("_" for _ in range(20)) + f" {kids}).trans (by rfl))")
    fin.append("")
fin += ["end CxMin3", "", "#print axioms CxMin3.famCount_5", "#print axioms CxMin3.famCount_6", "#print axioms CxMin3.famCount_7"]
open(f"{OUT}/CxFamilyCount.lean", "w").write("\n".join(fin) + "\n")
mods.append("CxFamilyCount")
open(f"{OUT}/fcmods.txt", "w").write(" ".join(mods) + "\n")
print([cnt([0],1,r) for r in (4,5,6)], len(mods))
