import SFTup
import Mathlib.Data.List.Sort

/-!
# The scores of the local screen (port of `source/zero/core.py`)

Computable definitions only, line by line after `core.py`: the sufficient list test `okL`
(`ok`, with the signed permutation count `coefficient`), the refinements `cutR`, `pureR`,
`generic`, the tables `sp`, the base savings `rates`, the descending test `trydesc`, and the
scores `scr` = `score` (forced, ordinary, terminal, virtual). The semantic list property is
`ListOK`; `okL` is a sufficient test for it (`okL_sound`, `SFLists.lean`).
Python floor division is `Int.fdiv`. Agreement with Python: `work/menu/score_cmp.py`.
-/

namespace SevenFifths

namespace Scr

/-- The list property (`source/cut/proof.tex` l.293–296): lists of sizes at least `n' + d_j`
admit distinct entries with distinct translates by arbitrary shifts. -/
def ListOK (d : List ℤ) : Prop :=
  ∀ (L : ℕ → Finset ℤ) (w : ℕ → ℤ), (∀ j < d.length, (d.length : ℤ) + d.getD j 0 ≤ (L j).card) →
    ∃ x : ℕ → ℤ, (∀ j < d.length, x j ∈ L j) ∧
      ∀ i < d.length, ∀ j < d.length, i ≠ j → x i ≠ x j ∧ x i + w i ≠ x j + w j

def sumZ (l : List ℤ) : ℤ := l.foldr (· + ·) 0

/-- Add `v` at `key` in an association list. -/
def addAt (key : List ℕ × List ℤ) (v : ℤ) :
    List ((List ℕ × List ℤ) × ℤ) → List ((List ℕ × List ℤ) × ℤ)
  | [] => [(key, v)]
  | p :: ps => if p.1 = key then (p.1, p.2 + v) :: ps else p :: addAt key v ps

/-- One row of the signed count: row `i` takes a remaining displacement `z` with column `i + z`
unused, with sign `(-1)^(#unused columns below i + z)`. States: unused columns, remaining
displacements (both kept in their original order, so equal states have equal keys). -/
def coeffStep (i : ℕ) (st : List ((List ℕ × List ℤ) × ℤ)) : List ((List ℕ × List ℤ) × ℤ) :=
  st.foldl (fun acc p =>
    p.1.2.dedup.foldl (fun acc z =>
      let k := (i : ℤ) + z
      if 0 ≤ k ∧ k.toNat ∈ p.1.1 then
        addAt (p.1.1.erase k.toNat, p.1.2.erase z)
          ((if (p.1.1.filter (· < k.toNat)).length % 2 = 0 then 1 else -1) * p.2) acc
      else acc) acc) []

/-- Signed count of the permutations of `0..n-1` with displacement multiset `b`
(`core.py` `coefficient`, `source/cut/proof.tex` l.309–316), by dynamic programming over rows. -/
def coefficient (b : List ℤ) : ℤ :=
  (((List.range b.length).foldl (fun st i => coeffStep i st) [((List.range b.length, b), 1)]).map
    Prod.snd).foldr (· + ·) 0

/-- Greedy fill from the largest entry (`ok`, second test): entries `min (cap, x, left)`. -/
def fill (cap : Option ℤ) : List ℤ → ℤ → List ℤ
  | [], _ => []
  | x :: xs, left =>
    let a := min x left
    let a := match cap with | some c => min a c | none => a
    a :: fill cap xs (left - a)

def sortZ (l : List ℤ) : List ℤ := l.insertionSort (· ≤ ·)

/-- Least `c ≥ 0` with `Σ min(x, c) ≥ 0` (searched up to `bound`). -/
def capOf (d : List ℤ) : ℕ → ℕ → ℕ
  | 0, c => c
  | f + 1, c => if 0 ≤ sumZ (d.map (min · (c : ℤ))) then c else capOf d f (c + 1)

/-- `core.py` `ok`: sufficient list tests on a nondecreasing vector. -/
def okL (d : List ℤ) : Bool :=
  let n := d.length
  match d with
  | [] => true
  | d0 :: _ =>
    if 0 ≤ d0 then true
    else if sumZ d < 0 ∨ d0 ≤ -(n : ℤ) then false
    else if (d.zipIdx).all (fun p => (p.2 : ℤ) - (((n - 1) / 2 : ℕ) : ℤ) ≤ p.1) then true
    else if d0 = -1 ∨ 0 ≤ sumZ (d.map (min · 1)) then true
    else
      let neg := (d.filter (· < 0)).length
      let a := (-d0).toNat
      if (List.range (n / (a + 1))).any (fun q0 =>
          let q := q0 + 1
          let b := (neg + q - 1) / q
          decide (q * (a + b) ≤ n) && decide ((b : ℤ) ≤ d.getD (n - q * a) 0)) then true
      else if 13 < n then false
      else
        let neg' := d.take neg
        let left := -sumZ neg'
        let rest := (d.drop neg).reverse
        if coefficient (neg' ++ sortZ (fill none rest left)) ≠ 0 then true
        else
          let lim := capOf d (n * (d.foldr max 0).toNat + 1) 0
          coefficient (neg' ++ sortZ (fill (some lim) rest left)) ≠ 0

/-- Greatest `u ≤ k` with `okL (d - u)` (`core.py` `cut`, `pure`; `u = 0` passes on `d ≥ 0`). -/
def downOK (d : List ℤ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if okL (d.map (· - ((k + 1 : ℕ) : ℤ))) then k + 1 else downOK d k

/-- `core.py` `cut(n, m, cap, avg)`: vectors `min(cap, I(n,m))` or `min(cap, J(n,m))`. -/
def cutR (n m cap : ℕ) (avg : Bool) : ℕ :=
  if n = 0 ∨ m = 0 then 0 else
  let d : List ℤ := (List.range n).map fun i =>
    min (cap : ℤ) (if avg then ((((i + 1) * m - 1) / n : ℕ) : ℤ) else (((i + m) - n : ℕ) : ℤ))
  downOK d ((sumZ d).toNat / n)

/-- `core.py` `pure(s, l, p)`. -/
def pureR (s l p : ℕ) : ℕ :=
  if s = l then 0 else
  let d : List ℤ := (List.range p).map fun i =>
    min ((s - l : ℕ) : ℤ) ((((i + 1) * (s - l) - 1) / (p - l) : ℕ) : ℤ)
  downOK d ((sumZ d).toNat / p)

/-- `core.py` `generic`: the two list refinements ([D] L7, [A] Thm 5). -/
def generic (τ : Tup) : ℕ :=
  let T := τ.h + τ.l + τ.ρ
  let D := τ.P + τ.e
  ((List.range (min τ.h (τ.P - 1) + 1)).map fun g =>
    let hb := cutR T τ.h (τ.h - g) true
    let pa := cutR D τ.P (τ.P - 1 - g) true
    let mb := max ((τ.s - τ.l) / 3) (pureR τ.s τ.l τ.P)
    max (hb + pa + g) (if g ≤ (τ.h + 1) / 2 then mb + cutR D τ.P (τ.P - 1 - g) false + g else 0)
  ).foldr max 0

/-- `core.py` `sp`: the tables of [S] Thm 1 and [T] Thm 1. -/
def sp (τ : Tup) : ℕ :=
  let k := (τ.h, τ.P, τ.e, τ.l, τ.ρ)
  if τ.s = 2 ∧ k ∈ [(1, 2, 0, 0, 0), (2, 2, 0, 0, 1), (2, 2, 0, 1, 0), (2, 2, 1, 0, 0),
      (1, 3, 1, 0, 0), (0, 5, 2, 0, 0)] then 2
  else if τ.s = 2 ∧ k ∈ [(4, 2, 0, 0, 0), (2, 4, 0, 0, 0)] then 3
  else if τ.s = 3 ∧ k ∈ [(0, 3, 1, 0, 0), (0, 5, 2, 1, 0)] then 2
  else if τ.s = 3 ∧ k = (2, 3, 0, 0, 0) then 3
  else if (τ.h, τ.s, τ.P, τ.e, τ.l, τ.ρ) ∈ [(5, 3, 3, 0, 0, 0), (3, 4, 4, 0, 0, 0)] then 4
  else 0

/-- `core.py` `formula` (`BETA = 0`): the score at saving zero. -/
def formula (τ : Tup) : ℤ :=
  let z : ℤ := if 0 < τ.h + τ.l + τ.ρ ∨ τ.e < τ.P then 1 else 0
  2 + 2 * z - 2 * τ.s + 2 * ((τ.e + τ.l + τ.ρ + τ.t : ℕ) - (τ.h + τ.P : ℕ) : ℤ)

/-- `core.py` `rates`: the savings `(F, G, V)` (forced, ordinary, terminal) of the basic choices;
the scores are `formula + 6·saving`. -/
def rates (τ : Tup) : ℤ × ℤ × ℤ :=
  let H := τ.h; let S := τ.s; let P := τ.P; let E := τ.e; let L := τ.l; let R := τ.ρ; let t := τ.t
  let T := H + L + R
  let eta : ℕ := if 0 < H + T ∨ E < P then 1 else 0
  let g : ℤ := 2 + 3 * (eta : ℤ) - S - 2 * ((H + P : ℕ) - (E + L + R + t : ℕ) : ℤ)
  let b := H / 3; let c := P / 3; let w := (P - E) / 3
  let opt := fun (N x : ℕ) => min (P - 1) (min ((P - 1 + x) / 2) (N + x))
  let O : ℤ := ((H + P) / 3 : ℕ) - (if P = 1 ∧ H % 3 = 2 ∧ T + E + t > H then 1 else 0)
  let F0 : ℤ := max O (max ((b + opt c (H - 2 * b) : ℕ) : ℤ) (((S - L) / 3 + opt w ((H + 1) / 2) : ℕ) : ℤ))
  let F1 := if P % 3 = 2 ∧ P ≥ 5 ∧ E = 0 then max F0 ((b + c + 1 : ℕ) : ℤ) else F0
  let F2 := if H % 3 = 1 ∧ H ≥ 7 ∧ T = H ∧ P = 2 then max F1 ((b + 2 : ℕ) : ℤ) else F1
  let F3 := if H % 3 = 2 ∧ H ≥ 5 ∧ T = H ∧ P = 2 then max F2 ((b + 2 : ℕ) : ℤ) else F2
  let F4 := if H ≥ 1 ∧ P % 3 = 2 ∧ P ≥ 8 ∧ E = 0 then max F3 ((b + c + 2 : ℕ) : ℤ) else F3
  let F := if H % 3 = 2 ∧ H ≥ 5 ∧ T = H + 1 ∧ P = 2 then max F4 ((b + 2 : ℕ) : ℤ) else F4
  let G1 := if H = 0 ∧ T = 0 ∧ (S = 1 ∧ P ≤ 2 ∨ S ≥ 2 ∧ S ≠ 3) then
    max F ((1 + S / 3 + w : ℕ) : ℤ) else F
  let G := if (H, S, P, E, L, R) = (0, 1, 2, 0, 1, 0) then max G1 1 else G1
  let V1 := if P ≥ 3 ∧ E < P then
    let beta := max b ((S - L - 1) / 3)
    let V' := max F ((1 + beta + min ((P - 3) / 2) ((P - 1 - E) / 3) : ℕ) : ℤ)
    if P = 4 ∧ E = 0 then max V' 2 else V' else F
  let V2 := if H ≥ 1 ∧ P = 3 ∧ E = 0 then max V1 ((b + 2 : ℕ) : ℤ) else V1
  let V3 := if S = 2 ∧ P = 2 ∧ H = 0 ∧ T = 0 then max V2 1 else V2
  let V4 := if S = 2 ∧ P = 2 ∧ H = 0 ∧ E = 0 ∧ T = 1 then max V3 1 else V3
  let V5 := if P = 2 ∧ H = 2 ∧ T = 2 ∧ E = 0 then max V4 2 else V4
  let V := if P = 1 ∧ eta = 1 ∧ ¬ (H = 0 ∧ E + L + R + t = 0 ∨ H = 1 ∧ T = 2 ∧ L = 0 ∧ t + E = 0)
    then max V5 (Int.fdiv (3 - g + 5) 6) else V5
  (F, G, V)

/-- Nondecreasing tuples of `s` parts `≥ m` with sum `p` (`core.py` `partitions`). -/
def partitions : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, p, _ => if p = 0 then [[]] else []
  | 1, p, m => if p ≥ m then [[p]] else []
  | s + 2, p, m => ((List.range (p / (s + 2) + 1)).filter (m ≤ ·)).flatMap fun v =>
      (partitions (s + 1) (p - v) v).map (v :: ·)

/-- `core.py` `allgroups`: mixed and pure group sizes. -/
def allgroups (s p l : ℕ) : List (List ℕ × List ℕ) :=
  (if l = 0 then [0] else (List.range (p - s + 1)).map (· + l)).flatMap fun z =>
    (partitions l z 1).flatMap fun mixed => (partitions (s - l) (p - z) 1).map fun pure => (mixed, pure)

/-- `core.py` `plans`. -/
def plans (mixed pure : List ℕ) : List (List ℕ × List ℕ) :=
  (mixed ++ pure, []) ::
    ((List.range pure.length).map fun i => (mixed ++ pure.drop (i + 1), (pure.take (i + 1)).reverse)) ++
    (if mixed = [] then [] else [(mixed.dropLast, mixed.getLast?.toList ++ pure.reverse)])

/-- `core.py` `first_choices`. -/
def firstChoices (second : List ℕ) : List (ℕ × ℕ) :=
  if second = [] then [(0, 0)] else
  let inds : List ℕ := (second.reverse.zipIdx).flatMap fun p => List.replicate p.1 p.2
  (List.range' 1 (second.length - 1)).filterMap fun b =>
    ((List.range' 1 (second.length - b)).find? fun (c : ℕ) =>
      okL (inds.map fun (i : ℕ) => min ((i : ℤ) - (b : ℤ)) (c : ℤ))).map (b, ·)

/-- Running sums (`itertools.accumulate`). -/
def accum : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, a => (a + x) :: accum xs (a + x)

/-- `core.py` `ranks`: lower bounds `v_j` of the descending construction ([R] Thm 1). -/
def ranks (h p l rho : ℕ) (first second : List ℕ) (b c : ℕ) : List ℤ :=
  let a := first.length
  let m : ℕ := first.foldr (· + ·) 0
  let v1 : List ℤ := ((first.zipIdx).flatMap fun q =>
      let i := q.2
      let later : ℤ := if i + 1 < l then (l : ℤ) - 1 - (i : ℤ) + (rho : ℤ) else 0
      let d : ℤ := (h : ℤ) + (i : ℤ) - later
      List.replicate q.1 d).zipIdx.map fun (q : ℤ × ℕ) =>
    let j : ℤ := q.2
    min ((p : ℤ) - 1) (j + max (min ((m : ℤ) - 1 - j) q.1) (q.1 - (c : ℤ)))
  let g := h + a
  let deficits : List ℕ := (second.zipIdx).flatMap fun q => List.replicate q.1 q.2
  let v2 : List ℤ := ((accum deficits 0).zipIdx).map fun (q : ℕ × ℕ) =>
    let k : ℕ := q.2
    let extra : ℕ := (q.1 + k) / (k + 1)
    let w : ℤ := max (((g + 1) / 2 : ℕ) : ℤ)
      (min ((g : ℤ) + (second.length : ℤ) - (b : ℤ) - (c : ℤ)) ((g : ℤ) + (extra : ℤ) - (c : ℤ)))
    min ((p : ℤ) - 1) ((m : ℤ) + (k : ℤ) + w)
  sortZ (v1 ++ v2)

/-- `core.py` `trydesc`: the descending test for saving `S`, for every partition. -/
def trydesc (τ : Tup) (S : ℤ) : Bool :=
  S ≤ 0 || (allgroups τ.s τ.P τ.l).all fun mp =>
    (plans mp.1 mp.2).any fun fs => (firstChoices fs.2).any fun bc =>
      let u : ℤ := max 0 (S - bc.1)
      decide (u < τ.P) &&
        let v := ranks τ.h τ.P τ.l τ.ρ fs.1 fs.2 bc.1 bc.2
        okL ((List.replicate τ.e (v.headD 0) ++ v).map (· - u))

/-- `core.py` `score`: the forced, ordinary, terminal and virtual scores `(f, g, v, v0)`. -/
def scr (τ : Tup) : ℤ × ℤ × ℤ × ℤ :=
  let g := formula τ
  let r := rates τ
  let f0 := g + 6 * r.1
  let f1 := if f0 < 8 then max f0 (g + 6 * (max (generic τ) (sp τ) : ℕ)) else f0
  let u := Int.fdiv (13 - g) 6
  let f := if f1 < 8 then
      (if trydesc τ u then max f1 (g + 6 * u)
       else if f1 < 6 ∧ trydesc τ (u - 1) then max f1 (g + 6 * u - 6) else f1)
    else f1
  let v := max (g + 6 * r.2.2) f
  let g0 := max (g + 6 * r.2.1) f
  let T := τ.h + τ.l + τ.ρ
  if τ.s = 2 ∧ τ.P = 2 ∧ τ.h = 0 ∧ T ≤ 2 ∧ τ.e ≤ 1 then
    let exc := T = 0 ∧ τ.e = 0 ∨ τ.e = 1 ∧ τ.l = 1
    (f, g0, max v (if exc then g + 6 else g + 12), g + 12)
  else if (τ.h, τ.s, τ.P, τ.e, τ.l, τ.ρ) = (1, 1, 1, 0, 0, 1) then (f, g0, v, g + 6)
  else (f, g0, v, v)

-- The list tests and their soundness (`okL_sound`) are in `SFLists.lean`.

end Scr

end SevenFifths
