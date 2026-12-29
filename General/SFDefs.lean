import PairedSurplus

/-!
# Seven fifths: basic definitions

Marks on a rooted tree (`source/zero/proof.tex` l.49–52, `source/cut/proof.tex` l.42–46) and
position data on the two sides of the bipartition.
-/

open Finset PairedSurplus

namespace PairedSurplus.RTree

variable {V : Type*} [Fintype V] [DecidableEq V]

variable (T : RTree V)

/-- Vertices exactly `k` levels below `u`. -/
def lvl : ℕ → V → Finset V
  | 0, u => {u}
  | k + 1, u => (lvl k u).biUnion T.ch

/-- `u` is a leaf. -/
def IsLeaf (u : V) : Prop := T.ch u = ∅

/-- `u` has height at least `k`. -/
def HtGe (k : ℕ) (u : V) : Prop := (T.lvl k u).Nonempty

/-- The marks of the paper: a grandchild that is a leaf or whose only child is a leaf, or height
exactly three with a single nonleaf child and at most one leaf child. -/
def Marked (u : V) : Prop :=
  (∃ w ∈ T.gch u, T.ch w = ∅ ∨ ∃ x, T.ch w = {x} ∧ T.ch x = ∅) ∨
  (T.HtGe 3 u ∧ ¬ T.HtGe 4 u ∧ #((T.ch u).filter fun c => T.ch c ≠ ∅) = 1 ∧
    #((T.ch u).filter fun c => T.ch c = ∅) ≤ 1)

open Classical in
/-- Number of marks. -/
noncomputable def mu : ℕ := #(univ.filter T.Marked)

end PairedSurplus.RTree

namespace SevenFifths

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Position data for a leaf-rooted tree: injective on each side `A`, `Aᶜ`, bounded by `LA`, `LB`,
with distinct sums across edges. These are exactly the hypotheses of `labelling_of_pos`. -/
structure PosOK (T : RTree V) (A : Finset V) (pos : V → ℕ) (LA LB : ℕ) : Prop where
  inj : ∀ v w, (v ∈ A ↔ w ∈ A) → pos v = pos w → v = w
  ltA : ∀ v ∈ A, pos v < LA
  ltB : ∀ v, v ∉ A → pos v < LB
  sums : ∀ v w, v ≠ T.root → w ≠ T.root →
    pos v + pos (T.par v) = pos w + pos (T.par w) → v = w

end SevenFifths
