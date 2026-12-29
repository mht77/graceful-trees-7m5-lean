import SFLocal

/-!
# Local tuples, savings and the continuation slot

Vocabulary for the decomposition of `local_menu` and `terminal` (NOTES "Menu/terminal
decomposition"):
* `Tup` and `tupOf`: the parameters `(h, s, P, e, ℓ, ρ, t)` of a short tree
  (`source/cut/proof.tex` l.254–266, `source/zero/scores.tex` l.12–19);
* `Kind`, `Sav`: what a saving provides (forced / ordinary continuation charge, terminal unit,
  virtual member), at the widths `(A, B)` of `source/zero/scores.tex` l.25;
* `SlotFit`, `Slot`: a short-tree placement leaving a slot for the continuation
  (`source/deeper/proof.tex` l.455–488, 600–613; `source/arc/proof.tex` l.545–554);
* the tables `GD`, `Ent`, `TEnt` (data in `SFTable.lean`).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- The local tuple `(h, s, P, e, ℓ, ρ, t)`. -/
structure Tup where
  h : ℕ
  s : ℕ
  P : ℕ
  e : ℕ
  l : ℕ
  ρ : ℕ
  t : ℕ
  deriving DecidableEq, Repr

namespace Tup

/-- Bare grandchildren. -/
def T (τ : Tup) : ℕ := τ.h + τ.l + τ.ρ
/-- Parents. -/
def L (τ : Tup) : ℕ := τ.h + τ.s
/-- Leaves at centres. -/
def D (τ : Tup) : ℕ := τ.P + τ.e
def M (τ : Tup) : ℕ := τ.h + τ.P
def E (τ : Tup) : ℕ := τ.t + τ.l + τ.ρ + τ.e
/-- Number of vertices of the short tree. -/
def n0 (τ : Tup) : ℕ := 1 + τ.s + 2 * τ.M + τ.E
/-- The lower bound `η` on the mark at the root. -/
def eta (τ : Tup) : ℕ := if 0 < τ.T ∨ τ.e < τ.P then 1 else 0
/-- First width for first saving `b`. -/
def wA (τ : Tup) (b : ℕ) : ℕ := τ.T + τ.L + τ.P - b
/-- Second width for saving `S` and first saving `b`. -/
def wB (τ : Tup) (S b : ℕ) : ℕ := τ.t + τ.L + τ.D + τ.P + b - 1 - S
/-- The score `d = 2 + 2η - 2s + 2(E - M) + 6S` (`source/zero/scores.tex` l.18). -/
def score (τ : Tup) (η S : ℕ) : ℤ := 2 + 2 * (η : ℤ) - 2 * τ.s + 2 * ((τ.E : ℤ) - τ.M) + 6 * S

/-- The tuple with `t'` direct leaves. -/
def wt (τ : Tup) (t' : ℕ) : Tup := ⟨τ.h, τ.s, τ.P, τ.e, τ.l, τ.ρ, t'⟩
/-- The tuple without direct leaves. -/
def zt (τ : Tup) : Tup := τ.wt 0

theorem eta_le (τ : Tup) : τ.eta ≤ 1 := by unfold eta; split_ifs <;> omega

end Tup

/-- Validity of a tuple read from a tree: every height-two parent has a centre, `ℓ ≤ s`, and
without height-two parents there are no centres; extra bare grandchildren need a parent with
bare children. -/
def Valid (τ : Tup) : Prop :=
  τ.s ≤ τ.P ∧ τ.l ≤ τ.s ∧ (τ.s = 0 → τ.P = 0 ∧ τ.e = 0) ∧ (τ.h + τ.l = 0 → τ.ρ = 0)

/-- Group and score of a listed continuation tuple (`source/zero/placements.tex` l.21–37). -/
inductive GD | R2 | R4 | R6 | F2 | F4 | F6 | G4 | G6 | V4 | V6 | J2 | J4 | J6
  deriving DecidableEq, Repr

namespace GD

def g : GD → Grp
  | R2 | R4 | R6 => .R | F2 | F4 | F6 => .F | G4 | G6 => .G | V4 | V6 => .V | J2 | J4 | J6 => .J

def d : GD → ℤ
  | R2 | F2 | J2 => 2 | R4 | F4 | G4 | V4 | J4 => 4 | R6 | F6 | G6 | V6 | J6 => 6

theorem d_range (c : GD) : 2 ≤ c.d ∧ c.d ≤ 6 := by cases c <;> decide
theorem gv (c : GD) : c.g = .G ∨ c.g = .V → 4 ≤ c.d := by cases c <;> decide
theorem not_big (c : GD) : c.g ≠ .Og ∧ c.g ≠ .Vg := by cases c <;> decide

end GD

/-- A continuation table entry: tuple, group and score, retained widths `(a, b) = (A+1, B+1)`. -/
structure Ent where
  τ : Tup
  c : GD
  w : List (ℕ × ℕ)

/-- Terminal score codes `-2, 0, 2`. -/
inductive TD | m2 | z0 | p2
  deriving DecidableEq, Repr

/-- A terminal table entry; at score two with its widths `(A, B)`. -/
structure TEnt where
  τ : Tup
  c : TD
  w : Option (ℕ × ℕ)

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

/-- Children of height exactly one. -/
noncomputable def hch (u : V) : Finset V := (T.ch u).filter fun c => T.HtGe 1 c ∧ ¬ T.HtGe 2 c
/-- Children of height exactly two. -/
noncomputable def sch (u : V) : Finset V := (T.ch u).filter fun c => T.HtGe 2 c ∧ ¬ T.HtGe 3 c
/-- Grandchildren in the short tree. -/
noncomputable def gS (u : V) : Finset V := ((T.ch u).filter fun c => ¬ T.HtGe 3 c).biUnion T.ch
/-- Bare grandchildren (leaves). -/
noncomputable def bareG (u : V) : Finset V := (gS T u).filter fun w => T.ch w = ∅
/-- Centres (nonleaf grandchildren). -/
noncomputable def cents (u : V) : Finset V := (gS T u).filter fun w => T.ch w ≠ ∅
/-- Mixed height-two parents (a bare child and a centre). -/
noncomputable def mixd (u : V) : Finset V := (sch T u).filter fun c => ∃ w ∈ T.ch c, T.ch w = ∅

/-- The tuple of the short tree at `u`. -/
noncomputable def tupOf (u : V) : Tup :=
  ⟨#(hch T u), s2 T u, #(cents T u), #((cents T u).biUnion T.ch) - #(cents T u), #(mixd T u),
    #(bareG T u) - #(hch T u) - #(mixd T u), tLv T u⟩

/-- Number of centres under mixed parents (used only by the two partition-dependent tuples
`(1,3,5,0,1,0,0)`, `(0,3,6,0,1,0,0)` of `source/zero/scores.tex` l.168–172). -/
noncomputable def mixC (u : V) : ℕ := #((mixd T u).biUnion fun c => (T.ch c).filter (T.ch · ≠ ∅))

/-- Some pure height-two parent has exactly two centres (same use as `mixC`). -/
noncomputable def pure2 (u : V) : Bool :=
  decide (∃ c ∈ sch T u, c ∉ mixd T u ∧ #(T.ch c) = 2)

/-- What a saving provides at widths `(A, B)` (`source/zero/proof.tex` l.114–124,
`source/cut/proof.tex` l.270–292): a forced or ordinary continuation charge at `(A + 1, B + 1)`,
a terminal unit profile of the short tree, or a virtual member. -/
inductive Kind | forced | ord | term | virt
  deriving DecidableEq

def Sav (u : V) : Kind → ℕ → ℕ → Prop
  | .forced, A, B => Cont T col u (fun _ => True) true (A + 1) (B + 1)
  | .ord, A, B => Cont T col u (fun _ => True) false (A + 1) (B + 1)
  | .term, A, B => UProf T.par col (shortT T u) u A B
  | .virt, A, B => Virt T col u (A + 1) (B + 1)

end Tree

section Slot

variable {V : Type*} [DecidableEq V] (par : V → V) (col : V → Bool)

/-- A placement of a short tree leaving the slot `y` for the continuation
(`source/deeper/proof.tex` l.455–488, 600–613): first positions in `[q+1, W)`, second positions
at most `y + λ` and different from `y`, all sums below `W + y` and outside `Z ∪ {y}`, `y ∉ Z`.
With `i = #(Z ∩ [0, W + y))` guards spent: `W ≤ q + a + i`, `y + λ ≤ b + i`; a forced slot has
`λ ≥ 1` initial holes for the continuation. -/
def SlotFit (S : Finset V) (ρ : V) (q : ℕ) (Z : Finset ℕ) (a b : ℕ) (forced : Bool) : Prop :=
  ∃ (pos : V → ℕ) (y W lam : ℕ), q + 1 ≤ W ∧
    FitQ par col S ρ q (insert y Z) (W - q) (y + lam + 1) pos ∧
    (∀ v ∈ S, col v ≠ col ρ → pos v ≠ y) ∧
    (∀ v ∈ S, v ≠ ρ → pos v + pos (par v) < W + y) ∧ y ∉ Z ∧
    W ≤ q + a + #(Z.filter (· < W + y)) ∧ y + lam ≤ b + #(Z.filter (· < W + y)) ∧
    (forced = true → 1 ≤ lam)

/-- A slot at every `q` and every guard set. -/
def Slot (S : Finset V) (ρ : V) (a b : ℕ) (forced : Bool) : Prop :=
  ∀ q Z, SlotFit par col S ρ q Z a b forced

end Slot

end SevenFifths
