import SFQueue

/-!
# Placements with initial holes, profiles, slopes and prices

The profile conventions of `source/zero/proof.tex` l.59–96 (also `source/cut/proof.tex` l.66–79,
`source/zero/placements.tex` l.38–46): a placement of a piece rooted at `ρ` with `q` initial
holes and guard set `Z` puts `ρ` at zero, the other vertices of `ρ`'s colour in `[q+1, q+X)` and
the vertices of the other colour in `[0, Y)`, injectively on each colour, with distinct edge sums
outside `Z`. Profiles are length functions `X Y : ℕ → ℕ` of the guard count `k = #Z`; slopes
with stars and prices (`source/zero/proof.tex` l.80–96) are kept apart in `Sl`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

section Fit

variable {V : Type*} [DecidableEq V] (par : V → V) (col : V → Bool)

/-- A placement with `q` initial holes and guards `Z` at lengths `(X, Y)`. -/
structure FitQ (S : Finset V) (ρ : V) (q : ℕ) (Z : Finset ℕ) (X Y : ℕ) (pos : V → ℕ) : Prop where
  root : pos ρ = 0
  inj : ∀ v ∈ S, ∀ w ∈ S, col v = col w → pos v = pos w → v = w
  mid : ∀ v ∈ S, col v = col ρ → v ≠ ρ → q + 1 ≤ pos v ∧ pos v < q + X
  lt2 : ∀ v ∈ S, col v ≠ col ρ → pos v < Y
  sums : ∀ v ∈ S, ∀ w ∈ S, v ≠ ρ → w ≠ ρ → pos v + pos (par v) = pos w + pos (par w) → v = w
  avoid : ∀ v ∈ S, v ≠ ρ → pos v + pos (par v) ∉ Z

/-- A profile restricted to the pairs `(q, Z)` satisfying `R`: lengths `(X #Z, Y #Z)`. -/
def ProfOn (R : ℕ → Finset ℕ → Prop) (S : Finset V) (ρ : V) (X Y : ℕ → ℕ) : Prop :=
  ∀ q Z, R q Z → ∃ pos, FitQ par col S ρ q Z (X #Z) (Y #Z) pos

/-- A plain profile: every `q ≥ 0` and every guard set. -/
def Prof (S : Finset V) (ρ : V) (X Y : ℕ → ℕ) : Prop :=
  ProfOn par col (fun _ _ => True) S ρ X Y

/-- A unit profile with bases `(A, B)`: lengths `(A + k, B + k)`. -/
def UProf (S : Finset V) (ρ : V) (A B : ℕ) : Prop := Prof par col S ρ (A + ·) (B + ·)

/-- Lengths `(X, Y)` at zero guards for every `q` (savings at `k = 0`). -/
def Zero (S : Finset V) (ρ : V) (X Y : ℕ) : Prop :=
  ProfOn par col (fun _ Z => Z = ∅) S ρ (fun _ => X) (fun _ => Y)

/-- Lengths `(X, Y)` at exactly one guard for every `q`. -/
def OneG (S : Finset V) (ρ : V) (X Y : ℕ) : Prop :=
  ProfOn par col (fun _ Z => #Z = 1) S ρ (fun _ => X) (fun _ => Y)

/-- The marker test at `(X, Y)` (`source/zero/placements.tex` l.42–45, `source/cut/proof.tex`
l.242–252): at zero guards and every `q`, lengths `(X+1, Y+1)` with some `y ≤ Y` used neither as
a second position nor as a sum, and all sums below `q + X + 1 + y`. -/
def Marker (S : Finset V) (ρ : V) (X Y : ℕ) : Prop :=
  ∀ q, ∃ pos y, y ≤ Y ∧ FitQ par col S ρ q ∅ (X + 1) (Y + 1) pos ∧
    (∀ v ∈ S, col v ≠ col ρ → pos v ≠ y) ∧
    ∀ v ∈ S, v ≠ ρ → pos v + pos (par v) ≠ y ∧ pos v + pos (par v) < q + X + 1 + y

/-- The four conclusions of `source/zero/placements.tex` l.56–65 at reference lengths `(X, Y)`. -/
inductive Concl | Y | M | XY | XX
  deriving DecidableEq

/-- The meaning of a conclusion at reference lengths `(X, Y)`. -/
def Concl.Holds (S : Finset V) (ρ : V) (X Y : ℕ) : Concl → Prop
  | .Y => Zero par col S ρ X (Y - 1)
  | .M => Marker par col S ρ X Y
  | .XY => Zero par col S ρ (X - 1) (Y - 1) ∧ OneG par col S ρ X (Y + 1)
  | .XX => Zero par col S ρ (X - 2) Y ∧ OneG par col S ρ X (Y + 1)

end Fit

/-! ### Allowances (`source/arc/proof.tex` §1, `source/cut/proof.tex` l.179–196) -/

theorem exists_allow (h : ℕ → ℕ) (Z : Finset ℕ) (y : ℕ) :
    ∃ L, y + h #(Z.filter (· < L)) ≤ L := by
  refine ⟨y + ∑ i ∈ range (#Z + 1), h i, ?_⟩
  have h1 : #(Z.filter (· < y + ∑ i ∈ range (#Z + 1), h i)) ≤ #Z := card_filter_le _ _
  have h2 : h #(Z.filter (· < y + ∑ i ∈ range (#Z + 1), h i)) ≤ ∑ i ∈ range (#Z + 1), h i :=
    single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
  omega

/-- The second length of the allowance variant: the least `L` with `L ≥ y + h #(Z ∩ [0, L))`. -/
noncomputable def allow (h : ℕ → ℕ) (Z : Finset ℕ) (y : ℕ) : ℕ := Nat.find (exists_allow h Z y)

/-- The arc allowance `h2 b = b - [b > 0]`. -/
def h2 (b : ℕ) : ℕ := b - 1

theorem allow_spec (h : ℕ → ℕ) (Z : Finset ℕ) (y : ℕ) :
    y + h #(Z.filter (· < allow h Z y)) ≤ allow h Z y :=
  Nat.find_spec (exists_allow h Z y)

theorem le_allow (h : ℕ → ℕ) (Z : Finset ℕ) (y : ℕ) : y ≤ allow h Z y :=
  le_trans (Nat.le_add_right _ _) (allow_spec h Z y)

theorem allow_empty (h : ℕ → ℕ) (h0 : h 0 = 0) (y : ℕ) : allow h ∅ y = y := by
  refine le_antisymm (Nat.find_min' _ ?_) (le_allow h ∅ y)
  simp [h0]

section Fit2

variable {V : Type*} [DecidableEq V] (par : V → V) (col : V → Bool)

/-- A raw profile with allowance `h`: second length `allow h Z (Y #Z)` (`source/arc/proof.tex`
l.77–164). -/
def ProfH (R : ℕ → Finset ℕ → Prop) (S : Finset V) (ρ : V) (X Y : ℕ → ℕ) (h : ℕ → ℕ) : Prop :=
  ∀ q Z, R q Z → ∃ pos, FitQ par col S ρ q Z (X #Z) (allow h Z (Y #Z)) pos

end Fit2

/-! ### Slopes and prices (`source/zero/proof.tex` l.80–96, `source/cut/proof.tex` l.89–107) -/

/-- Slopes `(c, d)` with stars `sc`, `sd`. -/
structure Sl where
  c : ℕ
  d : ℕ
  sc : Bool
  sd : Bool
  deriving DecidableEq

namespace Sl

/-- `a + c k`, less one for `k > 0` when starred. -/
def len (a c : ℕ) (s : Bool) (k : ℕ) : ℕ := a + c * k - (if s && 0 < k then 1 else 0)

def lenX (σ : Sl) (A : ℕ) : ℕ → ℕ := len A σ.c σ.sc
def lenY (σ : Sl) (B : ℕ) : ℕ → ℕ := len B σ.d σ.sd

def rank (σ : Sl) : ℕ := max σ.c σ.d

def swap (σ : Sl) : Sl := ⟨σ.d, σ.c, σ.sd, σ.sc⟩

/-- Positive slopes; a star only on a maximum of rank at least two; two stars only for
`W = (2*, 2*)`. -/
def Legal (σ : Sl) : Prop :=
  1 ≤ σ.c ∧ 1 ≤ σ.d ∧ (σ.sc = true → σ.c = σ.rank ∧ 2 ≤ σ.c) ∧
    (σ.sd = true → σ.d = σ.rank ∧ 2 ≤ σ.d) ∧ (σ.sc = true → σ.sd = true → σ.c = 2 ∧ σ.d = 2)

/-- The unit pair `(1, 1)`. -/
def IsUnit (σ : Sl) : Prop := σ.c = 1 ∧ σ.d = 1

/-- The price correction `γ`. -/
def gam (σ : Sl) : ℤ :=
  if σ.d < σ.c then (if σ.sc || σ.sd then -2 else 0)
  else if σ.c < σ.d then (if σ.sc || σ.sd then -4 else -2)
  else (if σ.sc || σ.sd then 1 else 3)

/-- The price `p = 12 r + γ`, and `p(2*, 2*) = 24`. -/
def price (σ : Sl) : ℤ := if σ.sc && σ.sd then 24 else 12 * (σ.rank : ℤ) + σ.gam

theorem lenX_zero (σ : Sl) (A : ℕ) : σ.lenX A 0 = A := by simp [lenX, len]
theorem lenY_zero (σ : Sl) (B : ℕ) : σ.lenY B 0 = B := by simp [lenY, len]

theorem swap_lenX (σ : Sl) (A : ℕ) : σ.swap.lenX A = σ.lenY A := rfl
theorem swap_lenY (σ : Sl) (B : ℕ) : σ.swap.lenY B = σ.lenX B := rfl

theorem price_ge (σ : Sl) (hl : σ.Legal) (hn : ¬ σ.IsUnit) : 20 ≤ σ.price := by
  obtain ⟨c, d, sc, sd⟩ := σ
  simp only [Legal, IsUnit, rank, price, gam] at hl hn ⊢
  have hr : 2 ≤ max c d := by omega
  have hr' : (2 : ℤ) ≤ ((max c d : ℕ) : ℤ) := by exact_mod_cast hr
  split_ifs <;> omega

/-- The price of `(1, 2*)`. -/
example : price ⟨1, 2, false, true⟩ = 20 := by decide
example : price ⟨1, 2, false, false⟩ = 22 := by decide
example : price ⟨2, 2, true, false⟩ = 25 := by decide
example : price ⟨2, 2, false, false⟩ = 27 := by decide
example : price ⟨2, 2, true, true⟩ = 24 := by decide

end Sl

/-! ### Basic lemmas -/

section Basic

variable {V : Type*} [DecidableEq V] {par : V → V} {col : V → Bool}

theorem FitQ.mono {S : Finset V} {ρ : V} {q : ℕ} {Z : Finset ℕ} {X Y X' Y' : ℕ} {pos : V → ℕ}
    (h : FitQ par col S ρ q Z X Y pos) (hX : X ≤ X') (hY : Y ≤ Y') :
    FitQ par col S ρ q Z X' Y' pos :=
  ⟨h.root, h.inj, fun v hv hc hvρ => ⟨(h.mid v hv hc hvρ).1, by have := (h.mid v hv hc hvρ).2; omega⟩,
    fun v hv hc => (h.lt2 v hv hc).trans_le hY, h.sums, h.avoid⟩

/-- Fewer guards. -/
theorem FitQ.anti {S : Finset V} {ρ : V} {q : ℕ} {Z Z' : Finset ℕ} {X Y : ℕ} {pos : V → ℕ}
    (h : FitQ par col S ρ q Z X Y pos) (hZ : Z' ⊆ Z) : FitQ par col S ρ q Z' X Y pos :=
  ⟨h.root, h.inj, h.mid, h.lt2, h.sums, fun v hv hvρ hz => h.avoid v hv hvρ (hZ hz)⟩

/-- Fewer initial holes: the first range `[q+1, q+X)` lies inside `[q'+1, q'+X+(q-q'))`. -/
theorem FitQ.lower {S : Finset V} {ρ : V} {q q' : ℕ} {Z : Finset ℕ} {X Y : ℕ} {pos : V → ℕ}
    (h : FitQ par col S ρ q Z X Y pos) (hq : q' ≤ q) :
    FitQ par col S ρ q' Z (X + (q - q')) Y pos :=
  ⟨h.root, h.inj, fun v hv hc hvρ => by have := h.mid v hv hc hvρ; omega, h.lt2, h.sums,
    h.avoid⟩

/-- A first-side vertex other than the root forces `X ≥ 2`. -/
theorem FitQ.two_le {S : Finset V} {ρ : V} {q : ℕ} {Z : Finset ℕ} {X Y : ℕ} {pos : V → ℕ}
    (h : FitQ par col S ρ q Z X Y pos) {v : V} (hv : v ∈ S) (hc : col v = col ρ) (hvρ : v ≠ ρ) :
    2 ≤ X := by
  have := h.mid v hv hc hvρ; omega

/-- Translation: shifting the two colours by `a` and `b` shifts every edge sum by `a + b`. -/
theorem sum_shift (pos : V → ℕ) (ρ : V) (a b : ℕ) {v : V} (hv : col (par v) ≠ col v) :
    let pos' := fun w => pos w + if col w = col ρ then a else b
    pos' v + pos' (par v) = pos v + pos (par v) + (a + b) := by
  intro pos'
  simp only [pos']
  by_cases h : col v = col ρ
  · have : col (par v) ≠ col ρ := fun h' => hv (h'.trans h.symm)
    simp [h, this]; omega
  · have : col (par v) = col ρ := by
      revert hv h; cases col (par v) <;> cases col v <;> cases col ρ <;> simp
    simp [h, this]; omega

theorem ProfOn.mono {R R' : ℕ → Finset ℕ → Prop} {S : Finset V} {ρ : V} {X Y X' Y' : ℕ → ℕ}
    (h : ProfOn par col R S ρ X Y) (hR : ∀ q Z, R' q Z → R q Z) (hX : ∀ k, X k ≤ X' k)
    (hY : ∀ k, Y k ≤ Y' k) : ProfOn par col R' S ρ X' Y' := fun q Z hqZ => by
  obtain ⟨pos, hp⟩ := h q Z (hR q Z hqZ)
  exact ⟨pos, hp.mono (hX _) (hY _)⟩

theorem Prof.zero {S : Finset V} {ρ : V} {X Y : ℕ → ℕ} (h : Prof par col S ρ X Y) :
    Zero par col S ρ (X 0) (Y 0) := fun q Z hZ => by
  subst hZ; exact h q ∅ trivial

theorem Prof.oneG {S : Finset V} {ρ : V} {X Y : ℕ → ℕ} (h : Prof par col S ρ X Y) :
    OneG par col S ρ (X 1) (Y 1) := fun q Z hZ => by
  obtain ⟨pos, hp⟩ := h q Z trivial
  exact ⟨pos, by rw [hZ] at hp; exact hp⟩

/-- Padding the guard set: a superset of size `k ≥ #Z` exists. -/
theorem exists_superset (Z : Finset ℕ) {k : ℕ} (hk : #Z ≤ k) : ∃ Z', Z ⊆ Z' ∧ #Z' = k := by
  set M := Z.sup id + 1
  refine ⟨Z ∪ Ico M (M + (k - #Z)), subset_union_left, ?_⟩
  rw [card_union_of_disjoint, Nat.card_Ico]
  · omega
  · refine disjoint_left.2 fun z hz hz' => ?_
    have h1 : z ≤ Z.sup id := le_sup (f := id) hz
    have := (mem_Ico.1 hz').1
    omega

/-- Guard padding: a profile at any `k ≥ #Z` serves the guard set `Z`. -/
theorem Prof.pad {S : Finset V} {ρ : V} {X Y : ℕ → ℕ} (h : Prof par col S ρ X Y) (q : ℕ)
    (Z : Finset ℕ) {k : ℕ} (hk : #Z ≤ k) : ∃ pos, FitQ par col S ρ q Z (X k) (Y k) pos := by
  obtain ⟨Z', hZ', hc⟩ := exists_superset Z hk
  obtain ⟨pos, hp⟩ := h q Z' trivial
  rw [hc] at hp
  exact ⟨pos, hp.anti hZ'⟩

theorem ProfH.of_prof {R : ℕ → Finset ℕ → Prop} {S : Finset V} {ρ : V} {X Y : ℕ → ℕ}
    (h : ProfOn par col R S ρ X Y) (hh : ℕ → ℕ) : ProfH par col R S ρ X Y hh := fun q Z hqZ => by
  obtain ⟨pos, hp⟩ := h q Z hqZ
  exact ⟨pos, hp.mono le_rfl (le_allow _ _ _)⟩

end Basic

/-! ### Reflection at the original root: `F ≤ f` (`source/zero/proof.tex` l.69–74) -/

section Reflect

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A placement of the whole tree at `q = 0`, `Z = ∅` gives `PosOK` for the root's colour class
(only distinct sums are asked for, so no reflection of positions is needed). -/
theorem posOK_of_fitQ (T : RTree V) (col : V → Bool) {X Y : ℕ} {pos : V → ℕ}
    (h : FitQ T.par col univ T.root 0 ∅ X Y pos) (hX : 1 ≤ X) :
    PosOK T (univ.filter fun v => col v = col T.root) pos X Y where
  inj v w hvw hp := by
    have hc : col v = col w := by
      simp only [mem_filter, mem_univ, true_and] at hvw
      revert hvw; cases col v <;> cases col w <;> cases col T.root <;> simp
    exact h.inj v (mem_univ _) w (mem_univ _) hc hp
  ltA v hv := by
    have hc : col v = col T.root := by simpa using hv
    by_cases hvr : v = T.root
    · rw [hvr, h.root]; omega
    · have := h.mid v (mem_univ _) hc hvr; omega
  ltB v hv := h.lt2 v (mem_univ _) (by simpa using hv)
  sums v w hv hw hs := h.sums v (mem_univ _) w (mem_univ _) hv hw hs

/-- The colour class of the root is a proper class. -/
theorem rootClass_proper (T : RTree V) (col : V → Bool)
    (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) :
    ∀ v, v ≠ T.root → (T.par v ∈ univ.filter (fun w => col w = col T.root) ↔
      v ∉ univ.filter (fun w => col w = col T.root)) := by
  intro v hv
  have := hcol v hv
  simp only [mem_filter, mem_univ, true_and]
  revert this; cases col (T.par v) <;> cases col v <;> cases col T.root <;> simp

end Reflect

/-! ### Literal shapes (parent words of `source/zeroforest/proof.tex` l.31–33) -/

section Shapes

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `desc u` is the tree of the parent word `w`: vertex `i + 1` has parent `w[i] ≤ i`, vertex `0`
is `u`. -/
def IsShape (T : RTree V) (u : V) (w : List ℕ) : Prop :=
  ∃ f : ℕ → V, f 0 = u ∧ Set.InjOn f (range (w.length + 1) : Set ℕ) ∧
    T.desc u = (range (w.length + 1)).image f ∧
    ∀ i < w.length, T.par (f (i + 1)) = f (w.getD i 0)

theorem IsShape.card {T : RTree V} {u : V} {w : List ℕ} (h : IsShape T u w) :
    #(T.desc u) = w.length + 1 := by
  obtain ⟨f, -, hinj, hd, -⟩ := h
  rw [hd, card_image_of_injOn (by simpa using hinj), card_range]

/-- The unit shapes `P`, `K` and the five members of `C` (`source/zero/proof.tex` l.130–140,
`source/zeroforest/proof.tex` l.39–48). -/
inductive Shp | P | K | Kt | KT | Ke | B | D
  deriving DecidableEq

namespace Shp

/-- Parent words, `source/zeroforest/proof.tex` l.41–47. -/
def word : Shp → List ℕ
  | P => [0, 1, 2]
  | K => [0, 1, 1, 2, 3]
  | Kt => [0, 0, 2, 2, 3, 4]
  | KT => [0, 1, 1, 1, 3, 4]
  | Ke => [0, 1, 1, 2, 3, 3]
  | B => [0, 0, 1, 1, 2, 5]
  | D => [0, 1, 2, 2, 3, 4]

/-- Column I bases. -/
def A1 : Shp → ℕ
  | P => 2 | K => 4 | Kt => 4 | KT => 5 | Ke => 4 | B => 5 | D => 5
def B1 : Shp → ℕ
  | P => 2 | K => 3 | Kt => 4 | KT => 3 | Ke => 4 | B => 3 | D => 3

/-- Column II bases. -/
def A2 : Shp → ℕ
  | P => 2 | K => 3 | Kt => 3 | KT => 4 | Ke => 3 | B => 4 | D => 4
def B2 : Shp → ℕ
  | P => 2 | K => 4 | Kt => 5 | KT => 4 | Ke => 5 | B => 4 | D => 4

/-- The ordinary bases of `source/cut/proof.tex` l.460–475 (with `(4,4)` for `B`, as in
`source/zero/placements.tex` l.49–50). -/
def A0 : Shp → ℕ
  | P => 2 | K => 4 | Kt => 4 | KT => 5 | Ke => 4 | B => 4 | D => 4
def B0 : Shp → ℕ
  | P => 2 | K => 3 | Kt => 4 | KT => 3 | Ke => 4 | B => 4 | D => 4

/-- Compact bases, valid with at least one initial hole (`source/cut/proof.tex` l.460–475). -/
def Ac : Shp → ℕ
  | P => 2 | K => 3 | Kt => 3 | KT => 4 | Ke => 3 | B => 4 | D => 4
def Bc : Shp → ℕ
  | P => 2 | K => 3 | Kt => 4 | KT => 3 | Ke => 4 | B => 3 | D => 3

/-- Credits `δ`, `source/zero/proof.tex` l.143–149. -/
def credit : Shp → ℤ
  | K => -2 | _ => 0

/-- Members of `C`. -/
def IsC : Shp → Prop
  | P => False | K => False | _ => True

theorem card_word (κ : Shp) : κ.word.length + 1 = if κ = P then 4 else if κ = K then 6 else 7 := by
  cases κ <;> rfl

theorem A1_B1 (κ : Shp) : κ.A1 + κ.B1 = if κ = P then 4 else if κ = K then 7 else 8 := by
  cases κ <;> rfl

end Shp

/-- The 26 units of `E` with their widths (`source/zero/placements.tex` l.95–104): the eighteen
rows of `source/zerox/proof.tex` l.88–108 (words translated to parent words), a new root over
`P` or a member of `C` at `(1 + b, a)` with the ordinary bases `(a, b)`, a new root with a leaf
and a `K` child at `(4, 5)`, and the short tree `K` with a further `K` child at `(6, 9)`.
Generated and checked (`2n + 2μ - 6 f₀ ≥ 14`) by `work/eshapes.py`. -/
def Elist : List (List ℕ × ℕ × ℕ) :=
  [([0, 0, 2, 3], 2, 3), ([0, 1, 1, 3], 3, 2), ([0, 1, 2, 2], 2, 3),
   ([0, 0, 2, 2, 0, 5, 6], 5, 4), ([0, 1, 1, 1, 0, 5, 6], 6, 3), ([0, 1, 0, 3, 3, 5, 5], 5, 4),
   ([0, 1, 0, 3, 0, 5, 6], 5, 4), ([0, 0, 0, 3, 4, 3, 6], 3, 6), ([0, 0, 2, 2, 4, 2, 6], 4, 5),
   ([0, 1, 1, 1, 4, 1, 6], 5, 4), ([0, 0, 2, 3, 2, 5, 5], 3, 6), ([0, 1, 1, 3, 1, 5, 5], 4, 5),
   ([0, 1, 2, 1, 4, 4, 4], 3, 6), ([0, 1, 2, 2, 1, 5, 5], 3, 6), ([0, 1, 2, 0, 4, 5], 4, 4),
   ([0, 1, 2, 1, 4, 1, 6], 4, 5), ([0, 1, 2, 1, 4, 1, 6, 1, 8, 8], 5, 8),
   ([0, 1, 2, 1, 4, 1, 6, 1, 8, 1, 10, 1, 12], 7, 10),
   ([0, 1, 2, 3], 3, 2), ([0, 1, 1, 3, 3, 4, 5], 5, 4), ([0, 1, 2, 2, 2, 4, 5], 4, 5),
   ([0, 1, 2, 2, 3, 4, 4], 5, 4), ([0, 1, 1, 2, 2, 3, 6], 5, 4), ([0, 1, 2, 3, 3, 4, 5], 5, 4),
   ([0, 0, 2, 3, 3, 4, 5], 4, 5), ([0, 1, 2, 1, 4, 0, 6, 7, 7, 8, 9], 6, 9)]

/-- `desc u` is a unit of `E` with widths `(A, B)`. -/
def IsE (T : RTree V) (u : V) (A B : ℕ) : Prop := ∃ e ∈ Elist, IsShape T u e.1 ∧ A = e.2.1 ∧ B = e.2.2

end Shapes

end SevenFifths
