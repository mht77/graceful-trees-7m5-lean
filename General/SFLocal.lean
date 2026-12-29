import SFProfile

/-!
# Local data at a vertex of `J`

Definitions shared by the joins (`SFJoin.lean`) and Lemma `ind` (`SFInd.lean`): members, short
tree, pieces, scores, charges, chains (raw unit-slope prefixes), and the screen package `Menu`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Local data at `u ∈ J` (`source/zero/proof.tex` l.98–126, `source/zero/scores.tex` l.12–30) -/

section Local

open Classical

variable (T : RTree V) (col : V → Bool)

/-- Members: the children in `J`. -/
noncomputable def memb (u : V) : Finset V := (T.ch u).filter (T.HtGe 3)

/-- The short tree: `u` and the branches of its children outside `J`. -/
noncomputable def shortT (u : V) : Finset V :=
  insert u (((T.ch u).filter fun c => ¬ T.HtGe 3 c).biUnion T.desc)

/-- The short tree together with the branches of the members in `W`. -/
noncomputable def piece (u : V) (W : Finset V) : Finset V := shortT T u ∪ W.biUnion T.desc

/-- `n₀`, the number of vertices of the short tree. -/
noncomputable def n0 (u : V) : ℕ := #(shortT T u)

/-- `s`, the number of children of height exactly two. -/
noncomputable def s2 (u : V) : ℕ := #((T.ch u).filter fun c => T.HtGe 2 c ∧ ¬ T.HtGe 3 c)

/-- `t`, the number of leaf children. -/
noncomputable def tLv (u : V) : ℕ := #((T.ch u).filter fun c => T.ch c = ∅)

/-- A bare initial tree (`s = h = 0`): every non-member child is a leaf. -/
def JType (u : V) : Prop := ∀ c ∈ T.ch u, ¬ T.HtGe 3 c → T.ch c = ∅

/-- The local score `d = Q₀ - 6C` with `Q₀ = 2n₀ + 2(s + η)` and charge `C = a + b - n₀`, where
`(a, b) = (A + 1, B + 1)` are the widths shifted by the joining edge (zero l.98–107, scores
l.12–19). -/
noncomputable def sc (u : V) (a b η : ℕ) : ℤ :=
  2 * (n0 T u : ℤ) + 2 * ((s2 T u : ℤ) + η) - 6 * ((a : ℤ) + b - n0 T u)

def isP (x : V) : Prop := IsShape T x Shp.P.word
def isK (x : V) : Prop := IsShape T x Shp.K.word
/-- A member of `C` with its shape. -/
def isC (x : V) (κ : Shp) : Prop := κ.IsC ∧ IsShape T x κ.word

/-- Guard sets with at least one guard (prefixes are used only at positive guard count,
zero l.117–119); with `ex`, also excluding `q = 0, Z = {2}` (fifth L19, l.1253–1305). -/
def posR (ex : Bool) : ℕ → Finset ℕ → Prop :=
  fun q Z => 1 ≤ #Z ∧ (ex = true → ¬ (q = 0 ∧ Z = {2}))

/-- The arc allowance `h2`, or the enlarged allowance `id` (cut l.179–196). -/
def enH (en : Bool) : ℕ → ℕ := if en then id else h2

/-- The substitute for the excluded pair `q = 0, Z = {2}` of the path-first prefix
(`source/fifth/proof.tex` l.1296–1303): either the ordinary placement there, or (with `Y ≥ 1`) a
placement at `q = 0` with guard `{1}`, lengths `(X + 1, Y + 2)`, second position `1` unused and all
sums below `X + 2` (the next member then starts at `1` and `X + 1` with one initial hole). -/
def PathAlt (u : V) (W : Finset V) (X Y : ℕ) (en : Bool) : Prop :=
  (∃ pos, FitQ T.par col (piece T u W) u 0 {2} (X + 1) (allow (enH en) {2} (Y + 1)) pos) ∨
  (1 ≤ Y ∧ ∃ pos, FitQ T.par col (piece T u W) u 0 {1} (X + 1) (Y + 2) pos ∧
    (∀ v ∈ piece T u W, col v ≠ col u → pos v ≠ 1) ∧
    ∀ v ∈ piece T u W, v ≠ u → pos v + pos (T.par v) < X + 2)

/-- A raw unit-slope profile of the prefix `piece u W` at positive guard count
(`source/arc/proof.tex` §1); with `ex`, also the substitute `PathAlt`. -/
def Chain (ex : Bool) (u : V) (W : Finset V) (X Y : ℕ) (en : Bool) : Prop :=
  ProfH T.par col (posR ex) (piece T u W) u (X + ·) (Y + ·) (enH en) ∧
    (ex = true → PathAlt T col u W X Y en)

/-- A raw unit-slope profile of `piece u W` at every guard count. -/
def ChainAll (u : V) (W : Finset V) (X Y : ℕ) (en : Bool) : Prop :=
  ProfH T.par col (fun _ _ => True) (piece T u W) u (X + ·) (Y + ·) (enH en)

/-- Charge semantics with a continuation (zero l.109–116, scores l.24): any member `x` with
`ok x` and a legal profile of slopes `σ` and bases `(A₁, B₁)` combines with the short tree to
bases `(a + B₁, b + A₁)`, slopes transposed, all stars retained. A forced charge supplies an
initial hole: the member's profile is needed only for `q ≥ 1`. -/
def Cont (u : V) (ok : V → Prop) (forced : Bool) (a b : ℕ) : Prop :=
  ∀ x ∈ memb T u, ok x → ∀ (σ : Sl) (A1 B1 : ℕ), σ.Legal →
    ProfOn T.par col (fun q _ => forced = true → 1 ≤ q) (T.desc x) x (σ.lenX A1) (σ.lenY B1) →
    Prof T.par col (piece T u {x}) u (σ.swap.lenX (a + B1)) (σ.swap.lenY (b + A1))

/-- A virtual member (zero l.117–122): the short tree alone as a unit of bases `(a-1, b-1)`
(cost `C - 2`), needed only at positive guard count, with the arc allowance. -/
def Virt (u : V) (a b : ℕ) : Prop := Chain T col false u ∅ (a - 1) (b - 1) false

/-- The kinds of local data of [L]: large ordinary or virtual score (`Og`, `Vg`), and the groups
`R, F, G, V, J` of `source/zero/placements.tex` l.21–37. -/
inductive Grp | Og | Vg | R | F | G | V | J
  deriving DecidableEq

/-- The charge of each kind: forced in `R, F`; virtual in `Vg, V`; ordinary otherwise (`J`
is the bare charge `C = 0`). -/
def Chg (u : V) (g : Grp) (a b : ℕ) : Prop :=
  match g with
  | .R | .F => Cont T col u (fun _ => True) true a b
  | .Vg | .V => Virt T col u a b
  | .Og | .G | .J => Cont T col u (fun _ => True) false a b

/-- Widths `(a, b)` realising the charge of kind `g` with score `d`; `η ≤ [u marked]`.
In `J`: `A = 0`, `B = t - 1`, `d = 2 + 2t` (scores l.209–211, zero l.124–125). Virtual widths
have `A ≥ 1`, `B ≥ 0` (the short tree has vertices on both sides), and `A ≥ 2` in `V` (zero
l.411–413; checked on all 44 tuples with `width.cat`). -/
def Base (u : V) (g : Grp) (d : ℤ) (a b : ℕ) : Prop :=
  ∃ η : ℕ, η ≤ 1 ∧ (η = 1 → T.Marked u) ∧ d = sc T u a b η ∧ Chg T col u g a b ∧
    (g = .J → a = 1 ∧ b = tLv T u ∧ JType T u ∧ d = 2 + 2 * (tLv T u : ℤ)) ∧
    (g = .V → 3 ≤ a) ∧ (g = .Vg → 2 ≤ a) ∧ (g = .V ∨ g = .Vg → 1 ≤ b)

/-- The screen-defined local package at `u ∈ J` with members: the alternatives of [L]
(`source/zero/scores.tex` Lemma, l.31–53, and l.197–212) with their groups and scores, and every
placement fact of [P] (`source/zero/placements.tex` Thm 1, 2, l.67–110) and of [F] L16 used by
Lemma `ind`, each at widths realising the same charge. Reference lengths are those of
placements (1): `X = A + Σ (1 + Bᵢ)`, `Y = B + Σ (1 + Aᵢ)`, i.e. `a - 1 + Σ (1 + Bᵢ)`. -/
structure Menu (u : V) (g : Grp) (d : ℤ) : Prop where
  base : ∃ a b, Base T col u g d a b
  even : Even d
  big : g = .Og ∨ g = .Vg → 8 ≤ d
  small : g ≠ .Og → g ≠ .Vg → 2 ≤ d ∧ d ≤ 6
  gv : g = .G ∨ g = .V → 4 ≤ d
  /-- `F` at `d = 2`: a first `P` saves one (zero l.215–218, fifth L16 l.1061–1163). -/
  pathF : g = .F → d = 2 → ∀ x ∈ memb T u, isP T x →
    ∃ a b, Base T col u g d a b ∧ UProf T.par col (piece T u {x}) u (a + 1) (b + 2)
  /-- [P] Thm 1(1): `R`, `d = 2`, a single `P` admits `(X - 1, Y)` at `k = 0`. -/
  redR : g = .R → d = 2 → ∀ x, memb T u = {x} → isP T x →
    ∃ a b, Base T col u g d a b ∧ Zero T.par col (piece T u {x}) u (a + 1) (b + 2)
  /-- [P] Thm 1(1): `R`, `d = 2`, `P^r` (`r ≥ 2`) admits XY. -/
  xyR : g = .R → d = 2 → (∀ x ∈ memb T u, isP T x) → 2 ≤ #(memb T u) →
    ∃ a b, Base T col u g d a b ∧ Concl.XY.Holds T.par col (piece T u (memb T u)) u
      (a + 3 * #(memb T u) - 1) (b + 3 * #(memb T u) - 1)
  /-- [P] Thm 1(1): `R`, `d = 2`, `K P^r` (`r ≥ 1`, `K` compact `(3,3)`) admits Y. -/
  kpR : g = .R → d = 2 → ∀ k ∈ memb T u, isK T k → (∀ x ∈ memb T u, x ≠ k → isP T x) →
    2 ≤ #(memb T u) → ∃ a b, Base T col u g d a b ∧
      Concl.Y.Holds T.par col (piece T u (memb T u)) u (a + 3 * #(memb T u))
        (b + 3 * #(memb T u))
  /-- [P] Thm 1(2): `R` at `d = 2, 4`: `P^r` (`r ≥ 1`) admits M. -/
  mR : g = .R → (d = 2 ∨ d = 4) → ∀ W ⊆ memb T u, W.Nonempty → (∀ x ∈ W, isP T x) →
    ∃ a b, Base T col u g d a b ∧ Marker T.par col (piece T u W) u (a + 3 * #W - 1) (b + 3 * #W - 1)
  /-- [P] Thm 1(2): every group at `d = 4, 6`: `P^r` (`r ≥ 2`) admits Y. -/
  yP : (d = 4 ∨ d = 6) → (∀ x ∈ memb T u, isP T x) → 2 ≤ #(memb T u) →
    ∃ a b, Base T col u g d a b ∧ Concl.Y.Holds T.par col (piece T u (memb T u)) u
      (a + 3 * #(memb T u) - 1) (b + 3 * #(memb T u) - 1)
  /-- [P] Thm 1(2): every group at `d = 4`: `P^r` (`r ≥ 1`) admits M. -/
  mP : d = 4 → ∀ W ⊆ memb T u, W.Nonempty → (∀ x ∈ W, isP T x) →
    ∃ a b, Base T col u g d a b ∧ Marker T.par col (piece T u W) u (a + 3 * #W - 1) (b + 3 * #W - 1)
  /-- [P] Thm 1(3): `V` with one actual member in `{P} ∪ C` admits Y (ordinary widths). -/
  yV1 : g = .V → ∀ x (κ : Shp), memb T u = {x} → IsShape T x κ.word → κ ≠ .K →
    ∃ a b, Base T col u g d a b ∧ Concl.Y.Holds T.par col (piece T u {x}) u (a + κ.B0) (b + κ.A0)
  /-- [P] Thm 1(3): `G` with two members in `{P} ∪ C` admits Y (ordinary widths). -/
  yG2 : g = .G → ∀ x y (κ κ' : Shp), x ≠ y → memb T u = {x, y} → IsShape T x κ.word →
    IsShape T y κ'.word → κ ≠ .K → κ' ≠ .K →
    ∃ a b, Base T col u g d a b ∧ Concl.Y.Holds T.par col (piece T u {x, y}) u
      (a + 1 + κ.B0 + κ'.B0) (b + 1 + κ.A0 + κ'.A0)
  /-- [P] Thm 1(3) at `d = 4`: M in `V` for the empty word. -/
  m4V : g = .V → d = 4 → ∃ a b, Base T col u g d a b ∧ Marker T.par col (piece T u ∅) u (a - 1) (b - 1)
  /-- [P] Thm 1(3) at `d = 4`: M in `G` for `K` (ordinary `(4, 3)`). -/
  m4GK : g = .G → d = 4 → ∀ x ∈ memb T u, isK T x →
    ∃ a b, Base T col u g d a b ∧ Marker T.par col (piece T u {x}) u (a + 3) (b + 4)
  /-- [P] Thm 1(3) at `d = 4`: M in `G` or `V` for one member of `C` (ordinary widths). -/
  m4C : g = .G ∨ g = .V → d = 4 → ∀ x ∈ memb T u, ∀ κ : Shp, isC T x κ →
    ∃ a b, Base T col u g d a b ∧ Marker T.par col (piece T u {x}) u (a + κ.B0) (b + κ.A0)
  /-- [P] Thm 1(4): `V, G` at `d = 4`: XX for `K P^r` (`r ≥ 0`, resp. `r ≥ 1`), column II. -/
  xxKP : g = .G ∨ g = .V → d = 4 → ∀ k ∈ memb T u, isK T k →
    (∀ x ∈ memb T u, x ≠ k → isP T x) → (g = .G → 2 ≤ #(memb T u)) →
    ∃ a b, Base T col u g d a b ∧ Concl.XX.Holds T.par col (piece T u (memb T u)) u
      (a + 4 + 3 * (#(memb T u) - 1)) (b + 3 + 3 * (#(memb T u) - 1))
  /-- [P] Thm 1(4): `G` at `d = 4`: XX for `K C`, column II. -/
  xxKC : g = .G → d = 4 → ∀ k c (κ : Shp), k ≠ c → memb T u = {k, c} → isK T k → isC T c κ →
    ∃ a b, Base T col u g d a b ∧ Concl.XX.Holds T.par col (piece T u {k, c}) u
      (a + 5 + κ.B2) (b + 4 + κ.A2)
  /-- [P] Thm 1(4): `G` at `d = 4, 6`: XX for `K K` at `(A + 9, B + 8)` (first `K` in column II,
  second at offset one). -/
  xxKK : g = .G → (d = 4 ∨ d = 6) → ∀ k1 k2, k1 ≠ k2 → memb T u = {k1, k2} → isK T k1 →
    isK T k2 → ∃ a b, Base T col u g d a b ∧
      Concl.XX.Holds T.par col (piece T u {k1, k2}) u (a + 8) (b + 7)
  /-- [P] Thm 2: Y for `P^r U V` (`U, V ∈ E`) in `R` at `d = 2`, and for `U V` in `F, J`. -/
  two : d = 2 → (g = .R ∨ g = .F ∨ g = .J) → ∀ x y (Ax Bx Ay By : ℕ), x ≠ y → x ∈ memb T u →
    y ∈ memb T u → IsE T x Ax Bx → IsE T y Ay By →
    (∀ z ∈ memb T u, z ≠ x → z ≠ y → isP T z) → (g ≠ .R → memb T u = {x, y}) →
    ∃ a b, Base T col u g d a b ∧ Concl.Y.Holds T.par col (piece T u (memb T u)) u
      (a + 1 + Bx + By + 3 * (#(memb T u) - 2)) (b + 1 + Ax + Ay + 3 * (#(memb T u) - 2))
  /-- `G` at `d = 4` with a single member `K`: the short tree is `K` with `(A, B) = (2, 4)`
  (zero l.307–311), giving the unit `(6, 9)` of `E`. -/
  g4K : g = .G → d = 4 → ∀ x, memb T u = {x} → isK T x → Base T col u g d 3 5 ∧ IsE T u 6 9

end Local

/-! ## Allowance helpers -/

section AllowH

theorem allow_le_add (h : ℕ → ℕ) (hh : Monotone h) (Z : Finset ℕ) (y : ℕ) :
    allow h Z y ≤ y + h #Z := by
  refine Nat.find_min' _ ?_
  have := hh (card_filter_le Z (· < y + h #Z))
  omega

theorem allow_mono_h {h h' : ℕ → ℕ} (hh : ∀ b, h b ≤ h' b) (Z : Finset ℕ) (y : ℕ) :
    allow h Z y ≤ allow h' Z y := by
  refine Nat.find_min' _ ?_
  have := allow_spec h' Z y
  have := hh #(Z.filter (· < allow h' Z y))
  omega

theorem h2_mono : Monotone h2 := fun a b hab => by unfold h2; omega

theorem enH_mono (en : Bool) : Monotone (enH en) := by
  cases en
  · exact h2_mono
  · exact fun a b h => h

theorem enH_le (en : Bool) (b : ℕ) : enH en b ≤ enH true b := by
  cases en <;> simp [enH, h2]

theorem allow_mono_y (h : ℕ → ℕ) (Z : Finset ℕ) {y y' : ℕ} (hy : y ≤ y') :
    allow h Z y ≤ allow h Z y' := by
  refine Nat.find_min' _ ?_
  have := allow_spec h Z y'
  omega

end AllowH

/-! ## Pieces -/

section PieceL

open Classical

variable (T : RTree V) (col : V → Bool)

theorem mem_shortT {u v : V} :
    v ∈ shortT T u ↔ v = u ∨ ∃ c ∈ T.ch u, ¬ T.HtGe 3 c ∧ v ∈ T.desc c := by
  simp only [shortT, mem_insert, mem_biUnion, mem_filter, and_assoc]

theorem mem_piece {u v : V} {W : Finset V} :
    v ∈ piece T u W ↔ v ∈ shortT T u ∨ ∃ x ∈ W, v ∈ T.desc x := by
  simp only [piece, mem_union, mem_biUnion]

theorem mem_memb {u x : V} : x ∈ memb T u ↔ x ∈ T.ch u ∧ T.HtGe 3 x := by
  simp only [memb, mem_filter]

theorem desc_eq_piece (u : V) : T.desc u = piece T u (memb T u) := by
  ext v
  rw [RTree.mem_desc_iff, mem_piece, mem_shortT]
  simp only [mem_memb]
  constructor
  · rintro (rfl | ⟨c, hc, hv⟩)
    · exact Or.inl (Or.inl rfl)
    · by_cases h3 : T.HtGe 3 c
      · exact Or.inr ⟨c, ⟨hc, h3⟩, hv⟩
      · exact Or.inl (Or.inr ⟨c, hc, h3, hv⟩)
  · rintro ((rfl | ⟨c, hc, -, hv⟩) | ⟨c, ⟨hc, -⟩, hv⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨c, hc, hv⟩
    · exact Or.inr ⟨c, hc, hv⟩

theorem disj_short {u x : V} (hx : x ∈ memb T u) : Disjoint (shortT T u) (T.desc x) := by
  rw [disjoint_left]
  intro v hv hvx
  have hx' := (mem_memb T).1 hx
  rcases (mem_shortT T).1 hv with rfl | ⟨c, hc, h3, hvc⟩
  · exact RTree.not_mem_desc_ch hx'.1 hvx
  · have hcx : c ≠ x := fun h => h3 (h ▸ hx'.2)
    exact disjoint_left.1 (RTree.disj_desc hc hx'.1 hcx) hvc hvx

end PieceL

/-! ## Chain helpers -/

section ChainH

variable {T : RTree V} {col : V → Bool}

theorem PathAlt.mono {u : V} {W : Finset V} {X Y X' Y' : ℕ} {en en' : Bool}
    (h : PathAlt T col u W X Y en) (hX : X ≤ X') (hY : Y ≤ Y')
    (hen : ∀ b, enH en b ≤ enH en' b) : PathAlt T col u W X' Y' en' := by
  rcases h with ⟨pos, hp⟩ | ⟨hY1, pos, hp, h1, h2⟩
  · refine Or.inl ⟨pos, hp.mono (by omega) ?_⟩
    exact (allow_mono_h hen _ _).trans (allow_mono_y _ _ (by omega))
  · exact Or.inr ⟨by omega, pos, hp.mono (by omega) (by omega), h1,
      fun v hv hvu => (h2 v hv hvu).trans_le (by omega)⟩

theorem Chain.enlarge {ex en : Bool} {u : V} {W : Finset V} {X Y : ℕ}
    (h : Chain T col ex u W X Y en) : Chain T col ex u W X Y true := by
  refine ⟨fun q Z hqZ => ?_, fun he => (h.2 he).mono le_rfl le_rfl (enH_le en)⟩
  obtain ⟨pos, hp⟩ := h.1 q Z hqZ
  exact ⟨pos, hp.mono le_rfl (allow_mono_h (enH_le en) _ _)⟩

theorem ChainAll.chain {ex en : Bool} {u : V} {W : Finset V} {X Y : ℕ}
    (h : ChainAll T col u W X Y en) : Chain T col ex u W X Y en := by
  refine ⟨fun q Z _ => h q Z trivial, fun _ => Or.inl ?_⟩
  obtain ⟨pos, hp⟩ := h 0 {2} trivial
  exact ⟨pos, by simpa using hp⟩

theorem Chain.exT {en : Bool} {u : V} {W : Finset V} {X Y : ℕ}
    (h : Chain T col false u W X Y en) (ex : Bool) : Chain T col ex u W X Y en := by
  refine ⟨fun q Z hqZ => h.1 q Z ⟨hqZ.1, by simp⟩, fun _ => Or.inl ?_⟩
  obtain ⟨pos, hp⟩ := h.1 0 {2} ⟨by simp, by simp⟩
  exact ⟨pos, by simpa using hp⟩

theorem Chain.mono {ex en : Bool} {u : V} {W : Finset V} {X Y X' Y' : ℕ}
    (h : Chain T col ex u W X Y en) (hX : X ≤ X') (hY : Y ≤ Y') :
    Chain T col ex u W X' Y' en := by
  refine ⟨fun q Z hqZ => ?_, fun he => (h.2 he).mono hX hY fun _ => le_rfl⟩
  obtain ⟨pos, hp⟩ := h.1 q Z hqZ
  exact ⟨pos, hp.mono (show X + #Z ≤ X' + #Z by omega)
    (allow_mono_y _ _ (show Y + #Z ≤ Y' + #Z by omega))⟩

end ChainH

end SevenFifths
