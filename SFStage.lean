import SFLists

/-!
# The guarded first stage (`source-18b/zerop/stage.tex`, Theorem 1)

Tree-free form of the first-stage placement of a short tree with any number of guards. The
root is at zero, the parents have given second positions below `R` (`R = L`, parents at
`0, …, L-1` in the source; the general `R` and parent positions cover `zerop/profiles.tex`),
and the `N` grandchildren receive first positions `x` with `q < x < q + A + k`, distinct, with
distinct incoming sums `x + p` at least `q + R` and outside an arbitrary guard set `Z`; only the
`k = #{z ∈ Z | z ≥ q + R}` guards that can matter are counted. `A = R + N - b`.

Index conventions (ℕ-indexed families, only `i < N` matters): in the ordinary and maximal cases
the rows `0, …, T-1` are the bare grandchildren and `T + j` is the centre of rank `j`
(`N = T + P`); in the exceptional case row `j` is the grandchild of the `j`-th parent; in the word
case row `i` is the slot of the `i`-th smallest sum.

The four cases (`stage_ord`, `stage_exc`, `stage_word`, `stage_max`) are assembled in `stage`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace Stage

/-- The guards that can meet an incoming sum. -/
def gk (q R : ℕ) (Z : Finset ℕ) : ℕ := #(Z.filter (q + R ≤ ·))

/-- The common conclusion: first positions in `(q, q + A + k)`, injective, with injective sums
`x + p` in `[q + R, q + ub + k)` outside `Z`. -/
structure First (q R A ub N : ℕ) (Z : Finset ℕ) (p x : ℕ → ℕ) : Prop where
  pos : ∀ i < N, q + 1 ≤ x i ∧ x i < q + A + gk q R Z
  inj : ∀ i < N, ∀ j < N, x i = x j → i = j
  sinj : ∀ i < N, ∀ j < N, x i + p i = x j + p j → i = j
  avoid : ∀ i < N, x i + p i ∉ Z
  low : ∀ i < N, q + R ≤ x i + p i
  up : ∀ i < N, x i + p i < q + ub + gk q R Z

/-! ## Tools -/

theorem card_add_le {α : Type*} [DecidableEq α] {s t u : Finset α} (hs : s ⊆ u) (ht : t ⊆ u)
    (hd : Disjoint s t) : #s + #t ≤ #u := by
  rw [← card_union_of_disjoint hd]; exact card_le_card (union_subset hs ht)

/-- An interval with the entries whose translate by `j` is guarded removed loses at most the
guards it can hit. -/
theorem card_list (lo hi j : ℕ) (Z F : Finset ℕ)
    (hF : ∀ x, lo ≤ x → x < hi → x + j ∈ Z → x + j ∈ F) :
    hi - lo ≤ #((Ico lo hi).filter (fun x => x + j ∉ Z)) + #F := by
  have h1 := card_filter_add_card_filter_not (s := Ico lo hi) (fun x => x + j ∉ Z)
  have h2 : #((Ico lo hi).filter (fun x => ¬ (x + j ∉ Z))) ≤ #F := by
    refine card_le_card_of_injOn (· + j) (fun x hx => ?_) (fun a _ b _ h => by simpa using h)
    simp only [coe_filter, mem_Ico, not_not, Set.mem_setOf_eq] at hx
    exact hF x hx.1.1 hx.1.2 hx.2
  simp only [Nat.card_Ico] at h1
  omega

/-- A passing list test, read with ℕ-valued lists. -/
theorem list_pick {n : ℕ} {d : List ℤ} (hd : Scr.ListOK d) (hl : d.length = n)
    (S : ℕ → Finset ℕ) (w : ℕ → ℕ) (hS : ∀ r < n, (n : ℤ) + d.getD r 0 ≤ #(S r)) :
    ∃ x : ℕ → ℕ, (∀ r < n, x r ∈ S r) ∧
      ∀ r < n, ∀ r' < n, r ≠ r' → x r ≠ x r' ∧ x r + w r ≠ x r' + w r' := by
  obtain ⟨x, hx, hd⟩ := hd (fun r => (S r).image (Nat.cast : ℕ → ℤ)) (fun r => (w r : ℤ))
    (fun r hr => by rw [card_image_of_injective _ Nat.cast_injective]; exact hl ▸ hS r (hl ▸ hr))
  have hm : ∀ r < n, ∃ m ∈ S r, (m : ℤ) = x r := fun r hr => by
    simpa using hx r (hl ▸ hr)
  refine ⟨fun r => (x r).toNat, fun r hr => ?_, fun r hr r' hr' hne => ?_⟩
  · obtain ⟨m, hm, he⟩ := hm r hr
    show (x r).toNat ∈ S r
    rw [← he, Int.toNat_natCast]; exact hm
  · obtain ⟨m, -, he⟩ := hm r hr
    obtain ⟨m', -, he'⟩ := hm r' hr'
    have := hd r (hl ▸ hr) r' (hl ▸ hr') hne
    show (x r).toNat ≠ (x r').toNat ∧ (x r).toNat + w r ≠ (x r').toNat + w r'
    rw [← he, ← he'] at this ⊢
    simp only [Int.toNat_natCast]
    constructor
    · exact fun h => this.1 (by rw [h])
    · exact fun h => this.2 (by exact_mod_cast h)

/-! ## Greedy placement -/

theorem ex_free (Z : Finset ℕ) (t c : ℕ) : ∃ n, t ≤ n ∧ n + c ∉ Z :=
  ⟨t + Z.sup id + 1, by omega, fun h => by
    have := Finset.le_sup (f := id) h; dsimp only [id] at this; omega⟩

/-- The least `n ≥ t` with `n + c ∉ Z`. -/
noncomputable def nxt (Z : Finset ℕ) (t c : ℕ) : ℕ := Nat.find (ex_free Z t c)

theorem nxt_ge (Z : Finset ℕ) (t c : ℕ) : t ≤ nxt Z t c := (Nat.find_spec (ex_free Z t c)).1
theorem nxt_avoid (Z : Finset ℕ) (t c : ℕ) : nxt Z t c + c ∉ Z := (Nat.find_spec (ex_free Z t c)).2
theorem nxt_min (Z : Finset ℕ) {t c n : ℕ} (h1 : t ≤ n) (h2 : n < nxt Z t c) : n + c ∈ Z := by
  by_contra h; exact Nat.find_min (ex_free Z t c) h2 ⟨h1, h⟩

/-- Successive trials from `U`, item `j` with shift `c j`, skipping only guarded sums. -/
noncomputable def grd (Z : Finset ℕ) (U : ℕ) (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => nxt Z U (c 0)
  | j + 1 => nxt Z (grd Z U c j + 1) (c (j + 1))

theorem grd_avoid (Z : Finset ℕ) (U : ℕ) (c : ℕ → ℕ) (j : ℕ) : grd Z U c j + c j ∉ Z := by
  cases j <;> exact nxt_avoid _ _ _

theorem grd_succ (Z : Finset ℕ) (U : ℕ) (c : ℕ → ℕ) (j : ℕ) : grd Z U c j < grd Z U c (j + 1) :=
  nxt_ge Z _ _

theorem grd_mono (Z : Finset ℕ) (U : ℕ) (c : ℕ → ℕ) : StrictMono (grd Z U c) :=
  strictMono_nat_of_lt_succ (grd_succ Z U c)

theorem grd_ge (Z : Finset ℕ) (U : ℕ) (c : ℕ → ℕ) (j : ℕ) : U + j ≤ grd Z U c j := by
  induction j with
  | zero => exact nxt_ge Z _ _
  | succ j ih => have := grd_succ Z U c j; omega

/-- At most the guards met so far were skipped. -/
theorem grd_cnt (Z : Finset ℕ) (U : ℕ) {c : ℕ → ℕ} (hc : Monotone c) (j : ℕ) :
    grd Z U c j ≤ U + j + #(Z.filter (fun z => U + c 0 ≤ z ∧ z < grd Z U c j + c j)) := by
  induction j with
  | zero =>
    have e0 : grd Z U c 0 = nxt Z U (c 0) := rfl
    have := card_add_le (s := ∅) (t := (Ico U (grd Z U c 0)).image (· + c 0))
      (u := Z.filter (fun z => U + c 0 ≤ z ∧ z < grd Z U c 0 + c 0)) (empty_subset _)
      (fun z hz => by
        simp only [mem_image, mem_Ico] at hz
        obtain ⟨n, ⟨h1, h2⟩, rfl⟩ := hz
        simp only [mem_filter]
        exact ⟨nxt_min Z h1 h2, by omega, by omega⟩) (disjoint_empty_left _)
    rw [card_image_of_injective _ (add_left_injective _), Nat.card_Ico] at this
    simp only [card_empty, zero_add] at this
    omega
  | succ j ih =>
    have e1 : grd Z U c (j + 1) = nxt Z (grd Z U c j + 1) (c (j + 1)) := rfl
    have hlt := grd_succ Z U c j
    have hgj := grd_ge Z U c j
    have hcj : c j ≤ c (j + 1) := hc (Nat.le_succ j)
    have hc0 : c 0 ≤ c (j + 1) := hc (Nat.zero_le (j + 1))
    have := card_add_le (s := Z.filter (fun z => U + c 0 ≤ z ∧ z < grd Z U c j + c j))
      (t := (Ico (grd Z U c j + 1) (grd Z U c (j + 1))).image (· + c (j + 1)))
      (u := Z.filter (fun z => U + c 0 ≤ z ∧ z < grd Z U c (j + 1) + c (j + 1)))
      (fun z hz => by simp only [mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.1, by omega⟩)
      (fun z hz => by
        simp only [mem_image, mem_Ico] at hz
        obtain ⟨n, ⟨h1, h2⟩, rfl⟩ := hz
        simp only [mem_filter]
        exact ⟨nxt_min Z h1 h2, by omega, by omega⟩)
      (by
        rw [disjoint_left]
        intro z hz hz'
        simp only [mem_filter] at hz
        simp only [mem_image, mem_Ico] at hz'
        obtain ⟨n, ⟨h1, -⟩, rfl⟩ := hz'
        omega)
    rw [card_image_of_injective _ (add_left_injective _), Nat.card_Ico] at this
    omega

/-- The first permitted integers from `t`: `grd` with zero shifts. -/
theorem grd0_cnt (Z : Finset ℕ) (t j : ℕ) :
    grd Z t (fun _ => 0) j ≤ t + j + #(Z.filter (fun z => t ≤ z ∧ z < grd Z t (fun _ => 0) j)) := by
  simpa using grd_cnt Z t (c := fun _ => 0) (fun _ _ _ => le_rfl) j

/-! ## Case W (sum order, [S] Lemma 1) -/

/-- **Theorem 1, case W.** Parents with positions `y j`; for every strictly increasing choice
of sums `f` a word `w` (parent index per slot) of the admissible family `Fam` is available, with
`y (w i) + w i < R`, `b + i < N + y (w i)` and distinct `f i - y (w i)` (source: `y j = L-1-j`,
`R = L`, the word condition `(N-1-i) + (L-1-w i) ≥ b`). Then the first `N`
permitted sums from `q + R` work: slot `i` has sum `grd Z (q + R) 0 i`, and
`x i ≥ q + 1 + i + w i`; sums below `q + R + N + k`. -/
theorem stage_word {q R N b : ℕ} (y : ℕ → ℕ) (Fam : (ℕ → ℕ) → Prop)
    (hw : ∀ f : ℕ → ℕ, StrictMono f → ∃ w : ℕ → ℕ, Fam w ∧
      (∀ i < N, y (w i) + w i + 1 ≤ R ∧ b + i + 1 ≤ N + y (w i)) ∧
      ∀ i < N, ∀ j < N, f i + y (w j) = f j + y (w i) → i = j)
    (Z : Finset ℕ) :
    ∃ w x : ℕ → ℕ, Fam w ∧ First q R (R + N - b) (R + N) N Z (fun i => y (w i)) x ∧
      (∀ i < N, q + 1 + i + w i ≤ x i) ∧
      (∀ i < N, x i + y (w i) = grd Z (q + R) (fun _ => 0) i) := by
  set f := grd Z (q + R) (fun _ => 0) with hf
  obtain ⟨w, hF, hb, hinj⟩ := hw f (grd_mono _ _ _)
  have hfge : ∀ i, q + R + i ≤ f i := fun i => by simpa using grd_ge Z (q + R) (fun _ => 0) i
  have hfle : ∀ i, f i ≤ q + R + i + gk q R Z := fun i => by
    have h1 := grd0_cnt Z (q + R) i
    have h2 : #(Z.filter (fun z => q + R ≤ z ∧ z < f i)) ≤ gk q R Z :=
      card_le_card (fun z hz => by simp only [mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.1⟩)
    rw [← hf] at h1
    omega
  refine ⟨w, fun i => f i - y (w i), hF, ⟨fun i hi => ?_, fun i hi j hj h => ?_,
    fun i hi j hj h => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩, fun i hi => ?_,
    fun i hi => ?_⟩ <;> try dsimp only
  · have := hb i hi; have := hfge i; have := hfle i; omega
  · have := hb i hi; have := hb j hj; have := hfge i; have := hfge j
    exact hinj i hi j hj (by omega)
  · have := hb i hi; have := hb j hj; have := hfge i; have := hfge j
    have e : f i = f j := by omega
    exact (grd_mono Z (q + R) (fun _ => 0)).injective e
  · have := hb i hi; have := hfge i
    rw [Nat.sub_add_cancel (by omega)]
    simpa using grd_avoid Z (q + R) (fun _ => 0) i
  · have := hb i hi; have := hfge i; omega
  · have := hb i hi; have := hfge i; have := hfle i; omega
  · have := hb i hi; have := hfge i; omega
  · have := hb i hi; have := hfge i; omega

/-! ## Two families: bare rows `< T`, centres `T + j` -/

/-- Bare rows followed by centres. -/
def join2 (T : ℕ) (xb xc : ℕ → ℕ) (i : ℕ) : ℕ := if i < T then xb i else xc (i - T)

theorem join2_b {T : ℕ} {xb xc : ℕ → ℕ} {r : ℕ} (h : r < T) : join2 T xb xc r = xb r := if_pos h

theorem join2_c (T : ℕ) (xb xc : ℕ → ℕ) (j : ℕ) : join2 T xb xc (T + j) = xc j := by
  simp [join2]

theorem split2 {T P i : ℕ} (h : i < T + P) : i < T ∨ ∃ j < P, i = T + j :=
  if hi : i < T then Or.inl hi else Or.inr ⟨i - T, by omega, by omega⟩

/-- Assembly of the common conclusion from the bare rows and the centres. -/
theorem first_of_two {q R A ub T P : ℕ} {Z : Finset ℕ} {p xb xc : ℕ → ℕ}
    (hb : ∀ r < T, q + 1 ≤ xb r ∧ xb r < q + A + gk q R Z ∧ xb r + p r ∉ Z ∧
      q + R ≤ xb r + p r ∧ xb r + p r < q + ub + gk q R Z)
    (hc : ∀ j < P, q + 1 ≤ xc j ∧ xc j < q + A + gk q R Z ∧ xc j + p (T + j) ∉ Z ∧
      q + R ≤ xc j + p (T + j) ∧ xc j + p (T + j) < q + ub + gk q R Z)
    (hbi : ∀ r < T, ∀ r' < T, r ≠ r' → xb r ≠ xb r' ∧ xb r + p r ≠ xb r' + p r')
    (hci : ∀ j < P, ∀ j' < P, j ≠ j' → xc j ≠ xc j' ∧ xc j + p (T + j) ≠ xc j' + p (T + j'))
    (hsep : ∀ r < T, ∀ j < P, xb r < xc j ∧ xb r + p r < xc j + p (T + j)) :
    First q R A ub (T + P) Z p (join2 T xb xc) := by
  have key : ∀ i < T + P, ∀ i' < T + P, i ≠ i' →
      join2 T xb xc i ≠ join2 T xb xc i' ∧ join2 T xb xc i + p i ≠ join2 T xb xc i' + p i' := by
    intro i hi i' hi' hne
    rcases split2 hi with h | ⟨j, hj, rfl⟩ <;> rcases split2 hi' with h' | ⟨j', hj', rfl⟩
    · rw [join2_b h, join2_b h']; exact hbi i h i' h' hne
    · rw [join2_b h, join2_c]; have := hsep i h j' hj'; omega
    · rw [join2_b h', join2_c]; have := hsep i' h' j hj; omega
    · rw [join2_c, join2_c]; exact hci j hj j' hj' (by omega)
  have one : ∀ i < T + P, q + 1 ≤ join2 T xb xc i ∧ join2 T xb xc i < q + A + gk q R Z ∧
      join2 T xb xc i + p i ∉ Z ∧ q + R ≤ join2 T xb xc i + p i ∧
      join2 T xb xc i + p i < q + ub + gk q R Z := by
    intro i hi
    rcases split2 hi with h | ⟨j, hj, rfl⟩
    · rw [join2_b h]; exact hb i h
    · rw [join2_c]; exact hc j hj
  exact ⟨fun i hi => ⟨(one i hi).1, (one i hi).2.1⟩,
    fun i hi j hj h => by_contra fun hne => (key i hi j hj hne).1 h,
    fun i hi j hj h => by_contra fun hne => (key i hi j hj hne).2 h,
    fun i hi => (one i hi).2.2.1, fun i hi => (one i hi).2.2.2.1, fun i hi => (one i hi).2.2.2.2⟩

/-- A monotone bounded self-map of ℕ has a fixed point (iteration from zero stabilises). -/
theorem exists_fix (f : ℕ → ℕ) (hf : Monotone f) (k : ℕ) (hk : ∀ i, f i ≤ k) :
    ∃ i, f i = i ∧ i ≤ k := by
  classical
  set i := Nat.findGreatest (fun i => i ≤ f i) k
  have h1 : i ≤ f i := Nat.findGreatest_spec (P := fun i => i ≤ f i) (Nat.zero_le k) (Nat.zero_le _)
  have h2 : f i ≤ i := Nat.le_findGreatest (hk i) (hf h1)
  exact ⟨i, le_antisymm h2 h1, Nat.findGreatest_le k⟩

theorem gk_split (q R c : ℕ) (Z : Finset ℕ) (h : q + R ≤ c) :
    #(Z.filter (fun z => q + R ≤ z ∧ z < c)) + #(Z.filter (c ≤ ·)) = gk q R Z := by
  unfold gk
  rw [← card_union_of_disjoint]
  · congr 1; ext z; simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨h1, h2, -⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      by_cases h3 : z < c
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr ⟨h1, by omega⟩
  · rw [disjoint_left]; intro z h1 h2; simp only [mem_filter] at h1 h2; omega

/-! ## Case O (ordinary, [D] Lemma 7) -/

/-- **Theorem 1, case O.** `T` bare rows with parent positions `p r < R` and the first list
test `d` (row `r` deviation at most `min (p r) a - b`, i.e. list sizes `T + min(i, h-g) - b` with
`a = h - g`); `P` centres `T + j` in order, parents nondecreasing in `[a, R - 1 - g]`. Then
`x (T + j) ≥ q + A - P + j`, at most that plus the guards below its sum (profiles.tex l.93–111
counts these), bare rows before centres in position and in sum, all sums below
`q + A + R - g - 1 + k`; the fixed point `i` of the bare stage is exported. -/
theorem stage_ord {q R T P a g b : ℕ} {p : ℕ → ℕ} {d : List ℤ} (hd : Scr.ListOK d)
    (hdl : d.length = T) (hdb : ∀ r < T, d.getD r 0 ≤ ((min (p r) a : ℕ) : ℤ) - b)
    (hpb : ∀ r < T, p r < R) (hpc : ∀ j < P, a ≤ p (T + j) ∧ p (T + j) + g + 1 ≤ R)
    (hmono : ∀ j, j + 1 < P → p (T + j) ≤ p (T + j + 1)) (hba : b ≤ a) (hP : g + 1 ≤ P)
    (Z : Finset ℕ) :
    ∃ x : ℕ → ℕ, First q R (R + T + P - b) (R + T + P - b + R - g - 1) (T + P) Z p x ∧
      (∀ j < P, q + R + T - b + j ≤ x (T + j) ∧ x (T + j) ≤ q + R + T - b + j + gk q R Z) ∧
      (∀ j < P, ∀ j' < P, j < j' → x (T + j) < x (T + j')) ∧
      (∀ r < T, ∀ j < P, x r < x (T + j) ∧ x r + p r < x (T + j) + p (T + j)) ∧
      (∀ j < P, x (T + j) ≤ q + R + T - b + j +
        #(Z.filter (fun z => q + R ≤ z ∧ z < x (T + j) + p (T + j)))) ∧
      (∃ i, #(Z.filter (fun z => q + R ≤ z ∧ z < q + T + R - b + i + a)) = i ∧
        (∀ r < T, x r + p r < q + T + R - b + i + a) ∧ ∀ j < P, q + T + R - b + i + j ≤ x (T + j)) := by
  have hpc0 := hpc 0 (by omega)
  simp only [add_zero] at hpc0
  set f : ℕ → ℕ := fun i => #(Z.filter (fun z => q + R ≤ z ∧ z < q + T + R - b + i + a)) with hf
  obtain ⟨i, hfi, hik⟩ := exists_fix f (fun i i' h => card_le_card (fun z hz => by
      simp only [mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.1, by omega⟩)) (gk q R Z)
    (fun i => card_le_card (fun z hz => by simp only [mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.1⟩))
  set U := q + T + R - b + i with hU
  have hsplit := gk_split q R (U + a) Z (by omega)
  have hfi' : #(Z.filter (fun z => q + R ≤ z ∧ z < U + a)) = i := hfi
  obtain ⟨xb, hxb, hxbi⟩ := list_pick hd hdl
    (fun r => (Ico (q + R - p r) (U - (p r - a))).filter (fun x => x + p r ∉ Z)) p
    (fun r hr => by
      have := card_list (q + R - p r) (U - (p r - a)) (p r) Z
        (Z.filter (fun z => q + R ≤ z ∧ z < U + a)) (fun x h1 h2 h3 => by
          have := hpb r hr
          simp only [mem_filter]; exact ⟨h3, by omega, by omega⟩)
      have := hdb r hr
      have := hpb r hr
      omega)
  have hb1 : ∀ r < T, q + R - p r ≤ xb r ∧ xb r < U - (p r - a) ∧ xb r + p r ∉ Z := fun r hr => by
    have := hxb r hr
    simp only [mem_filter, mem_Ico] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hmon : ∀ j j', j ≤ j' → j' < P → p (T + j) ≤ p (T + j') := by
    intro j j' h h'
    induction j', h using Nat.le_induction with
    | base => exact le_rfl
    | succ j' _ ih => exact (ih (by omega)).trans (hmono j' (by omega))
  set c : ℕ → ℕ := fun j => p (T + min j (P - 1)) with hc
  have hcm : Monotone c := fun j j' h => hmon _ _ (by omega) (by omega)
  have hcj : ∀ j < P, c j = p (T + j) := fun j hj => by simp only [hc]; congr 2; omega
  have hc0 : c 0 = p T := by simpa using hcj 0 (by omega)
  have hxc1 : ∀ j < P, U + j ≤ grd Z U c j ∧ grd Z U c j ≤ U + j + (gk q R Z - i) := by
    intro j hj
    refine ⟨grd_ge Z U c j, ?_⟩
    have h1 := grd_cnt Z U hcm j
    have h2 : #(Z.filter (fun z => U + c 0 ≤ z ∧ z < grd Z U c j + c j)) ≤ #(Z.filter (U + a ≤ ·)) :=
      card_le_card (fun z hz => by simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩)
    omega
  have hxcs : ∀ j j', j < j' → grd Z U c j + c j < grd Z U c j' + c j' := fun j j' h =>
    Nat.add_lt_add_of_lt_of_le (grd_mono Z U c h) (hcm h.le)
  have hsharp : ∀ j < P, grd Z U c j ≤ q + R + T - b + j +
      #(Z.filter (fun z => q + R ≤ z ∧ z < grd Z U c j + p (T + j))) := by
    intro j hj
    have h1 := grd_cnt Z U hcm j
    rw [hcj j hj] at h1
    have hge := grd_ge Z U c j
    have hpj := hpc j hj
    have h2 := card_add_le (s := Z.filter (fun z => q + R ≤ z ∧ z < U + a))
      (t := Z.filter (fun z => U + c 0 ≤ z ∧ z < grd Z U c j + p (T + j)))
      (u := Z.filter (fun z => q + R ≤ z ∧ z < grd Z U c j + p (T + j)))
      (fun z hz => by simp only [mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.1, by omega⟩)
      (fun z hz => by simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega, hz.2.2⟩)
      (by rw [disjoint_left]; intro z h1 h2; simp only [mem_filter] at h1 h2; omega)
    omega
  refine ⟨join2 T xb (grd Z U c), first_of_two (fun r hr => ?_) (fun j hj => ?_) hxbi
    (fun j hj j' hj' hne => ?_) (fun r hr j hj => ?_), fun j hj => ?_, fun j hj j' hj' h => ?_,
    fun r hr j hj => ?_, fun j hj => ?_, ⟨i, hfi', fun r hr => ?_, fun j hj => ?_⟩⟩
  · have h1 := hb1 r hr; have := hpb r hr
    refine ⟨by omega, by omega, h1.2.2, by omega, by omega⟩
  · have h1 := hxc1 j hj; have h2 := hpc j hj; have h3 := hcj j hj
    have h4 := grd_avoid Z U c j
    rw [h3] at h4
    refine ⟨by omega, by omega, h4, by omega, by omega⟩
  · rcases Nat.lt_or_gt_of_ne hne with h | h
    · have h1 := hxcs j j' h; have := grd_mono Z U c h; rw [hcj j hj, hcj j' hj'] at h1; omega
    · have h1 := hxcs j' j h; have := grd_mono Z U c h; rw [hcj j hj, hcj j' hj'] at h1; omega
  · have := hb1 r hr; have := hxc1 j hj; have := hpc j hj
    omega
  · rw [join2_c]; have := hxc1 j hj; omega
  · rw [join2_c, join2_c]; exact grd_mono Z U c h
  · rw [join2_b hr, join2_c]; have := hb1 r hr; have := hxc1 j hj; have := hpc j hj
    omega
  · rw [join2_c]; exact hsharp j hj
  · rw [join2_b hr]; have := hb1 r hr; have := hpb r hr; omega
  · rw [join2_c]; have := hxc1 j hj; omega

/-! ## Case E (exceptional, `P = D = s = 1`, `L = 3b`) -/

/-- The lists of the exceptional case: grandchild `j` of the parent at `p j` at a position with
sum in `[q + R, ∞)` outside `Z`, below `q + A + k`; distinct positions and sums. -/
def ExcOK (q R A n : ℕ) (Z : Finset ℕ) (p x : ℕ → ℕ) : Prop :=
  (∀ j < n, q + R ≤ x j + p j ∧ x j < q + A + gk q R Z ∧ x j + p j ∉ Z) ∧
  (∀ j < n, ∀ j' < n, j ≠ j' → x j ≠ x j' ∧ x j + p j ≠ x j' + p j')

theorem getD_mapr {n j : ℕ} (b : ℤ) (hj : j < n) :
    ((List.range n).map (fun j : ℕ => (j : ℤ) - b)).getD j 0 = j - b := by
  simp [List.getD_eq_getElem?_getD, hj]

/-- `n` distinct values in `(q, m]` force `m ≥ q + n`. -/
theorem le_of_inj {n q m : ℕ} {x : ℕ → ℕ} (hn : 1 ≤ n) (h1 : ∀ j < n, q + 1 ≤ x j ∧ x j ≤ m)
    (h2 : ∀ j < n, ∀ j' < n, j ≠ j' → x j ≠ x j') : q + n ≤ m := by
  have := card_le_card_of_injOn x (s := range n) (t := Icc (q + 1) m)
    (fun j hj => by simp only [coe_range, Set.mem_Iio] at hj; simp only [coe_Icc, Set.mem_Icc]; exact h1 j hj)
    (fun a ha b hb h => by
      simp only [coe_range, Set.mem_Iio] at ha hb
      by_contra hne; exact h2 a ha b hb hne h)
  simp only [card_range, Nat.card_Icc] at this
  omega

/-- **Theorem 1, case E.** One grandchild per parent, `3b` parents at positions `j ≤ p j < R`
(`b ≥ 1`); lists by [H] (`[D] Lemma 5` in the source). The assignment can be taken with the
largest position `x c ≥ q + 3b` maximal among all assignments of the lists (`ExcOK`), so the
centre can be given to the parent `c`; sums below `q + A + R - 1 + k`, `A = R + 2b`. -/
theorem stage_exc {q R b : ℕ} (hb : 1 ≤ b) {p : ℕ → ℕ} (hp : ∀ j < 3 * b, j ≤ p j ∧ p j < R)
    (Z : Finset ℕ) :
    ∃ x : ℕ → ℕ, ∃ c < 3 * b, First q R (R + 2 * b) (R + 2 * b + R - 1) (3 * b) Z p x ∧
      ExcOK q R (R + 2 * b) (3 * b) Z p x ∧ q + 3 * b ≤ x c ∧
      ∀ x', ExcOK q R (R + 2 * b) (3 * b) Z p x' → ∀ j < 3 * b, x' j ≤ x c := by
  classical
  set M := q + (R + 2 * b) + gk q R Z with hM
  have hd : Scr.ListOK ((List.range (3 * b)).map (fun j : ℕ => (j : ℤ) - b)) :=
    Scr.listOK_half fun j hj => by
      simp only [List.length_map, List.length_range] at hj ⊢
      rw [getD_mapr _ hj]
      omega
  obtain ⟨x0, hx0, hx0i⟩ := list_pick (n := 3 * b) hd (by simp)
    (fun j => (Ico (q + R - p j) M).filter (fun x => x + p j ∉ Z)) p (fun j hj => by
      have := card_list (q + R - p j) M (p j) Z (Z.filter (q + R ≤ ·)) (fun x h1 h2 h3 => by
        have := hp j hj
        simp only [mem_filter]; exact ⟨h3, by omega⟩)
      rw [getD_mapr _ hj]
      have := hp j hj
      unfold gk at hM
      omega)
  have ok0 : ExcOK q R (R + 2 * b) (3 * b) Z p x0 := ⟨fun j hj => by
      have h1 := hx0 j hj; have := hp j hj
      simp only [mem_filter, mem_Ico] at h1
      exact ⟨by omega, by omega, h1.2⟩, hx0i⟩
  set Q : ℕ → Prop := fun m => ∃ x, ExcOK q R (R + 2 * b) (3 * b) Z p x ∧ ∃ j < 3 * b, x j = m
  have hQ : ∀ x, ExcOK q R (R + 2 * b) (3 * b) Z p x → ∀ j < 3 * b, Q (x j) ∧ x j ≤ M :=
    fun x hx j hj => ⟨⟨x, hx, j, hj, rfl⟩, (hx.1 j hj).2.1.le⟩
  set m := Nat.findGreatest Q M
  obtain ⟨x, hx, c, hc, hxc⟩ : Q m :=
    Nat.findGreatest_spec (hQ x0 ok0 0 (by omega)).2 (hQ x0 ok0 0 (by omega)).1
  have hmax : ∀ x', ExcOK q R (R + 2 * b) (3 * b) Z p x' → ∀ j < 3 * b, x' j ≤ x c :=
    fun x' hx' j hj => hxc ▸ Nat.le_findGreatest (hQ x' hx' j hj).2 (hQ x' hx' j hj).1
  have hpos : ∀ j < 3 * b, q + 1 ≤ x j := fun j hj => by
    have := (hx.1 j hj).1; have := hp j hj; omega
  refine ⟨x, c, hc, ⟨fun j hj => ⟨hpos j hj, (hx.1 j hj).2.1⟩,
    fun j hj j' hj' h => by_contra fun hne => (hx.2 j hj j' hj' hne).1 h,
    fun j hj j' hj' h => by_contra fun hne => (hx.2 j hj j' hj' hne).2 h,
    fun j hj => (hx.1 j hj).2.2, fun j hj => (hx.1 j hj).1, fun j hj => ?_⟩, hx,
    le_of_inj (by omega) (fun j hj => ⟨hpos j hj, hmax x hx j hj⟩) (fun j hj j' hj' h => (hx.2 j hj j' hj' h).1),
    hmax⟩
  have := (hx.1 j hj).2.1; have := hp j hj; omega

/-! ## Case M (maximal, [A] Theorem 5) -/

/-- The centre lists of the maximal case above the stop `S0` of the bare rows. -/
def CenOK (q R A T P m S0 : ℕ) (Z : Finset ℕ) (p y : ℕ → ℕ) : Prop :=
  (∀ j < P, S0 - min (p (T + j)) m ≤ y j ∧ y j < q + A + gk q R Z ∧ y j + p (T + j) ∉ Z) ∧
  (∀ j < P, ∀ j' < P, j ≠ j' → y j ≠ y j' ∧ y j + p (T + j) ≠ y j' + p (T + j'))

/-- **Theorem 1, case M.** Bare rows `r < T` in nonincreasing parent position `m ≤ p r < R`
(source: the `s - ℓ` pure parents at `0, …, s-ℓ-1`, so `m = s - ℓ`), centres `T + j` with
parents `p (T + j) ≤ cb < R` (source `cb = s - 1`) and the first list test `d` (deviation at most
`min (p (T+j)) m - b`), `b ≤ min(m, P)`. Bare rows take the first `T` permitted sums from
`q + R`; the centres maximise the sum of their positions. Conclusions: sums below
`q + A + cb + k`; bare positions increasing, decreasing in the parent, before all centres, bare
sums before centre sums; the vacancy rule. -/
theorem stage_max {q R T P m cb b : ℕ} {p : ℕ → ℕ} {d : List ℤ} (hd : Scr.ListOK d)
    (hdl : d.length = P) (hdb : ∀ j < P, d.getD j 0 ≤ ((min (p (T + j)) m : ℕ) : ℤ) - b)
    (hpb : ∀ r < T, m ≤ p r ∧ p r < R) (hmono : ∀ r, r + 1 < T → p (r + 1) ≤ p r)
    (hpc : ∀ j < P, p (T + j) ≤ cb ∧ p (T + j) < R) (hbm : b ≤ m) (hbP : b ≤ P)
    (Z : Finset ℕ) :
    ∃ x : ℕ → ℕ, First q R (R + T + P - b) (R + T + P - b + cb) (T + P) Z p x ∧
      (∀ r < T, ∀ r' < T, r < r' → x r < x r') ∧
      (∀ r < T, ∀ r' < T, p r' < p r → x r < x r') ∧
      (∀ r < T, ∀ j < P, x r < x (T + j) ∧ x r + p r < x (T + j) + p (T + j)) ∧
      (∀ c < P, ∀ e < P, x (T + e) ≤ x (T + c) →
        (∀ e' < P, x (T + e') ≤ x (T + c) → p (T + e') ≤ p (T + e)) →
        ∀ X, x (T + c) < X → X < q + (R + T + P - b) + gk q R Z → (∀ i < T + P, x i ≠ X) →
        X + p (T + e) ∈ Z ∨
          ∃ e' < P, x (T + c) < x (T + e') ∧ x (T + e') + p (T + e') = X + p (T + e)) := by
  classical
  set A := R + T + P - b with hA
  set k := gk q R Z with hk
  set f := grd Z (q + R) (fun _ => 0) with hf
  have hfge : ∀ i, q + R + i ≤ f i := fun i => by simpa using grd_ge Z (q + R) (fun _ => 0) i
  have hfm := grd_mono Z (q + R) (fun _ => 0)
  rw [← hf] at hfm
  have hfav : ∀ i, f i ∉ Z := fun i => by simpa using grd_avoid Z (q + R) (fun _ => 0) i
  set S0 := f T with hS0
  have hS0ge : q + R + T ≤ S0 := hfge T
  set dd := #(Z.filter (fun z => q + R ≤ z ∧ z < S0)) with hdd
  have hS0le : S0 ≤ q + R + T + dd := by
    have := grd0_cnt Z (q + R) T; rw [← hf] at this; omega
  have hsplit := gk_split q R S0 Z (by omega)
  rw [← hdd] at hsplit
  have hfle : ∀ i, f i ≤ q + R + i + k := fun i => by
    have h1 := grd0_cnt Z (q + R) i
    have h2 : #(Z.filter (fun z => q + R ≤ z ∧ z < f i)) ≤ k :=
      card_le_card (fun z hz => by simp only [mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.1⟩)
    rw [← hf] at h1
    omega
  have hpmon : ∀ r r', r ≤ r' → r' < T → p r' ≤ p r := by
    intro r r' h h'
    induction r', h using Nat.le_induction with
    | base => exact le_rfl
    | succ r' _ ih => exact (hmono r' (by omega)).trans (ih (by omega))
  set xb : ℕ → ℕ := fun r => f r - p r with hxb
  have hxb1 : ∀ r < T, xb r + p r = f r ∧ xb r + m < S0 := fun r hr => by
    have := hpb r hr; have := hfge r; have := hfm hr
    simp only [hxb]; omega
  have hxbinc : ∀ r < T, ∀ r' < T, r < r' → xb r < xb r' := fun r hr r' hr' h => by
    have := hfm h; have := hpmon r r' h.le hr'; have := hxb1 r hr; have := hxb1 r' hr'; omega
  set M := q + A + k with hM
  have hlist : ∀ j < P, (P : ℤ) + d.getD j 0 ≤
      #((Ico (S0 - min (p (T + j)) m) M).filter (fun x => x + p (T + j) ∉ Z)) := fun j hj => by
    have := card_list (S0 - min (p (T + j)) m) M (p (T + j)) Z (Z.filter (S0 ≤ ·))
      (fun x h1 h2 h3 => by simp only [mem_filter]; exact ⟨h3, by omega⟩)
    have := hdb j hj; have := hpc j hj; have := hfge T
    omega
  obtain ⟨y0, hy0, hy0i⟩ := list_pick hd hdl _ (fun j => p (T + j)) hlist
  have ok0 : CenOK q R A T P m S0 Z p y0 := ⟨fun j hj => by
      have h1 := hy0 j hj
      simp only [mem_filter, mem_Ico] at h1
      exact ⟨h1.1.1, h1.1.2, h1.2⟩, hy0i⟩
  set Q : ℕ → Prop := fun t => ∃ y, CenOK q R A T P m S0 Z p y ∧ ∑ j ∈ range P, y j = t
  have hQ : ∀ y, CenOK q R A T P m S0 Z p y → Q (∑ j ∈ range P, y j) ∧
      ∑ j ∈ range P, y j ≤ P * M := fun y hy => ⟨⟨y, hy, rfl⟩, by
    have : ∑ j ∈ range P, y j ≤ ∑ _j ∈ range P, M :=
      sum_le_sum fun j hj => ((hy.1 j (mem_range.1 hj)).2.1).le
    simpa using this⟩
  obtain ⟨y, hy, hys⟩ : Q (Nat.findGreatest Q (P * M)) :=
    Nat.findGreatest_spec (hQ y0 ok0).2 (hQ y0 ok0).1
  have hymax : ∀ y', CenOK q R A T P m S0 Z p y' → ∑ j ∈ range P, y' j ≤ ∑ j ∈ range P, y j :=
    fun y' hy' => hys ▸ Nat.le_findGreatest (hQ y' hy').2 (hQ y' hy').1
  have hy1 : ∀ j < P, S0 ≤ y j + p (T + j) ∧ S0 - m ≤ y j ∧ q + 1 ≤ y j := by
    intro j hj
    have := (hy.1 j hj).1
    have := hpc j hj
    have : min (p (T + j)) m ≤ p (T + j) := min_le_left _ _
    have : min (p (T + j)) m ≤ m := min_le_right _ _
    exact ⟨by omega, by omega, by omega⟩
  have hsep : ∀ r < T, ∀ j < P, xb r < y j ∧ xb r + p r < y j + p (T + j) := fun r hr j hj => by
    have := hxb1 r hr; have := (hy.1 j hj).1; have := hy1 j hj; have := hfm hr; omega
  have hfirst : First q R A (A + cb) (T + P) Z p (join2 T xb y) := by
    refine first_of_two (fun r hr => ?_) (fun j hj => ?_)
      (fun r hr r' hr' hne => ?_) (fun j hj j' hj' hne => hy.2 j hj j' hj' hne) hsep
    · have h1 := hxb1 r hr; have := hpb r hr; have := hfle r; have := hfge r
      refine ⟨by omega, by omega, h1.1 ▸ hfav r, by omega, by omega⟩
    · have h1 := hy.1 j hj; have := hpc j hj; have := hy1 j hj
      refine ⟨by omega, h1.2.1, h1.2.2, by omega, by omega⟩
    · rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := hxbinc r hr r' hr' h; have := hfm h; have := hxb1 r hr; have := hxb1 r' hr'
        omega
      · have := hxbinc r' hr' r hr h; have := hfm h; have := hxb1 r hr; have := hxb1 r' hr'
        omega
  refine ⟨join2 T xb y, hfirst, fun r hr r' hr' h => ?_, fun r hr r' hr' h => ?_,
    fun r hr j hj => ?_, fun c hc e he hec hv X hX1 hX2 hvac => ?_⟩
  · rw [join2_b hr, join2_b hr']; exact hxbinc r hr r' hr' h
  · rw [join2_b hr, join2_b hr']
    refine hxbinc r hr r' hr' (by_contra fun h' => ?_)
    have := hpmon r' r (by omega) hr; omega
  · rw [join2_b hr, join2_c]; exact hsep r hr j hj
  · simp only [join2_c] at hec hv hX1 ⊢
    by_contra hcon
    simp only [not_or, not_exists, not_and] at hcon
    have hvac' : ∀ j < P, y j ≠ X := fun j hj => by simpa [join2_c] using hvac (T + j) (by omega)
    set y' := Function.update y e X with hy'
    have hy'e : y' e = X := by simp [hy']
    have hy'j : ∀ j, j ≠ e → y' j = y j := fun j hj => by simp [hy', hj]
    have ok' : CenOK q R A T P m S0 Z p y' := by
      refine ⟨fun j hj => ?_, fun j hj j' hj' hne => ?_⟩
      · by_cases hje : j = e
        · subst hje; rw [hy'e]
          have := (hy.1 j hj).1
          exact ⟨by omega, hX2, hcon.1⟩
        · rw [hy'j j hje]; exact hy.1 j hj
      · have key : ∀ j < P, j ≠ e → y j ≠ X ∧ y j + p (T + j) ≠ X + p (T + e) := by
          intro j hj hje
          refine ⟨hvac' j hj, fun h => ?_⟩
          by_cases hle : y j ≤ y c
          · have := hv j hj hle; omega
          · exact hcon.2 j hj (by omega) h
        by_cases hje : j = e
        · subst hje; rw [hy'e, hy'j j' (Ne.symm hne)]
          have := key j' hj' (Ne.symm hne); exact ⟨fun h => this.1 h.symm, fun h => this.2 h.symm⟩
        · by_cases hje' : j' = e
          · subst hje'; rw [hy'e, hy'j j hje]; exact key j hj hje
          · rw [hy'j j hje, hy'j j' hje']; exact hy.2 j hj j' hj' hne
    have hlt : ∑ j ∈ range P, y j < ∑ j ∈ range P, y' j := by
      refine sum_lt_sum (fun j _ => ?_) ⟨e, mem_range.2 he, by rw [hy'e]; omega⟩
      by_cases hje : j = e
      · subst hje; rw [hy'e]; omega
      · rw [hy'j j hje]
    have := hymax y' ok'
    omega

/-! ## [D] Lemma 5 in general (pairs at displacement `u`), for Corollary 2 -/

theorem rng3 (s a b c : ℕ) : List.range' s (a + (b + c)) =
    List.range' s a ++ (List.range' (s + a) b ++ List.range' (s + a + b) c) := by
  rw [← List.range'_append_1, ← List.range'_append_1]

/-- A partial block of length `u + r` (`r ≤ u`): `r` transpositions `i ↔ i + u`. -/
def pblk (u r s : ℕ) : List ℕ := List.range' (s + u) r ++ (List.range' (s + r) (u - r) ++ List.range' s r)

theorem pblk_perm {u r : ℕ} (h : r ≤ u) (s : ℕ) : (pblk u r s).Perm (List.range' s (u + r)) := by
  have e := rng3 s r (u - r) r
  rw [show r + (u - r + r) = u + r by omega, show s + r + (u - r) = s + u by omega] at e
  rw [e, pblk]
  refine (List.perm_append_comm.trans (List.Perm.append_right _ List.perm_append_comm)).trans ?_
  rw [List.append_assoc]

theorem dl_pblk {u r : ℕ} (h : r ≤ u) (s : ℕ) : (Scr.dl (pblk u r s) s : Multiset ℤ) =
    Multiset.replicate r (u : ℤ) + Multiset.replicate (u - r) 0 + Multiset.replicate r (-(u : ℤ)) := by
  rw [pblk, Scr.dl_append, Scr.dl_append, Scr.dl_range', Scr.dl_range', Scr.dl_range', List.length_range',
    List.length_range', ← Multiset.coe_add, ← Multiset.coe_add]
  simp only [Multiset.coe_replicate]
  have e1 : ((s + u : ℕ) : ℤ) - s = u := by push_cast; ring
  have e2 : ((s + r : ℕ) : ℤ) - ((s + r : ℕ) : ℤ) = 0 := by ring
  have e3 : ((s : ℕ) : ℤ) - ((s + r + (u - r) : ℕ) : ℤ) = -u := by push_cast [Nat.cast_sub h]; ring
  rw [e1, e2, e3, add_assoc]

/-- The signed count for `R` pairs at displacement `u ≥ 1` in `n ≥ 2R + u` rows is nonzero. -/
theorem dispSum_pairs {u R n : ℕ} (hu : 1 ≤ u) (hn : 2 * R + u ≤ n) :
    Scr.dispSum n (Multiset.replicate R (u : ℤ) + Multiset.replicate R (-(u : ℤ)) +
      Multiset.replicate (n - 2 * R) 0) ≠ 0 := by
  classical
  set Q := R / u
  set r := R % u
  have hr : r < u := Nat.mod_lt _ (by omega)
  have hR : R = Q * u + r := by have := Nat.div_add_mod R u; simp only [Q, r]; linarith
  have hQ2 : Q * (u + u) = 2 * (Q * u) := by ring
  set m := n - (Q * (u + u) + (u + r)) with hm
  set L := Scr.blks u u Q 0 ++ (pblk u r (Q * (u + u)) ++ List.range' (Q * (u + u) + (u + r)) m)
  have hL : L.Perm (List.range n) := by
    have e := rng3 0 (Q * (u + u)) (u + r) m
    rw [show Q * (u + u) + (u + r + m) = n by omega, zero_add] at e
    rw [List.range_eq_range', e]
    exact List.Perm.append (Scr.blks_perm u u Q 0) (List.Perm.append (pblk_perm hr.le _) (by rfl))
  obtain ⟨ρ0, hρ0⟩ := Scr.exists_perm_of_list hL
  set Z := Multiset.replicate R (u : ℤ) + Multiset.replicate R (-(u : ℤ)) +
      Multiset.replicate (n - 2 * R) 0 with hZ
  have hLZ : (Scr.dl L 0 : Multiset ℤ) = Z := by
    rw [Scr.dl_append, Scr.dl_append, ← Multiset.coe_add, ← Multiset.coe_add, Scr.dl_blks, (Scr.blks_perm u u Q 0).length_eq,
      List.length_range', zero_add, dl_pblk hr.le, (pblk_perm hr.le _).length_eq, List.length_range',
      Scr.dl_range']
    simp only [Multiset.coe_replicate, sub_self]
    rw [hZ, hR]
    have e0 : n - 2 * (Q * u + r) = u - r + m := by omega
    rw [e0, Multiset.replicate_add, Multiset.replicate_add, Multiset.replicate_add]
    abel
  refine Scr.dispSum_ne_of_uniform ρ0 (by rw [hρ0, hLZ])
    ((-1) ^ (2 * R + 2 * R / ((u + u) / Nat.gcd u u))) fun ρ hρ => ?_
  have hst : Scr.Stp u u ρ := by
    intro k
    have hm' : (ρ k : ℤ) - k ∈ Scr.dispMS ρ := Multiset.mem_map_of_mem _ (mem_univ k)
    rw [hρ, hZ] at hm'
    simp only [Multiset.mem_add, Multiset.mem_replicate] at hm'
    rcases hm' with (h | h) | h
    · right; right; omega
    · left; omega
    · right; left; exact Fin.ext (by omega)
  have hsupp : #ρ.support = 2 * R := by
    have e1 : ρ.support = univ.filter fun x => ρ x ≠ x := by
      ext x; simp [Equiv.Perm.mem_support]
    have e2 := Scr.count_disp ρ (fun x => ρ x = x) 0 (fun x => by
      constructor
      · intro hx; rw [hx]; ring
      · intro hx; exact Fin.ext (by omega))
    rw [hρ, hZ] at e2
    have hu0 : (u : ℤ) ≠ 0 := by omega
    have hu1 : -(u : ℤ) ≠ 0 := by omega
    simp [Multiset.count_add, Multiset.count_replicate, hu1] at e2
    have e3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (p := fun x => ρ x = x)
    rw [card_univ, Fintype.card_fin] at e3
    rw [e1]
    simp only [ne_eq] at e3 ⊢
    rw [if_neg (by omega : ¬ u = 0)] at e2
    omega
  rw [hst.sign hu hu, hsupp]

theorem card_fin_filter (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    #((univ : Finset (Fin n)).filter (fun k : Fin n => P (k : ℕ))) = #((range n).filter P) := by
  refine card_bij (fun k _ => (k : ℕ)) (fun k hk => ?_) (fun a _ b _ h => Fin.ext h) (fun j hj => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hk
    simp only [mem_filter, mem_range]; exact ⟨k.2, hk⟩
  · simp only [mem_filter, mem_range] at hj
    exact ⟨⟨j, hj.1⟩, by simp [hj.2], rfl⟩

/-- **[D] Lemma 5** (`source-18b/deeper/proof.tex` l.272–304), order-free: all deviations at
least `-u`, at most `R` negative ones, at least `R` of them at least `u`, and `2R + u ≤ n'`. -/
theorem listOK_pairs {d : List ℤ} {u R : ℕ} (hn : 2 * R + u ≤ d.length)
    (hmin : ∀ j < d.length, -(u : ℤ) ≤ d.getD j 0)
    (hneg : #((range d.length).filter (fun j => d.getD j 0 < 0)) ≤ R)
    (hpos : R ≤ #((range d.length).filter (fun j => (u : ℤ) ≤ d.getD j 0))) : Scr.ListOK d := by
  classical
  set n := d.length with hndef
  have hget : ∀ k : Fin n, d[k] = d.getD k 0 := fun k => by
    rw [Fin.getElem_fin, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.2, Option.getD_some]
  rcases Nat.eq_zero_or_pos u with hu0 | hu
  · refine Scr.listOK_nonneg fun x hx => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    have := hmin j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hu0] at this
    simpa using this
  obtain ⟨Pp, hPs, hPc⟩ := exists_subset_card_eq hpos
  have hPr : Pp ⊆ range n := hPs.trans (filter_subset _ _)
  have hsub : (range n).filter (fun j => d.getD j 0 < 0) ⊆ range n \ Pp := by
    intro j hj
    simp only [mem_filter] at hj
    refine mem_sdiff.2 ⟨hj.1, fun h => ?_⟩
    have := (mem_filter.1 (hPs h)).2
    omega
  have hcard : R ≤ #(range n \ Pp) := by
    rw [card_sdiff_of_subset hPr, card_range]; omega
  obtain ⟨Nn, hN1, hN2, hNc⟩ := exists_subsuperset_card_eq hsub hneg hcard
  set f : ℕ → ℤ := fun j => if j ∈ Pp then (u : ℤ) else if j ∈ Nn then -(u : ℤ) else 0 with hf
  have hNP : ∀ j ∈ Nn, j ∉ Pp := fun j hj => (mem_sdiff.1 (hN2 hj)).2
  refine Scr.listOK_of_disp (fun k => f k) (fun k => ?_) ?_
  · rw [hget k]
    simp only [hf]
    split_ifs with h1 h2
    · exact (mem_filter.1 (hPs h1)).2
    · exact hmin k k.2
    · by_contra hlt
      exact h2 (hN1 (mem_filter.2 ⟨mem_range.2 k.2, by omega⟩))
  · have hM : Multiset.map (fun k : Fin n => f k) univ.val =
        Multiset.replicate R (u : ℤ) + Multiset.replicate R (-(u : ℤ)) +
          Multiset.replicate (n - 2 * R) 0 := by
      ext v
      rw [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def,
        card_fin_filter n (fun j => v = f j)]
      simp only [Multiset.count_add, Multiset.count_replicate]
      have hu' : (u : ℤ) ≠ -(u : ℤ) := by omega
      by_cases hv1 : v = u
      · subst hv1
        rw [if_pos rfl, if_neg (Ne.symm hu'), if_neg (by omega)]
        simp only [add_zero]
        rw [← hPc]; congr 1; ext j
        simp only [mem_filter, mem_range, hf]
        constructor
        · rintro ⟨-, h⟩; split_ifs at h with h1 h2
          · exact h1
          · omega
          · omega
        · intro h; exact ⟨mem_range.1 (hPr h), by simp [h]⟩
      by_cases hv2 : v = -(u : ℤ)
      · subst hv2
        rw [if_neg hu', if_pos rfl, if_neg (by omega)]
        simp only [add_zero, zero_add]
        rw [← hNc]; congr 1; ext j
        simp only [mem_filter, mem_range, hf]
        constructor
        · rintro ⟨-, h⟩; split_ifs at h with h1 h2
          · omega
          · exact h2
          · omega
        · intro h; exact ⟨mem_range.1 (mem_sdiff.1 (hN2 h)).1, by simp [h, hNP j h]⟩
      by_cases hv3 : v = 0
      · subst hv3
        rw [if_neg (by omega), if_neg (by omega), if_pos rfl, zero_add, zero_add]
        have e : (range n).filter (fun j => (0 : ℤ) = f j) = (range n \ Pp) \ Nn := by
          ext j
          simp only [mem_filter, mem_sdiff, mem_range, hf]
          constructor
          · rintro ⟨h0, h⟩; split_ifs at h with h1 h2
            · omega
            · omega
            · exact ⟨⟨h0, h1⟩, h2⟩
          · rintro ⟨⟨h0, h1⟩, h2⟩; exact ⟨h0, by simp [h1, h2]⟩
        rw [e, card_sdiff_of_subset hN2, card_sdiff_of_subset hPr, card_range, hPc, hNc]
        omega
      · rw [if_neg (Ne.symm hv1), if_neg (Ne.symm hv2), if_neg (Ne.symm hv3)]
        simp only [add_zero, card_eq_zero]
        ext j
        simp only [mem_filter, mem_range, hf, notMem_empty, iff_false, not_and]
        intro _
        split_ifs <;> omega
    rw [hM]; exact dispSum_pairs hu hn

/-- **Grouped lists** (`source-18b/zerop/stage.tex` Cor 2 l.211–219, `deeper/proof.tex`
l.306–314): rows `j < n'` in `r` nonempty groups `gr j < r` whose prefixes have mean at most the
overall mean; with `3a ≤ r` and `2a ≤ z`, deviations `min (gr j) z - a` pass. -/
theorem listOK_groups {d : List ℤ} {r a z : ℕ} (gr : ℕ → ℕ) (hr : 3 * a ≤ r) (hz : 2 * a ≤ z)
    (hne : ∀ t < r, ∃ j < d.length, gr j = t)
    (hpre : ∀ t ≤ r, r * #((range d.length).filter (fun j => gr j < t)) ≤ t * d.length)
    (hd : ∀ j < d.length, ((min (gr j) z : ℕ) : ℤ) - a ≤ d.getD j 0) : Scr.ListOK d := by
  classical
  set n := d.length with hndef
  set R := #((range n).filter (fun j => gr j < a)) with hR
  set Mid := (range n).filter (fun j => a ≤ gr j ∧ gr j < r - a) with hMid
  set Last := #((range n).filter (fun j => r - a ≤ gr j)) with hLast
  set X := #((range n).filter (fun j => gr j < r - a)) with hX
  have hXL : X + Last = n := by
    have := card_filter_add_card_filter_not (s := range n) (fun j => gr j < r - a)
    rw [card_range] at this
    have e : #((range n).filter (fun j => ¬ gr j < r - a)) = Last := by
      rw [hLast]; congr 1; ext j; simp only [mem_filter, not_lt]
    omega
  have h3 : R + #Mid + Last ≤ n := by
    have e1 := card_add_le (s := (range n).filter (fun j => gr j < a)) (t := Mid)
      (u := (range n).filter (fun j => gr j < r - a)) (fun j hj => by
        simp only [mem_filter] at hj ⊢; exact ⟨hj.1, by omega⟩)
      (fun j hj => by simp only [hMid, mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.2⟩)
      (by rw [disjoint_left]; intro j h1 h2; simp only [hMid, mem_filter] at h1 h2; omega)
    rw [← hR, ← hX] at e1
    omega
  have hmid : r - 2 * a ≤ #Mid := by
    have : Ico a (r - a) ⊆ Mid.image gr := fun t ht => by
      simp only [mem_Ico] at ht
      obtain ⟨j, hj, rfl⟩ := hne t (by omega)
      exact mem_image.2 ⟨j, by simp only [hMid, mem_filter, mem_range]; exact ⟨hj, ht⟩, rfl⟩
    have := (card_le_card this).trans card_image_le
    rw [Nat.card_Ico] at this
    omega
  have hRL : R ≤ Last := by
    rcases Nat.eq_zero_or_pos a with ha | ha
    · rw [hR, ha]; simp
    have hr0 : 0 < r := by omega
    have hA := hpre a (by omega)
    have hB := hpre (r - a) (by omega)
    rw [← hR] at hA
    rw [← hX] at hB
    have e : (r - a) * n + a * n = r * n := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have : r * R ≤ r * Last := by nlinarith
    exact Nat.le_of_mul_le_mul_left this hr0
  refine listOK_pairs (u := a) (R := R) (by omega) (fun j hj => by have := hd j hj; omega)
    ((card_le_card fun j hj => ?_).trans le_rfl) ((le_trans hRL (card_le_card fun j hj => ?_)))
  · simp only [mem_filter, mem_range] at hj ⊢
    refine ⟨hj.1, by_contra fun h => ?_⟩
    have := hd j hj.1
    have : a ≤ min (gr j) z := le_min (by omega) (by omega)
    omega
  · simp only [mem_filter, mem_range] at hj ⊢
    refine ⟨hj.1, ?_⟩
    have := hd j hj.1
    have : 2 * a ≤ min (gr j) z := le_min (by omega) hz
    omega

/-- **Maximal last lists with the old second saving** (`source-18b/zerop/stage.tex` Cor 2
l.248–258): leaf rows `j < D` at centres of rank `rk j < P` (every rank has a leaf,
`D ≤ P + e`), deviations `min (rk j) (P-1-g) - c` with `3c + e ≤ P` and `2c ≤ P - 1 - g`
pass, whatever the order of the centres. -/
theorem listOK_ranks {d : List ℤ} {P e c g : ℕ} (rk : ℕ → ℕ)
    (hrk : ∀ j < d.length, rk j < P) (hne : ∀ t < P, ∃ j < d.length, rk j = t)
    (hD : d.length ≤ P + e) (h3 : 3 * c + e ≤ P) (hg : 2 * c + g + 1 ≤ P)
    (hd : ∀ j < d.length, ((min (rk j) (P - 1 - g) : ℕ) : ℤ) - c ≤ d.getD j 0) : Scr.ListOK d := by
  classical
  set n := d.length with hndef
  set R := #((range n).filter (fun j => rk j < c)) with hR
  have himg : ∀ m, m ≤ P → P - m ≤ #((range n).filter (fun j => m ≤ rk j)) := fun m hm => by
    have : Ico m P ⊆ ((range n).filter (fun j => m ≤ rk j)).image rk := fun t ht => by
      simp only [mem_Ico] at ht
      obtain ⟨j, hj, rfl⟩ := hne t ht.2
      exact mem_image.2 ⟨j, by simp only [mem_filter, mem_range]; exact ⟨hj, ht.1⟩, rfl⟩
    have := (card_le_card this).trans card_image_le
    rwa [Nat.card_Ico] at this
  have hsplit : R + #((range n).filter (fun j => c ≤ rk j)) = n := by
    have := card_filter_add_card_filter_not (s := range n) (fun j => rk j < c)
    rw [card_range] at this
    have e : #((range n).filter (fun j => ¬ rk j < c)) = #((range n).filter (fun j => c ≤ rk j)) := by
      congr 1; ext j; simp only [mem_filter, not_lt]
    omega
  have h1 := himg c (by omega)
  have h2 := himg (2 * c) (by omega)
  have hRc : R ≤ c + e := by omega
  have hR2 : R ≤ P - 2 * c := by omega
  refine listOK_pairs (u := c) (R := R) (by omega) (fun j hj => by have := hd j hj; omega)
    ((card_le_card fun j hj => ?_).trans le_rfl) ((hR2.trans h2).trans (card_le_card fun j hj => ?_))
  · simp only [mem_filter, mem_range] at hj ⊢
    refine ⟨hj.1, by_contra fun h => ?_⟩
    have := hd j hj.1
    have : c ≤ min (rk j) (P - 1 - g) := le_min (by omega) (by omega)
    omega
  · simp only [mem_filter, mem_range] at hj ⊢
    refine ⟨hj.1, ?_⟩
    have := hd j hj.1
    have : 2 * c ≤ min (rk j) (P - 1 - g) := le_min hj.2 (by omega)
    omega

/-- **The split `I(v, z)`** (`source-18b/zerop/stage.tex` Cor 2 l.201–203): for
`I = min(P-1, ⌊(P-1+z)/2⌋, v+z)`, `c = max(0, I-z)`, `g = I - c`: `c ≤ v`, `g ≤ z`,
`g + 2c ≤ P - 1`. -/
theorem I_split (P v z : ℕ) :
    let I := min (P - 1) (min ((P - 1 + z) / 2) (v + z))
    I - z ≤ v ∧ I - (I - z) ≤ z ∧ I - (I - z) + 2 * (I - z) ≤ P - 1 := by
  intro I
  have h1 : I ≤ P - 1 := min_le_left _ _
  have h2 : I ≤ (P - 1 + z) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : I ≤ v + z := (min_le_right _ _).trans (min_le_right _ _)
  omega

/-! ## Theorem 1 -/

/-- **`source-18b/zerop/stage.tex`, Theorem 1** (l.74–163): the guarded first stage, any number
of guards, in the four cases `O`, `E`, `W`, `M` (statements `stage_ord`, `stage_exc`,
`stage_word`, `stage_max`). -/
theorem stage : type_of% @stage_ord ∧ type_of% @stage_exc ∧ type_of% @stage_word ∧
    type_of% @stage_max :=
  ⟨@stage_ord, @stage_exc, @stage_word, @stage_max⟩

end Stage

end SevenFifths
