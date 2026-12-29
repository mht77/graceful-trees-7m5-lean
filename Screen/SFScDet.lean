import SFLists

/-!
# `coefficient` through one integer determinant

`coefficient b ≠ 0` is read from `det A`, `A i j = B ^ w (j - i)` (or `0` when `j - i ∉ b`), with
mixed-radix weights `w` (`wtL`): the terms of weight exactly `E = Σ_{x ∈ b} w x` are the permutations
with displacement multiset `b` (`carry`), lower terms are below `B ^ E / 4`, higher terms are
multiples of `B ^ (E + 1)`. `det A` is computed by fraction-free elimination with checked exact
divisions (`bareC`, `bareC_abs`). `coefNZ` falls back to the row recursion when a check fails, so
`coefNZ_eq` and `okLD_eq` hold unconditionally.
-/

open Finset Matrix

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace Scr

/-! ## Fraction-free elimination -/

def gI (M : List (List ℤ)) (i j : ℕ) : ℤ := (M.getD i []).getD j 0

def toM (n : ℕ) (M : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => gI M i j

/-- Pivot row `k`: the rows `p · M_r - M_r0 · M_k` without their first entry, `r ≠ k`. -/
def stepN (M : List (List ℤ)) (k m : ℕ) : List (List ℤ) :=
  (List.range m).map fun i => (List.range m).map fun j =>
    gI M k 0 * gI M (if i < k then i else i + 1) (j + 1) -
      gI M (if i < k then i else i + 1) 0 * gI M k (j + 1)

/-- Bareiss elimination of an `(m+1) × (m+1)` matrix; `none` if a division is not exact. -/
def bareC : ℕ → ℤ → List (List ℤ) → Option ℤ
  | 0, _, M => some (gI M 0 0)
  | m + 1, prev, M =>
    match (List.range (m + 2)).find? (fun i => gI M i 0 != 0) with
    | none => some 0
    | some k =>
      if (stepN M k (m + 1)).all (fun r => r.all (fun x => x % prev == 0)) then
        bareC m (gI M k 0) ((stepN M k (m + 1)).map (fun r => r.map (· / prev)))
      else none

theorem det_pivot {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (k : Fin (n + 1)) :
    A k 0 ^ n * A.det = (-1) ^ (k : ℕ) * A k 0 *
      (Matrix.of fun i j : Fin n =>
        A k 0 * A (k.succAbove i) j.succ - A (k.succAbove i) 0 * A k j.succ).det := by
  set p := A k 0 with hp
  set v : Fin (n + 1) → ℤ := fun i => if i = k then 1 else p with hv
  set S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j => v i * A i j with hS
  set c : Fin (n + 1) → ℤ := fun i => if i = k then 0 else -A i 0 with hc
  set C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j => S i j + c i * S k j with hC
  have h1 : S.det = p ^ n * A.det := by
    rw [hS, det_mul_column]
    congr 1
    rw [Fin.prod_univ_succAbove _ k]
    simp only [hv, if_pos rfl, one_mul]
    rw [Finset.prod_congr rfl fun i _ => if_neg (Fin.succAbove_ne k i)]
    simp
  have h2 : C.det = S.det :=
    det_eq_of_forall_row_eq_smul_add_const c k (by simp [hc]) fun i j => rfl
  have h3 : C.det = (-1) ^ (k : ℕ) * p * (Matrix.of fun i j : Fin n =>
      p * A (k.succAbove i) j.succ - A (k.succAbove i) 0 * A k j.succ).det := by
    rw [det_succ_column_zero, Fin.sum_univ_succAbove _ k]
    have hz : ∀ i : Fin n, C (k.succAbove i) 0 = 0 := fun i => by
      simp only [hC, hS, hv, hc, Matrix.of_apply, if_neg (Fin.succAbove_ne k i), ↓reduceIte]
      ring
    simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    have hk0 : C k 0 = p := by simp [hC, hS, hv, hc, hp]
    rw [hk0]
    congr 2
    ext i j
    simp only [hC, hS, hv, hc, Matrix.submatrix_apply, Matrix.of_apply,
      if_neg (Fin.succAbove_ne k i), ↓reduceIte]
    ring
  rw [← h1, ← h2, h3]

theorem gI_stepN {M : List (List ℤ)} {k m i j : ℕ} (hi : i < m) (hj : j < m) :
    gI (stepN M k m) i j = gI M k 0 * gI M (if i < k then i else i + 1) (j + 1) -
      gI M (if i < k then i else i + 1) 0 * gI M k (j + 1) := by
  simp [gI, stepN, List.getD_eq_getElem?_getD, hi, hj]

theorem succAbove_val {n : ℕ} (k : Fin (n + 1)) (i : Fin n) :
    ((k.succAbove i : Fin (n + 1)) : ℕ) = (if (i : ℕ) < (k : ℕ) then (i : ℕ) else (i : ℕ) + 1 : ℕ) := by
  rcases lt_or_ge (Fin.castSucc i) k with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, if_pos (by simpa [Fin.lt_def] using h)]; rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ h, if_neg (by simp [Fin.le_def] at h; omega)]; rfl

theorem gI_map_div {N : List (List ℤ)} {prev : ℤ}
    (hc : N.all (fun r => r.all (fun x => x % prev == 0)) = true) (i j : ℕ) :
    prev * gI (N.map (fun r => r.map (· / prev))) i j = gI N i j := by
  simp only [gI, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases h : N[i]? with _ | r
  · simp
  · have hr := List.all_eq_true.1 hc r (List.mem_of_getElem? h)
    simp only [Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases h' : r[j]? with _ | x
    · simp
    · have hx := List.all_eq_true.1 hr x (List.mem_of_getElem? h')
      simp only [beq_iff_eq] at hx
      simp only [Option.map_some, Option.getD_some]
      exact Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hx)

/-- The elimination computes the determinant up to sign, scaled by the previous pivot. -/
theorem bareC_abs : ∀ (m : ℕ) (prev : ℤ) (M : List (List ℤ)) (r : ℤ),
    bareC m prev M = some r → |prev| ^ m * |r| = |(toM (m + 1) M).det|
  | 0, prev, M, r, h => by
    simp only [bareC, Option.some.injEq] at h
    subst h
    simp [toM]
  | m + 1, prev, M, r, h => by
    unfold bareC at h
    split at h
    · rename_i hf
      simp only [Option.some.injEq] at h
      subst h
      have : (toM (m + 2) M).det = 0 := by
        rw [det_succ_column_zero]
        refine Finset.sum_eq_zero fun i _ => ?_
        have := List.find?_eq_none.1 hf i (List.mem_range.2 i.2)
        simp only [bne_iff_ne, ne_eq, not_not] at this
        simp [toM, this]
      simp [this]
    · rename_i k hk
      split_ifs at h with hc
      have ih := bareC_abs m _ _ r h
      have hkm := List.mem_range.1 (List.mem_of_find?_eq_some hk)
      have hp0 : gI M k 0 ≠ 0 := by
        have := List.find?_some hk
        simpa using this
      have hpiv := det_pivot (toM (m + 1 + 1) M) ⟨k, hkm⟩
      have hN : (Matrix.of fun i j : Fin (m + 1) =>
          toM (m + 1 + 1) M ⟨k, hkm⟩ 0 * toM (m + 1 + 1) M ((⟨k, hkm⟩ : Fin (m + 2)).succAbove i) j.succ -
            toM (m + 1 + 1) M ((⟨k, hkm⟩ : Fin (m + 2)).succAbove i) 0 * toM (m + 1 + 1) M ⟨k, hkm⟩ j.succ) =
          prev • toM (m + 1) ((stepN M k (m + 1)).map (fun r => r.map (· / prev))) := by
        ext i j
        simp only [Matrix.smul_apply, smul_eq_mul, toM, Matrix.of_apply]
        rw [gI_map_div hc, gI_stepN i.2 j.2, succAbove_val]
        simp
      rw [hN, det_smul, Fintype.card_fin] at hpiv
      have hk0 : toM (m + 1 + 1) M ⟨k, hkm⟩ 0 = gI M k 0 := rfl
      rw [hk0] at hpiv
      set p := gI M k 0
      set D := (toM (m + 1 + 1) M).det
      set D' := (toM (m + 1) ((stepN M k (m + 1)).map (fun r => r.map (· / prev)))).det
      have ha := congrArg abs hpiv
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at ha
      rw [← ih] at ha
      have hpp : |p| ^ (m + 1) ≠ 0 := pow_ne_zero _ (abs_ne_zero.2 hp0)
      refine mul_left_cancel₀ hpp ?_
      rw [ha]
      ring

/-! ## Mixed-radix weights -/

/-- Weight of `x`: `1` at the first value, then the product of `(m + 1)` over the earlier values. -/
def wtL : List ℤ → List ℕ → ℤ → ℕ
  | z :: zs, m :: ms, x => if x = z then 1 else (m + 1) * wtL zs ms x
  | _, _, _ => 0

def dotV : List ℕ → List ℕ → ℕ
  | a :: as, m :: ms => a + (m + 1) * dotV as ms
  | _, _ => 0

theorem carry (ms : List ℕ) : ∀ (a : List ℕ), a.length = ms.length → (∀ x ∈ ms, 1 ≤ x) →
    dotV a ms = dotV ms ms → a.sum ≤ ms.sum → a = ms := by
  induction ms with
  | nil => intro a hl _ _ _; exact List.eq_nil_of_length_eq_zero hl
  | cons m0 ms ih =>
    intro a hl hm hd hs
    obtain ⟨a0, as, rfl⟩ : ∃ a0 as, a = a0 :: as := by
      cases a with
      | nil => simp at hl
      | cons a0 as => exact ⟨a0, as, rfl⟩
    simp only [dotV, List.sum_cons, List.length_cons] at hl hd hs
    have hm0 : 1 ≤ m0 := hm m0 (List.mem_cons_self ..)
    have hms : ∀ x ∈ ms, 1 ≤ x := fun x hx => hm x (List.mem_cons_of_mem _ hx)
    rcases le_or_gt (dotV ms ms) (dotV as ms) with hle | hlt
    · have heq : dotV as ms = dotV ms ms := by
        by_contra hne
        have : (m0 + 1) * (dotV ms ms + 1) ≤ (m0 + 1) * dotV as ms :=
          Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add] at this
        omega
      rw [heq] at hd
      have h0 : a0 = m0 := by omega
      subst h0
      rw [ih as (by omega) hms heq (by omega)]
    · exfalso
      obtain ⟨q, hq⟩ : ∃ q, dotV ms ms = dotV as ms + (q + 1) := ⟨dotV ms ms - dotV as ms - 1, by omega⟩
      have hd' : a0 = m0 + (m0 + 1) * (q + 1) := by
        rw [hq, Nat.mul_add] at hd; omega
      have hmq : q + 1 ≤ m0 * (q + 1) := Nat.le_mul_of_pos_left _ hm0
      obtain ⟨m1, ms2, rfl⟩ : ∃ m1 ms2, ms = m1 :: ms2 := by
        cases ms with
        | nil => simp [dotV] at hlt
        | cons m1 ms2 => exact ⟨m1, ms2, rfl⟩
      obtain ⟨a1, as2, rfl⟩ : ∃ a1 as2, as = a1 :: as2 := by
        cases as with
        | nil => simp at hl
        | cons a1 as2 => exact ⟨a1, as2, rfl⟩
      have key := ih ((a1 + (q + 1)) :: as2) (by simpa using hl) hms
        (by simp only [dotV] at hq ⊢; omega) (by simp only [List.sum_cons] at hs ⊢; rw [hd', Nat.add_mul] at hs; omega)
      have := congrArg List.sum key
      simp only [List.sum_cons] at this hs
      rw [hd', Nat.add_mul] at hs
      omega

theorem bridge (zs : List ℤ) : ∀ (ms : List ℕ), zs.Nodup → ms.length = zs.length →
    ∀ X : Multiset ℤ, (∀ x ∈ X, x ∈ zs) →
      (X.map (wtL zs ms)).sum = dotV (zs.map X.count) ms ∧ Multiset.card X = (zs.map X.count).sum := by
  induction zs with
  | nil =>
    intro ms _ _ X hX
    have : X = 0 := Multiset.eq_zero_of_forall_notMem fun x hx => by simpa using hX x hx
    subst this
    cases ms <;> simp [dotV]
  | cons z zs ih =>
    intro ms hnd hl X hX
    obtain ⟨m, ms, rfl⟩ : ∃ m ms', ms = m :: ms' := by
      cases ms with
      | nil => simp at hl
      | cons m ms' => exact ⟨m, ms', rfl⟩
    rw [List.nodup_cons] at hnd
    set Y := X.filter (· ≠ z)
    have hY : ∀ x ∈ Y, x ∈ zs := fun x hx => by
      rw [Multiset.mem_filter] at hx
      have := hX x hx.1
      rw [List.mem_cons] at this
      exact this.resolve_left hx.2
    obtain ⟨h1, h2⟩ := ih ms hnd.2 (by simpa using hl) Y hY
    have hc : zs.map Y.count = zs.map X.count := List.map_congr_left fun x hx => by
      refine Multiset.count_filter_of_pos ?_
      rintro rfl; exact hnd.1 hx
    have hsplit := Multiset.filter_add_not (· = z) X
    have hrep : X.filter (· = z) = Multiset.replicate (X.count z) z := Multiset.filter_eq' X z
    have hYw : (Y.map (wtL (z :: zs) (m :: ms))).sum = (m + 1) * (Y.map (wtL zs ms)).sum := by
      rw [← Multiset.sum_map_mul_left]
      refine congrArg _ (Multiset.map_congr rfl fun x hx => ?_)
      rw [Multiset.mem_filter] at hx
      simp [wtL, hx.2]
    constructor
    · conv_lhs => rw [← hsplit]
      rw [Multiset.map_add, Multiset.sum_add, hrep, hYw, h1, hc]
      simp [wtL, dotV]
    · conv_lhs => rw [← hsplit]
      rw [Multiset.card_add, hrep, Multiset.card_replicate, h2, hc]
      simp

/-! ## The determinant and its digit `E` -/

def wtOf (b : List ℤ) : ℤ → ℕ := wtL b.dedup (b.dedup.map b.count)

def EOf (b : List ℤ) : ℕ := (b.map (wtOf b)).sum

/-- `A i j = 2 ^ (s · w (j - i))` on the support of `b`, else `0`. -/
def matL (b : List ℤ) (s : ℕ) : List (List ℤ) :=
  (List.range b.length).map fun (i : ℕ) => (List.range b.length).map fun (j : ℕ) =>
    if (j : ℤ) - (i : ℤ) ∈ b.dedup then ((2 ^ (s * wtOf b ((j : ℤ) - (i : ℤ))) : ℕ) : ℤ) else 0

theorem gI_matL {b : List ℤ} {s i j : ℕ} (hi : i < b.length) (hj : j < b.length) :
    gI (matL b s) i j =
      if (j : ℤ) - (i : ℤ) ∈ b.dedup then ((2 ^ (s * wtOf b ((j : ℤ) - (i : ℤ))) : ℕ) : ℤ) else 0 := by
  simp only [gI, matL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    List.getElem?_range hj, Option.map_some, Option.getD_some]

def dM {n : ℕ} (σ : Equiv.Perm (Fin n)) : Multiset ℤ :=
  Multiset.map (fun i : Fin n => ((i : ℕ) : ℤ) - (σ i : ℕ)) univ.val

theorem dM_inv {n : ℕ} (ρ : Equiv.Perm (Fin n)) : dM ρ⁻¹ = dispMS ρ := by
  unfold dM dispMS
  rw [← map_univ_perm _ ρ]
  congr 1
  funext m
  simp

theorem key_mult (b : List ℤ) (X : Multiset ℤ) (hcard : Multiset.card X = b.length)
    (hX : ∀ x ∈ X, x ∈ b.dedup) : (X.map (wtOf b)).sum = EOf b ↔ X = (b : Multiset ℤ) := by
  have hnd := List.nodup_dedup b
  have hl : (b.dedup.map b.count).length = b.dedup.length := by simp
  have hbX : ∀ x ∈ (b : Multiset ℤ), x ∈ b.dedup := fun x hx => List.mem_dedup.2 (Multiset.mem_coe.1 hx)
  obtain ⟨hb1, hb2⟩ := bridge b.dedup _ hnd hl (b : Multiset ℤ) hbX
  have hcb : b.dedup.map (b : Multiset ℤ).count = b.dedup.map b.count :=
    List.map_congr_left fun x _ => Multiset.coe_count x b
  rw [hcb] at hb1 hb2
  have hE : EOf b = dotV (b.dedup.map b.count) (b.dedup.map b.count) := by
    rw [← hb1]; simp [EOf, wtOf]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := bridge b.dedup _ hnd hl X hX
    have hm : ∀ x ∈ b.dedup.map b.count, 1 ≤ x := by
      simp only [List.mem_map]
      rintro _ ⟨z, hz, rfl⟩
      exact List.count_pos_iff.2 (List.mem_dedup.1 hz)
    have hc := carry _ (b.dedup.map X.count) (by simp) hm (h1.symm.trans (h.trans hE))
      (by rw [← h2, hcard, ← hb2]; simp)
    refine Multiset.ext.2 fun x => ?_
    rw [Multiset.coe_count]
    by_cases hx : x ∈ b.dedup
    · exact (List.map_inj_left.1 hc) x hx
    · have h1 : x ∉ X := fun h => hx (hX x h)
      have h2 : x ∉ b := fun h => hx (List.mem_dedup.2 h)
      rw [Multiset.count_eq_zero.2 h1, List.count_eq_zero.2 h2]
  · rintro rfl
    simp [EOf]

theorem toM_cast {n m : ℕ} (M : List (List ℤ)) (h : n = m) : (toM n M).det = (toM m M).det := by
  subst h; rfl

theorem perm_sign_abs {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : ℤ) :
    |((Equiv.Perm.sign σ : ℤˣ) : ℤ) * x| = |x| := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem det_split (b : List ℤ) (s : ℕ) : ∃ Lo K : ℤ,
    (toM b.length (matL b s)).det = Lo + ((2 ^ s : ℕ) : ℤ) ^ EOf b * coefficient b +
      ((2 ^ s : ℕ) : ℤ) ^ (EOf b + 1) * K ∧
    ((2 ^ s : ℕ) : ℤ) * |Lo| ≤ (b.length).factorial * ((2 ^ s : ℕ) : ℤ) ^ EOf b ∧
    |coefficient b| ≤ (b.length).factorial := by
  classical
  set n := b.length with hn
  set B : ℤ := ((2 ^ s : ℕ) : ℤ) with hB
  have hB1 : 1 ≤ B := by rw [hB]; exact_mod_cast Nat.one_le_two_pow
  set E := EOf b
  let inS : Equiv.Perm (Fin n) → Prop := fun σ => ∀ x ∈ dM σ, x ∈ b.dedup
  let e : Equiv.Perm (Fin n) → ℕ := fun σ => ((dM σ).map (wtOf b)).sum
  have hterm : ∀ σ : Equiv.Perm (Fin n), ∏ i, toM n (matL b s) (σ i) i =
      if inS σ then B ^ e σ else 0 := fun σ => by
    have he : ∀ i : Fin n, toM n (matL b s) (σ i) i =
        if ((i : ℕ) : ℤ) - (σ i : ℕ) ∈ b.dedup then B ^ wtOf b (((i : ℕ) : ℤ) - (σ i : ℕ)) else 0 := by
      intro i
      show gI (matL b s) (σ i) i = _
      rw [gI_matL (σ i).2 i.2]
      split_ifs <;> simp [hB, pow_mul]
    simp only [he]
    rw [Finset.prod_ite_zero, Finset.prod_pow_eq_pow_sum]
    congr 1
    · simp only [inS, dM, Multiset.forall_mem_map_iff, Finset.mem_univ, true_implies]
      exact propext ⟨fun h i _ => h i, fun h i => h i (by simp)⟩
    · simp only [e, dM, Multiset.map_map]
      rfl
  have hcard : ∀ σ : Equiv.Perm (Fin n), Multiset.card (dM σ) = b.length := fun σ => by
    simp [dM, hn]
  have hbin : ∀ σ : Equiv.Perm (Fin n), dM σ = (b : Multiset ℤ) → inS σ := fun σ h x hx => by
    rw [h] at hx; exact List.mem_dedup.2 (Multiset.mem_coe.1 hx)
  have hkey : ∀ σ : Equiv.Perm (Fin n), inS σ → (e σ = E ↔ dM σ = (b : Multiset ℤ)) :=
    fun σ h => key_mult b (dM σ) (hcard σ) h
  let lo : Equiv.Perm (Fin n) → ℤ := fun σ => if inS σ ∧ e σ < E then B ^ e σ else 0
  let hi : Equiv.Perm (Fin n) → ℤ := fun σ => if inS σ ∧ E < e σ then B ^ (e σ - E - 1) else 0
  let mid : Equiv.Perm (Fin n) → ℤ := fun σ => if dM σ = (b : Multiset ℤ) then 1 else 0
  have hsplit : ∀ σ : Equiv.Perm (Fin n), (if inS σ then B ^ e σ else 0) =
      lo σ + B ^ E * mid σ + B ^ (E + 1) * hi σ := fun σ => by
    simp only [lo, hi, mid]
    by_cases hin : inS σ
    · rcases lt_trichotomy (e σ) E with h | h | h
      · have : dM σ ≠ b := fun h' => by have := (hkey σ hin).2 h'; omega
        simp [hin, h, this, not_lt.2 h.le]
      · have : dM σ = b := (hkey σ hin).1 h
        simp [hin, h, this]
      · have : dM σ ≠ b := fun h' => by have := (hkey σ hin).2 h'; omega
        simp only [hin, true_and, h, if_true, not_lt.2 h.le, if_false, this, mul_zero, zero_add]
        rw [← pow_add]; congr 1; omega
    · have : dM σ ≠ b := fun h' => hin (hbin σ h')
      simp [hin, this]
  have hmid : ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * mid σ = coefficient b := by
    rw [coefficient_eq]
    unfold dispSum
    rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [mid, Equiv.inv_apply, dM_inv, Equiv.Perm.sign_inv]
    split_ifs <;> simp
  refine ⟨∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * lo σ,
    ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * hi σ, ?_, ?_, ?_⟩
  · rw [det_apply]
    simp only [Units.smul_def, smul_eq_mul, hterm, hsplit]
    have h4 : ∀ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
        (lo σ + B ^ E * mid σ + B ^ (E + 1) * hi σ) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * lo σ +
          B ^ E * (((Equiv.Perm.sign σ : ℤˣ) : ℤ) * mid σ) +
          B ^ (E + 1) * (((Equiv.Perm.sign σ : ℤˣ) : ℤ) * hi σ) := fun σ => by ring
    rw [Finset.sum_congr rfl fun σ _ => h4 σ, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hmid]
  · have h1 := Finset.abs_sum_le_sum_abs (fun σ : Equiv.Perm (Fin n) =>
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * lo σ) Finset.univ
    simp only [perm_sign_abs] at h1
    have h2 : ∀ σ : Equiv.Perm (Fin n), B * |lo σ| ≤ B ^ E := fun σ => by
      simp only [lo]
      split_ifs with h
      · rw [abs_of_nonneg (by positivity), ← pow_succ']
        exact pow_le_pow_right₀ hB1 h.2
      · simp; positivity
    calc B * |∑ σ, ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * lo σ| ≤ B * ∑ σ, |lo σ| :=
          mul_le_mul_of_nonneg_left h1 (by omega)
      _ = ∑ σ, B * |lo σ| := Finset.mul_sum _ _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), B ^ E := Finset.sum_le_sum fun σ _ => h2 σ
      _ = (b.length).factorial * B ^ E := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, hn]
  · rw [← hmid]
    calc |∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * mid σ|
        ≤ ∑ σ : Equiv.Perm (Fin n), |((Equiv.Perm.sign σ : ℤˣ) : ℤ) * mid σ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), (1 : ℤ) := Finset.sum_le_sum fun σ _ => by
          rw [perm_sign_abs]; simp only [mid]; split_ifs <;> simp
      _ = (b.length).factorial := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; simp [hn]

theorem resid (Lo c K B H : ℤ) (hB : 1 ≤ B) (hH : 1 ≤ H) (hLo : 4 * |Lo| ≤ H) (hc : 4 * |c| ≤ B) :
    (2 * H ≤ 4 * ((Lo + H * c + B * H * K) % (B * H)) ∧
      4 * ((Lo + H * c + B * H * K) % (B * H)) ≤ 4 * B * H - 2 * H) ↔ c ≠ 0 := by
  rw [show Lo + H * c + B * H * K = (Lo + H * c) + (B * H) * K by ring, Int.add_mul_emod_self_left]
  set Q := B * H with hQ
  have hHQ : H ≤ Q := by rw [hQ]; nlinarith
  have hL := abs_le.1 (show |Lo| ≤ H / 4 + H by omega)
  have hL1 : -H ≤ 4 * Lo := by have := neg_abs_le Lo; omega
  have hL2 : 4 * Lo ≤ H := by have := le_abs_self Lo; omega
  have hP : -Q ≤ 4 * (H * c) ∧ 4 * (H * c) ≤ Q := by
    have h1 := abs_le.1 (show |c| ≤ |c| from le_rfl)
    constructor <;> rcases le_or_gt 0 c with h | h
    · nlinarith
    · rw [abs_of_neg h] at hc; nlinarith
    · rw [abs_of_nonneg h] at hc; nlinarith
    · nlinarith
  have hP2 : 0 < c → H ≤ H * c := fun h => by nlinarith
  have hP3 : c < 0 → H * c ≤ -H := fun h => by nlinarith
  have key : ∀ x, -Q ≤ x → x < Q → (x % Q = x ∧ 0 ≤ x) ∨ (x % Q = x + Q ∧ x < 0) := by
    intro x h1 h2
    rcases le_or_gt 0 x with h | h
    · exact Or.inl ⟨Int.emod_eq_of_lt h h2, h⟩
    · refine Or.inr ⟨?_, h⟩
      rw [← Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  have hx := key (Lo + H * c) (by omega) (by omega)
  have hQ4 : 4 * B * H = 4 * Q := by rw [hQ]; ring
  rw [hQ4]
  rcases lt_trichotomy c 0 with h | h | h
  · have := hP3 h
    simp only [ne_eq, h.ne, not_false_eq_true, iff_true]
    rcases hx with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> omega
  · subst h
    simp only [mul_zero, add_zero, ne_eq, not_true_eq_false, iff_false, not_and, not_le] at hx ⊢
    rcases hx with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> omega
  · have := hP2 h
    simp only [ne_eq, h.ne', not_false_eq_true, iff_true]
    rcases hx with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> omega

/-- Least `s < 64` with `4 n! ≤ 2^s`. -/
def sOf (n : ℕ) : ℕ := ((List.range 64).find? fun s => decide (4 * n.factorial ≤ 2 ^ s)).getD 64

/-- `some (coefficient b ≠ 0)` read from the determinant, `none` if a check fails. -/
def detTest (b : List ℤ) : Option Bool :=
  if 0 < b.length ∧ 4 * (b.length).factorial ≤ 2 ^ sOf b.length then
    (bareC (b.length - 1) 1 (matL b (sOf b.length))).map fun D =>
      decide (2 * ((2 ^ (sOf b.length * EOf b) : ℕ) : ℤ) ≤
          4 * (D % (((2 ^ sOf b.length : ℕ) : ℤ) * ((2 ^ (sOf b.length * EOf b) : ℕ) : ℤ))) ∧
        4 * (D % (((2 ^ sOf b.length : ℕ) : ℤ) * ((2 ^ (sOf b.length * EOf b) : ℕ) : ℤ))) ≤
          4 * ((2 ^ sOf b.length : ℕ) : ℤ) * ((2 ^ (sOf b.length * EOf b) : ℕ) : ℤ) -
            2 * ((2 ^ (sOf b.length * EOf b) : ℕ) : ℤ))
  else none

theorem detTest_spec (b : List ℤ) (x : Bool) (h : detTest b = some x) :
    x = decide (coefficient b ≠ 0) := by
  unfold detTest at h
  split_ifs at h with hc
  obtain ⟨D, hD, rfl⟩ := Option.map_eq_some_iff.1 h
  set s := sOf b.length
  have habs := bareC_abs _ 1 _ D hD
  rw [abs_one, one_pow, one_mul, toM_cast _ (Nat.sub_add_cancel hc.1)] at habs
  obtain ⟨Lo, K, hdet, hLo, hcoef⟩ := det_split b s
  set B : ℤ := ((2 ^ s : ℕ) : ℤ) with hB
  have hB1 : 1 ≤ B := by rw [hB]; exact_mod_cast Nat.one_le_two_pow
  have hH : ((2 ^ (s * EOf b) : ℕ) : ℤ) = B ^ EOf b := by rw [hB]; push_cast; rw [pow_mul]
  have hH1 : 1 ≤ B ^ EOf b := one_le_pow₀ hB1
  have hf : 4 * ((b.length).factorial : ℤ) ≤ B := by rw [hB]; exact_mod_cast hc.2
  have hLo4 : 4 * |Lo| ≤ B ^ EOf b := by
    have : B * (4 * |Lo|) ≤ B * B ^ EOf b := by nlinarith [abs_nonneg Lo]
    exact le_of_mul_le_mul_left this (by omega)
  have hc4 : 4 * |coefficient b| ≤ B := by omega
  rw [hH]
  rcases abs_eq_abs.1 habs with e | e
  · rw [e, hdet, pow_succ, show B ^ EOf b * B * K = B * B ^ EOf b * K by ring]
    exact decide_eq_decide.2 (resid Lo (coefficient b) K B (B ^ EOf b) hB1 hH1 hLo4 hc4)
  · rw [e, hdet, pow_succ]
    have := resid (-Lo) (-coefficient b) (-K) B (B ^ EOf b) hB1 hH1 (by rwa [abs_neg])
      (by rwa [abs_neg])
    rw [show -(Lo + B ^ EOf b * coefficient b + B ^ EOf b * B * K) =
      -Lo + B ^ EOf b * -coefficient b + B * B ^ EOf b * -K by ring]
    refine decide_eq_decide.2 (this.trans ?_)
    simp

/-- `coefficient b ≠ 0`, by the determinant when its checks pass. -/
def coefNZ (b : List ℤ) : Bool :=
  match detTest b with
  | some x => x
  | none => decide (coefficient b ≠ 0)

theorem coefNZ_eq (b : List ℤ) : coefNZ b = decide (coefficient b ≠ 0) := by
  unfold coefNZ
  split
  · rename_i x h; exact detTest_spec b x h
  · rfl

/-- `okL` with `coefNZ` for the coefficient tests. -/
def okLD (d : List ℤ) : Bool :=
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
        if coefNZ (neg' ++ sortZ (fill none rest left)) then true
        else
          let lim := capOf d (n * (d.foldr max 0).toNat + 1) 0
          coefNZ (neg' ++ sortZ (fill (some lim) rest left))

theorem okLD_eq (d : List ℤ) : okLD d = okL d := by
  unfold okLD okL
  simp only [coefNZ_eq, decide_eq_true_eq]
  split
  · rfl
  · congr 1

end Scr

end SevenFifths
