import SFScore
import SFHalf

/-!
# The list tests of the local screen

Soundness of the list tests of `SFScore.lean` (`source/cut/proof.tex` l.293–316,
`source/zero/scores.tex` l.58–70, `source/zerolists/proof.tex` l.14–120,
`source/deeper/proof.tex` Lemma 5, `source/digitwork/half.tex`).

The common tool is the coefficient criterion (`listOK_of_disp`): if the permutations of
`0..n-1` whose displacement multiset is that of `z ≤ d` have nonzero signed count `dispSum`,
then `d` passes. Its proof relates the coefficient of `V(x)²` at exponents `n - 1 + zᵢ` to
`dispSum` (`coeff_V2`) and applies the Combinatorial Nullstellensatz as `PairedSurplus.lists_core`
does. The row recursion `coefficient` of `okL` computes `dispSum` (`coefficient_eq`).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace Scr

open MvPolynomial

/-! ## Displacement counts -/

/-- The displacements `ρ m - m` of a permutation. -/
def dispMS {n : ℕ} (ρ : Equiv.Perm (Fin n)) : Multiset ℤ :=
  Multiset.map (fun m : Fin n => (ρ m : ℤ) - m) univ.val

/-- Signed count of the permutations of `0..n-1` with displacement multiset `Z`. -/
noncomputable def dispSum (n : ℕ) (Z : Multiset ℤ) : ℤ :=
  ∑ ρ : Equiv.Perm (Fin n), if dispMS ρ = Z then (Equiv.Perm.sign ρ : ℤ) else 0

theorem map_univ_perm {n : ℕ} {α : Type*} (f : Fin n → α) (β : Equiv.Perm (Fin n)) :
    Multiset.map (fun k => f (β k)) univ.val = Multiset.map f univ.val := by
  rw [show (fun k => f (β k)) = f ∘ β from rfl, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem exists_perm_comp {n : ℕ} {f g : Fin n → ℤ}
    (h : Multiset.map f univ.val = Multiset.map g univ.val) :
    ∃ ε : Equiv.Perm (Fin n), ∀ k, f (ε k) = g k := by
  classical
  have hc : ∀ c, Fintype.card {k // g k = c} = Fintype.card {k // f k = c} := fun c => by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at this
    have e : ∀ F : Fin n → ℤ, #(univ.filter fun k => F k = c) =
        (Multiset.filter (fun a => c = F a) univ.val).card := fun F => by
      rw [Finset.card_def, Finset.filter_val]
      congr 1
      exact Multiset.filter_congr fun _ _ => eq_comm
    rw [e, e]; exact this.symm
  exact ⟨Equiv.ofFiberEquiv (fun c => Fintype.equivOfCardEq (hc c)),
    fun k => Equiv.ofFiberEquiv_map _ k⟩

/-- Stabiliser of `z` under permutations of the indices. -/
noncomputable def stab {n : ℕ} (z : Fin n → ℤ) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun γ => ∀ k, z (γ k) = z k

theorem stab_pos {n : ℕ} (z : Fin n → ℤ) : 0 < #(stab z) :=
  card_pos.2 ⟨1, by simp [stab]⟩

theorem card_fiber {n : ℕ} (ρ : Equiv.Perm (Fin n)) (z : Fin n → ℤ) :
    #(univ.filter fun β : Equiv.Perm (Fin n) => ∀ i, (ρ (β i) : ℤ) - β i = z i) =
      if dispMS ρ = Multiset.map z univ.val then #(stab z) else 0 := by
  split_ifs with h
  · obtain ⟨ε, hε⟩ := exists_perm_comp (f := fun m : Fin n => (ρ m : ℤ) - m) h
    symm
    refine card_bij' (fun γ _ => ε * γ) (fun β _ => ε⁻¹ * β) (fun γ hγ => ?_) (fun β hβ => ?_)
      (fun γ _ => by simp) (fun β _ => by simp)
    · simp only [stab, mem_filter, mem_univ, true_and] at hγ ⊢
      intro i
      simp only [Equiv.Perm.mul_apply]
      rw [hε, hγ]
    · simp only [stab, mem_filter, mem_univ, true_and] at hβ ⊢
      intro k
      rw [← hε]
      simp [hβ]
  · refine card_eq_zero.2 (eq_empty_of_forall_notMem fun β hβ => h ?_)
    simp only [mem_filter, mem_univ, true_and] at hβ
    rw [dispMS, ← map_univ_perm _ β]
    exact congrArg (fun F => Multiset.map F univ.val) (funext hβ)

/-- The coefficient of `V(x)²` at exponents `n - 1 + zₖ` (`source/zerolists/proof.tex` l.14–31):
the reversal sign, times the stabiliser size (a product of factorials), times `dispSum`. -/
theorem coeff_V2 {n : ℕ} (z : Fin n → ℤ) (t : Fin n → ℕ) (ht : ∀ k, (t k : ℤ) = n - 1 + z k) :
    coeff (Finsupp.equivFunOnFinite.symm t)
      ((∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) ℤ)) *
        ∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) ℤ)) =
      (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) * #(stab z) *
        dispSum n (Multiset.map z univ.val) := by
  classical
  rw [coeff_vdm_sq, Finset.sum_comm, ← Equiv.sum_comp (Equiv.mulLeft Fin.revPerm)]
  have step : ∀ β : Equiv.Perm (Fin n),
      (∑ σ : Equiv.Perm (Fin n), if ∀ i, (σ i : ℕ) + (Equiv.mulLeft Fin.revPerm β) i = t i then
        ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign (Equiv.mulLeft Fin.revPerm β) : ℤ)) else 0) =
      ∑ ρ : Equiv.Perm (Fin n), if ∀ i, (ρ (β i) : ℤ) - β i = z i then
        (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) * Equiv.Perm.sign ρ else 0 := by
    intro β
    rw [← Equiv.sum_comp (Equiv.mulRight β)]
    refine sum_congr rfl fun ρ _ => ?_
    have hc : (∀ i, ((Equiv.mulRight β ρ) i : ℕ) + (Equiv.mulLeft Fin.revPerm β) i = t i) ↔
        ∀ i, (ρ (β i) : ℤ) - β i = z i := by
      refine forall_congr' fun i => ?_
      simp only [Equiv.coe_mulRight, Equiv.coe_mulLeft, Equiv.Perm.mul_apply, Fin.revPerm_apply,
        Fin.val_rev]
      have := ht i
      have := (β i).2
      omega
    rw [if_congr hc rfl rfl]
    split_ifs
    · simp only [Equiv.coe_mulRight, Equiv.coe_mulLeft, Equiv.Perm.sign_mul, Units.val_mul]
      have h1 := Int.units_mul_self (Equiv.Perm.sign β)
      have h2 : ((Equiv.Perm.sign β : ℤ)) * (Equiv.Perm.sign β : ℤ) = 1 := by
        rw [← Units.val_mul, h1]; rfl
      rw [show ∀ a b c : ℤ, a * b * (c * b) = c * a * (b * b) from fun a b c => by ring, h2, mul_one]
    · rfl
  simp only [step]
  rw [Finset.sum_comm]
  unfold dispSum
  rw [Finset.mul_sum]
  refine sum_congr rfl fun ρ _ => ?_
  rw [← Finset.sum_filter, sum_const, card_fiber, nsmul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-! ## The Combinatorial Nullstellensatz step -/

theorem exists_of_coeffV {n : ℕ} (t : Fin n → ℕ)
    (hne : coeff (Finsupp.equivFunOnFinite.symm t)
      ((∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) ℤ)) *
        ∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) ℤ)) ≠ 0)
    (y : Fin n → ℤ) (S : Fin n → Finset ℤ) (hS : ∀ k, t k < #(S k)) :
    ∃ x : Fin n → ℤ, (∀ k, x k ∈ S k) ∧ Function.Injective x ∧
      Function.Injective (fun k => x k + y k) := by
  classical
  set T : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm t with hT
  set V : MvPolynomial (Fin n) ℤ := ∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i) with hV
  set W : MvPolynomial (Fin n) ℤ :=
    ∏ i : Fin n, ∏ j ∈ Ioi i, ((X j + C (y j)) - (X i + C (y i))) with hW
  set N : ℕ := ∑ i : Fin n, ∑ _j ∈ Ioi i, 1 with hN
  obtain ⟨hVd, hWd, hVW⟩ := top_VW y
  have hdegT : T.degree = N + N := by
    obtain ⟨σ, τ, hστ⟩ : ∃ σ τ : Equiv.Perm (Fin n), ∀ i, (σ i : ℕ) + τ i = t i := by
      by_contra hc
      push Not at hc
      apply hne
      rw [hT, hV, coeff_vdm_sq]
      exact sum_eq_zero fun σ _ => sum_eq_zero fun τ _ => if_neg (by
        push Not; exact hc σ τ)
    have h1 : N = ∑ k : Fin n, (n - 1 - k) := by
      rw [hN]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_const, smul_eq_mul, mul_one, Fin.card_Ioi]
    have h3 : ∑ k : Fin n, (k : ℕ) = ∑ k : Fin n, (n - 1 - k) := by
      rw [← Equiv.sum_comp Fin.revPerm (fun k => (k : ℕ))]
      refine sum_congr rfl fun k _ => ?_
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [Finsupp.degree_eq_sum, hT]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    rw [← sum_congr rfl fun i _ => hστ i, sum_add_distrib,
      Equiv.sum_comp σ (fun k => (k : ℕ)), Equiv.sum_comp τ (fun k => (k : ℕ)), h3, ← h1]
  have hne' : coeff T (V * W) ≠ 0 := by
    rwa [← coeff_top_mul hVd hVd (fun _ _ => rfl) hVd hWd hVW T (by omega)]
  have htot : (V * W).totalDegree = T.degree :=
    le_antisymm ((totalDegree_mul _ _).trans ((add_le_add hVd hWd).trans hdegT.ge))
      (le_totalDegree (mem_support_iff.mpr hne'))
  obtain ⟨s, hsS, hev⟩ := combinatorial_nullstellensatz_exists_eval_nonzero (V * W) T hne' htot S
    (fun i => by simpa [hT] using hS i)
  rw [map_mul] at hev
  refine ⟨s, hsS, ?_, ?_⟩
  · have h1 := left_ne_zero_of_mul hev
    simp only [hV, map_prod, map_sub, eval_X] at h1
    rw [← Matrix.det_vandermonde] at h1
    exact Matrix.det_vandermonde_ne_zero_iff.mp h1
  · have h1 := right_ne_zero_of_mul hev
    simp only [hW, map_prod, map_sub, map_add, eval_X, eval_C] at h1
    rw [← Matrix.det_vandermonde (fun k => s k + y k)] at h1
    exact Matrix.det_vandermonde_ne_zero_iff.mp h1

/-- `ListOK` from its version on `Fin n`. -/
theorem listOK_of_fin {d : List ℤ} (H : ∀ (S : Fin d.length → Finset ℤ) (y : Fin d.length → ℤ),
    (∀ k : Fin d.length, (d.length : ℤ) + d[k] ≤ #(S k)) →
    ∃ x : Fin d.length → ℤ, (∀ k, x k ∈ S k) ∧ Function.Injective x ∧
      Function.Injective (fun k => x k + y k)) : ListOK d := by
  intro L w hL
  obtain ⟨x, hxS, hinj, hinj2⟩ := H (fun k => L k) (fun k => w k) (fun k => by
    have := hL k k.2
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.2, Option.getD_some] at this)
  refine ⟨fun j => if hj : j < d.length then x ⟨j, hj⟩ else 0, fun j hj => ?_,
    fun i hi j hj hij => ?_⟩
  · simp only [dif_pos hj]; exact hxS ⟨j, hj⟩
  · simp only [dif_pos hi, dif_pos hj]
    have hne : (⟨i, hi⟩ : Fin d.length) ≠ ⟨j, hj⟩ := fun h => hij (Fin.ext_iff.1 h)
    exact ⟨fun h => hne (hinj h), fun h => hne (hinj2 h)⟩

/-- **The coefficient criterion**: `z ≤ d` with nonzero signed displacement count. -/
theorem listOK_of_disp {d : List ℤ} (z : Fin d.length → ℤ) (hz : ∀ k : Fin d.length, z k ≤ d[k])
    (h : dispSum d.length (Multiset.map z univ.val) ≠ 0) : ListOK d := by
  refine listOK_of_fin fun S y hS => ?_
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Equiv.Perm (Fin d.length), dispMS ρ = Multiset.map z univ.val := by
    by_contra hc
    push Not at hc
    exact h (sum_eq_zero fun ρ _ => if_neg (hc ρ))
  have hzr : ∀ k, -((d.length : ℤ) - 1) ≤ z k := fun k => by
    have hk : z k ∈ dispMS ρ := by rw [hρ]; exact Multiset.mem_map_of_mem _ (mem_univ k)
    obtain ⟨m, -, hm⟩ := Multiset.mem_map.1 hk
    have := (ρ m).2
    have := m.2
    omega
  set t : Fin d.length → ℕ := fun k => (d.length - 1 + z k).toNat with htdef
  have ht : ∀ k, (t k : ℤ) = d.length - 1 + z k := fun k => by
    simp only [htdef]; have := hzr k; omega
  have hne := coeff_V2 z t ht
  refine exists_of_coeffV t ?_ y S fun k => ?_
  · rw [hne]
    refine mul_ne_zero (mul_ne_zero (Units.ne_zero _) ?_) h
    exact_mod_cast (stab_pos z).ne'
  · have := hS k; have := hz k; have := ht k
    omega

/-! ## [D] Lemma 5: nonnegative deviations -/

/-- **[D] Lemma 5** (`PairedSurplus.lists_core` with the identity): nonnegative deviations pass. -/
theorem listOK_nonneg {d : List ℤ} (h : ∀ x ∈ d, 0 ≤ x) : ListOK d := by
  refine listOK_of_fin fun S y hS => ?_
  refine lists_core (u := 1) le_rfl 1 (fun k => Or.inr (Or.inr (Or.inl rfl))) y S fun k => ?_
  have h1 := hS k
  simp only [Fin.getElem_fin] at h1
  have h2 := h _ (List.getElem_mem k.2)
  have := k.2
  simp only [Equiv.Perm.one_apply]
  omega

/-! ## The row recursion `coefficient` computes `dispSum` -/

/-- The value of the row recursion (`source/cut/proof.tex` l.309–316): rows `i, i+1, …` take
a remaining displacement `z` with column `i + z` unused. -/
def cR : ℕ → ℕ → List ℕ → List ℤ → ℤ
  | 0, _, _, _ => 1
  | m + 1, i, U, R => (R.dedup.map fun z =>
      if 0 ≤ (i : ℤ) + z ∧ ((i : ℤ) + z).toNat ∈ U then
        (if (U.filter (· < ((i : ℤ) + z).toNat)).length % 2 = 0 then 1 else -1) *
          cR m (i + 1) (U.erase ((i : ℤ) + z).toNat) (R.erase z)
      else 0).sum

/-- Weighted value of a list of states. -/
def wval (G : List ℕ → List ℤ → ℤ) (l : List ((List ℕ × List ℤ) × ℤ)) : ℤ :=
  (l.map fun p => p.2 * G p.1.1 p.1.2).sum

theorem wval_addAt (G : List ℕ → List ℤ → ℤ) (key : List ℕ × List ℤ) (v : ℤ) :
    ∀ acc, wval G (addAt key v acc) = wval G acc + v * G key.1 key.2
  | [] => by simp [addAt, wval]
  | p :: ps => by
    have ih := wval_addAt G key v ps
    unfold addAt
    split_ifs with h
    · simp only [wval, List.map_cons, List.sum_cons, h]; ring
    · simp only [wval, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring

theorem wval_inner (G : List ℕ → List ℤ → ℤ) (i : ℕ) (U : List ℕ) (R : List ℤ) (w : ℤ) :
    ∀ (zs : List ℤ) acc, wval G (zs.foldl (fun acc z =>
      let k := (i : ℤ) + z
      if 0 ≤ k ∧ k.toNat ∈ U then
        addAt (U.erase k.toNat, R.erase z)
          ((if (U.filter (· < k.toNat)).length % 2 = 0 then 1 else -1) * w) acc
      else acc) acc) =
    wval G acc + w * (zs.map fun z =>
      if 0 ≤ (i : ℤ) + z ∧ ((i : ℤ) + z).toNat ∈ U then
        (if (U.filter (· < ((i : ℤ) + z).toNat)).length % 2 = 0 then 1 else -1) *
          G (U.erase ((i : ℤ) + z).toNat) (R.erase z)
      else 0).sum
  | [], acc => by simp
  | z :: zs, acc => by
    rw [List.foldl_cons, wval_inner G i U R w zs, List.map_cons, List.sum_cons]
    by_cases h : 0 ≤ (i : ℤ) + z ∧ ((i : ℤ) + z).toNat ∈ U
    · simp only [if_pos h]
      rw [wval_addAt]; ring
    · simp only [if_neg h]; ring

theorem wval_step (m i : ℕ) (st : List ((List ℕ × List ℤ) × ℤ)) :
    wval (cR m (i + 1)) (coeffStep i st) = wval (cR (m + 1) i) st := by
  unfold coeffStep
  suffices H : ∀ acc, wval (cR m (i + 1)) (st.foldl (fun acc p =>
      p.1.2.dedup.foldl (fun acc z =>
        let k := (i : ℤ) + z
        if 0 ≤ k ∧ k.toNat ∈ p.1.1 then
          addAt (p.1.1.erase k.toNat, p.1.2.erase z)
            ((if (p.1.1.filter (· < k.toNat)).length % 2 = 0 then 1 else -1) * p.2) acc
        else acc) acc) acc) = wval (cR m (i + 1)) acc + wval (cR (m + 1) i) st by
    rw [H]; simp [wval]
  induction st with
  | nil => intro acc; simp [wval]
  | cons p ps ih =>
    intro acc
    rw [List.foldl_cons, ih, wval_inner]
    simp only [wval, List.map_cons, List.sum_cons, cR]
    ring

theorem wval_iter : ∀ (m i : ℕ) (st : List ((List ℕ × List ℤ) × ℤ)),
    wval (cR 0 (i + m)) ((List.range' i m).foldl (fun st j => coeffStep j st) st) =
      wval (cR m i) st
  | 0, i, st => by simp
  | m + 1, i, st => by
    rw [List.range'_succ, List.foldl_cons, show i + (m + 1) = (i + 1) + m by omega,
      wval_iter m (i + 1), wval_step]

theorem coefficient_eq_cR (b : List ℤ) : coefficient b = cR b.length 0 (List.range b.length) b := by
  have h := wval_iter b.length 0 [((List.range b.length, b), 1)]
  rw [← List.range_eq_range'] at h
  simp only [wval, cR, mul_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, one_mul] at h
  unfold coefficient
  rw [← h]
  simp only [List.sum_eq_foldr]

/-- The displacement matrix `X_{U_c - (i + r)}` on the columns `f 0, f 1, …`. -/
noncomputable def Mx (m i : ℕ) (f : ℕ → ℕ) : Matrix (Fin m) (Fin m) (MvPolynomial ℤ ℤ) :=
  Matrix.of fun r c => X ((f c : ℤ) - ((i : ℤ) + r))

theorem filter_lt_getElem {U : List ℕ} (hU : U.Pairwise (· < ·)) {j : ℕ} (hj : j < U.length) :
    (U.filter (· < U[j])).length = j := by
  induction U generalizing j with
  | nil => simp at hj
  | cons a U ih =>
    rw [List.pairwise_cons] at hU
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, List.filter_cons, lt_self_iff_false, decide_false]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_eq_zero_iff]
      exact List.filter_eq_nil_iff.2 fun x hx => by simpa using (hU.1 x hx).le
    | succ j =>
      simp only [List.getElem_cons_succ, List.filter_cons]
      have h1 := hU.1 _ (List.getElem_mem (show j < U.length by simpa using hj))
      rw [if_pos (by simpa using h1), List.length_cons, ih hU.2]

theorem toFinsupp_erase {R : Multiset ℤ} {s : ℤ} (h : s ∈ R) :
    Multiset.toFinsupp R - Finsupp.single s 1 = Multiset.toFinsupp (R.erase s) := by
  conv_lhs => rw [← Multiset.cons_erase h, ← Multiset.singleton_add, Multiset.toFinsupp_add,
    Multiset.toFinsupp_singleton]
  exact add_tsub_cancel_left _ _

theorem neg_one_pow_ite (j : ℕ) : (-1 : ℤ) ^ j = if j % 2 = 0 then 1 else -1 := by
  rcases Nat.even_or_odd j with h | h
  · rw [h.neg_one_pow, if_pos (Nat.even_iff.1 h)]
  · rw [h.neg_one_pow, if_neg (by have := Nat.odd_iff.1 h; omega)]

theorem coeff_C_X_mul (c s : ℤ) (R : Multiset ℤ) (P : MvPolynomial ℤ ℤ) :
    coeff (Multiset.toFinsupp R) (C c * X s * P) =
      if s ∈ R then c * coeff (Multiset.toFinsupp (R.erase s)) P else 0 := by
  classical
  rw [mul_assoc, coeff_C_mul, coeff_X_mul']
  simp only [Multiset.toFinsupp_support, Multiset.mem_toFinset]
  split_ifs with h
  · rw [toFinsupp_erase h]
  · rw [mul_zero]

theorem getD_succAbove {m : ℕ} (U : List ℕ) (j : Fin (m + 1)) (c : Fin m) :
    U.getD (j.succAbove c) 0 = (U.eraseIdx j).getD c 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rcases lt_or_ge (c : ℕ) j with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h),
      List.getElem?_eraseIdx_of_lt h]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h),
      List.getElem?_eraseIdx_of_ge h]
    rfl

/-- Laplace expansion along the first row is the row recursion. -/
theorem cR_det : ∀ (m i : ℕ) (U : List ℕ) (R : List ℤ), U.Pairwise (· < ·) → U.length = m →
    R.length = m →
    cR m i U R = coeff (Multiset.toFinsupp (R : Multiset ℤ)) (Mx m i (fun c => U.getD c 0)).det
  | 0, i, U, R, _, hU, hR => by
    rw [List.length_eq_zero_iff] at hU hR
    subst hU hR
    simp [cR, Matrix.det_isEmpty]
  | m + 1, i, U, R, hs, hU, hR => by
    classical
    have hnd : U.Nodup := hs.nodup
    rw [Matrix.det_succ_row_zero, coeff_sum]
    have hsub : ∀ j : Fin (m + 1),
        (Mx (m + 1) i fun c => U.getD c 0).submatrix Fin.succ j.succAbove =
          Mx m (i + 1) (fun c => (U.eraseIdx j).getD c 0) := fun j => by
      ext r c
      simp only [Mx, Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ, getD_succAbove]
      congr 1
      push_cast; ring
    have hj : ∀ j : Fin (m + 1), (j : ℕ) < U.length := fun j => by omega
    have hent : ∀ j : Fin (m + 1), (Mx (m + 1) i fun c => U.getD c 0) 0 j =
        X ((U[(j : ℕ)]'(hj j) : ℤ) - i) := fun j => by
      simp only [Mx, Matrix.of_apply, Fin.val_zero, Nat.cast_zero, add_zero]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hj j), Option.getD_some]
    set F : ℤ → ℤ := fun z =>
      if 0 ≤ (i : ℤ) + z ∧ ((i : ℤ) + z).toNat ∈ U then
        (if (U.filter (· < ((i : ℤ) + z).toNat)).length % 2 = 0 then 1 else -1) *
          cR m (i + 1) (U.erase ((i : ℤ) + z).toNat) (R.erase z)
      else 0 with hF
    have hcR : cR (m + 1) i U R = ∑ z ∈ R.dedup.toFinset, F z := by
      rw [List.sum_toFinset _ (List.nodup_dedup R)]; rfl
    have hterm : ∀ j : Fin (m + 1), coeff (Multiset.toFinsupp (R : Multiset ℤ))
        ((-1) ^ (j : ℕ) * (Mx (m + 1) i fun c => U.getD c 0) 0 j *
          ((Mx (m + 1) i fun c => U.getD c 0).submatrix Fin.succ j.succAbove).det) =
        if (U[(j : ℕ)]'(hj j) : ℤ) - i ∈ R then F ((U[(j : ℕ)]'(hj j) : ℤ) - i) else 0 := by
      intro j
      rw [hent, hsub, show ((-1 : MvPolynomial ℤ ℤ)) ^ (j : ℕ) = C ((-1 : ℤ) ^ (j : ℕ)) by simp,
        coeff_C_X_mul]
      simp only [Multiset.mem_coe]
      split_ifs with hz
      · have h0 : 0 ≤ (i : ℤ) + ((U[(j : ℕ)]'(hj j) : ℤ) - i) := by omega
        have h1 : ((i : ℤ) + ((U[(j : ℕ)]'(hj j) : ℤ) - i)).toNat = U[(j : ℕ)]'(hj j) := by omega
        simp only [hF]
        rw [if_pos ⟨h0, by rw [h1]; exact List.getElem_mem _⟩, h1, filter_lt_getElem hs,
          hnd.erase_getElem, ← neg_one_pow_ite, Multiset.coe_erase,
          cR_det m (i + 1) (U.eraseIdx j) (R.erase _) (hs.sublist (List.eraseIdx_sublist _ _))
            (by rw [List.length_eraseIdx]; simp [hU]; omega)
            (by rw [List.length_erase_of_mem hz, hR]; rfl)]
      · rfl
    rw [sum_congr rfl fun j _ => hterm j, hcR]
    symm
    refine sum_bij_ne_zero (fun j _ _ => (U[(j : ℕ)]'(hj j) : ℤ) - i) ?_ ?_ ?_ ?_
    · intro j _ hne
      have hz : (U[(j : ℕ)]'(hj j) : ℤ) - i ∈ R := by
        by_contra hz; exact hne (if_neg hz)
      simpa using hz
    · intro j1 _ _ j2 _ _ h
      have : U[(j1 : ℕ)]'(hj j1) = U[(j2 : ℕ)]'(hj j2) := by omega
      exact Fin.ext ((hnd.getElem_inj_iff).1 this)
    · intro z hz hne
      have hzR : z ∈ R := by simpa using hz
      have hc : 0 ≤ (i : ℤ) + z ∧ ((i : ℤ) + z).toNat ∈ U := by
        by_contra hc; exact hne (by simp only [hF, if_neg hc])
      obtain ⟨j, hjl, hjv⟩ := List.mem_iff_getElem.1 hc.2
      have hjz : (U[j] : ℤ) - i = z := by rw [hjv]; omega
      refine ⟨⟨j, by omega⟩, mem_univ _, ?_, hjz⟩
      simp only
      rw [if_pos (by rw [hjz]; exact hzR), hjz]
      exact hne
    · intro j _ hne
      by_cases hz : (U[(j : ℕ)]'(hj j) : ℤ) - i ∈ R
      · rw [if_pos hz]
      · exact absurd (if_neg hz) hne

theorem prod_X_eq {n : ℕ} (v : Fin n → ℤ) :
    ∏ c, (X (v c) : MvPolynomial ℤ ℤ) =
      monomial (Multiset.toFinsupp (Multiset.map v univ.val)) 1 := by
  classical
  have : Multiset.toFinsupp (Multiset.map v univ.val) = ∑ c, Finsupp.single (v c) 1 := by
    ext a
    rw [Multiset.toFinsupp_apply, Finsupp.finset_sum_apply, Multiset.count_map]
    simp only [Finsupp.single_apply, sum_boole, Nat.cast_id]
    rw [Finset.card_def, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr fun _ _ => eq_comm
  rw [this, monomial_sum_one]
  rfl

theorem coeff_toFinsupp_monomial (M Z : Multiset ℤ) :
    coeff (Multiset.toFinsupp Z) (monomial (Multiset.toFinsupp M) (1 : ℤ)) = if M = Z then 1 else 0 := by
  classical
  rw [coeff_monomial]
  simp only [EmbeddingLike.apply_eq_iff_eq]

/-- Leibniz expansion: the coefficient of `∏ X_z` in `det (X_{c - r})` is `dispSum`. -/
theorem det_Mx_coeff (n : ℕ) (Z : Multiset ℤ) :
    coeff (Multiset.toFinsupp Z) (Mx n 0 (fun c => (List.range n).getD c 0)).det = dispSum n Z := by
  classical
  rw [Matrix.det_apply, coeff_sum]
  have hM : ∀ σ : Equiv.Perm (Fin n), ∏ c, (Mx n 0 (fun c => (List.range n).getD c 0)) (σ c) c =
      ∏ c : Fin n, (X (((c : ℕ) : ℤ) - ((σ c : ℕ) : ℤ)) : MvPolynomial ℤ ℤ) := fun σ => by
    refine prod_congr rfl fun c _ => ?_
    simp only [Mx, Matrix.of_apply, Nat.cast_zero, zero_add]
    rw [List.getD_eq_getElem?_getD, List.getElem?_range c.2, Option.getD_some]
  simp only [hM, prod_X_eq, Units.smul_def, zsmul_eq_mul]
  unfold dispSum
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
  refine sum_congr rfl fun ρ _ => ?_
  have hmap : Multiset.map (fun c : Fin n => (c : ℤ) - ((Equiv.inv (Equiv.Perm (Fin n)) ρ) c : ℕ))
      univ.val = dispMS ρ := by
    rw [← map_univ_perm _ ρ]
    unfold dispMS
    congr 1
    funext r
    simp
  rw [hmap]
  have hC : ∀ (k : ℤ) (P : MvPolynomial ℤ ℤ), (k : MvPolynomial ℤ ℤ) * P = C k * P :=
    fun k P => by rw [← map_intCast (C : ℤ →+* MvPolynomial ℤ ℤ) k, Int.cast_id]
  rw [hC, coeff_C_mul, coeff_toFinsupp_monomial]
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv]
  split_ifs <;> simp

/-- **The row recursion is the signed displacement count** (`core.py` `coefficient`). -/
theorem coefficient_eq (b : List ℤ) : coefficient b = dispSum b.length (b : Multiset ℤ) := by
  rw [coefficient_eq_cR, cR_det b.length 0 (List.range b.length) b List.pairwise_lt_range
    (List.length_range) rfl, det_Mx_coeff]

theorem map_getD_eq {z : List ℤ} {n : ℕ} (hl : z.length = n) :
    Multiset.map (fun k : Fin n => z.getD k 0) univ.val = (z : Multiset ℤ) := by
  rw [Fin.univ_val_map]
  congr 1
  refine List.ext_getElem (by simp [hl]) fun k h1 h2 => ?_
  rw [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

/-- **Coefficient criterion** ([A] Lemma 12, zerolists l.14–31): `z ≤ d` with nonzero signed
permutation count passes (the sum condition is implied by the count). -/
theorem listOK_coeff {d z : List ℤ} (hl : z.length = d.length)
    (hz : ∀ j < d.length, z.getD j 0 ≤ d.getD j 0) (hc : coefficient z ≠ 0) : ListOK d := by
  refine listOK_of_disp (fun k => z.getD k 0) (fun k => ?_) ?_
  · have := hz k k.2
    have e : d.getD k 0 = d[k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.2, Option.getD_some]; rfl
    rwa [e] at this
  · rw [map_getD_eq hl, ← hl, ← coefficient_eq]; exact hc

theorem coefficient_perm {z z' : List ℤ} (h : z.Perm z') : coefficient z = coefficient z' := by
  rw [coefficient_eq, coefficient_eq, h.length_eq, Multiset.coe_eq_coe.2 h]

theorem forall₂_getElem {R : ℤ → ℤ → Prop} : ∀ {l1 l2 : List ℤ}, List.Forall₂ R l1 l2 →
    ∀ i (h1 : i < l1.length) (h2 : i < l2.length), R l1[i] l2[i]
  | _, _, .nil, i, h1, _ => by simp at h1
  | _, _, .cons hab h, 0, _, _ => hab
  | _, _, .cons _ h, i + 1, h1, h2 => forall₂_getElem h i (by simpa using h1) (by simpa using h2)

theorem fill_le (cap : Option ℤ) : ∀ (xs : List ℤ) (left : ℤ), List.Forall₂ (· ≤ ·) (fill cap xs left) xs
  | [], _ => .nil
  | x :: xs, left => by
    refine .cons ?_ (fill_le cap xs _)
    cases cap <;> simp only [] <;> omega

/-- The second test of `ok`: keep the negative entries, fill the others from the largest, sort. -/
theorem listOK_fill {d : List ℤ} (k : ℕ) (cap : Option ℤ) (left : ℤ)
    (hc : coefficient (d.take k ++ sortZ (fill cap (d.drop k).reverse left)) ≠ 0) : ListOK d := by
  set F := fill cap (d.drop k).reverse left
  have hp : (d.take k ++ sortZ F).Perm (d.take k ++ F.reverse) :=
    List.Perm.append_left _ ((List.perm_insertionSort _ _).trans (List.reverse_perm F).symm)
  have h2 : List.Forall₂ (· ≤ ·) (d.take k ++ F.reverse) d := by
    conv_rhs => rw [← List.take_append_drop k d]
    have := List.forall₂_reverse_iff.2 (fill_le cap (d.drop k).reverse left)
    rw [List.reverse_reverse] at this
    exact List.rel_append (List.forall₂_refl _) this
  refine listOK_coeff h2.length_eq (fun j hj => ?_) (by rwa [← coefficient_perm hp])
  have hj' : j < (d.take k ++ F.reverse).length := by rw [h2.length_eq]; exact hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact forall₂_getElem h2 j hj' hj

/-! ## Uniform signs (`source/zerolists/proof.tex` Lemmas 1, 2) -/

theorem dispSum_ne_of_uniform {n : ℕ} {Z : Multiset ℤ} (ρ0 : Equiv.Perm (Fin n))
    (h0 : dispMS ρ0 = Z) (ε : ℤˣ)
    (hε : ∀ ρ : Equiv.Perm (Fin n), dispMS ρ = Z → Equiv.Perm.sign ρ = ε) : dispSum n Z ≠ 0 := by
  classical
  unfold dispSum
  have : ∀ ρ : Equiv.Perm (Fin n), (if dispMS ρ = Z then (Equiv.Perm.sign ρ : ℤ) else 0) =
      if dispMS ρ = Z then (ε : ℤ) else 0 := fun ρ => by
    split_ifs with h
    · rw [hε ρ h]
    · rfl
  rw [sum_congr rfl fun ρ _ => this ρ, ← Finset.sum_filter, sum_const, nsmul_eq_mul]
  refine mul_ne_zero ?_ (Units.ne_zero ε)
  exact_mod_cast (card_pos.2 ⟨ρ0, by simp [h0]⟩).ne'

/-- **zerolists Lemma 2** (`a = 1`): steps `-1` or nonnegative; the sign is `(-1)^#(-1 steps)`. -/
theorem sign_chain {n : ℕ} (ρ : Equiv.Perm (Fin n))
    (hρ : ∀ m, (ρ m : ℕ) + 1 = m ∨ (m : ℕ) ≤ ρ m) :
    Equiv.Perm.sign ρ = (-1) ^ #(univ.filter fun m => (ρ m : ℕ) + 1 = m) := by
  classical
  suffices H : ∀ N, ∀ ρ : Equiv.Perm (Fin n), (∀ m, (ρ m : ℕ) + 1 = m ∨ (m : ℕ) ≤ ρ m) →
      (∀ k : Fin n, N ≤ (k : ℕ) → ρ k = k) →
      Equiv.Perm.sign ρ = (-1) ^ #(univ.filter fun m => (ρ m : ℕ) + 1 = m) from
    H n ρ hρ (fun k hk => absurd k.2 (by omega))
  intro N
  induction N with
  | zero =>
    intro ρ _ hfix
    have : ρ = 1 := Equiv.ext fun k => hfix k (Nat.zero_le _)
    subst this
    rw [Equiv.Perm.sign_one]
    have : (univ.filter fun m : Fin n => ((1 : Equiv.Perm (Fin n)) m : ℕ) + 1 = m) = ∅ := by
      ext m; simp
    rw [this, card_empty, pow_zero]
  | succ N ih =>
    intro ρ hρ hfix
    by_cases hN : n ≤ N
    · exact ih ρ hρ fun k hk => absurd k.2 (by omega)
    set k0 : Fin n := ⟨N, by omega⟩ with hk0
    have hk0v : (k0 : ℕ) = N := rfl
    by_cases h0 : ρ k0 = k0
    · refine ih ρ hρ fun k hk => ?_
      rcases Nat.eq_or_lt_of_le hk with h | h
      · have : k = k0 := Fin.ext h.symm
        rw [this, h0]
      · exact hfix k h
    set w := ρ.symm k0 with hw
    have hρw : ρ w = k0 := by simp [hw]
    have hwk0 : w ≠ k0 := fun h => h0 (by rw [← h, hρw, h])
    have hwlt : (w : ℕ) < N := by
      by_contra hc
      have hc' : N + 1 ≤ (w : ℕ) := by
        rcases Nat.eq_or_lt_of_le (not_lt.mp hc) with h | h
        · exact absurd (Fin.ext h.symm) hwk0
        · exact h
      have := hfix w hc'
      rw [hρw] at this
      exact hwk0 this.symm
    have hρk0 : (ρ k0 : ℕ) + 1 = N := by
      rcases hρ k0 with h | h
      · rw [hk0v] at h; exact h
      · exfalso
        rw [hk0v] at h
        rcases Nat.eq_or_lt_of_le h with h' | h'
        · exact h0 (Fin.ext h'.symm)
        · have := hfix (ρ k0) h'
          exact h0 (ρ.injective this)
    have hne : k0 ≠ ρ k0 := fun h => h0 h.symm
    set ρ' := Equiv.swap k0 (ρ k0) * ρ with hρ'
    have happ : ∀ x, ρ' x = if x = k0 then k0 else if x = w then ρ k0 else ρ x := by
      intro x
      simp only [hρ', Equiv.Perm.mul_apply]
      split_ifs with h1 h2
      · subst h1; exact Equiv.swap_apply_right _ _
      · subst h2; rw [hρw]; exact Equiv.swap_apply_left _ _
      · refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
        · intro h; apply h2; rw [← hρw] at h; exact ρ.injective h
        · intro h; exact h1 (ρ.injective h)
    have hρ'd : ∀ m, (ρ' m : ℕ) + 1 = m ∨ (m : ℕ) ≤ ρ' m := by
      intro m
      rw [happ m]
      split_ifs with h1 h2
      · right; rw [h1]
      · right; subst h2; omega
      · exact hρ m
    have hfix' : ∀ k : Fin n, N ≤ (k : ℕ) → ρ' k = k := by
      intro k hk
      rw [happ k]
      split_ifs with h1 h2
      · exact h1.symm
      · subst h2; omega
      · rcases Nat.eq_or_lt_of_le hk with h | h
        · exact absurd (Fin.ext h.symm) h1
        · exact hfix k h
    have hcnt : (univ.filter fun m => (ρ m : ℕ) + 1 = m) =
        insert k0 (univ.filter fun m => (ρ' m : ℕ) + 1 = m) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      rw [happ x]
      by_cases h1 : x = k0
      · subst h1; simp [hρk0, hk0v]
      · by_cases h2 : x = w
        · subst h2; simp only [h1, if_false, if_true, false_or, hρw, hk0v]; omega
        · simp [h1, h2]
    have hnot : k0 ∉ univ.filter fun m => (ρ' m : ℕ) + 1 = m := by
      simp [happ]
    rw [hcnt, card_insert_of_notMem hnot, pow_succ, ← ih ρ' hρ'd hfix']
    rw [hρ', Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]
    simp [mul_comm]

/-- The reversed chains (steps `+1` or nonpositive), via the inverse. -/
theorem sign_chain_rev {n : ℕ} (ρ : Equiv.Perm (Fin n))
    (hρ : ∀ m, (ρ m : ℕ) = m + 1 ∨ (ρ m : ℕ) ≤ m) :
    Equiv.Perm.sign ρ = (-1) ^ #(univ.filter fun m => (ρ m : ℕ) = m + 1) := by
  classical
  have h := sign_chain ρ⁻¹ (fun m' => by
    have := hρ (ρ⁻¹ m')
    have e : ρ (ρ⁻¹ m') = m' := by simp
    rw [e] at this
    omega)
  rw [Equiv.Perm.sign_inv] at h
  rw [h]
  congr 1
  refine card_bij (fun m _ => ρ⁻¹ m) (fun m hm => ?_) (fun _ _ _ _ h => ρ⁻¹.injective h)
    (fun m hm => ⟨ρ m, ?_, by simp⟩)
  · simp only [mem_filter, mem_univ, true_and] at hm ⊢
    have e : ρ (ρ⁻¹ m) = m := by simp
    rw [e]; omega
  · simp only [mem_filter, mem_univ, true_and] at hm ⊢
    simp [hm]

/-! ## Permutations from lists of images -/

/-- Displacements of the image list `l` placed from position `s` on. -/
def dl : List ℕ → ℕ → List ℤ
  | [], _ => []
  | x :: xs, s => ((x : ℤ) - s) :: dl xs (s + 1)

theorem dl_append : ∀ (l1 l2 : List ℕ) (s : ℕ), dl (l1 ++ l2) s = dl l1 s ++ dl l2 (s + l1.length)
  | [], l2, s => by simp [dl]
  | x :: xs, l2, s => by
    simp only [List.cons_append, dl, dl_append xs l2 (s + 1), List.length_cons]
    congr 3; omega

theorem dl_length : ∀ (l : List ℕ) (s : ℕ), (dl l s).length = l.length
  | [], _ => rfl
  | _ :: xs, s => by simp [dl, dl_length xs]

theorem dl_getElem : ∀ (l : List ℕ) (s k : ℕ) (h : k < (dl l s).length),
    (dl l s)[k] = ((l[k]'(by simpa [dl_length] using h) : ℕ) : ℤ) - (s + k)
  | [], _, _, h => by simp [dl] at h
  | x :: xs, s, 0, _ => by simp [dl]
  | x :: xs, s, k + 1, h => by
    simp only [dl, List.getElem_cons_succ]
    rw [dl_getElem xs (s + 1) k]
    push_cast; ring

theorem dl_range' : ∀ (m s t : ℕ), dl (List.range' s m) t = List.replicate m ((s : ℤ) - t)
  | 0, _, _ => rfl
  | m + 1, s, t => by
    rw [List.range'_succ, dl, dl_range' m (s + 1) (t + 1), List.replicate_succ]
    congr 2; push_cast; ring

theorem exists_perm_of_list {n : ℕ} {l : List ℕ} (hl : l.Perm (List.range n)) :
    ∃ ρ : Equiv.Perm (Fin n), dispMS ρ = (dl l 0 : Multiset ℤ) := by
  have hlen : l.length = n := by simpa using hl.length_eq
  have hnd : l.Nodup := hl.nodup_iff.2 List.nodup_range
  have hlt : ∀ k (h : k < l.length), l[k] < n := fun k h => by
    have := hl.subset (List.getElem_mem h); simpa using this
  let f : Fin n → Fin n := fun k => ⟨l[(k : ℕ)]'(by omega), hlt _ _⟩
  have hinj : Function.Injective f := fun a b h =>
    Fin.ext ((hnd.getElem_inj_iff).1 (Fin.ext_iff.1 h))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), ?_⟩
  unfold dispMS
  rw [Fin.univ_val_map]
  congr 1
  refine List.ext_getElem (by simp [dl_length, hlen]) fun k h1 h2 => ?_
  rw [List.getElem_ofFn, dl_getElem]
  simp [f]

/-- From a list `z ≤ d` (pointwise) with nonzero count. -/
theorem listOK_of_list {d z : List ℤ} (h2 : List.Forall₂ (· ≤ ·) z d)
    (hne : dispSum z.length (z : Multiset ℤ) ≠ 0) : ListOK d := by
  refine listOK_of_disp (fun k => z.getD k 0) (fun k => ?_) ?_
  · have hk : (k : ℕ) < z.length := by rw [h2.length_eq]; exact k.2
    have := forall₂_getElem h2 k hk k.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact this
  · rw [map_getD_eq h2.length_eq, ← h2.length_eq]; exact hne

theorem count_disp {n : ℕ} (ρ : Equiv.Perm (Fin n)) (P : Fin n → Prop) [DecidablePred P] (v : ℤ)
    (hP : ∀ m, P m ↔ v = (ρ m : ℤ) - m) :
    #(univ.filter P) = Multiset.count v (dispMS ρ) := by
  rw [dispMS, Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun m _ => hP m

theorem tw_neg : ∀ (d : List ℤ), ∀ x ∈ d.takeWhile (fun x => decide (x < 0)), x < 0
  | [], x, hx => by simp at hx
  | a :: d, x, hx => by
    rw [List.takeWhile_cons] at hx
    split_ifs at hx with h
    · rcases List.mem_cons.1 hx with rfl | hx
      · simpa using h
      · exact tw_neg d x hx
    · simp at hx

theorem dw_nonneg : ∀ (d : List ℤ), d.Pairwise (· ≤ ·) →
    ∀ x ∈ d.dropWhile (fun x => decide (x < 0)), 0 ≤ x
  | [], _, x, hx => by simp at hx
  | a :: d, hs, x, hx => by
    rw [List.pairwise_cons] at hs
    rw [List.dropWhile_cons] at hx
    split_ifs at hx with h
    · exact dw_nonneg d hs.2 x hx
    · have ha : 0 ≤ a := by simpa using h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ha
      · exact ha.trans (hs.1 x hx)

theorem exists_fill_nat : ∀ (D : List ℤ), (∀ x ∈ D, 0 ≤ x) → ∀ (j : ℕ), (j : ℤ) ≤ D.sum →
    ∃ p : List ℕ, List.Forall₂ (fun (x : ℕ) (y : ℤ) => (x : ℤ) ≤ y) p D ∧ p.sum = j
  | [], _, j, hj => ⟨[], .nil, by rw [List.sum_nil] at hj; simp; omega⟩
  | x :: D, hD, j, hj => by
    have hx := hD x (List.mem_cons_self ..)
    have hD' : ∀ y ∈ D, 0 ≤ y := fun y hy => hD y (List.mem_cons_of_mem _ hy)
    have hsum : 0 ≤ D.sum := List.sum_nonneg hD'
    simp only [List.sum_cons] at hj
    set p0 := min x.toNat j
    obtain ⟨p, hp, hps⟩ := exists_fill_nat D hD' (j - p0) (by simp only [p0]; omega)
    exact ⟨p0 :: p, .cons (by simp only [p0]; omega) hp, by simp only [List.sum_cons, hps]; omega⟩

/-- Forward chains: cycle `s ↦ s + p ↦ s + p - 1 ↦ … ↦ s` on `p + 1` consecutive sites. -/
def cycs : List ℕ → ℕ → List ℕ
  | [], _ => []
  | p :: ps, s => ((s + p) :: List.range' s p) ++ cycs ps (s + p + 1)

theorem cycs_perm : ∀ (ps : List ℕ) (s : ℕ), (cycs ps s).Perm (List.range' s (ps.sum + ps.length))
  | [], s => by simp [cycs]
  | p :: ps, s => by
    simp only [cycs, List.sum_cons, List.length_cons]
    rw [show p + ps.sum + (ps.length + 1) = (p + 1) + (ps.sum + ps.length) by ring,
      ← List.range'_append]
    refine List.Perm.append ?_ (by simpa [add_assoc] using cycs_perm ps (s + p + 1))
    rw [List.range'_concat]
    simpa using (List.perm_append_singleton (s + p) (List.range' s p)).symm

theorem dl_cycs : ∀ (ps : List ℕ) (s : ℕ), (dl (cycs ps s) s : Multiset ℤ) =
    (ps.map (fun p : ℕ => (p : ℤ)) : Multiset ℤ) + Multiset.replicate ps.sum (-1)
  | [], s => by simp [cycs, dl]
  | p :: ps, s => by
    simp only [cycs]
    rw [dl_append, dl, dl_range', show s + ((s + p) :: List.range' s p).length = s + p + 1 by simp; ring,
      ← Multiset.coe_add, dl_cycs ps (s + p + 1), ← Multiset.cons_coe, Multiset.coe_replicate]
    simp only [List.map_cons, List.sum_cons, ← Multiset.cons_coe, Multiset.replicate_add]
    have e : ((s + p : ℕ) : ℤ) - s = p := by push_cast; ring
    have e2 : ((s : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) = -1 := by push_cast; ring
    rw [e, e2]
    simp only [← Multiset.singleton_add]
    abel

/-- **zerolists, minimum `-1`** (scores l.62–64): trim the positive steps to balance; every
permutation with steps `-1` and `≥ 0` has the same sign. -/
theorem listOK_zl_a {d : List ℤ} (hs : d.Pairwise (· ≤ ·)) (h0 : 0 ≤ sumZ d)
    (hmin : ∀ x ∈ d, -1 ≤ x) : ListOK d := by
  set N := d.takeWhile (fun x => decide (x < 0)) with hNdef
  set D := d.dropWhile (fun x => decide (x < 0)) with hDdef
  have hND : N ++ D = d := List.takeWhile_append_dropWhile
  have hN : ∀ x ∈ N, x = -1 := fun x hx => by
    have h1 := tw_neg d x hx
    have h2 := hmin x (by rw [← hND]; exact List.mem_append_left _ hx)
    omega
  have hNr : N = List.replicate N.length (-1) := List.eq_replicate_iff.2 ⟨rfl, hN⟩
  have hD := dw_nonneg d hs
  have hsum : (N.length : ℤ) ≤ D.sum := by
    have : sumZ d = N.sum + D.sum := by rw [sumZ, ← List.sum_eq_foldr, ← hND, List.sum_append]
    have e : N.sum = -(N.length : ℤ) := by
      conv_lhs => rw [hNr]
      rw [List.sum_replicate, nsmul_eq_mul]; ring
    omega
  obtain ⟨p, hp, hps⟩ := exists_fill_nat D hD N.length hsum
  set z := N ++ p.map (fun x : ℕ => (x : ℤ)) with hz
  have h2 : List.Forall₂ (· ≤ ·) z d := by
    rw [← hND]
    exact List.rel_append (List.forall₂_refl _) (List.forall₂_map_left_iff.2 hp)
  have hlen : p.sum + p.length = z.length := by
    simp [hz, hps] <;> omega
  obtain ⟨ρ0, hρ0⟩ := exists_perm_of_list (n := z.length)
    (l := cycs p 0) (by rw [List.range_eq_range', ← hlen]; exact cycs_perm p 0)
  have hzm : (z : Multiset ℤ) = (p.map (fun x : ℕ => (x : ℤ)) : Multiset ℤ) +
      Multiset.replicate p.sum (-1) := by
    have e : (N : Multiset ℤ) = Multiset.replicate p.sum (-1) := by
      rw [hps, ← Multiset.coe_replicate, ← hNr]
    rw [hz, ← Multiset.coe_add, add_comm, e]
  refine listOK_of_list h2 (dispSum_ne_of_uniform ρ0 (by rw [hρ0, dl_cycs, hzm])
    ((-1) ^ Multiset.count (-1) (z : Multiset ℤ)) fun ρ hρ => ?_)
  rw [sign_chain ρ, count_disp ρ _ (-1) (fun m => by omega), hρ]
  · intro m
    have hm : (ρ m : ℤ) - m ∈ dispMS ρ := Multiset.mem_map_of_mem _ (mem_univ m)
    rw [hρ] at hm
    rcases List.mem_append.1 (Multiset.mem_coe.1 hm) with hm | hm
    · have := hN _ hm; omega
    · obtain ⟨x, -, hx⟩ := List.mem_map.1 hm
      omega

theorem tw_lt (c : ℤ) : ∀ (d : List ℤ), ∀ x ∈ d.takeWhile (fun x => decide (x < c)), x < c
  | [], x, hx => by simp at hx
  | a :: d, x, hx => by
    rw [List.takeWhile_cons] at hx
    split_ifs at hx with h
    · rcases List.mem_cons.1 hx with rfl | hx
      · simpa using h
      · exact tw_lt c d x hx
    · simp at hx

theorem dw_ge (c : ℤ) : ∀ (d : List ℤ), d.Pairwise (· ≤ ·) →
    ∀ x ∈ d.dropWhile (fun x => decide (x < c)), c ≤ x
  | [], _, x, hx => by simp at hx
  | a :: d, hs, x, hx => by
    rw [List.pairwise_cons] at hs
    rw [List.dropWhile_cons] at hx
    split_ifs at hx with h
    · exact dw_ge c d hs.2 x hx
    · have ha : c ≤ a := by simpa using h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ha
      · exact ha.trans (hs.1 x hx)

theorem forall₂_replicate (c : ℤ) : ∀ (L : List ℤ), (∀ x ∈ L, c ≤ x) →
    List.Forall₂ (· ≤ ·) (List.replicate L.length c) L
  | [], _ => .nil
  | x :: L, h => .cons (h x (List.mem_cons_self ..))
      (forall₂_replicate c L fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem sum_map_const {f : ℤ → ℤ} {c : ℤ} : ∀ (L : List ℤ), (∀ x ∈ L, f x = c) →
    (L.map f).sum = L.length * c
  | [], _ => by simp
  | x :: L, h => by
    rw [List.map_cons, List.sum_cons, h x (List.mem_cons_self ..),
      sum_map_const L fun y hy => h y (List.mem_cons_of_mem _ hy), List.length_cons]
    push_cast; ring

theorem sum_toNat_neg : ∀ (N : List ℤ), (∀ x ∈ N, x < 0) →
    (((N.map fun x => (-x).toNat).sum : ℕ) : ℤ) = -N.sum
  | [], _ => by simp
  | x :: N, h => by
    have hx := h x (List.mem_cons_self ..)
    rw [List.map_cons, List.sum_cons, List.sum_cons, Nat.cast_add,
      sum_toNat_neg N fun y hy => h y (List.mem_cons_of_mem _ hy)]
    omega

/-- Reversed chains: cycle `s ↦ s + 1 ↦ … ↦ s + m ↦ s` for each negative entry `-m`. -/
def rcycs : List ℤ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, s => (List.range' (s + 1) (-x).toNat ++ [s]) ++ rcycs xs (s + (-x).toNat + 1)

theorem rcycs_perm : ∀ (N : List ℤ) (s : ℕ),
    (rcycs N s).Perm (List.range' s ((N.map fun x => (-x).toNat).sum + N.length))
  | [], s => by simp [rcycs]
  | x :: N, s => by
    simp only [rcycs, List.map_cons, List.sum_cons, List.length_cons]
    rw [show (-x).toNat + (N.map fun x => (-x).toNat).sum + (N.length + 1) =
        ((-x).toNat + 1) + ((N.map fun x => (-x).toNat).sum + N.length) by ring,
      ← List.range'_append]
    refine List.Perm.append ?_ (by simpa [add_assoc] using rcycs_perm N (s + (-x).toNat + 1))
    rw [List.range'_succ]
    simpa using List.perm_append_singleton s (List.range' (s + 1) (-x).toNat)

theorem dl_rcycs : ∀ (N : List ℤ), (∀ x ∈ N, x < 0) → ∀ (s : ℕ), (dl (rcycs N s) s : Multiset ℤ) =
    Multiset.replicate (N.map fun x => (-x).toNat).sum 1 + (N : Multiset ℤ)
  | [], _, s => by simp [rcycs, dl]
  | x :: N, h, s => by
    have hx := h x (List.mem_cons_self ..)
    simp only [rcycs]
    rw [dl_append, dl_append, dl_range', List.length_append, List.length_range',
      List.length_singleton, show s + ((-x).toNat + 1) = s + (-x).toNat + 1 by ring,
      ← Multiset.coe_add, ← Multiset.coe_add, dl_rcycs N (fun y hy => h y (List.mem_cons_of_mem _ hy)) (s + (-x).toNat + 1)]
    simp only [dl, List.map_cons, List.sum_cons, Multiset.replicate_add, ← Multiset.coe_add,
      Multiset.coe_replicate, ← Multiset.cons_coe]
    have e : ((s + 1 : ℕ) : ℤ) - s = 1 := by push_cast; ring
    have e2 : ((s : ℕ) : ℤ) - ((s + (-x).toNat : ℕ) : ℤ) = x := by push_cast; omega
    rw [e, e2]
    simp only [← Multiset.singleton_add, Multiset.coe_nil, add_zero]
    abel

/-- **zerolists, `Σ min(d_j, 1) ≥ 0`** (scores l.64–65): keep the negative steps, take that many
steps `+1`; every permutation with steps `+1` and `≤ 0` has the same sign. -/
theorem listOK_zl_b {d : List ℤ} (hs : d.Pairwise (· ≤ ·)) (h1 : 0 ≤ sumZ (d.map (min · 1))) :
    ListOK d := by
  set N := d.takeWhile (fun x => decide (x < 0)) with hNdef
  set D := d.dropWhile (fun x => decide (x < 0)) with hDdef
  have hND : N ++ D = d := List.takeWhile_append_dropWhile
  have hN : ∀ x ∈ N, x < 0 := tw_lt 0 d
  have hD : ∀ x ∈ D, 0 ≤ x := dw_ge 0 d hs
  have hDs : D.Pairwise (· ≤ ·) := hs.sublist (List.dropWhile_suffix _).sublist
  set D0 := D.takeWhile (fun x => decide (x < 1)) with hD0def
  set D1 := D.dropWhile (fun x => decide (x < 1)) with hD1def
  have hD01 : D0 ++ D1 = D := List.takeWhile_append_dropWhile
  have hD0 : ∀ x ∈ D0, x = 0 := fun x hx => by
    have := tw_lt 1 D x hx
    have := hD x (by rw [← hD01]; exact List.mem_append_left _ hx)
    omega
  have hD1 : ∀ x ∈ D1, 1 ≤ x := dw_ge 1 D hDs
  set M := (N.map fun x => (-x).toNat).sum with hM
  have hMle : M ≤ D1.length := by
    have e : sumZ (d.map (min · 1)) = N.sum + D1.length := by
      rw [sumZ, ← List.sum_eq_foldr, ← hND, ← hD01, List.map_append, List.map_append,
        List.sum_append, List.sum_append,
        show N.map (min · 1) = N from (List.map_congr_left (g := id) (fun x hx => by
          have := hN x hx; simp only [id]; omega)).trans (List.map_id N),
        sum_map_const D0 (c := 0) (fun x hx => by rw [hD0 x hx]; rfl),
        sum_map_const D1 (c := 1) (fun x hx => by have := hD1 x hx; omega)]
      ring
    have := sum_toNat_neg N hN
    omega
  set z := N ++ (List.replicate D0.length 0 ++
    (List.replicate (D1.length - M) 0 ++ List.replicate M 1)) with hz
  have h2 : List.Forall₂ (· ≤ ·) z d := by
    rw [← hND, ← hD01]
    refine List.rel_append (List.forall₂_refl _) (List.rel_append
      (forall₂_replicate 0 D0 fun x hx => (hD0 x hx).ge) ?_)
    have ht := forall₂_replicate 0 (D1.take (D1.length - M))
      (fun x hx => le_trans (by norm_num) (hD1 x (List.mem_of_mem_take hx)))
    have hd := forall₂_replicate 1 (D1.drop (D1.length - M))
      (fun x hx => hD1 x (List.mem_of_mem_drop hx))
    rw [List.length_take, min_eq_left (Nat.sub_le _ _)] at ht
    rw [List.length_drop, Nat.sub_sub_self hMle] at hd
    have : List.Forall₂ (· ≤ ·) (List.replicate (D1.length - M) 0 ++ List.replicate M 1)
        (D1.take (D1.length - M) ++ D1.drop (D1.length - M)) := List.rel_append ht hd
    rwa [List.take_append_drop] at this
  have hDl : D.length = D0.length + D1.length := by rw [← hD01, List.length_append]
  have hzl : z.length = M + N.length + (D.length - M) := by
    simp only [hz, List.length_append, List.length_replicate]; omega
  have hrl : (rcycs N 0).length = M + N.length := by simpa using (rcycs_perm N 0).length_eq
  obtain ⟨ρ0, hρ0⟩ := exists_perm_of_list (n := z.length)
    (l := rcycs N 0 ++ List.range' (M + N.length) (D.length - M)) (by
      rw [List.range_eq_range', hzl, ← List.range'_append]
      exact List.Perm.append (by simpa using rcycs_perm N 0) (by simp))
  have hzm : (dl (rcycs N 0 ++ List.range' (M + N.length) (D.length - M)) 0 : Multiset ℤ) =
      (z : Multiset ℤ) := by
    rw [dl_append, ← Multiset.coe_add, dl_rcycs N hN 0, hrl, zero_add, dl_range', sub_self,
      hz, ← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_add]
    simp only [Multiset.coe_replicate]
    rw [show D.length - M = D0.length + (D1.length - M) by omega, Multiset.replicate_add]
    abel
  refine listOK_of_list h2 (dispSum_ne_of_uniform ρ0 (by rw [hρ0, hzm])
    ((-1) ^ Multiset.count 1 (z : Multiset ℤ)) fun ρ hρ => ?_)
  rw [sign_chain_rev ρ, count_disp ρ _ 1 (fun m => by omega), hρ]
  · intro m
    have hm : (ρ m : ℤ) - m ∈ dispMS ρ := Multiset.mem_map_of_mem _ (mem_univ m)
    rw [hρ] at hm
    rcases List.mem_append.1 (Multiset.mem_coe.1 hm) with hm | hm
    · have := hN _ hm; omega
    · rcases List.mem_append.1 hm with hm | hm
      · have := List.eq_of_mem_replicate hm; omega
      · rcases List.mem_append.1 hm with hm | hm
        · have := List.eq_of_mem_replicate hm; omega
        · have := List.eq_of_mem_replicate hm; omega

/-! ## Steps `-a, 0, b` (`source/zerolists/proof.tex` Lemma 1) -/

/-- Steps in `{-a, 0, b}`. -/
def Stp (a b : ℕ) {n : ℕ} (ρ : Equiv.Perm (Fin n)) : Prop :=
  ∀ m, ((ρ m : ℕ) : ℤ) = (m : ℕ) - a ∨ ρ m = m ∨ ((ρ m : ℕ) : ℤ) = (m : ℕ) + b

theorem Stp.modEq {a b n : ℕ} {ρ : Equiv.Perm (Fin n)} (h : Stp a b ρ) {m : Fin n} (hm : ρ m ≠ m) :
    ((ρ m : ℕ) : ℤ) ≡ (m : ℕ) + b [ZMOD (a + b)] := by
  rw [Int.modEq_iff_dvd]
  rcases h m with h1 | h1 | h1
  · rw [h1]; exact ⟨1, by ring⟩
  · exact absurd h1 hm
  · rw [h1]; exact ⟨0, by ring⟩

theorem mov_mov {n : ℕ} {ρ : Equiv.Perm (Fin n)} {m : Fin n} (hm : ρ m ≠ m) : ρ (ρ m) ≠ ρ m :=
  fun h => hm (ρ.injective h)

theorem Stp.mono {a b n : ℕ} {ρ : Equiv.Perm (Fin n)} (h : Stp a b ρ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {x y : Fin n} (hx : ρ x ≠ x) (hy : ρ y ≠ y) (hxy : x < y)
    (hc : ((x : ℕ) : ℤ) ≡ (y : ℕ) [ZMOD (a + b)]) : ρ x < ρ y := by
  rw [Int.modEq_iff_dvd] at hc
  have hlt : ((x : ℕ) : ℤ) < (y : ℕ) := by exact_mod_cast hxy
  have hd := Int.le_of_dvd (by omega) hc
  have h1 : ((ρ x : ℕ) : ℤ) ≤ (x : ℕ) + b := by rcases h x with h1 | h1 | h1 <;> [omega; exact absurd h1 hx; omega]
  have h2 : ((y : ℕ) : ℤ) - a ≤ ((ρ y : ℕ) : ℤ) := by rcases h y with h2 | h2 | h2 <;> [omega; exact absurd h2 hy; omega]
  have hne : ρ x ≠ ρ y := fun e => (ne_of_lt hxy) (ρ.injective e)
  have hne' : ((ρ x : ℕ) : ℤ) ≠ ((ρ y : ℕ) : ℤ) := fun e => hne (Fin.ext (by exact_mod_cast e))
  rw [Fin.lt_def]
  have : ((ρ x : ℕ) : ℤ) < ((ρ y : ℕ) : ℤ) := by push_cast at hd ⊢; omega
  exact_mod_cast this

theorem Stp.pow {a b n : ℕ} {ρ : Equiv.Perm (Fin n)} (h : Stp a b ρ) {x : Fin n} (hx : ρ x ≠ x) :
    ∀ j : ℕ, ρ ((ρ ^ j) x) ≠ (ρ ^ j) x ∧
      ((((ρ ^ j) x : Fin n) : ℕ) : ℤ) ≡ (x : ℕ) + j * b [ZMOD (a + b)]
  | 0 => ⟨by simpa using hx, by simp⟩
  | j + 1 => by
    obtain ⟨h1, h2⟩ := Stp.pow h hx j
    rw [pow_succ', Equiv.Perm.mul_apply]
    refine ⟨mov_mov h1, ?_⟩
    have := (h.modEq h1).trans (h2.add_right b)
    convert this using 1; push_cast; ring

theorem Stp.pow_mono {a b n : ℕ} {ρ : Equiv.Perm (Fin n)} (h : Stp a b ρ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    {x y : Fin n} (hx : ρ x ≠ x) (hy : ρ y ≠ y)
    (hc : ((x : ℕ) : ℤ) ≡ (y : ℕ) [ZMOD (a + b)]) : ∀ j : ℕ, x < y → (ρ ^ j) x < (ρ ^ j) y
  | 0, hxy => by simpa using hxy
  | j + 1, hxy => by
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    refine h.mono ha hb (h.pow hx j).1 (h.pow hy j).1 (Stp.pow_mono h ha hb hx hy hc j hxy) ?_
    exact ((h.pow hx j).2.trans ((hc.add_right _))).trans (h.pow hy j).2.symm

/-- `r = (a + b) / gcd(a, b)` steps return to the class of `x`. -/
theorem dvd_rb (a b r : ℕ) (hr : r = (a + b) / Nat.gcd a b) : ((a : ℤ) + b) ∣ (r : ℤ) * b := by
  have hg : Nat.gcd a b ∣ a + b := Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  have e1 := Nat.mul_div_cancel' hg
  have e2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have : r * b = (a + b) * (b / Nat.gcd a b) := by
    calc r * b = r * (Nat.gcd a b * (b / Nat.gcd a b)) := by rw [e2]
      _ = (Nat.gcd a b * r) * (b / Nat.gcd a b) := by ring
      _ = (a + b) * (b / Nat.gcd a b) := by rw [hr, e1]
  have h := Int.natCast_dvd_natCast.2 (Dvd.intro _ this.symm)
  push_cast at h
  exact h

theorem Stp.le_pow {a b n : ℕ} {ρ : Equiv.Perm (Fin n)} (h : Stp a b ρ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∀ x : Fin n, ρ x ≠ x → x ≤ (ρ ^ ((a + b) / Nat.gcd a b)) x := by
  set r := (a + b) / Nat.gcd a b
  have hcl : ∀ x : Fin n, ρ x ≠ x → ((((ρ ^ r) x : Fin n) : ℕ) : ℤ) ≡ (x : ℕ) [ZMOD (a + b)] :=
    fun x hx => by
      have := (h.pow hx r).2
      refine this.trans ?_
      rw [Int.modEq_iff_dvd]
      have e : ((x : ℕ) : ℤ) - (((x : ℕ) : ℤ) + (r : ℤ) * b) = -((r : ℤ) * b) := by ring
      rw [e]
      exact (dvd_rb a b r rfl).neg_right
  suffices H : ∀ N, ∀ x : Fin n, (x : ℕ) = N → ρ x ≠ x → x ≤ (ρ ^ r) x from fun x => H x x rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro x hxN hx
    by_contra hlt
    rw [not_le] at hlt
    have hy : ρ ((ρ ^ r) x) ≠ (ρ ^ r) x := (h.pow hx r).1
    have h1 := ih _ (by rw [← hxN]; exact hlt) ((ρ ^ r) x) rfl hy
    have h2 := h.pow_mono ha hb hy hx (hcl x hx) r hlt
    exact lt_irrefl _ (lt_of_le_of_lt h1 h2)

theorem Stp.inv {a b n : ℕ} {ρ : Equiv.Perm (Fin n)} (h : Stp a b ρ) : Stp b a ρ⁻¹ := by
  intro m
  have e : ρ (ρ⁻¹ m) = m := by simp
  rcases h (ρ⁻¹ m) with h1 | h1 | h1 <;> rw [e] at h1
  · right; right; omega
  · right; left; exact h1.symm
  · left; omega

theorem Stp.pow_r {a b n : ℕ} {ρ : Equiv.Perm (Fin n)} (h : Stp a b ρ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ρ ^ ((a + b) / Nat.gcd a b) = 1 := by
  ext x
  by_cases hx : ρ x = x
  · rw [Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hx, Equiv.Perm.one_apply]
  · have h1 := h.le_pow ha hb x hx
    have hy := (h.pow hx ((a + b) / Nat.gcd a b)).1
    have hy' : ρ⁻¹ ((ρ ^ ((a + b) / Nat.gcd a b)) x) ≠ (ρ ^ ((a + b) / Nat.gcd a b)) x :=
      fun e => hy (by conv_lhs => rw [← e]; simp)
    have h2 := h.inv.le_pow hb ha _ hy'
    have e : ((ρ⁻¹) ^ ((a + b) / Nat.gcd a b)) ((ρ ^ ((a + b) / Nat.gcd a b)) x) = x := by
      rw [inv_pow]; simp
    rw [show (b + a) / Nat.gcd b a = (a + b) / Nat.gcd a b by rw [add_comm, Nat.gcd_comm], e] at h2
    rw [Equiv.Perm.one_apply]
    exact le_antisymm h2 h1

/-- **zerolists Lemma 1**: with steps `-a, 0, b` every cycle has length `r = (a+b)/gcd(a,b)`, so
the sign depends only on the number of moved points. -/
theorem Stp.sign {a b n : ℕ} {ρ : Equiv.Perm (Fin n)} (h : Stp a b ρ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Equiv.Perm.sign ρ = (-1) ^ (#ρ.support + #ρ.support / ((a + b) / Nat.gcd a b)) := by
  set g := Nat.gcd a b with hgdef
  set r := (a + b) / g with hrdef
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hgab : g ∣ a + b := Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  have hr0 : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) hgab) hg0
  have hall : ∀ k ∈ ρ.cycleType, k = r := by
    intro k hk
    have hkr : k ∣ r :=
      (Equiv.Perm.dvd_of_mem_cycleType hk).trans (orderOf_dvd_of_pow_eq_one (h.pow_r ha hb))
    obtain ⟨c, τ, hct, hdis, hcyc, hcard⟩ := Equiv.Perm.mem_cycleType_iff.1 hk
    obtain ⟨x, hxs⟩ := hcyc.nonempty_support
    have hcx : c x ≠ x := Equiv.Perm.mem_support.1 hxs
    have hτx : τ x = x := (hdis x).resolve_left hcx
    have hρx : ρ x ≠ x := by rw [hct, Equiv.Perm.mul_apply, hτx]; exact hcx
    have hpk : (ρ ^ k) x = x := by
      rw [hct, (hdis.commute).mul_pow, Equiv.Perm.mul_apply,
        Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hτx, ← hcard, ← hcyc.orderOf,
        pow_orderOf_eq_one, Equiv.Perm.one_apply]
    have hmod := (h.pow hρx k).2
    rw [hpk, Int.modEq_iff_dvd] at hmod
    have h1 : ((a + b : ℕ) : ℤ) ∣ ((k * b : ℕ) : ℤ) := by
      convert hmod using 1 <;> push_cast <;> ring
    have hab : a + b ∣ k * b := Int.natCast_dvd_natCast.1 h1
    have e1 : g * r = a + b := Nat.mul_div_cancel' hgab
    have e2 : g * (b / g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
    have h2 : g * r ∣ g * (k * (b / g)) := by
      rw [e1, show g * (k * (b / g)) = k * (g * (b / g)) by ring, e2]; exact hab
    have h3 : r ∣ k * (b / g) := Nat.dvd_of_mul_dvd_mul_left hg0 h2
    have hcop : r.Coprime (b / g) := by
      have hc := Nat.coprime_div_gcd_div_gcd (m := a) (n := b) hg0
      have hr' : r = a / g + b / g := by
        rw [hrdef, Nat.add_div_of_dvd_right (Nat.gcd_dvd_left a b)]
      rw [hr']
      exact Nat.coprime_add_self_left.2 hc
    exact Nat.dvd_antisymm hkr (hcop.dvd_of_dvd_mul_right h3)
  rw [Equiv.Perm.sign_of_cycleType]
  have hrep : ρ.cycleType = Multiset.replicate (Multiset.card ρ.cycleType) r :=
    Multiset.eq_replicate.2 ⟨rfl, hall⟩
  have hsum := Equiv.Perm.sum_cycleType ρ
  have hcard : Multiset.card ρ.cycleType = #ρ.support / r := by
    rw [← hsum, hrep, Multiset.sum_replicate, smul_eq_mul, Multiset.card_replicate,
      Nat.mul_div_cancel _ hr0]
  rw [hcard, hsum]

/-- `k` blocks of length `a + b`, each rotated by `b`. -/
def blks (a b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, s => (List.range' (s + b) a ++ List.range' s b) ++ blks a b k (s + (a + b))

theorem blks_perm (a b : ℕ) : ∀ (k s : ℕ), (blks a b k s).Perm (List.range' s (k * (a + b)))
  | 0, s => by simp [blks]
  | k + 1, s => by
    simp only [blks]
    rw [show (k + 1) * (a + b) = (a + b) + k * (a + b) by ring, ← List.range'_append]
    refine List.Perm.append ?_ (by simpa using blks_perm a b k (s + (a + b)))
    have e : List.range' s (a + b) = List.range' s b ++ List.range' (s + b) a := by
      rw [show a + b = b + a by ring]
      simpa using (List.range'_append (s := s) (m := b) (n := a) (step := 1)).symm
    rw [e]
    exact List.perm_append_comm

theorem dl_blks (a b : ℕ) : ∀ (k s : ℕ), (dl (blks a b k s) s : Multiset ℤ) =
    Multiset.replicate (k * a) (b : ℤ) + Multiset.replicate (k * b) (-(a : ℤ))
  | 0, s => by simp [blks, dl]
  | k + 1, s => by
    simp only [blks]
    rw [dl_append, dl_append, dl_range', dl_range', List.length_append, List.length_range',
      List.length_range', ← Multiset.coe_add, ← Multiset.coe_add,
      show s + (a + b) = s + (a + b) from rfl, dl_blks a b k (s + (a + b))]
    simp only [Multiset.coe_replicate]
    have e1 : ((s + b : ℕ) : ℤ) - s = b := by push_cast; ring
    have e2 : ((s : ℕ) : ℤ) - ((s + a : ℕ) : ℤ) = -a := by push_cast; ring
    rw [e1, e2, show (k + 1) * a = a + k * a by ring, show (k + 1) * b = b + k * b by ring,
      Multiset.replicate_add, Multiset.replicate_add]
    abel

theorem listOK_blocks' {d : List ℤ} (hs : d.Pairwise (· ≤ ·)) {a q b : ℕ} (ha1 : 1 ≤ a)
    (hb1 : 1 ≤ b) (hmin : ∀ x ∈ d, -(a : ℤ) ≤ x)
    (hb : (d.filter (· < 0)).length ≤ q * b) (hn : q * (a + b) ≤ d.length)
    (hl : ∀ j < d.length, d.length - q * a ≤ j → (b : ℤ) ≤ d.getD j 0) : ListOK d := by
  set n := d.length with hndef
  set m := n - q * (a + b) with hm
  set N := d.takeWhile (fun x => decide (x < 0)) with hNdef
  set D := d.dropWhile (fun x => decide (x < 0)) with hDdef
  have hND : N ++ D = d := List.takeWhile_append_dropWhile
  have hD : ∀ x ∈ D, 0 ≤ x := dw_ge 0 d hs
  have hNl : N.length ≤ q * b := by
    refine le_trans ?_ hb
    have hsub : N.Sublist d := by rw [← hND]; exact List.sublist_append_left _ _
    have := (hsub.filter (fun x => decide (x < 0))).length_le
    rwa [List.filter_eq_self.2 (fun x hx => by simpa using tw_lt 0 d x hx)] at this
  have hqb : q * b ≤ n := le_trans (by nlinarith) hn
  have h1 : List.Forall₂ (· ≤ ·) (List.replicate (q * b) (-(a : ℤ))) (d.take (q * b)) := by
    have := forall₂_replicate (-(a : ℤ)) (d.take (q * b)) fun x hx => hmin x (List.mem_of_mem_take hx)
    rwa [List.length_take, min_eq_left hqb] at this
  have hqab : q * b ≤ q * (a + b) := Nat.mul_le_mul_left _ (by omega)
  have h2 : List.Forall₂ (· ≤ ·) (List.replicate m 0) ((d.drop (q * b)).take m) := by
    have := forall₂_replicate 0 ((d.drop (q * b)).take m) fun x hx => by
      have hx' := List.mem_of_mem_take hx
      rw [← hND, List.drop_append, List.drop_eq_nil_of_le hNl, List.nil_append] at hx'
      exact hD x (List.mem_of_mem_drop hx')
    rwa [List.length_take, List.length_drop, min_eq_left (by rw [hm, hndef] at *; omega)] at this
  have h3 : List.Forall₂ (· ≤ ·) (List.replicate (q * a) (b : ℤ)) (d.drop (n - q * a)) := by
    have := forall₂_replicate (b : ℤ) (d.drop (n - q * a)) fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      rw [List.getElem_drop]
      have hi' : n - q * a + i < n := by rw [List.length_drop] at hi; omega
      have := hl _ hi' (by omega)
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some] at this
    rwa [List.length_drop, show n - (n - q * a) = q * a by
      have : q * a ≤ q * (a + b) := Nat.mul_le_mul_left _ (by omega)
      omega] at this
  set z := List.replicate (q * b) (-(a : ℤ)) ++ (List.replicate m 0 ++ List.replicate (q * a) (b : ℤ))
    with hz
  have hz2 : List.Forall₂ (· ≤ ·) z d := by
    have e : (d.drop (q * b)).drop m = d.drop (n - q * a) := by
      rw [List.drop_drop]; congr 1
      have : q * (a + b) = q * a + q * b := by ring
      omega
    have : List.Forall₂ (· ≤ ·) z (d.take (q * b) ++ ((d.drop (q * b)).take m ++
        (d.drop (q * b)).drop m)) := List.rel_append h1 (List.rel_append h2 (e ▸ h3))
    rwa [List.take_append_drop, List.take_append_drop] at this
  have hzl : z.length = q * (a + b) + m := by
    simp only [hz, List.length_append, List.length_replicate]; ring
  obtain ⟨ρ0, hρ0⟩ := exists_perm_of_list (n := z.length)
    (l := blks a b q 0 ++ List.range' (q * (a + b)) m) (by
      rw [List.range_eq_range', hzl, ← List.range'_append]
      exact List.Perm.append (by simpa using blks_perm a b q 0) (by simp))
  have hzm : (dl (blks a b q 0 ++ List.range' (q * (a + b)) m) 0 : Multiset ℤ) =
      (z : Multiset ℤ) := by
    rw [dl_append, ← Multiset.coe_add, dl_blks, (blks_perm a b q 0).length_eq, List.length_range',
      zero_add, dl_range', sub_self, hz, ← Multiset.coe_add, ← Multiset.coe_add]
    simp only [Multiset.coe_replicate]
    abel
  set c := Multiset.count 0 (z : Multiset ℤ)
  refine listOK_of_list hz2 (dispSum_ne_of_uniform ρ0 (by rw [hρ0, hzm])
    ((-1) ^ ((z.length - c) + (z.length - c) / ((a + b) / Nat.gcd a b))) fun ρ hρ => ?_)
  have hst : Stp a b ρ := by
    intro k
    have hm' : (ρ k : ℤ) - k ∈ dispMS ρ := Multiset.mem_map_of_mem _ (mem_univ k)
    rw [hρ] at hm'
    rcases List.mem_append.1 (Multiset.mem_coe.1 hm') with h | h
    · left; have := List.eq_of_mem_replicate h; omega
    · rcases List.mem_append.1 h with h | h
      · right; left; have := List.eq_of_mem_replicate h; exact Fin.ext (by omega)
      · right; right; have := List.eq_of_mem_replicate h; omega
  have hsupp : #ρ.support = z.length - c := by
    have e1 : ρ.support = univ.filter fun x => ρ x ≠ x := by
      ext x; simp [Equiv.Perm.mem_support]
    have e2 := count_disp ρ (fun x => ρ x = x) 0 (fun x => by
      constructor
      · intro hx; rw [hx]; ring
      · intro hx; exact Fin.ext (by omega))
    rw [hρ] at e2
    have e3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin z.length)))
      (p := fun x => ρ x = x)
    rw [card_univ, Fintype.card_fin] at e3
    rw [e1]
    simp only [ne_eq] at e3 ⊢
    omega
  rw [hst.sign ha1 hb1, hsupp]

/-! ## The half-list theorem and the zerolists tests -/

/-! ## [H]: the half-list theorem (`source/digitwork/half.tex`)

`D v` = signed count of the permutations of `0..2v` with displacements `-v, …, v` (each once).
half.tex Lemma 2 (`Half.three_dvd`, in `SFHalf.lean`) gives `D v ≡ D (v-1) mod 3` once the
coefficient at `(4v, v+1, …, 3v-1, 0)` is peeled down to `-D (v-1)` (`dispSum_peel`). -/

theorem card_stab_inj {n : ℕ} {z : Fin n → ℤ} (hz : Function.Injective z) : #(stab z) = 1 := by
  rw [card_eq_one]
  refine ⟨1, ?_⟩
  ext γ
  simp only [stab, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro h
    ext k
    simp [hz (h k)]
  · rintro rfl k
    rfl

theorem S_eq {n : ℕ} (z : Fin n → ℤ) (t : Fin n → ℕ) (ht : ∀ k, (t k : ℤ) = n - 1 + z k) :
    Half.S n t = (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) * #(stab z) *
      dispSum n (Multiset.map z univ.val) := by
  rw [← coeff_V2 z t ht, coeff_vdm_sq]
  rfl

/-- `k ↦ k + 1`, `Fin n` into the middle of `Fin (n + 2)`. -/
def midEmb (n : ℕ) : Fin n ↪ Fin (n + 2) :=
  ⟨fun k => ⟨k + 1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩

theorem midEmb_val {n : ℕ} (k : Fin n) : (midEmb n k : ℕ) = k + 1 := rfl

theorem univ_map_peel {α : Type*} {n : ℕ} (f : Fin (n + 2) → α) :
    Multiset.map f univ.val =
      f 0 ::ₘ f (Fin.last (n + 1)) ::ₘ Multiset.map (fun i : Fin n => f (midEmb n i)) univ.val := by
  rw [Fin.univ_val_map, Fin.univ_val_map, List.ofFn_succ, List.ofFn_succ', ← Multiset.cons_coe]
  congr 1
  have e1 : (fun i : Fin n => f (Fin.castSucc i).succ) = fun i => f (midEmb n i) := by
    funext i; congr 1
  rw [e1, Fin.succ_last, List.concat_eq_append]
  exact Multiset.coe_eq_coe.2 (List.perm_append_singleton _ _)

/-- The permutation `0 ↦ n+1 ↦ 0`, `k+1 ↦ ρ k + 1`. -/
noncomputable def peelP {n : ℕ} (ρ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 2)) :=
  Equiv.swap 0 (Fin.last (n + 1)) * ρ.viaFintypeEmbedding (midEmb n)

theorem midEmb_ne {n : ℕ} (k : Fin n) : midEmb n k ≠ 0 ∧ midEmb n k ≠ Fin.last (n + 1) := by
  constructor <;> intro h <;> have := congrArg Fin.val h <;> simp [midEmb_val] at this <;> omega

theorem notMem_mid {n : ℕ} {m : Fin (n + 2)} (h : m = 0 ∨ m = Fin.last (n + 1)) :
    m ∉ Set.range (midEmb n) := by
  rintro ⟨k, rfl⟩
  rcases h with h | h
  · exact (midEmb_ne k).1 h
  · exact (midEmb_ne k).2 h

theorem peelP_zero {n : ℕ} (ρ : Equiv.Perm (Fin n)) : peelP ρ 0 = Fin.last (n + 1) := by
  rw [peelP, Equiv.Perm.mul_apply,
    Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (notMem_mid (Or.inl rfl)),
    Equiv.swap_apply_left]

theorem peelP_last {n : ℕ} (ρ : Equiv.Perm (Fin n)) : peelP ρ (Fin.last (n + 1)) = 0 := by
  rw [peelP, Equiv.Perm.mul_apply,
    Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (notMem_mid (Or.inr rfl)),
    Equiv.swap_apply_right]

theorem peelP_mid {n : ℕ} (ρ : Equiv.Perm (Fin n)) (k : Fin n) :
    peelP ρ (midEmb n k) = midEmb n (ρ k) := by
  rw [peelP, Equiv.Perm.mul_apply, Equiv.Perm.viaFintypeEmbedding_apply_image,
    Equiv.swap_apply_of_ne_of_ne (midEmb_ne _).1 (midEmb_ne _).2]

theorem sign_peelP {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (peelP ρ) = -Equiv.Perm.sign ρ := by
  have h : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := fun h => by
    have := congrArg Fin.val h; simp at this
  rw [peelP, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h, Equiv.Perm.viaFintypeEmbedding_sign,
    neg_one_mul]

theorem dispMS_peelP {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    dispMS (peelP ρ) = ((n : ℤ) + 1) ::ₘ (-((n : ℤ) + 1)) ::ₘ dispMS ρ := by
  rw [dispMS, univ_map_peel, dispMS]
  have e0 : ((peelP ρ 0 : ℕ) : ℤ) - ((0 : Fin (n + 2)) : ℕ) = n + 1 := by
    rw [peelP_zero]; simp
  have el : ((peelP ρ (Fin.last (n + 1)) : ℕ) : ℤ) - ((Fin.last (n + 1) : Fin (n + 2)) : ℕ) =
      -((n : ℤ) + 1) := by
    rw [peelP_last]; simp
  rw [e0, el]
  congr 2
  refine Multiset.map_congr rfl fun k _ => ?_
  rw [peelP_mid, midEmb_val, midEmb_val]
  push_cast
  ring

theorem peelP_inj {n : ℕ} : Function.Injective (peelP (n := n)) := by
  intro ρ ρ' h
  ext k
  have := congrArg (fun π => π (midEmb n k)) h
  simp only [peelP_mid] at this
  rw [(midEmb n).injective this]

theorem peelP_surj {n : ℕ} (π : Equiv.Perm (Fin (n + 2))) (h0 : π 0 = Fin.last (n + 1))
    (hl : π (Fin.last (n + 1)) = 0) : ∃ ρ, peelP ρ = π := by
  set σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap 0 (Fin.last (n + 1)) * π with hσ
  have hσ0 : σ 0 = 0 := by rw [hσ, Equiv.Perm.mul_apply, h0, Equiv.swap_apply_right]
  have hσl : σ (Fin.last (n + 1)) = Fin.last (n + 1) := by
    rw [hσ, Equiv.Perm.mul_apply, hl, Equiv.swap_apply_left]
  have hmid : ∀ (τ : Equiv.Perm (Fin (n + 2))), τ 0 = 0 → τ (Fin.last (n + 1)) = Fin.last (n + 1) →
      ∀ k : Fin n, 1 ≤ (τ (midEmb n k) : ℕ) ∧ (τ (midEmb n k) : ℕ) ≤ n := by
    intro τ t0 tl k
    have a : τ (midEmb n k) ≠ 0 := fun h => (midEmb_ne k).1 (τ.injective (h.trans t0.symm))
    have b : τ (midEmb n k) ≠ Fin.last (n + 1) := fun h =>
      (midEmb_ne k).2 (τ.injective (h.trans tl.symm))
    have a' : (τ (midEmb n k) : ℕ) ≠ 0 := fun h => a (Fin.ext h)
    have b' : (τ (midEmb n k) : ℕ) ≠ n + 1 := fun h => b (Fin.ext (by simpa using h))
    have := (τ (midEmb n k)).2
    omega
  have hi0 : σ⁻¹ 0 = 0 := by rw [Equiv.Perm.inv_eq_iff_eq, hσ0]
  have hil : σ⁻¹ (Fin.last (n + 1)) = Fin.last (n + 1) := by rw [Equiv.Perm.inv_eq_iff_eq, hσl]
  have hback : ∀ (τ : Equiv.Perm (Fin (n + 2))) (h0 : τ 0 = 0)
      (hl : τ (Fin.last (n + 1)) = Fin.last (n + 1)) (k : Fin n),
      midEmb n ⟨(τ (midEmb n k) : ℕ) - 1, by have := hmid τ h0 hl k; omega⟩ = τ (midEmb n k) := by
    intro τ h0 hl k
    have := hmid τ h0 hl k
    exact Fin.ext (by rw [midEmb_val]; simp only; omega)
  let ρ : Equiv.Perm (Fin n) :=
    { toFun := fun k => ⟨(σ (midEmb n k) : ℕ) - 1, by have := hmid σ hσ0 hσl k; omega⟩
      invFun := fun k => ⟨(σ⁻¹ (midEmb n k) : ℕ) - 1, by have := hmid σ⁻¹ hi0 hil k; omega⟩
      left_inv := fun k => by
        apply (midEmb n).injective
        rw [hback σ⁻¹ hi0 hil, hback σ hσ0 hσl]; simp
      right_inv := fun k => by
        apply (midEmb n).injective
        rw [hback σ hσ0 hσl, hback σ⁻¹ hi0 hil]; simp }
  refine ⟨ρ, Equiv.ext fun m => ?_⟩
  by_cases m0 : m = 0
  · rw [m0, peelP_zero, h0]
  by_cases ml : m = Fin.last (n + 1)
  · rw [ml, peelP_last, hl]
  obtain ⟨k, rfl⟩ : ∃ k, midEmb n k = m := by
    have a : (m : ℕ) ≠ 0 := fun h => m0 (Fin.ext h)
    have b : (m : ℕ) ≠ n + 1 := fun h => ml (Fin.ext (by simpa using h))
    exact ⟨⟨(m : ℕ) - 1, by have := m.2; omega⟩, Fin.ext (by rw [midEmb_val]; simp only; omega)⟩
  rw [peelP, Equiv.Perm.mul_apply, Equiv.Perm.viaFintypeEmbedding_apply_image]
  have e : midEmb n (ρ k) = σ (midEmb n k) := hback σ hσ0 hσl k
  rw [e, hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_self]

/-- Peeling the displacements `±(n+1)`: they force `0 ↦ n+1 ↦ 0`. -/
theorem dispSum_peel (n : ℕ) (Z : Multiset ℤ) :
    dispSum (n + 2) (((n : ℤ) + 1) ::ₘ (-((n : ℤ) + 1)) ::ₘ Z) = -dispSum n Z := by
  classical
  unfold dispSum
  rw [← Finset.sum_subset (subset_univ (univ.image peelP)) fun π _ hπ => ?_,
    Finset.sum_image fun a _ b _ h => peelP_inj h, ← Finset.sum_neg_distrib]
  · refine sum_congr rfl fun ρ _ => ?_
    simp only [dispMS_peelP, Multiset.cons_inj_right, sign_peelP]
    split_ifs <;> simp
  · rw [if_neg]
    intro hd
    apply hπ
    have hp : ((n : ℤ) + 1) ∈ dispMS π := by rw [hd]; exact Multiset.mem_cons_self _ _
    have hm : (-((n : ℤ) + 1)) ∈ dispMS π := by
      rw [hd]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
    obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 hp
    obtain ⟨b, -, hb⟩ := Multiset.mem_map.1 hm
    have h1 := (π a).2; have h2 := (π b).2; have h3 := a.2; have h4 := b.2
    have ha0 : a = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    have hb0 : b = Fin.last (n + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
    have hpa : π 0 = Fin.last (n + 1) := by
      rw [← ha0]; exact Fin.ext (by simp only [Fin.val_last]; omega)
    have hpb : π (Fin.last (n + 1)) = 0 := by
      rw [← hb0]; exact Fin.ext (by simp only [Fin.val_zero]; omega)
    obtain ⟨ρ, hρ⟩ := peelP_surj π hpa hpb
    exact mem_image.2 ⟨ρ, mem_univ _, hρ⟩

/-- `D v`: signed count of the permutations of `0..2v` with displacements `-v, …, v`. -/
noncomputable def Dh (v : ℕ) : ℤ :=
  dispSum (2 * v + 1) (Multiset.map (fun i : Fin (2 * v + 1) => (i : ℤ) - v) univ.val)

theorem Dh_zero : Dh 0 = 1 := by
  have e : Dh 0 = dispSum 1 (Multiset.map (fun i : Fin 1 => (i : ℤ) - ((0 : ℕ) : ℤ)) univ.val) :=
    rfl
  rw [e, dispSum, Finset.sum_eq_single 1 (fun b _ hb => absurd (Subsingleton.elim b 1) hb)
    (by simp)]
  simp [dispMS]

theorem Dh_step (u : ℕ) : (3 : ℤ) ∣ Dh (u + 1) - Dh u := by
  have h := Half.three_dvd (v := u + 1) (by omega)
  have hz : Function.Injective fun i : Fin (2 * (u + 1) + 1) => (i : ℤ) - (u + 1 : ℕ) :=
    fun a b h => Fin.ext (by simpa using h)
  have hz' : Function.Injective fun i : Fin (2 * (u + 1) + 1) =>
      (Half.eT' (u + 1) i : ℤ) - (2 * (u + 1) : ℕ) := by
    intro a b h
    have ha := a.2; have hb := b.2
    simp only [Half.eT', sub_left_inj, Nat.cast_inj] at h
    refine Fin.ext ?_
    split_ifs at h <;> omega
  rw [S_eq (fun i : Fin (2 * (u + 1) + 1) => (i : ℤ) - (u + 1 : ℕ)) (Half.eT (u + 1))
      (fun k => by simp only [Half.eT]; push_cast; ring),
    S_eq (fun i : Fin (2 * (u + 1) + 1) => (Half.eT' (u + 1) i : ℤ) - (2 * (u + 1) : ℕ))
      (Half.eT' (u + 1)) (fun k => by push_cast; ring), card_stab_inj hz, card_stab_inj hz'] at h
  have hm : Multiset.map (fun i : Fin (2 * (u + 1) + 1) =>
      (Half.eT' (u + 1) i : ℤ) - (2 * (u + 1) : ℕ)) univ.val =
      (((2 * u + 1 : ℕ) : ℤ) + 1) ::ₘ (-(((2 * u + 1 : ℕ) : ℤ) + 1)) ::ₘ
        Multiset.map (fun i : Fin (2 * u + 1) => (i : ℤ) - u) univ.val := by
    rw [univ_map_peel (n := 2 * u + 1)]
    have a0 : (Half.eT' (u + 1) (0 : Fin (2 * u + 1 + 2)) : ℤ) - ((2 * (u + 1) : ℕ) : ℤ) =
        ((2 * u + 1 : ℕ) : ℤ) + 1 := by
      rw [Half.eT', if_pos (by simp)]; push_cast; ring
    have al : (Half.eT' (u + 1) (Fin.last (2 * u + 1 + 1)) : ℤ) - ((2 * (u + 1) : ℕ) : ℤ) =
        -(((2 * u + 1 : ℕ) : ℤ) + 1) := by
      rw [Half.eT', if_neg (by simp), if_pos (by simp; ring)]; push_cast; ring
    have am : ∀ k : Fin (2 * u + 1), (Half.eT' (u + 1) (midEmb (2 * u + 1) k) : ℤ) -
        ((2 * (u + 1) : ℕ) : ℤ) = (k : ℤ) - u := by
      intro k
      have := k.2
      rw [Half.eT', if_neg (by rw [midEmb_val]; omega), if_neg (by rw [midEmb_val]; omega),
        midEmb_val]
      push_cast; ring
    rw [a0, al]
    congr 2
    exact Multiset.map_congr rfl fun k _ => am k
  have hp : dispSum (2 * (u + 1) + 1) ((((2 * u + 1 : ℕ) : ℤ) + 1) ::ₘ
      (-(((2 * u + 1 : ℕ) : ℤ) + 1)) ::ₘ
        Multiset.map (fun i : Fin (2 * u + 1) => (i : ℤ) - u) univ.val) =
      -dispSum (2 * u + 1) (Multiset.map (fun i : Fin (2 * u + 1) => (i : ℤ) - u) univ.val) :=
    dispSum_peel (2 * u + 1) _
  rw [hm, hp] at h
  have e : Dh (u + 1) - Dh u = (Equiv.Perm.sign (Fin.revPerm :
      Equiv.Perm (Fin (2 * (u + 1) + 1))) : ℤ) * ((Equiv.Perm.sign (Fin.revPerm :
      Equiv.Perm (Fin (2 * (u + 1) + 1))) : ℤ) * 1 * Dh (u + 1) +
      (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (2 * (u + 1) + 1))) : ℤ) * 1 *
        -Dh u) := by
    rw [Dh, Dh]
    have hs := Int.units_mul_self (Equiv.Perm.sign (Fin.revPerm :
      Equiv.Perm (Fin (2 * (u + 1) + 1))))
    have hs' : ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (2 * (u + 1) + 1))) : ℤ)) *
        (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (2 * (u + 1) + 1))) : ℤ) = 1 := by
      rw [← Units.val_mul, hs]; rfl
    push_cast
    linear_combination (-(dispSum (2 * (u + 1) + 1) (Multiset.map (fun i :
      Fin (2 * (u + 1) + 1) => (i : ℤ) - ((u : ℤ) + 1)) univ.val)) +
      dispSum (2 * u + 1) (Multiset.map (fun i : Fin (2 * u + 1) => (i : ℤ) - u) univ.val)) * hs'
  rw [e]
  exact Dvd.dvd.mul_left h _

theorem Dh_mod (v : ℕ) : Dh v % 3 = 1 := by
  induction v with
  | zero => rw [Dh_zero]; rfl
  | succ u ih => have := Dh_step u; omega

theorem Dh_ne (v : ℕ) : Dh v ≠ 0 := fun h => by have := Dh_mod v; rw [h] at this; simp at this

/-- **[H]** (`source/digitwork/half.tex`, Theorem): lists `L_j` (`0 ≤ j < n`) of sizes at least
`n + j - ⌊(n-1)/2⌋` have distinct representatives `x_j` with distinct translates `x_j + w_j`. -/
theorem half_lists {n : ℕ} (L : Fin n → Finset ℤ) (w : Fin n → ℤ)
    (hL : ∀ j : Fin n, n + j ≤ #(L j) + (n - 1) / 2) :
    ∃ x : Fin n → ℤ, (∀ j, x j ∈ L j) ∧ Function.Injective x ∧
      Function.Injective (fun j => x j + w j) := by
  have odd : ∀ v (L : Fin (2 * v + 1) → Finset ℤ) (w : Fin (2 * v + 1) → ℤ),
      (∀ j : Fin (2 * v + 1), v + j < #(L j)) →
      ∃ x : Fin (2 * v + 1) → ℤ, (∀ j, x j ∈ L j) ∧ Function.Injective x ∧
        Function.Injective (fun j => x j + w j) := by
    intro v L w hL
    have hz : Function.Injective fun i : Fin (2 * v + 1) => (i : ℤ) - v :=
      fun a b h => Fin.ext (by simpa using h)
    refine exists_of_coeffV (fun j => v + j) ?_ w L hL
    rw [coeff_V2 (fun i : Fin (2 * v + 1) => (i : ℤ) - v) _ (fun k => by push_cast; ring),
      card_stab_inj hz]
    exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) one_ne_zero) (Dh_ne v)
  rcases Nat.even_or_odd' n with ⟨v, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos v with rfl | hv
    · exact ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
    obtain ⟨x, hx, h1, h2⟩ := odd v
      (fun j => if h : (j : ℕ) < 2 * v then L ⟨j, h⟩ else
        (Finset.range (3 * v + 1)).map ⟨((↑) : ℕ → ℤ), Nat.cast_injective⟩)
      (fun j => if h : (j : ℕ) < 2 * v then w ⟨j, h⟩ else 0) fun j => by
        split_ifs with h
        · have := hL ⟨j, h⟩
          simp only at this
          have e : (2 * v - 1) / 2 = v - 1 := by omega
          rw [e] at this
          omega
        · have := j.2
          simp only [card_map, card_range]
          omega
    refine ⟨fun j => x (Fin.castSucc j), fun j => ?_, fun a b h => ?_, fun a b h => ?_⟩
    · have := hx (Fin.castSucc j)
      simpa [dif_pos j.2] using this
    · exact Fin.castSucc_injective _ (h1 h)
    · have := @h2 (Fin.castSucc a) (Fin.castSucc b)
      simp only [Fin.val_castSucc, dif_pos a.2, dif_pos b.2] at this
      exact Fin.castSucc_injective _ (this h)
  · exact odd v L w fun j => by
      have := hL j
      have e : (2 * v + 1 - 1) / 2 = v := by omega
      rw [e] at this
      omega

/-- **[H]** for `ListOK`: `d_j ≥ j - ⌊(n'-1)/2⌋` passes. -/
theorem listOK_half {d : List ℤ}
    (h : ∀ j < d.length, (j : ℤ) - (((d.length - 1) / 2 : ℕ) : ℤ) ≤ d.getD j 0) : ListOK d := by
  refine listOK_of_fin fun S y hS => half_lists S y fun k => ?_
  have h1 := hS k
  have h2 := h k k.2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.2, Option.getD_some] at h2
  simp only [Fin.getElem_fin] at h1
  omega

/-- **zerolists Lemmas 1–2** (`source/zerolists/proof.tex` l.33–120): a sorted vector of
nonnegative sum passes when its minimum is `-1` or `Σ min(d_j, 1) ≥ 0`. -/
theorem listOK_zl {d : List ℤ} (hs : d.Pairwise (· ≤ ·)) (h0 : 0 ≤ sumZ d)
    (h : d.headD 0 = -1 ∨ 0 ≤ sumZ (d.map (min · 1))) : ListOK d := by
  rcases h with h | h
  · refine listOK_zl_a hs h0 fun x hx => ?_
    cases d with
    | nil => simp at hx
    | cons a d =>
      simp only [List.headD_cons] at h
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := (List.pairwise_cons.1 hs).1 x hx; omega
  · exact listOK_zl_b hs h

/-- **zerolists Lemma 1, blocks** (scores l.66–70): with minimum `-a`, `j` negative entries,
`q (a + b') ≤ n'`, `b' = ⌈j/q⌉`, and the largest `qa` entries at least `b'`. -/
theorem listOK_blocks {d : List ℤ} (hs : d.Pairwise (· ≤ ·)) {a q b : ℕ} (ha : d.headD 0 = -(a : ℤ))
    (hq : 1 ≤ q) (hb : (d.filter (· < 0)).length ≤ q * b) (hn : q * (a + b) ≤ d.length)
    (hl : ∀ j < d.length, d.length - q * a ≤ j → (b : ℤ) ≤ d.getD j 0) : ListOK d := by
  cases d with
  | nil => exact listOK_nonneg (by simp)
  | cons d0 d' =>
    simp only [List.headD_cons] at ha
    have hmin : ∀ x ∈ d0 :: d', -(a : ℤ) ≤ x := fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := (List.pairwise_cons.1 hs).1 x hx; omega
    rcases Nat.eq_zero_or_pos a with h0 | ha1
    · exact listOK_nonneg fun x hx => by have := hmin x hx; rw [h0] at this; simpa using this
    rcases Nat.eq_zero_or_pos b with hb0 | hb1
    · exfalso
      rw [hb0, mul_zero] at hb
      have : d0 ∈ (d0 :: d').filter (· < 0) := List.mem_filter.2 ⟨List.mem_cons_self .., by simp; omega⟩
      have hlen : ((d0 :: d').filter (· < 0)).length = 0 := by omega
      rw [List.length_eq_zero_iff.1 hlen] at this
      simp at this
    exact listOK_blocks' hs ha1 hb1 hmin hb hn hl

theorem getD_mono {d : List ℤ} (hs : d.Pairwise (· ≤ ·)) {i j : ℕ} (hij : i ≤ j)
    (hj : j < d.length) : d.getD i 0 ≤ d.getD j 0 := by
  have hi : i < d.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rcases Nat.eq_or_lt_of_le hij with rfl | h
  · exact le_rfl
  · exact List.pairwise_iff_getElem.1 hs i j hi hj h

/-- **`okL` is sound** (`core.py` `ok`; `source/zero/scores.tex` l.58–70). -/
theorem okL_sound {d : List ℤ} (hs : d.Pairwise (· ≤ ·)) (h : okL d = true) : ListOK d := by
  match d, hs, h with
  | [], _, _ => exact listOK_nonneg (by simp)
  | d0 :: rest, hs, h =>
    have hd0 : ∀ j < (d0 :: rest).length, d0 ≤ (d0 :: rest).getD j 0 := fun j hj => by
      have := getD_mono hs (Nat.zero_le j) hj
      simpa using this
    unfold okL at h
    dsimp only at h
    split_ifs at h with h1 h2 h3 h4 h5 h6 h7
    · refine listOK_nonneg fun x hx => ?_
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have := hd0 j hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this
      omega
    · refine listOK_half fun j hj => ?_
      have hm : ((d0 :: rest)[j], j) ∈ (d0 :: rest).zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]; simp [List.getElem?_eq_getElem hj]
      have := List.all_eq_true.1 h3 _ hm
      simp only [decide_eq_true_eq] at this
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact this
    · exact listOK_zl hs (by omega) (by simpa using h4)
    · obtain ⟨q0, -, hq⟩ := List.any_eq_true.1 h5
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
      set n := (d0 :: rest).length
      set neg := ((d0 :: rest).filter (· < 0)).length
      set a := (-d0).toNat
      have ha : (a : ℤ) = -d0 := by simp only [a]; omega
      have ha1 : 1 ≤ a := by omega
      set q := q0 + 1
      set b := (neg + q - 1) / q
      have hb : neg ≤ q * b := by
        have e1 := Nat.div_add_mod (neg + q - 1) q
        have e2 := Nat.mod_lt (neg + q - 1) (show 0 < q by omega)
        simp only [b]
        omega
      refine listOK_blocks hs (a := a) (q := q) (b := b) (by simp [ha]) (by omega) hb hq.1
        fun j hj hj' => le_trans hq.2 (getD_mono hs hj' hj)
    · exact listOK_fill _ none _ h7
    · exact listOK_fill _ (some _) _ (of_decide_eq_true h)
end Scr

end SevenFifths
