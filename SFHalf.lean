import PairedSurplus
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Pigeonhole

/-!
# The vanishing lemma of the half-list theorem (`source/digitwork/half.tex`)

`vanish` (half.tex Lemma 1, in dual form): over a field with `6 = 0`, if `g = ∏ (X - rᵢ)` has
`v` distinct roots and the functionals `φ_j` kill `g³ K[X]`, then the product functional
`⊗ φ_j` kills `V_{2v+1}(x)²`. Proof as in half.tex: split each `φ_j` along the roots (CRT),
three of the `2v+1` variables share a root, and `((b-a)(c-a)(c-b))² ≡ -6 a²b²c²` modulo cubes.

`three_dvd` (half.tex Lemma 2): the coefficients of `V²` at `(v, …, 3v)` and
`(4v, v+1, …, 3v-1, 0)` have sum divisible by 3, for every `v ≥ 1`. For `3 ∤ v` take
`g = X^v - 1` in `K = AlgebraicClosure (ZMod 3)`; for `3 ∣ v` (where `X^v - 1` is inseparable)
take the separable `g = X^v - cX - 1`, `c ≠ 0`, for which `g³ = X^{3v} - c³X³ - 1`: the reduced
coefficient is a polynomial in `c³` vanishing at infinitely many points, so its value at 0
(the case `X^{3v} = 1`) vanishes too. This replaces half.tex's generic-root argument.
-/

open Finset

namespace SevenFifths.Half

open MvPolynomial

section Gen

variable {K : Type*} [Field K]

theorem prod_X_pow_eqK {n : ℕ} (e : Fin n → ℕ) :
    ∏ i, (X i : MvPolynomial (Fin n) K) ^ e i = monomial (Finsupp.equivFunOnFinite.symm e) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp

/-- The Vandermonde product over `K`. -/
noncomputable def vdm (K : Type*) [Field K] (n : ℕ) : MvPolynomial (Fin n) K :=
  ∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i)

theorem vdm_expandK (n : ℕ) :
    vdm K n = ∑ σ : Equiv.Perm (Fin n), C ((Equiv.Perm.sign σ : ℤ) : K) *
        monomial (Finsupp.equivFunOnFinite.symm fun i => (σ i : ℕ)) 1 := by
  rw [vdm, ← Matrix.det_vandermonde, ← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← prod_X_pow_eqK]
  simp [Matrix.vandermonde_apply]

/-- The product functional `⊗ φ_j`: `x^e ↦ ∏ φ_j(t^{e_j})`. -/
noncomputable def pf {m : ℕ} (φ : Fin m → (Polynomial K →ₗ[K] K)) :
    MvPolynomial (Fin m) K →ₗ[K] K :=
  (basisMonomials (Fin m) K).constr K fun e => ∏ j, φ j (Polynomial.X ^ e j)

theorem pf_monomial {m : ℕ} (φ : Fin m → (Polynomial K →ₗ[K] K)) (e : Fin m →₀ ℕ) (c : K) :
    pf φ (monomial e c) = c * ∏ j, φ j (Polynomial.X ^ e j) := by
  have : monomial e c = c • (basisMonomials (Fin m) K e) := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, pf, Module.Basis.constr_basis, smul_eq_mul]

theorem pf_kill {m : ℕ} (φ : Fin m → (Polynomial K →ₗ[K] K)) (a : Fin m) (h : Polynomial K)
    (hφ : ∀ p, φ a (h * p) = 0) (Q : MvPolynomial (Fin m) K) :
    pf φ (Polynomial.aeval (X a) h * Q) = 0 := by
  classical
  induction Q using MvPolynomial.induction_on' with
  | monomial e c =>
    have key : ∀ p : Polynomial K, pf φ (Polynomial.aeval (X a) p * monomial e c) =
        c * φ a (p * Polynomial.X ^ e a) * ∏ j ∈ univ.erase a, φ j (Polynomial.X ^ e j) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, add_mul, map_add, hp, hq, add_mul, map_add]; ring
      | monomial k b =>
        rw [Polynomial.aeval_monomial, algebraMap_eq, X_pow_eq_monomial, C_mul_monomial,
          monomial_mul, pf_monomial, ← Finset.mul_prod_erase univ _ (mem_univ a)]
        have h1 : ∀ j ∈ univ.erase a, φ j (Polynomial.X ^ (Finsupp.single a k + e) j) =
            φ j (Polynomial.X ^ e j) := fun j hj => by
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj),
            zero_add]
        rw [prod_congr rfl h1, Finsupp.add_apply, Finsupp.single_eq_same, pow_add,
          Polynomial.monomial_mul_X_pow, ← Polynomial.C_mul_X_pow_eq_monomial,
          ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul, pow_add]
        ring
    rw [key, hφ, mul_zero, zero_mul]
  | add P Q hP hQ => rw [mul_add, map_add, hP, hQ, add_zero]

theorem pf_sum {m v : ℕ} (φ : Fin m → Fin v → (Polynomial K →ₗ[K] K)) :
    pf (fun j => ∑ i, φ j i) = ∑ ι : Fin m → Fin v, pf (fun j => φ j (ι j)) := by
  apply (basisMonomials (Fin m) K).ext
  intro e
  rw [LinearMap.sum_apply]
  simp only [coe_basisMonomials, pf_monomial, one_mul, LinearMap.sum_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem vdm_dvd {m : ℕ} {a b c : Fin m} (hab : a < b) (hbc : b < c) :
    ((X b - X a) * (X c - X a) * (X c - X b) : MvPolynomial (Fin m) K) ∣ vdm K m := by
  classical
  have hac : a < c := hab.trans hbc
  set F : Fin m → MvPolynomial (Fin m) K := fun i => ∏ j ∈ Ioi i, (X j - X i) with hF
  have h1 : (X b - X a) * (X c - X a) ∣ F a := by
    have : ({b, c} : Finset (Fin m)) ⊆ Ioi a := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact mem_Ioi.2 hab
      · rw [mem_singleton.1 hx]; exact mem_Ioi.2 hac
    have := Finset.prod_dvd_prod_of_subset _ _ (fun j => (X j - X a : MvPolynomial (Fin m) K)) this
    rwa [prod_pair hbc.ne] at this
  have h2 : (X c - X b : MvPolynomial (Fin m) K) ∣ F b :=
    dvd_prod_of_mem (fun j => (X j - X b : MvPolynomial (Fin m) K)) (mem_Ioi.2 hbc)
  have h3 : F a * F b ∣ vdm K m := by
    have := Finset.prod_dvd_prod_of_subset ({a, b} : Finset (Fin m)) univ F (subset_univ _)
    rwa [prod_pair hab.ne] at this
  exact (mul_dvd_mul h1 h2).trans h3

theorem local_vanish {m : ℕ} (h6 : (6 : K) = 0) (φ : Fin m → (Polynomial K →ₗ[K] K)) (r : K)
    {a b c : Fin m} (hab : a < b) (hbc : b < c)
    (hφ : ∀ j, (j = a ∨ j = b ∨ j = c) → ∀ p,
      φ j ((Polynomial.X - Polynomial.C r) ^ 3 * p) = 0) :
    pf φ (vdm K m * vdm K m) = 0 := by
  obtain ⟨W, hW⟩ := vdm_dvd (K := K) hab hbc
  have h6' : (6 : MvPolynomial (Fin m) K) = 0 := by
    rw [show (6 : MvPolynomial (Fin m) K) = C 6 from (map_ofNat C 6).symm, h6, C_0]
  set α : MvPolynomial (Fin m) K := X a - C r with hα
  set β : MvPolynomial (Fin m) K := X b - C r with hβ
  set γ : MvPolynomial (Fin m) K := X c - C r with hγ
  have hcube : ∀ j, (X j - C r : MvPolynomial (Fin m) K) ^ 3 =
      Polynomial.aeval (X j) ((Polynomial.X - Polynomial.C r) ^ 3) := fun j => by
    simp [algebraMap_eq]
  have key : vdm K m * vdm K m =
      α ^ 3 * ((-2 * γ ^ 3 + 2 * β * γ ^ 2 + 2 * β ^ 2 * γ - 2 * β ^ 3 + α * γ ^ 2
          - 2 * α * β * γ + α * β ^ 2) * W ^ 2) +
      β ^ 3 * ((-2 * γ ^ 3 + β * γ ^ 2 + 2 * α * γ ^ 2 - 2 * α * β * γ + 2 * α ^ 2 * γ
          + α ^ 2 * β) * W ^ 2) +
      γ ^ 3 * ((β ^ 2 * γ - 2 * α * β * γ + 2 * α * β ^ 2 + α ^ 2 * γ + 2 * α ^ 2 * β) * W ^ 2) := by
    rw [hW]
    have e1 : (X b - X a : MvPolynomial (Fin m) K) = β - α := by rw [hα, hβ]; ring
    have e2 : (X c - X a : MvPolynomial (Fin m) K) = γ - α := by rw [hα, hγ]; ring
    have e3 : (X c - X b : MvPolynomial (Fin m) K) = γ - β := by rw [hβ, hγ]; ring
    rw [e1, e2, e3]
    linear_combination (-(α ^ 2 * β ^ 2 * γ ^ 2 * W ^ 2)) * h6'
  rw [key, map_add, map_add, hα, hβ, hγ, hcube a, hcube b, hcube c,
    pf_kill φ a _ (hφ a (Or.inl rfl)), pf_kill φ b _ (hφ b (Or.inr (Or.inl rfl))),
    pf_kill φ c _ (hφ c (Or.inr (Or.inr rfl)))]
  simp

/-- **half.tex Lemma 1** (dual form): `⊗ φ_j` kills `V_{2v+1}²` when every `φ_j` kills
`(∏ (X - rᵢ))³ K[X]` for `v ≥ 1` distinct roots and `6 = 0` in `K`. -/
theorem vanish {v : ℕ} (hv : 1 ≤ v) (h6 : (6 : K) = 0) (r : Fin v → K)
    (hr : Function.Injective r) (φ : Fin (2 * v + 1) → (Polynomial K →ₗ[K] K))
    (hφ : ∀ j p, φ j ((∏ i, (Polynomial.X - Polynomial.C (r i))) ^ 3 * p) = 0) :
    pf φ (vdm K (2 * v + 1) * vdm K (2 * v + 1)) = 0 := by
  classical
  set s : Fin v → Polynomial K := fun i => (Polynomial.X - Polynomial.C (r i)) ^ 3 with hs
  have hcop : Pairwise (Function.onFun IsCoprime fun i : (univ : Finset (Fin v)) => s i) := by
    intro i j hij
    exact ((Polynomial.pairwise_coprime_X_sub_C hr) (fun h => hij (Subtype.ext h))).pow
  obtain ⟨μ, hμ⟩ := (exists_sum_eq_one_iff_pairwise_coprime
    (univ_nonempty_iff.2 ⟨(⟨0, hv⟩ : Fin v)⟩)).2 hcop
  set ψ : Fin (2 * v + 1) → Fin v → (Polynomial K →ₗ[K] K) := fun j i =>
    (φ j).comp (LinearMap.mulLeft K (μ i * ∏ k ∈ univ \ {i}, s k)) with hψ
  have hsum : (fun j => ∑ i, ψ j i) = φ := by
    funext j
    refine LinearMap.ext fun p => ?_
    simp only [hψ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← map_sum,
      ← Finset.sum_mul, hμ, one_mul]
  rw [← hsum, pf_sum, LinearMap.sum_apply]
  refine sum_eq_zero fun ι _ => ?_
  obtain ⟨i, hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card ι (n := 2) (by simp; omega)
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hi
  set f := T.orderEmbOfFin hTc
  refine local_vanish h6 _ (r i) (a := f 0) (b := f 1) (c := f 2) (f.strictMono (by decide))
    (f.strictMono (by decide)) fun j hj p => ?_
  have hjT : ι j = i := by
    have : j ∈ T := by
      rcases hj with rfl | rfl | rfl <;> exact T.orderEmbOfFin_mem hTc _
    exact (mem_filter.1 (hT this)).2
  simp only [hψ, LinearMap.comp_apply, LinearMap.mulLeft_apply, hjT]
  have e : μ i * (∏ k ∈ univ \ {i}, s k) * ((Polynomial.X - Polynomial.C (r i)) ^ 3 * p) =
      (∏ i, (Polynomial.X - Polynomial.C (r i))) ^ 3 * (μ i * p) := by
    rw [← Finset.prod_pow, ← Finset.prod_sdiff (subset_univ {i}), prod_singleton]
    ring
  rw [e]
  exact hφ j _

end Gen

end SevenFifths.Half

namespace SevenFifths.Half

open Polynomial

/-! ## Lemma 2: reduction modulo `X^{3v} - sX³ - 1` -/

/-- The target exponents `(v, v+1, …, 3v-1, 0)`. -/
def fT (v : ℕ) (j : Fin (2 * v + 1)) : ℕ := if (j : ℕ) = 2 * v then 0 else v + j

/-- The exponents `(v, …, 3v)` of `C_v`. -/
def eT (v : ℕ) (i : Fin (2 * v + 1)) : ℕ := v + i

/-- The exponents `(4v, v+1, …, 3v-1, 0)`. -/
def eT' (v : ℕ) (i : Fin (2 * v + 1)) : ℕ :=
  if (i : ℕ) = 0 then 4 * v else if (i : ℕ) = 2 * v then 0 else v + i

/-- The coefficient of `V_n²` at `t` as a signed count of permutation pairs (`coeff_vdm_sq`). -/
def S (n : ℕ) (t : Fin n → ℕ) : ℤ :=
  ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
    if ∀ i, (σ i : ℕ) + τ i = t i then (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) else 0

/-- The reduced coefficient of `x^k` at `t^{fT j}` modulo `t^{3v} = 1`. -/
def aZ (v : ℕ) (j : Fin (2 * v + 1)) (k : ℕ) : ℤ :=
  if k < 3 * v then (if fT v j = k then 1 else 0) else (if fT v j = k - 3 * v then 1 else 0)

theorem sum_fin_val (n : ℕ) : (∑ i : Fin n, (i : ℕ)) * 2 = n * (n - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id_mul_two]

theorem prod_aZ {v : ℕ} (hv : 1 ≤ v) (σ τ : Equiv.Perm (Fin (2 * v + 1))) :
    ∏ j, aZ v j (σ j + τ j) =
      (if ∀ i, (σ i : ℕ) + τ i = eT v i then 1 else 0) +
        (if ∀ i, (σ i : ℕ) + τ i = eT' v i then 1 else 0) := by
  classical
  set k : Fin (2 * v + 1) → ℕ := fun j => σ j + τ j with hk
  set P : Fin (2 * v + 1) → Prop := fun j =>
    (k j < 3 * v ∧ fT v j = k j) ∨ (¬ k j < 3 * v ∧ fT v j = k j - 3 * v) with hP
  have hA : ∀ j, aZ v j (k j) = if P j then 1 else 0 := fun j => by
    simp only [aZ, hP]
    split_ifs <;> tauto
  have hkle : ∀ j, k j ≤ 4 * v := fun j => by
    have := (σ j).2; have := (τ j).2; simp only [hk]; omega
  have hsum : ∑ j, k j = ∑ j, eT v j := by
    have h1 : ∑ j, k j = ∑ j : Fin (2 * v + 1), (j : ℕ) + ∑ j : Fin (2 * v + 1), (j : ℕ) := by
      simp only [hk, sum_add_distrib]
      rw [Equiv.sum_comp σ (fun j => (j : ℕ)), Equiv.sum_comp τ (fun j => (j : ℕ))]
    have h2 : ∑ j, eT v j = (2 * v + 1) * v + ∑ j : Fin (2 * v + 1), (j : ℕ) := by
      simp only [eT, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have h3 := sum_fin_val (2 * v + 1)
    have h4 : (2 * v + 1) * (2 * v + 1 - 1) = 2 * ((2 * v + 1) * v) := by
      rw [Nat.add_sub_cancel]; ring
    rw [h1, h2]
    omega
  set z0 : Fin (2 * v + 1) := 0
  set zl : Fin (2 * v + 1) := Fin.last (2 * v)
  have hz0 : (z0 : ℕ) = 0 := rfl
  have hzl : (zl : ℕ) = 2 * v := rfl
  have hne : z0 ≠ zl := fun h => by have := congrArg Fin.val h; rw [hz0, hzl] at this; omega
  have hf0 : fT v z0 = v := by simp only [fT, hz0]; rw [if_neg (by omega)]; rfl
  have hfl : fT v zl = 0 := by simp only [fT, hzl, if_pos]
  have he0 : eT v z0 = v := by simp only [eT, hz0]; rfl
  have hel : eT v zl = 3 * v := by simp only [eT, hzl]; ring
  have he'0 : eT' v z0 = 4 * v := by simp only [eT', hz0, if_pos]
  have he'l : eT' v zl = 0 := by rw [eT', hzl, if_neg (by omega), if_pos rfl]
  have hiff : (∀ j, P j) ↔ (∀ i, k i = eT v i) ∨ (∀ i, k i = eT' v i) := by
    constructor
    · intro hPj
      have hmid : ∀ j : Fin (2 * v + 1), (j : ℕ) ≠ 0 → (j : ℕ) ≠ 2 * v → k j = v + j := by
        intro j h0 hl
        have hPjj := hPj j
        have := hkle j
        simp only [hP, fT, if_neg hl] at hPjj
        omega
      have hd : ∑ j, ((k j : ℤ) - eT v j) = ((k z0 : ℤ) - eT v z0) + ((k zl : ℤ) - eT v zl) := by
        refine Finset.sum_eq_add z0 zl hne (fun j _ hj => ?_) (by simp) (by simp)
        have h0 : (j : ℕ) ≠ 0 := fun h => hj.1 (Fin.ext (by rw [h, hz0]))
        have hl : (j : ℕ) ≠ 2 * v := fun h => hj.2 (Fin.ext (by rw [h, hzl]))
        rw [hmid j h0 hl, eT]; simp
      have hd0 : ∑ j, ((k j : ℤ) - eT v j) = 0 := by
        have : ((∑ j, k j : ℕ) : ℤ) = ((∑ j, eT v j : ℕ) : ℤ) := by rw [hsum]
        push_cast at this
        rw [sum_sub_distrib]; linarith
      have hP0 := hPj z0
      have hPl := hPj zl
      have hk0 := hkle z0
      have hkl := hkle zl
      simp only [hP, hf0, hfl] at hP0 hPl
      rw [he0, hel] at hd
      have hcase : (k z0 = v ∧ k zl = 3 * v) ∨ (k z0 = 4 * v ∧ k zl = 0) := by omega
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        intro i
        by_cases hi0 : (i : ℕ) = 0
        · have : i = z0 := Fin.ext (by rw [hi0, hz0])
          rw [this, h1, he0]
        by_cases hil : (i : ℕ) = 2 * v
        · have : i = zl := Fin.ext (by rw [hil, hzl])
          rw [this, h2, hel]
        rw [hmid i hi0 hil, eT]
      · right
        intro i
        by_cases hi0 : (i : ℕ) = 0
        · have : i = z0 := Fin.ext (by rw [hi0, hz0])
          rw [this, h1, he'0]
        by_cases hil : (i : ℕ) = 2 * v
        · have : i = zl := Fin.ext (by rw [hil, hzl])
          rw [this, h2, he'l]
        rw [hmid i hi0 hil, eT', if_neg hi0, if_neg hil]
    · rintro (h | h) j
      · have hj := j.2
        have := h j
        simp only [hP, fT, eT] at this ⊢
        split_ifs <;> omega
      · have hj := j.2
        have := h j
        simp only [hP, fT, eT'] at this ⊢
        split_ifs at this ⊢ <;> omega
  have hboth : (∀ i, k i = eT v i) → ¬ ∀ i, k i = eT' v i := fun h1 h2 => by
    have a1 := h1 z0
    have a2 := h2 z0
    rw [he0] at a1
    rw [he'0] at a2
    omega
  rw [prod_congr rfl fun j _ => hA j, prod_boole]
  simp only [mem_univ, true_implies]
  by_cases h1 : ∀ i, k i = eT v i
  · rw [if_pos (hiff.2 (Or.inl h1)), if_pos h1, if_neg (hboth h1)]; rfl
  · by_cases h2 : ∀ i, k i = eT' v i
    · rw [if_pos (hiff.2 (Or.inr h2)), if_neg h1, if_pos h2]; rfl
    · rw [if_neg (fun h => (hiff.1 h).elim h1 h2), if_neg h1, if_neg h2]; rfl

section Red

variable {K : Type*} [Field K]

/-- The reduction modulus `X^{3v} - sX³ - 1`. -/
noncomputable def hm (v : ℕ) (s : K) : K[X] := X ^ (3 * v) - C s * X ^ 3 - 1

theorem deg_low {v : ℕ} (hv : 1 ≤ v) {s : K} (hvs : 2 ≤ v ∨ s = 0) :
    (C s * X ^ 3 + 1 : K[X]).degree < (3 * v : ℕ) := by
  rcases hvs with h | rfl
  · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt
      (lt_of_le_of_lt (degree_C_mul_X_pow_le 3 s) (by exact_mod_cast (by omega : 3 < 3 * v)))
      ?_)
    rw [degree_one]; exact_mod_cast (by omega : 0 < 3 * v)
  · rw [C_0, zero_mul, zero_add, degree_one]; exact_mod_cast (by omega : 0 < 3 * v)

theorem hm_eq (v : ℕ) (s : K) : hm v s = X ^ (3 * v) - (C s * X ^ 3 + 1) := by
  rw [hm]; ring

theorem hm_monic {v : ℕ} (hv : 1 ≤ v) {s : K} (hvs : 2 ≤ v ∨ s = 0) : (hm v s).Monic := by
  rw [hm_eq]; exact monic_X_pow_sub (deg_low hv hvs)

theorem hm_degree {v : ℕ} (hv : 1 ≤ v) {s : K} (hvs : 2 ≤ v ∨ s = 0) :
    (hm v s).degree = (3 * v : ℕ) := by
  rw [hm_eq, degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow]; exact deg_low hv hvs),
    degree_X_pow]

theorem Xpow_mod {v : ℕ} (hv : 1 ≤ v) {s : K} (hvs : 2 ≤ v ∨ s = 0) {k : ℕ} (hk : k ≤ 4 * v) :
    (X ^ k : K[X]) %ₘ hm v s =
      if k < 3 * v then X ^ k else X ^ (k - 3 * v) + C s * X ^ (k - 3 * v + 3) := by
  have hmon := hm_monic hv hvs
  split_ifs with h
  · rw [modByMonic_eq_self_iff hmon, hm_degree hv hvs, degree_X_pow]; exact_mod_cast h
  · rw [modByMonic_eq_of_dvd_sub hmon (p₂ := X ^ (k - 3 * v) + C s * X ^ (k - 3 * v + 3))
      ⟨X ^ (k - 3 * v), ?_⟩, modByMonic_eq_self_iff hmon, hm_degree hv hvs]
    · rcases hvs with h2 | rfl
      · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_
          (lt_of_le_of_lt (degree_C_mul_X_pow_le _ s) (by exact_mod_cast (by omega))))
        rw [degree_X_pow]; exact_mod_cast (by omega)
      · rw [C_0, zero_mul, add_zero, degree_X_pow]; exact_mod_cast (by omega)
    · have e : (X : K[X]) ^ k = X ^ (k - 3 * v) * X ^ (3 * v) := by
        rw [← pow_add]; congr 1; omega
      rw [e, hm]
      ring

/-- `coeff_{fT j} (· mod hm)`. -/
noncomputable def φs (v : ℕ) (s : K) (j : Fin (2 * v + 1)) : K[X] →ₗ[K] K :=
  (lcoeff K (fT v j)).comp (modByMonicHom (hm v s))

/-- `φs j (X^k)` as a polynomial in `s`, for `k ≤ 4v`. -/
noncomputable def Q (K : Type*) [Field K] (v : ℕ) (j : Fin (2 * v + 1)) (k : ℕ) : K[X] :=
  if k < 3 * v then C (if fT v j = k then 1 else 0)
  else C (if fT v j = k - 3 * v then 1 else 0) + X * C (if fT v j = k - 3 * v + 3 then 1 else 0)

theorem φs_X_pow {v : ℕ} (hv : 1 ≤ v) {s : K} (hvs : 2 ≤ v ∨ s = 0) (j : Fin (2 * v + 1))
    {k : ℕ} (hk : k ≤ 4 * v) : φs v s j (X ^ k) = (Q K v j k).eval s := by
  simp only [φs, LinearMap.comp_apply, modByMonicHom_apply, lcoeff_apply, Xpow_mod hv hvs hk, Q]
  split_ifs <;> simp_all [coeff_X_pow, coeff_C_mul]

/-- The reduced coefficient of `V²` as a polynomial in `s`. -/
noncomputable def R (K : Type*) [Field K] (v : ℕ) : K[X] :=
  ∑ σ : Equiv.Perm (Fin (2 * v + 1)), ∑ τ : Equiv.Perm (Fin (2 * v + 1)),
    C (((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℤ) : K) *
      ∏ j, Q K v j (σ j + τ j)

theorem eval_R {v : ℕ} (hv : 1 ≤ v) {s : K} (hvs : 2 ≤ v ∨ s = 0) :
    (R K v).eval s = pf (φs v s) (vdm K (2 * v + 1) * vdm K (2 * v + 1)) := by
  rw [vdm_expandK, Finset.sum_mul_sum, map_sum, R, eval_finsetSum]
  refine sum_congr rfl fun σ _ => ?_
  rw [map_sum, eval_finsetSum]
  refine sum_congr rfl fun τ _ => ?_
  rw [mul_mul_mul_comm, ← map_mul, MvPolynomial.monomial_mul, one_mul,
    MvPolynomial.C_mul_monomial, mul_one, pf_monomial, eval_mul, eval_C, eval_prod]
  push_cast
  congr 1
  refine prod_congr rfl fun j _ => ?_
  rw [Pi.add_apply, Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_equivFunOnFinite_symm, φs_X_pow hv hvs j (by
      have := (σ j).2; have := (τ j).2; omega)]

end Red

section Main

theorem exists_roots {K : Type*} [Field K] [IsAlgClosed K] {g : K[X]} (hmo : g.Monic)
    (hs : g.Separable) {n : ℕ} (hn : g.natDegree = n) :
    ∃ r : Fin n → K, Function.Injective r ∧ ∏ i, (X - C (r i)) = g := by
  classical
  have hnd := nodup_roots hs
  have hc : g.roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, hn]
  set E : Fin n ≃ g.roots.toFinset := (finCongr hc.symm).trans g.roots.toFinset.equivFin.symm
  refine ⟨fun i => (E i : K), fun i j h => E.injective (Subtype.ext h), ?_⟩
  rw [Equiv.prod_comp E (fun x : g.roots.toFinset => (X - C (x : K))),
    Finset.prod_coe_sort g.roots.toFinset (fun x => X - C x),
    Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd,
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmo IsAlgClosed.card_roots_eq_natDegree]

variable {K : Type*} [Field K]

theorem g_low {v : ℕ} (hv : 1 ≤ v) {c : K} (hvc : 2 ≤ v ∨ c = 0) :
    (C c * X + 1 : K[X]).degree < (v : ℕ) := by
  rcases hvc with h | rfl
  · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt
      (lt_of_le_of_lt (degree_C_mul_X_le c) (by exact_mod_cast (by omega : 1 < v))) ?_)
    rw [degree_one]; exact_mod_cast (by omega : 0 < v)
  · rw [C_0, zero_mul, zero_add, degree_one]; exact_mod_cast (by omega : 0 < v)

theorem g_monic {v : ℕ} (hv : 1 ≤ v) {c : K} (hvc : 2 ≤ v ∨ c = 0) :
    (X ^ v - C c * X - 1 : K[X]).Monic := by
  rw [sub_sub]; exact monic_X_pow_sub (g_low hv hvc)

theorem g_natDegree {v : ℕ} (hv : 1 ≤ v) {c : K} (hvc : 2 ≤ v ∨ c = 0) :
    (X ^ v - C c * X - 1 : K[X]).natDegree = v := by
  rw [sub_sub]
  refine natDegree_eq_of_degree_eq_some ?_
  rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow]; exact g_low hv hvc), degree_X_pow]

theorem g_cube (h3 : (3 : K) = 0) (v : ℕ) (c : K) :
    (X ^ v - C c * X - 1 : K[X]) ^ 3 = hm v (c ^ 3) := by
  have h3' : (3 : K[X]) = 0 := by
    rw [show (3 : K[X]) = C 3 from (map_ofNat C 3).symm, h3, C_0]
  rw [hm, map_pow, mul_comm 3 v, pow_mul]
  linear_combination (-(X ^ v) ^ 2 * (C c * X + 1) + X ^ v * (C c * X + 1) ^ 2 - (C c * X) ^ 2
    - C c * X) * h3'

theorem R_root [IsAlgClosed K] (h3 : (3 : K) = 0) {v : ℕ} (hv : 1 ≤ v) {c : K}
    (hvc : 2 ≤ v ∨ c = 0) (hsep : (X ^ v - C c * X - 1 : K[X]).Separable) :
    (R K v).eval (c ^ 3) = 0 := by
  have hvs : 2 ≤ v ∨ c ^ 3 = 0 := by
    rcases hvc with h | rfl
    · exact Or.inl h
    · right; ring
  have h6 : (6 : K) = 0 := by linear_combination 2 * h3
  rw [eval_R hv hvs]
  obtain ⟨r, hr, hprod⟩ := exists_roots (g_monic hv hvc) hsep (g_natDegree hv hvc)
  refine vanish hv h6 r hr _ fun j p => ?_
  rw [hprod, g_cube h3, φs, LinearMap.comp_apply, modByMonicHom_apply,
    (modByMonic_eq_zero_iff_dvd (hm_monic hv hvs)).2 (dvd_mul_right _ _), map_zero]

theorem eval_Q_zero (v : ℕ) (j : Fin (2 * v + 1)) (k : ℕ) :
    (Q K v j k).eval 0 = (aZ v j k : K) := by
  simp only [Q, aZ]
  split_ifs <;> simp

theorem sum_aZ {v : ℕ} (hv : 1 ≤ v) :
    ∑ σ : Equiv.Perm (Fin (2 * v + 1)), ∑ τ : Equiv.Perm (Fin (2 * v + 1)),
      (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) * ∏ j, aZ v j (σ j + τ j) =
      S (2 * v + 1) (eT v) + S (2 * v + 1) (eT' v) := by
  rw [S, S, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun τ _ => ?_
  rw [prod_aZ hv, mul_add]
  split_ifs <;> simp

theorem eval_R_zero {v : ℕ} (hv : 1 ≤ v) :
    (R K v).eval 0 = ((S (2 * v + 1) (eT v) + S (2 * v + 1) (eT' v) : ℤ) : K) := by
  rw [← sum_aZ hv, R, eval_finsetSum]
  push_cast
  refine sum_congr rfl fun σ _ => ?_
  rw [eval_finsetSum]
  refine sum_congr rfl fun τ _ => ?_
  rw [eval_mul, eval_C, eval_prod]
  simp only [eval_Q_zero]

end Main

/-- **half.tex Lemma 2** (as `C_v + C_{v-1} ≡ 0 mod 3`, both sides as coefficients of `V²`). -/
theorem three_dvd {v : ℕ} (hv : 1 ≤ v) :
    (3 : ℤ) ∣ S (2 * v + 1) (eT v) + S (2 * v + 1) (eT' v) := by
  set K := AlgebraicClosure (ZMod 3)
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have h0 : (R K v).eval 0 = 0 := by
    by_cases h3v : 3 ∣ v
    · have hvK : (v : K) = 0 := (CharP.cast_eq_zero_iff K 3 v).2 h3v
      have hv2 : 2 ≤ v := by obtain ⟨w, rfl⟩ := h3v; omega
      have hR : R K v = 0 := by
        apply eq_zero_of_infinite_isRoot
        have hinf : ((fun c : K => c ^ 3) '' ({0}ᶜ : Set K)).Infinite := by
          refine Set.Infinite.image (fun c _ d _ hcd => ?_) ?_
          · have h : (c - d) ^ 3 = 0 := by
              linear_combination hcd - (c ^ 2 * d - c * d ^ 2) * h3
            exact sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h)
          · exact (Set.finite_singleton (0 : K)).infinite_compl
        refine hinf.mono ?_
        rintro _ ⟨c, hc, rfl⟩
        have hc : c ≠ 0 := hc
        refine R_root h3 hv (Or.inl hv2) ?_
        rw [separable_def]
        have hd : derivative (X ^ v - C c * X - 1 : K[X]) = -C c := by
          simp [derivative_X_pow, hvK]
        rw [hd]
        exact ⟨0, -C c⁻¹, by rw [zero_mul, zero_add, neg_mul_neg, ← C_mul, inv_mul_cancel₀ hc,
          C_1]⟩
      rw [hR, eval_zero]
    · have hvK : (v : K) ≠ 0 := fun h => h3v ((CharP.cast_eq_zero_iff K 3 v).1 h)
      have hsep : (X ^ v - C 0 * X - 1 : K[X]).Separable := by
        rw [C_0, zero_mul, sub_zero, ← C_1]
        exact separable_X_pow_sub_C 1 hvK one_ne_zero
      have := R_root h3 hv (Or.inr rfl) hsep
      rwa [zero_pow (by norm_num)] at this
  rw [eval_R_zero hv] at h0
  exact (CharP.intCast_eq_zero_iff K 3 _).1 h0

end SevenFifths.Half
