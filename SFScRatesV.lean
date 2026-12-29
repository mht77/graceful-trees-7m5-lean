import SFScVX

/-!
# `real_ratesV`: glue (`Scr.rates` third component)

`vch1` … `vch6` restate the chain `V1 … V` of `Scr.rates`. `ratesV_glue` proves `real_ratesV`
(SFScreen statement, `Real` unfolded) from the constructions still missing: the general early
saving (V1), [A] Theorem `p2` case 2 (V4) and the single branch. V1 at `P = 4`, `E = 0` is
`early_sav`, V2 `trail_sav`, V3 `t9_sav`, V5 `ot_sav`/`te_sav`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace Scr

/-- The early saving of `rates` (V1 without the `P = 4`, `E = 0` maximum). -/
def earlyV (τ : Tup) : ℕ :=
  1 + max (τ.h / 3) ((τ.s - τ.l - 1) / 3) + min ((τ.P - 3) / 2) ((τ.P - 1 - τ.e) / 3)

def vch1 (τ : Tup) : ℤ :=
  if τ.P ≥ 3 ∧ τ.e < τ.P then
    let V' := max (rates τ).1 ((earlyV τ : ℕ) : ℤ)
    if τ.P = 4 ∧ τ.e = 0 then max V' 2 else V' else (rates τ).1

def vch2 (τ : Tup) : ℤ :=
  if τ.h ≥ 1 ∧ τ.P = 3 ∧ τ.e = 0 then max (vch1 τ) ((τ.h / 3 + 2 : ℕ) : ℤ) else vch1 τ

def vch3 (τ : Tup) : ℤ :=
  if τ.s = 2 ∧ τ.P = 2 ∧ τ.h = 0 ∧ τ.h + τ.l + τ.ρ = 0 then max (vch2 τ) 1 else vch2 τ

def vch4 (τ : Tup) : ℤ :=
  if τ.s = 2 ∧ τ.P = 2 ∧ τ.h = 0 ∧ τ.e = 0 ∧ τ.h + τ.l + τ.ρ = 1 then max (vch3 τ) 1 else vch3 τ

def vch5 (τ : Tup) : ℤ :=
  if τ.P = 2 ∧ τ.h = 2 ∧ τ.h + τ.l + τ.ρ = 2 ∧ τ.e = 0 then max (vch4 τ) 2 else vch4 τ

/-- The `η` of `rates`. -/
def etaR (τ : Tup) : ℕ := if 0 < τ.h + (τ.h + τ.l + τ.ρ) ∨ τ.e < τ.P then 1 else 0

/-- The single saving of `rates`. -/
def singleV (τ : Tup) : ℤ :=
  Int.fdiv (3 - (2 + 3 * ((etaR τ : ℕ) : ℤ) - τ.s -
    2 * ((τ.h + τ.P : ℕ) - (τ.e + τ.l + τ.ρ + τ.t : ℕ) : ℤ)) + 5) 6

def singleC (τ : Tup) : Prop :=
  τ.P = 1 ∧ etaR τ = 1 ∧ ¬ (τ.h = 0 ∧ τ.e + τ.l + τ.ρ + τ.t = 0 ∨
    τ.h = 1 ∧ τ.h + τ.l + τ.ρ = 2 ∧ τ.l = 0 ∧ τ.t + τ.e = 0)

instance (τ : Tup) : Decidable (singleC τ) := by unfold singleC; infer_instance

theorem ratesV_eq (τ : Tup) : (rates τ).2.2 =
    if singleC τ then max (vch5 τ) (singleV τ) else vch5 τ := by
  unfold rates vch5 vch4 vch3 vch2 vch1 singleC singleV etaR earlyV
  rfl

end Scr

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-- A terminal saving `v`. -/
def TSav (u : V) (v : ℤ) : Prop :=
  ∃ A B, Sav T col u .term A B ∧ sc T u (A + 1) (B + 1) (tupOf T u).eta =
    Scr.formula (tupOf T u) + 6 * v

theorem TSav.max {u : V} {a b : ℤ} (ha : TSav T col u a) (hb : TSav T col u b) :
    TSav T col u (max a b) := by
  rcases max_choice a b with e | e <;> rw [e] <;> assumption

theorem TSav.ite {u : V} {c : Prop} [Decidable c] {a b : ℤ} (ha : c → TSav T col u a)
    (hb : ¬ c → TSav T col u b) : TSav T col u (if c then a else b) := by
  split_ifs with h
  · exact ha h
  · exact hb h

/-- **`real_ratesV` from its three missing constructions** (SFScreen statement, `Real`
unfolded). -/
theorem ratesV_glue (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hs : 0 < (tupOf T u).s)
    (hV1 : (tupOf T u).P ≥ 3 ∧ (tupOf T u).e < (tupOf T u).P →
      TSav T col u ((Scr.earlyV (tupOf T u) : ℕ) : ℤ))
    (hV4 : (tupOf T u).s = 2 ∧ (tupOf T u).P = 2 ∧ (tupOf T u).h = 0 ∧ (tupOf T u).e = 0 ∧
      (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ = 1 → TSav T col u 1)
    (hS : Scr.singleC (tupOf T u) → TSav T col u (Scr.singleV (tupOf T u))) :
    ∃ A B, Sav T col u .term A B ∧ sc T u (A + 1) (B + 1) (tupOf T u).eta =
      Scr.formula (tupOf T u) + 6 * (Scr.rates (tupOf T u)).2.2 ∧ (Kind.term = .virt → 1 ≤ A) := by
  have hv := tup_valid' T u
  unfold Valid at hv
  suffices h : TSav T col u (Scr.rates (tupOf T u)).2.2 by
    obtain ⟨A, B, h1, h2⟩ := h
    exact ⟨A, B, h1, h2, by simp⟩
  have tF : TSav T col u (Scr.rates (tupOf T u)).1 := by
    obtain ⟨A, B, -, ht, hsc⟩ := ratesF_sav T col hcol u hs (le_refl (tupOf T u).t)
    rw [Scr.wt_self] at hsc
    exact ⟨A, B, ht, hsc⟩
  have t1 : TSav T col u (Scr.vch1 (tupOf T u)) := by
    unfold Scr.vch1
    refine TSav.ite T col (fun hc => ?_) (fun _ => tF)
    refine TSav.ite T col (fun hc' => TSav.max T col (TSav.max T col tF (hV1 hc)) ?_)
      (fun _ => TSav.max T col tF (hV1 hc))
    obtain ⟨A, B, h1, h2⟩ := early_sav T col hcol u hc'.1 hc'.2
    exact ⟨A, B, h1, by rw [h2]; norm_num⟩
  have t2 : TSav T col u (Scr.vch2 (tupOf T u)) := by
    unfold Scr.vch2
    refine TSav.ite T col (fun hc => TSav.max T col t1 ?_) (fun _ => t1)
    exact trail_sav T col hcol u hc.2.1 hc.2.2 hc.1
  have t3 : TSav T col u (Scr.vch3 (tupOf T u)) := by
    unfold Scr.vch3
    refine TSav.ite T col (fun hc => TSav.max T col t2 ?_) (fun _ => t2)
    obtain ⟨A, B, h1, h2⟩ := t9_sav T col hcol u (by
      simp only [Prod.mk.injEq]; omega)
    exact ⟨A, B, h1, by rw [h2]; norm_num⟩
  have t4 : TSav T col u (Scr.vch4 (tupOf T u)) := by
    unfold Scr.vch4
    exact TSav.ite T col (fun hc => TSav.max T col t3 (hV4 hc)) (fun _ => t3)
  have t5 : TSav T col u (Scr.vch5 (tupOf T u)) := by
    unfold Scr.vch5
    refine TSav.ite T col (fun hc => TSav.max T col t4 ?_) (fun _ => t4)
    rcases (show (tupOf T u).s = 1 ∨ (tupOf T u).s = 2 by omega) with h1 | h1
    · obtain ⟨A, B, h1', h2⟩ := ot_sav T col hcol u (by simp only [Prod.mk.injEq]; omega)
      exact ⟨A, B, h1', by rw [h2]; norm_num⟩
    · obtain ⟨A, B, h1', h2⟩ := te_sav T col hcol u (by simp only [Prod.mk.injEq]; omega)
      exact ⟨A, B, h1', by rw [h2]; norm_num⟩
  rw [Scr.ratesV_eq]
  exact TSav.ite T col (fun hc => TSav.max T col t5 (hS hc)) (fun _ => t5)

end Tree

end SevenFifths
