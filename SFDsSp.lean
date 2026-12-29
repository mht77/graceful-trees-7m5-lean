import SFDsCore
import SFDsHigh

/-!
# Special savings (`source-18b/shiftswork/s2.tex` Theorem 1) at explicit widths

Row 1 (`0, 1, 1`, `b = u = 1`, tuple `(1, 2, 2, 0, 0, 0, t)`): canonical rows `0` (bare, parent
`0`), `1, 2` (centres under parents `1, 2`), leaf `l` at row `l + 1`; words `021, 201, 120*`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

namespace Sp1

def tA (r : ℕ) : ℕ := [0, 2, 1].getD r 0
def tB (r : ℕ) : ℕ := [1, 2, 0].getD r 0
def pC (p : ℕ) : ℕ := [1, 0, 2].getD p 0

theorem dist3 {f yv τ π : ℕ → ℕ} (h01 : f (τ 0) + yv (π 1) ≠ f (τ 1) + yv (π 0))
    (h02 : f (τ 0) + yv (π 2) ≠ f (τ 2) + yv (π 0)) (h12 : f (τ 1) + yv (π 2) ≠ f (τ 2) + yv (π 1)) :
    ∀ r < 3, ∀ r' < 3, r ≠ r' → f (τ r) + yv (π (id r')) ≠ f (τ r') + yv (π (id r)) := by
  intro r hr r' hr' hne
  interval_cases r <;> interval_cases r' <;> simp only [id] at * <;> omega

theorem okA : WordOK 3 3 2 2 1 1 1 id (· + 1) tA id :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
theorem okB : WordOK 3 3 2 2 1 1 1 id (· + 1) tB id :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩
theorem okC : WordOK 3 3 2 2 1 1 1 id (· + 1) tA pC :=
  ⟨by decide, by decide, by decide, by decide, by decide, Scr.listOK_nonneg (by decide)⟩

theorem hW : ∀ f yv : ℕ → ℕ, StrictMono f → (∀ i j, i < j → j < 3 → yv j < yv i) →
    ∃ τ π, WordOK 3 3 2 2 1 1 1 id (· + 1) τ π ∧
      ∀ r < 3, ∀ r' < 3, r ≠ r' → f (τ r) + yv (π (id r')) ≠ f (τ r') + yv (π (id r)) := by
  intro f yv hf hy
  have f01 : f 0 < f 1 := hf (by norm_num)
  have f12 : f 1 < f 2 := hf (by norm_num)
  have y01 := hy 0 1 (by norm_num) (by norm_num)
  have y12 := hy 1 2 (by norm_num) (by norm_num)
  by_cases hA : f 0 + yv 1 ≠ f 2 + yv 0 ∧ f 0 + yv 2 ≠ f 1 + yv 0 ∧ f 2 + yv 2 ≠ f 1 + yv 1
  · exact ⟨tA, id, okA, dist3 (τ := tA) (π := id) hA.1 hA.2.1 hA.2.2⟩
  by_cases hB : f 1 + yv 1 ≠ f 2 + yv 0 ∧ f 1 + yv 2 ≠ f 0 + yv 0 ∧ f 2 + yv 2 ≠ f 0 + yv 1
  · exact ⟨tB, id, okB, dist3 (τ := tB) (π := id) hB.1 hB.2.1 hB.2.2⟩
  by_cases hC : f 0 + yv 0 ≠ f 2 + yv 1 ∧ f 0 + yv 2 ≠ f 1 + yv 1 ∧ f 2 + yv 2 ≠ f 1 + yv 0
  · exact ⟨tA, pC, okC, dist3 (τ := tA) (π := pC) hC.1 hC.2.1 hC.2.2⟩
  exfalso
  simp only [ne_eq, not_and_or, not_not] at hA hB hC
  rcases hA with a | a | a <;> rcases hB with b | b | b <;> rcases hC with c | c | c <;> omega

theorem core : CoreP (3 + 3 - 1) (3 + 2 + 2 - 1 - 1) 3 3 2 id (· + 1) :=
  coreW (T := 1) (P := 2) (b := 1) (u := 1) rfl (by norm_num) (by norm_num) (by norm_num)
    (fun r hr => hr) (fun l hl => by omega) hW

end Sp1

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

namespace Sp1

noncomputable def eP (u v : V) : ℕ :=
  if v ∈ hch T u then 0 else enumOf (sch T u) (fun _ => (0 : ℕ)) v + 1
noncomputable def eG (u w : V) : ℕ := if w ∈ bareG T u then 0 else eP T u (T.par w)
noncomputable def eL (u x : V) : ℕ := eG T u (T.par x) - 1

theorem enum (u : V) (hh : #(hch T u) = 1) (hs : s2 T u = 2) (hP : #(cents T u) = 2)
    (hl : #(mixd T u) = 0) (hT : #(bareG T u) = 1) (hD : #(fLv T u) = 2) :
    Enum T u (tLv T u) 3 3 2 id (· + 1) (oD T u) (eP T u) (eG T u) (eL T u) := by
  have hs' : #(sch T u) = 2 := hs
  have hmix : mixd T u = ∅ := card_eq_zero.1 hl
  have one : ∀ S : Finset V, #S = 1 → ∀ v ∈ S, ∀ w ∈ S, v = w := fun S h v hv w hw =>
    card_le_one.1 (by omega) v hv w hw
  have eE := enumOf_enum (sch T u) (fun _ => (0 : ℕ))
  have ePh : ∀ v ∈ hch T u, eP T u v = 0 := fun v h => by simp only [eP, if_pos h]
  have ePs : ∀ v ∈ sch T u, eP T u v = enumOf (sch T u) (fun _ => (0 : ℕ)) v + 1 := fun v h => by
    simp only [eP, if_neg (fun h' => disjoint_left.1 (hch_sch_disj T u) h' h)]
  have ePs2 : ∀ v ∈ sch T u, 1 ≤ eP T u v ∧ eP T u v < 3 := fun v h => by
    rw [ePs v h]; have := eE.lt v h; omega
  have bpar : ∀ w ∈ bareG T u, T.par w ∈ hch T u := fun w hw => by
    rcases bare_par T hw with h | h
    · exact h
    · rw [hmix] at h; simp at h
  have eGb : ∀ w ∈ bareG T u, eG T u w = 0 := fun w hw => by simp only [eG, if_pos hw]
  have eGc : ∀ w ∈ cents T u, eG T u w = eP T u (T.par w) := fun w hw => by
    simp only [eG, if_neg (cent_not_bare T hw)]
  have inj1 : Set.InjOn T.par (cents T u) := Spd.injOn_of_onto T.par (fun w hw => par_cent T hw)
    (fun c hc => by
      obtain ⟨hcu, h2, h3⟩ := (mem_sch T).1 hc
      obtain ⟨w, hw, h1⟩ := (htGe_succ T).1 h2
      exact ⟨w, mem_filter.2 ⟨(mem_gS T).2 ⟨c, hcu, h3, hw⟩, (htGe_one T).1 h1⟩, ch_par T hw⟩)
    (by rw [hP, hs'])
  have inj2 : Set.InjOn T.par (fLv T u) := Spd.injOn_of_onto T.par (fun x hx => fLv_cent T hx)
    (fun w hw => by
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 (mem_filter.1 hw).2
      exact ⟨x, mem_biUnion.2 ⟨w, cent_gS T hw, hx⟩, ch_par T hx⟩)
    (by rw [hD, hP])
  have cinj : ∀ v ∈ cents T u, ∀ w ∈ cents T u, eG T u v = eG T u w → v = w := fun v hv w hw h => by
    rw [eGc v hv, eGc w hw, ePs _ (par_cent T hv), ePs _ (par_cent T hw)] at h
    exact inj1 hv hw (eE.inj _ (par_cent T hv) _ (par_cent T hw) (by omega))
  have hGi : ∀ v ∈ gS T u, ∀ w ∈ gS T u, eG T u v = eG T u w → v = w := fun v hv w hw h => by
    by_cases hbv : v ∈ bareG T u <;> by_cases hbw : w ∈ bareG T u
    · exact one _ hT v hbv w hbw
    · have hc := bare_or_cent T hw hbw
      rw [eGb v hbv, eGc w hc] at h; have := ePs2 _ (par_cent T hc); omega
    · have hc := bare_or_cent T hv hbv
      rw [eGb w hbw, eGc v hc] at h; have := ePs2 _ (par_cent T hc); omega
    · exact cinj v (bare_or_cent T hv hbv) w (bare_or_cent T hw hbw) h
  exact {
    hD := fun v hv => (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).lt v hv
    hDi := (enumOf_enum (dLv T u) fun _ => (0 : ℕ)).inj
    hP := fun v hv => by
      rcases mem_union.1 ((pars_eq T u) ▸ hv) with h | h
      · rw [ePh v h]; omega
      · exact (ePs2 v h).2
    hPi := fun v hv w hw h => by
      rcases mem_union.1 ((pars_eq T u) ▸ hv) with a | a <;>
        rcases mem_union.1 ((pars_eq T u) ▸ hw) with c | c
      · exact one _ hh v a w c
      · rw [ePh v a] at h; have := ePs2 w c; omega
      · rw [ePh w c] at h; have := ePs2 v a; omega
      · rw [ePs v a, ePs w c] at h; exact eE.inj v a w c (by omega)
    hG := fun w hw => by
      by_cases hb : w ∈ bareG T u
      · rw [eGb w hb, ePh _ (bpar w hb)]; exact ⟨by omega, rfl⟩
      · have hc := bare_or_cent T hw hb
        rw [eGc w hc]; exact ⟨(ePs2 _ (par_cent T hc)).2, rfl⟩
    hGi := hGi
    hL := fun x hx => by
      have hc := fLv_cent T hx
      have := ePs2 _ (par_cent T hc)
      refine ⟨?_, ?_⟩ <;> simp only [eL, eGc _ hc] <;> omega
    hLi := fun v hv w hw h => by
      have hcv := fLv_cent T hv; have hcw := fLv_cent T hw
      have a1 := ePs2 _ (par_cent T hcv); have a2 := ePs2 _ (par_cent T hcw)
      simp only [eL, eGc _ hcv, eGc _ hcw] at h
      exact inj2 hv hw (cinj _ hcv _ hcw (by rw [eGc _ hcv, eGc _ hcw]; omega)) }

end Sp1

/-- **[S] Theorem 1, row 1** (`0, 1, 1`; `b = u = 1`): forced charge at `(6, t + 6)` and the
terminal profile `(5, t + 5)` of the tuple `(1, 2, 2, 0, 0, 0, t)`. -/
theorem sp1_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 1) (hs : (tupOf T u).s = 2) (hP : (tupOf T u).P = 2)
    (he : (tupOf T u).e = 0) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    Cont T col u (fun _ => True) true 6 ((tupOf T u).t + 5 + 1) ∧
      UProf T.par col (shortT T u) u 5 ((tupOf T u).t + 5) := by
  have eT := card_bareG T u
  have eD := card_fLv T u
  unfold Tup.T at eT; unfold Tup.D at eD
  have hen := Sp1.enum T u (by exact hh) (by exact hs) (by exact hP) (by exact hl) (by omega)
    (by omega)
  obtain ⟨hS, hU⟩ := lemma1_core T col hcol u Sp1.core (by norm_num) hen
  exact ⟨cont_of_slot' T col hcol u hS, hU⟩

/-- The `rSp` entry `(1, 2, 2, 0, 0, 0, 0) @ (6, 6)` of `wd_R`. -/
theorem sp1_rsp (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hτ : tupOf T u = ⟨1, 2, 2, 0, 0, 0, 0⟩) : Cont T col u (fun _ => True) true 6 6 := by
  have := (sp1_sav T col hcol u (by rw [hτ]) (by rw [hτ]) (by rw [hτ]) (by rw [hτ]) (by rw [hτ])
    (by rw [hτ])).1
  rwa [hτ] at this

end Tree

end SevenFifths
