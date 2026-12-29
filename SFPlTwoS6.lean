import SFPlTwoS5
import SFPlRd000
import SFPlRd001
import SFPlRd002
import SFPlRd003
import SFPlRd004
import SFPlRd005
import SFPlRd006
import SFPlRd011
import SFPlRd012
import SFPlRd014
import SFPlRd016
import SFPlRd017
import SFPlRd019
import SFPlRd021
import SFPlRd022
import SFPlRd023
import SFPlRd031
import SFPlRd034
import SFPlRd035
import SFPlRd039
import SFPlRd043
import SFPlRd048
import SFPlRd049
import SFPlRd056
import SFPlRd057
import SFPlRd060
import SFPlRd067
import SFPlRd068
import SFPlRd076
import SFPlRd080
import SFPlRd088
import SFPlRd090
import SFPlRd092
import SFPlRd094
import SFPlRd098
import SFPlRd102
import SFPlRd117
import SFPlRd125
import SFPlRd131
import SFPlRd134
import SFPlRd143
import SFPlRd150
import SFPlRd151
import SFPlRd153
import SFPlRd155
import SFPlRd156
import SFPlRd158
import SFPlRd161
import SFPlRd163
import SFPlRd165
import SFPlRd168
import SFPlRd170
import SFPlRd171
import SFPlRd173
import SFPlRd174
import SFPlRd176
import SFPlRd178
import SFPlRd180
import SFPlRd183
import SFPlRd187
import SFPlRd190
import SFPlRd193
import SFPlRd195
import SFPlRd196
import SFPlRd198
import SFPlRd201
import SFPlRd203
import SFPlRd205
import SFPlRd206
import SFPlRd208
import SFPlRd213
import SFPlRd215
import SFPlRd216
import SFPlRd217
import SFPlRd218
import SFPlRd219
import SFPlRd222
import SFPlRd223
import SFPlRd224
import SFPlRd225
import SFPlRd226
import SFPlRd228
import SFPlRd229
import SFPlRd230
import SFPlRd233
import SFPlRd234
import SFPlRd235
import SFPlRd236
import SFPlRd237
import SFPlRd239
import SFPlRd240
import SFPlRd241
import SFPlRd243
import SFPlRd244
import SFPlRd246
import SFPlRd248
import SFPlRd250
import SFPlRd251
import SFPlRd253
import SFPlRd255
import SFPlRd259
import SFPlRd261
import SFPlRd264
import SFPlRd269
import SFPlRd271
import SFPlRd272
import SFPlRd273
import SFPlRd274
import SFPlRd275
import SFPlRd279
import SFPlRd281
import SFPlRd282
import SFPlRd283
import SFPlRd288
import SFPlRd290
import SFPlRd291
import SFPlRd292
import SFPlRd294
import SFPlRd295
import SFPlRd296
import SFPlRd297
import SFPlRd299
import SFPlRd300
import SFPlRd301
import SFPlRd304
import SFPlRd305
import SFPlRd306
import SFPlRd308
import SFPlRd309
import SFPlRd311
import SFPlRd313
import SFPlRd315
import SFPlRd317
import SFPlRd323
import SFPlRd324
import SFPlRd325
import SFPlRd326
import SFPlRd328
import SFPlRd330
import SFPlRd331
import SFPlRd332
import SFPlRd334
import SFPlRd335
import SFPlRd337
import SFPlRd339
import SFPlRd340
import SFPlRd341
import SFPlRd343
import SFPlRd345
import SFPlRd349
import SFPlRd356
import SFPlRd357
import SFPlRd358
import SFPlRd360
import SFPlRd361
import SFPlRd362
import SFPlRd364
import SFPlRd365
import SFPlRd367
import SFPlRd368
import SFPlRd370
import SFPlRd372
import SFPlRd374
import SFPlRd376
import SFPlRd379
import SFPlRd380
import SFPlRd382
import SFPlRd384
import SFPlRd386
import SFPlRd394
import SFPlRd398
import SFPlRd400
import SFPlRd404
import SFPlRd414
import SFPlRd417
import SFPlRd418
import SFPlRd419
import SFPlRd420
import SFPlRd421
import SFPlRd422
import SFPlRd423
import SFPlRd427
import SFPlRd428
import SFPlRd429
import SFPlRd434
import SFPlRd435
import SFPlRd436
import SFPlRd438
import SFPlRd439
import SFPlRd440
import SFPlRd442
import SFPlRd443
import SFPlRd445
import SFPlRd446
import SFPlRd448
import SFPlRd450
import SFPlRd452
import SFPlRd454
import SFPlRd457
import SFPlRd458
import SFPlRd459
import SFPlRd462
import SFPlRd463
import SFPlRd464
import SFPlRd466
import SFPlRd467
import SFPlRd469
import SFPlRd471
import SFPlRd473
import SFPlRd480
import SFPlRd481
import SFPlRd482
import SFPlRd484
import SFPlRd485
import SFPlRd487
import SFPlRd488
import SFPlRd491
import SFPlRd496
import SFPlRd497
import SFPlRd500
import SFPlRd503
import SFPlRd510
import SFPlRd511
import SFPlRd512
import SFPlRd517
import SFPlRd519
import SFPlRd520
import SFPlRd522
import SFPlRd525
import SFPlRd526
import SFPlRd529
import SFPlRd532
import SFPlRd533
import SFPlRd535
import SFPlRd536
import SFPlRd539
import SFPlRd544
import SFPlRd550
import SFPlRd557
import SFPlRd558
import SFPlRd560
import SFPlRd562
import SFPlRd567
import SFPlRd579
import SFPlRd582

/-!
# Coverage by gap families for every number of arms from `r₁` on

A family `(R, Gh, sl)`: base `R` at `r₁` arms with low guards `Gh` and slack `sl` (`famB2`). At
base coordinate `u` (the upper sum minus `q` and `d`) it fits (`fitB`) if `u` and `u - j` are below
`NN`, low guards, or not grandchild sums, and those of them at least `NN` outside `Gh` fit the
slack. `mem_at`: a fitting family gives the member at `q` (switches by `pat_exists`).
`cover2B`: the first family has no low guard and slack two; every `u` with `u` or `u - j` a
grandchild sum of it fits some family. `fam_cov2`: `Cov2S` for every `r₁ + d`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

open Rel

abbrev Fam2 := Rel × List ℕ × ℕ

def famB2 (W H e t : ℕ) (tys : List (ℕ × ℕ)) (r1 : ℕ) (f : Fam2) : Bool :=
  f.1.chk W H f.2.2 e f.2.1 && f.1.hb == 0 && f.1.pz == 0 &&
    decide (f.1.a + 2 * f.1.r1 + 2 ≤ W) && decide (f.1.lI + f.1.r1 + 3 ≤ f.1.a + f.1.b) &&
    decide (H < f.1.a + f.1.b) && f.1.r1 == r1 && f.1.s0.tchk && f.1.dl.length == t &&
    f.1.s0.tysE == tys

/-- A base value the family tolerates. -/
def okV (f : Fam2) (v : ℕ) : Bool :=
  decide (v < f.1.NN) || f.2.1.contains v || Arm.nm v f.1.s0.gl

/-- The slack a base value costs. -/
def cV (f : Fam2) (v : ℕ) : ℕ := if f.1.NN ≤ v ∧ v ∉ f.2.1 then 1 else 0

def fitB (f : Fam2) (j u : ℕ) : Bool :=
  okV f u && (decide (u < j) || okV f (u - j)) &&
    decide (cV f u + (if j ≤ u then cV f (u - j) else 0) ≤ f.2.2)

theorem okV_spec {f : Fam2} {v : ℕ} (h : okV f v = true) :
    v < f.1.NN ∨ v ∈ f.2.1 ∨ ∀ m < f.1.s0.N, f.1.s0.gA m ≠ v := by
  simp only [okV, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem, Arm.nm_iff] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr fun m hm e => h ?_)
    rw [← e, Sk.gl_eq]; exact List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩

section

variable {W H e t j r1 : ℕ} {tys : List (ℕ × ℕ)}

/-- The member of a fitting family at `q`. -/
theorem mem_at {f : Fam2} (hf : famB2 W H e t tys r1 f = true) (d q : ℕ)
    (hfit : fitB f j (H + 3 * d + j - q - d) = true) :
    ∃ (k : S2) (G0 : List ℕ) (sl : ℕ), k.F G0 (W + 3 * d) (H + 3 * d) sl e ∧
      k.Gd G0 sl q (H + 3 * d) ∧ k.Gd G0 sl q (H + 3 * d + j) ∧
      #(({H + 3 * d, H + 3 * d + j} : Finset ℕ).filter fun z => k.s.NN + q ≤ z ∧ z - q ∉ G0 ∧
        z < k.s.a + k.s.b + q) ≤ sl ∧
      k.s.tchk = true ∧ k.n = r1 + d ∧ k.s.t = t ∧ k.s.tysE = tys := by
  obtain ⟨R, Gh, sl⟩ := f
  simp only [famB2, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hchk, hb0⟩, pz0⟩, haW⟩, hroom⟩, hHab⟩, hr1⟩, htc⟩, hdl⟩, hty⟩ := hf
  simp only [fitB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hfit
  obtain ⟨⟨hu2, hu1⟩, hcost⟩ := hfit
  have h := R.hy_of_chk hchk
  have r1p := h.r1p; have nb := h.nb; have bH := h.bH; have lIN := h.lIN
  have hlI : R.lI = R.a + R.lo + R.r1 - 1 := by unfold lI; rw [hb0, pz0]; rfl
  obtain ⟨v1, hv1⟩ : ∃ v1, v1 = if q ≤ H + 3 * d then H + 3 * d - q else 0 := ⟨_, rfl⟩
  have h12 : v1 ≤ H + 3 * d + j - q := by rw [hv1]; split_ifs <;> omega
  have h1T : v1 < R.a + R.b + 3 * d := by rw [hv1]; split_ifs <;> omega
  obtain ⟨k0, k1, k2, hp⟩ := pat_exists (r := R.r1 + d) (c := R.lI + 2 * d)
    (T := R.a + R.b + 3 * d) h12 h1T (by omega)
  have hF := F2_mem (d := d) (k0 := k0) (k1 := k1) (k2 := k2) h hb0 pz0 haW hroom (le_refl sl)
  have V : ∀ i < R.r1 + d, _ := fun i hi => mem2_vals (d := d) (k0 := k0) (k1 := k1) (k2 := k2)
    hb0 pz0 r1p hi
  have hn : (R.mem2 d k0 k1 k2).n = R.r1 + d := mem2_n
  set k := R.mem2 d k0 k1 k2 with hk
  have eNN : k.s.NN = R.NN + d := rfl
  have ea : k.s.a = R.a + d := rfl
  have eb : k.s.b = R.b + 2 * d := rfl
  have eN : k.s.N = R.s0.N := by have := mem_N (R := R) (d := d) (k := 0); exact this
  have egA : ∀ m < R.s0.N, k.s.gA m = R.s0.gA m + d := fun m hm => by
    have := mem_gA (R := R) (d := d) (k := 0) hm (h.x1 m hm).2.2.1; exact this
  -- a value tolerated at `q`
  have tol : ∀ z, R.NN + d ≤ z → (z < R.NN + d + q ∨ ((z - q - d < R.NN ∨ z - q - d ∈ Gh ∨
      ∀ m < R.s0.N, R.s0.gA m ≠ z - q - d) ∧ (∀ i < R.r1 + d, z - q ≠ k.s1 i ∧ z - q ≠ k.tp i ∧
      z - q ≠ k.tp i + 1) ∧ (z - q - d ∈ Gh ∨ 1 ≤ sl ∨ R.a + R.b + 3 * d ≤ z - q))) →
      k.Gd (Gh.map (· + d)) sl q z := by
    intro z hz hc
    refine ⟨fun j hj e => ?_, fun i hi e => ?_, fun i hi e => ?_, ?_⟩
    · have := (hF.hs.d1 j hj).1; rw [eNN] at this; omega
    · have := (hF.hs.y1 i hi).1; rw [eNN] at this; omega
    · have := (hF.w1 i hi).1; rw [eNN] at this; omega
    rcases hc with hc | ⟨h1, h2, h3⟩
    · exact Or.inl (by rw [eNN]; omega)
    · by_cases hq : z < R.NN + d + q
      · exact Or.inl (by rw [eNN]; omega)
      by_cases hG : z - q - d ∈ Gh
      · exact Or.inr (Or.inl (List.mem_map.2 ⟨_, hG, by omega⟩))
      refine Or.inr (Or.inr ⟨fun m hm e => ?_, fun i hi => ?_, ?_⟩)
      · rw [eN] at hm; rw [egA m hm] at e
        rcases h1 with h1 | h1 | h1
        · omega
        · exact hG h1
        · exact h1 m hm (by omega)
      · rw [hn] at hi; exact h2 i hi
      · rcases h3 with h3 | h3 | h3
        · exact absurd h3 hG
        · exact Or.inl h3
        · right; rw [ea, eb]; omega
  have hpat : ∀ v, (v = v1 ∨ v = H + 3 * d + j - q) → ∀ i < R.r1 + d, v ≠ k.s1 i ∧ v ≠ k.tp i ∧ v ≠ k.tp i + 1 := by
    intro v hv i hi
    obtain ⟨-, -, -, -, hs, ht, -⟩ := V i hi
    rw [hs, ht]
    have := hp i hi
    rcases hv with rfl | rfl <;> omega
  have hcV : ∀ v, cV (R, Gh, sl) v = if R.NN ≤ v ∧ v ∉ Gh then 1 else 0 := fun v => rfl
  have hNH : R.NN ≤ H := by omega
  have m2 : ∀ v, v - d ∈ Gh → R.NN + d ≤ v → v ∈ Gh.map (· + d) := fun v hv hl =>
    List.mem_map.2 ⟨v - d, hv, by omega⟩
  refine ⟨k, Gh.map (· + d), sl, hF, tol _ (by omega) ?_, tol _ (by omega) ?_, ?_, ?_, by rw [hn, hr1],
    ?_, ?_⟩
  · by_cases hq : H + 3 * d < R.NN + d + q
    · exact Or.inl hq
    right
    have hv1e : v1 = H + 3 * d - q := by rw [hv1, if_pos (by omega)]
    have hj : j ≤ H + 3 * d + j - q - d := by omega
    have hu1' : okV (R, Gh, sl) (H + 3 * d + j - q - d - j) = true := by
      rcases hu1 with hu1 | hu1
      · omega
      · exact hu1
    have e1 : H + 3 * d + j - q - d - j = H + 3 * d - q - d := by omega
    rw [e1] at hu1'
    rw [if_pos hj, e1] at hcost
    refine ⟨okV_spec hu1', fun i hi => hpat _ (Or.inl hv1e.symm) i hi, ?_⟩
    by_cases hG : H + 3 * d - q - d ∈ Gh
    · exact Or.inl hG
    · right; left
      have hc1 : cV (R, Gh, sl) (H + 3 * d - q - d) = 1 := by rw [hcV, if_pos ⟨by omega, hG⟩]
      omega
  · by_cases hq : H + 3 * d + j < R.NN + d + q
    · exact Or.inl hq
    right
    refine ⟨okV_spec hu2, fun i hi => hpat _ (Or.inr rfl) i hi, ?_⟩
    by_cases hG : H + 3 * d + j - q - d ∈ Gh
    · exact Or.inl hG
    · right; left
      have hc2 : cV (R, Gh, sl) (H + 3 * d + j - q - d) = 1 := by rw [hcV, if_pos ⟨by omega, hG⟩]
      omega
  · refine (card_pair_filter _ _ _).trans ?_
    simp only [eNN, ea, eb]
    have a2 : (if R.NN + d + q ≤ H + 3 * d + j ∧ H + 3 * d + j - q ∉ Gh.map (· + d) ∧
        H + 3 * d + j < R.a + d + (R.b + 2 * d) + q then 1 else 0) ≤
        cV (R, Gh, sl) (H + 3 * d + j - q - d) := by
      by_cases c1 : R.NN + d + q ≤ H + 3 * d + j ∧ H + 3 * d + j - q ∉ Gh.map (· + d) ∧
          H + 3 * d + j < R.a + d + (R.b + 2 * d) + q
      · rw [if_pos c1, hcV, if_pos ⟨by omega, fun hh => c1.2.1 (m2 _ hh (by omega))⟩]
      · rw [if_neg c1]; exact Nat.zero_le _
    have a1 : (if R.NN + d + q ≤ H + 3 * d ∧ H + 3 * d - q ∉ Gh.map (· + d) ∧
        H + 3 * d < R.a + d + (R.b + 2 * d) + q then 1 else 0) ≤
        if j ≤ H + 3 * d + j - q - d then cV (R, Gh, sl) (H + 3 * d + j - q - d - j) else 0 := by
      by_cases c1 : R.NN + d + q ≤ H + 3 * d ∧ H + 3 * d - q ∉ Gh.map (· + d) ∧
          H + 3 * d < R.a + d + (R.b + 2 * d) + q
      · rw [if_pos c1, if_pos (by omega), show H + 3 * d + j - q - d - j = H + 3 * d - q - d by omega,
          hcV, if_pos ⟨by omega, fun hh => c1.2.1 (m2 _ hh (by omega))⟩]
      · rw [if_neg c1]; exact Nat.zero_le _
    omega
  · have := mem_tchk (R := R) (d := d) (k := 0); rw [← htc]; exact this
  · have := mem_t (R := R) (d := d) (k := 0); rw [← hdl]; exact this
  · have := mem_tysE (R := R) (d := d) (k := 0); rw [← hty]; exact this

end

/-- The light cover check of a family list. -/
def cover2B (fe : List Fam2) (j : ℕ) : Bool :=
  match fe with
  | [] => false
  | B :: _ => B.2.1.isEmpty && decide (2 ≤ B.2.2) &&
      (B.1.s0.gl ++ B.1.s0.gl.map (· + j)).all fun u => fe.any fun f => fitB f j u

theorem cover_fit {fe : List Fam2} {j : ℕ} (h : cover2B fe j = true) (u : ℕ) :
    ∃ f ∈ fe, fitB f j u = true := by
  match fe, h with
  | [], h => simp [cover2B] at h
  | B :: fe', h =>
    simp only [cover2B, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true] at h
    obtain ⟨⟨hG, hsl⟩, hall⟩ := h
    by_cases hu : u ∈ B.1.s0.gl ++ B.1.s0.gl.map (· + j)
    · exact hall u hu
    refine ⟨B, List.mem_cons_self, ?_⟩
    simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and] at hu
    obtain ⟨hu1, hu2⟩ := hu
    have ok1 : okV B u = true := by
      simp only [okV, Bool.or_eq_true, Arm.nm_iff]; exact Or.inr hu1
    simp only [fitB, ok1, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · by_cases hj : u < j
      · exact Or.inl hj
      · right
        simp only [okV, Bool.or_eq_true, Arm.nm_iff]
        exact Or.inr fun hm => hu2 _ hm (by omega)
    · have c1 : cV B u ≤ 1 := by unfold cV; split_ifs <;> omega
      have c2 : cV B (u - j) ≤ 1 := by unfold cV; split_ifs <;> omega
      split_ifs <;> omega

/-- **Gap families cover every `r ≥ r₁`.** -/
theorem fam_cov2 {W H e t j r1 : ℕ} {tys : List (ℕ × ℕ)} {fe : List Fam2}
    (hok : ∀ f ∈ fe, famB2 W H e t tys r1 f = true) (hc : cover2B fe j = true) (d : ℕ) :
    Cov2S (W + 3 * d) (H + 3 * d) j e t tys (r1 + d) := by
  intro q
  obtain ⟨f, hf, hfit⟩ := cover_fit hc (H + 3 * d + j - q - d)
  exact mem_at (hok f hf) d q hfit

end SevenFifths
