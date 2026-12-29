import SFPlCov
import SFPlRed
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
# `P_xyR` at the tree: from guard coverage per shape to `Concl.XY`

The shape of a short tree is its suppressed code (every centre with one leaf), a member of
`codes` of the tuple with `e := 0`; its parent types `(bare, centre)` are those of the tree.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- The tuple with `e := 0`. -/
def Tup.ze (τ : Tup) : Tup := ⟨τ.h, τ.s, τ.P, 0, τ.l, τ.ρ, τ.t⟩

def m1 (x : List ℕ) : List ℕ := x.map (min 1)

def zp (x : List ℕ) : ℕ × ℕ := (zC x, pC x)

/-- The suppressed code. -/
def supC (c : List (List ℕ)) : List (List ℕ) := (c.map m1).insertionSort fun a b => ckLe a b = true

/-- Parent types of a code. -/
def tysC (c : List (List ℕ)) : List (ℕ × ℕ) := (c.filter fun x => !x.isEmpty).map zp

theorem zC_m1 : ∀ x : List ℕ, zC (m1 x) = zC x
  | [] => rfl
  | a :: x => by
    simp only [m1, List.map_cons, zC_cons] at *
    rw [show zC (x.map (min 1)) = zC x from zC_m1 x]
    congr 1; split_ifs <;> omega

theorem pC_m1 : ∀ x : List ℕ, pC (m1 x) = pC x
  | [] => rfl
  | a :: x => by
    simp only [m1, List.map_cons, pC_cons] at *
    rw [show pC (x.map (min 1)) = pC x from pC_m1 x]
    congr 1; split_ifs <;> omega

theorem zp_m1 (x : List ℕ) : zp (m1 x) = zp x := by simp [zp, zC_m1, pC_m1]

theorem isEmpty_m1 (x : List ℕ) : (m1 x).isEmpty = x.isEmpty := by simp [m1]

theorem cstat_perm {c c' : List (List ℕ)} (h : c.Perm c') : cstat c = cstat c' := by
  have e : ∀ F : List ℕ → ℕ, sumF F c = sumF F c' := fun F => sumF_perm F h
  simp only [cstat, e]

theorem cstat_m1 (c : List (List ℕ)) : cstat (c.map m1) = (cstat c).ze := by
  have hm : ∀ a : ℕ, (min 1 a = 0 ↔ a = 0) ∧ (0 < min 1 a ↔ 0 < a) := fun a => ⟨by omega, by omega⟩
  have hb : ∀ a : ℕ, (min 1 a == 0) = (a == 0) := fun a => by cases a <;> simp
  have e1 : ∀ x, isHc (m1 x) = isHc x := fun x => by
    simp [isHc, m1, List.all_map, Function.comp_def, hb]
  have e2 : ∀ x, isSc (m1 x) = isSc x := fun x => by
    simp [isSc, m1, List.any_map, Function.comp_def, hm]
  have e3 : ∀ x, isMc (m1 x) = isMc x := fun x => by
    simp only [isMc, e2]; congr 1
    simp [m1, List.contains_iff_mem, hm]
  have e4 : ∀ x, sumF (fun a => ind (decide (0 < a))) (m1 x) = sumF (fun a => ind (decide (0 < a))) x :=
    fun x => by rw [m1, sumF_map]; exact sumF_congr fun a _ => by simp [hm]
  have e5 : ∀ x, sumF id (m1 x) = sumF (fun a => ind (decide (0 < a))) x :=
    fun x => by rw [m1, sumF_map]; exact sumF_congr fun a _ => by cases a <;> simp [ind]
  have e6 : ∀ x, sumF (fun a => ind (decide (a = 0))) (m1 x) = sumF (fun a => ind (decide (a = 0))) x :=
    fun x => by rw [m1, sumF_map]; exact sumF_congr fun a _ => by simp [hm]
  have e7 : ∀ x, (m1 x).isEmpty = x.isEmpty := isEmpty_m1
  simp only [cstat, Tup.ze, sumF_map, Function.comp_def, e1, e2, e3, e4, e5, e6, e7, Nat.sub_self]

theorem cstat_supC (c : List (List ℕ)) : cstat (supC c) = (cstat c).ze := by
  unfold supC; rw [cstat_perm (List.perm_insertionSort _ _), cstat_m1]

theorem tysC_perm {c c' : List (List ℕ)} (h : c.Perm c') :
    (tysC c : Multiset (ℕ × ℕ)) = (tysC c' : Multiset (ℕ × ℕ)) :=
  Multiset.coe_eq_coe.2 ((h.filter _).map _)

theorem tysC_supC (c : List (List ℕ)) :
    (tysC (supC c) : Multiset (ℕ × ℕ)) = (tysC c : Multiset (ℕ × ℕ)) := by
  unfold supC; rw [tysC_perm (List.perm_insertionSort _ _)]
  unfold tysC
  rw [List.filter_map, List.map_map]
  congr 1
  rw [show (zp ∘ m1) = zp from funext zp_m1]
  congr 1
  exact List.filter_congr fun x _ => by simp [Function.comp_def, isEmpty_m1]

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem gcode_len (c : V) : (gcode T c).length = #(T.ch c) := by
  rw [(gcode_perm T c).length_eq, List.length_map, Finset.length_toList]

theorem tyT_gcode (c : V) : tyT T c = zp (gcode T c) := by
  classical
  unfold tyT zp
  rw [zC_eq, pC_eq, sumF_gcode, sumF_gcode, card_filter, card_filter]
  congr 1
  · refine sum_congr rfl fun g _ => ?_
    simp [ind, card_eq_zero]
  · refine sum_congr rfl fun g _ => ?_
    simp [ind, card_eq_zero, Nat.pos_iff_ne_zero]

theorem pars_tys (u : V) :
    (pars T u).val.map (tyT T) = (tysC (codeOf T u) : Multiset (ℕ × ℕ)) := by
  classical
  rw [tysC_perm (codeOf_perm T u)]
  unfold tysC
  rw [List.filter_map, List.map_map]
  have hp : pars T u = (sC T u).filter fun c => T.ch c ≠ ∅ := by
    ext c; simp [pars, sC, and_assoc]
  rw [hp, Finset.filter_val, ← Finset.coe_toList (sC T u), Multiset.filter_coe, Multiset.map_coe]
  congr 1
  have hf : (sC T u).toList.filter (fun c => decide (T.ch c ≠ ∅)) =
      (sC T u).toList.filter ((fun x => !x.isEmpty) ∘ gcode T) := List.filter_congr fun c _ => by
    have hiff : (gcode T c).isEmpty = true ↔ T.ch c = ∅ := by
      rw [List.isEmpty_iff, ← List.length_eq_zero_iff, gcode_len, card_eq_zero]
    rcases Bool.eq_false_or_eq_true ((gcode T c).isEmpty) with h | h
    · rw [Function.comp_apply, h]; simp [hiff.1 h]
    · rw [Function.comp_apply, h]
      have : T.ch c ≠ ∅ := fun e => by rw [hiff.2 e] at h; cases h
      simp [this]
  rw [hf]
  exact List.map_congr_left fun c _ => tyT_gcode T c

theorem fLv_card (u : V) : #(fLv T u) = #(cents T u) + (tupOf T u).e := by
  have hle : #(cents T u) ≤ #(fLv T u) := by
    refine card_le_card_of_surjOn T.par fun g hg => ?_
    have hne : (T.ch g).Nonempty := nonempty_iff_ne_empty.2 (mem_filter.1 hg).2
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, by rw [fLv_eq]; exact mem_biUnion.2 ⟨g, hg, hx⟩, ch_par T hx⟩
  show #(fLv T u) = #(cents T u) + (#((cents T u).biUnion T.ch) - #(cents T u))
  rw [← fLv_eq]; omega

/-- The suppressed code of the short tree, with its parent types. -/
theorem shape_of (u : V) : supC (codeOf T u) ∈ codes (tupOf T u).ze ∧
    (pars T u).val.map (tyT T) = (tysC (supC (codeOf T u)) : Multiset (ℕ × ℕ)) := by
  refine ⟨codes_complete (List.pairwise_insertionSort _ _) (fun x hx => ?_) ?_, ?_⟩
  · unfold supC at hx; rw [(List.perm_insertionSort _ _).mem_iff, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact (codeOf_inner T u y hy).map _ fun a b h => by omega
  · rw [cstat_supC, cstat_codeOf]
  · rw [tysC_supC, pars_tys]

/-- Zero from a guard-free skeleton. -/
theorem zero_of_cov0 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hP : ∀ x ∈ memb T u, isP T x) {W H e t : ℕ} {tys : List (ℕ × ℕ)}
    (h0 : Cov0R W H e t tys #(memb T u))
    (htl : tLv T u = t) (hty : (pars T u).val.map (tyT T) = (tys : Multiset (ℕ × ℕ)))
    (hD : #(fLv T u) = #(cents T u) + e) :
    Zero T.par col (piece T u (memb T u)) u W H := by
  intro q Z hZ
  subst hZ
  obtain ⟨s, hF, a, b, c, d⟩ := h0
  exact armFit T col hcol u (subset_refl _) hP s hF a b (by rw [htl, c])
    (by rw [hty, Sk.tys_eq, d]) hD q ∅ (by simp) (by simp)

/-- **XY from coverage** at one shape. -/
theorem xy_of_cov (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hP : ∀ x ∈ memb T u, isP T x) {A B e t : ℕ} {tys : List (ℕ × ℕ)}
    (h0 : Zero T.par col (piece T u (memb T u)) u (A + 3 * #(memb T u) - 1) (B + 3 * #(memb T u) - 1))
    (h1 : CovR (A + 3 * #(memb T u)) (B + 3 * #(memb T u) + 1) e t tys #(memb T u))
    (htl : tLv T u = t) (hty : (pars T u).val.map (tyT T) = (tys : Multiset (ℕ × ℕ)))
    (hD : #(fLv T u) = #(cents T u) + e) :
    Concl.XY.Holds T.par col (piece T u (memb T u)) u
      (A + 1 + 3 * #(memb T u) - 1) (B + 1 + 3 * #(memb T u) - 1) := by
  set r := #(memb T u)
  refine ⟨fun q Z hZ => ?_, fun q Z hZ => ?_⟩
  · obtain ⟨pos, hpos⟩ := h0 q Z hZ
    exact ⟨pos, by
      rw [show A + 1 + 3 * r - 1 - 1 = A + 3 * r - 1 by omega,
        show B + 1 + 3 * r - 1 - 1 = B + 3 * r - 1 by omega]; exact hpos⟩
  · obtain ⟨z, rfl⟩ := card_eq_one.1 hZ
    obtain ⟨s, G0, sl, hF, hG, a, b, c, d⟩ := h1 q z
    obtain ⟨pos, hpos⟩ := armFit T col hcol u (subset_refl _) hP s hF a b (by rw [htl, c])
      (by rw [hty, Sk.tys_eq, d]) hD q {z} (by simp)
      (fun z' hz' => by rw [mem_singleton] at hz'; rw [hz']; exact hG)
    exact ⟨pos, by
      rw [show A + 1 + 3 * r - 1 = A + 3 * r by omega,
        show B + 1 + 3 * r - 1 + 1 = B + 3 * r + 1 by omega]; exact hpos⟩

end Tree

/-- Coverage of one shape for every `r ≥ 2`; the zero-guard half may be a listed fallback. -/
def XYShape (fb : ℕ → Prop) (A B e t : ℕ) (tys : List (ℕ × ℕ)) : Prop :=
  ∀ r, 2 ≤ r → (Cov0R (A + 3 * r - 1) (B + 3 * r - 1) e t tys r ∨ fb r) ∧
    CovR (A + 3 * r) (B + 3 * r + 1) e t tys r

/-- The fallback inputs: suppressed code and number of arms, zero-guard half only. -/
abbrev XYFb := List (Tup × List (List ℕ) × ℕ)

/-- A row of `R` at score two: every shape has a retained width with coverage (fallbacks only at
the first width). -/
def XYRow (fb : XYFb) (row : Tup × List (ℕ × ℕ)) : Prop :=
  ∀ c ∈ codes row.1.ze, ∃ j < row.2.length, 1 ≤ (row.2.getD j (0, 0)).1 ∧
    1 ≤ (row.2.getD j (0, 0)).2 ∧ ∃ tys : List (ℕ × ℕ), (tys : Multiset (ℕ × ℕ)) = (tysC c : Multiset (ℕ × ℕ)) ∧
      XYShape (fun r => j = 0 ∧ (row.1, c, r) ∈ fb) ((row.2.getD j (0, 0)).1 - 1)
        ((row.2.getD j (0, 0)).2 - 1) row.1.e row.1.t tys

/-- The tree statement owed by a fallback input. -/
def FbZero.{w} (x : Tup × List (List ℕ) × ℕ) : Prop :=
  ∀ {V : Type w} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool),
    (∀ v, v ≠ T.root → col (T.par v) ≠ col v) → ∀ u, tupOf T u = x.1 →
    supC (codeOf T u) = x.2.1 → #(memb T u) = x.2.2 → (∀ y ∈ memb T u, isP T y) →
    Zero T.par col (piece T u (memb T u)) u (((wdTab x.1).getD 0 (0, 0)).1 + 3 * x.2.2 - 2)
      (((wdTab x.1).getD 0 (0, 0)).2 + 3 * x.2.2 - 2)

theorem row_of_R2 {Q : Tup × List (ℕ × ℕ) → Prop} (hall : ∀ row ∈ r2lit, Q row) {τ : Tup}
    (hc : clsOf τ = some .R2) : Q (τ, wdTab τ) := by
  unfold clsOf at hc
  obtain ⟨e, he, hec⟩ := Option.map_eq_some_iff.1 hc
  have hτ := List.find?_some he
  rw [beq_iff_eq] at hτ
  have hw : wdTab τ = e.w := by unfold wdTab; rw [he]; rfl
  refine hall _ ?_
  rw [← r2rows_eq, hw, ← hτ]
  simp only [r2rows, List.mem_map, List.mem_filter, beq_iff_eq]
  exact ⟨e, ⟨List.mem_of_find?_eq_some he, hec⟩, rfl⟩

section Tree

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem xyR_of (fb : XYFb) (hall : ∀ row ∈ r2lit, XYRow fb row) (hfb : ∀ x ∈ fb, FbZero.{u} x)
    (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {c : GD}
    (hc : clsOf (tupOf T u) = some c) :
    c.g = .R → c.d = 2 → (∀ x ∈ memb T u, isP T x) → 2 ≤ #(memb T u) →
    ∃ ab ∈ wdT T u, Concl.XY.Holds T.par col (piece T u (memb T u)) u
      (ab.1 + 3 * #(memb T u) - 1) (ab.2 + 3 * #(memb T u) - 1) := by
  intro hg hd hP hr
  have hc2 : c = .R2 := by cases c <;> simp_all [GD.g, GD.d]
  subst hc2
  obtain ⟨hcode, hty⟩ := shape_of T u
  obtain ⟨j, hj, hA, hB, tys, htys, hsh⟩ := row_of_R2 hall hc _ hcode
  have h1 : tupOf T u ≠ ⟨1, 3, 5, 0, 1, 0, 0⟩ := fun h => by rw [h] at hc; revert hc; decide +kernel
  have h2 : tupOf T u ≠ ⟨0, 3, 6, 0, 1, 0, 0⟩ := fun h => by rw [h] at hc; revert hc; decide +kernel
  set ab := (wdTab (tupOf T u)).getD j (0, 0) with hab
  obtain ⟨c0, c1⟩ := hsh _ hr
  refine ⟨ab, by unfold wdT; rw [wd_tab h1 h2]; exact mem_of_getD hj, ?_⟩
  have hz : Zero T.par col (piece T u (memb T u)) u (ab.1 - 1 + 3 * #(memb T u) - 1)
      (ab.2 - 1 + 3 * #(memb T u) - 1) := by
    rcases c0 with c0 | ⟨rfl, hm⟩
    · exact zero_of_cov0 T col hcol u hP c0 rfl (by rw [hty, htys]) (fLv_card T u)
    · have := hfb _ hm T col hcol u rfl rfl rfl hP
      rwa [show ab.1 - 1 + 3 * #(memb T u) - 1 = ab.1 + 3 * #(memb T u) - 2 by omega,
        show ab.2 - 1 + 3 * #(memb T u) - 1 = ab.2 + 3 * #(memb T u) - 2 by omega]
  have := xy_of_cov T col hcol u hP hz c1 rfl (by rw [hty, htys]) (fLv_card T u)
  rwa [show ab.1 - 1 + 1 = ab.1 by omega, show ab.2 - 1 + 1 = ab.2 by omega] at this

end Tree

end SevenFifths
