import SFPlKPC
import SFFinMk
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
# Markers on `P^r` (`P_mR` at `d = 2`, `P_mP`): the single guard `Y` at every `q`

`Marker X Y` follows from placements at `(X + 1, Y)` avoiding the sum `Y` at every `q`; those come
from the compressed arm test with the guard `H = Y` (`CovRY`, as for `P_kpR`).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- The rows of one class. -/
def rowsOf (c : GD) : List (Tup × List (ℕ × ℕ)) :=
  (tab.filter fun e => e.c == c).map fun e => (e.τ, e.w)

theorem row_of_cls {Q : Tup × List (ℕ × ℕ) → Prop} {c : GD} {lit : List (Tup × List (ℕ × ℕ))}
    (heq : rowsOf c = lit) (hall : ∀ row ∈ lit, Q row) {τ : Tup} (hc : clsOf τ = some c) :
    Q (τ, wdTab τ) := by
  unfold clsOf at hc
  obtain ⟨e, he, hec⟩ := Option.map_eq_some_iff.1 hc
  have hτ := List.find?_some he
  rw [beq_iff_eq] at hτ
  have hw : wdTab τ = e.w := by unfold wdTab; rw [he]; rfl
  refine hall _ ?_
  rw [← heq, hw, ← hτ]
  simp only [rowsOf, List.mem_map, List.mem_filter, beq_iff_eq]
  exact ⟨e, ⟨List.mem_of_find?_eq_some he, hec⟩, rfl⟩

theorem cls_ex1 : clsOf ⟨1, 3, 5, 0, 1, 0, 0⟩ = some .F6 := by decide +kernel
theorem cls_ex2 : clsOf ⟨0, 3, 6, 0, 1, 0, 0⟩ = some .F6 := by decide +kernel

theorem wdT_of {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (u : V) {c : GD}
    (hc : clsOf (tupOf T u) = some c) (hF : c ≠ .F6) : wdT T u = wdTab (tupOf T u) := by
  have h1 : tupOf T u ≠ ⟨1, 3, 5, 0, 1, 0, 0⟩ := fun h => by
    rw [h, cls_ex1] at hc; exact hF (Option.some.inj hc).symm
  have h2 : tupOf T u ≠ ⟨0, 3, 6, 0, 1, 0, 0⟩ := fun h => by
    rw [h, cls_ex2] at hc; exact hF (Option.some.inj hc).symm
  unfold wdT; rw [wd_tab h1 h2]

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem marker_of_fitY {S : Finset V} {ρ : V} (hS : IsPiece T.par col S ρ) {X Y : ℕ}
    (h : ∀ q, ∃ pos, FitQ T.par col S ρ q {Y} (X + 1) Y pos) : Marker T.par col S ρ X Y := by
  intro q
  obtain ⟨pos, hp⟩ := h q
  refine ⟨pos, Y, le_rfl, (hp.mono le_rfl (Nat.le_succ Y)).anti (empty_subset _),
    fun v hv hc => (hp.lt2 v hv hc).ne, fun v hv hvρ => ⟨fun e => hp.avoid v hv hvρ (by simp [e]), ?_⟩⟩
  have := FitQ.sum_le col hp hS (by omega) hv hvρ
  omega

theorem mk_of_cov (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {W : Finset V}
    (hW : W ⊆ memb T u) (hP : ∀ x ∈ W, isP T x) {X Y e t : ℕ} {tys : List (ℕ × ℕ)}
    (h : CovRY (X + 1) Y e t tys #W) (htl : tLv T u = t)
    (hty : (pars T u).val.map (tyT T) = (tys : Multiset (ℕ × ℕ)))
    (hD : #(fLv T u) = #(cents T u) + e) :
    Marker T.par col (piece T u W) u X Y := by
  refine marker_of_fitY T col (piece_isPiece T col hcol u hW) fun q => ?_
  obtain ⟨s, G0, sl, hF, hG, a, b, c, d⟩ := h q
  exact armFit T col hcol u hW hP s hF a b (by rw [htl, c]) (by rw [hty, Sk.tys_eq, d]) hD q {Y}
    (by simp) (fun z hz => by rw [mem_singleton] at hz; rw [hz]; exact hG)

end Tree

/-- A row for markers: every shape has a width with coverage of the guard `b + 3r - 1` at
lengths `(a + 3r, b + 3r - 1)` for every `r ≥ 1`, or a listed fallback. -/
def MKRow (fb : KPFb) (row : Tup × List (ℕ × ℕ)) : Prop :=
  ∀ c ∈ codes row.1.ze, ∃ j < row.2.length, 1 ≤ (row.2.getD j (0, 0)).1 ∧ ∃ tys : List (ℕ × ℕ),
      (tys : Multiset (ℕ × ℕ)) = (tysC c : Multiset (ℕ × ℕ)) ∧
      KPShape (fun r => (row.1, c, r) ∈ fb) ((row.2.getD j (0, 0)).1 - 1)
        (row.2.getD j (0, 0)).2 row.1.e row.1.t tys

/-- The tree statement owed by a marker fallback input (first retained width). -/
def FbMK.{w} (x : Tup × List (List ℕ) × ℕ) : Prop :=
  ∀ {V : Type w} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool),
    (∀ v, v ≠ T.root → col (T.par v) ≠ col v) → ∀ u (W : Finset V), tupOf T u = x.1 →
    supC (codeOf T u) = x.2.1 → W ⊆ memb T u → (∀ y ∈ W, isP T y) → #W = x.2.2 →
    Marker T.par col (piece T u W) u (((wdTab x.1).getD 0 (0, 0)).1 + 3 * x.2.2 - 1)
      (((wdTab x.1).getD 0 (0, 0)).2 + 3 * x.2.2 - 1)

/-- The check of one row of marker fallbacks (all codes of `τ`). -/
def fbRowM (τ : Tup) (ab : ℕ × ℕ)
    (es : List (List (List ℕ) × ℕ × List (List (List ℕ) × List (List ℕ × ℕ) × ℕ))) : Bool :=
  ((wdTab τ).getD 0 (0, 0) == ab) && (codes τ).all fun c => es.all fun e =>
    !(supC c == e.1) || (bdChk (wordC c) && ((e.2.2.lookup c).any fun z =>
      mkChk (attP (wordC c) e.2.1) (ab.1 + 3 * e.2.1 - 1) (ab.2 + 3 * e.2.1 - 1) z.1 z.2))

theorem fbRowM_sound.{w} {τ : Tup} {ab : ℕ × ℕ}
    {es : List (List (List ℕ) × ℕ × List (List (List ℕ) × List (List ℕ × ℕ) × ℕ))}
    (h : fbRowM τ ab es = true) : ∀ e ∈ es, FbMK.{w} (τ, e.1, e.2.1) := by
  intro e he V _ _ T col hcol u W htup hsup hW hP hr
  simp only [fbRowM, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hab, hall⟩ := h
  have hc : codeOf T u ∈ codes τ := by
    have := (shortT_code T u).1; rw [htup] at this; exact this
  have h1 := hall _ hc e he
  simp only [hsup, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    Option.any_eq_true] at h1
  obtain ⟨hb, z, -, hz⟩ := h1
  have hs := shape_attPP T hW hP hb
  rw [hr] at hs
  simp only [hab]
  exact marker_of_chk (piece_isPiece T col hcol u hW) hs hz

section Tree

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-- Markers on `P^r` for every tuple of a class other than `F6`. -/
theorem mk_of_rows {c : GD} (hF : c ≠ .F6) {lit : List (Tup × List (ℕ × ℕ))} (fb : KPFb)
    (heq : rowsOf c = lit) (hall : ∀ row ∈ lit, MKRow fb row) (hfb : ∀ x ∈ fb, FbMK.{u} x)
    (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hc : clsOf (tupOf T u) = some c) : ∀ W ⊆ memb T u, W.Nonempty → (∀ x ∈ W, isP T x) →
    ∃ ab ∈ wdT T u,
      Marker T.par col (piece T u W) u (ab.1 + 3 * #W - 1) (ab.2 + 3 * #W - 1) := by
  intro W hW hne hP
  obtain ⟨hcode, hty⟩ := shape_of T u
  obtain ⟨j, hj, hA, tys, htys, hsh⟩ := row_of_cls heq hall hc _ hcode
  have hwd := wdT_of T u hc hF
  have hr : 1 ≤ #W := card_pos.2 hne
  rcases hsh #W hr with hcov | hfbm
  · set ab := (wdTab (tupOf T u)).getD j (0, 0) with hab
    refine ⟨ab, by rw [hwd]; exact mem_of_getD hj, ?_⟩
    have hcov' : CovRY (ab.1 + 3 * #W - 1 + 1) (ab.2 + 3 * #W - 1) (tupOf T u).e (tupOf T u).t
        tys #W := by
      rw [show ab.1 + 3 * #W - 1 + 1 = ab.1 - 1 + 3 * #W + 1 by omega]; exact hcov
    exact mk_of_cov T col hcol u hW hP hcov' rfl (by rw [hty, htys]) (fLv_card T u)
  · have h0 : 0 < (wdTab (tupOf T u)).length := lt_of_le_of_lt (Nat.zero_le _) hj
    exact ⟨(wdTab (tupOf T u)).getD 0 (0, 0), by rw [hwd]; exact mem_of_getD h0,
      hfb _ hfbm T col hcol u W rfl rfl hW hP rfl⟩

end Tree

end SevenFifths
