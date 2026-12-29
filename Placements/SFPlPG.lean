import SFPlYC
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
# Per-code Boolean shape certificates for the segmented pipeline `PG` (rows with many shapes)

`zChk`: Y on `P^r` at `d = 6` (one zero family + small `r`); `mChk`: markers (plan + small `r`).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- Zero-family certificate of one shape: width index, `r0`, family, skeletons for `2 ≤ r < r0`
(`none` = listed fallback). -/
abbrev ZCert := ℕ × ℕ × Rel × List (Option Sk)

def zSmall (fb : YFb) (τ : Tup) (c : List (List ℕ)) (ab : ℕ × ℕ) (tys : List (ℕ × ℕ))
    (sm : List (Option Sk)) (r : ℕ) : Bool :=
  match sm.getD (r - 2) none with
  | some s => sk0B s (ab.1 - 1 + 3 * r) (ab.2 - 1 + 3 * r - 1) τ.e τ.t tys r
  | none => decide (((τ, c, r), ab) ∈ fb)

def zChk (fb : YFb) (τ : Tup) (ws : List (ℕ × ℕ)) (c : List (List ℕ)) (x : ZCert) : Bool :=
  decide (x.1 < ws.length) && decide (1 ≤ (ws.getD x.1 (0, 0)).1) &&
    decide (1 ≤ (ws.getD x.1 (0, 0)).2) && decide (1 ≤ x.2.1) &&
    x.2.2.1.s0.tysE.isPerm (tysC c) &&
    famB ((ws.getD x.1 (0, 0)).1 - 1 + 3 * x.2.1) ((ws.getD x.1 (0, 0)).2 - 1 + 3 * x.2.1 - 1) τ.e τ.t
      x.2.2.1.s0.tysE x.2.1 (x.2.2.1, .none, 0) &&
    (List.range' 2 (x.2.1 - 2)).all (zSmall fb τ c (ws.getD x.1 (0, 0)) x.2.2.1.s0.tysE x.2.2.2)

theorem yrow_of_pg {fb : YFb} {τ : Tup} {ws : List (ℕ × ℕ)} (h : PG.RowOK (zChk fb τ ws) τ.ze) :
    YRow fb (τ, ws) := by
  intro c hc
  obtain ⟨⟨j, r0, Z, sm⟩, hx⟩ := h c hc
  simp only [zChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1] at hx
  obtain ⟨⟨⟨⟨⟨⟨hj, hA⟩, hB⟩, hr0⟩, hp⟩, hZ⟩, hs⟩ := hx
  refine ⟨j, hj, hA, hB, Z.s0.tysE, Multiset.coe_eq_coe.2 (List.isPerm_iff.1 hp),
    zshape_of hr0 hZ fun r h1 h2 => ?_⟩
  have := hs r ⟨h1, by omega⟩
  unfold zSmall at this
  split at this
  · exact Or.inl (cov0_of this)
  · exact Or.inr (by simpa using this)

/-- Marker certificate of one shape: width index, plan, lists for `1 ≤ r < r1` (`none` =
fallback). -/
abbrev MCert := ℕ × Plan × List (Option (List (Sk × List ℕ × ℕ)))

def mTys (P : Plan) : List (ℕ × ℕ) := (P.fe.getD 0 dfe).1.s0.tysE

def mSmall (fb : KPFb) (τ : Tup) (c : List (List ℕ)) (ab : ℕ × ℕ) (tys : List (ℕ × ℕ))
    (sm : List (Option (List (Sk × List ℕ × ℕ)))) (r : ℕ) : Bool :=
  match sm.getD (r - 1) none with
  | some L => listYB L (ab.1 - 1 + 3 * r + 1) (ab.2 + 3 * r - 1) τ.e τ.t tys r
  | none => decide ((τ, c, r) ∈ fb)

def mChk (fb : KPFb) (τ : Tup) (ws : List (ℕ × ℕ)) (c : List (List ℕ)) (x : MCert) : Bool :=
  decide (x.1 < ws.length) && decide (1 ≤ (ws.getD x.1 (0, 0)).1) && decide (1 ≤ x.2.1.r1) &&
    (mTys x.2.1).isPerm (tysC c) &&
    planYB x.2.1 ((ws.getD x.1 (0, 0)).1 - 1 + 3 * x.2.1.r1 + 1)
      ((ws.getD x.1 (0, 0)).2 + 3 * x.2.1.r1 - 1) τ.e τ.t (mTys x.2.1) &&
    (List.range' 1 (x.2.1.r1 - 1)).all (mSmall fb τ c (ws.getD x.1 (0, 0)) (mTys x.2.1) x.2.2)

theorem mrow_of_pg {fb : KPFb} {τ : Tup} {ws : List (ℕ × ℕ)} (h : PG.RowOK (mChk fb τ ws) τ.ze) :
    MKRow fb (τ, ws) := by
  intro c hc
  obtain ⟨⟨j, P, sm⟩, hx⟩ := h c hc
  simp only [mChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1] at hx
  obtain ⟨⟨⟨⟨⟨hj, hA⟩, hr1⟩, hp⟩, hP⟩, hs⟩ := hx
  refine ⟨j, hj, hA, mTys P, Multiset.coe_eq_coe.2 (List.isPerm_iff.1 hp),
    kpshape_of hr1 hP fun r h1 h2 => ?_⟩
  have := hs r ⟨h1, by omega⟩
  unfold mSmall at this
  split at this
  · exact Or.inl (covRY_of_listB this)
  · exact Or.inr (by simpa using this)

end SevenFifths
