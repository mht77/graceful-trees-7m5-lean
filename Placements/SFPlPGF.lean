import SFPlPG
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

/-! Fallback rows with many codes through the segmented pipeline `PG` (markers and Y at `d = 6`). -/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

def fbChkY (ab : ℕ × ℕ) (es : List (List (List ℕ) × ℕ)) (c : List (List ℕ)) (x : List ZC) : Bool :=
  es.zipIdx.all fun p => !(supC c == p.1.1) || (bdChk (wordC c) &&
    zcChk (attP (wordC c) p.1.2) (ab.1 + 3 * p.1.2 - 1) (ab.2 + 3 * p.1.2 - 2) (x.getD p.2 (.lift [])))

theorem fbPY_sound.{w} {τ : Tup} {ab : ℕ × ℕ} {es : List (List (List ℕ) × ℕ)}
    (h : PG.RowOK (fbChkY ab es) τ) : ∀ e ∈ es, FbY.{w} ((τ, e.1, e.2), ab) := by
  intro e he V _ _ T col hcol u htup hsup hr hP
  have hc : codeOf T u ∈ codes τ := by
    have := (shortT_code T u).1; rw [htup] at this; exact this
  obtain ⟨x, hx⟩ := h _ hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hm : (es[i], i) ∈ es.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hi]
  have h1 := List.all_eq_true.1 hx _ hm
  simp only [hsup, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
  obtain ⟨hb, hz⟩ := h1
  have hs := shape_attPP T (subset_refl _) hP hb
  rw [hr] at hs
  exact zero_of_zc (piece_isPiece T col hcol u (subset_refl _)) hs hz

def fbChkM (ab : ℕ × ℕ) (es : List (List (List ℕ) × ℕ)) (c : List (List ℕ))
    (x : List (List (List ℕ × ℕ) × ℕ)) : Bool :=
  es.zipIdx.all fun p => !(supC c == p.1.1) || (bdChk (wordC c) &&
    mkChk (attP (wordC c) p.1.2) (ab.1 + 3 * p.1.2 - 1) (ab.2 + 3 * p.1.2 - 1)
      (x.getD p.2 ([], 0)).1 (x.getD p.2 ([], 0)).2)

theorem fbPM_sound.{w} {τ : Tup} {ab : ℕ × ℕ} {es : List (List (List ℕ) × ℕ)}
    (h : PG.RowOK (fbChkM ab es) τ) (hab : (wdTab τ).getD 0 (0, 0) = ab) :
    ∀ e ∈ es, FbMK.{w} (τ, e.1, e.2) := by
  intro e he V _ _ T col hcol u W htup hsup hW hP hr
  have hc : codeOf T u ∈ codes τ := by
    have := (shortT_code T u).1; rw [htup] at this; exact this
  obtain ⟨x, hx⟩ := h _ hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hm : (es[i], i) ∈ es.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hi]
  have h1 := List.all_eq_true.1 hx _ hm
  simp only [hsup, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
  obtain ⟨hb, hz⟩ := h1
  have hs := shape_attPP T hW hP hb
  rw [hr] at hs
  simp only [hab]
  exact marker_of_chk (piece_isPiece T col hcol u hW) hs hz

end SevenFifths
