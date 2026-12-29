import SFPlTwoS6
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
# Fixed `r`: gap families at `d = 0` with per-`q` exceptions

`mixB`: every `q ≤ H + j` is served by a fitting family (at its own `r₁ = r`, `d = 0`) or by
the indexed member of a checked list of gap skeletons. `mix_cov2`: `Cov2S` at `r`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

def mixB (fe : List Fam2) (L : List (S2 × List ℕ × ℕ)) (H j : ℕ) (ix : List ℕ) : Bool :=
  decide (0 < fe.length) && L.all (fun x => decide (x.1.s.NN ≤ H)) &&
    (List.range (H + j + 1)).all fun q => fe.any (fun f => fitB f j (H + j - q)) ||
      (decide (ix.getD q 0 < L.length) &&
        (memAt2 L ix q).1.okZ (memAt2 L ix q).2.1 (memAt2 L ix q).2.2 q H &&
        (memAt2 L ix q).1.okZ (memAt2 L ix q).2.1 (memAt2 L ix q).2.2 q (H + j) &&
        decide ((memAt2 L ix q).1.costZ (memAt2 L ix q).2.1 q H +
          (memAt2 L ix q).1.costZ (memAt2 L ix q).2.1 q (H + j) ≤ (memAt2 L ix q).2.2))

theorem fit_zero {W H e t r1 j : ℕ} {tys : List (ℕ × ℕ)} {f : Fam2}
    (hf : famB2 W H e t tys r1 f = true) : fitB f j 0 = true := by
  obtain ⟨R, Gh, sl⟩ := f
  simp only [famB2, Bool.and_eq_true] at hf
  have h := R.hy_of_chk hf.1.1.1.1.1.1.1.1.1
  have := h.top; have := h.r1p
  have hN : 0 < R.NN := by omega
  have ok0 : okV (R, Gh, sl) 0 = true := by simp [okV, hN]
  simp only [fitB, ok0, Bool.true_and, Nat.zero_sub, Bool.or_true, Bool.and_true,
    decide_eq_true_eq]
  have : cV (R, Gh, sl) 0 = 0 := by simp only [cV]; rw [if_neg (fun h => absurd h.1 (by omega))]
  split_ifs <;> omega

theorem mix_cov2 {W H e t j r1 : ℕ} {tys : List (ℕ × ℕ)} {fe : List Fam2}
    {L : List (S2 × List ℕ × ℕ)} {ix : List ℕ}
    (hok : ∀ f ∈ fe, famB2 W H e t tys r1 f = true)
    (hL : L.all (fun x => x.1.chk x.2.1 W H x.2.2 e && sh2B x.1 t tys r1) = true)
    (hc : mixB fe L H j ix = true) : Cov2S W H j e t tys r1 := by
  simp only [mixB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range,
    Bool.or_eq_true, List.any_eq_true] at hc
  obtain ⟨⟨hpos, hN⟩, hq⟩ := hc
  intro q
  have m0 := fun f (hf : f ∈ fe) q (h : fitB f j (H + 3 * 0 + j - q - 0) = true) =>
    mem_at (j := j) (hok f hf) 0 q h
  simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero] at m0
  by_cases hQ : q < H + j + 1
  · rcases hq q hQ with ⟨f, hf, hfit⟩ | ⟨⟨⟨hi, h1⟩, h2⟩, h3⟩
    · exact m0 f hf q hfit
    · have hx : memAt2 L ix q ∈ L := by unfold memAt2; exact Arm.getD_mem' hi
      obtain ⟨hc1, hc2⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 hL _ hx)
      simp only [sh2B, Bool.and_eq_true, beq_iff_eq] at hc2
      have hF := (memAt2 L ix q).1.facts hc1
      exact ⟨_, _, _, hF, (memAt2 L ix q).1.gd_of_okZ hF (hN _ hx) h1,
        (memAt2 L ix q).1.gd_of_okZ hF (by have := hN _ hx; omega) h2,
        (card_pair_filter _ _ _).trans (by simpa only [S2.costZ] using h3),
        hc2.1.1.1, hc2.1.1.2, hc2.1.2, hc2.2⟩
  · obtain ⟨f, hf⟩ : ∃ f, f ∈ fe := ⟨fe.getD 0 (⟨0, 0, 0, 0, 0, 0, 0, [], [], []⟩, [], 0), Arm.getD_mem' hpos⟩
    exact m0 f hf q (by rw [show H + j - q = 0 by omega]; exact fit_zero (hok f hf))

end SevenFifths
