import SFPlTwoS4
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
# The switch pattern of a gap member

`split_at`: a strictly increasing sequence splits at the first index reaching `v`. `pat_exists`
(pure arithmetic): with depth-one sums `c + i + gap + flip` below `T` and top sums
`T + 3i + gap + {0, 1}`, for `v1 ≤ v2`, `v1 < T`, `c + r + 3 ≤ T` there are switches avoiding both
values (`v2 ≥ T`: the gaps from the position of `v2` among the tops, the flip skips `v1`;
`v2 < T`: the flip skips `v1`, one gap skips `v2`).
-/

namespace SevenFifths

open Rel

theorem split_at (S : ℕ → ℕ) (hS : ∀ i i', i < i' → S i < S i') (v : ℕ) :
    ∀ r, ∃ k ≤ r, (∀ i < k, S i < v) ∧ ∀ i, k ≤ i → i < r → v ≤ S i
  | 0 => ⟨0, le_refl _, fun i hi => absurd hi (by omega), fun i _ hi => absurd hi (by omega)⟩
  | r + 1 => by
    obtain ⟨k, hk, h1, h2⟩ := split_at S hS v r
    by_cases hkr : k < r
    · refine ⟨k, by omega, h1, fun i hki hi => ?_⟩
      by_cases hir : i < r
      · exact h2 i hki hir
      · have := h2 k le_rfl hkr; have := hS k i (by omega); omega
    · by_cases hv : S r < v
      · refine ⟨r + 1, le_rfl, fun i hi => ?_, fun i hi hi' => absurd hi' (by omega)⟩
        by_cases hir : i < r
        · exact h1 i (by omega)
        · rw [show i = r by omega]; exact hv
      · refine ⟨r, by omega, fun i hi => h1 i (by omega), fun i hi hi' => ?_⟩
        rw [show i = r by omega]; omega

theorem ee_split {S : ℕ → ℕ} {v r k : ℕ} (h1 : ∀ i < k, S i < v)
    (h2 : ∀ i, k ≤ i → i < r → v ≤ S i) :
    ∀ i < r, S i + ee k i ≠ v ∧ (k ≤ i → v < S i + ee k i) ∧ (i < k → S i + ee k i < v) := by
  intro i hi
  unfold ee
  by_cases hki : k ≤ i
  · rw [if_pos hki]; have := h2 i hki hi; omega
  · rw [if_neg hki]; have := h1 i (by omega); omega

/-- **Pattern lemma.** -/
theorem pat_exists {r c T v1 v2 : ℕ} (h12 : v1 ≤ v2) (h1T : v1 < T) (hroom : c + r + 3 ≤ T) :
    ∃ k0 k1 k2, ∀ i < r,
      c + i + gg k1 k2 i + ee k0 i ≠ v1 ∧ c + i + gg k1 k2 i + ee k0 i ≠ v2 ∧
      T + 3 * i + gg k1 k2 i ≠ v1 ∧ T + 3 * i + gg k1 k2 i + 1 ≠ v1 ∧
      T + 3 * i + gg k1 k2 i ≠ v2 ∧ T + 3 * i + gg k1 k2 i + 1 ≠ v2 := by
  by_cases hA : T ≤ v2
  · -- gaps from the top position of `v2`
    obtain ⟨k1, k2, hg⟩ : ∃ k1 k2, ∀ i < r, T + 3 * i + gg k1 k2 i ≠ v2 ∧
        T + 3 * i + gg k1 k2 i + 1 ≠ v2 := by
      by_cases h0 : (v2 - T) % 3 = 0
      · refine ⟨(v2 - T) / 3, r, fun i hi => ?_⟩
        unfold gg; split_ifs <;> omega
      · by_cases h1 : (v2 - T) % 3 = 1
        · refine ⟨(v2 - T) / 3, (v2 - T) / 3, fun i hi => ?_⟩
          unfold gg; split_ifs <;> omega
        · refine ⟨r, r, fun i hi => ?_⟩
          unfold gg; split_ifs <;> omega
    have hS : ∀ i i', i < i' → c + i + gg k1 k2 i < c + i' + gg k1 k2 i' := fun i i' h => by
      have := gg_mono (k1 := k1) (k2 := k2) h.le; omega
    obtain ⟨k0, -, s1, s2⟩ := split_at (fun i => c + i + gg k1 k2 i) hS v1 r
    refine ⟨k0, k1, k2, fun i hi => ?_⟩
    have e := ee_split s1 s2 i hi
    have := gg_le (k1 := k1) (k2 := k2) i; have := ee_le (k0 := k0) i
    exact ⟨e.1, by omega, by omega, by omega, (hg i hi).1, (hg i hi).2⟩
  · have hS0 : ∀ i i', i < i' → c + i < c + i' := fun i i' h => by omega
    obtain ⟨k0, -, s1, s2⟩ := split_at (fun i => c + i) hS0 v1 r
    have hS1 : ∀ i i', i < i' → c + i + ee k0 i < c + i' + ee k0 i' := fun i i' h => by
      have := ee_mono (k0 := k0) h.le; omega
    obtain ⟨k1, -, t1, t2⟩ := split_at (fun i => c + i + ee k0 i) hS1 v2 r
    refine ⟨k0, k1, r, fun i hi => ?_⟩
    have e0 := ee_split s1 s2 i hi
    have e1 := ee_split t1 t2 i hi
    have hgg : gg k1 r i = ee k1 i := by unfold gg ee; split_ifs <;> omega
    rw [hgg]
    have := ee_le (k0 := k1) i; have := ee_le (k0 := k0) i
    refine ⟨?_, by omega, by omega, by omega, by omega, by omega⟩
    by_cases hki : k1 ≤ i
    · have := e1.2.1 hki; omega
    · unfold ee at e1 ⊢; rw [if_neg hki] at e1 ⊢; simp only [Nat.add_zero] at e1 ⊢; exact e0.1

end SevenFifths
