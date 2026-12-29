import SFPlTwoR
import SFPlXYC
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
# Boolean lists for `Cov2` at a fixed number of arms

A list of skeletons with guard lists and slacks, and an index per `q ≤ H + j`: the indexed member
tolerates both guards `H`, `H + j` at `q` (each below `NN + q` or `genB` at `z - q`) and the
guards it does not hold in `G0` fit its slack. Beyond `H + j` the head serves (both guards low).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace Sk

variable (s : Sk)

/-- One guard at `q`: below the root block plus `q`, or tolerated at `z - q`. -/
def okZ (G0 : List ℕ) (sl q z : ℕ) : Bool := decide (z < s.NN + q) || s.genB G0 sl (z - q)

/-- Whether a guard costs slack at `q`. -/
def costZ (G0 : List ℕ) (q z : ℕ) : ℕ :=
  if s.NN + q ≤ z ∧ z - q ∉ G0 ∧ z < s.a + s.b + q then 1 else 0

theorem gd_of_okZ {G0 : List ℕ} {W H sl e q z : ℕ} (hF : s.F G0 W H sl e) (hz : s.NN ≤ z)
    (h : s.okZ G0 sl q z = true) : s.Gd G0 sl q z := by
  simp only [okZ, Bool.or_eq_true, decide_eq_true_eq] at h
  refine s.gd_hi hF hz ?_
  rcases h with h | h
  · exact Or.inl h
  · rcases s.gen_of h with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

end Sk

theorem card_pair_filter (p : ℕ → Prop) [DecidablePred p] (x y : ℕ) :
    #(({x, y} : Finset ℕ).filter p) ≤ (if p x then 1 else 0) + (if p y then 1 else 0) := by
  rw [filter_insert]
  split_ifs with h1 h2 h2
  · exact (card_insert_le _ _).trans (by rw [filter_singleton, if_pos h2, card_singleton])
  · exact (card_insert_le _ _).trans (by rw [filter_singleton, if_neg h2, card_empty])
  · rw [filter_singleton, if_pos h2, card_singleton]
  · rw [filter_singleton, if_neg h2, card_empty]

/-- The member used at `q`. -/
def memAt (L : List (Sk × List ℕ × ℕ)) (ix : List ℕ) (q : ℕ) : Sk × List ℕ × ℕ :=
  L.getD (ix.getD q 0) (⟨0, 0, 0, [], [], [], []⟩, [], 0)

/-- Light check of a list for `Cov2`. -/
def cov2B (L : List (Sk × List ℕ × ℕ)) (H j : ℕ) (ix : List ℕ) : Bool :=
  decide (0 < L.length) && L.all (fun x => decide (x.1.NN ≤ H)) &&
    (List.range (H + j + 1)).all fun q =>
      decide (ix.getD q 0 < L.length) &&
      (memAt L ix q).1.okZ (memAt L ix q).2.1 (memAt L ix q).2.2 q H &&
      (memAt L ix q).1.okZ (memAt L ix q).2.1 (memAt L ix q).2.2 q (H + j) &&
      decide ((memAt L ix q).1.costZ (memAt L ix q).2.1 q H +
        (memAt L ix q).1.costZ (memAt L ix q).2.1 q (H + j) ≤ (memAt L ix q).2.2)

theorem cov2_of_list {W H j e t r : ℕ} {tys : List (ℕ × ℕ)} {L : List (Sk × List ℕ × ℕ)}
    {ix : List ℕ} (hL : ∀ x ∈ L, x.1.F x.2.1 W H x.2.2 e ∧ ShOK x.1 t tys r)
    (hc : cov2B L H j ix = true) : Cov2 W H j e t tys r := by
  simp only [cov2B, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at hc
  obtain ⟨⟨hpos, hN⟩, hq⟩ := hc
  intro q
  have pick : ∀ x ∈ L, (∀ z ∈ ({H, H + j} : Finset ℕ), x.1.Gd x.2.1 x.2.2 q z) →
      #(({H, H + j} : Finset ℕ).filter fun z => x.1.NN + q ≤ z ∧ z - q ∉ x.2.1 ∧
        z < x.1.a + x.1.b + q) ≤ x.2.2 →
      ∃ (s : Sk) (G0 : List ℕ) (sl : ℕ), s.F G0 W H sl e ∧ s.Gd G0 sl q H ∧
        s.Gd G0 sl q (H + j) ∧
        #(({H, H + j} : Finset ℕ).filter fun z => s.NN + q ≤ z ∧ z - q ∉ G0 ∧
          z < s.a + s.b + q) ≤ sl ∧ ShOK s t tys r := fun x hx hg hc =>
    ⟨x.1, x.2.1, x.2.2, (hL x hx).1, hg H (by simp), hg (H + j) (by simp), hc, (hL x hx).2⟩
  by_cases hQ : q < H + j + 1
  · obtain ⟨⟨⟨hi, h1⟩, h2⟩, h3⟩ := hq q hQ
    have hx : memAt L ix q ∈ L := by unfold memAt; exact Arm.getD_mem' hi
    have hNx := hN _ hx
    refine pick _ hx (fun z hz => ?_) ((card_pair_filter _ _ _).trans ?_)
    · rcases mem_insert.1 hz with rfl | hz
      · exact (memAt L ix q).1.gd_of_okZ (hL _ hx).1 hNx h1
      · rw [mem_singleton] at hz; subst hz
        exact (memAt L ix q).1.gd_of_okZ (hL _ hx).1 (by omega) h2
    · simpa only [Sk.costZ] using h3
  · have hx : L.getD 0 (⟨0, 0, 0, [], [], [], []⟩, [], 0) ∈ L := Arm.getD_mem' hpos
    have hNx := hN _ hx
    refine pick _ hx (fun z hz => ?_) ((card_pair_filter _ _ _).trans ?_)
    · have hzle : H ≤ z ∧ z ≤ H + j := by
        rcases mem_insert.1 hz with rfl | hz
        · omega
        · rw [mem_singleton] at hz; omega
      exact Sk.gd_hi _ (hL _ hx).1 (by omega) (Or.inl (by omega))
    · rw [if_neg (fun h => by have := h.1; omega), if_neg (fun h => by have := h.1; omega)]
      exact Nat.zero_le _

/-- The full Boolean certificate of one fixed-`r` list. -/
def list2B (L : List (Sk × List ℕ × ℕ)) (W H j e t : ℕ) (tys : List (ℕ × ℕ)) (r : ℕ)
    (ix : List ℕ) : Bool :=
  L.all (fun x => x.1.chk x.2.1 W H x.2.2 e && shB x.1 t tys r) && cov2B L H j ix

theorem cov2_of_list2B {L : List (Sk × List ℕ × ℕ)} {W H j e t r : ℕ} {tys : List (ℕ × ℕ)}
    {ix : List ℕ} (h : list2B L W H j e t tys r ix = true) : Cov2 W H j e t tys r := by
  simp only [list2B, Bool.and_eq_true, List.all_eq_true] at h
  exact cov2_of_list (fun x hx => ⟨x.1.facts (h.1 x hx).1, shOK_of (h.1 x hx).2⟩) h.2

end SevenFifths
