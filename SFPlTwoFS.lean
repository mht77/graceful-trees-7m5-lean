import SFPlTwoF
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
# `twoChk` in pieces, and the fallback predicate of the `R2` rows

`twoChk_of`: the code coverage (`twoCov`, keys only) and the per-code checks (`esOK`, which
splits over `++`). `fbOf G`: the fallbacks listed in groups `(τ, r, ents)`; `fbOf_sound` gives
`FbTwo` from one `twoChk` per group.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

def twoCov (τ : Tup) (all : Bool) (ents : List (List (List ℕ) × ℕ)) (ks : List (List (List ℕ))) :
    Bool :=
  !(τ == ⟨1, 3, 5, 0, 1, 0, 0⟩) && !(τ == ⟨0, 3, 6, 0, 1, 0, 0⟩) &&
    (codes τ).all fun c => !((List.range 8).any (needJ all ents c)) || ks.contains c

def esOK (τ : Tup) (r : ℕ) (all : Bool) (ents : List (List (List ℕ) × ℕ))
    (es : List (List (List ℕ) × List TwoG × List TwoD)) : Bool :=
  es.all fun p => codeOK τ r all ents p.1 p.2

theorem esOK_append {τ : Tup} {r : ℕ} {all : Bool} {ents : List (List (List ℕ) × ℕ)}
    {es es' : List (List (List ℕ) × List TwoG × List TwoD)} (h : esOK τ r all ents es = true)
    (h' : esOK τ r all ents es' = true) : esOK τ r all ents (es ++ es') = true := by
  simp only [esOK, List.all_append, Bool.and_eq_true] at *; exact ⟨h, h'⟩

theorem lookup_any {α β : Type} [BEq α] [LawfulBEq α] {P : α → β → Bool} :
    ∀ {es : List (α × β)} {c : α}, es.all (fun p => P p.1 p.2) = true →
      (es.map Prod.fst).contains c = true → (es.lookup c).any (P c) = true
  | [], _, _, h => by simp at h
  | (a, b) :: t, c, hall, hc => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    by_cases e : c = a
    · subst e; simp [List.lookup, hall.1]
    · have : (c == a) = false := by simpa using e
      simp only [List.lookup, this]
      simp only [List.map_cons, List.contains_cons, Bool.or_eq_true, beq_iff_eq, e,
        false_or] at hc
      exact lookup_any hall.2 hc

theorem twoChk_of {τ : Tup} {r : ℕ} {all : Bool} {ents : List (List (List ℕ) × ℕ)}
    {es : List (List (List ℕ) × List TwoG × List TwoD)}
    (h1 : twoCov τ all ents (es.map Prod.fst) = true) (h2 : esOK τ r all ents es = true) :
    twoChk τ r all ents es = true := by
  simp only [twoCov, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h1
  simp only [twoChk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
  refine ⟨h1.1, fun c hc => ?_⟩
  rcases h1.2 c hc with h | h
  · exact Or.inl h
  · exact Or.inr (lookup_any (P := codeOK τ r all ents) h2 h)

/-- Fallback groups `(τ, r, ents)`. -/
abbrev TwoFbG := List (Tup × ℕ × List (List (List ℕ) × ℕ))

def fbOf (G : TwoFbG) (τ : Tup) (c : List (List ℕ)) (r j : ℕ) : Prop :=
  (G.any fun g => g.1 == τ && g.2.1 == r && g.2.2.contains (c, j)) = true

theorem fbOf_sound.{w} {G : TwoFbG} (hG : ∀ g ∈ G, ∃ es, twoChk g.1 g.2.1 false g.2.2 es = true) :
    ∀ τ c r j, fbOf G τ c r j → FbTwo.{w} τ c r j := by
  intro τ c r j h V _ _ T col hcol u x y Ax Bx Ay By hτ hc hr hxy hx hy hEx hEy hP hj
  obtain ⟨g, hg, hm⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨⟨rfl, rfl⟩, hcj⟩ := hm
  obtain ⟨es, hes⟩ := hG g hg
  exact twoChk_sound T col hcol hes u x y Ax Bx Ay By hτ hr hxy hx hy hEx hEy hP
    (by simp only [needJ, Bool.false_or, hc, hj]; exact hcj)

end SevenFifths
