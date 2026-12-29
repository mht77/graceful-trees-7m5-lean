import SFPlTwoFS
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
# `twoChk` from one small fact per certificate

The kernel recomputes `wdTab τ`, `wordC c` and `attP` at every use inside a check, and its memory
grows with the number of placements checked in one declaration. So each certificate is checked
on literal words and lengths in its own declaration (`tgOK_of`, `tdOK_of`), and `codeOK`, `esOK`
are assembled from `List.Forall` chains.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

theorem tgOK_of {τ : Tup} {w : List ℕ} {r : ℕ} {g : TwoG} {X Y : ℕ} {wl : List ℕ}
    (hk : decide (g.1 < (wdTab τ).length) = true) (hX : tgX τ r g = X) (hY : tgY τ r g = Y)
    (hw : attP w r = wl) (h1 : decide (1 ≤ Y) = true) (hj : g.2.1.all (fun j => decide (j < X)) = true)
    (hz : gzChk wl X Y (Y :: g.2.1.map (Y + ·)) g.2.2.1 g.2.2.2.1 g.2.2.2.2 = true) :
    tgOK τ w r g = true := by
  simp only [tgOK, hX, hY, hw, hk, h1, hj, hz, Bool.and_self]

theorem tdOK_of {τ : Tup} {w : List ℕ} {d : TwoD} {X Y : ℕ} {wl : List ℕ}
    (hk : decide (d.2.2.1 < (wdTab τ).length) = true)
    (hb : bdChk (attachW w (Elist.getD d.1 j2E).1) = true)
    (hw : attachW (attachW w (Elist.getD d.1 j2E).1) (Elist.getD d.2.1 j2E).1 = wl)
    (hX : ((wdTab τ).getD d.2.2.1 (0, 0)).1 + 1 + (Elist.getD d.1 j2E).2.2 +
      (Elist.getD d.2.1 j2E).2.2 = X)
    (hY : ((wdTab τ).getD d.2.2.1 (0, 0)).2 + (Elist.getD d.1 j2E).2.1 +
      (Elist.getD d.2.1 j2E).2.1 = Y)
    (hz : zcChk wl X Y d.2.2.2 = true) : tdOK τ w d = true := by
  simp only [tdOK, hk, hb, hw, hX, hY, hz, Bool.and_self]

theorem all_of_forall {α : Type} {f : α → Bool} : ∀ {l : List α}, List.Forall (fun a => f a = true) l →
    l.all f = true
  | [], _ => rfl
  | [a], h => by simpa using h
  | a :: b :: l, h => by
    have h' := (List.forall_cons _ _ _).1 h
    rw [List.all_cons, h'.1, Bool.true_and]
    exact all_of_forall h'.2

theorem codeOK_of {τ : Tup} {r : ℕ} {all : Bool} {ents : List (List (List ℕ) × ℕ)}
    {c : List (List ℕ)} {gs : List TwoG} {ds : List TwoD} (hb : bdChk (wordC c) = true)
    (hg : List.Forall (fun g => tgOK τ (wordC c) r g = true) gs)
    (hd : List.Forall (fun d => tdOK τ (wordC c) d = true) ds)
    (hp : ((List.range 26).all fun i => !(needJ all ents c (Elist.getD i j2E).2.1) ||
      (List.range 26).all fun k => pairOK r gs ds i k) = true) :
    codeOK τ r all ents c (gs, ds) = true := by
  simp only [codeOK, hb, all_of_forall hg, all_of_forall hd, hp, Bool.and_self]

theorem esOK_of {τ : Tup} {r : ℕ} {all : Bool} {ents : List (List (List ℕ) × ℕ)}
    {es : List (List (List ℕ) × List TwoG × List TwoD)}
    (h : List.Forall (fun p : List (List ℕ) × List TwoG × List TwoD =>
      codeOK τ r all ents p.1 p.2 = true) es) : esOK τ r all ents es = true :=
  all_of_forall h

end SevenFifths
