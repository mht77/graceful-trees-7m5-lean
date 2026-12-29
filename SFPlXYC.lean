import SFPlXYT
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
# Boolean forms of the `P_xyR` certificates (for `decide +kernel`)
-/

namespace SevenFifths

def shB (s : Sk) (t : ℕ) (tys : List (ℕ × ℕ)) (r : ℕ) : Bool :=
  s.tchk && s.r == r && s.t == t && s.tysE == tys

theorem shOK_of {s : Sk} {t r : ℕ} {tys : List (ℕ × ℕ)} (h : shB s t tys r = true) :
    ShOK s t tys r := by
  simp only [shB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h
  exact ⟨a, b, c, d⟩

def sk0B (s : Sk) (W H e t : ℕ) (tys : List (ℕ × ℕ)) (r : ℕ) : Bool :=
  s.chk [] W H 0 e && shB s t tys r

theorem cov0_of {s : Sk} {W H e t r : ℕ} {tys : List (ℕ × ℕ)} (h : sk0B s W H e t tys r = true) :
    Cov0R W H e t tys r := by
  simp only [sk0B, Bool.and_eq_true] at h
  exact ⟨s, s.facts h.1, shOK_of h.2⟩

def listB (L : List (Sk × List ℕ × ℕ)) (W H e t : ℕ) (tys : List (ℕ × ℕ)) (r : ℕ) : Bool :=
  L.all (fun x => x.1.chk x.2.1 W H x.2.2 e && shB x.1 t tys r) && covF L r

theorem covR_of_listB {L : List (Sk × List ℕ × ℕ)} {W H e t r : ℕ} {tys : List (ℕ × ℕ)}
    (h : listB L W H e t tys r = true) : CovR W H e t tys r := by
  simp only [listB, Bool.and_eq_true, List.all_eq_true] at h
  exact covR_of_list (fun x hx => ⟨x.1.facts (h.1 x hx).1, shOK_of (h.1 x hx).2⟩) h.2

def planB (P : Plan) (W H e t : ℕ) (tys : List (ℕ × ℕ)) : Bool :=
  P.fe.all (famB W H e t tys P.r1) && P.covB

theorem xyshape_of {fb : ℕ → Prop} {A B e t r0 : ℕ} {tys : List (ℕ × ℕ)} {Z : Rel} {P : Plan}
    (hr0 : 1 ≤ r0) (hZ : famB (A + 3 * r0 - 1) (B + 3 * r0 - 1) e t tys r0 (Z, .none, 0) = true)
    (hz : ∀ r, 2 ≤ r → r < r0 → Cov0R (A + 3 * r - 1) (B + 3 * r - 1) e t tys r ∨ fb r)
    (hP : planB P (A + 3 * P.r1) (B + 3 * P.r1 + 1) e t tys = true)
    (hs : ∀ r, 2 ≤ r → r < P.r1 → CovR (A + 3 * r) (B + 3 * r + 1) e t tys r) :
    XYShape fb A B e t tys := by
  simp only [planB, Bool.and_eq_true, List.all_eq_true] at hP
  intro r hr
  constructor
  · by_cases h : r < r0
    · exact hz r hr h
    · left
      have := zfam_cov (famOK_of hZ) (r - r0)
      rwa [show A + 3 * r0 - 1 + 3 * (r - r0) = A + 3 * r - 1 by omega,
        show B + 3 * r0 - 1 + 3 * (r - r0) = B + 3 * r - 1 by omega,
        show r0 + (r - r0) = r by omega] at this
  · by_cases h : r < P.r1
    · exact hs r hr h
    · have := plan_cov P (fun f hf => famOK_of (hP.1 f hf)) hP.2 (r - P.r1)
      rwa [show A + 3 * P.r1 + 3 * (r - P.r1) = A + 3 * r by omega,
        show B + 3 * P.r1 + 1 + 3 * (r - P.r1) = B + 3 * r + 1 by omega,
        show P.r1 + (r - P.r1) = r by omega] at this

theorem fconsXY {fb : XYFb} {a : Tup × List (ℕ × ℕ)} {l : List (Tup × List (ℕ × ℕ))}
    (h : XYRow fb a) (hl : List.Forall (XYRow fb) l) : List.Forall (XYRow fb) (a :: l) :=
  (List.forall_cons _ _ _).2 ⟨h, hl⟩

theorem codes_mem {τ : Tup} {L : List (List (List ℕ))} (h : codes τ = L) {Q : List (List ℕ) → Prop}
    (hL : List.Forall Q L) : ∀ c ∈ codes τ, Q c := by
  rw [h]; exact List.forall_iff_forall_mem.1 hL

theorem fcons {α : Type*} {p : α → Prop} {a : α} {l : List α} (h : p a) (hl : List.Forall p l) :
    List.Forall p (a :: l) := (List.forall_cons _ _ _).2 ⟨h, hl⟩

theorem fnil {α : Type*} {p : α → Prop} : List.Forall p [] := trivial

end SevenFifths
