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
# Assembly of `P_two`

`R2` with at most one `P` member besides the two units: the rows (`two01_of`); `F2`: one
`twoChk` per tuple (`r = 0`, every pair); `J2`: the tuple `(0, …, 0)` by `j2_pair`; `R` with at
least two `P` members: the hypothesis `HR2` (the statement of `P_two_R2`).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

def tupZ : Tup := ⟨0, 0, 0, 0, 0, 0, 0⟩

theorem tab_J2 : tab.all (fun e => !(e.c == .J2) || e.τ == tupZ) = true := by decide +kernel

theorem J2_tup {τ : Tup} (h : clsOf τ = some .J2) : τ = tupZ := by
  obtain ⟨e, he, rfl, hce, -⟩ := ent_of h
  have := List.all_eq_true.1 tab_J2 e he
  simp only [hce, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at this
  exact this

theorem codes_Z : (codes tupZ).all (fun c => wordC c == []) = true := by decide +kernel

theorem wdTab_Z : wdTab tupZ = [(1, 0)] := by decide +kernel

theorem elist_bd : Elist.all (fun e => bdChk (attachW [] e.1)) = true := by decide +kernel

section Tree

universe uu

variable {V : Type uu} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem two_J2 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hc : clsOf (tupOf T u) = some .J2) (x y : V) (Ax Bx Ay By : ℕ) (hxy : x ≠ y)
    (hx : x ∈ memb T u) (hy : y ∈ memb T u) (hEx : IsE T x Ax Bx) (hEy : IsE T y Ay By)
    (hm : memb T u = {x, y}) :
    ∃ ab ∈ wdT T u, Concl.Y.Holds T.par col (piece T u (memb T u)) u
      (ab.1 + 1 + Bx + By + 3 * (#(memb T u) - 2)) (ab.2 + 1 + Ax + Ay + 3 * (#(memb T u) - 2)) := by
  have hτ := J2_tup hc
  have hwd : wdT T u = [(1, 0)] := by
    unfold wdT; rw [hτ, wd_tab (by decide) (by decide), wdTab_Z]
  have hw : wordC (codeOf T u) = [] := by
    have hcm := (shortT_code T u).1
    rw [hτ] at hcm
    simpa using List.all_eq_true.1 codes_Z _ hcm
  have h2 : #(memb T u) = 2 := by rw [hm, card_pair hxy]
  obtain ⟨ex, hex, hsx, rfl, rfl⟩ := hEx
  obtain ⟨ey, hey, hsy, rfl, rfl⟩ := hEy
  have hb0 : bdChk (wordC (codeOf T u)) = true := by rw [hw]; decide
  refine ⟨(1, 0), by rw [hwd]; simp, ?_⟩
  show Zero T.par col (piece T u (memb T u)) u _ _
  rw [h2]
  rcases j2_pair hex hey with ⟨z, hz⟩ | ⟨z, hz⟩
  · rw [← hw] at hz
    have := two_direct T col hcol u hxy hx hy hm hsx hsy hb0
      (by rw [hw]; exact List.all_eq_true.1 elist_bd _ hex) hz
    rw [show (1, 0).1 + 1 + ex.2.2 + ey.2.2 + 3 * (2 - 2) = 2 + ex.2.2 + ey.2.2 by simp,
      show (1, 0).2 + 1 + ex.2.1 + ey.2.1 + 3 * (2 - 2) - 1 = ex.2.1 + ey.2.1 by simp; omega]
    exact this
  · rw [← hw] at hz
    have hm' : memb T u = {y, x} := by rw [hm, pair_comm]
    have := two_direct T col hcol u (Ne.symm hxy) hy hx hm' hsy hsx hb0
      (by rw [hw]; exact List.all_eq_true.1 elist_bd _ hey) hz
    rw [show (1, 0).1 + 1 + ex.2.2 + ey.2.2 + 3 * (2 - 2) = 2 + ey.2.2 + ex.2.2 by simp; try omega,
      show (1, 0).2 + 1 + ex.2.1 + ey.2.1 + 3 * (2 - 2) - 1 = ey.2.1 + ex.2.1 by simp; try omega]
    exact this

/-- **`P_two`** from the `R2` rows at `r ≤ 1`, the `F2` checks and `P_two_R2`. -/
theorem P_two_proof_of (fb : Tup → List (List ℕ) → ℕ → ℕ → Prop)
    (hall : ∀ row ∈ r2lit, TwoRow fb row) (hfb : ∀ τ c r j, fb τ c r j → FbTwo.{uu} τ c r j)
    (hF2 : ∀ τ, clsOf τ = some .F2 → ∃ es, twoChk τ 0 true [] es = true)
    (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {c : GD}
    (hc : clsOf (tupOf T u) = some c)
    (HR2 : c.d = 2 → (c.g = .R ∨ c.g = .F ∨ c.g = .J) → c.g = .R → 4 ≤ #(memb T u) →
      ∀ x y (Ax Bx Ay By : ℕ), x ≠ y → x ∈ memb T u → y ∈ memb T u → IsE T x Ax Bx →
      IsE T y Ay By → (∀ z ∈ memb T u, z ≠ x → z ≠ y → isP T z) →
      (c.g ≠ .R → memb T u = {x, y}) →
      ∃ ab ∈ wdT T u, Concl.Y.Holds T.par col (piece T u (memb T u)) u
        (ab.1 + 1 + Bx + By + 3 * (#(memb T u) - 2))
        (ab.2 + 1 + Ax + Ay + 3 * (#(memb T u) - 2))) :
    c.d = 2 → (c.g = .R ∨ c.g = .F ∨ c.g = .J) →
    ∀ x y (Ax Bx Ay By : ℕ), x ≠ y → x ∈ memb T u → y ∈ memb T u → IsE T x Ax Bx →
    IsE T y Ay By → (∀ z ∈ memb T u, z ≠ x → z ≠ y → isP T z) →
    (c.g ≠ .R → memb T u = {x, y}) →
    ∃ ab ∈ wdT T u, Concl.Y.Holds T.par col (piece T u (memb T u)) u
      (ab.1 + 1 + Bx + By + 3 * (#(memb T u) - 2))
      (ab.2 + 1 + Ax + Ay + 3 * (#(memb T u) - 2)) := by
  intro hd hg
  by_cases hbig : c.g = .R ∧ 4 ≤ #(memb T u)
  · exact HR2 hd hg hbig.1 hbig.2
  have hcls : c = .R2 ∨ c = .F2 ∨ c = .J2 := by
    rcases hg with h | h | h <;> cases c <;> simp_all [GD.g, GD.d]
  rcases hcls with rfl | rfl | rfl
  · refine P_two_of T col hcol u (c := .R2) (fun x y Ax Bx Ay By hxy hx hy hEx hEy hP _ => ?_) hd hg
    exact two01_of T col fb hall hfb hcol u hc x y Ax Bx Ay By hxy hx hy hEx hEy hP
      (by simp [GD.g] at hbig; omega)
  · refine P_two_of T col hcol u (c := .F2) (fun x y Ax Bx Ay By hxy hx hy hEx hEy hP hJ => ?_) hd hg
    have hm := hJ (by decide)
    obtain ⟨es, hes⟩ := hF2 _ hc
    exact twoChk_sound T col hcol hes u x y Ax Bx Ay By rfl (by rw [hm, card_pair hxy])
      hxy hx hy hEx hEy hP (by simp [needJ])
  · intro x y Ax Bx Ay By hxy hx hy hEx hEy _ hJ
    exact two_J2 T col hcol u hc x y Ax Bx Ay By hxy hx hy hEx hEy (hJ (by decide))

end Tree

end SevenFifths
