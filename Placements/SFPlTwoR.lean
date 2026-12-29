import SFPlTwoG
import SFPlTwoU
import SFPlArm2
import SFPlXYFbC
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
# `P_two` reduced to the prefix with two excluded sums

`Pre2 W X Y j`: the piece of the `P` members `W` at lengths `(X, Y)` for every `q`, avoiding the
sums `Y` and `Y + j`. `two_of_pre`: with the two units of `E` glued after it (`two_last`, `unitE`)
this gives zero guards. `P_two_of`: `P_two` from `Pre2` for one of the two orders, or directly.
Sources of `Pre2`: skeleton coverage `Cov2` (`armFit2`) and per-word certificates `gzChk`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-- The prefix with the two excluded sums `Y`, `Y + j`. -/
def Pre2 (u : V) (W : Finset V) (X Y j : ℕ) : Prop :=
  ∀ q, ∃ p, FitQ T.par col (piece T u W) u q {Y, Y + j} X Y p

theorem elist_A : ∀ e ∈ Elist, 2 ≤ e.2.1 := by decide

theorem IsE.two_le {u : V} {A B : ℕ} (h : IsE T u A B) : 2 ≤ A := by
  obtain ⟨e, he, -, rfl, -⟩ := h; exact elist_A e he

theorem two_of_pre (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {W : Finset V}
    (hW : W ⊆ memb T u) {x y : V} (hx : x ∈ memb T u) (hy : y ∈ memb T u) (hxW : x ∉ W)
    (hyW : y ∉ W) (hxy : x ≠ y) {X Y Ax Bx Ay By : ℕ} (hEx : IsE T x Ax Bx) (hEy : IsE T y Ay By)
    (hY : 1 ≤ Y) (hAX : Ax < X) (hX : 2 ≤ X) (h : Pre2 T col u W X Y Ax) :
    Zero T.par col (piece T u (insert y (insert x W))) u (X + Bx + By) (Y + Ax + Ay) := by
  have := two_last T col hcol u hW hx hy hxW hyW hxy (X0 := X - 2) (Y0 := Y - 1) (A1 := Ax)
    (B1 := Bx) (A2 := Ay) (B2 := By) (fun q => by
      obtain ⟨p, hp⟩ := h q
      refine ⟨p, ?_, fun v hv hvu => ?_⟩
      · rw [show X - 2 + 2 = X by omega, show Y - 1 + 1 = Y by omega]
        exact hp.guard fun v _ _ => by simp
      · have := hp.avoid v hv hvu
        simp only [mem_insert, mem_singleton, not_or] at this
        exact ⟨by omega, by omega⟩)
    (unitE hcol hEx) (unitE hcol hEy) (by have := hEx.two_le; omega)
    (by have := hEy.two_le; omega) (by omega)
  rwa [show X - 2 + 2 + Bx + By = X + Bx + By by omega,
    show Y - 1 + 1 + Ax + Ay = Y + Ax + Ay by omega] at this

/-- **`P_two` from the prefix** (either unit first) or from a direct proof. -/
theorem P_two_of (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {c : GD}
    (H : ∀ x y (Ax Bx Ay By : ℕ), x ≠ y → x ∈ memb T u → y ∈ memb T u → IsE T x Ax Bx →
      IsE T y Ay By → (∀ z ∈ memb T u, z ≠ x → z ≠ y → isP T z) →
      (c.g ≠ .R → memb T u = {x, y}) → ∃ ab ∈ wdT T u,
        (1 ≤ ab.2 + 3 * (#(memb T u) - 2) ∧
          ((Ax < ab.1 + 1 + 3 * (#(memb T u) - 2) ∧ Pre2 T col u ((memb T u).erase x |>.erase y)
              (ab.1 + 1 + 3 * (#(memb T u) - 2)) (ab.2 + 3 * (#(memb T u) - 2)) Ax) ∨
            (Ay < ab.1 + 1 + 3 * (#(memb T u) - 2) ∧ Pre2 T col u ((memb T u).erase x |>.erase y)
              (ab.1 + 1 + 3 * (#(memb T u) - 2)) (ab.2 + 3 * (#(memb T u) - 2)) Ay))) ∨
        Concl.Y.Holds T.par col (piece T u (memb T u)) u
          (ab.1 + 1 + Bx + By + 3 * (#(memb T u) - 2)) (ab.2 + 1 + Ax + Ay + 3 * (#(memb T u) - 2))) :
    c.d = 2 → (c.g = .R ∨ c.g = .F ∨ c.g = .J) →
    ∀ x y (Ax Bx Ay By : ℕ), x ≠ y → x ∈ memb T u → y ∈ memb T u → IsE T x Ax Bx →
    IsE T y Ay By → (∀ z ∈ memb T u, z ≠ x → z ≠ y → isP T z) →
    (c.g ≠ .R → memb T u = {x, y}) →
    ∃ ab ∈ wdT T u, Concl.Y.Holds T.par col (piece T u (memb T u)) u
      (ab.1 + 1 + Bx + By + 3 * (#(memb T u) - 2))
      (ab.2 + 1 + Ax + Ay + 3 * (#(memb T u) - 2)) := by
  intro _ _ x y Ax Bx Ay By hxy hx hy hEx hEy hP hJ
  obtain ⟨ab, hab, h | h⟩ := H x y Ax Bx Ay By hxy hx hy hEx hEy hP hJ
  · refine ⟨ab, hab, ?_⟩
    set W := ((memb T u).erase x).erase y with hWd
    have hW : W ⊆ memb T u := (erase_subset _ _).trans (erase_subset _ _)
    have hxW : x ∉ W := fun h => notMem_erase x _ (mem_of_mem_erase h)
    have hyW : y ∉ W := notMem_erase y _
    have hm : memb T u = insert y (insert x W) := by
      rw [hWd, Finset.insert_comm, insert_erase (mem_erase.2 ⟨Ne.symm hxy, hy⟩), insert_erase hx]
    have hm' : memb T u = insert x (insert y W) := by
      rw [hm, Finset.insert_comm]
    obtain ⟨hY, (⟨hA, hpre⟩ | ⟨hA, hpre⟩)⟩ := h
    · have := two_of_pre T col hcol u hW hx hy hxW hyW hxy hEx hEy hY hA
        (by have := hEx.two_le; omega) hpre
      rw [show ab.1 + 1 + 3 * (#(memb T u) - 2) + Bx + By =
        ab.1 + 1 + Bx + By + 3 * (#(memb T u) - 2) by omega,
        show ab.2 + 3 * (#(memb T u) - 2) + Ax + Ay =
        ab.2 + 1 + Ax + Ay + 3 * (#(memb T u) - 2) - 1 by omega, ← hm] at this
      exact this
    · have := two_of_pre T col hcol u hW hy hx hyW hxW (Ne.symm hxy) hEy hEx hY hA
        (by have := hEy.two_le; omega) hpre
      rw [show ab.1 + 1 + 3 * (#(memb T u) - 2) + By + Bx =
        ab.1 + 1 + Bx + By + 3 * (#(memb T u) - 2) by omega,
        show ab.2 + 3 * (#(memb T u) - 2) + Ay + Ax =
        ab.2 + 1 + Ax + Ay + 3 * (#(memb T u) - 2) - 1 by omega, ← hm'] at this
      exact this
  · exact ⟨ab, hab, h⟩

/-! ### Sources of `Pre2` -/

/-- Skeleton coverage of the two sums `H`, `H + j` at every `q`. -/
def Cov2 (W H j e t : ℕ) (tys : List (ℕ × ℕ)) (r : ℕ) : Prop :=
  ∀ q, ∃ (s : Sk) (G0 : List ℕ) (sl : ℕ), s.F G0 W H sl e ∧ s.Gd G0 sl q H ∧
    s.Gd G0 sl q (H + j) ∧
    #(({H, H + j} : Finset ℕ).filter fun z => s.NN + q ≤ z ∧ z - q ∉ G0 ∧ z < s.a + s.b + q) ≤ sl ∧
    ShOK s t tys r

theorem pre2_of_cov2 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {W : Finset V}
    (hW : W ⊆ memb T u) (hP : ∀ x ∈ W, isP T x) {Wl Hl j e t : ℕ} {tys : List (ℕ × ℕ)}
    (h : Cov2 Wl Hl j e t tys #W) (htl : tLv T u = t)
    (hty : (pars T u).val.map (tyT T) = (tys : Multiset (ℕ × ℕ)))
    (hD : #(fLv T u) = #(cents T u) + e) : Pre2 T col u W Wl Hl j := by
  intro q
  obtain ⟨s, G0, sl, hF, h1, h2, hc, a, b, c, d⟩ := h q
  exact armFit2 T col hcol u hW hP s hF a b (by rw [htl, c]) (by rw [hty, Sk.tys_eq, d]) hD q _ hc
    (fun z hz => by
      rcases mem_insert.1 hz with rfl | hz
      · exact h1
      · rw [mem_singleton] at hz; rw [hz]; exact h2)

end Tree

/-- Per-word certificate with guards `G` (all at most `Q`, `Y ≤ Q + 1`): a placement for every
`q ≤ Q`, each a base placement at `q = 0` translated by `q`. -/
def gzChk (w : List ℕ) (X Y : ℕ) (G : List ℕ) (Q : ℕ) (bs : List (List ℕ)) (ix : List ℕ) : Bool :=
  decide (SideOK w (sidesOf w)) && decide (Y ≤ Q + 1) && G.all (· ≤ Q) &&
    (List.range (Q + 1)).all fun q =>
      wokF w (sidesOf w) q G X Y (sh1 (w.length + 1) (sidesOf w) q (bs.getD (ix.getD q 0) []))

theorem wok_of_gz {w : List ℕ} {X Y Q : ℕ} {G : List ℕ} {bs : List (List ℕ)} {ix : List ℕ}
    (h : gzChk w X Y G Q bs ix = true) :
    SideOK w (sidesOf w) ∧ ∀ q, ∃ ps, WOK w (sidesOf w) q G.toFinset X Y ps := by
  simp only [gzChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hsd, hYQ⟩, hGQ⟩, hq⟩ := h
  refine ⟨hsd, fun q => ?_⟩
  by_cases hqQ : q ≤ Q
  · exact ⟨_, wok_of_F (hq q (by omega)) _ (fun z hz => List.mem_toFinset.1 hz)⟩
  · have h0 := wok_of_F (hq Q (by omega)) G.toFinset (fun z hz => List.mem_toFinset.1 hz)
    have := h0.qshiftY hsd (q - Q) (by omega) (Z' := G.toFinset) (fun z hz => by
      have := hGQ z (List.mem_toFinset.1 hz); exact ⟨fun _ => hz, by omega⟩)
    rw [show Q + (q - Q) = q by omega] at this
    exact ⟨_, this⟩

section Tree

universe uu

variable {V : Type uu} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem pre2_of_gz (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {W : Finset V}
    (hW : W ⊆ memb T u) (hP : ∀ x ∈ W, isP T x) (hb : bdChk (wordC (codeOf T u)) = true)
    {X Y j Q : ℕ} {bs : List (List ℕ)} {ix : List ℕ}
    (h : gzChk (attP (wordC (codeOf T u)) #W) X Y [Y, Y + j] Q bs ix = true) :
    Pre2 T col u W X Y j := by
  obtain ⟨hsd, hq⟩ := wok_of_gz h
  intro q
  obtain ⟨ps, hps⟩ := hq q
  have := fit_of_shapeOn (piece_isPiece T col hcol u hW) (shape_attPP T hW hP hb) hsd hps
  simpa using this

end Tree

end SevenFifths
