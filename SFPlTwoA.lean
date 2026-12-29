import SFPlTwoL
import SFPlMKC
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
# `P_two` in `R2` at `r ≤ 1`: rows of the suppressed codes

Per code of a row of `r2lit`, for `r = 0, 1` and every first width `j`: `Cov2` at some retained
width, or a fallback statement about the trees (`FbTwo`). `two01_of` turns the rows into the
per-tree hypothesis of `P_two_of` for one or two `P` members besides `x`, `y`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- One suppressed code: for `r < 2` and `j ∈ [2, 8)`, `Cov2` at width `k` or the fallback. -/
def TwoShape (fb : ℕ → ℕ → Prop) (ws : List (ℕ × ℕ)) (e t : ℕ) (tys : List (ℕ × ℕ)) : Prop :=
  ∀ r < 2, ∀ j, 2 ≤ j → j < 8 → (∃ k < ws.length, 1 ≤ (ws.getD k (0, 0)).2 + 3 * r ∧
    j < (ws.getD k (0, 0)).1 + 1 + 3 * r ∧
    Cov2 ((ws.getD k (0, 0)).1 + 1 + 3 * r) ((ws.getD k (0, 0)).2 + 3 * r) j e t tys r) ∨ fb r j

def TwoRow (fb : Tup → List (List ℕ) → ℕ → ℕ → Prop) (row : Tup × List (ℕ × ℕ)) : Prop :=
  ∀ c ∈ codes row.1.ze, ∃ tys : List (ℕ × ℕ),
    (tys : Multiset (ℕ × ℕ)) = (tysC c : Multiset (ℕ × ℕ)) ∧ TwoShape (fb row.1 c) row.2 row.1.e row.1.t tys

section Tree

universe uu

variable {V : Type uu} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-- The per-tree goal of `P_two_of`. -/
def Goal2 (u x y : V) (Ax Bx Ay By : ℕ) : Prop :=
  ∃ ab ∈ wdT T u,
    (1 ≤ ab.2 + 3 * (#(memb T u) - 2) ∧
      ((Ax < ab.1 + 1 + 3 * (#(memb T u) - 2) ∧ Pre2 T col u ((memb T u).erase x |>.erase y)
          (ab.1 + 1 + 3 * (#(memb T u) - 2)) (ab.2 + 3 * (#(memb T u) - 2)) Ax) ∨
        (Ay < ab.1 + 1 + 3 * (#(memb T u) - 2) ∧ Pre2 T col u ((memb T u).erase x |>.erase y)
          (ab.1 + 1 + 3 * (#(memb T u) - 2)) (ab.2 + 3 * (#(memb T u) - 2)) Ay))) ∨
    Concl.Y.Holds T.par col (piece T u (memb T u)) u
      (ab.1 + 1 + Bx + By + 3 * (#(memb T u) - 2)) (ab.2 + 1 + Ax + Ay + 3 * (#(memb T u) - 2))

end Tree

/-- The tree statement owed by a fallback `(τ, c, r, j)`: the goal for every pair whose first
unit has width `j`. -/
def FbTwo.{w} (τ : Tup) (c : List (List ℕ)) (r j : ℕ) : Prop :=
  ∀ {V : Type w} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool),
    (∀ v, v ≠ T.root → col (T.par v) ≠ col v) → ∀ u x y (Ax Bx Ay By : ℕ),
    tupOf T u = τ → supC (codeOf T u) = c → #(memb T u) = r + 2 → x ≠ y → x ∈ memb T u →
    y ∈ memb T u → IsE T x Ax Bx → IsE T y Ay By → (∀ z ∈ memb T u, z ≠ x → z ≠ y → isP T z) →
    Ax = j → Goal2 T col u x y Ax Bx Ay By

section Tree

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem two01_of (fb : Tup → List (List ℕ) → ℕ → ℕ → Prop) (hall : ∀ row ∈ r2lit, TwoRow fb row)
    (hfb : ∀ τ c r j, fb τ c r j → FbTwo.{u} τ c r j)
    (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) (hc : clsOf (tupOf T u) = some .R2)
    (x y : V) (Ax Bx Ay By : ℕ) (hxy : x ≠ y) (hx : x ∈ memb T u) (hy : y ∈ memb T u)
    (hEx : IsE T x Ax Bx) (hEy : IsE T y Ay By) (hP : ∀ z ∈ memb T u, z ≠ x → z ≠ y → isP T z)
    (hr : #(memb T u) < 4) : Goal2 T col u x y Ax Bx Ay By := by
  obtain ⟨hcode, hty⟩ := shape_of T u
  obtain ⟨tys, htys, hsh⟩ := row_of_R2 hall hc _ hcode
  have hwd : wdT T u = wdTab (tupOf T u) := wdT_of T u hc (by decide)
  set W := ((memb T u).erase x).erase y with hWd
  have hW : W ⊆ memb T u := (erase_subset _ _).trans (erase_subset _ _)
  have hWP : ∀ z ∈ W, isP T z := fun z hz => hP z (mem_of_mem_erase (mem_of_mem_erase hz))
    (ne_of_mem_erase (mem_of_mem_erase hz)) (ne_of_mem_erase hz)
  have hcard : #W = #(memb T u) - 2 := by
    rw [hWd, card_erase_of_mem (mem_erase.2 ⟨Ne.symm hxy, hy⟩), card_erase_of_mem hx]; omega
  have h2 : 2 ≤ #(memb T u) := by
    have : ({x, y} : Finset V) ⊆ memb T u := insert_subset hx (singleton_subset_iff.2 hy)
    have := card_le_card this; rw [card_pair hxy] at this; exact this
  have hA2 : 2 ≤ Ax := hEx.two_le
  have hA8 : Ax < 8 := by
    obtain ⟨e, he, -, rfl, -⟩ := hEx
    have : ∀ e ∈ Elist, e.2.1 < 8 := by decide
    exact this e he
  rcases hsh (#(memb T u) - 2) (by omega) Ax hA2 hA8 with ⟨k, hk, h1, h2', hcov⟩ | hf
  · refine ⟨(wdTab (tupOf T u)).getD k (0, 0), by rw [hwd]; exact mem_of_getD hk,
      Or.inl ⟨h1, Or.inl ⟨h2', ?_⟩⟩⟩
    rw [← hcard] at hcov ⊢
    exact pre2_of_cov2 T col hcol u hW hWP hcov rfl (by rw [hty, htys]) (fLv_card T u)
  · have := hfb _ _ _ _ hf T col hcol u x y Ax Bx Ay By rfl rfl (by omega) hxy hx hy hEx hEy hP rfl
    exact this

end Tree

end SevenFifths
