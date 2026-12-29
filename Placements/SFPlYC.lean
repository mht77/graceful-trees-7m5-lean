import SFPlMKC
import SFPlLarge
import SFDsWF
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
# `P_yP` at `d = 6`: Y on `P^r` from one zero-guard family per shape
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- Zero guards at `(A + 3r, B + 3r - 1)` for every `r ≥ 2`, or a listed fallback. -/
def ZShape (fb : ℕ → Prop) (A B e t : ℕ) (tys : List (ℕ × ℕ)) : Prop :=
  ∀ r, 2 ≤ r → Cov0R (A + 3 * r) (B + 3 * r - 1) e t tys r ∨ fb r

theorem zshape_of {fb : ℕ → Prop} {A B e t r0 : ℕ} {tys : List (ℕ × ℕ)} {Z : Rel} (hr0 : 1 ≤ r0)
    (hZ : famB (A + 3 * r0) (B + 3 * r0 - 1) e t tys r0 (Z, .none, 0) = true)
    (hs : ∀ r, 2 ≤ r → r < r0 → Cov0R (A + 3 * r) (B + 3 * r - 1) e t tys r ∨ fb r) :
    ZShape fb A B e t tys := by
  intro r hr
  by_cases h : r < r0
  · exact hs r hr h
  · left
    have := zfam_cov (famOK_of hZ) (r - r0)
    rwa [show A + 3 * r0 + 3 * (r - r0) = A + 3 * r by omega,
      show B + 3 * r0 - 1 + 3 * (r - r0) = B + 3 * r - 1 by omega,
      show r0 + (r - r0) = r by omega] at this

/-- Fallback inputs with the width used. -/
abbrev YFb := List ((Tup × List (List ℕ) × ℕ) × (ℕ × ℕ))

/-- A row for Y on `P^r`: one width with `ZShape` per shape. -/

def YRow (fb : YFb) (row : Tup × List (ℕ × ℕ)) : Prop :=
  ∀ c ∈ codes row.1.ze, ∃ j < row.2.length, 1 ≤ (row.2.getD j (0, 0)).1 ∧
    1 ≤ (row.2.getD j (0, 0)).2 ∧ ∃ tys : List (ℕ × ℕ),
      (tys : Multiset (ℕ × ℕ)) = (tysC c : Multiset (ℕ × ℕ)) ∧
      ZShape (fun r => ((row.1, c, r), row.2.getD j (0, 0)) ∈ fb) ((row.2.getD j (0, 0)).1 - 1)
        ((row.2.getD j (0, 0)).2 - 1) row.1.e row.1.t tys

/-- A row where every listed width works (for the two partition-dependent tuples). -/
def YRowAll (fb : YFb) (row : Tup × List (ℕ × ℕ)) : Prop :=
  ∀ c ∈ codes row.1.ze, ∀ ab ∈ row.2, 1 ≤ ab.1 ∧ 1 ≤ ab.2 ∧ ∃ tys : List (ℕ × ℕ),
      (tys : Multiset (ℕ × ℕ)) = (tysC c : Multiset (ℕ × ℕ)) ∧
      ZShape (fun r => ((row.1, c, r), ab) ∈ fb) (ab.1 - 1) (ab.2 - 1) row.1.e row.1.t tys

/-- The tree statement owed by a fallback input (`ab` given). -/
def FbY.{w} (x : (Tup × List (List ℕ) × ℕ) × (ℕ × ℕ)) : Prop :=
  ∀ {V : Type w} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool),
    (∀ v, v ≠ T.root → col (T.par v) ≠ col v) → ∀ u, tupOf T u = x.1.1 →
    supC (codeOf T u) = x.1.2.1 → #(memb T u) = x.1.2.2 → (∀ y ∈ memb T u, isP T y) →
    Zero T.par col (piece T u (memb T u)) u (x.2.1 + 3 * x.1.2.2 - 1) (x.2.2 + 3 * x.1.2.2 - 2)

def fbRowY (τ : Tup) (ab : ℕ × ℕ) (es : List (List (List ℕ) × ℕ × List (List (List ℕ) × ZC))) :
    Bool :=
  (codes τ).all fun c => es.all fun e =>
    !(supC c == e.1) || (bdChk (wordC c) && ((e.2.2.lookup c).any fun z =>
      zcChk (attP (wordC c) e.2.1) (ab.1 + 3 * e.2.1 - 1) (ab.2 + 3 * e.2.1 - 2) z))

theorem fbRowY_sound.{w} {τ : Tup} {ab : ℕ × ℕ}
    {es : List (List (List ℕ) × ℕ × List (List (List ℕ) × ZC))} (h : fbRowY τ ab es = true) :
    ∀ e ∈ es, FbY.{w} ((τ, e.1, e.2.1), ab) := by
  intro e he V _ _ T col hcol u htup hsup hr hP
  simp only [fbRowY, List.all_eq_true] at h
  have hc : codeOf T u ∈ codes τ := by
    have := (shortT_code T u).1; rw [htup] at this; exact this
  have h1 := h _ hc e he
  simp only [hsup, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    Option.any_eq_true] at h1
  obtain ⟨hb, z, -, hz⟩ := h1
  have hs := shape_attPP T (subset_refl _) hP hb
  rw [hr] at hs
  exact zero_of_zc (piece_isPiece T col hcol u (subset_refl _)) hs hz

theorem wdTab_ex1 : wdTab ⟨1, 3, 5, 0, 1, 0, 0⟩ = [(11, 12), (12, 11)] := by decide +kernel
theorem wdTab_ex2 : wdTab ⟨0, 3, 6, 0, 1, 0, 0⟩ = [(10, 13), (11, 12)] := by decide +kernel

theorem wd_sub (τ : Tup) (m : ℕ) (p : Bool) : ∀ ab ∈ wd τ m p, ab ∈ wdTab τ := by
  intro ab h
  by_cases h1 : τ = ⟨1, 3, 5, 0, 1, 0, 0⟩
  · subst h1; rw [wdTab_ex1]; simp only [wd, if_true, List.mem_append] at h
    rcases h with h | h <;> (split_ifs at h <;> simp_all)
  · by_cases h2 : τ = ⟨0, 3, 6, 0, 1, 0, 0⟩
    · subst h2; rw [wdTab_ex2]
      simp only [wd, show (⟨0, 3, 6, 0, 1, 0, 0⟩ : Tup) ≠ ⟨1, 3, 5, 0, 1, 0, 0⟩ by decide, if_false,
        if_true, List.mem_append] at h
      rcases h with h | h <;> (split_ifs at h <;> simp_all)
    · simpa [wd, h1, h2] using h

section Tree

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem y_of_shape (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {fb : YFb}
    (hfb : ∀ x ∈ fb, FbY.{u} x)
    (hP : ∀ x ∈ memb T u, isP T x) (h2 : 2 ≤ #(memb T u)) {ab : ℕ × ℕ} (hab : ab ∈ wdTab (tupOf T u))
    (h1 : 1 ≤ ab.1) (h1' : 1 ≤ ab.2) {tys : List (ℕ × ℕ)}
    (htys : (tys : Multiset (ℕ × ℕ)) = (tysC (supC (codeOf T u)) : Multiset (ℕ × ℕ)))
    (hsh : ZShape (fun r => ((tupOf T u, supC (codeOf T u), r), ab) ∈ fb) (ab.1 - 1) (ab.2 - 1)
      (tupOf T u).e (tupOf T u).t tys) :
    Concl.Y.Holds T.par col (piece T u (memb T u)) u
      (ab.1 + 3 * #(memb T u) - 1) (ab.2 + 3 * #(memb T u) - 1) := by
  obtain ⟨-, hty⟩ := shape_of T u
  show Zero _ _ _ _ _ _
  rcases hsh _ h2 with h0 | hfbm
  · have := zero_of_cov0 T col hcol u hP h0 rfl (by rw [hty, htys]) (fLv_card T u)
    rwa [show ab.1 - 1 + 3 * #(memb T u) = ab.1 + 3 * #(memb T u) - 1 by omega,
      show ab.2 - 1 + 3 * #(memb T u) - 1 = ab.2 + 3 * #(memb T u) - 1 - 1 by omega] at this
  · have := hfb _ hfbm T col hcol u rfl rfl rfl hP
    rwa [show ab.2 + 3 * #(memb T u) - 2 = ab.2 + 3 * #(memb T u) - 1 - 1 by omega] at this

theorem y_of_rows {c : GD} (hF : c ≠ .F6) {lit : List (Tup × List (ℕ × ℕ))} (fb : YFb)
    (heq : rowsOf c = lit) (hall : ∀ row ∈ lit, YRow fb row)
    (hfb : ∀ x ∈ fb, FbY.{u} x)
    (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hc : clsOf (tupOf T u) = some c) : (∀ x ∈ memb T u, isP T x) → 2 ≤ #(memb T u) →
    ∃ ab ∈ wdT T u, Concl.Y.Holds T.par col (piece T u (memb T u)) u
      (ab.1 + 3 * #(memb T u) - 1) (ab.2 + 3 * #(memb T u) - 1) := by
  intro hP h2
  obtain ⟨hcode, -⟩ := shape_of T u
  obtain ⟨j, hj, hA, hB, tys, htys, hsh⟩ := row_of_cls heq hall hc _ hcode
  have hab : (wdTab (tupOf T u)).getD j (0, 0) ∈ wdTab (tupOf T u) := mem_of_getD hj
  exact ⟨_, by rw [wdT_of T u hc hF]; exact hab,
    y_of_shape T col hcol u hfb hP h2 hab hA hB htys hsh⟩

/-- `F6`: every listed width of a partition-dependent tuple works; `wd` is a sublist. -/
theorem wdTab_sp : wdTab ⟨1, 0, 0, 0, 0, 2, 0⟩ = [(5, 1)] := by decide +kernel

/-- `F6`: every listed width of a partition-dependent tuple works; the tuple `(1,0,0,0,0,2,0)`
(width `(5, 1)`, no family at `b = 1`) by Lemma `many` from `r = 9` on and fallbacks below. -/
theorem y_of_rowsF6 {lit : List (Tup × List (ℕ × ℕ))} (fb : YFb)
    (heq : rowsOf .F6 = lit) (hall : ∀ row ∈ lit, row.1 ≠ ⟨1, 0, 0, 0, 0, 2, 0⟩ →
      row.1 ≠ ⟨1, 3, 5, 0, 1, 0, 0⟩ → row.1 ≠ ⟨0, 3, 6, 0, 1, 0, 0⟩ → YRow fb row)
    (hsp : ∀ c ∈ codes (⟨1, 0, 0, 0, 0, 2, 0⟩ : Tup).ze, ∀ r, 2 ≤ r → r < 9 →
      ((⟨1, 0, 0, 0, 0, 2, 0⟩, c, r), (5, 1)) ∈ fb)
    (hex : ∀ τ, τ = ⟨1, 3, 5, 0, 1, 0, 0⟩ ∨ τ = ⟨0, 3, 6, 0, 1, 0, 0⟩ → YRowAll fb (τ, wdTab τ))
    (hfb : ∀ x ∈ fb, FbY.{u} x)
    (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hc : clsOf (tupOf T u) = some .F6) : (∀ x ∈ memb T u, isP T x) → 2 ≤ #(memb T u) →
    ∃ ab ∈ wdT T u, Concl.Y.Holds T.par col (piece T u (memb T u)) u
      (ab.1 + 3 * #(memb T u) - 1) (ab.2 + 3 * #(memb T u) - 1) := by
  intro hP h2
  obtain ⟨hcode, -⟩ := shape_of T u
  by_cases hs : tupOf T u = ⟨1, 0, 0, 0, 0, 2, 0⟩
  · have hw : wdT T u = [(5, 1)] := by
      unfold wdT; rw [wd_tab (by rw [hs]; decide) (by rw [hs]; decide), hs, wdTab_sp]
    refine ⟨(5, 1), by rw [hw]; simp, ?_⟩
    by_cases hr : 9 ≤ #(memb T u)
    · have hwd : ∀ ab ∈ wdT T u, Chg T col u GD.F6.g ab.1 ab.2 := fun ab hab =>
        (ds_wdF T col hcol u hc rfl hab).1
      exact yP_large T col hcol u hc hwd hP (by rw [hw]; simp) (by decide) hr
    · have hm := hsp _ (by rw [← hs]; exact hcode) _ h2 (by omega)
      rw [← hs] at hm
      have := hfb _ hm T col hcol u rfl rfl rfl hP
      show Zero _ _ _ _ _ _
      exact this
  by_cases hx : tupOf T u = ⟨1, 3, 5, 0, 1, 0, 0⟩ ∨ tupOf T u = ⟨0, 3, 6, 0, 1, 0, 0⟩
  · obtain ⟨ab, hab⟩ := List.exists_mem_of_ne_nil _ (wd_ne hc (mixC T u) (pure2 T u))
    have habT := wd_sub _ _ _ _ hab
    obtain ⟨hA, hB, tys, htys, hsh⟩ := hex _ hx _ hcode ab habT
    exact ⟨ab, hab, y_of_shape T col hcol u hfb hP h2 habT hA hB htys hsh⟩
  · have h1 : tupOf T u ≠ ⟨1, 3, 5, 0, 1, 0, 0⟩ := fun h => hx (Or.inl h)
    have h2' : tupOf T u ≠ ⟨0, 3, 6, 0, 1, 0, 0⟩ := fun h => hx (Or.inr h)
    obtain ⟨j, hj, hA, hB, tys, htys, hsh⟩ := row_of_cls heq hall hc hs h1 h2' _ hcode
    have hab : (wdTab (tupOf T u)).getD j (0, 0) ∈ wdTab (tupOf T u) := mem_of_getD hj
    exact ⟨_, by unfold wdT; rw [wd_tab h1 h2']; exact hab,
      y_of_shape T col hcol u hfb hP h2 hab hA hB htys hsh⟩

end Tree

end SevenFifths
