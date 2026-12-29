import SFPlTwoA
import SFPlTwoJP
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
# `P_two` per code: guarded certificates of the prefix, or direct pairs

For a tuple `τ` and `r` arms, every code of `τ` that needs it carries guarded certificates
`TwoG` (width index, first widths `js`, `gzChk` data with the guards `Y` and `Y + j`, `j ∈ js`) and,
at `r = 0`, direct certificates `TwoD` of the whole piece for pairs of units of `Elist`.
`twoChk_sound`: the per-tree goal `Goal2` for every pair whose first unit width is needed.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- Width index, first widths, `Q`, bases, index per `q`. -/
abbrev TwoG := ℕ × List ℕ × ℕ × List (List ℕ) × List ℕ

/-- Elist index of the first unit, of the second, width index, certificate. -/
abbrev TwoD := ℕ × ℕ × ℕ × ZC

def tgX (τ : Tup) (r : ℕ) (g : TwoG) : ℕ := ((wdTab τ).getD g.1 (0, 0)).1 + 1 + 3 * r
def tgY (τ : Tup) (r : ℕ) (g : TwoG) : ℕ := ((wdTab τ).getD g.1 (0, 0)).2 + 3 * r

def tgOK (τ : Tup) (w : List ℕ) (r : ℕ) (g : TwoG) : Bool :=
  decide (g.1 < (wdTab τ).length) && decide (1 ≤ tgY τ r g) &&
    g.2.1.all (fun j => decide (j < tgX τ r g)) &&
    gzChk (attP w r) (tgX τ r g) (tgY τ r g) (tgY τ r g :: g.2.1.map (tgY τ r g + ·)) g.2.2.1
      g.2.2.2.1 g.2.2.2.2

def tdOK (τ : Tup) (w : List ℕ) (d : TwoD) : Bool :=
  decide (d.2.2.1 < (wdTab τ).length) && bdChk (attachW w (Elist.getD d.1 j2E).1) &&
    zcChk (attachW (attachW w (Elist.getD d.1 j2E).1) (Elist.getD d.2.1 j2E).1)
      (((wdTab τ).getD d.2.2.1 (0, 0)).1 + 1 + (Elist.getD d.1 j2E).2.2 + (Elist.getD d.2.1 j2E).2.2)
      (((wdTab τ).getD d.2.2.1 (0, 0)).2 + (Elist.getD d.1 j2E).2.1 + (Elist.getD d.2.1 j2E).2.1)
      d.2.2.2

def pairOK (r : ℕ) (gs : List TwoG) (ds : List TwoD) (i k : ℕ) : Bool :=
  gs.any (fun g => g.2.1.contains (Elist.getD i j2E).2.1) ||
    gs.any (fun g => g.2.1.contains (Elist.getD k j2E).2.1) ||
    (decide (r = 0) && ds.any fun d => (d.1 == i && d.2.1 == k) || (d.1 == k && d.2.1 == i))

/-- Whether a code needs the first width `j`: always (`all`), or as a listed fallback. -/
def needJ (all : Bool) (ents : List (List (List ℕ) × ℕ)) (c : List (List ℕ)) (j : ℕ) : Bool :=
  all || ents.contains (supC c, j)

def codeOK (τ : Tup) (r : ℕ) (all : Bool) (ents : List (List (List ℕ) × ℕ))
    (c : List (List ℕ)) (p : List TwoG × List TwoD) : Bool :=
  bdChk (wordC c) && p.1.all (tgOK τ (wordC c) r) && p.2.all (tdOK τ (wordC c)) &&
    (List.range 26).all fun i => !(needJ all ents c (Elist.getD i j2E).2.1) ||
      (List.range 26).all fun k => pairOK r p.1 p.2 i k

/-- The check of one tuple at `r` arms. -/
def twoChk (τ : Tup) (r : ℕ) (all : Bool) (ents : List (List (List ℕ) × ℕ))
    (es : List (List (List ℕ) × List TwoG × List TwoD)) : Bool :=
  !(τ == ⟨1, 3, 5, 0, 1, 0, 0⟩) && !(τ == ⟨0, 3, 6, 0, 1, 0, 0⟩) &&
    (codes τ).all fun c => !((List.range 8).any (needJ all ents c)) ||
      (es.lookup c).any (codeOK τ r all ents c)

theorem elist_A8 : ∀ e ∈ Elist, e.2.1 < 8 := by decide

section Tree

universe uu

variable {V : Type uu} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem pre2_of_gzG (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {W : Finset V}
    (hW : W ⊆ memb T u) (hP : ∀ x ∈ W, isP T x) (hb : bdChk (wordC (codeOf T u)) = true)
    {X Y j Q : ℕ} {G : List ℕ} {bs : List (List ℕ)} {ix : List ℕ} (h1 : Y ∈ G) (h2 : Y + j ∈ G)
    (h : gzChk (attP (wordC (codeOf T u)) #W) X Y G Q bs ix = true) :
    Pre2 T col u W X Y j := by
  obtain ⟨hsd, hq⟩ := wok_of_gz h
  intro q
  obtain ⟨ps, hps⟩ := hq q
  obtain ⟨pos, hp⟩ := fit_of_shapeOn (piece_isPiece T col hcol u hW) (shape_attPP T hW hP hb) hsd hps
  refine ⟨pos, hp.anti fun z hz => ?_⟩
  rcases mem_insert.1 hz with rfl | hz
  · exact List.mem_toFinset.2 h1
  · rw [mem_singleton] at hz; subst hz; exact List.mem_toFinset.2 h2

theorem twoChk_sound (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {τ : Tup} {r : ℕ} {all : Bool}
    {ents : List (List (List ℕ) × ℕ)} {es : List (List (List ℕ) × List TwoG × List TwoD)}
    (h : twoChk τ r all ents es = true) (u x y : V) (Ax Bx Ay By : ℕ) (hτ : tupOf T u = τ)
    (hr : #(memb T u) = r + 2) (hxy : x ≠ y) (hx : x ∈ memb T u) (hy : y ∈ memb T u)
    (hEx : IsE T x Ax Bx) (hEy : IsE T y Ay By) (hP : ∀ z ∈ memb T u, z ≠ x → z ≠ y → isP T z)
    (hn : needJ all ents (codeOf T u) Ax = true) : Goal2 T col u x y Ax Bx Ay By := by
  simp only [twoChk, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
    List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, hall⟩ := h
  have hwd : wdT T u = wdTab τ := by unfold wdT; rw [hτ, wd_tab h1 h2]
  have hc : codeOf T u ∈ codes τ := by have := (shortT_code T u).1; rwa [hτ] at this
  obtain ⟨ex, hex, hsx, rfl, rfl⟩ := hEx
  obtain ⟨ey, hey, hsy, rfl, rfl⟩ := hEy
  obtain ⟨i, hi, rfl⟩ := elist_idx hex
  obtain ⟨k, hk, rfl⟩ := elist_idx hey
  have hne : (List.range 8).any (needJ all ents (codeOf T u)) = true :=
    List.any_eq_true.2 ⟨_, List.mem_range.2 (elist_A8 _ hex), hn⟩
  have hl := hall _ hc
  rw [hne, Bool.not_true, Bool.false_or, Option.any_eq_true] at hl
  obtain ⟨p, -, hp⟩ := hl
  simp only [codeOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hp
  obtain ⟨⟨⟨hb, hg⟩, hd⟩, hpair⟩ := hp
  have hpk := hpair i hi
  have hpo := (hpk.resolve_left (by rw [hn]; decide)) k hk
  set W := ((memb T u).erase x).erase y with hWd
  have hW : W ⊆ memb T u := (erase_subset _ _).trans (erase_subset _ _)
  have hWP : ∀ z ∈ W, isP T z := fun z hz => hP z (mem_of_mem_erase (mem_of_mem_erase hz))
    (ne_of_mem_erase (mem_of_mem_erase hz)) (ne_of_mem_erase hz)
  have hcard : #W = r := by
    rw [hWd, card_erase_of_mem (mem_erase.2 ⟨Ne.symm hxy, hy⟩), card_erase_of_mem hx]; omega
  have hm2 : #(memb T u) - 2 = r := by omega
  have gz : ∀ g ∈ p.1, ∀ j ∈ g.2.1, (wdTab τ).getD g.1 (0, 0) ∈ wdT T u ∧
      1 ≤ ((wdTab τ).getD g.1 (0, 0)).2 + 3 * (#(memb T u) - 2) ∧
      j < ((wdTab τ).getD g.1 (0, 0)).1 + 1 + 3 * (#(memb T u) - 2) ∧
      Pre2 T col u W (((wdTab τ).getD g.1 (0, 0)).1 + 1 + 3 * (#(memb T u) - 2))
        (((wdTab τ).getD g.1 (0, 0)).2 + 3 * (#(memb T u) - 2)) j := by
    intro g hgm j hj
    have hg1 := hg g hgm
    simp only [tgOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hg1
    obtain ⟨⟨⟨hgk, hY⟩, hjs⟩, hgz⟩ := hg1
    rw [hm2]
    refine ⟨by rw [hwd]; exact mem_of_getD hgk, hY, hjs j hj, ?_⟩
    rw [← hcard] at hgz
    exact pre2_of_gzG T col hcol u hW hWP hb List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_map.2 ⟨j, hj, rfl⟩)) (by rw [hcard] at hgz ⊢; exact hgz)
  simp only [pairOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpo
  rcases hpo with (hA | hA) | ⟨hr0, hD⟩
  · obtain ⟨g, hgm, hjg⟩ := List.any_eq_true.1 hA
    obtain ⟨hab, h1, h2', h3⟩ := gz g hgm _ (List.contains_iff_mem.1 hjg)
    exact ⟨_, hab, Or.inl ⟨h1, Or.inl ⟨h2', h3⟩⟩⟩
  · obtain ⟨g, hgm, hjg⟩ := List.any_eq_true.1 hA
    obtain ⟨hab, h1, h2', h3⟩ := gz g hgm _ (List.contains_iff_mem.1 hjg)
    exact ⟨_, hab, Or.inl ⟨h1, Or.inr ⟨h2', h3⟩⟩⟩
  · subst hr0
    obtain ⟨d, hdm, hdik⟩ := List.any_eq_true.1 hD
    have hdd := hd d hdm
    simp only [tdOK, Bool.and_eq_true, decide_eq_true_eq] at hdd
    obtain ⟨⟨hdk, hb1⟩, hz⟩ := hdd
    have hm : memb T u = {x, y} := by
      symm; refine eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.2 hy)) ?_
      rw [card_pair hxy, hr]
    refine ⟨(wdTab τ).getD d.2.2.1 (0, 0), by rw [hwd]; exact mem_of_getD hdk, Or.inr ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hdik
    rcases hdik with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · simp only [e1, e2] at hb1 hz
      have := two_direct T col hcol u hxy hx hy hm hsx hsy hb hb1 hz
      show Zero T.par col (piece T u (memb T u)) u _ _
      rw [hr]
      generalize (wdTab τ).getD d.2.2.1 (0, 0) = ab at this ⊢
      generalize Elist.getD i j2E = ei at this ⊢
      generalize Elist.getD k j2E = ek at this ⊢
      rw [show ab.1 + 1 + ei.2.2 + ek.2.2 + 3 * (0 + 2 - 2) = ab.1 + 1 + ei.2.2 + ek.2.2 by omega,
        show ab.2 + 1 + ei.2.1 + ek.2.1 + 3 * (0 + 2 - 2) - 1 = ab.2 + ei.2.1 + ek.2.1 by omega]
      exact this
    · simp only [e1, e2] at hb1 hz
      have hm' : memb T u = {y, x} := by rw [hm, pair_comm]
      have := two_direct T col hcol u (Ne.symm hxy) hy hx hm' hsy hsx hb hb1 hz
      show Zero T.par col (piece T u (memb T u)) u _ _
      rw [hr]
      generalize (wdTab τ).getD d.2.2.1 (0, 0) = ab at this ⊢
      generalize Elist.getD i j2E = ei at this ⊢
      generalize Elist.getD k j2E = ek at this ⊢
      rw [show ab.1 + 1 + ei.2.2 + ek.2.2 + 3 * (0 + 2 - 2) = ab.1 + 1 + ek.2.2 + ei.2.2 by omega,
        show ab.2 + 1 + ei.2.1 + ek.2.1 + 3 * (0 + 2 - 2) - 1 = ab.2 + ek.2.1 + ei.2.1 by omega]
      exact this

end Tree

end SevenFifths
