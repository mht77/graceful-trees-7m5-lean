import SFPlKP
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
# `P_kpR`: coverage of the single guard `H5` for every `r ≥ r1`, rows, fallbacks, tree theorem
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- The light check of a plan for the single guard `H` (the top value): base with slack and
grandchild-sum families only; all top sums lie above `H`. -/
def Plan.covY (P : Plan) (H : ℕ) : Bool :=
  [decide (P.ib < P.fe.length), decide (P.gB.2.1 = .none), decide (1 ≤ P.gB.2.2),
    decide (P.gB.1.hb = 0), decide (P.gB.1.pz = 0), decide (H < P.gB.1.a + P.gB.1.b),
    decide (P.gB.1.NN ≤ H),
    P.gB.1.s0.gl.all (fun g => P.fe.any fun f =>
      (decide (f.2.1 = .up g) && decide (f.1.NN ≤ P.gB.1.NN)) ||
      (decide (f.2.1 = .none) && decide (1 ≤ f.2.2) && Arm.nm g f.1.s0.gl && decide (g < f.1.lI) &&
        decide (f.1.NN ≤ P.gB.1.NN)))].all id

theorem plan_covY {W H e t : ℕ} {tys : List (ℕ × ℕ)} (P : Plan)
    (hH : ∀ f ∈ P.fe, FamOK W H e t tys P.r1 f) (hB : P.covY H = true) (d : ℕ) :
    CovRY (W + 3 * d) (H + 3 * d) e t tys (P.r1 + d) := by
  simp only [Plan.covY, List.all_cons, List.all_nil, id, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Arm.nm_iff] at hB
  obtain ⟨b1, bB1, bB2, bB3, bB4, bH, bN, hgs⟩ := hB
  set B := P.gB with hBdef
  have hBf : FamOK W H e t tys P.r1 B := hH _ (mem_getD b1)
  have hyB := B.1.hy_of_chk hBf.1
  intro q
  suffices h : ∀ z, z = H + 3 * d → ∃ (s : Sk) (G0 : List ℕ) (sl : ℕ),
      s.F G0 (W + 3 * d) (H + 3 * d) sl e ∧ s.Gd G0 sl q z ∧ ShOK s t tys (P.r1 + d) from h _ rfl
  intro z hz
  have hBc : B.2.1 = .none := bB1
  obtain ⟨hBm, hBs⟩ := fam_mem hBf (k := k0 B.1 d) (sl' := B.2.2) (kok_k0 (by rw [hBc]; simp) d)
    (by rw [pen_k0]; omega)
  have hk0B : k0 B.1 d = B.1.r1 + d := by unfold k0; simp [bB4]
  rw [hBc] at hBm
  simp only [Rel.gG] at hBm
  obtain ⟨eN, eab, eNN, er, egA, es1, hlab⟩ := mem_sums hyB (d := d) (k := k0 B.1 d)
    (fun h => by omega)
  by_cases hq : z < B.1.NN + d + q
  · exact ⟨_, _, _, hBm, Sk.gd_hi _ hBm (by rw [eN]; omega) (Or.inl (by rw [eN]; omega)), hBs⟩
  · by_cases hgz : z - q - d ∈ B.1.s0.gl
    · obtain ⟨f, hf, hfc⟩ := hgs _ hgz
      have hF := hH f hf
      have hy := f.1.hy_of_chk hF.1
      rcases hfc with ⟨hfc', hfN⟩ | ⟨⟨⟨⟨hfc', hfs⟩, hng⟩, hglt⟩, hfN⟩
      · obtain ⟨hm, hs⟩ := fam_mem hF (sl' := f.2.2) (kok_k0 (by rw [hfc']; simp) d)
          (by rw [pen_k0]; omega)
        have hgG : f.1.gG f.2.1 d (k0 f.1 d) = [z - q] := by
          rw [hfc']; simp only [Rel.gG]; congr 1; omega
        rw [hgG] at hm
        exact ⟨_, _, _, hm, Sk.gd_hi _ hm (by show f.1.NN + d ≤ z; omega)
          (Or.inr (Or.inl (by simp))), hs⟩
      · obtain ⟨hm, hs⟩ := fam_mem hF (k := k0 f.1 d) (sl' := f.2.2)
          (kok_k0 (by rw [hfc']; simp) d) (by rw [pen_k0]; omega)
        rw [hfc'] at hm; simp only [Rel.gG] at hm
        obtain ⟨fN, fab, fNN, fr, fgA, fs1, flab⟩ := mem_sums hy (d := d) (k := k0 f.1 d)
          (fun h => by unfold k0; simp [h])
        refine ⟨_, _, _, hm, Sk.gd_hi _ hm (by rw [fN]; omega) (Or.inr (Or.inr
          ⟨fun j hj e => ?_, fun i hi => ⟨fun e => ?_, by omega, by omega⟩, Or.inl hfs⟩)), hs⟩
        · rw [fNN] at hj
          obtain ⟨e1, -, e3⟩ := fgA j hj
          rw [e1] at e
          exact hng (by rw [show z - q - d = f.1.s0.gA j by omega]; exact e3)
        · rw [fr] at hi
          have := (fs1 i hi).1; omega
    · by_cases hs1 : B.1.lI + 2 * d ≤ z - q ∧ z - q < B.1.lI + 2 * d + (B.1.r1 + d)
      · have hkh : B.1.kok .hit d (z - q - B.1.lI - 2 * d) := ⟨by omega, fun h => by omega,
          fun _ => by omega⟩
        have hpen : B.1.pen d (z - q - B.1.lI - 2 * d) = 1 := by
          unfold Rel.pen; rw [if_pos ⟨bB3, bB4, by omega⟩]
        have hc0 : B.1.chk W H B.2.2 e [] = true := by have := hBf.1; rwa [hBc] at this
        obtain ⟨hm, hs⟩ := fam_mem (f := (B.1, .hit, B.2.2)) ⟨hc0, by simp [Rel.gok, bB3, bB4],
          hBf.2.2⟩ (d := d) (sl' := 0) hkh
          (by show 0 + B.1.pen d (z - q - B.1.lI - 2 * d) ≤ B.2.2; omega)
        have hgG : B.1.gG Rel.Gc.hit d (z - q - B.1.lI - 2 * d) = [z - q] := by
          simp only [Rel.gG]; congr 1; omega
        rw [hgG] at hm
        exact ⟨_, _, _, hm, Sk.gd_hi _ hm (by show B.1.NN + d ≤ z; omega)
          (Or.inr (Or.inl (by simp))), hs⟩
      · refine ⟨_, _, _, hBm, Sk.gd_hi _ hBm (by rw [eN]; omega) (Or.inr (Or.inr
          ⟨fun j hj e => ?_, fun i hi => ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩,
            Or.inl bB2⟩)), hBs⟩
        · rw [eNN] at hj
          obtain ⟨e1, -, e3⟩ := egA j hj
          rw [e1] at e
          exact hgz (by rw [show z - q - d = B.1.s0.gA j by omega]; exact e3)
        · rw [er] at hi
          have h1 := Rel.mem_s1_eq0 (R := B.1) (d := d) (k := k0 B.1 d) bB3 bB4 hyB.r1p hi
          simp only [show ¬ (k0 B.1 d ≤ i) by rw [hk0B]; omega, if_false] at h1
          omega
        · rw [eab] at e; omega
        · rw [eab] at e; omega

def planYB (P : Plan) (W H e t : ℕ) (tys : List (ℕ × ℕ)) : Bool :=
  P.fe.all (famB W H e t tys P.r1) && P.covY H

def listYB (L : List (Sk × List ℕ × ℕ)) (W H e t : ℕ) (tys : List (ℕ × ℕ)) (r : ℕ) : Bool :=
  L.all (fun x => x.1.chk x.2.1 W H x.2.2 e && shB x.1 t tys r) && covY L H

theorem covRY_of_listB {L : List (Sk × List ℕ × ℕ)} {W H e t r : ℕ} {tys : List (ℕ × ℕ)}
    (h : listYB L W H e t tys r = true) : CovRY W H e t tys r := by
  simp only [listYB, Bool.and_eq_true, List.all_eq_true] at h
  exact covRY_of_list (fun x hx => ⟨x.1.facts (h.1 x hx).1, shOK_of (h.1 x hx).2⟩) h.2

/-- Coverage of one shape for every `r ≥ 1` (`r` = number of `P` members), or a listed fallback. -/
def KPShape (fb : ℕ → Prop) (A B e t : ℕ) (tys : List (ℕ × ℕ)) : Prop :=
  ∀ r, 1 ≤ r → CovRY (A + 3 * r + 1) (B + 3 * r - 1) e t tys r ∨ fb r

theorem kpshape_of {fb : ℕ → Prop} {A B e t : ℕ} {tys : List (ℕ × ℕ)} {P : Plan}
    (h1 : 1 ≤ P.r1) (hP : planYB P (A + 3 * P.r1 + 1) (B + 3 * P.r1 - 1) e t tys = true)
    (hs : ∀ r, 1 ≤ r → r < P.r1 → CovRY (A + 3 * r + 1) (B + 3 * r - 1) e t tys r ∨ fb r) :
    KPShape fb A B e t tys := by
  simp only [planYB, Bool.and_eq_true, List.all_eq_true] at hP
  intro r hr
  by_cases h : r < P.r1
  · exact hs r hr h
  · left
    have := plan_covY P (fun f hf => famOK_of (hP.1 f hf)) hP.2 (r - P.r1)
    rwa [show A + 3 * P.r1 + 1 + 3 * (r - P.r1) = A + 3 * r + 1 by omega,
      show B + 3 * P.r1 - 1 + 3 * (r - P.r1) = B + 3 * r - 1 by omega,
      show P.r1 + (r - P.r1) = r by omega] at this

/-- Fallback inputs of `P_kpR`: tuple, suppressed code, number of `P` members. -/
abbrev KPFb := List (Tup × List (List ℕ) × ℕ)

def KPRow (fb : KPFb) (row : Tup × List (ℕ × ℕ)) : Prop :=
  ∀ c ∈ codes row.1.ze, ∃ j < row.2.length, 1 ≤ (row.2.getD j (0, 0)).1 ∧
    1 ≤ (row.2.getD j (0, 0)).2 ∧ ∃ tys : List (ℕ × ℕ),
      (tys : Multiset (ℕ × ℕ)) = (tysC c : Multiset (ℕ × ℕ)) ∧
      KPShape (fun r => (row.1, c, r) ∈ fb) ((row.2.getD j (0, 0)).1 - 1)
        ((row.2.getD j (0, 0)).2 - 1) row.1.e row.1.t tys

/-- The tree statement owed by a fallback input (first retained width). -/
def FbZeroK.{w} (x : Tup × List (List ℕ) × ℕ) : Prop :=
  ∀ {V : Type w} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool),
    (∀ v, v ≠ T.root → col (T.par v) ≠ col v) → ∀ u k, tupOf T u = x.1 →
    supC (codeOf T u) = x.2.1 → k ∈ memb T u → isK T k → (∀ y ∈ memb T u, y ≠ k → isP T y) →
    #(memb T u) = x.2.2 + 1 →
    Zero T.par col (piece T u (memb T u)) u (((wdTab x.1).getD 0 (0, 0)).1 + 3 * (x.2.2 + 1))
      (((wdTab x.1).getD 0 (0, 0)).2 + 3 * (x.2.2 + 1) - 1)

/-- The check of one row of fallbacks (all codes of `τ`). -/
def fbRowK (τ : Tup) (ab : ℕ × ℕ) (es : List (List (List ℕ) × ℕ × List (List (List ℕ) × ZC))) :
    Bool :=
  ((wdTab τ).getD 0 (0, 0) == ab) && (codes τ).all fun c => es.all fun e =>
    !(supC c == e.1) || (bdChk (wordC c) && ((e.2.2.lookup c).any fun z =>
      zcChk (attP (attachW (wordC c) Shp.K.word) e.2.1) (ab.1 + 3 * (e.2.1 + 1))
        (ab.2 + 3 * (e.2.1 + 1) - 1) z))

/-- The check of one code against the fallback entries of a row (segmented pipeline). -/
def fbChkK (ab : ℕ × ℕ) (es : List (List (List ℕ) × ℕ)) (c : List (List ℕ)) (x : List ZC) : Bool :=
  es.zipIdx.all fun p => !(supC c == p.1.1) || (bdChk (wordC c) &&
    zcChk (attP (attachW (wordC c) Shp.K.word) p.1.2) (ab.1 + 3 * (p.1.2 + 1))
      (ab.2 + 3 * (p.1.2 + 1) - 1) (x.getD p.2 (.lift [])))

section Tree

universe u

theorem fbK_tree {V : Type u} [Fintype V] [DecidableEq V] {T : RTree V} {col : V → Bool}
    (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {u k : V} (hk : k ∈ memb T u)
    (hK : isK T k) (hP : ∀ y ∈ memb T u, y ≠ k → isP T y) {r X Y : ℕ}
    (hr : #(memb T u) = r + 1) (hb : bdChk (wordC (codeOf T u)) = true) {z : ZC}
    (hz : zcChk (attP (attachW (wordC (codeOf T u)) Shp.K.word) r) X Y z = true) :
    Zero T.par col (piece T u (memb T u)) u X Y := by
  have hW : (memb T u).erase k ⊆ memb T u := erase_subset _ _
  have hs := shape_attP T hk hK hW (notMem_erase _ _)
    (fun x hx => hP x (mem_of_mem_erase hx) (ne_of_mem_erase hx)) hb
  rw [insert_erase hk, card_erase_of_mem hk, hr, Nat.add_sub_cancel] at hs
  exact zero_of_zc (piece_isPiece T col hcol u (subset_refl _)) hs hz

end Tree

theorem fbRowK_sound.{w} {τ : Tup} {ab : ℕ × ℕ}
    {es : List (List (List ℕ) × ℕ × List (List (List ℕ) × ZC))} (h : fbRowK τ ab es = true) :
    ∀ e ∈ es, FbZeroK.{w} (τ, e.1, e.2.1) := by
  intro e he V _ _ T col hcol u k htup hsup hk hK hP hr
  simp only [fbRowK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hab, hall⟩ := h
  have hc : codeOf T u ∈ codes τ := by
    have := (shortT_code T u).1; rw [htup] at this; exact this
  have h1 := hall _ hc e he
  simp only [hsup, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    Option.any_eq_true] at h1
  obtain ⟨hb, z, -, hz⟩ := h1
  simp only [hab]
  exact fbK_tree hcol hk hK hP hr hb hz

theorem fbPK_sound.{w} {τ : Tup} {ab : ℕ × ℕ} {es : List (List (List ℕ) × ℕ)}
    (h : PG.RowOK (fbChkK ab es) τ) (hab : (wdTab τ).getD 0 (0, 0) = ab) :
    ∀ e ∈ es, FbZeroK.{w} (τ, e.1, e.2) := by
  intro e he V _ _ T col hcol u k htup hsup hk hK hP hr
  have hc : codeOf T u ∈ codes τ := by
    have := (shortT_code T u).1; rw [htup] at this; exact this
  obtain ⟨x, hx⟩ := h _ hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hm : (es[i], i) ∈ es.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hi]
  have h1 := List.all_eq_true.1 hx _ hm
  simp only [hsup, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
  obtain ⟨hb, hz⟩ := h1
  simp only [hab]
  exact fbK_tree hcol hk hK hP hr hb hz

section Tree

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem kpR_of (fb : KPFb) (hall : ∀ row ∈ r2lit, KPRow fb row) (hfb : ∀ x ∈ fb, FbZeroK.{u} x)
    (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {c : GD}
    (hc : clsOf (tupOf T u) = some c) :
    c.g = .R → c.d = 2 → ∀ k ∈ memb T u, isK T k →
    (∀ x ∈ memb T u, x ≠ k → isP T x) → 2 ≤ #(memb T u) →
    ∃ ab ∈ wdT T u, Concl.Y.Holds T.par col (piece T u (memb T u)) u
      (ab.1 + 3 * #(memb T u)) (ab.2 + 3 * #(memb T u)) := by
  intro hg hd k hk hK hP hr
  have hc2 : c = .R2 := by cases c <;> simp_all [GD.g, GD.d]
  subst hc2
  obtain ⟨hcode, hty⟩ := shape_of T u
  obtain ⟨j, hj, hA, hB, tys, htys, hsh⟩ := row_of_R2 hall hc _ hcode
  have h1 : tupOf T u ≠ ⟨1, 3, 5, 0, 1, 0, 0⟩ := fun h => by rw [h] at hc; revert hc; decide +kernel
  have h2 : tupOf T u ≠ ⟨0, 3, 6, 0, 1, 0, 0⟩ := fun h => by rw [h] at hc; revert hc; decide +kernel
  have hwd : wdT T u = wdTab (tupOf T u) := by unfold wdT; rw [wd_tab h1 h2]
  have hre : #((memb T u).erase k) = #(memb T u) - 1 := card_erase_of_mem hk
  set r := #(memb T u) - 1 with hrdef
  rcases hsh r (by omega) with hcov | hfbm
  · set ab := (wdTab (tupOf T u)).getD j (0, 0) with hab
    refine ⟨ab, by rw [hwd]; exact mem_of_getD hj, ?_⟩
    rw [← hre] at hcov
    have := kp_of_cov T col hcol u hk hK hP (by omega) hcov rfl (by rw [hty, htys]) (fLv_card T u)
    show Zero _ _ _ _ _ (ab.2 + 3 * #(memb T u) - 1)
    rwa [show ab.1 - 1 + 3 * #((memb T u).erase k) + 1 + 3 = ab.1 + 3 * #(memb T u) by omega,
      show ab.2 - 1 + 3 * #((memb T u).erase k) - 1 + 4 = ab.2 + 3 * #(memb T u) - 1 by omega]
      at this
  · have h0 : 0 < (wdTab (tupOf T u)).length := lt_of_le_of_lt (Nat.zero_le _) hj
    refine ⟨(wdTab (tupOf T u)).getD 0 (0, 0), by rw [hwd]; exact mem_of_getD h0, ?_⟩
    have := hfb _ hfbm T col hcol u k rfl rfl hk hK hP (show _ = r + 1 by omega)
    show Zero _ _ _ _ _ _
    rwa [show r + 1 = #(memb T u) by omega] at this

end Tree

end SevenFifths
