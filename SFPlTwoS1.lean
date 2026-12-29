import SFPlTwoR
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
# Gap skeletons: an arm-free `Sk` and an explicit arm list

`S2`: the arm-free skeleton `s` and arms `(w, f, e, y)` with root position `w`, first positions
`a + f + e`, `a + f + 1 - e` (plus `q`) and depth-two second position `y`. The depth-one arm sums
join the guard list of `s`, so `Sk.core2N` places the short tree and `arms_glue` adds the arms.
`fitS2`: the piece with the `P` members as arms, at every `q` and admissible guard set.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

open Arm

namespace Sk

variable (s : Sk)

theorem core2N {G0 : List ℕ} {W H sl e : ℕ} (hF : s.F G0 W H sl e) (q : ℕ) (G : Finset ℕ)
    (hG1 : #(G.filter fun z => s.NN + q ≤ z ∧ z - q ∉ G0 ∧ z < s.a + s.b + q) ≤ sl) (hG : ∀ z ∈ G, s.Gd G0 sl q z) {D : ℕ} (hD : D = s.C + e) {lc : ℕ → ℕ}
    (hl1 : ∀ l < s.C, lc l = s.crows.getD l 0) (hl2 : ∀ l < D, s.C ≤ l → lc l ∈ s.crows) :
    ∃ lp : ℕ → ℕ, Lay q (G ∪ s.AS q) s.a s.b s.t s.L s.N D s.pA lc s.dA s.yA
      (fun k => s.xA k + q) lp ∧
      ∀ l < D, s.NN ≤ lp l := by
  subst hD
  have hcr : ∀ k ∈ s.crows, k < s.N := fun k hk => List.mem_range.1 (List.mem_filter.1 hk).1
  have hlcN : ∀ l < s.C + e, lc l < s.N := fun l hl => by
    by_cases h : l < s.C
    · rw [hl1 l h]; exact hcr _ (getD_mem0 h)
    · exact hcr _ (hl2 l hl (by omega))
  have hya : ∀ k < s.N, s.yA (s.pA k) < s.NN := fun k hk => (hF.y1 _ (hF.x1 k hk).2.2.1).1
  -- leaf lists
  let p0 : ℕ → ℕ → Bool := fun l y => decide (y + s.xA (lc l) ∉ s.U G0)
  let p1 : ℕ → ℕ → Bool := fun l y => decide (y + s.xA (lc l) + q ∉ G)
  let F : ℕ → List ℕ := fun l => (List.range' s.NN (s.b - s.NN)).filter (p0 l)
  let S : ℕ → Finset ℕ := fun l => ((F l).filter (p1 l)).toFinset
  have hFnd : ∀ l, (F l).Nodup := fun l => List.Nodup.filter _ (List.nodup_range' ..)
  have memS : ∀ l y, y ∈ S l ↔ (s.NN ≤ y ∧ y < s.b) ∧ y + s.xA (lc l) ∉ s.U G0 ∧
      y + s.xA (lc l) + q ∉ G := fun l y => by
    simp only [S, F, p0, p1, List.mem_toFinset, List.mem_filter, List.mem_range'_1,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨h1, by have := hF.nb; omega⟩, h3, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨⟨h1, by have := hF.nb; omega⟩, h3⟩, h4⟩
  have hsize : ∀ l < s.C + e, (s.cnt G0 (s.xA (lc l)) : ℤ) - sl ≤ #(S l) := by
    intro l hl
    have hx := (hF.x1 _ (hlcN l hl)).2.1
    have hcard : #(S l) = ((F l).filter (p1 l)).length :=
      List.toFinset_card_of_nodup ((hFnd l).filter _)
    have hsplit := List.length_eq_length_filter_add (l := F l) (p1 l)
    have hcnt : s.cnt G0 (s.xA (lc l)) = (F l).length := rfl
    have hbad : ((F l).filter fun y => !p1 l y).length ≤ sl := by
      rw [← List.toFinset_card_of_nodup ((hFnd l).filter _)]
      refine le_trans (card_le_card_of_injOn (fun y => y + s.xA (lc l) + q) (fun y hy => ?_)
        (fun a _ b _ e => by simp only at e; omega)) hG1
      simp only [Finset.mem_coe, List.mem_toFinset] at hy
      simp only [F, p0, p1, List.mem_filter, List.mem_range'_1,
        Bool.not_eq_true', decide_eq_false_iff_not, not_not, decide_eq_true_eq] at hy
      obtain ⟨⟨⟨hy1, hy2⟩, hy3⟩, hy4⟩ := hy
      simp only [Finset.mem_coe, Finset.mem_filter]
      refine ⟨hy4, by omega, fun h => hy3 (s.mem_U (Or.inr (Or.inr ?_))), by omega⟩
      rwa [show y + s.xA (lc l) + q - q = y + s.xA (lc l) by omega] at h
    omega
  -- the tested vector
  have hlen : (s.vec G0 sl e).length = s.C + e := by
    simp [vec, ds, C]
  have hok : Scr.ListOK (s.vec G0 sl e) := hF.ok
  have hvec : ∀ l < s.C + e, ((s.C + e : ℕ) : ℤ) + (s.vec G0 sl e).getD l 0 ≤ #(S l) := by
    intro l hl
    have hs := hsize l hl
    have hdsm : ∀ k ∈ s.crows, s.mn G0 (s.C + e) sl ≤ (s.cnt G0 (s.xA k) : ℤ) - (s.C + e : ℕ) - sl :=
      fun k hk => foldr_min_le _ _ _ (List.mem_map_of_mem hk)
    by_cases h : l < s.C
    · have e1 : (s.vec G0 sl e).getD l 0 = (s.cnt G0 (s.xA (s.crows.getD l 0)) : ℤ) - (s.C + e : ℕ) - sl := by
        have h' : l < s.crows.length := h
        simp only [vec, ds, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simpa using h'), List.getElem?_map,
          List.getElem?_eq_getElem h']
        simp
      rw [e1, ← hl1 l h]; omega
    · have e1 : (s.vec G0 sl e).getD l 0 = s.mn G0 (s.C + e) sl := by
        simp only [vec, List.getD_eq_getElem?_getD]
        have hdl : (s.ds G0 (s.C + e) sl).length = s.C := by simp [ds, C]
        rw [List.getElem?_append_right (by rw [hdl]; omega), List.getElem?_replicate,
          if_pos (by rw [hdl]; omega)]
        rfl
      have := hdsm _ (hl2 l hl (by omega))
      rw [e1]; omega
  obtain ⟨lp, hlpS, hlpd⟩ := Stage.list_pick hok hlen S (fun l => s.xA (lc l) + q) hvec
  have hlp : ∀ l < s.C + e, (s.NN ≤ lp l ∧ lp l < s.b) ∧ lp l + s.xA (lc l) ∉ s.U G0 ∧
      lp l + s.xA (lc l) + q ∉ G := fun l hl => (memS l (lp l)).1 (hlpS l hl)
  -- the arm sums
  have notAS : ∀ v, (∀ i < s.r, v ≠ s.wA i) → (∀ i < s.r, v ≠ s.s1 i + q) →
      v < s.a + s.b + q → v ∉ s.AS q := by
    intro v h0 h1 h2 hv
    obtain ⟨i, hi, j, hj, he⟩ := s.mem_AS.1 hv
    have := s.asm_lo hF (q := q) hi hj
    obtain rfl | rfl | h3 : j = 0 ∨ j = 1 ∨ 2 ≤ j := by omega
    · exact h0 i hi (he ▸ this.1 rfl)
    · exact h1 i hi (he ▸ this.2.1 rfl)
    · have := (this.2.2 h3).1; omega
  have rootG : ∀ v, (∀ z ∈ G, z ≠ v) → v < s.NN → (∀ i < s.r, v ≠ s.wA i) → v ∉ G ∪ s.AS q := by
    intro v h0 h1 h2 hv
    rcases mem_union.1 hv with hv | hv
    · exact h0 v hv rfl
    · exact notAS v h2 (fun i hi => by have := (hF.w1 i hi).2.2.2.1; omega) (by have := hF.nb; omega) hv
  refine ⟨lp, ⟨fun k hk => (hF.x1 k hk).2.2.1, hlcN, fun j hj => ((hF.d1 j hj).1.trans_le hF.nb),
    fun j hj j' hj' e => hF.di hj hj' e, fun j hj => ?_, fun j hj i hi => (hF.d1 j hj).2.2 i hi,
    fun j hj l hl => ?_, fun i hi => (hF.y1 i hi).1.trans_le hF.nb,
    fun i hi i' hi' e => hF.yi hi hi' e, fun i hi => ?_, fun i hi l hl => ?_,
    fun i hi k hk => ?_, fun k hk => ?_, fun k hk k' hk' e => hF.xi hk hk' (by omega),
    fun k hk k' hk' e => hF.gi hk hk' (by unfold gA; omega), fun k hk => ?_,
    fun k hk l hl => ?_, fun l hl => (hlp l hl).1.2, fun l hl l' hl' e => ?_,
    fun l hl l' hl' e => ?_, fun l hl => ?_⟩, fun l hl => (hlp l hl).1.1⟩
  · exact rootG _ (fun z hz => (hG z hz).1 j hj) (hF.d1 j hj).1
      (fun i hi => (hF.w1 i hi).2.2.2.2.2.2.2.2.1 j hj)
  · have := (hF.d1 j hj).1; have := (hlp l hl).1.1; omega
  · exact rootG _ (fun z hz => (hG z hz).2.1 i hi) (hF.y1 i hi).1
      (fun i' hi' => (hF.w1 i' hi').2.2.2.2.2.2.2.2.2 i hi)
  · have := (hF.y1 i hi).1; have := (hlp l hl).1.1; omega
  · have := (hF.y1 i hi).1; have := (hF.x1 k hk).2.2.2.1; unfold gA at this; omega
  · have := (hF.x1 k hk).1; have := (hF.x1 k hk).2.1; omega
  · -- row sums
    have hx := hF.x1 k hk
    have hg : s.xA k + q + s.yA (s.pA k) = s.gA k + q := by unfold gA; omega
    rw [hg]
    intro hv
    rcases mem_union.1 hv with hv | hv
    · exact s.gd_nr (hG _ hv) hx.2.2.2.1 hx.2.2.2.2.1 (Or.inl ⟨k, hk, rfl⟩) rfl
    · refine notAS _ (fun i hi => ?_) (fun i hi => ?_) ?_ hv
      · have := (hF.w1 i hi).1; omega
      · have := hx.2.2.2.2.2 i hi; omega
      · have := hya k hk; have := hF.nb; unfold gA; omega
  · have h3 := (hlp l hl).2.1
    intro e
    exact h3 (s.mem_U (Or.inl ⟨k, hk, by unfold gA at *; omega⟩))
  · by_contra hne; exact (hlpd l hl l' hl' hne).1 e
  · by_contra hne; exact (hlpd l hl l' hl' hne).2 e
  · intro hv
    rcases mem_union.1 hv with hv | hv
    · exact (hlp l hl).2.2 (by rwa [Nat.add_assoc])
    · refine notAS _ (fun i hi => ?_) (fun i hi => ?_) ?_ hv
      · have := (hF.w1 i hi).1; have := (hlp l hl).1.1; omega
      · intro e
        exact (hlp l hl).2.1 (s.mem_U (Or.inr (Or.inl ⟨i, hi, by omega⟩)))
      · have := (hlp l hl).1.2; have := (hF.x1 _ (hlcN l hl)).2.1; omega

theorem AS_nil {q : ℕ} (h : s.r = 0) : s.AS q = ∅ := by
  unfold AS; rw [h]; simp

end Sk

/-- A gap skeleton: arm-free `s`, arms `(w, f, e, y)`. -/
structure S2 where
  s : Sk
  am : List (ℕ × ℕ × ℕ × ℕ)

namespace S2

variable (k : S2)

def n : ℕ := k.am.length
def w (i : ℕ) : ℕ := (k.am.getD i (0, 0, 0, 0)).1
def f (i : ℕ) : ℕ := (k.am.getD i (0, 0, 0, 0)).2.1
def e (i : ℕ) : ℕ := (k.am.getD i (0, 0, 0, 0)).2.2.1
def y (i : ℕ) : ℕ := (k.am.getD i (0, 0, 0, 0)).2.2.2
/-- Depth-one arm sum at `q = 0`. -/
def s1 (i : ℕ) : ℕ := k.w i + k.s.a + k.f i + k.e i
/-- The lower of the two top sums at `q = 0`. -/
def tp (i : ℕ) : ℕ := k.s.a + k.f i + k.y i
def s1l : List ℕ := (List.range k.n).map k.s1

/-- Arm positions at `q`: arm `i`, depth `j + 1`. -/
def ap (q i j : ℕ) : ℕ :=
  if j = 0 then k.w i else if j = 1 then k.s.a + k.f i + k.e i + q else if j = 2 then k.y i
  else k.s.a + k.f i + 1 - k.e i + q

def AS (q : ℕ) : Finset ℕ := ((range k.n) ×ˢ (range 4)).image fun p => asm (k.ap q) p.1 p.2

/-- The facts of a gap skeleton at lengths `(W, H)`, guards `G0`, slack `sl`, `ex` extra leaves. -/
structure F (G0 : List ℕ) (W H sl ex : ℕ) : Prop where
  hs : k.s.F (G0 ++ k.s1l) W H sl ex
  r0 : k.s.r = 0
  w1 : ∀ i < k.n, k.w i < k.s.NN ∧ (∀ j < k.s.t, k.s.dA j ≠ k.w i) ∧ ∀ j < k.s.L, k.s.yA j ≠ k.w i
  wi : Inj k.n k.w
  e1 : ∀ i < k.n, k.e i ≤ 1 ∧ k.s.a + k.f i + 2 ≤ W ∧ k.s.b ≤ k.y i ∧ k.y i < H ∧
    k.s.NN ≤ k.s1 i ∧ k.s1 i < k.s.a + k.s.b ∧ k.s1 i ∉ G0 ∧ k.tp i ∉ G0 ∧ k.tp i + 1 ∉ G0
  fi : ∀ i < k.n, ∀ i' < k.n, i ≠ i' → k.f i + 1 < k.f i' ∨ k.f i' + 1 < k.f i
  yi : Inj k.n k.y
  si : Inj k.n k.s1
  ti : ∀ i < k.n, ∀ i' < k.n, i ≠ i' → k.tp i + 1 < k.tp i' ∨ k.tp i' + 1 < k.tp i

/-- An admissible guard at `q`. -/
def Gd (G0 : List ℕ) (sl q z : ℕ) : Prop :=
  (∀ j < k.s.t, z ≠ k.s.dA j) ∧ (∀ i < k.s.L, z ≠ k.s.yA i) ∧ (∀ i < k.n, z ≠ k.w i) ∧
    (z < k.s.NN + q ∨ z - q ∈ G0 ∨ ((∀ m < k.s.N, z - q ≠ k.s.gA m) ∧
      (∀ i < k.n, z - q ≠ k.s1 i ∧ z - q ≠ k.tp i ∧ z - q ≠ k.tp i + 1) ∧
      (1 ≤ sl ∨ k.s.a + k.s.b ≤ z - q)))

theorem asm_val {q i j : ℕ} (he : k.e i ≤ 1) (hj : j < 4) :
    asm (k.ap q) i j = if j = 0 then k.w i else if j = 1 then k.s1 i + q
      else if j = 2 then k.tp i + k.e i + q else k.tp i + 1 - k.e i + q := by
  unfold asm ap s1 tp
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals simp
  all_goals omega

theorem asm2 {q i : ℕ} (he : k.e i ≤ 1) : asm (k.ap q) i 2 = k.tp i + k.e i + q := by
  rw [k.asm_val he (by norm_num)]; rfl

theorem asm3 {q i : ℕ} (he : k.e i ≤ 1) : asm (k.ap q) i 3 = k.tp i + 1 - k.e i + q := by
  rw [k.asm_val he (by norm_num)]; rfl

theorem mem_AS {q z : ℕ} : z ∈ k.AS q ↔ ∃ i < k.n, ∃ j < 4, asm (k.ap q) i j = z := by
  unfold AS
  simp only [mem_image, mem_product, mem_range, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, h⟩; exact ⟨i, hi, j, hj, h⟩
  · rintro ⟨i, hi, j, hj, h⟩; exact ⟨i, j, ⟨hi, hj⟩, h⟩

theorem s1_mem {i : ℕ} (hi : i < k.n) : k.s1 i ∈ k.s1l :=
  List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩

theorem gA_lt {G0 : List ℕ} {W H sl ex : ℕ} (hF : k.F G0 W H sl ex) {m : ℕ} (hm : m < k.s.N) :
    k.s.gA m < k.s.a + k.s.b := by
  have h1 := hF.hs.x1 m hm
  have h2 := (hF.hs.y1 _ h1.2.2.1).1
  have := hF.hs.nb
  unfold Sk.gA; omega

/-- The guards and arm sums are admissible for the arm-free skeleton with the depth-one sums
added to its guard list. -/
theorem gd_s {G0 : List ℕ} {W H sl ex : ℕ} (hF : k.F G0 W H sl ex) {q : ℕ} {G : Finset ℕ}
    (hG : ∀ z ∈ G, k.Gd G0 sl q z) : ∀ z ∈ G ∪ k.AS q, k.s.Gd (G0 ++ k.s1l) sl q z := by
  have r0 := hF.r0
  intro z hz
  rcases mem_union.1 hz with hz | hz
  · obtain ⟨h1, h2, -, h4⟩ := hG z hz
    refine ⟨h1, h2, fun i hi => absurd hi (by omega), ?_⟩
    rcases h4 with h | h | ⟨h5, -, h7⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (List.mem_append_left _ h))
    · refine Or.inr (Or.inr ⟨h5, fun i hi => absurd hi (by omega), ?_⟩)
      exact h7
  · obtain ⟨i, hi, j, hj, rfl⟩ := k.mem_AS.1 hz
    obtain ⟨hw, hwd, hwy⟩ := hF.w1 i hi
    obtain ⟨he, -, -, -, hs1, -⟩ := hF.e1 i hi
    have nb := hF.hs.nb
    have hdN : ∀ j < k.s.t, k.s.dA j < k.s.NN := fun j hj => (hF.hs.d1 j hj).1
    have hyN : ∀ j < k.s.L, k.s.yA j < k.s.NN := fun j hj => (hF.hs.y1 j hj).1
    have htp : k.s.a + k.s.b ≤ k.tp i := by
      have := (hF.e1 i hi).2.2.1; unfold tp; omega
    rw [k.asm_val he hj]
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    · simp only [if_true]
      exact ⟨fun j hj e => hwd j hj e.symm, fun j hj e => hwy j hj e.symm,
        fun i hi => absurd hi (by omega), Or.inl (by omega)⟩
    · simp only [show (1 : ℕ) ≠ 0 by omega, if_true, if_false]
      refine ⟨fun j hj e => by have := hdN j hj; omega, fun j hj e => by have := hyN j hj; omega,
        fun i hi => absurd hi (by omega), Or.inr (Or.inl (List.mem_append_right _ ?_))⟩
      rw [Nat.add_sub_cancel]; exact k.s1_mem hi
    all_goals
      simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 0 by omega,
        show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, if_true, if_false]
      refine ⟨fun j hj e => by have := hdN j hj; omega, fun j hj e => by have := hyN j hj; omega,
        fun i hi => absurd hi (by omega), Or.inr (Or.inr ⟨fun m hm e => ?_,
          fun i hi => absurd hi (by omega), Or.inr (by omega)⟩)⟩
      have := k.gA_lt hF hm; omega

theorem cnt_s {G0 : List ℕ} {W H sl ex : ℕ} (hF : k.F G0 W H sl ex) {q : ℕ} {G : Finset ℕ}
    (hG1 : #(G.filter fun z => k.s.NN + q ≤ z ∧ z - q ∉ G0 ∧ z < k.s.a + k.s.b + q) ≤ sl) :
    #((G ∪ k.AS q).filter fun z => k.s.NN + q ≤ z ∧ z - q ∉ G0 ++ k.s1l ∧
      z < k.s.a + k.s.b + q) ≤ sl := by
  refine le_trans (card_le_card fun z hz => ?_) hG1
  simp only [mem_filter, mem_union] at hz ⊢
  obtain ⟨hz | hz, h1, h2, h3⟩ := hz
  · exact ⟨hz, h1, fun h => h2 (List.mem_append_left _ h), h3⟩
  · exfalso
    obtain ⟨i, hi, j, hj, rfl⟩ := k.mem_AS.1 hz
    obtain ⟨hw, -⟩ := hF.w1 i hi
    obtain ⟨he, -, hyb, -, hs1, -⟩ := hF.e1 i hi
    rw [k.asm_val he hj] at h1 h2 h3
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    · simp at h1; omega
    · simp only [show (1 : ℕ) ≠ 0 by omega, if_true, if_false, Nat.add_sub_cancel] at h2
      exact h2 (List.mem_append_right _ (k.s1_mem hi))
    · simp at h3; unfold tp at h3; omega
    · simp at h3; unfold tp at h3; omega

/-- The arm facts of `arms_glue`. -/
theorem arms {G0 : List ℕ} {W H sl ex : ℕ} (hF : k.F G0 W H sl ex) (q : ℕ) (G : Finset ℕ)
    (hG : ∀ z ∈ G, k.Gd G0 sl q z) :
    (∀ i < k.n, ∀ j < 4, j % 2 = 1 → q + k.s.a ≤ k.ap q i j ∧ q + 1 ≤ k.ap q i j ∧
      k.ap q i j < q + W) ∧
    (∀ i < k.n, ∀ j < 4, j % 2 = 0 → k.ap q i j < H) ∧
    (∀ i < k.n, k.ap q i 0 = k.w i ∧ k.ap q i 2 = k.y i) ∧
    (∀ i < k.n, ∀ j < 4, ∀ i' < k.n, ∀ j' < 4, j % 2 = j' % 2 → k.ap q i j = k.ap q i' j' →
      i = i' ∧ j = j') ∧
    (∀ i < k.n, ∀ j < 4, ∀ i' < k.n, ∀ j' < 4, asm (k.ap q) i j = asm (k.ap q) i' j' →
      i = i' ∧ j = j') ∧
    (∀ i < k.n, ∀ j < 4, asm (k.ap q) i j ∉ G) ∧
    (∀ i < k.n, ∀ j < 4, asm (k.ap q) i j ∈ k.AS q) := by
  have a1 := hF.hs.a1; have nb := hF.hs.nb
  refine ⟨fun i hi j hj ho => ?_, fun i hi j hj ho => ?_, fun i hi => ⟨by simp [ap], by simp [ap]⟩,
    fun i hi j hj i' hi' j' hj' hp e => ?_, fun i hi j hj i' hi' j' hj' e => ?_,
    fun i hi j hj hz => ?_, fun i hi j hj => k.mem_AS.2 ⟨i, hi, j, hj, rfl⟩⟩
  · obtain ⟨he, hfW, -⟩ := hF.e1 i hi
    unfold ap
    obtain rfl | rfl : j = 1 ∨ j = 3 := by omega
    all_goals simp
    all_goals omega
  · have hw := (hF.w1 i hi).1
    have bH := hF.hs.bH; have r0 := hF.r0
    obtain ⟨-, -, -, hyH, -⟩ := hF.e1 i hi
    unfold ap
    obtain rfl | rfl : j = 0 ∨ j = 2 := by omega
    all_goals simp
    all_goals omega
  · obtain ⟨he, -, hyb, -⟩ := hF.e1 i hi
    obtain ⟨he', -, hyb', -⟩ := hF.e1 i' hi'
    have hw := (hF.w1 i hi).1; have hw' := (hF.w1 i' hi').1
    unfold ap at e
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals obtain rfl | rfl | rfl | rfl : j' = 0 ∨ j' = 1 ∨ j' = 2 ∨ j' = 3 := by omega
    all_goals simp at e hp
    all_goals first
      | exact ⟨hF.wi hi hi' e, rfl⟩
      | exact ⟨hF.yi hi hi' e, rfl⟩
      | omega
      | (by_cases hii : i = i'
         · subst hii; omega
         · rcases hF.fi i hi i' hi' hii with h | h <;> omega)
  · obtain ⟨he, -, hyb, -, hs1, hs2, -⟩ := hF.e1 i hi
    obtain ⟨he', -, hyb', -, hs1', hs2', -⟩ := hF.e1 i' hi'
    have hw := (hF.w1 i hi).1; have hw' := (hF.w1 i' hi').1
    have ht : k.s.a + k.s.b ≤ k.tp i := by unfold tp; omega
    have ht' : k.s.a + k.s.b ≤ k.tp i' := by unfold tp; omega
    rw [k.asm_val he hj, k.asm_val he' hj'] at e
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals obtain rfl | rfl | rfl | rfl : j' = 0 ∨ j' = 1 ∨ j' = 2 ∨ j' = 3 := by omega
    all_goals simp at e
    all_goals first
      | exact ⟨hF.wi hi hi' e, rfl⟩
      | exact ⟨hF.si hi hi' (by omega), rfl⟩
      | omega
      | (by_cases hii : i = i'
         · subst hii; omega
         · rcases hF.ti i hi i' hi' hii with h | h <;> omega)
  · obtain ⟨he, -, hyb, -, hs1, -, hs1G, htG, ht1G⟩ := hF.e1 i hi
    have ht : k.s.a + k.s.b ≤ k.tp i := by unfold tp; omega
    obtain ⟨-, -, hzw, h4⟩ := hG _ hz
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    · rw [k.asm_val he hj] at hzw; simp at hzw; exact hzw i hi rfl
    · rw [k.asm_val he hj] at h4
      simp only [show (1 : ℕ) ≠ 0 by omega, if_true, if_false, Nat.add_sub_cancel] at h4
      rcases h4 with h | h | ⟨-, h, -⟩
      · omega
      · exact hs1G h
      · exact (h i hi).1 rfl
    · rw [k.asm2 he, Nat.add_sub_cancel] at h4
      rcases h4 with h | h | ⟨-, h, -⟩
      · have := hF.hs.nb; omega
      · rcases (show k.e i = 0 ∨ k.e i = 1 by omega) with h0 | h0 <;> rw [h0] at h
        · exact htG h
        · exact ht1G h
      · rcases (show k.e i = 0 ∨ k.e i = 1 by omega) with h0 | h0 <;> rw [h0] at h
        · exact (h i hi).2.1 rfl
        · exact (h i hi).2.2 rfl
    · rw [k.asm3 he, Nat.add_sub_cancel] at h4
      rcases h4 with h | h | ⟨-, h, -⟩
      · have := hF.hs.nb; omega
      · rcases (show k.e i = 0 ∨ k.e i = 1 by omega) with h0 | h0 <;> rw [h0] at h
        · exact ht1G (by simpa using h)
        · exact htG (by simpa using h)
      · rcases (show k.e i = 0 ∨ k.e i = 1 by omega) with h0 | h0 <;> rw [h0] at h
        · exact (h i hi).2.2 (by omega)
        · exact (h i hi).2.1 (by omega)

end S2

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

/-- **A gap skeleton places the piece** of the short tree and the `P` members `W` (one arm each)
at `q`, for every admissible guard set whose leaf-removing guards fit the slack. -/
theorem fitS2 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {W : Finset V}
    (hW : W ⊆ memb T u) (hP : ∀ x ∈ W, isP T x) (s : Sk) (am : List (ℕ × ℕ × ℕ × ℕ))
    {G0 : List ℕ} {Wl Hl sl e : ℕ}
    (hF : (⟨s, am⟩ : S2).F G0 Wl Hl sl e) (ht : s.tchk = true) (hr : am.length = #W)
    (htl : tLv T u = s.t) (hty : (pars T u).val.map (tyT T) = (s.tys : Multiset (ℕ × ℕ)))
    (hD : #(fLv T u) = #(cents T u) + e)
    (q : ℕ) (G : Finset ℕ)
    (hG1 : #(G.filter fun z => s.NN + q ≤ z ∧ z - q ∉ G0 ∧ z < s.a + s.b + q) ≤ sl)
    (hG : ∀ z ∈ G, (⟨s, am⟩ : S2).Gd G0 sl q z) :
    ∃ pos, FitQ T.par col (piece T u W) u q G Wl Hl pos := by
  set k : S2 := ⟨s, am⟩ with hk
  have hFs : s.F (G0 ++ k.s1l) Wl Hl sl e := hF.hs
  simp only [Sk.tchk, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨hks, hts⟩ := ht
  rw [← Sk.keys_eq] at hks
  rw [← Sk.tys_eq] at hts
  -- parents
  have hPe : IsEnum (pars T u) (arP T u) := enumOf_enum _ _
  have hPm : ∀ v ∈ pars T u, ∀ w ∈ pars T u, toLex (tyT T v) < toLex (tyT T w) →
      arP T u v < arP T u w := fun v hv w hw h => enumOf_lt hv hw h
  have hMP : (pars T u).val.map (fun c => toLex (tyT T c)) = ((s.tys.map toLex : List _) : Multiset _) := by
    rw [← Multiset.map_coe, ← hty, Multiset.map_map]; rfl
  have htysl : s.tys.length = s.L := by simp [Sk.tys]
  have hcP : #(pars T u) = s.L := by
    have := congrArg Multiset.card hty
    simp only [Multiset.card_map, Multiset.coe_card, htysl] at this
    exact this
  have hPk : ∀ p ∈ pars T u, arP T u p < s.L ∧ s.tyA (arP T u p) = tyT T p := by
    intro p hp
    obtain ⟨h1, h2⟩ := key_at hPe hPm hts hMP hp
    simp only [List.length_map, htysl] at h1
    refine ⟨h1, ?_⟩
    simp only [List.getElem_map, Sk.tys, List.getElem_range] at h2
    exact toLex_inj.1 h2
  -- grandchildren
  have hGe : IsEnum (gS T u) (arG T u) := enumOf_enum _ _
  have hGm : ∀ v ∈ gS T u, ∀ w ∈ gS T u, 2 * arP T u (T.par v) + flg T v <
      2 * arP T u (T.par w) + flg T w → arG T u v < arG T u w := fun v hv w hw h => enumOf_lt hv hw h
  have hkey : ∀ k < s.N, s.key k < 2 * s.L := fun k hk => by
    have := (hFs.x1 k hk).2.2.1; unfold Sk.key; split_ifs <;> omega
  have hMG : (gS T u).val.map (fun g => 2 * arP T u (T.par g) + flg T g) = (s.keys : Multiset ℕ) := by
    ext x
    rw [Multiset.count_map, Multiset.coe_count]
    by_cases hx : x / 2 < s.L
    · obtain ⟨p, hp, hpx⟩ := hPe.surj (hcP ▸ hx)
      have hset : (gS T u).val.filter (fun g => x = 2 * arP T u (T.par g) + flg T g) =
          ((T.ch p).filter fun g => flg T g = x % 2).val := by
        rw [← Finset.filter_val]
        congr 1
        ext g
        simp only [mem_filter]
        constructor
        · rintro ⟨hg, hgx⟩
          obtain ⟨hpg, hgc, -⟩ := gS_par T hg
          have := flg_le T g
          have he : arP T u (T.par g) = arP T u p := by omega
          have := hPe.inj _ hpg _ hp he
          rw [← this]; exact ⟨hgc, by omega⟩
        · rintro ⟨hg, hgx⟩
          refine ⟨pars_gS T hp hg, ?_⟩
          rw [ch_par T hg]; have := flg_le T g; omega
      rw [hset]
      show #((T.ch p).filter fun g => flg T g = x % 2) = s.keys.count x
      have h1 := congrArg Prod.fst (hPk p hp).2
      have h2 := congrArg Prod.snd (hPk p hp).2
      simp only [Sk.tyA, tyT] at h1 h2
      have hx2 : x = 2 * arP T u p + x % 2 := by omega
      rcases Nat.mod_two_eq_zero_or_one x with h0 | h0
      · have e1 : ((T.ch p).filter fun g => flg T g = x % 2) = (T.ch p).filter fun g => T.ch g = ∅ := by
          ext g; simp only [mem_filter, flg, h0]; split_ifs with h <;> simp [h]
        rw [e1, ← h1, hx2, h0, add_zero]
      · have e1 : ((T.ch p).filter fun g => flg T g = x % 2) = (T.ch p).filter fun g => T.ch g ≠ ∅ := by
          ext g; simp only [mem_filter, flg, h0]; split_ifs with h <;> simp [h]
        rw [e1, ← h2, hx2, h0]
    · have e1 : (gS T u).val.filter (fun g => x = 2 * arP T u (T.par g) + flg T g) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro g hg
        have := (hPk _ (gS_par T hg).1).1; have := flg_le T g; omega
      have e2 : s.keys.count x = 0 := by
        rw [List.count_eq_zero]
        intro hm
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hm
        have := hkey k (List.mem_range.1 hk); omega
      rw [e1, e2]; rfl
  have hkl : s.keys.length = s.N := by simp [Sk.keys]
  have hGk : ∀ g ∈ gS T u, arG T u g < s.N ∧ s.pA (arG T u g) = arP T u (T.par g) ∧
      (s.cA (arG T u g) = true ↔ T.ch g ≠ ∅) := by
    intro g hg
    obtain ⟨h1, h2⟩ := key_at hGe hGm hks hMG hg
    rw [hkl] at h1
    simp only [Sk.keys, List.getElem_map, List.getElem_range, Sk.key] at h2
    have hf := flg_le T g
    have hfl : (if s.cA (arG T u g) then 1 else 0) = flg T g := by split_ifs at h2 ⊢ <;> omega
    refine ⟨h1, by split_ifs at h2 <;> omega, ⟨fun hc h0 => ?_, fun h0 => ?_⟩⟩
    · rw [hc] at hfl; simp [flg, h0] at hfl
    · by_contra hc
      rw [Bool.not_eq_true] at hc
      rw [hc] at hfl; simp [flg, h0] at hfl
  -- centres
  have hC : s.C = #(cents T u) := by
    have := congrArg (Multiset.countP (fun x => x % 2 = 1)) hMG
    rw [Multiset.countP_map, Multiset.coe_countP] at this
    have e1 : (gS T u).val.filter (fun g => (2 * arP T u (T.par g) + flg T g) % 2 = 1) =
        (cents T u).val := by
      rw [cents, Finset.filter_val]
      refine Multiset.filter_congr fun g _ => ?_
      unfold flg; split_ifs with h <;> simp [h] <;> omega
    have e2 : s.keys.countP (fun x => decide (x % 2 = 1)) = s.C := by
      simp only [Sk.keys, List.countP_map, Sk.C, Sk.crows, ← List.countP_eq_length_filter]
      refine List.countP_congr fun k _ => ?_
      simp only [Function.comp, Sk.key]
      split_ifs with h <;> simp [h] <;> omega
    rw [e1, e2] at this
    exact this.symm
  -- leaves
  have hcr : ∀ g ∈ cents T u, arG T u g ∈ s.crows := fun g hg => by
    obtain ⟨hg1, hg2⟩ := mem_filter.1 hg
    obtain ⟨h1, -, h3⟩ := hGk g hg1
    exact List.mem_filter.2 ⟨List.mem_range.2 h1, h3.2 hg2⟩
  have hidx : ∀ g ∈ cents T u, s.crows.idxOf (arG T u g) < s.C ∧
      s.crows.getD (s.crows.idxOf (arG T u g)) 0 = arG T u g := fun g hg => by
    have hl := List.idxOf_lt_length_of_mem (hcr g hg)
    refine ⟨hl, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some, List.getElem_idxOf hl]
  have hreps : #((fLv T u).filter fun x => x = arRep T (T.par x)) = #(cents T u) := by
    refine card_bij (fun x _ => T.par x) (fun x hx => fLv_cent T (mem_filter.1 hx).1)
      (fun x hx y hy h => ?_) (fun g hg => ?_)
    · rw [(mem_filter.1 hx).2, (mem_filter.1 hy).2, h]
    · have hm := arRep_mem T (mem_filter.1 hg).2
      refine ⟨arRep T g, mem_filter.2 ⟨?_, ?_⟩, ch_par T hm⟩
      · rw [fLv_eq]; exact mem_biUnion.2 ⟨g, hg, hm⟩
      · rw [ch_par T hm]
  have hNR : #(arNR T u) = e := by
    have := card_filter_add_card_filter_not (s := fLv T u) (fun x => x = arRep T (T.par x))
    have e1 : #((fLv T u).filter fun x => ¬ x = arRep T (T.par x)) = #(arNR T u) := rfl
    omega
  have hXe : IsEnum (arNR T u) (arX T u) := enumOf_enum _ _
  have hL : ∀ x ∈ fLv T u, arL T s u x < s.C + e ∧ arLc T s u (arL T s u x) = arG T u (T.par x) := by
    intro x hx
    have hg := fLv_cent T hx
    by_cases hxr : x = arRep T (T.par x)
    · obtain ⟨h1, h2⟩ := hidx _ hg
      simp only [arL, if_pos hxr]
      refine ⟨by omega, ?_⟩
      simp only [arLc, if_pos h1]; exact h2
    · have hxN : x ∈ arNR T u := mem_filter.2 ⟨hx, hxr⟩
      have := hXe.lt x hxN
      simp only [arL, if_neg hxr]
      refine ⟨by omega, ?_⟩
      simp only [arLc, if_neg (show ¬ (s.C + arX T u x < s.C) by omega), Nat.add_sub_cancel_left,
        finv_e hXe u hxN]
  have hLi : ∀ x ∈ fLv T u, ∀ y ∈ fLv T u, arL T s u x = arL T s u y → x = y := by
    intro x hx y hy hxy
    have hgx := fLv_cent T hx
    have hgy := fLv_cent T hy
    by_cases hxr : x = arRep T (T.par x) <;> by_cases hyr : y = arRep T (T.par y)
    · simp only [arL, if_pos hxr, if_pos hyr] at hxy
      have e1 := (hidx _ hgx).2
      rw [hxy, (hidx _ hgy).2] at e1
      have := hGe.inj _ (mem_filter.1 hgy).1 _ (mem_filter.1 hgx).1 e1
      rw [hxr, hyr, this]
    · have := (hidx _ hgx).1
      simp only [arL, if_pos hxr, if_neg hyr] at hxy; omega
    · have := (hidx _ hgy).1
      simp only [arL, if_neg hxr, if_pos hyr] at hxy; omega
    · simp only [arL, if_neg hxr, if_neg hyr] at hxy
      exact hXe.inj x (mem_filter.2 ⟨hx, hxr⟩) y (mem_filter.2 ⟨hy, hyr⟩) (by omega)
  have hl1 : ∀ l < s.C, arLc T s u l = s.crows.getD l 0 := fun l hl => by simp [arLc, hl]
  have hl2 : ∀ l < s.C + e, s.C ≤ l → arLc T s u l ∈ s.crows := by
    intro l hl hCl
    simp only [arLc, if_neg (show ¬ l < s.C by omega)]
    obtain ⟨hm, -⟩ := finv_spec hXe u (r := l - s.C) (by omega)
    exact hcr _ (fLv_cent T (mem_filter.1 hm).1)
  obtain ⟨lp, hlay, hlpN⟩ := s.core2N hFs q (G ∪ k.AS q) (k.cnt_s hF hG1) (k.gd_s hF hG) rfl hl1 hl2
  rw [s.AS_nil hF.r0, union_empty] at hlay
  have hDe : IsEnum (dLv T u) (oD T u) := enumOf_enum _ _
  have hdl : #(dLv T u) = s.t := by rw [← htl]; rfl
  obtain ⟨p0, hp0, hNe, -⟩ := bridge T col hcol u hlay (oD T u) (arP T u) (arG T u) (arL T s u)
    (fun v hv => hdl ▸ hDe.lt v hv) hDe.inj (fun v hv => (hPk v hv).1) hPe.inj
    (fun w hw => ⟨(hGk w hw).1, (hGk w hw).2.1⟩) hGe.inj hL hLi
  obtain ⟨hA, hU⟩ := arms_P T col hcol u (W0 := ∅) (W := W) (empty_subset _) hW
    (disjoint_empty_left _) hP
  have hS := piece_isPiece T col hcol u (empty_subset (memb T u))
  have hp1 : FitQ T.par col (piece T u ∅) u q (G ∪ k.AS q) s.a s.b p0 := by
    rw [piece_empty]; exact hp0
  have hn : k.n = #W := hr
  obtain ⟨h1, h2, hap, hinj, hsinj, hZ, hAS⟩ := k.arms hF q G hG
  rw [hn] at h1 h2 hap hinj hsinj hZ hAS
  have e1 : k.s = s := rfl
  simp only [e1] at h1
  have hposH : ∀ v ∈ piece T u ∅, ∀ i < #W, ∀ j < 4, (col v = col u ↔ j % 2 = 1) →
      p0 v ≠ k.ap q i j := by
    intro v hv i hi j hj hcj
    by_cases ho : j % 2 = 1
    · have hcv := hcj.2 ho
      have := (h1 i hi j hj ho).1
      by_cases hvu : v = u
      · rw [hvu, hp1.root]; have := (h1 i hi j hj ho).2.1; omega
      · have := (hp1.mid v hv hcv hvu).2; omega
    · have hcv : col v ≠ col u := fun h => ho (hcj.1 h)
      have hv' : v ∈ shortT T u := by rwa [piece_empty] at hv
      have hi' : i < k.n := by rw [hn]; exact hi
      obtain rfl | rfl : j = 0 ∨ j = 2 := by omega
      · rw [(hap i hi).1]
        obtain ⟨hw, hwd, hwy⟩ := hF.w1 i hi'
        rw [e1] at hw
        refine hNe _ ⟨fun j hj => hwd j hj, fun j hj => hwy j hj, fun l hl e => ?_⟩ v hv' hcv
        have := hlpN l hl; omega
      · rw [(hap i hi).2]
        have hyb := (hF.e1 i hi').2.2.1
        rw [e1] at hyb
        refine hNe _ ⟨fun j hj e => ?_, fun j hj e => ?_, fun l hl e => ?_⟩ v hv' hcv
        · have := hlay.dl_lt j hj; omega
        · have := hlay.yp_lt j hj; omega
        · have := hlay.lp_lt l hl; omega
  obtain ⟨pos, hpos, -, -⟩ := arms_glue T.par col hS hA
    ((hp1.mono (by have := hFs.aW; omega) (by have := hFs.bH; omega)).anti subset_union_left)
    (k.ap q) (fun i hi j hj ho => ⟨(h1 i hi j hj ho).2.1, (h1 i hi j hj ho).2.2⟩) h2 hinj
    hposH hsinj
    (fun v hv hvu i hi j hj h => hp1.avoid v hv hvu (h ▸ mem_union_right _ (hAS i hi j hj))) hZ
  refine ⟨pos, ?_⟩
  rw [hU, empty_union] at hpos
  exact hpos

end Tree

end SevenFifths
