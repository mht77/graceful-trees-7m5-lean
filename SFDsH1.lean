import SFDsHigh

/-!
# Two parents with one-leaf centres, virtual widths (`high.tex` Theorem 1 at `a = b = 0`, `d = 1`)

Tuple `(0, 2, 2, 0, 0, 0, t)`. Core at `(3 + k, 4 + k)` for `k ≥ 1` guards, `0` not a guard
(rule of `work/desc/hs1c.py`): parents `0` and `w` (least positive non-guard), `p` the largest
non-guard `≠ w` in `[q+1, M]` under `0`, any admissible `c` under `w`, leaves from
`[1, k+4) \ {w}` by counting. Two guard sets (`F`, `F2`) get explicit layouts.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

namespace H1

theorem win (P G E : Finset ℕ) (x : ℕ) :
    #P + #(G.filter (fun g => g ∉ P.image (x + ·))) ≤
      #(P.filter (fun y => x + y ∉ G ∧ x + y ∉ E)) + #G +
        #(E.filter (fun s => s ∈ P.image (x + ·))) := by
  classical
  have hsub : P ⊆ P.filter (fun y => x + y ∉ G ∧ x + y ∉ E) ∪ P.filter (fun y => x + y ∈ G) ∪
      P.filter (fun y => x + y ∈ E) := fun y hy => by
    simp only [mem_union, mem_filter]; tauto
  have h1 : #(P.filter (fun y => x + y ∈ G)) ≤ #(G.filter (fun g => g ∈ P.image (x + ·))) :=
    card_le_card_of_injOn (x + ·) (fun y hy => by
      simp only [coe_filter, Set.mem_ofPred_eq, mem_image] at hy ⊢
      exact ⟨hy.2, y, hy.1, rfl⟩) (fun a _ b _ h => by simpa using h)
  have h2 : #(P.filter (fun y => x + y ∈ E)) ≤ #(E.filter (fun s => s ∈ P.image (x + ·))) :=
    card_le_card_of_injOn (x + ·) (fun y hy => by
      simp only [coe_filter, Set.mem_ofPred_eq, mem_image] at hy ⊢
      exact ⟨hy.2, y, hy.1, rfl⟩) (fun a _ b _ h => by simpa using h)
  have h3 := card_filter_add_card_filter_not (s := G) (fun g => g ∈ P.image (x + ·))
  have := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  omega

theorem pickAB {A B : Finset ℕ} {s t : ℕ} (hst : s ≠ t)
    (h : (2 ≤ #A ∧ 2 ≤ #B) ∨ (3 ≤ #A ∧ 1 ≤ #B)) :
    ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ a + s ≠ b + t := by
  classical
  rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · rcases lt_or_gt_of_ne hst with h | h
    · exact Spd.pick2 hA hB h
    · obtain ⟨b, hb, a, ha, hne, hs⟩ := Spd.pick2 hB hA h
      exact ⟨a, ha, b, hb, fun e => hne e.symm, fun e => hs e.symm⟩
  · obtain ⟨b, hb⟩ := card_pos.1 hB
    by_contra hn
    push_neg at hn
    have hsub : A ⊆ {b} ∪ A.filter (fun a => a + s = b + t) := fun a ha => by
      by_cases e : a = b
      · exact mem_union_left _ (mem_singleton.2 e)
      · exact mem_union_right _ (mem_filter.2 ⟨ha, hn a ha b hb e⟩)
    have h1 : #(A.filter (fun a => a + s = b + t)) ≤ 1 :=
      card_le_one.2 fun x hx y hy => by simp only [mem_filter] at hx hy; omega
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_singleton] at this
    omega

theorem card_pair (p w c : ℕ) (S : Finset ℕ) (hS : ∀ s ∈ S, c < s) :
    #(({p, w} : Finset ℕ).filter (· ∈ S)) ≤ (if c < p then 1 else 0) + (if c < w then 1 else 0) := by
  classical
  by_cases h1 : c < p <;> by_cases h2 : c < w <;> simp only [h1, h2, if_true, if_false]
  · exact (card_le_card (filter_subset _ _)).trans (card_insert_le _ _)
  · have : ({p, w} : Finset ℕ).filter (· ∈ S) ⊆ {p} := fun s hs => by
      simp only [mem_filter, mem_insert, mem_singleton] at hs
      rcases hs with ⟨rfl | rfl, h⟩
      · simp
      · exact absurd (hS _ h) h2
    exact (card_le_card this).trans (by simp)
  · have : ({p, w} : Finset ℕ).filter (· ∈ S) ⊆ {w} := fun s hs => by
      simp only [mem_filter, mem_insert, mem_singleton] at hs
      rcases hs with ⟨rfl | rfl, h⟩
      · exact absurd (hS _ h) h1
      · simp
    exact (card_le_card this).trans (by simp)
  · have : ({p, w} : Finset ℕ).filter (· ∈ S) = ∅ := filter_eq_empty_iff.2 fun s hs h => by
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact h1 (hS _ h)
      · exact h2 (hS _ h)
    rw [this]; simp

/-- Guards outside the window `x + P` with `P ⊆ [1, H) \ {w}`: below `x`, from `x + H`, and `x + w`. -/
theorem out3 (G P : Finset ℕ) (x w H : ℕ) (hw : 0 < w ∧ w < H)
    (hP : ∀ y ∈ P, 1 ≤ y ∧ y < H ∧ y ≠ w) :
    #(G.filter (· ≤ x)) + #(G.filter (x + H ≤ ·)) + (if x + w ∈ G then 1 else 0) ≤
      #(G.filter (fun g => g ∉ P.image (x + ·))) := by
  classical
  have e3 : #(G.filter (· = x + w)) = if x + w ∈ G then 1 else 0 := by
    rw [filter_eq']; split_ifs <;> simp
  have d1 : Disjoint (G.filter (· ≤ x)) (G.filter (x + H ≤ ·)) :=
    disjoint_left.2 fun g h1 h2 => by simp only [mem_filter] at h1 h2; omega
  have d2 : Disjoint (G.filter (· ≤ x) ∪ G.filter (x + H ≤ ·)) (G.filter (· = x + w)) :=
    disjoint_left.2 fun g h1 h2 => by simp only [mem_union, mem_filter] at h1 h2; omega
  have hs : G.filter (· ≤ x) ∪ G.filter (x + H ≤ ·) ∪ G.filter (· = x + w) ⊆
      G.filter (fun g => g ∉ P.image (x + ·)) := fun g hg => by
    simp only [mem_union, mem_filter] at hg
    refine mem_filter.2 ⟨by tauto, fun hi => ?_⟩
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hi
    have := hP y hy
    omega
  have := card_le_card hs
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1, e3] at this
  exact this

theorem img_mem {P : Finset ℕ} {x g : ℕ} (h : g ∈ P.image (x + ·)) : ∃ y ∈ P, x + y = g := by
  simpa using h

set_option maxHeartbeats 4000000 in
/-- **The core** (`0 ∉ G`, `G ≠ ∅`): lengths `(3 + k, 4 + k)`. -/
theorem core1 (q : ℕ) (G : Finset ℕ) (h0 : 0 ∉ G) (hne : G.Nonempty) :
    ∃ yp xp lp, Lay2 q G (3 + #G) (4 + #G) 0 2 2 2 id id (fun _ => 0) yp xp lp := by
  classical
  set k := #G with hk
  have hk1 : 1 ≤ k := card_pos.2 hne
  have hex : ∃ n, 0 < n ∧ n ∉ G := by
    refine ⟨G.sup id + 1, by omega, fun h => ?_⟩
    have := Finset.le_sup (f := id) h; simp only [id] at this; omega
  set w := Nat.find hex with hwdef
  have hw : 0 < w ∧ w ∉ G := Nat.find_spec hex
  have hlow : ∀ n, 0 < n → n < w → n ∈ G := fun n h1 h2 => by
    have := Nat.find_min hex h2
    by_contra h; exact this ⟨h1, h⟩
  have glw : ∀ x, w ≤ x + 1 → w - 1 ≤ #(G.filter (· ≤ x)) := fun x hx => by
    have : Ico 1 w ⊆ G.filter (· ≤ x) := fun n hn => by
      simp only [mem_Ico] at hn; exact mem_filter.2 ⟨hlow n (by omega) hn.2, by omega⟩
    have := card_le_card this; rw [Nat.card_Ico] at this; omega
  have hGk : ∀ x, #(G.filter (· ≤ x)) ≤ k := fun x => card_filter_le _ _
  have hwk : w ≤ k + 1 := by have := glw w (by omega); have := hGk w; omega
  -- the two explicit families
  by_cases hF : G = Ico (q + 2) (q + k + 2)
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · refine ⟨_, _, _, Spd.mk (p0 := 0) (p1 := k + 2) (x0 := 1) (x1 := k + 2) (y0 := k + 3)
        (y1 := 1) ⟨by simp <;> omega, by omega, by omega, by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega, by omega⟩ (by simp <;> omega) ?_⟩
      rw [hF]; simp only [mem_Ico]; omega
    · refine ⟨_, _, _, Spd.mk (p0 := 0) (p1 := 1) (x0 := q + 1) (x1 := q + 1 + k) (y0 := k + 2)
        (y1 := k + 3) ⟨by simp <;> omega, by omega, by omega, by omega, by omega⟩
        ⟨by omega, by omega, by omega, by omega, by omega⟩ (by simp <;> omega) ?_⟩
      rw [hF]; simp only [mem_Ico]; omega
  by_cases hF2 : G = Ico (q + k + 4) (q + 2 * k + 4)
  · refine ⟨_, _, _, Spd.mk (p0 := 0) (p1 := k) (x0 := q + k + 2) (x1 := q + 1) (y0 := k + 3)
      (y1 := k + 2) ⟨by simp <;> omega, by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega, by omega, by omega⟩ (by simp <;> omega) ?_⟩
    rw [hF2]; simp only [mem_Ico]; omega
  set M := q + 2 + k with hM
  set H := k + 4 with hH
  -- the centre `p` under the parent `0`
  set Sp := (Icc (q + 1) M).filter (fun x => x ∉ G ∧ x ≠ w) with hSp
  have cSp : Sp.Nonempty := by
    have h1 : Icc (q + 1) M ⊆ Sp ∪ (Icc (q + 1) M).filter (· ∈ G) ∪ {w} := fun x hx => by
      by_cases a : x ∈ G
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hx, a⟩))
      by_cases b : x = w
      · exact mem_union_right _ (mem_singleton.2 b)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hx, a, b⟩))
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    have h3 : #((Icc (q + 1) M).filter (· ∈ G)) ≤ k := card_le_card fun x hx => (mem_filter.1 hx).2
    rw [Nat.card_Icc, card_singleton] at h2
    exact card_pos.1 (by omega)
  set p := Sp.max' cSp with hpdef
  have hpS : p ∈ Sp := max'_mem _ _
  simp only [hSp, mem_filter, mem_Icc] at hpS
  obtain ⟨⟨hp1, hp2⟩, hpG, hpw⟩ := hpS
  have hwp : w < p := by
    by_contra hn
    exact hpG (hlow p (by omega) (by omega))
  have f1 : ∀ x, p < x → x ≤ M → x ∈ G := fun x h1 h2 => by
    by_contra hx
    have : x ∈ Sp := mem_filter.2 ⟨mem_Icc.2 ⟨by omega, h2⟩, hx, by omega⟩
    have := le_max' Sp x this
    omega
  -- the centre `c` under the parent `w`
  set Sc := (Icc (q + 1) M).filter (fun x => x ≠ p ∧ x + w ∉ G ∧ x + w ≠ p) with hSc
  have cSc : Sc.Nonempty := by
    by_contra hE
    rw [not_nonempty_iff_eq_empty] at hE
    set T := ((Icc (q + 1) M).erase p).filter (fun x => x + w ≠ p) with hT
    have hTG : ∀ x ∈ T, x + w ∈ G := fun x hx => by
      simp only [hT, mem_filter, mem_erase] at hx
      by_contra hn
      have : x ∈ Sc := mem_filter.2 ⟨hx.1.2, hx.1.1, hn, hx.2⟩
      rw [hE] at this; simp at this
    have cT : k ≤ #T := by
      have e1 : #((Icc (q + 1) M).erase p) = k + 2 - 1 := by
        rw [card_erase_of_mem (mem_Icc.2 ⟨hp1, hp2⟩), Nat.card_Icc]; omega
      have e2 : #T + #(((Icc (q + 1) M).erase p).filter (fun x => ¬ x + w ≠ p)) =
          #((Icc (q + 1) M).erase p) :=
        card_filter_add_card_filter_not (s := (Icc (q + 1) M).erase p) (fun x => x + w ≠ p)
      have e3 : #(((Icc (q + 1) M).erase p).filter (fun x => ¬ x + w ≠ p)) ≤ 1 :=
        card_le_one.2 fun a ha b hb => by simp only [mem_filter] at ha hb; omega
      omega
    have hinj : #(T.image (· + w)) = #T := card_image_of_injective _ (fun a b h => by simpa using h)
    have hsub : T.image (· + w) ⊆ G := fun g hg => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hg; exact hTG x hx
    have hcard : #G ≤ #(T.image (· + w)) := by omega
    have heq := eq_of_subset_of_card_le hsub hcard
    have memG : ∀ g ∈ G, ∃ x ∈ T, x + w = g := fun g hg => by
      rw [← heq] at hg; simpa using hg
    have hw1 : w = 1 := by
      by_contra hn
      obtain ⟨x, hx, e⟩ := memG 1 (hlow 1 (by omega) (by omega))
      simp only [hT, mem_filter, mem_erase, mem_Icc] at hx
      omega
    have hpM : p = M := by
      by_contra hn
      obtain ⟨x, hx, e⟩ := memG (p + 1) (f1 (p + 1) (by omega) (by omega))
      simp only [hT, mem_filter, mem_erase, mem_Icc] at hx
      omega
    have hsub2 : G ⊆ Ico (q + 2) (q + k + 2) := fun g hg => by
      obtain ⟨x, hx, e⟩ := memG g hg
      simp only [hT, mem_filter, mem_erase, mem_Icc] at hx
      rw [mem_Ico]; omega
    exact hF (eq_of_subset_of_card_le hsub2 (by rw [Nat.card_Ico]; omega))
  set c := Sc.max' cSc with hcdef
  have hcS : c ∈ Sc := max'_mem _ _
  simp only [hSc, mem_filter, mem_Icc] at hcS
  obtain ⟨⟨hc1, hc2⟩, hcp, hcG, hcwp⟩ := hcS
  -- the leaves
  set P := (Ico 1 H).erase w with hPdef
  have hP : ∀ y ∈ P, 1 ≤ y ∧ y < H ∧ y ≠ w := fun y hy => by
    simp only [hPdef, mem_erase, mem_Ico] at hy; omega
  have cP : #P = k + 2 := by
    rw [hPdef, card_erase_of_mem (mem_Ico.2 ⟨by omega, by omega⟩), Nat.card_Ico]; omega
  set Lp := P.filter (fun y => p + y ∉ G ∧ p + y ∉ ({c + w} : Finset ℕ)) with hLp
  set Lc := P.filter (fun y => c + y ∉ G ∧ c + y ∉ ({p, w} : Finset ℕ)) with hLc
  have Wp : #P + #(G.filter (fun g => g ∉ P.image (p + ·))) ≤ #Lp + #G +
      #(({c + w} : Finset ℕ).filter (fun s => s ∈ P.image (p + ·))) := win P G {c + w} p
  have Wc : #P + #(G.filter (fun g => g ∉ P.image (c + ·))) ≤ #Lc + #G +
      #(({p, w} : Finset ℕ).filter (fun s => s ∈ P.image (c + ·))) := win P G {p, w} c
  have Op := out3 G P p w H ⟨hw.1, by omega⟩ hP
  have Oc := out3 G P c w H ⟨hw.1, by omega⟩ hP
  rw [if_neg hcG] at Oc
  have Ep : #(({c + w} : Finset ℕ).filter (· ∈ P.image (p + ·))) ≤ if p < c + w then 1 else 0 := by
    split_ifs with h
    · exact (card_le_card (filter_subset _ _)).trans (by simp)
    · apply Nat.le_of_eq
      rw [card_eq_zero, filter_eq_empty_iff]
      intro s hs hi
      obtain ⟨y, hy, e⟩ := img_mem hi
      simp only [mem_singleton] at hs
      have := hP y hy; omega
  have Ec := card_pair p w c (P.image (c + ·)) fun s hs => by
    obtain ⟨y, hy, e⟩ := img_mem hs; have := hP y hy; omega
  rw [← hk] at Wp Wc
  -- facts for the counting
  have glc_lt : c < w → c ≤ #(G.filter (· ≤ c)) := fun h => by
    have : Icc 1 c ⊆ G.filter (· ≤ c) := fun n hn => by
      simp only [mem_Icc] at hn; exact mem_filter.2 ⟨hlow n (by omega) (by omega), hn.2⟩
    have := card_le_card this; rw [Nat.card_Icc] at this; omega
  have glc_gt : p < c → 1 ≤ #(G.filter (· ≤ c)) := fun h =>
    card_pos.2 ⟨c, mem_filter.2 ⟨f1 c h hc2, le_rfl⟩⟩
  have pw1 : p < M → w = 1 → p + w ∈ G := fun h1 h2 => by rw [h2]; exact f1 (p + 1) (by omega) (by omega)
  have glp := glw p (by omega)
  have glc := fun h : w ≤ c => glw c (by omega)
  have cond : (2 ≤ #Lp ∧ 2 ≤ #Lc) ∨ (3 ≤ #Lp ∧ 1 ≤ #Lc) := by
    by_cases hpc : p < c
    · have := glc_gt hpc
      have := pw1 (by omega)
      by_cases h1 : w = 1
      · have := this h1
        rw [if_pos this] at Op
        rw [if_neg (show ¬ c < p by omega), if_neg (show ¬ c < w by omega)] at Ec
        split_ifs at Ep <;> left <;> constructor <;> omega
      · rw [if_neg (show ¬ c < p by omega), if_neg (show ¬ c < w by omega)] at Ec
        split_ifs at Op Ep <;> left <;> constructor <;> omega
    have hcp' : c < p := by omega
    rw [if_pos hcp'] at Ec
    by_cases hcw : c < w
    · have := glc_lt hcw
      rw [if_pos hcw] at Ec
      right
      have hw2 : 2 ≤ w := by omega
      split_ifs at Op Ep with h1 h2 h2 <;> constructor <;> omega
    · rw [if_neg hcw] at Ec
      have := glc (by omega)
      by_cases hLc2 : 2 ≤ #Lc
      · left; split_ifs at Op Ep <;> constructor <;> omega
      by_cases hLp3 : 3 ≤ #Lp
      · right; constructor <;> omega
      exfalso
      -- the tight case is `F2`
      have hw1 : w = 1 := by split_ifs at Op Ep <;> omega
      have Ep0 : p < c + w → False := fun h => by omega
      rw [if_neg (fun h => Ep0 h)] at Ep
      have Ap0 : #(G.filter (fun g => g ∉ P.image (p + ·))) = 0 := by split_ifs at Op <;> omega
      have Ac0 : #(G.filter (fun g => g ∉ P.image (c + ·))) = 0 := by omega
      rw [card_eq_zero, filter_eq_empty_iff] at Ap0 Ac0
      have inP : ∀ g ∈ G, p < g ∧ g < p + H ∧ g ≠ p + w := fun g hg => by
        have := Ap0 hg; push_neg at this
        obtain ⟨y, hy, e⟩ := img_mem this; have := hP y hy; omega
      have inC : ∀ g ∈ G, c < g ∧ g < c + H := fun g hg => by
        have := Ac0 hg; push_neg at this
        obtain ⟨y, hy, e⟩ := img_mem this; have := hP y hy; omega
      have hpM : p = M := by
        by_contra hn
        have := inP (p + 1) (f1 (p + 1) (by omega) (by omega)); omega
      have hsub : G ⊆ Ico (M + 2) (c + H) := fun g hg => by
        have := inP g hg; have := inC g hg; rw [mem_Ico]; omega
      have := card_le_card hsub
      rw [Nat.card_Ico] at this
      have hc : c = M - 2 := by omega
      apply hF2
      refine eq_of_subset_of_card_le (fun g hg => ?_) (by rw [Nat.card_Ico]; omega)
      have := hsub hg; rw [mem_Ico] at this ⊢; omega
  obtain ⟨a, ha, b, hb, hab, hsum⟩ := pickAB (show p ≠ c by omega) cond
  simp only [hLp, hLc, mem_filter, mem_insert, mem_singleton, not_or] at ha hb
  have ha' := hP a ha.1
  have hb' := hP b hb.1
  refine ⟨_, _, _, Spd.mk (p0 := 0) (p1 := w) (x0 := p) (x1 := c) (y0 := a) (y1 := b)
    ⟨by simp <;> omega, by omega, by omega, by omega, by omega⟩
    ⟨by omega, by omega, by omega, by omega, by omega⟩ (by simp <;> omega)
    ⟨h0, hw.2, by simpa using hpG, hcG, by rw [Nat.add_comm]; exact ha.2.1,
      by rw [Nat.add_comm]; exact hb.2.1⟩⟩

/-- **The core, any guards**: strip the initial guard run; `(4, 4)` without guards. -/
theorem coreV (q : ℕ) (G : Finset ℕ) :
    ∃ yp xp lp, Lay2 q G (3 + #G + if G = ∅ then 1 else 0) (4 + #G) 0 2 2 2 id id (fun _ => 0)
      yp xp lp := by
  classical
  have hex : ∃ n, n ∉ G := by
    refine ⟨G.sup id + 1, fun h => ?_⟩
    have := Finset.le_sup (f := id) h; simp only [id] at this; omega
  set a := Nat.find hex
  have ha : a ∉ G := Nat.find_spec hex
  have hlow : range a ⊆ G.filter (· < a) := fun n hn => by
    simp only [mem_range] at hn
    exact mem_filter.2 ⟨by have := Nat.find_min hex hn; simpa using this, hn⟩
  have c1 := card_le_card hlow
  rw [card_range] at c1
  have c2 := card_downG G a
  have key : ∃ X0 yp xp lp, Lay2 q (downG G a) X0 (4 + #(downG G a)) 0 2 2 2 id id (fun _ => 0)
      yp xp lp ∧ X0 ≤ 3 + #(downG G a) + (if downG G a = ∅ then 1 else 0) := by
    by_cases hE : downG G a = ∅
    · obtain ⟨yp, xp, lp, hl⟩ := Spd.core0 q (downG G a) (Spd.zero_downG G ha)
      exact ⟨_, yp, xp, lp, hl, by rw [if_pos hE]; omega⟩
    · obtain ⟨yp, xp, lp, hl⟩ := core1 q (downG G a) (Spd.zero_downG G ha) (nonempty_iff_ne_empty.2 hE)
      exact ⟨_, yp, xp, lp, hl, by omega⟩
  obtain ⟨X0, yp, xp, lp, hl, hX⟩ := key
  have hs := hl.shift (G := G) (t := 0) (a := a) (dl := fun _ => 0) (fun j hj => absurd hj (by omega))
    (fun j hj => absurd hj (by omega)) (fun j hj => absurd hj (by omega))
    (fun i hi => not_mem_of_downG (hl.yp_G i hi)) (fun r hr => not_mem_of_downG (hl.row_G r hr))
    (fun l hl' => not_mem_of_downG (hl.lf_G l hl'))
  refine ⟨_, _, _, hs.mono ?_ (by omega)⟩
  by_cases hG : G = ∅
  · have : downG G a = ∅ := by rw [hG]; simp [downG]
    rw [if_pos hG]; rw [if_pos this] at hX; omega
  · rw [if_neg hG]
    have : 1 ≤ #G := card_pos.2 (nonempty_iff_ne_empty.2 hG)
    split_ifs at hX with hE
    · rw [hE, card_empty] at hX; omega
    · omega

end H1

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-- **[G] Corollary 2** for `(0, 2, 2, 0, 0, 0, t)`: the virtual member at `(A, B) = (3, 4 + t)`,
score `formula + 12`. -/
theorem h1_sav (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hh : (tupOf T u).h = 0) (hs : (tupOf T u).s = 2) (hP : (tupOf T u).P = 2)
    (he : (tupOf T u).e = 0) (hl : (tupOf T u).l = 0) (hρ : (tupOf T u).ρ = 0) :
    Sav T col u .virt 3 (4 + (tupOf T u).t) ∧
      sc T u (3 + 1) (4 + (tupOf T u).t + 1) (tupOf T u).eta = Scr.formula (tupOf T u) + 12 := by
  have eT := card_bareG T u
  have eD := card_fLv T u
  unfold Tup.T at eT; unfold Tup.D at eD
  have hen := Spd.enum T u (by exact hh) (by exact hs) (by exact hP) (by omega) (by omega)
  refine ⟨?_, ?_⟩
  · show Chain T col false u ∅ (3 + 1 - 1) (4 + (tupOf T u).t + 1 - 1) false
    refine ⟨fun q Z hZ => ?_, fun h => absurd h (by simp)⟩
    have hZ1 : 1 ≤ #Z := hZ.1
    obtain ⟨dl, a, hdl, hdli, hdlG, hcnt⟩ := first_free Z (tLv T u)
    have hc := card_downG Z a
    obtain ⟨yp, xp, lp, hlay⟩ := H1.coreV q (downG Z a)
    have hsh := hlay.shift hdl hdli hdlG (fun i hi => not_mem_of_downG (hlay.yp_G i hi))
      (fun r hr => not_mem_of_downG (hlay.row_G r hr)) (fun l hl' => not_mem_of_downG (hlay.lf_G l hl'))
    have hX : 3 + #(downG Z a) + (if downG Z a = ∅ then 1 else 0) ≤ 3 + 1 - 1 + #Z := by
      split_ifs with hE
      · rw [hE, card_empty]; omega
      · omega
    have hm := hsh.mono (X' := 3 + 1 - 1 + #Z)
      (Y' := allow (enH false) Z (4 + (tupOf T u).t + 1 - 1 + #Z)) hX
      (le_trans (by show 4 + #(downG Z a) + a ≤ 4 + tLv T u + 1 - 1 + #Z; omega) (le_allow _ _ _))
    obtain ⟨pos, hfit, -, -⟩ := bridge2 T col hcol u hm (oD T u) (Spd.eP T u)
      (fun w => Spd.eP T u (T.par w)) (fun x => Spd.eP T u (T.par (T.par x)))
      hen.hD hen.hDi hen.hP hen.hPi hen.hG hen.hGi hen.hL hen.hLi
    rw [piece_empty]
    exact ⟨pos, hfit⟩
  · have hn := tup_n0' T u
    have zs : ((s2 T u : ℕ) : ℤ) = (tupOf T u).s := rfl
    unfold sc Scr.formula
    simp only
    rw [hn, zs]
    unfold Tup.n0 Tup.M Tup.E Tup.eta Tup.T
    simp only [hh, hs, hP, he, hl, hρ]
    norm_num
    ring

end Tree

end SevenFifths
