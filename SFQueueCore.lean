import SFDefs

/-!
# The abstract queue with right singles

The greedy of `source/deeper/proof.tex` Lemma 2 (l.21–210) without trees. It extends
`PairedSurplus.qgreedy`: a connector may be followed in its group by a right single (an item at
offset one without kids), handled by the advances of l.127–200, at the price of one extra skip.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- Data of the abstract queue (see `qgreedy2`). -/
structure QD (β γ : Type*) where
  S : Finset β
  k : β → ℕ
  Gs : Finset γ
  κ : γ → ℕ
  σ : γ → ℕ
  τ : γ → ℕ
  grp : β → γ
  lo : β → ℕ
  w : β → ℕ
  kids : β → Finset γ
  y0 : ℕ

namespace QD

variable {β γ : Type*} [DecidableEq β] [DecidableEq γ] (d : QD β γ)

/-- Hypotheses of the abstract queue. -/
structure H : Prop where
  hk : Set.InjOn d.k d.S
  hκ : Set.InjOn d.κ d.Gs
  hgrp : ∀ b ∈ d.S, d.grp b ∈ d.Gs
  hkids : ∀ b ∈ d.S, d.kids b ⊆ d.Gs
  h3 : ∀ b ∈ d.S, ∀ b' ∈ d.S, d.k b < d.k b' → d.κ (d.grp b) ≤ d.κ (d.grp b')
  h4 : ∀ b ∈ d.S, ∀ t ∈ d.kids b, d.κ (d.grp b) < d.κ t
  h5 : ∀ b ∈ d.S, ∀ b' ∈ d.S, d.k b < d.k b' → ∀ t ∈ d.kids b, ∀ t' ∈ d.kids b', d.κ t < d.κ t'
  hw : ∀ b ∈ d.S, 1 ≤ d.w b ∧ d.w b ≤ 2
  h6 : ∀ b ∈ d.S, d.lo b + d.w b ≤ d.σ (d.grp b)
  h7 : ∀ b ∈ d.S, ∀ b' ∈ d.S, d.grp b = d.grp b' → d.k b < d.k b' →
    d.lo b + d.w b ≤ d.lo b' + 1
  h8 : ∀ b ∈ d.S, d.w b = 2 → ∀ b' ∈ d.S, ∀ b'' ∈ d.S, d.grp b' = d.grp b →
    d.grp b'' = d.grp b → d.k b < d.k b' → d.k b < d.k b'' → b' ≠ b'' →
    ∀ b0 ∈ d.S, d.k b0 < d.k b → d.kids b0 = ∅
  hσ : ∀ t ∈ d.Gs, d.σ t ≤ 2
  hrs : ∀ b ∈ d.S, d.lo b = 1 → d.kids b = ∅
  hτ : ∀ t ∈ d.Gs, d.τ t < d.σ t ∧ d.τ t ≤ 1

/-- Start of the block of a group, with one gap before each group of `D`. -/
def G (D : Finset γ) (t : γ) : ℕ := gx d.Gs d.κ d.σ D t

/-- Recorded incoming edges of the processed set `P`: pairs (item, kid group). -/
def tg (P : Finset β) : Finset (β × γ) := (P ×ˢ d.Gs).filter fun x => x.2 ∈ d.kids x.1

/-- All settled sums and charged incoming sums are below `c`. -/
def Low (P : Finset β) (y : β → ℕ) (D : Finset γ) (Ch : Finset (β × γ)) (c : ℕ) : Prop :=
  (∀ b ∈ P, ∀ e < d.w b, d.G D (d.grp b) + d.lo b + e + y b < c) ∧
    ∀ x ∈ Ch, y x.1 + d.G D x.2 + d.τ x.2 < c

/-- The value `c` is neither a settled sum nor a recorded incoming sum. -/
def Clr (P : Finset β) (y : β → ℕ) (D : Finset γ) (c : ℕ) : Prop :=
  (∀ b ∈ P, ∀ e < d.w b, d.G D (d.grp b) + d.lo b + e + y b ≠ c) ∧
    ∀ x ∈ d.tg P, y x.1 + d.G D x.2 + d.τ x.2 ≠ c

/-- The general invariant of the greedy: `P` processed items, `y` their slots, `D` shifted groups,
`Ch` charged tags, `ny` next slot, `ex` extra skips. -/
structure GI (P : Finset β) (y : β → ℕ) (D : Finset γ) (Ch : Finset (β × γ)) (ny ex : ℕ) :
    Prop where
  sub : P ⊆ d.S
  ylt : ∀ b ∈ P, d.y0 ≤ y b ∧ y b < ny
  y0le : d.y0 ≤ ny
  yinj : ∀ b ∈ P, ∀ b' ∈ P, y b = y b' → b = b'
  sinj : ∀ b ∈ P, ∀ b' ∈ P, ∀ e < d.w b, ∀ e' < d.w b',
    d.G D (d.grp b) + d.lo b + e + y b = d.G D (d.grp b') + d.lo b' + e' + y b' → b = b' ∧ e = e'
  si : ∀ b ∈ P, ∀ e < d.w b, ∀ x ∈ d.tg P,
    d.G D (d.grp b) + d.lo b + e + y b ≠ y x.1 + d.G D x.2 + d.τ x.2
  imono : ∀ x ∈ d.tg P, ∀ x' ∈ d.tg P, d.κ x.2 < d.κ x'.2 →
    y x.1 + d.G D x.2 + d.τ x.2 < y x'.1 + d.G D x'.2 + d.τ x'.2
  chsub : Ch ⊆ d.tg P
  dsub : ∀ t ∈ D, ∃ x ∈ Ch, x.2 = t
  cnt : ny + #D ≤ d.y0 + #P + #Ch + ex
  exle : ex ≤ 1

variable {d}

theorem mem_tg {P : Finset β} {x : β × γ} : x ∈ d.tg P ↔ x.1 ∈ P ∧ x.2 ∈ d.Gs ∧ x.2 ∈ d.kids x.1 := by
  unfold tg; simp only [mem_filter, mem_product]; tauto

theorem tg_mono {P P' : Finset β} (h : P ⊆ P') : d.tg P ⊆ d.tg P' := by
  intro x hx
  rw [mem_tg] at hx ⊢
  exact ⟨h hx.1, hx.2⟩

theorem mem_tg_insert {P : Finset β} {a : β} {x : β × γ} :
    x ∈ d.tg (insert a P) ↔ x ∈ d.tg P ∨ (x.1 = a ∧ x.2 ∈ d.Gs ∧ x.2 ∈ d.kids a) := by
  rw [mem_tg, mem_tg, mem_insert]
  constructor
  · rintro ⟨h1 | h1, h2, h3⟩
    · exact Or.inr ⟨h1, h2, h1 ▸ h3⟩
    · exact Or.inl ⟨h1, h2, h3⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨Or.inr h1, h2, h3⟩
    · exact ⟨Or.inl h1, h2, h1 ▸ h3⟩

theorem G_lt {D : Finset γ} {t t' : γ} (ht : t ∈ d.Gs) (h : d.κ t < d.κ t') :
    d.G D t + d.σ t ≤ d.G D t' := gx_lt ht h

theorem G_mono {D : Finset γ} {t t' : γ} (h : d.κ t ≤ d.κ t') : d.G D t ≤ d.G D t' :=
  gx_mono h

theorem G_insert {D : Finset γ} {u : γ} (hu : u ∉ D) (t : γ) :
    d.G (insert u D) t = d.G D t + if d.κ u ≤ d.κ t then 1 else 0 := gx_insert hu t

namespace H

variable (hd : d.H)
include hd

theorem kids_disj {b b' : β} (hb : b ∈ d.S) (hb' : b' ∈ d.S) {t : γ} (ht : t ∈ d.kids b)
    (ht' : t ∈ d.kids b') : b = b' := by
  rcases lt_trichotomy (d.k b) (d.k b') with h | h | h
  · have := hd.h5 b hb b' hb' h t ht t ht'; omega
  · exact hd.hk hb hb' h
  · have := hd.h5 b' hb' b hb h t ht' t ht; omega

theorem lo_conn {b : β} (hb : b ∈ d.S) (h2 : d.w b = 2) : d.lo b = 0 := by
  have := hd.h6 b hb; have := hd.hσ _ (hd.hgrp b hb); omega

theorem after_conn {b b' : β} (hb : b ∈ d.S) (hb' : b' ∈ d.S) (h2 : d.w b = 2)
    (hg : d.grp b' = d.grp b) (hlt : d.k b < d.k b') : d.lo b' = 1 ∧ d.w b' = 1 := by
  have h7 := hd.h7 b hb b' hb' hg.symm hlt
  have := hd.h6 b' hb'; have := hd.hσ _ (hd.hgrp b' hb'); have := hd.hw b' hb'
  rw [hg] at *
  omega

/-- Positions of items in key order. -/
theorem pos_lt {D : Finset γ} {b b' : β} (hb : b ∈ d.S) (hb' : b' ∈ d.S) (h : d.k b < d.k b') :
    d.G D (d.grp b) + d.lo b + d.w b ≤ d.G D (d.grp b') + d.lo b' + 1 := by
  by_cases hg : d.grp b = d.grp b'
  · rw [hg]; have := hd.h7 b hb b' hb' hg h; omega
  · have hlt : d.κ (d.grp b) < d.κ (d.grp b') := lt_of_le_of_ne (hd.h3 b hb b' hb' h)
      (fun h' => hg (hd.hκ (hd.hgrp b hb) (hd.hgrp b' hb') h'))
    have := G_lt (D := D) (hd.hgrp b hb) hlt
    have := hd.h6 b hb
    omega

theorem pos_le {D : Finset γ} {b b' : β} (hb : b ∈ d.S) (hb' : b' ∈ d.S) (h : d.k b ≤ d.k b') :
    d.G D (d.grp b) + d.lo b ≤ d.G D (d.grp b') + d.lo b' := by
  rcases eq_or_lt_of_le h with h | h
  · rw [hd.hk hb hb' h]
  · have := hd.pos_lt (D := D) hb hb' h; have := hd.hw b hb; omega

theorem grp_lt {D : Finset γ} {b : β} {t : γ} (hb : b ∈ d.S) (h : d.κ (d.grp b) < d.κ t) :
    d.G D (d.grp b) + d.lo b + d.w b ≤ d.G D t := by
  have := G_lt (D := D) (hd.hgrp b hb) h; have := hd.h6 b hb; omega

/-- Two items after a connector in its group force kid-less items before it. -/
theorem rs_unique {a b0 r1 r2 : β} (ha : a ∈ d.S) (h2 : d.w a = 2) (hb0 : b0 ∈ d.S)
    (hk0 : d.k b0 < d.k a) (hkid : d.kids b0 ≠ ∅) (hr1 : r1 ∈ d.S) (hr2 : r2 ∈ d.S)
    (hg1 : d.grp r1 = d.grp a) (hg2 : d.grp r2 = d.grp a) (hl1 : d.k a < d.k r1)
    (hl2 : d.k a < d.k r2) : r1 = r2 := by
  by_contra hne
  exact hkid (hd.h8 a ha h2 r1 hr1 r2 hr2 hg1 hg2 hl1 hl2 hne b0 hb0 hk0)

end H

/-- Facts about `Low` and `Clr`. -/
theorem Low.mono {P : Finset β} {y : β → ℕ} {D : Finset γ} {Ch : Finset (β × γ)} {c c' : ℕ}
    (h : d.Low P y D Ch c) (hc : c ≤ c') : d.Low P y D Ch c' :=
  ⟨fun b hb e he => (h.1 b hb e he).trans_le hc, fun x hx => (h.2 x hx).trans_le hc⟩

theorem hit {P : Finset β} {y : β → ℕ} {D : Finset γ} {Ch : Finset (β × γ)} {c : ℕ}
    (hl : d.Low P y D Ch c) (hc : ¬ d.Clr P y D c) :
    ∃ x ∈ d.tg P, x ∉ Ch ∧ y x.1 + d.G D x.2 + d.τ x.2 = c := by
  by_contra hne
  apply hc
  refine ⟨fun b hb e he h => ?_, fun x hx h => hne ⟨x, hx, fun hxc => ?_, h⟩⟩
  · have := hl.1 b hb e he; omega
  · have := hl.2 x hxc; omega

theorem Low_skip {P : Finset β} {y : β → ℕ} {D : Finset γ} {Ch : Finset (β × γ)} {c : ℕ}
    {x0 : β × γ} (h : d.Low P y D Ch c) (h0 : y x0.1 + d.G D x0.2 + d.τ x0.2 < c) :
    d.Low P y D (insert x0 Ch) c := by
  refine ⟨h.1, fun x hx => ?_⟩
  rcases mem_insert.1 hx with rfl | hx
  · exact h0
  · exact h.2 x hx

namespace GI

variable {P : Finset β} {y : β → ℕ} {D : Finset γ} {Ch : Finset (β × γ)} {ny ex : ℕ}

theorem skip (hG : d.GI P y D Ch ny ex) {x0 : β × γ} (hx : x0 ∈ d.tg P) (hxc : x0 ∉ Ch) :
    d.GI P y D (insert x0 Ch) (ny + 1) ex := by
  refine ⟨hG.sub, fun b hb => ?_, by have := hG.y0le; omega, hG.yinj, hG.sinj, hG.si,
    hG.imono, insert_subset hx hG.chsub, fun t ht => ?_, ?_, hG.exle⟩
  · have := hG.ylt b hb; omega
  · obtain ⟨x, hx', h⟩ := hG.dsub t ht; exact ⟨x, mem_insert_of_mem hx', h⟩
  · rw [card_insert_of_notMem hxc]; have := hG.cnt; omega

theorem extra (hG : d.GI P y D Ch ny ex) (hex : ex = 0) : d.GI P y D Ch (ny + 1) 1 := by
  refine ⟨hG.sub, fun b hb => ?_, by have := hG.y0le; omega, hG.yinj, hG.sinj, hG.si,
    hG.imono, hG.chsub, hG.dsub, ?_, le_rfl⟩
  · have := hG.ylt b hb; omega
  · have := hG.cnt; omega

theorem ic_ge (hd : d.H) (hG : d.GI P y D Ch ny ex) {x xs : β × γ} (hx : x ∈ d.tg P)
    (hxs : xs ∈ d.tg P) (hle : d.κ xs.2 ≤ d.κ x.2) :
    y xs.1 + d.G D xs.2 + d.τ xs.2 ≤ y x.1 + d.G D x.2 + d.τ x.2 := by
  rcases eq_or_lt_of_le hle with h | h
  · obtain ⟨h1, h2, h3⟩ := mem_tg.1 hx
    obtain ⟨h1', h2', h3'⟩ := mem_tg.1 hxs
    have ht : xs.2 = x.2 := hd.hκ h2' h2 h
    have hb : xs.1 = x.1 := hd.kids_disj (hG.sub h1') (hG.sub h1) h3' (ht ▸ h3)
    rw [Prod.ext hb ht]
  · exact (hG.imono xs hxs x hx h).le

theorem place (hd : d.H) (hG : d.GI P y D Ch ny ex) {a : β} (ha : a ∈ d.S) (haP : a ∉ P)
    (hgP : ∀ b ∈ P, ∀ t ∈ d.kids a, d.κ (d.grp b) < d.κ t)
    (hkP : ∀ b ∈ P, d.kids b ≠ ∅ → d.kids a ≠ ∅ → d.k b < d.k a)
    (hclr : ∀ e < d.w a, d.Clr P y D (d.G D (d.grp a) + d.lo a + e + ny)) :
    d.GI (insert a P) (Function.update y a ny) D Ch (ny + 1) ex := by
  have hne : ∀ b ∈ P, b ≠ a := fun b hb h => haP (h ▸ hb)
  have hyo : ∀ b ∈ P, Function.update y a ny b = y b :=
    fun b hb => Function.update_of_ne (hne b hb) _ _
  have hya : Function.update y a ny a = ny := Function.update_self _ _ _
  have hnew : ∀ t ∈ d.kids a, ∀ b ∈ insert a P, ∀ e < d.w b,
      d.G D (d.grp b) + d.lo b + e + Function.update y a ny b < ny + d.G D t + d.τ t := by
    intro t ht b hb e he
    rcases mem_insert.1 hb with hba | hb
    · rw [hba] at he ⊢
      have := hd.grp_lt (D := D) ha (hd.h4 a ha t ht)
      rw [hya]; omega
    · have := hd.grp_lt (D := D) (hG.sub hb) (hgP b hb t ht)
      rw [hyo b hb]; have := (hG.ylt b hb).2; omega
  refine ⟨insert_subset ha hG.sub, ?_, ?_, ?_, ?_, ?_, ?_,
    hG.chsub.trans (tg_mono (subset_insert _ _)), hG.dsub, ?_, hG.exle⟩
  · intro b hb
    rcases mem_insert.1 hb with hba | hb
    · rw [hba, hya]; exact ⟨hG.y0le, by omega⟩
    · rw [hyo b hb]; have := hG.ylt b hb; omega
  · have := hG.y0le; omega
  · intro b hb b' hb' h
    rcases mem_insert.1 hb with hba | hb <;> rcases mem_insert.1 hb' with hba' | hb'
    · rw [hba, hba']
    · rw [hba, hya, hyo b' hb'] at h; have := (hG.ylt b' hb').2; omega
    · rw [hba', hya, hyo b hb] at h; have := (hG.ylt b hb).2; omega
    · rw [hyo b hb, hyo b' hb'] at h; exact hG.yinj b hb b' hb' h
  · intro b hb b' hb' e he e' he' h
    rcases mem_insert.1 hb with hba | hb <;> rcases mem_insert.1 hb' with hba' | hb'
    · rw [hba, hba'] at h ⊢; exact ⟨rfl, by omega⟩
    · rw [hba] at he h ⊢; rw [hya, hyo b' hb'] at h
      exact absurd h.symm ((hclr e he).1 b' hb' e' he')
    · rw [hba'] at he' h ⊢; rw [hya, hyo b hb] at h
      exact absurd h ((hclr e' he').1 b hb e he)
    · rw [hyo b hb, hyo b' hb'] at h; exact hG.sinj b hb b' hb' e he e' he' h
  · intro b hb e he x hx
    rcases mem_tg_insert.1 hx with hx | ⟨hx1, hxG, hxk⟩
    · rw [hyo x.1 (mem_tg.1 hx).1]
      rcases mem_insert.1 hb with hba | hb
      · rw [hba] at he ⊢; rw [hya]; exact fun h => (hclr e he).2 x hx h.symm
      · rw [hyo b hb]; exact hG.si b hb e he x hx
    · rw [hx1, hya]
      have := hnew x.2 hxk b hb e he
      omega
  · intro x hx x' hx' hlt
    rcases mem_tg_insert.1 hx with hx | ⟨hx1, hxG, hxk⟩ <;>
      rcases mem_tg_insert.1 hx' with hx' | ⟨hx1', hxG', hxk'⟩
    · rw [hyo x.1 (mem_tg.1 hx).1, hyo x'.1 (mem_tg.1 hx').1]
      exact hG.imono x hx x' hx' hlt
    · rw [hyo x.1 (mem_tg.1 hx).1, hx1', hya]
      have := G_lt (D := D) (mem_tg.1 hx).2.1 hlt
      have := (hd.hτ x.2 (mem_tg.1 hx).2.1).1
      have := (hG.ylt x.1 (mem_tg.1 hx).1).2
      omega
    · exfalso
      obtain ⟨h1, -, h3⟩ := mem_tg.1 hx'
      have hk := hkP x'.1 h1 (ne_empty_of_mem h3) (ne_empty_of_mem hxk)
      have := hd.h5 x'.1 (hG.sub h1) a ha hk x'.2 h3 x.2 hxk
      omega
    · rw [hx1, hx1', hya]
      have := G_lt (D := D) hxG hlt
      have := (hd.hτ x.2 hxG).1
      omega
  · rw [card_insert_of_notMem haP]; have := hG.cnt; omega

theorem shift (hd : d.H) (hG : d.GI P y D Ch ny ex) {xs : β × γ} (hxs : xs ∈ d.tg P)
    (hxc : xs ∉ Ch) (hxD : xs.2 ∉ D) (hPκ : ∀ b ∈ P, d.κ (d.grp b) < d.κ xs.2) {c : ℕ}
    (hlow : d.Low P y D Ch c) (hc : c ≤ y xs.1 + d.G D xs.2 + d.τ xs.2) :
    d.GI P y (insert xs.2 D) (insert xs Ch) ny ex := by
  have hGi := fun t => G_insert (d := d) hxD t
  have hPG : ∀ b ∈ P, d.G (insert xs.2 D) (d.grp b) = d.G D (d.grp b) := by
    intro b hb; rw [hGi, if_neg (by have := hPκ b hb; omega)]; rfl
  refine ⟨hG.sub, hG.ylt, hG.y0le, hG.yinj, ?_, ?_, ?_, insert_subset hxs hG.chsub, ?_, ?_,
    hG.exle⟩
  · intro b hb b' hb' e he e' he' h
    rw [hPG b hb, hPG b' hb'] at h
    exact hG.sinj b hb b' hb' e he e' he' h
  · intro b hb e he x hx
    rw [hPG b hb, hGi]
    have h1 := hG.si b hb e he x hx
    have h2 := hlow.1 b hb e he
    split_ifs with hle
    · have := hG.ic_ge hd hx hxs hle; omega
    · omega
  · intro x hx x' hx' hlt
    rw [hGi, hGi]
    have := hG.imono x hx x' hx' hlt
    split_ifs <;> omega
  · intro t ht
    rcases mem_insert.1 ht with rfl | ht
    · exact ⟨xs, mem_insert_self _ _, rfl⟩
    · obtain ⟨x, hx, h⟩ := hG.dsub t ht; exact ⟨x, mem_insert_of_mem hx, h⟩
  · rw [card_insert_of_notMem hxD, card_insert_of_notMem hxc]; have := hG.cnt; omega

/-- The upper proposal of a connector is hit: shift the obstructing group and place it
(`source/deeper/proof.tex` l.95–106). -/
theorem gap (hd : d.H) (hG : d.GI P y D Ch ny ex) {a : β} (ha : a ∈ d.S) (haP : a ∉ P)
    (h2 : d.w a = 2) (hgP : ∀ b ∈ P, d.κ (d.grp b) ≤ d.κ (d.grp a))
    (hkP : ∀ b ∈ P, d.kids b ≠ ∅ → d.kids a ≠ ∅ → d.k b < d.k a)
    (hlow : d.Low P y D Ch (d.G D (d.grp a) + ny))
    (hclr : d.Clr P y D (d.G D (d.grp a) + ny))
    (hnc : ¬ d.Clr P y D (d.G D (d.grp a) + ny + 1)) :
    ∃ xs : β × γ, d.κ (d.grp a) < d.κ xs.2 ∧ xs ∈ d.tg P ∧ xs ∉ Ch ∧
      d.GI (insert a P) (Function.update y a ny) (insert xs.2 D) (insert xs Ch) (ny + 1) ex ∧
      (∀ t, d.κ t ≤ d.κ (d.grp a) → d.G (insert xs.2 D) t = d.G D t) ∧
      (∀ t, d.G D t ≤ d.G (insert xs.2 D) t) ∧
      d.Low (insert a P) (Function.update y a ny) (insert xs.2 D) (insert xs Ch)
        (d.G D (d.grp a) + ny + 3) ∧
      (∀ c < d.G D (d.grp a) + ny, d.Clr P y D c →
        d.Clr (insert a P) (Function.update y a ny) (insert xs.2 D) c) := by
  have hlo := hd.lo_conn ha h2
  set L := d.G D (d.grp a) + ny with hL
  obtain ⟨xs, hxs, hxc, hxe⟩ := hit (hlow.mono (Nat.le_succ L)) hnc
  obtain ⟨hxs1, hxsG, hxsk⟩ := mem_tg.1 hxs
  have hκs : d.κ (d.grp a) < d.κ xs.2 := by
    by_contra hle
    have hy := (hG.ylt xs.1 hxs1).2
    have hτ := hd.hτ xs.2 hxsG
    rcases eq_or_lt_of_le (not_lt.1 hle) with h | h
    · have : xs.2 = d.grp a := hd.hκ hxsG (hd.hgrp a ha) h
      rw [this] at hxe hτ
      omega
    · have := G_lt (D := D) hxsG h; omega
  have hxD : xs.2 ∉ D := by
    intro hD
    obtain ⟨x, hx, hxt⟩ := hG.dsub _ hD
    obtain ⟨h1, -, h3⟩ := mem_tg.1 (hG.chsub hx)
    have : x = xs := Prod.ext (hd.kids_disj (hG.sub h1) (hG.sub hxs1) h3 (hxt ▸ hxsk)) hxt
    exact hxc (this ▸ hx)
  have hPκ : ∀ b ∈ P, d.κ (d.grp b) < d.κ xs.2 := fun b hb => lt_of_le_of_lt (hgP b hb) hκs
  have hG1 := hG.shift hd hxs hxc hxD hPκ hlow (by omega)
  have hGi := fun t => G_insert (d := d) hxD t
  have hGa : d.G (insert xs.2 D) (d.grp a) = d.G D (d.grp a) := by
    rw [hGi, if_neg (by omega)]; rfl
  have hPG : ∀ b ∈ P, d.G (insert xs.2 D) (d.grp b) = d.G D (d.grp b) := by
    intro b hb; rw [hGi, if_neg (by have := hPκ b hb; omega)]; rfl
  -- tags at or after the shifted group were at least `L + 1`
  have hsh : ∀ x ∈ d.tg P, d.κ xs.2 ≤ d.κ x.2 → L + 1 ≤ y x.1 + d.G D x.2 + d.τ x.2 := by
    intro x hx hle; have := hG.ic_ge hd hx hxs hle; omega
  have hun : ∀ x ∈ d.tg P, ¬ d.κ xs.2 ≤ d.κ x.2 → y x.1 + d.G D x.2 + d.τ x.2 < L + 1 := by
    intro x hx hle; have := hG.imono x hx xs hxs (not_le.1 hle); omega
  have hne : ∀ b ∈ P, b ≠ a := fun b hb h => haP (h ▸ hb)
  have hyo : ∀ b ∈ P, Function.update y a ny b = y b :=
    fun b hb => Function.update_of_ne (hne b hb) _ _
  have hya : Function.update y a ny a = ny := Function.update_self _ _ _
  have hG2 := hG1.place hd ha haP (fun b hb t ht => lt_of_le_of_lt (hgP b hb) (hd.h4 a ha t ht))
    hkP (by
    intro e he
    have he' : e < 2 := h2 ▸ he
    refine ⟨fun b hb e' he' h => ?_, fun x hx h => ?_⟩
    · rw [hPG b hb, hGa] at h; have := hlow.1 b hb e' he'; omega
    · rw [hGi, hGa] at h
      have h1 := hclr.2 x hx
      split_ifs at h with hle
      · have := hsh x hx hle; omega
      · have := hun x hx hle; omega)
  refine ⟨xs, hκs, hxs, hxc, hG2, fun t ht => ?_, fun t => ?_, ⟨fun b hb e he => ?_, fun x hx => ?_⟩,
    fun c hc hcl => ⟨fun b hb e he => ?_, fun x hx => ?_⟩⟩
  · rw [hGi, if_neg (by omega)]; rfl
  · rw [hGi]; split_ifs <;> omega
  · rcases mem_insert.1 hb with hba | hb
    · rw [hba] at he ⊢; rw [hya, hGa]; have : e < 2 := h2 ▸ he; omega
    · rw [hyo b hb, hPG b hb]; have := hlow.1 b hb e he; omega
  · rcases mem_insert.1 hx with hxx | hx
    · rw [hxx, hyo xs.1 hxs1, hGi, if_pos le_rfl]; omega
    · obtain ⟨h1, -, -⟩ := mem_tg.1 (hG.chsub hx)
      rw [hyo x.1 h1, hGi]
      have := hlow.2 x hx
      split_ifs with hle
      · have := hsh x (hG.chsub hx) hle; omega
      · omega
  · rcases mem_insert.1 hb with hba | hb
    · rw [hba] at he ⊢; rw [hya, hGa]; omega
    · rw [hyo b hb, hPG b hb]; exact hcl.1 b hb e he
  · rcases mem_tg_insert.1 hx with hx | ⟨hx1, hxG, hxk⟩
    · rw [hyo x.1 (mem_tg.1 hx).1, hGi]
      have := hcl.2 x hx
      split_ifs with hle
      · have := hsh x hx hle; omega
      · omega
    · rw [hx1, hya]
      have h1 := hd.grp_lt (D := D) ha (hd.h4 a ha x.2 hxk)
      have h3 : d.G D x.2 ≤ d.G (insert xs.2 D) x.2 := by rw [hGi]; omega
      omega

end GI

theorem Low_place {P : Finset β} {y : β → ℕ} {D : Finset γ} {Ch : Finset (β × γ)} {c ny : ℕ}
    {a : β} (haP : a ∉ P) (hCh : ∀ x ∈ Ch, x.1 ∈ P) (h : d.Low P y D Ch c)
    (ha : ∀ e < d.w a, d.G D (d.grp a) + d.lo a + e + ny < c) :
    d.Low (insert a P) (Function.update y a ny) D Ch c := by
  have hne : ∀ b ∈ P, b ≠ a := fun b hb h => haP (h ▸ hb)
  refine ⟨fun b hb e he => ?_, fun x hx => ?_⟩
  · rcases mem_insert.1 hb with hba | hb
    · rw [hba] at he ⊢; rw [Function.update_self]; exact ha e he
    · rw [Function.update_of_ne (hne b hb)]; exact h.1 b hb e he
  · rw [Function.update_of_ne (hne x.1 (hCh x hx))]; exact h.2 x hx

theorem Clr_place {P : Finset β} {y : β → ℕ} {D : Finset γ} {c ny : ℕ} {a : β} (hd : d.H)
    (ha : a ∈ d.S) (haP : a ∉ P) (h : d.Clr P y D c)
    (hc : c < d.G D (d.grp a) + d.lo a + ny) :
    d.Clr (insert a P) (Function.update y a ny) D c := by
  have hne : ∀ b ∈ P, b ≠ a := fun b hb h => haP (h ▸ hb)
  refine ⟨fun b hb e he => ?_, fun x hx => ?_⟩
  · rcases mem_insert.1 hb with hba | hb
    · rw [hba] at he ⊢; rw [Function.update_self]; omega
    · rw [Function.update_of_ne (hne b hb)]; exact h.1 b hb e he
  · rcases mem_tg_insert.1 hx with hx | ⟨hx1, hxG, hxk⟩
    · rw [Function.update_of_ne (hne x.1 (mem_tg.1 hx).1)]; exact h.2 x hx
    · rw [hx1, Function.update_self]
      have := hd.grp_lt (D := D) ha (hd.h4 a ha x.2 hxk)
      have := hd.hw a ha
      omega

/-- Shape of the processed set `P` against the future items `F`. -/
structure Sh (P F : Finset β) : Prop where
  s1 : ∀ b ∈ P, ∀ b'' ∈ F, d.lo b ≠ 1 → d.k b < d.k b''
  s2 : ∀ b ∈ P, ∀ b'' ∈ F, d.κ (d.grp b) ≤ d.κ (d.grp b'')

theorem Sh.gP {P F : Finset β} (hd : d.H) (h : d.Sh P F) {a : β} (ha : a ∈ d.S) (haF : a ∈ F) :
    ∀ b ∈ P, ∀ t ∈ d.kids a, d.κ (d.grp b) < d.κ t :=
  fun b hb t ht => lt_of_le_of_lt (h.s2 b hb a haF) (hd.h4 a ha t ht)

theorem Sh.kP {P F : Finset β} (hd : d.H) (hP : P ⊆ d.S) (h : d.Sh P F) {a : β} (haF : a ∈ F) :
    ∀ b ∈ P, d.kids b ≠ ∅ → d.kids a ≠ ∅ → d.k b < d.k a :=
  fun b hb hkb _ => h.s1 b hb a haF (fun h' => hkb (hd.hrs b (hP hb) h'))

/-- Placing the least future item `a` keeps the shape for the remaining future items. -/
theorem Sh.place {P F F' : Finset β} (hd : d.H) (h : d.Sh P F) {a : β} (ha : a ∈ d.S)
    (hF' : F' ⊆ F) (hFS : F ⊆ d.S) (hlt : ∀ b ∈ F', d.k a < d.k b) :
    d.Sh (insert a P) F' := by
  refine ⟨fun b hb b'' hb'' hlo => ?_, fun b hb b'' hb'' => ?_⟩
  · rcases mem_insert.1 hb with rfl | hb
    · exact hlt b'' hb''
    · exact h.s1 b hb b'' (hF' hb'') hlo
  · rcases mem_insert.1 hb with rfl | hb
    · exact hd.h3 b ha b'' (hFS (hF' hb'')) (hlt b'' hb'')
    · exact h.s2 b hb b'' (hF' hb'')

theorem Sh.sub {P F F' : Finset β} (h : d.Sh P F) (hF' : F' ⊆ F) : d.Sh P F' :=
  ⟨fun b hb b'' hb'' => h.s1 b hb b'' (hF' hb''), fun b hb b'' hb'' => h.s2 b hb b'' (hF' hb'')⟩

/-- Mode `Ord`: no pending leaf (`source/deeper/proof.tex` l.80–95). -/
structure OrdI (P : Finset β) (y : β → ℕ) (D : Finset γ) (Ch : Finset (β × γ)) (ny ex : ℕ) :
    Prop where
  fut : ∀ b ∈ d.S \ P, d.Low P y D Ch (d.G D (d.grp b) + d.lo b + ny)
  sh : d.Sh P (d.S \ P)
  exu : ex = 1 → ∀ b ∈ d.S \ P, ∀ b' ∈ d.S \ P, b = b'

/-- Mode `P1`: the leaf `r` is pending, its proposal at `ny` is taken, everything settled is
below its proposal at `ny + 1` ("one occupied value", l.127–160). -/
structure P1I (r : β) (P : Finset β) (y : β → ℕ) (D : Finset γ) (Ch : Finset (β × γ))
    (ny ex : ℕ) : Prop where
  rS : r ∈ d.S
  rP : r ∉ P
  rlo : d.lo r = 1
  low : d.Low P y D Ch (d.G D (d.grp r) + d.lo r + ny + 1)
  rk : ∀ b ∈ (d.S \ P).erase r, d.κ (d.grp r) < d.κ (d.grp b)
  sh : d.Sh P ((d.S \ P).erase r)
  ex0 : ex = 0
  hk : ∃ b ∈ P, d.kids b ≠ ∅

/-- Mode `P2`: two proposals of the pending leaf are taken ("two occupied values",
l.161–200). -/
structure P2I (r : β) (P : Finset β) (y : β → ℕ) (D : Finset γ) (Ch : Finset (β × γ))
    (ny ex : ℕ) : Prop where
  rS : r ∈ d.S
  rP : r ∉ P
  rlo : d.lo r = 1
  low : d.Low P y D Ch (d.G D (d.grp r) + d.lo r + ny + 2)
  rpos : ∀ b ∈ (d.S \ P).erase r, d.G D (d.grp r) + d.lo r + 3 ≤ d.G D (d.grp b) + d.lo b
  rk : ∀ b ∈ (d.S \ P).erase r, d.κ (d.grp r) < d.κ (d.grp b)
  sh : d.Sh P ((d.S \ P).erase r)
  ex0 : ex = 0
  hk : ∃ b ∈ P, d.kids b ≠ ∅
  fne : ((d.S \ P).erase r).Nonempty

/-- Mode `P2b`: one advance slot is left before the pending leaf. -/
structure P2bI (r : β) (P : Finset β) (y : β → ℕ) (D : Finset γ) (Ch : Finset (β × γ))
    (ny ex : ℕ) : Prop where
  rS : r ∈ d.S
  rP : r ∉ P
  rlo : d.lo r = 1
  clr : d.Clr P y D (d.G D (d.grp r) + d.lo r + ny + 1)
  fut : ∀ b ∈ (d.S \ P).erase r, d.Low P y D Ch (d.G D (d.grp b) + d.lo b + ny) ∧
    d.G D (d.grp r) + d.lo r + ny + 1 < d.G D (d.grp b) + d.lo b + ny
  rk : ∀ b ∈ (d.S \ P).erase r, d.κ (d.grp r) < d.κ (d.grp b)
  sh : d.Sh P ((d.S \ P).erase r)
  ex0 : ex = 0

/-- Mode `P2s`: the right leaf `r2` of an advanced connector whose upper proposal was hit is
tried before that connector (l.181–188). -/
structure P2sI (r r2 : β) (P : Finset β) (y : β → ℕ) (D : Finset γ) (Ch : Finset (β × γ))
    (ny ex : ℕ) : Prop where
  rS : r ∈ d.S
  rP : r ∉ P
  rlo : d.lo r = 1
  r2F : r2 ∈ (d.S \ P).erase r
  r2lo : d.lo r2 = 1
  clr : d.Clr P y D (d.G D (d.grp r) + d.lo r + ny + 1)
  low2 : d.Low P y D Ch (d.G D (d.grp r2) + d.lo r2 + ny)
  lt2 : d.G D (d.grp r) + d.lo r + ny + 1 < d.G D (d.grp r2) + d.lo r2 + ny
  fut2 : ∀ b ∈ ((d.S \ P).erase r).erase r2,
    d.G D (d.grp r2) + d.lo r2 + ny < d.G D (d.grp b) + d.lo b + ny + 2
  k2 : ∀ b ∈ (d.S \ P).erase r, d.κ (d.grp r2) ≤ d.κ (d.grp b)
  rk : ∀ b ∈ (d.S \ P).erase r, d.κ (d.grp r) < d.κ (d.grp b)
  sh : d.Sh P ((d.S \ P).erase r)
  ex0 : ex = 0

/-- Mode `Rdy`: the pending leaf goes into the slot `ny`. -/
structure RdyI (r : β) (P : Finset β) (y : β → ℕ) (D : Finset γ) (Ch : Finset (β × γ))
    (ny ex : ℕ) : Prop where
  rS : r ∈ d.S
  rP : r ∉ P
  rlo : d.lo r = 1
  clr : d.Clr P y D (d.G D (d.grp r) + d.lo r + ny)
  fut : ∀ b ∈ (d.S \ P).erase r, d.Low P y D Ch (d.G D (d.grp b) + d.lo b + ny + 1) ∧
    d.G D (d.grp r) + d.lo r + ny < d.G D (d.grp b) + d.lo b + ny + 1
  rk : ∀ b ∈ (d.S \ P).erase r, d.κ (d.grp r) ≤ d.κ (d.grp b)
  sh : d.Sh P ((d.S \ P).erase r)
  exu : ex = 1 → ∀ b ∈ (d.S \ P).erase r, ∀ b' ∈ (d.S \ P).erase r, b = b'

end QD

/-- Modes of the greedy. -/
inductive Md (β : Type*) where
  | ord
  | p1 (r : β)
  | p2 (r : β)
  | p2b (r : β)
  | p2s (r r2 : β)
  | rdy (r : β)

namespace QD

variable {β γ : Type*} [DecidableEq β] [DecidableEq γ] (d : QD β γ)

/-- Invariant of the greedy in a mode. -/
def Inv : Md β → Finset β → (β → ℕ) → Finset γ → Finset (β × γ) → ℕ → ℕ → Prop
  | .ord, P, y, D, Ch, ny, ex => d.GI P y D Ch ny ex ∧ d.OrdI P y D Ch ny ex
  | .p1 r, P, y, D, Ch, ny, ex => d.GI P y D Ch ny ex ∧ d.P1I r P y D Ch ny ex
  | .p2 r, P, y, D, Ch, ny, ex => d.GI P y D Ch ny ex ∧ d.P2I r P y D Ch ny ex
  | .p2b r, P, y, D, Ch, ny, ex => d.GI P y D Ch ny ex ∧ d.P2bI r P y D Ch ny ex
  | .p2s r r2, P, y, D, Ch, ny, ex => d.GI P y D Ch ny ex ∧ d.P2sI r r2 P y D Ch ny ex
  | .rdy r, P, y, D, Ch, ny, ex => d.GI P y D Ch ny ex ∧ d.RdyI r P y D Ch ny ex

/-- Some state with a larger measure satisfies the invariant. -/
def Nxt (m : ℕ) : Prop :=
  ∃ (md : Md β) (P : Finset β) (y : β → ℕ) (D : Finset γ) (Ch : Finset (β × γ)) (ny ex : ℕ),
    d.Inv md P y D Ch ny ex ∧ m < #P + #Ch + ex

variable {d}

section Steps

variable {P : Finset β} {y : β → ℕ} {D : Finset γ} {Ch : Finset (β × γ)} {ny ex : ℕ}

theorem mem_sdiff_insert {P : Finset β} {a b : β} :
    b ∈ d.S \ insert a P ↔ b ∈ d.S \ P ∧ b ≠ a := by
  simp only [mem_sdiff, mem_insert]; tauto

theorem H.clr_conn (hd : d.H) {P : Finset β} {y : β → ℕ} {D : Finset γ} {a : β} {ny : ℕ}
    (ha : a ∈ d.S) (h0 : d.Clr P y D (d.G D (d.grp a) + d.lo a + ny))
    (h1 : d.w a = 2 → d.Clr P y D (d.G D (d.grp a) + d.lo a + ny + 1)) :
    ∀ e < d.w a, d.Clr P y D (d.G D (d.grp a) + d.lo a + e + ny) := by
  intro e he
  have := hd.hw a ha
  obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
  · simpa using h0
  · have e1 : d.G D (d.grp a) + d.lo a + 1 + ny = d.G D (d.grp a) + d.lo a + ny + 1 := by omega
    rw [e1]; exact h1 (by omega)

/-- A step in mode `Ord` (`source/deeper/proof.tex` l.80–106). -/
theorem step_ord (hd : d.H) (hG : d.GI P y D Ch ny ex) (hO : d.OrdI P y D Ch ny ex)
    (hne : (d.S \ P).Nonempty) : d.Nxt (#P + #Ch + ex) := by
  obtain ⟨a, haF, hmin⟩ := (d.S \ P).exists_min_image d.k hne
  obtain ⟨haS, haP⟩ := mem_sdiff.1 haF
  have hlt : ∀ b ∈ d.S \ P, b ≠ a → d.k a < d.k b := fun b hb hba =>
    lt_of_le_of_ne (hmin b hb) (fun h => hba (hd.hk (mem_sdiff.1 hb).1 haS h.symm))
  have hlow := hO.fut a haF
  have hgP := hO.sh.gP hd haS haF
  have hkP := hO.sh.kP hd hG.sub haF
  have hCh : ∀ x ∈ Ch, x.1 ∈ P := fun x hx => (mem_tg.1 (hG.chsub hx)).1
  have hshp : ∀ F' : Finset β, F' ⊆ d.S \ insert a P → d.Sh (insert a P) F' := fun F' hF' =>
    hO.sh.place hd haS (fun b hb => ((mem_sdiff_insert (d := d)).1 (hF' hb)).1) sdiff_subset
      (fun b hb => hlt b ((mem_sdiff_insert (d := d)).1 (hF' hb)).1
        ((mem_sdiff_insert (d := d)).1 (hF' hb)).2)
  by_cases hc : d.Clr P y D (d.G D (d.grp a) + d.lo a + ny)
  · by_cases hgap : d.w a = 2 ∧ ¬ d.Clr P y D (d.G D (d.grp a) + d.lo a + ny + 1)
    · obtain ⟨hw2, hnc⟩ := hgap
      have hlo := hd.lo_conn haS hw2
      rw [hlo, add_zero] at hlow hc hnc
      obtain ⟨xs, hκs, hxs, hxc, hG', hGeq, hGle, hLow', -⟩ :=
        hG.gap hd haS haP hw2 (fun b hb => hO.sh.s2 b hb a haF) hkP hlow hc hnc
      have hGa := hGeq (d.grp a) le_rfl
      have hσa : 2 ≤ d.σ (d.grp a) := by have := hd.h6 a haS; omega
      have hxs1 := (mem_tg.1 hxs).1
      have hxsk : d.kids xs.1 ≠ ∅ := ne_empty_of_mem (mem_tg.1 hxs).2.2
      have hkx : d.k xs.1 < d.k a :=
        hO.sh.s1 xs.1 hxs1 a haF (fun h => hxsk (hd.hrs _ (hG.sub hxs1) h))
      have hmeas : #P + #Ch + ex < #(insert a P) + #(insert xs Ch) + ex := by
        rw [card_insert_of_notMem haP, card_insert_of_notMem hxc]; omega
      -- the later groups of the remaining items
      have hlater : ∀ b ∈ d.S \ insert a P, d.grp b ≠ d.grp a →
          d.G D (d.grp a) + ny + 3 ≤ d.G (insert xs.2 D) (d.grp b) + d.lo b + (ny + 1) := by
        intro b hb hg
        obtain ⟨hbF, hba⟩ := (mem_sdiff_insert (d := d)).1 hb
        have hbS := (mem_sdiff.1 hbF).1
        have hκ : d.κ (d.grp a) < d.κ (d.grp b) := lt_of_le_of_ne (hd.h3 a haS b hbS (hlt b hbF hba))
          (fun h => hg (hd.hκ (hd.hgrp b hbS) (hd.hgrp a haS) h.symm))
        have := G_lt (D := insert xs.2 D) (hd.hgrp a haS) hκ
        omega
      by_cases hr : ∃ r ∈ d.S \ P, d.grp r = d.grp a ∧ d.k a < d.k r
      · obtain ⟨r, hrF, hrg, hrk⟩ := hr
        obtain ⟨hrS, hrP⟩ := mem_sdiff.1 hrF
        have hra : r ≠ a := fun h => by rw [h] at hrk; omega
        have hex : ex = 0 := by
          have := hG.exle
          by_contra h
          exact hra (hO.exu (by omega) r hrF a haF)
        obtain ⟨hrlo, -⟩ := hd.after_conn haS hrS hw2 hrg hrk
        have hgb : ∀ b ∈ (d.S \ insert a P).erase r, d.grp b ≠ d.grp a := by
          intro b hb hg
          obtain ⟨hbr, hb⟩ := mem_erase.1 hb
          obtain ⟨hbF, hba⟩ := (mem_sdiff_insert (d := d)).1 hb
          exact hbr (hd.rs_unique haS hw2 (hG.sub hxs1) hkx hxsk (mem_sdiff.1 hbF).1 hrS hg hrg
            (hlt b hbF hba) hrk)
        refine ⟨.p1 r, insert a P, Function.update y a ny, insert xs.2 D, insert xs Ch, ny + 1, ex,
          ⟨hG', ⟨hrS, ?_, hrlo, ?_, ?_, hshp _ (erase_subset _ _), hex,
            ⟨xs.1, mem_insert_of_mem hxs1, hxsk⟩⟩⟩, hmeas⟩
        · rw [mem_insert]; push Not; exact ⟨hra, hrP⟩
        · rw [hrg, hGa, hrlo]; exact hLow'.mono (by omega)
        · intro b hb
          obtain ⟨hbr, hb'⟩ := mem_erase.1 hb
          obtain ⟨hbF, hba⟩ := (mem_sdiff_insert (d := d)).1 hb'
          have hbS := (mem_sdiff.1 hbF).1
          rw [hrg]
          exact lt_of_le_of_ne (hd.h3 a haS b hbS (hlt b hbF hba))
            (fun h => hgb b hb (hd.hκ (hd.hgrp b hbS) (hd.hgrp a haS) h.symm))
      · push Not at hr
        refine ⟨.ord, insert a P, Function.update y a ny, insert xs.2 D, insert xs Ch, ny + 1, ex,
          ⟨hG', ⟨fun b hb => ?_, hshp _ subset_rfl, fun h1 b hb b' hb' => ?_⟩⟩, hmeas⟩
        · obtain ⟨hbF, hba⟩ := (mem_sdiff_insert (d := d)).1 hb
          have hg : d.grp b ≠ d.grp a := fun hg => by
            have := hr b hbF hg; have := hlt b hbF hba; omega
          exact hLow'.mono (hlater b hb hg)
        · exact hO.exu h1 b ((mem_sdiff_insert (d := d)).1 hb).1 b'
            ((mem_sdiff_insert (d := d)).1 hb').1
    · have hclr := hd.clr_conn haS hc (fun hw2 => by
        by_contra h; exact hgap ⟨hw2, h⟩)
      have hG' := hG.place hd haS haP hgP hkP hclr
      refine ⟨.ord, insert a P, Function.update y a ny, D, Ch, ny + 1, ex,
        ⟨hG', ⟨fun b hb => ?_, hshp _ subset_rfl, fun h1 b hb b' hb' => ?_⟩⟩, ?_⟩
      · obtain ⟨hbF, hba⟩ := (mem_sdiff_insert (d := d)).1 hb
        have hpos := hd.pos_lt (D := D) haS (mem_sdiff.1 hbF).1 (hlt b hbF hba)
        exact Low_place haP hCh ((hO.fut b hbF).mono (by omega)) (fun e he => by omega)
      · exact hO.exu h1 b ((mem_sdiff_insert (d := d)).1 hb).1 b'
          ((mem_sdiff_insert (d := d)).1 hb').1
      · rw [card_insert_of_notMem haP]; omega
  · obtain ⟨x0, hx0, hx0c, hx0e⟩ := hit hlow hc
    refine ⟨.ord, P, y, D, insert x0 Ch, ny + 1, ex,
      ⟨hG.skip hx0 hx0c, ⟨fun b hb => ?_, hO.sh, hO.exu⟩⟩, ?_⟩
    · have := hd.pos_le (D := D) haS (mem_sdiff.1 hb).1 (hmin b hb)
      exact Low_skip ((hO.fut b hb).mono (by omega)) (by omega)
    · rw [card_insert_of_notMem hx0c]; omega

theorem mem_erase_sdiff_insert {P : Finset β} {a b r : β} :
    b ∈ (d.S \ insert a P).erase r ↔ b ∈ (d.S \ P).erase r ∧ b ≠ a := by
  simp only [mem_erase, mem_sdiff, mem_insert]; tauto

theorem Sh.place_rs {P F F' : Finset β} (h : d.Sh P F) {r1 : β} (hlo : d.lo r1 = 1)
    (hF' : F' ⊆ F) (hk : ∀ b ∈ F', d.κ (d.grp r1) ≤ d.κ (d.grp b)) : d.Sh (insert r1 P) F' := by
  refine ⟨fun b hb b'' hb'' hl => ?_, fun b hb b'' hb'' => ?_⟩
  · rcases mem_insert.1 hb with rfl | hb
    · exact absurd hlo hl
    · exact h.s1 b hb b'' (hF' hb'') hl
  · rcases mem_insert.1 hb with rfl | hb
    · exact hk b'' hb''
    · exact h.s2 b hb b'' (hF' hb'')

/-- An advance with no gap, after which the pending leaf `r` takes its target `T` in the next
slot (`source/deeper/proof.tex` l.138–146 and l.188–196). -/
theorem try_rdy (hd : d.H) (hG : d.GI P y D Ch ny ex) {r a : β} (hrS : r ∈ d.S) (hrP : r ∉ P)
    (hrlo : d.lo r = 1) (hex : ex = 0) (haF : a ∈ (d.S \ P).erase r)
    (hmin : ∀ b ∈ (d.S \ P).erase r, d.k a ≤ d.k b) (hsh : d.Sh P ((d.S \ P).erase r))
    (hrk : ∀ b ∈ (d.S \ P).erase r, d.κ (d.grp r) ≤ d.κ (d.grp b))
    (hlow : d.Low P y D Ch (d.G D (d.grp a) + d.lo a + ny))
    (hT : d.Clr P y D (d.G D (d.grp r) + d.lo r + ny + 1))
    (hTL : d.G D (d.grp r) + d.lo r + ny + 1 < d.G D (d.grp a) + d.lo a + ny) :
    d.Nxt (#P + #Ch + ex) := by
  obtain ⟨har, haF'⟩ := mem_erase.1 haF
  obtain ⟨haS, haP⟩ := mem_sdiff.1 haF'
  have hlt : ∀ b ∈ (d.S \ P).erase r, b ≠ a → d.k a < d.k b := fun b hb hba =>
    lt_of_le_of_ne (hmin b hb) (fun h => hba (hd.hk (mem_sdiff.1 (mem_erase.1 hb).2).1 haS h.symm))
  have hFS : ∀ b ∈ (d.S \ P).erase r, b ∈ d.S := fun b hb => (mem_sdiff.1 (mem_erase.1 hb).2).1
  have hwa := hd.hw a haS
  have hCh : ∀ x ∈ Ch, x.1 ∈ P := fun x hx => (mem_tg.1 (hG.chsub hx)).1
  have hrP' : r ∉ insert a P := by rw [mem_insert]; push Not; exact ⟨fun h => har h.symm, hrP⟩
  -- the case of a skip charging `x0`
  have hskip : ∀ x0 ∈ d.tg P, x0 ∉ Ch → y x0.1 + d.G D x0.2 + d.τ x0.2 < d.G D (d.grp a) + d.lo a + ny + 2 →
      d.Nxt (#P + #Ch + ex) := by
    intro x0 hx0 hx0c hx0e
    refine ⟨.rdy r, P, y, D, insert x0 Ch, ny + 1, ex, ⟨hG.skip hx0 hx0c, ⟨hrS, hrP, hrlo,
      by simpa [add_assoc] using hT, fun b hb => ⟨?_, ?_⟩, hrk, hsh, fun h => by omega⟩⟩, ?_⟩
    · have := hd.pos_le (D := D) haS (hFS b hb) (hmin b hb)
      exact Low_skip (hlow.mono (by omega)) (by omega)
    · have := hd.pos_le (D := D) haS (hFS b hb) (hmin b hb); omega
    · rw [card_insert_of_notMem hx0c]; omega
  by_cases hc : d.Clr P y D (d.G D (d.grp a) + d.lo a + ny)
  · by_cases hu : d.w a = 2 ∧ ¬ d.Clr P y D (d.G D (d.grp a) + d.lo a + ny + 1)
    · obtain ⟨x0, hx0, hx0c, hx0e⟩ := hit (hlow.mono (Nat.le_succ _)) hu.2
      exact hskip x0 hx0 hx0c (by omega)
    · have hclr := hd.clr_conn haS hc (fun hw2 => by by_contra h; exact hu ⟨hw2, h⟩)
      have hG' := hG.place hd haS haP (hsh.gP hd haS haF) (hsh.kP hd hG.sub haF) hclr
      refine ⟨.rdy r, insert a P, Function.update y a ny, D, Ch, ny + 1, ex, ⟨hG', ⟨hrS, hrP',
        hrlo, ?_, fun b hb => ⟨?_, ?_⟩, fun b hb => hrk b (mem_erase_sdiff_insert.1 hb).1,
        hsh.place hd haS (fun b hb => (mem_erase_sdiff_insert.1 hb).1) (fun b hb => hFS b hb)
          (fun b hb => hlt b (mem_erase_sdiff_insert.1 hb).1 (mem_erase_sdiff_insert.1 hb).2),
        fun h => by omega⟩⟩, ?_⟩
      · have := Clr_place (ny := ny) hd haS haP hT hTL
        simpa [add_assoc] using this
      · obtain ⟨hbF, hba⟩ := mem_erase_sdiff_insert.1 hb
        have := hd.pos_lt (D := D) haS (hFS b hbF) (hlt b hbF hba)
        exact Low_place haP hCh (hlow.mono (by omega)) (fun e he => by omega)
      · obtain ⟨hbF, hba⟩ := mem_erase_sdiff_insert.1 hb
        have := hd.pos_le (D := D) haS (hFS b hbF) (hmin b hbF); omega
      · rw [card_insert_of_notMem haP]; omega
  · obtain ⟨x0, hx0, hx0c, hx0e⟩ := hit hlow hc
    exact hskip x0 hx0 hx0c (by omega)

theorem Sh_empty {P F : Finset β} (h : F = ∅) : d.Sh P F :=
  ⟨fun _ _ b hb => by simp [h] at hb, fun _ _ b hb => by simp [h] at hb⟩

/-- A step in mode `P1` ("one occupied value", `source/deeper/proof.tex` l.127–160). -/
theorem step_p1 (hd : d.H) (hG : d.GI P y D Ch ny ex) {r : β} (h1 : d.P1I r P y D Ch ny ex) :
    d.Nxt (#P + #Ch + ex) := by
  obtain ⟨hrS, hrP, hrlo, hlow, hrk, hsh, hex, hk⟩ := h1
  have hCh : ∀ x ∈ Ch, x.1 ∈ P := fun x hx => (mem_tg.1 (hG.chsub hx)).1
  have hFS : ∀ b ∈ (d.S \ P).erase r, b ∈ d.S := fun b hb => (mem_sdiff.1 (mem_erase.1 hb).2).1
  by_cases hc : d.Clr P y D (d.G D (d.grp r) + d.lo r + ny + 1)
  swap
  · obtain ⟨x0, hx0, hx0c, hx0e⟩ := hit hlow hc
    refine ⟨.p1 r, P, y, D, insert x0 Ch, ny + 1, ex,
      ⟨hG.skip hx0 hx0c, ⟨hrS, hrP, hrlo, ?_, hrk, hsh, hex, hk⟩⟩, ?_⟩
    · exact Low_skip (hlow.mono (by omega)) (by omega)
    · rw [card_insert_of_notMem hx0c]; omega
  have hcr : d.Clr P y D (d.G D (d.grp r) + d.lo r + (ny + 1)) := by simpa [add_assoc] using hc
  rcases ((d.S \ P).erase r).eq_empty_or_nonempty with hF | hF
  · refine ⟨.rdy r, P, y, D, Ch, ny + 1, 1, ⟨hG.extra hex, ⟨hrS, hrP, hrlo, hcr,
      by simp [hF], by simp [hF], Sh_empty hF, by simp [hF]⟩⟩, by omega⟩
  obtain ⟨a, haF, hmin⟩ := ((d.S \ P).erase r).exists_min_image d.k hF
  obtain ⟨har, haF'⟩ := mem_erase.1 haF
  obtain ⟨haS, haP⟩ := mem_sdiff.1 haF'
  have hlt : ∀ b ∈ (d.S \ P).erase r, b ≠ a → d.k a < d.k b := fun b hb hba =>
    lt_of_le_of_ne (hmin b hb) (fun h => hba (hd.hk (hFS b hb) haS h.symm))
  have hpos : d.G D (d.grp r) + d.lo r + 1 ≤ d.G D (d.grp a) + d.lo a := by
    have := hd.grp_lt (D := D) hrS (hrk a haF); have := hd.hw r hrS; omega
  have hFge : ∀ b ∈ (d.S \ P).erase r,
      d.G D (d.grp r) + d.lo r + 1 ≤ d.G D (d.grp b) + d.lo b := fun b hb => by
    have := hd.pos_le (D := D) haS (hFS b hb) (hmin b hb); omega
  by_cases hd2 : d.G D (d.grp r) + d.lo r + 2 ≤ d.G D (d.grp a) + d.lo a
  · exact try_rdy hd hG hrS hrP hrlo hex haF hmin hsh (fun b hb => (hrk b hb).le)
      (hlow.mono (by omega)) hc (by omega)
  have hwa := hd.hw a haS
  have hgP := hsh.gP hd haS haF
  have hkP := hsh.kP hd hG.sub haF
  have hrP' : r ∉ insert a P := by rw [mem_insert]; push Not; exact ⟨fun h => har h.symm, hrP⟩
  have hshp : d.Sh (insert a P) ((d.S \ insert a P).erase r) :=
    hsh.place hd haS (fun b hb => (mem_erase_sdiff_insert.1 hb).1) (fun b hb => hFS b hb)
      (fun b hb => hlt b (mem_erase_sdiff_insert.1 hb).1 (mem_erase_sdiff_insert.1 hb).2)
  by_cases hw1 : d.w a = 1
  · have hclr : ∀ e < d.w a, d.Clr P y D (d.G D (d.grp a) + d.lo a + e + ny) := by
      intro e he
      have e1 : d.G D (d.grp a) + d.lo a + e + ny = d.G D (d.grp r) + d.lo r + ny + 1 := by omega
      rw [e1]; exact hc
    refine ⟨.p1 r, insert a P, Function.update y a ny, D, Ch, ny + 1, ex,
      ⟨hG.place hd haS haP hgP hkP hclr, ⟨hrS, hrP', hrlo, ?_,
        fun b hb => hrk b (mem_erase_sdiff_insert.1 hb).1, hshp, hex, ?_⟩⟩, ?_⟩
    · exact Low_place haP hCh (hlow.mono (by omega)) (fun e he => by omega)
    · obtain ⟨b0, hb0, h0⟩ := hk; exact ⟨b0, mem_insert_of_mem hb0, h0⟩
    · rw [card_insert_of_notMem haP]; omega
  have hw2 : d.w a = 2 := by omega
  have hlo : d.lo a = 0 := hd.lo_conn haS hw2
  obtain ⟨b0, hb0, hkb0⟩ := hk
  have hk0 : d.k b0 < d.k a := hsh.s1 b0 hb0 a haF (fun h => hkb0 (hd.hrs b0 (hG.sub hb0) h))
  by_cases hc2 : d.Clr P y D (d.G D (d.grp r) + d.lo r + ny + 2)
  swap
  · obtain ⟨x0, hx0, hx0c, hx0e⟩ := hit (hlow.mono (by omega)) hc2
    refine ⟨.rdy r, P, y, D, insert x0 Ch, ny + 1, ex, ⟨hG.skip hx0 hx0c, ⟨hrS, hrP, hrlo, hcr,
      fun b hb => ⟨?_, ?_⟩, fun b hb => (hrk b hb).le, hsh, fun h => by omega⟩⟩, ?_⟩
    · have := hFge b hb; exact Low_skip (hlow.mono (by omega)) (by omega)
    · have := hFge b hb; omega
    · rw [card_insert_of_notMem hx0c]; omega
  by_cases hr1 : ∃ r1 ∈ (d.S \ P).erase r, d.grp r1 = d.grp a ∧ d.k a < d.k r1
  · obtain ⟨r1, hr1F, hr1g, hr1k⟩ := hr1
    obtain ⟨hr1r, hr1F'⟩ := mem_erase.1 hr1F
    obtain ⟨hr1S, hr1P⟩ := mem_sdiff.1 hr1F'
    obtain ⟨hr1lo, hr1w⟩ := hd.after_conn haS hr1S hw2 hr1g hr1k
    have hsum : d.G D (d.grp r1) + d.lo r1 + ny = d.G D (d.grp r) + d.lo r + ny + 2 := by
      rw [hr1g, hr1lo]; omega
    have hclr : ∀ e < d.w r1, d.Clr P y D (d.G D (d.grp r1) + d.lo r1 + e + ny) := by
      intro e he
      have e1 : d.G D (d.grp r1) + d.lo r1 + e + ny = d.G D (d.grp r) + d.lo r + ny + 2 := by omega
      rw [e1]; exact hc2
    have hnk : d.kids r1 = ∅ := hd.hrs r1 hr1S hr1lo
    have hG' := hG.place hd hr1S hr1P (fun b _ t ht => by simp [hnk] at ht)
      (fun b _ _ h => absurd hnk h) hclr
    have hrP1 : r ∉ insert r1 P := by
      rw [mem_insert]; push Not; exact ⟨fun h => hr1r h.symm, hrP⟩
    refine ⟨.rdy r, insert r1 P, Function.update y r1 ny, D, Ch, ny + 1, ex, ⟨hG', ⟨hrS, hrP1,
      hrlo, ?_, fun b hb => ⟨?_, ?_⟩, fun b hb => (hrk b (mem_erase_sdiff_insert.1 hb).1).le,
      hsh.place_rs hr1lo (fun b hb => (mem_erase_sdiff_insert.1 hb).1) (fun b hb => ?_),
      fun h => by omega⟩⟩, ?_⟩
    · have := Clr_place (ny := ny) hd hr1S hr1P hc (by omega)
      simpa [add_assoc] using this
    · have := hFge b (mem_erase_sdiff_insert.1 hb).1
      exact Low_place hr1P hCh (hlow.mono (by omega)) (fun e he => by omega)
    · have := hFge b (mem_erase_sdiff_insert.1 hb).1; omega
    · obtain ⟨hbF, -⟩ := mem_erase_sdiff_insert.1 hb
      rw [hr1g]
      rcases eq_or_ne b a with rfl | hba
      · exact le_rfl
      · exact hd.h3 a haS b (hFS b hbF) (hlt b hbF hba)
    · rw [card_insert_of_notMem hr1P]; omega
  push Not at hr1
  have hFgrp : ∀ b ∈ (d.S \ P).erase r, b ≠ a → d.κ (d.grp a) < d.κ (d.grp b) := by
    intro b hb hba
    have hkb := hlt b hb hba
    refine lt_of_le_of_ne (hd.h3 a haS b (hFS b hb) hkb) (fun h => ?_)
    have hg := hd.hκ (hd.hgrp a haS) (hd.hgrp b (hFS b hb)) h
    have := hr1 b hb hg.symm; omega
  by_cases hlast : ∀ b ∈ (d.S \ P).erase r, b = a
  · refine ⟨.rdy r, P, y, D, Ch, ny + 1, 1, ⟨hG.extra hex, ⟨hrS, hrP, hrlo, hcr,
      fun b hb => ⟨?_, ?_⟩, fun b hb => (hrk b hb).le, hsh,
      fun _ b hb b' hb' => (hlast b hb).trans (hlast b' hb').symm⟩⟩, by omega⟩
    · rw [hlast b hb]; exact hlow.mono (by omega)
    · rw [hlast b hb]; omega
  push Not at hlast
  obtain ⟨b1, hb1F, hb1a⟩ := hlast
  have hclr : ∀ e < d.w a, d.Clr P y D (d.G D (d.grp a) + d.lo a + e + ny) := by
    intro e he
    obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
    · have e1 : d.G D (d.grp a) + d.lo a + 0 + ny = d.G D (d.grp r) + d.lo r + ny + 1 := by omega
      rw [e1]; exact hc
    · have e1 : d.G D (d.grp a) + d.lo a + 1 + ny = d.G D (d.grp r) + d.lo r + ny + 2 := by omega
      rw [e1]; exact hc2
  refine ⟨.p2 r, insert a P, Function.update y a ny, D, Ch, ny + 1, ex,
    ⟨hG.place hd haS haP hgP hkP hclr, ⟨hrS, hrP', hrlo, ?_, fun b hb => ?_,
      fun b hb => hrk b (mem_erase_sdiff_insert.1 hb).1, hshp, hex,
      ⟨b0, mem_insert_of_mem hb0, hkb0⟩, ⟨b1, mem_erase_sdiff_insert.2 ⟨hb1F, hb1a⟩⟩⟩⟩, ?_⟩
  · exact Low_place haP hCh (hlow.mono (by omega)) (fun e he => by omega)
  · obtain ⟨hbF, hba⟩ := mem_erase_sdiff_insert.1 hb
    have := hd.grp_lt (D := D) haS (hFgrp b hbF hba)
    omega
  · rw [card_insert_of_notMem haP]; omega

/-- A step in mode `P2` ("two occupied values", `source/deeper/proof.tex` l.161–188). -/
theorem step_p2 (hd : d.H) (hG : d.GI P y D Ch ny ex) {r : β} (h2 : d.P2I r P y D Ch ny ex) :
    d.Nxt (#P + #Ch + ex) := by
  obtain ⟨hrS, hrP, hrlo, hlow, hrpos, hrk, hsh, hex, hk, hfne⟩ := h2
  have hCh : ∀ x ∈ Ch, x.1 ∈ P := fun x hx => (mem_tg.1 (hG.chsub hx)).1
  have hFS : ∀ b ∈ (d.S \ P).erase r, b ∈ d.S := fun b hb => (mem_sdiff.1 (mem_erase.1 hb).2).1
  by_cases hc : d.Clr P y D (d.G D (d.grp r) + d.lo r + ny + 2)
  swap
  · obtain ⟨x0, hx0, hx0c, hx0e⟩ := hit hlow hc
    refine ⟨.p2 r, P, y, D, insert x0 Ch, ny + 1, ex,
      ⟨hG.skip hx0 hx0c, ⟨hrS, hrP, hrlo, ?_, hrpos, hrk, hsh, hex, hk, hfne⟩⟩, ?_⟩
    · exact Low_skip (hlow.mono (by omega)) (by omega)
    · rw [card_insert_of_notMem hx0c]; omega
  have hcr : d.Clr P y D (d.G D (d.grp r) + d.lo r + (ny + 1) + 1) := by
    simpa [add_assoc] using hc
  obtain ⟨a, haF, hmin⟩ := ((d.S \ P).erase r).exists_min_image d.k hfne
  obtain ⟨har, haF'⟩ := mem_erase.1 haF
  obtain ⟨haS, haP⟩ := mem_sdiff.1 haF'
  have hlt : ∀ b ∈ (d.S \ P).erase r, b ≠ a → d.k a < d.k b := fun b hb hba =>
    lt_of_le_of_ne (hmin b hb) (fun h => hba (hd.hk (hFS b hb) haS h.symm))
  have hFge : ∀ b ∈ (d.S \ P).erase r, d.G D (d.grp a) + d.lo a ≤ d.G D (d.grp b) + d.lo b :=
    fun b hb => hd.pos_le (D := D) haS (hFS b hb) (hmin b hb)
  have hpa := hrpos a haF
  have hwa := hd.hw a haS
  have hgP := hsh.gP hd haS haF
  have hkP := hsh.kP hd hG.sub haF
  have hrP' : r ∉ insert a P := by rw [mem_insert]; push Not; exact ⟨fun h => har h.symm, hrP⟩
  have hshp : d.Sh (insert a P) ((d.S \ insert a P).erase r) :=
    hsh.place hd haS (fun b hb => (mem_erase_sdiff_insert.1 hb).1) (fun b hb => hFS b hb)
      (fun b hb => hlt b (mem_erase_sdiff_insert.1 hb).1 (mem_erase_sdiff_insert.1 hb).2)
  have hlowL : d.Low P y D Ch (d.G D (d.grp a) + d.lo a + ny) := hlow.mono (by omega)
  by_cases hcL : d.Clr P y D (d.G D (d.grp a) + d.lo a + ny)
  swap
  · obtain ⟨x0, hx0, hx0c, hx0e⟩ := hit hlowL hcL
    refine ⟨.p2b r, P, y, D, insert x0 Ch, ny + 1, ex, ⟨hG.skip hx0 hx0c, ⟨hrS, hrP, hrlo, hcr,
      fun b hb => ⟨?_, ?_⟩, hrk, hsh, hex⟩⟩, ?_⟩
    · have := hFge b hb; exact Low_skip (hlow.mono (by omega)) (by omega)
    · have := hFge b hb; omega
    · rw [card_insert_of_notMem hx0c]; omega
  by_cases hu : d.w a = 2 ∧ ¬ d.Clr P y D (d.G D (d.grp a) + d.lo a + ny + 1)
  · obtain ⟨hw2, hnc⟩ := hu
    have hlo : d.lo a = 0 := hd.lo_conn haS hw2
    by_cases hr2 : ∃ r2 ∈ (d.S \ P).erase r, d.grp r2 = d.grp a ∧ d.k a < d.k r2
    · obtain ⟨r2, hr2F, hr2g, hr2k⟩ := hr2
      obtain ⟨hr2lo, -⟩ := hd.after_conn haS (hFS r2 hr2F) hw2 hr2g hr2k
      obtain ⟨x0, hx0, hx0c, hx0e⟩ := hit (hlowL.mono (Nat.le_succ _)) hnc
      refine ⟨.p2s r r2, P, y, D, insert x0 Ch, ny + 1, ex, ⟨hG.skip hx0 hx0c, ⟨hrS, hrP, hrlo,
        hr2F, hr2lo, hcr, ?_, ?_, fun b hb => ?_, fun b hb => ?_, hrk, hsh, hex⟩⟩, ?_⟩
      · rw [hr2g, hr2lo]; exact Low_skip (hlow.mono (by omega)) (by omega)
      · rw [hr2g, hr2lo]; omega
      · have := hFge b (mem_erase.1 hb).2; rw [hr2g, hr2lo]; omega
      · rw [hr2g]
        rcases eq_or_ne b a with rfl | hba
        · exact le_rfl
        · exact hd.h3 a haS b (hFS b hb) (hlt b hb hba)
      · rw [card_insert_of_notMem hx0c]; omega
    push Not at hr2
    have hFgrp : ∀ b ∈ (d.S \ P).erase r, b ≠ a → d.κ (d.grp a) < d.κ (d.grp b) := by
      intro b hb hba
      have hkb := hlt b hb hba
      refine lt_of_le_of_ne (hd.h3 a haS b (hFS b hb) hkb) (fun h => ?_)
      have hg := hd.hκ (hd.hgrp a haS) (hd.hgrp b (hFS b hb)) h
      have := hr2 b hb hg.symm; omega
    rw [hlo, add_zero] at hlowL hcL hnc
    obtain ⟨xs, hκs, hxs, hxc, hG', hGeq, hGle, hLow', hClr'⟩ :=
      hG.gap hd haS haP hw2 (fun b hb => hsh.s2 b hb a haF) hkP hlowL hcL hnc
    have hGa := hGeq (d.grp a) le_rfl
    have hGr := hGeq (d.grp r) (hrk a haF).le
    refine ⟨.p2b r, insert a P, Function.update y a ny, insert xs.2 D, insert xs Ch, ny + 1, ex,
      ⟨hG', ⟨hrS, hrP', hrlo, ?_, fun b hb => ⟨?_, ?_⟩,
        fun b hb => hrk b (mem_erase_sdiff_insert.1 hb).1, hshp, hex⟩⟩, ?_⟩
    · rw [hGr]
      have := hClr' (d.G D (d.grp r) + d.lo r + (ny + 1) + 1) (by omega) hcr
      exact this
    · obtain ⟨hbF, hba⟩ := mem_erase_sdiff_insert.1 hb
      have := G_lt (D := insert xs.2 D) (hd.hgrp a haS) (hFgrp b hbF hba)
      have := hd.h6 a haS
      exact hLow'.mono (by omega)
    · obtain ⟨hbF, hba⟩ := mem_erase_sdiff_insert.1 hb
      have := G_lt (D := insert xs.2 D) (hd.hgrp a haS) (hFgrp b hbF hba)
      have := hd.h6 a haS
      omega
    · rw [card_insert_of_notMem haP, card_insert_of_notMem hxc]; omega
  have hclr := hd.clr_conn haS hcL (fun hw2 => by by_contra h; exact hu ⟨hw2, h⟩)
  refine ⟨.p2b r, insert a P, Function.update y a ny, D, Ch, ny + 1, ex,
    ⟨hG.place hd haS haP hgP hkP hclr, ⟨hrS, hrP', hrlo, ?_, fun b hb => ⟨?_, ?_⟩,
      fun b hb => hrk b (mem_erase_sdiff_insert.1 hb).1, hshp, hex⟩⟩, ?_⟩
  · exact Clr_place hd haS haP hcr (by omega)
  · obtain ⟨hbF, hba⟩ := mem_erase_sdiff_insert.1 hb
    have := hd.pos_lt (D := D) haS (hFS b hbF) (hlt b hbF hba)
    exact Low_place haP hCh (hlow.mono (by omega)) (fun e he => by omega)
  · obtain ⟨hbF, hba⟩ := mem_erase_sdiff_insert.1 hb
    have := hd.pos_lt (D := D) haS (hFS b hbF) (hlt b hbF hba)
    omega
  · rw [card_insert_of_notMem haP]; omega

/-- A step in mode `P2b`: the last advance before the pending leaf (l.188–196). -/
theorem step_p2b (hd : d.H) (hG : d.GI P y D Ch ny ex) {r : β} (h2 : d.P2bI r P y D Ch ny ex) :
    d.Nxt (#P + #Ch + ex) := by
  obtain ⟨hrS, hrP, hrlo, hclr, hfut, hrk, hsh, hex⟩ := h2
  rcases ((d.S \ P).erase r).eq_empty_or_nonempty with hF | hF
  · refine ⟨.rdy r, P, y, D, Ch, ny + 1, 1, ⟨hG.extra hex, ⟨hrS, hrP, hrlo,
      by simpa [add_assoc] using hclr, by simp [hF], by simp [hF], Sh_empty hF, by simp [hF]⟩⟩,
      by omega⟩
  obtain ⟨a, haF, hmin⟩ := ((d.S \ P).erase r).exists_min_image d.k hF
  exact try_rdy hd hG hrS hrP hrlo hex haF hmin hsh (fun b hb => (hrk b hb).le)
    (hfut a haF).1 hclr (hfut a haF).2

/-- A step in mode `P2s`: the right leaf `r2` goes before its connector (l.181–188). -/
theorem step_p2s (hd : d.H) (hG : d.GI P y D Ch ny ex) {r r2 : β}
    (h2 : d.P2sI r r2 P y D Ch ny ex) : d.Nxt (#P + #Ch + ex) := by
  obtain ⟨hrS, hrP, hrlo, hr2F, hr2lo, hclr, hlow2, hlt2, hfut2, hk2, hrk, hsh, hex⟩ := h2
  have hCh : ∀ x ∈ Ch, x.1 ∈ P := fun x hx => (mem_tg.1 (hG.chsub hx)).1
  obtain ⟨hr2r, hr2F'⟩ := mem_erase.1 hr2F
  obtain ⟨hr2S, hr2P⟩ := mem_sdiff.1 hr2F'
  have hcr : d.Clr P y D (d.G D (d.grp r) + d.lo r + (ny + 1)) := by simpa [add_assoc] using hclr
  have hFall : ∀ b ∈ (d.S \ P).erase r, b ≠ r2 →
      d.G D (d.grp r2) + d.lo r2 + ny < d.G D (d.grp b) + d.lo b + ny + 2 :=
    fun b hb hb2 => hfut2 b (mem_erase.2 ⟨hb2, hb⟩)
  by_cases hc : d.Clr P y D (d.G D (d.grp r2) + d.lo r2 + ny)
  · have hnk : d.kids r2 = ∅ := hd.hrs r2 hr2S hr2lo
    have hw1 : d.w r2 = 1 := by have := hd.h6 r2 hr2S; have := hd.hσ _ (hd.hgrp r2 hr2S); have := hd.hw r2 hr2S; omega
    have hclr2 : ∀ e < d.w r2, d.Clr P y D (d.G D (d.grp r2) + d.lo r2 + e + ny) := by
      intro e he
      have e1 : d.G D (d.grp r2) + d.lo r2 + e + ny = d.G D (d.grp r2) + d.lo r2 + ny := by omega
      rw [e1]; exact hc
    have hG' := hG.place hd hr2S hr2P (fun b _ t ht => by simp [hnk] at ht)
      (fun b _ _ h => absurd hnk h) hclr2
    have hrP2 : r ∉ insert r2 P := by
      rw [mem_insert]; push Not; exact ⟨fun h => hr2r h.symm, hrP⟩
    refine ⟨.rdy r, insert r2 P, Function.update y r2 ny, D, Ch, ny + 1, ex, ⟨hG', ⟨hrS, hrP2,
      hrlo, ?_, fun b hb => ⟨?_, ?_⟩, fun b hb => (hrk b (mem_erase_sdiff_insert.1 hb).1).le,
      hsh.place_rs hr2lo (fun b hb => (mem_erase_sdiff_insert.1 hb).1)
        (fun b hb => hk2 b (mem_erase_sdiff_insert.1 hb).1), fun h => by omega⟩⟩, ?_⟩
    · have := Clr_place (ny := ny) hd hr2S hr2P hclr hlt2
      simpa [add_assoc] using this
    · obtain ⟨hbF, hb2⟩ := mem_erase_sdiff_insert.1 hb
      have := hFall b hbF hb2
      exact Low_place hr2P hCh (hlow2.mono (by omega)) (fun e he => by omega)
    · obtain ⟨hbF, hb2⟩ := mem_erase_sdiff_insert.1 hb
      have := hFall b hbF hb2; omega
    · rw [card_insert_of_notMem hr2P]; omega
  · obtain ⟨x0, hx0, hx0c, hx0e⟩ := hit hlow2 hc
    refine ⟨.rdy r, P, y, D, insert x0 Ch, ny + 1, ex, ⟨hG.skip hx0 hx0c, ⟨hrS, hrP, hrlo, hcr,
      fun b hb => ⟨?_, ?_⟩, fun b hb => (hrk b hb).le, hsh, fun h => by omega⟩⟩, ?_⟩
    · rcases eq_or_ne b r2 with rfl | hb2
      · exact Low_skip (hlow2.mono (by omega)) (by omega)
      · have := hFall b hb hb2; exact Low_skip (hlow2.mono (by omega)) (by omega)
    · rcases eq_or_ne b r2 with rfl | hb2
      · omega
      · have := hFall b hb hb2; omega
    · rw [card_insert_of_notMem hx0c]; omega

/-- A step in mode `Rdy`: the pending leaf is placed. -/
theorem step_rdy (hd : d.H) (hG : d.GI P y D Ch ny ex) {r : β} (h2 : d.RdyI r P y D Ch ny ex) :
    d.Nxt (#P + #Ch + ex) := by
  obtain ⟨hrS, hrP, hrlo, hclr, hfut, hrk, hsh, hexu⟩ := h2
  have hCh : ∀ x ∈ Ch, x.1 ∈ P := fun x hx => (mem_tg.1 (hG.chsub hx)).1
  have hnk : d.kids r = ∅ := hd.hrs r hrS hrlo
  have hw1 : d.w r = 1 := by
    have := hd.h6 r hrS; have := hd.hσ _ (hd.hgrp r hrS); have := hd.hw r hrS; omega
  have hclr' : ∀ e < d.w r, d.Clr P y D (d.G D (d.grp r) + d.lo r + e + ny) := by
    intro e he
    have e1 : d.G D (d.grp r) + d.lo r + e + ny = d.G D (d.grp r) + d.lo r + ny := by omega
    rw [e1]; exact hclr
  have hG' := hG.place hd hrS hrP (fun b _ t ht => by simp [hnk] at ht)
    (fun b _ _ h => absurd hnk h) hclr'
  have hsd : d.S \ insert r P = (d.S \ P).erase r := by
    ext b; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
  refine ⟨.ord, insert r P, Function.update y r ny, D, Ch, ny + 1, ex, ⟨hG', ⟨fun b hb => ?_,
    ?_, fun h b hb b' hb' => hexu h b (hsd ▸ hb) b' (hsd ▸ hb')⟩⟩, ?_⟩
  · rw [hsd] at hb
    obtain ⟨h1, h2⟩ := hfut b hb
    exact Low_place hrP hCh (h1.mono (by omega)) (fun e he => by omega)
  · rw [hsd]
    exact hsh.place_rs hrlo subset_rfl hrk
  · rw [card_insert_of_notMem hrP]; omega

theorem step (hd : d.H) {md : Md β} (hI : d.Inv md P y D Ch ny ex) (hne : P ≠ d.S) :
    d.Nxt (#P + #Ch + ex) := by
  cases md with
  | ord =>
    exact step_ord hd hI.1 hI.2 (sdiff_nonempty.2 fun h => hne (subset_antisymm hI.1.sub h))
  | p1 r => exact step_p1 hd hI.1 hI.2
  | p2 r => exact step_p2 hd hI.1 hI.2
  | p2b r => exact step_p2b hd hI.1 hI.2
  | p2s r r2 => exact step_p2s hd hI.1 hI.2
  | rdy r => exact step_rdy hd hI.1 hI.2

end Steps

theorem init : d.Inv .ord ∅ (fun _ => d.y0) ∅ ∅ d.y0 0 := by
  refine ⟨⟨empty_subset _, by simp, le_rfl, by simp, by simp, by simp, fun x hx => ?_,
    empty_subset _, by simp, by simp, by simp⟩, ⟨fun b _ => ⟨by simp, by simp⟩,
    ⟨by simp, by simp⟩, by simp⟩⟩
  exact absurd (mem_tg.1 hx).1 (notMem_empty _)

theorem reach (hd : d.H) : ∀ n : ℕ, ∃ (md : Md β) (P : Finset β) (y : β → ℕ) (D : Finset γ)
    (Ch : Finset (β × γ)) (ny ex : ℕ), d.Inv md P y D Ch ny ex ∧ (P = d.S ∨ n ≤ #P + #Ch + ex)
  | 0 => ⟨.ord, ∅, fun _ => d.y0, ∅, ∅, d.y0, 0, init, Or.inr (Nat.zero_le _)⟩
  | n + 1 => by
    obtain ⟨md, P, y, D, Ch, ny, ex, hI, h⟩ := reach hd n
    by_cases hP : P = d.S
    · exact ⟨md, P, y, D, Ch, ny, ex, hI, Or.inl hP⟩
    · obtain ⟨md', P', y', D', Ch', ny', ex', hI', hlt⟩ := step hd hI hP
      refine ⟨md', P', y', D', Ch', ny', ex', hI', Or.inr ?_⟩
      rcases h with h | h
      · exact absurd h hP
      · omega

theorem Inv.gi {md : Md β} {P : Finset β} {y : β → ℕ} {D : Finset γ} {Ch : Finset (β × γ)}
    {ny ex : ℕ} (h : d.Inv md P y D Ch ny ex) : d.GI P y D Ch ny ex := by
  cases md <;> exact h.1

/-- The run of the greedy ends with every item processed. -/
theorem run (hd : d.H) : ∃ (y : β → ℕ) (D : Finset γ) (Ch : Finset (β × γ)) (ny ex : ℕ),
    d.GI d.S y D Ch ny ex := by
  obtain ⟨md, P, y, D, Ch, ny, ex, hI, h⟩ := reach hd (#d.S + #(d.tg d.S) + 2)
  have hG := hI.gi
  rcases h with h | h
  · exact ⟨y, D, Ch, ny, ex, h ▸ hG⟩
  · exfalso
    have h1 := card_le_card hG.sub
    have h2 := card_le_card (hG.chsub.trans (tg_mono hG.sub))
    have := hG.exle
    omega

end QD

/-- The queue greedy with right singles. Items `S` in key order `k`; groups `Gs` reserved in `κ`
order, block sizes `σ`, start `gx`; item `b` proposes `gx (grp b) + lo b + e + y b` for `e < w b`;
a group `t ∈ kids b` gets the incoming sum `y b + gx t + τ t`; `D` is the set of shifted groups. -/
theorem qgreedy2 {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset β) (k : β → ℕ) (Gs : Finset γ) (κ σ τ : γ → ℕ) (grp : β → γ) (lo w : β → ℕ)
    (kids : β → Finset γ) (y0 : ℕ)
    (hk : Set.InjOn k S) (hκ : Set.InjOn κ Gs)
    (hgrp : ∀ b ∈ S, grp b ∈ Gs) (hkids : ∀ b ∈ S, kids b ⊆ Gs)
    (h3 : ∀ b ∈ S, ∀ b' ∈ S, k b < k b' → κ (grp b) ≤ κ (grp b'))
    (h4 : ∀ b ∈ S, ∀ t ∈ kids b, κ (grp b) < κ t)
    (h5 : ∀ b ∈ S, ∀ b' ∈ S, k b < k b' → ∀ t ∈ kids b, ∀ t' ∈ kids b', κ t < κ t')
    (hw : ∀ b ∈ S, 1 ≤ w b ∧ w b ≤ 2)
    (h6 : ∀ b ∈ S, lo b + w b ≤ σ (grp b))
    (h7 : ∀ b ∈ S, ∀ b' ∈ S, grp b = grp b' → k b < k b' → lo b + w b ≤ lo b' + 1)
    (h8 : ∀ b ∈ S, w b = 2 → ∀ b' ∈ S, ∀ b'' ∈ S, grp b' = grp b → grp b'' = grp b →
      k b < k b' → k b < k b'' → b' ≠ b'' → ∀ b0 ∈ S, k b0 < k b → kids b0 = ∅)
    (hσ : ∀ t ∈ Gs, σ t ≤ 2)
    (hrs : ∀ b ∈ S, lo b = 1 → kids b = ∅)
    (hτ : ∀ t ∈ Gs, τ t < σ t ∧ τ t ≤ 1) :
    ∃ (y : β → ℕ) (D : Finset γ) (ny : ℕ),
      (∀ b ∈ S, y0 ≤ y b ∧ y b < ny) ∧
      (∀ b ∈ S, ∀ b' ∈ S, y b = y b' → b = b') ∧
      (∀ t ∈ D, ∃ b ∈ S, t ∈ kids b) ∧
      (∀ b ∈ S, ∀ b' ∈ S, ∀ e < w b, ∀ e' < w b',
        gx Gs κ σ D (grp b) + lo b + e + y b = gx Gs κ σ D (grp b') + lo b' + e' + y b' →
          b = b' ∧ e = e') ∧
      (∀ b ∈ S, ∀ b' ∈ S, ∀ t ∈ kids b, ∀ t' ∈ kids b',
        y b + gx Gs κ σ D t + τ t = y b' + gx Gs κ σ D t' + τ t' → t = t') ∧
      (∀ b ∈ S, ∀ e < w b, ∀ b' ∈ S, ∀ t ∈ kids b',
        gx Gs κ σ D (grp b) + lo b + e + y b ≠ y b' + gx Gs κ σ D t + τ t) ∧
      y0 ≤ ny ∧ ny + #D ≤ y0 + #S + #(S.biUnion kids) + 1 := by
  set d : QD β γ := ⟨S, k, Gs, κ, σ, τ, grp, lo, w, kids, y0⟩
  have hd : d.H := ⟨hk, hκ, hgrp, hkids, h3, h4, h5, hw, h6, h7, h8, hσ, hrs, hτ⟩
  obtain ⟨y, D, Ch, ny, ex, hG⟩ := d.run hd
  have htg : ∀ b ∈ S, ∀ t ∈ kids b, (b, t) ∈ d.tg S := fun b hb t ht =>
    QD.mem_tg.2 ⟨hb, hkids b hb ht, ht⟩
  refine ⟨y, D, ny, hG.ylt, hG.yinj, fun t ht => ?_, hG.sinj, ?_, ?_, hG.y0le, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hG.dsub t ht
    obtain ⟨h1, -, h3⟩ := QD.mem_tg.1 (hG.chsub hx)
    exact ⟨x.1, h1, h3⟩
  · intro b hb b' hb' t ht t' ht' h
    rcases lt_trichotomy (κ t) (κ t') with hl | hl | hl
    · have := hG.imono _ (htg b hb t ht) _ (htg b' hb' t' ht') hl
      exact absurd h (ne_of_lt this)
    · exact hκ (hkids b hb ht) (hkids b' hb' ht') hl
    · have := hG.imono _ (htg b' hb' t' ht') _ (htg b hb t ht) hl
      exact absurd h (ne_of_gt this)
  · intro b hb e he b' hb' t ht
    exact hG.si b hb e he _ (htg b' hb' t ht)
  · have hinj : Set.InjOn Prod.snd (Ch : Set (β × γ)) := by
      intro x hx x' hx' h
      obtain ⟨h1, -, h3⟩ := QD.mem_tg.1 (hG.chsub hx)
      obtain ⟨h1', -, h3'⟩ := QD.mem_tg.1 (hG.chsub hx')
      exact Prod.ext (hd.kids_disj h1 h1' h3 (h ▸ h3')) h
    have hsub : Ch.image Prod.snd ⊆ S.biUnion kids := by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
      obtain ⟨h1, -, h3⟩ := QD.mem_tg.1 (hG.chsub hx)
      exact mem_biUnion.2 ⟨x.1, h1, h3⟩
    have := card_le_card hsub
    rw [card_image_of_injOn hinj] at this
    have hc : ny + #D ≤ y0 + #S + #Ch + ex := hG.cnt
    have := hG.exle
    omega

end SevenFifths
