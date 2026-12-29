import SFTable
import SFLists
import SFBridge
import SFStage
import SFGen
import SFEnum
import SFMax
import SFRates

/-!
# The local classification [L] (`source/zero/scores.tex`) as sub-interfaces

Lookups in the generated tables (`SFTable.lean`), the tree–tuple bridge, and the savings used by
`SFScreenP.lean`, where the classification of menus and terminals is proved.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-! ## Lookups -/

/-- Group and score of a listed continuation tuple. -/
def clsOf (τ : Tup) : Option GD := (tab.find? fun e => e.τ == τ).map Ent.c

/-- Retained widths `(a, b) = (A + 1, B + 1)` of a listed tuple. -/
def wdTab (τ : Tup) : List (ℕ × ℕ) := ((tab.find? fun e => e.τ == τ).map Ent.w).getD []

/-- Retained widths, with the two partition-dependent tuples of `source/zero/scores.tex`
l.168–172 (`b` from `deschoices` per partition; `mc` = centres of the mixed parent, `p2` = some
pure parent has exactly two centres). -/
def wd (τ : Tup) (mc : ℕ) (p2 : Bool) : List (ℕ × ℕ) :=
  if τ = ⟨1, 3, 5, 0, 1, 0, 0⟩ then
    (if mc = 3 then [] else [(12, 11)]) ++ (if mc = 1 ∧ p2 = true then [] else [(11, 12)])
  else if τ = ⟨0, 3, 6, 0, 1, 0, 0⟩ then
    (if mc ≤ 2 then [(11, 12)] else []) ++ (if mc = 1 ∧ p2 = true then [] else [(10, 13)])
  else wdTab τ

/-- Terminal score code of a listed terminal tuple. -/
def termOf (τ : Tup) : Option TD := (ttab.find? fun e => e.τ == τ).map TEnt.c

/-- Widths `(A, B)` of a terminal tuple of score two. -/
def twid (τ : Tup) : Option (ℕ × ℕ) := (ttab.find? fun e => e.τ == τ).bind TEnt.w

/-- Every table entry has a width (checked per chunk). -/
theorem tab_w0 : tab0.all (fun e => !e.w.isEmpty) = true := by decide +kernel
theorem tab_w1 : tab1.all (fun e => !e.w.isEmpty) = true := by decide +kernel
theorem tab_w2 : tab2.all (fun e => !e.w.isEmpty) = true := by decide +kernel
theorem tab_w3 : tab3.all (fun e => !e.w.isEmpty) = true := by decide +kernel
theorem tab_w4 : tab4.all (fun e => !e.w.isEmpty) = true := by decide +kernel
theorem tab_w5 : tab5.all (fun e => !e.w.isEmpty) = true := by decide +kernel
theorem tab_w6 : tab6.all (fun e => !e.w.isEmpty) = true := by decide +kernel
theorem tab_w7 : tab7.all (fun e => !e.w.isEmpty) = true := by decide +kernel
theorem tab_w8 : tab8.all (fun e => !e.w.isEmpty) = true := by decide +kernel
theorem tab_w9 : tab9.all (fun e => !e.w.isEmpty) = true := by decide +kernel
theorem tab_w10 : tab10.all (fun e => !e.w.isEmpty) = true := by decide +kernel
theorem tab_w11 : tab11.all (fun e => !e.w.isEmpty) = true := by decide +kernel
theorem tab_w : tab.all (fun e => !e.w.isEmpty) = true := by
  simp only [tab, List.all_append, tab_w0, tab_w1, tab_w2, tab_w3, tab_w4, tab_w5, tab_w6, tab_w7, tab_w8, tab_w9, tab_w10, tab_w11, Bool.and_self]

theorem wdTab_ne {τ : Tup} {c : GD} (h : clsOf τ = some c) : wdTab τ ≠ [] := by
  unfold clsOf at h
  unfold wdTab
  cases hf : tab.find? (fun e => e.τ == τ) with
  | none => simp [hf] at h
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    have := List.all_eq_true.1 tab_w e he
    simp only [Option.map_some, Option.getD_some]
    cases hw : e.w with
    | nil => simp [hw] at this
    | cons _ _ => simp

theorem wd_ne {τ : Tup} {c : GD} (h : clsOf τ = some c) (mc : ℕ) (p2 : Bool) : wd τ mc p2 ≠ [] := by
  unfold wd
  split_ifs <;> simp_all [wdTab_ne h]


theorem tab_find {τ : Tup} {c : GD} (h : clsOf τ = some c) :
    ∃ e ∈ tab, e.τ = τ ∧ e.c = c ∧ wdTab τ = e.w := by
  unfold clsOf at h
  unfold wdTab
  cases hf : tab.find? (fun e => e.τ == τ) with
  | none => simp [hf] at h
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    have hτ := List.find?_some hf
    simp only [hf, Option.map_some, Option.some.injEq] at h
    exact ⟨e, he, by simpa using hτ, h, by simp⟩

/-- J entries: `s = h = 0`, the single width `(1, t)`, `d = 2 + 2t`; V entries: `a ≥ 3`, `b ≥ 1`
(checked per chunk). -/
def entOK (e : Ent) : Bool :=
  (e.c.g != .J || (e.τ.s == 0 && e.τ.h == 0 && e.w == [(1, e.τ.t)] && decide (e.c.d = 2 + 2 * e.τ.t)))
    && (e.c.g != .V || e.w.all fun w => decide (3 ≤ w.1 ∧ 1 ≤ w.2))
    && (e.τ != ⟨1, 3, 5, 0, 1, 0, 0⟩ && e.τ != ⟨0, 3, 6, 0, 1, 0, 0⟩ || e.c.g == .F)
theorem tab_ok0 : tab0.all entOK = true := by decide +kernel
theorem tab_ok1 : tab1.all entOK = true := by decide +kernel
theorem tab_ok2 : tab2.all entOK = true := by decide +kernel
theorem tab_ok3 : tab3.all entOK = true := by decide +kernel
theorem tab_ok4 : tab4.all entOK = true := by decide +kernel
theorem tab_ok5 : tab5.all entOK = true := by decide +kernel
theorem tab_ok6 : tab6.all entOK = true := by decide +kernel
theorem tab_ok7 : tab7.all entOK = true := by decide +kernel
theorem tab_ok8 : tab8.all entOK = true := by decide +kernel
theorem tab_ok9 : tab9.all entOK = true := by decide +kernel
theorem tab_ok10 : tab10.all entOK = true := by decide +kernel
theorem tab_ok11 : tab11.all entOK = true := by decide +kernel
theorem tab_ok : tab.all entOK = true := by
  simp only [tab, List.all_append, tab_ok0, tab_ok1, tab_ok2, tab_ok3, tab_ok4, tab_ok5, tab_ok6, tab_ok7, tab_ok8, tab_ok9, tab_ok10, tab_ok11, Bool.and_self]

theorem ent_of {τ : Tup} {c : GD} (h : clsOf τ = some c) :
    ∃ e ∈ tab, e.τ = τ ∧ e.c = c ∧ wdTab τ = e.w ∧ entOK e = true := by
  obtain ⟨e, he, h1, h2, h3⟩ := tab_find h
  exact ⟨e, he, h1, h2, h3, List.all_eq_true.1 tab_ok e he⟩

theorem wd_eq {τ : Tup} {c : GD} (h : clsOf τ = some c) (hg : c.g ≠ .F) (mc : ℕ) (p2 : Bool) :
    wd τ mc p2 = wdTab τ := by
  obtain ⟨e, -, rfl, rfl, -, hok⟩ := ent_of h
  unfold entOK at hok
  have : e.τ ≠ ⟨1, 3, 5, 0, 1, 0, 0⟩ ∧ e.τ ≠ ⟨0, 3, 6, 0, 1, 0, 0⟩ := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hok
    tauto
  unfold wd
  rw [if_neg this.1, if_neg this.2]

/-- The seven shapes `X` of `source/zerox/proof.tex` Lemma 1 (parent words, `allshapes` order)
with their widths `(A, B)` (`widths(a, 0, 0)`). -/
def Xlist : List (List ℕ × ℕ × ℕ) :=
  [([0, 0, 1, 2, 2, 3, 4, 5], 5, 6),
   ([0, 0, 1, 2, 2, 2, 3, 4, 5, 6, 6], 6, 9), ([0, 0, 1, 1, 2, 2, 3, 4, 5, 6, 6], 6, 9),
   ([0, 0, 1, 1, 1, 2, 3, 4, 5, 6, 6], 6, 9),
   ([0, 0, 1, 2, 2, 2, 2, 2, 3, 4, 5, 6, 7, 8], 8, 11),
   ([0, 0, 1, 1, 2, 2, 2, 2, 3, 4, 5, 6, 7, 8], 8, 11),
   ([0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 5, 6, 7, 8], 8, 11)]

/-- `W = (2*, 2*)` at `(A - 1, B - 1)` is paid on every `X` shape (`n = |w| + 1`, three marks). -/
theorem Xlist_paid : Xlist.all (fun e => 6 * (e.2.1 - 1 + (e.2.2 - 1)) + 24 ≤
    8 * (e.1.length + 1) + 2 * 3) = true := by decide +kernel

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-- Retained widths at `u`. -/
noncomputable def wdT (u : V) : List (ℕ × ℕ) := wd (tupOf T u) (mixC T u) (pure2 T u)

/-! ## Bridge (sub-interfaces; counting in the tree) -/

/-- **Bridge 1** (`source/cut/proof.tex` l.262–266): `n₀ = 1 + s + 2M + E` for the tuple. -/
theorem tup_n0 (u : V) : n0 T u = (tupOf T u).n0 := tup_n0' T u

/-- **Bridge 2** (`source/cut/proof.tex` l.265, `source/zero/proof.tex` l.108–110): the lower
bound `η` is a mark (a bare grandchild, or a centre with a single leaf). -/
theorem tup_eta (u : V) (h : (tupOf T u).eta = 1) : T.Marked u := tup_eta' T u h

/-- **Bridge 3**: the tuple of a vertex is valid (every height-two parent has a centre; centres,
mixed parents and extra bare grandchildren exist only under height-two / mixed parents). -/
theorem tup_valid (u : V) : Valid (tupOf T u) := tup_valid' T u

/-- **Bridge 3b**: a terminal of `J` has a height-two child. -/
theorem tup_term_s (u : V) (hu : T.HtGe 3 u) (h0 : memb T u = ∅) : 0 < (tupOf T u).s :=
  tup_term_s' T u hu h0

/-- **Bridge 4**: `s = h = 0` is the bare type `J`. -/
theorem tup_J (u : V) (h : (tupOf T u).s = 0 ∧ (tupOf T u).h = 0) : JType T u := tup_J' T u h

/-- **Bridge 5**: the extra terminal mark of `source/zero/scores.tex` l.28–29 (second marking
rule of `Marked`: height three, one nonleaf child, at most one leaf child). -/
theorem tup_mark2 (u : V) (hu : T.HtGe 3 u) (h0 : memb T u = ∅) (hl : (tupOf T u).h + (tupOf T u).l = 0)
    (hs : (tupOf T u).s = 1) (ht : (tupOf T u).t ≤ 1) : T.Marked u := tup_mark2' T u hu h0 hl hs ht

/-! ## Realised scores and the constructions (sub-interfaces) -/

/-- A score `d` realised by a saving of kind `k` at widths `(A, B)` with a mark bound `η`
(`d = sc` is `Q₀ - 6C`, `source/zero/proof.tex` l.104–107); virtual widths have `A ≥ 1`. -/
def Real (u : V) (k : Kind) (d : ℤ) : Prop :=
  ∃ A B, Sav T col u k A B ∧ sc T u (A + 1) (B + 1) (tupOf T u).eta = d ∧ (k = .virt → 1 ≤ A)

theorem forced_ord {u : V} {A B : ℕ} (h : Sav T col u .forced A B) : Sav T col u .ord A B :=
  fun x hx ok σ A1 B1 hσ hp => h x hx ok σ A1 B1 hσ (hp.mono (fun _ _ _ h => by simp at h)
    (fun _ => le_rfl) (fun _ => le_rfl))

theorem Real.ord {u : V} {d : ℤ} (h : Real T col u .forced d) : Real T col u .ord d := by
  obtain ⟨A, B, hs, hd, -⟩ := h
  exact ⟨A, B, forced_ord T col hs, hd, by simp⟩

/-- A terminal unit serves as a virtual member (`source/cut/proof.tex` l.286–289); `A ≥ 1` since
`s > 0` gives a grandchild. -/
theorem term_virt (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {u : V}
    (hs : 0 < (tupOf T u).s) {d : ℤ} (h : Real T col u .term d) : Real T col u .virt d := by
  obtain ⟨A, B, hS, hd, -⟩ := h
  obtain ⟨hv, hA⟩ := virt_of_uprof T col hcol hs hS
  exact ⟨A, B, hv, hd, fun _ => hA⟩

/-- **Tool: continuation from a slot** (`source/deeper/proof.tex` l.600–613,
`source/arc/proof.tex` l.545–554): the member is placed at `y` with `λ` initial holes, its other
side translated by `W`, and the guards of `Z` from `W + y` on shifted down. Not on the assembly
path; the intended way to produce `Sav .forced/.ord` in the constructions. -/
theorem cont_of_slot (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {a b : ℕ}
    {forced : Bool} (h : Slot T.par col (shortT T u) u a b forced) :
    Cont T col u (fun _ => True) forced a b :=
  cont_of_slot' T col hcol u h

/-- **[F] Lemma 3 and extras** (`source/fifth/proof.tex` l.163–190 savings S1–S7, l.193–211
forced; `source/cut/proof.tex` l.318–326): the forced savings of `rates`, also as terminal
savings. Computed at `t' ≤ t` direct leaves (restoration, `source/zero/scores.tex`
l.143–151). -/
theorem real_ratesF (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) (hu : T.HtGe 3 u)
    (hs : 0 < (tupOf T u).s) {t' : ℕ} (ht : t' ≤ (tupOf T u).t) :
    Real T col u .forced (Scr.formula (tupOf T u) + 6 * (Scr.rates ((tupOf T u).wt t')).1) ∧
    Real T col u .term (Scr.formula (tupOf T u) + 6 * (Scr.rates ((tupOf T u).wt t')).1) := by
  obtain ⟨A, B, hf, htm, hsc⟩ := ratesF_sav T col hcol u hs ht
  exact ⟨⟨A, B, hf, hsc, by simp⟩, ⟨A, B, htm, hsc, by simp⟩⟩

/-- **First refinement of `generic`** (`hb + pa + g`; [D] Lemma 7 with [A] Lemma 14,
`source/cut/proof.tex` l.357–372): PROVED via `gen_sav` (SFEnum). -/
theorem real_generic1 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    (hs : 0 < (tupOf T u).s) {g : ℕ} (hg : g ≤ min (tupOf T u).h ((tupOf T u).P - 1)) :
    Real T col u .forced (Scr.formula (tupOf T u) + 6 * ((Scr.cutR ((tupOf T u).h + (tupOf T u).l +
      (tupOf T u).ρ) (tupOf T u).h ((tupOf T u).h - g) true + Scr.cutR ((tupOf T u).P + (tupOf T u).e)
      (tupOf T u).P ((tupOf T u).P - 1 - g) true + g : ℕ) : ℤ)) ∧
    Real T col u .term (Scr.formula (tupOf T u) + 6 * ((Scr.cutR ((tupOf T u).h + (tupOf T u).l +
      (tupOf T u).ρ) (tupOf T u).h ((tupOf T u).h - g) true + Scr.cutR ((tupOf T u).P + (tupOf T u).e)
      (tupOf T u).P ((tupOf T u).P - 1 - g) true + g : ℕ) : ℤ)) := by
  have hP : 1 ≤ (tupOf T u).P := le_trans hs (tup_valid T u).1
  set n1 := (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ
  set n2 := (tupOf T u).P + (tupOf T u).e
  set b := Scr.cutR n1 (tupOf T u).h ((tupOf T u).h - g) true with hbdef
  set c := Scr.cutR n2 (tupOf T u).P ((tupOf T u).P - 1 - g) true with hcdef
  have hb : b ≤ (tupOf T u).h - g := by
    rcases Nat.eq_zero_or_pos n1 with h0 | h0
    · rw [hbdef, Scr.cutR_eq, if_pos (Or.inl h0)]; exact Nat.zero_le _
    · exact (Scr.cutR_spec _ _ _ _).2 h0
  have hc : c ≤ (tupOf T u).P - 1 - g := (Scr.cutR_spec _ _ _ _).2 (by omega)
  obtain ⟨A, B, hf, ht, hsc⟩ := gen_sav T col hcol u (g := g) (b := b) (c := c)
    (by omega) (by omega) hb (Scr.cutR_spec _ _ _ _).1 (Scr.cutR_spec _ _ _ _).1
  have e : sc T u (A + 1) (B + 1) (tupOf T u).eta =
      Scr.formula (tupOf T u) + 6 * ((b + c + g : ℕ) : ℤ) := by rw [hsc]; push_cast; ring
  exact ⟨⟨A, B, hf, e, by simp⟩, ⟨A, B, ht, e, by simp⟩⟩

/-- **Second refinement of `generic`** (`mb + cut(J) + g`; [A] Theorem 5 with [F] l.193–211,
`source/cut/proof.tex` l.374–382): needs profiles.tex Lemma 1 case M (`stage_max`). -/
theorem real_generic2 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) (hu : T.HtGe 3 u)
    (hs : 0 < (tupOf T u).s) {g : ℕ} (hg : g ≤ min (tupOf T u).h ((tupOf T u).P - 1))
    (hg2 : g ≤ ((tupOf T u).h + 1) / 2) :
    Real T col u .forced (Scr.formula (tupOf T u) + 6 * ((max (((tupOf T u).s - (tupOf T u).l) / 3)
      (Scr.pureR (tupOf T u).s (tupOf T u).l (tupOf T u).P) + Scr.cutR ((tupOf T u).P + (tupOf T u).e)
      (tupOf T u).P ((tupOf T u).P - 1 - g) false + g : ℕ) : ℤ)) ∧
    Real T col u .term (Scr.formula (tupOf T u) + 6 * ((max (((tupOf T u).s - (tupOf T u).l) / 3)
      (Scr.pureR (tupOf T u).s (tupOf T u).l (tupOf T u).P) + Scr.cutR ((tupOf T u).P + (tupOf T u).e)
      (tupOf T u).P ((tupOf T u).P - 1 - g) false + g : ℕ) : ℤ)) := by
  obtain ⟨A, B, hf, ht, hsc⟩ := gen2_sav T col hcol u hs hg hg2
  exact ⟨⟨A, B, hf, hsc, by simp⟩, ⟨A, B, ht, hsc, by simp⟩⟩

/-- **[D] Lemma 7 (g, b, u) with [A] Lemma 14, and [A] Theorem 5 with [F] l.193–211**
(`source/cut/proof.tex` l.336–382, improved first indices `source/zero/scores.tex` l.75–91):
the two list refinements `generic`, forced and terminal. -/
theorem real_generic (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) (hu : T.HtGe 3 u)
    (hs : 0 < (tupOf T u).s) :
    Real T col u .forced (Scr.formula (tupOf T u) + 6 * (Scr.generic (tupOf T u) : ℤ)) ∧
    Real T col u .term (Scr.formula (tupOf T u) + 6 * (Scr.generic (tupOf T u) : ℤ)) := by
  obtain ⟨g, hg, h | ⟨hg2, h⟩⟩ := Scr.generic_cases (tupOf T u) <;> rw [h]
  · exact real_generic1 T col hcol u hs hg
  · exact real_generic2 T col hcol u hu hs hg hg2

theorem Real.of_or {u : V} {k : Kind} {d1 d2 c : ℤ} (h1 : Real T col u k d1) (h2 : Real T col u k d2)
    (hc : c = d1 ∨ c = d2) : Real T col u k c := by
  rcases hc with rfl | rfl <;> assumption

/-! ## Cutoffs and the finite screen -/

/-- **First saving of [F]** (scores l.96–97): `e + ℓ + ρ ≥ s + 8`. -/
theorem cut_E (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) (hu : T.HtGe 3 u)
    (hs : 0 < (tupOf T u).s) (hE : (tupOf T u).s + 8 ≤ (tupOf T u).e + (tupOf T u).l + (tupOf T u).ρ) :
    ∃ d, 8 ≤ d ∧ Real T col u .forced d ∧ Real T col u .term d := by
  have h := real_ratesF T col hcol u hu hs (le_refl (tupOf T u).t)
  rw [Scr.wt_self] at h
  exact ⟨_, Scr.cutE_arith _ hE, h⟩

/-- **[F] l.1365–1381** (trailing bound; scores l.97–100): `P ≥ 3`, `e + min(h, P) ≥ s + 5`. -/
theorem cut_E3 (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) (hu : T.HtGe 3 u)
    (hs : 0 < (tupOf T u).s) (hP : 3 ≤ (tupOf T u).P)
    (hE : (tupOf T u).s + 5 ≤ (tupOf T u).e + min (tupOf T u).h (tupOf T u).P) :
    ∃ d, 8 ≤ d ∧ Real T col u .forced d ∧ Real T col u .term d := by
  have h := real_ratesF T col hcol u hu hs (le_refl (tupOf T u).t)
  rw [Scr.wt_self] at h
  exact ⟨_, Scr.cutE3_arith _ hP hE, h⟩

/-- **Half-list estimate** (`source/cut/proof.tex` l.522–531 with [H]; scores l.101–102):
`h + P ≥ 3s + 26`. -/
theorem cut_M (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) (hu : T.HtGe 3 u)
    (hs : 0 < (tupOf T u).s) (hM : 3 * (tupOf T u).s + 26 ≤ (tupOf T u).h + (tupOf T u).P) :
    ∃ d, 8 ≤ d ∧ Real T col u .forced d ∧ Real T col u .term d := by
  by_cases hE : (tupOf T u).s + 8 ≤ (tupOf T u).e + (tupOf T u).l + (tupOf T u).ρ
  · have h := real_ratesF T col hcol u hu hs (le_refl (tupOf T u).t)
    rw [Scr.wt_self] at h
    exact ⟨_, Scr.cutE_arith _ hE, h⟩
  · obtain ⟨A, B, hf, ht, hsc⟩ := half_sav T col hcol u hs
    exact ⟨_, Scr.cutM_arith _ hM (by omega), ⟨A, B, hf, hsc, by simp⟩, ⟨A, B, ht, hsc, by simp⟩⟩

end Tree

/-- The screened region (`source/zero/scores.tex` l.95–102, 114–127; `core.screen` loops). -/
def InRegion (τ : Tup) : Prop :=
  τ.P ≤ 39 ∧ τ.h + τ.P < 3 * τ.s + 26 ∧ τ.e + τ.l + τ.ρ ≤ τ.s + 7 ∧
    (3 ≤ τ.P → τ.e + min τ.h τ.P ≤ τ.s + 4)

instance (τ : Tup) : Decidable (InRegion τ) := by unfold InRegion; infer_instance

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

/-! ## Retained widths by group (sub-interfaces) -/

/-- **J widths**: the bare charge `C = 0` at `(a, b) = (1, t)` (scores l.210–211; the `t` leaves
take the first free second positions, the continuation follows, cf. `fit_J_word`). -/
theorem wd_J (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) (hu : T.HtGe 3 u)
    (hm : (memb T u).Nonempty) {c : GD} (hc : clsOf (tupOf T u) = some c) (hg : c.g = .J)
    {a b : ℕ} (hab : (a, b) ∈ wdT T u) :
    Chg T col u c.g a b ∧ sc T u a b (tupOf T u).eta = c.d := by
  obtain ⟨e, -, hτ, hce, hw, hok⟩ := ent_of hc
  unfold entOK at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨hJ, -⟩, -⟩ := hok
  rcases hJ with h | ⟨⟨⟨hs, hh⟩, hw1⟩, hd2⟩
  · exact absurd (hce ▸ hg) h
  have hab' : (a, b) ∈ e.w := by
    have := wd_eq hc (by rw [hg]; decide) (mixC T u) (pure2 T u)
    unfold wdT at hab; rw [this, hw] at hab; exact hab
  rw [hw1] at hab'
  simp only [List.mem_singleton, Prod.mk.injEq] at hab'
  obtain ⟨rfl, rfl⟩ := hab'
  have hs0 : (tupOf T u).s = 0 := hτ ▸ hs
  have hh0 : (tupOf T u).h = 0 := hτ ▸ hh
  refine ⟨?_, ?_⟩
  · rw [hg]
    show Cont T col u (fun _ => True) false 1 e.τ.t
    rw [hτ]
    exact cont_of_slot' T col hcol u (slot_J T col hcol (tup_J T u ⟨hs0, hh0⟩))
  · obtain ⟨-, hl, hPe, hρ⟩ := tup_valid T u
    have hPe' := hPe hs0
    have hl0 : (tupOf T u).l = 0 := by omega
    have hρ0 := hρ (by omega)
    have heta : (tupOf T u).eta = 0 := by unfold Tup.eta Tup.T; rw [if_neg]; omega
    have hn := tup_n0 T u
    unfold Tup.n0 Tup.M Tup.E at hn
    have hs2 : s2 T u = (tupOf T u).s := rfl
    rw [← hce, hd2, hτ, heta]
    unfold sc
    rw [hn, hs2]
    simp only [hs0, hh0, hPe'.1, hPe'.2, hl0, hρ0]
    push_cast; ring

/-! ## [L] for continuations (sub-interfaces) -/

/-! ## [L] for terminals (sub-interfaces) -/

/-- Every terminal tuple of score two has widths (data). -/
theorem ttab_w : ttab.all (fun e => e.c != .p2 || e.w.isSome) = true := by decide +kernel

end Tree

end SevenFifths
