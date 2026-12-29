import SFScCut2
import SFTable
import SFScCoef

/-!
# `wd_R`: explicit-width forced charges (`source-18b/zero/scores.tex` l.164–168)

Every `R` width of `tab` is `(T + L + P - b + 1, t + L + D + P - 1 - (g + c) + 1)` for a first
saving `b`, a last saving `c` and a step `g` of `generic` (`avg`: [D] Lemma 7 / [A] Thm 5 lists;
`arb`: the mixed refinement of [A] Thm 5). `avgW` and `arbW` give these charges with the widths
explicit; the score depends only on the tuple and `a + b` (`sc_eq`).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- The score `sc` as a function of the tuple. -/
def scT (τ : Tup) (a b : ℕ) : ℤ :=
  2 * (τ.n0 : ℤ) + 2 * ((τ.s : ℤ) + τ.eta) - 6 * ((a : ℤ) + b - τ.n0)

namespace Scr

theorem pureV_mono (s l p : ℕ) : (pureV s l p).Pairwise (· ≤ ·) := by
  unfold pureV
  rw [List.pairwise_map]
  refine List.Pairwise.imp (fun {a b} (hab : a < b) => ?_) List.pairwise_lt_range
  have : ((a + 1) * (s - l) - 1) / (p - l) ≤ ((b + 1) * (s - l) - 1) / (p - l) :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) _)
  have : ((((a + 1) * (s - l) - 1) / (p - l) : ℕ) : ℤ) ≤
      ((((b + 1) * (s - l) - 1) / (p - l) : ℕ) : ℤ) := by exact_mod_cast this
  exact min_le_min le_rfl this

theorem sub_mono {d : List ℤ} (h : d.Pairwise (· ≤ ·)) (a : ℤ) :
    (d.map (· - a)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]; exact h.imp fun h => by omega

end Scr

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

open Classical

theorem sc_eq (u : V) (a b : ℕ) : sc T u a b (tupOf T u).eta = scT (tupOf T u) a b := by
  unfold sc scT; rw [tup_n0' T u]; rfl

/-- **`avg`** (`ordhyp_gen`, `lemma1_ord`): the forced charge at explicit widths. -/
theorem avgW (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {g b c : ℕ}
    (hgh : g ≤ (tupOf T u).h) (hgP : g + c + 1 ≤ (tupOf T u).P) (hb : b ≤ (tupOf T u).h - g)
    (h1 : Scr.ListOK ((Scr.cutV ((tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ) (tupOf T u).h
      ((tupOf T u).h - g) true).map (· - (b : ℤ))))
    (h2 : Scr.ListOK ((Scr.cutV ((tupOf T u).P + (tupOf T u).e) (tupOf T u).P
      ((tupOf T u).P - 1 - g) true).map (· - (c : ℤ)))) :
    Cont T col u (fun _ => True) true
      ((tupOf T u).h + (tupOf T u).s + ((tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ +
        (tupOf T u).P) - b + 1)
      ((tupOf T u).t + ((tupOf T u).h + (tupOf T u).s + ((tupOf T u).P + (tupOf T u).e) +
        (tupOf T u).P - 1 - (g + c)) + 1) := by
  have eT : (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ = #(bareG T u) := (card_bareG T u).symm
  have eD : (tupOf T u).P + (tupOf T u).e = #(fLv T u) := (card_fLv T u).symm
  have eh : (tupOf T u).h = #(hch T u) := rfl
  have eP : (tupOf T u).P = #(cents T u) := rfl
  have es : (tupOf T u).s = s2 T u := rfl
  have et : (tupOf T u).t = tLv T u := rfl
  rw [eT, eh] at h1
  rw [eD, eP] at h2
  have hO := ordhyp_gen T u (g := g) (b := b) (c := c) hgh hgP hb h1 h2
  obtain ⟨hS, -⟩ := lemma1_ord T col hcol u hO (enum_gen T u g)
  rw [eT, eD, eh, eP, es, et]
  exact cont_of_slot' T col hcol u hS

/-- **`arb`** (`coreM`, `lemma1_core`): the mixed refinement at explicit widths, with first
saving `b ≤ ⌊(s - l)/3⌋` (`firstA`) or a passing `pureV` list (`firstB`). -/
theorem arbW (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {g b c : ℕ}
    (hs : 0 < (tupOf T u).s) (hg : g ≤ ((tupOf T u).h + 1) / 2)
    (hgP : g + c + 1 ≤ (tupOf T u).P) (hbm : b ≤ (tupOf T u).s - (tupOf T u).l)
    (hbP : b ≤ (tupOf T u).P)
    (h1 : b ≤ ((tupOf T u).s - (tupOf T u).l) / 3 ∨
      Scr.ListOK ((Scr.pureV (tupOf T u).s (tupOf T u).l (tupOf T u).P).map (· - (b : ℤ))))
    (h2 : Scr.ListOK ((Scr.cutV ((tupOf T u).P + (tupOf T u).e) (tupOf T u).P
      ((tupOf T u).P - 1 - g) false).map (· - (c : ℤ)))) :
    Cont T col u (fun _ => True) true
      ((tupOf T u).h + (tupOf T u).s + ((tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ +
        (tupOf T u).P) - b + 1)
      ((tupOf T u).t + ((tupOf T u).h + (tupOf T u).s + ((tupOf T u).P + (tupOf T u).e) +
        (tupOf T u).P - 1 - (g + c)) + 1) := by
  have eT : (tupOf T u).h + (tupOf T u).l + (tupOf T u).ρ = #(bareG T u) := (card_bareG T u).symm
  have eD : (tupOf T u).P + (tupOf T u).e = #(fLv T u) := (card_fLv T u).symm
  have eh : (tupOf T u).h = #(hch T u) := rfl
  have eP : (tupOf T u).P = #(cents T u) := rfl
  have es : (tupOf T u).s = s2 T u := rfl
  have el : (tupOf T u).l = #(mixd T u) := rfl
  have et : (tupOf T u).t = tLv T u := rfl
  have hcl : #(cents T u) ≤ #(fLv T u) := by rw [fLv_eq]; exact cents_le T u
  have hd1 : ∃ d1 : List ℤ, Scr.ListOK d1 ∧ d1.length = #(cents T u) ∧ ∀ j < #(cents T u),
      d1.getD j 0 ≤ ((min (mpc T u j) (s2 T u - #(mixd T u)) : ℕ) : ℤ) - b := by
    rcases h1 with h1 | h1
    · refine ⟨_, firstA T u (by rw [← es]; exact hs), by simp, fun j hj => ?_⟩
      rw [Scr.getD_map_range _ hj]
      have : ((b : ℕ) : ℤ) ≤ (((s2 T u - #(mixd T u)) / 3 : ℕ) : ℤ) := by
        rw [← es, ← el]; exact_mod_cast h1
      linarith
    · refine ⟨_, h1, by simp only [Scr.pureV, List.length_map, List.length_range]; rfl,
        fun j hj => ?_⟩
      rw [getD_map_sub _ _ (by simp [Scr.pureV]; exact hj)]
      have := firstB T u hj
      rw [← es, ← el, ← eP] at this
      rw [← es, ← el]
      linarith
  obtain ⟨d1, hd1ok, hd1l, hd1b⟩ := hd1
  rw [eD, eP] at h2
  have hC := coreM (L := #(hch T u) + s2 T u) (h := #(hch T u)) (s := s2 T u) (l := #(mixd T u))
    (g := g) (b := b) (c := c) (T := #(bareG T u)) (P := #(cents T u)) (D := #(fLv T u))
    (pb := mpb T u) (pc := mpc T u) (lc' := mlc T u) hd1ok hd1l hd1b
    (fun rk hrk hne => Scr.last_ranksC (e := #(fLv T u) - #(cents T u)) (by omega)
      (by omega) h2 rk hrk hne)
    (by omega) (fun r hr => mpb_rng T u hr) (fun r hr => mpb_mono T u hr) (fun j hj => mpc_lt T u hj)
    (fun i hi => mlc_lt T u hi) (fun j hj => mlc_surj T u hj) (by omega) (by omega) hg (by omega)
  obtain ⟨hS, -⟩ := lemma1_core T col hcol u hC (by omega) (enum_max T u)
  rw [eT, eD, eh, eP, es, et]
  exact cont_of_slot' T col hcol u hS

end Tree

/-! ## Certificates -/

/-- A width certificate: tuple, width `(a, b)`, score `d`, kind `k` (`0` avg, `1` arb,
otherwise listed in the hypothesis list), step `g`, first saving `fb`, last saving `c`. -/
structure RC where
  τ : Tup
  a : ℕ
  b : ℕ
  d : ℤ
  k : ℕ
  g : ℕ
  fb : ℕ
  c : ℕ

def RC.key (r : RC) : Tup × ℕ × ℕ × ℤ := (r.τ, r.a, r.b, r.d)

def okQ (d : List ℤ) : Bool := coefZ.any (fun p => decide (p.1 = d)) || Scr.okL d

theorem okQ_sound {d : List ℤ} (hs : d.Pairwise (· ≤ ·)) (h : okQ d = true) : Scr.ListOK d := by
  unfold okQ at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · obtain ⟨p, hp, hpd⟩ := List.any_eq_true.1 h
    have := coefOK_sound (List.all_eq_true.1 coefZ_ok p hp)
    rwa [of_decide_eq_true hpd] at this
  · exact Scr.okL_sound hs h

def avgQ (n m cap a : ℕ) : Bool :=
  decide (m ≤ n ∧ 3 * a ≤ m ∧ 2 * a ≤ cap) || okQ ((Scr.cutV n m cap true).map (· - (a : ℤ)))

theorem avgQ_sound {n m cap a : ℕ} (h : avgQ n m cap a = true) :
    Scr.ListOK ((Scr.cutV n m cap true).map (· - (a : ℤ))) := by
  unfold avgQ at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h
    exact Scr.ord_ok h1 h2 h3
  · exact okQ_sound (Scr.sub_mono (Scr.cutV_mono _ _ _ _) _) h

def wA' (τ : Tup) (fb : ℕ) : ℕ := τ.h + τ.s + (τ.h + τ.l + τ.ρ + τ.P) - fb + 1
def wB' (τ : Tup) (g c : ℕ) : ℕ := τ.t + (τ.h + τ.s + (τ.P + τ.e) + τ.P - 1 - (g + c)) + 1

def rcOK (exs : List (Tup × ℕ × ℕ)) (r : RC) : Bool :=
  decide (scT r.τ r.a r.b = r.d) &&
  (if r.k = 0 then
    decide (r.a = wA' r.τ r.fb ∧ r.b = wB' r.τ r.g r.c ∧ r.g ≤ r.τ.h ∧ r.g + r.c + 1 ≤ r.τ.P ∧
      r.fb ≤ r.τ.h - r.g) &&
    avgQ (r.τ.h + r.τ.l + r.τ.ρ) r.τ.h (r.τ.h - r.g) r.fb &&
    avgQ (r.τ.P + r.τ.e) r.τ.P (r.τ.P - 1 - r.g) r.c
  else if r.k = 1 then
    decide (r.a = wA' r.τ r.fb ∧ r.b = wB' r.τ r.g r.c ∧ 0 < r.τ.s ∧ r.g ≤ (r.τ.h + 1) / 2 ∧
      r.g + r.c + 1 ≤ r.τ.P ∧ r.fb ≤ r.τ.s - r.τ.l ∧ r.fb ≤ r.τ.P) &&
    (decide (r.fb ≤ (r.τ.s - r.τ.l) / 3) || okQ ((Scr.pureV r.τ.s r.τ.l r.τ.P).map (· - (r.fb : ℤ)))) &&
    okQ ((Scr.cutV (r.τ.P + r.τ.e) r.τ.P (r.τ.P - 1 - r.g) false).map (· - (r.c : ℤ)))
  else decide ((r.τ, r.a, r.b) ∈ exs))

/-- The `R` widths of a chunk, in order. -/
def rws (es : List Ent) : List (Tup × ℕ × ℕ × ℤ) :=
  es.flatMap fun e => if e.c.g = .R then e.w.map (fun w => (e.τ, w.1, w.2, e.c.d)) else []

/-- The rows of `tab` that need constructions not available here: eleven `special` widths
(`sp`, [S] Thm 1, [T] Thm 1) and the exceptional `original` width of `(2, 1, 1, 0, 0, 0, 0)`. -/
def rEx : List (Tup × ℕ × ℕ) :=
  [(⟨2, 1, 1, 0, 0, 0, 0⟩, 6, 5), (⟨1, 2, 2, 0, 0, 0, 0⟩, 6, 6), (⟨2, 2, 2, 0, 0, 1, 0⟩, 9, 7),
   (⟨2, 2, 2, 0, 1, 0, 0⟩, 9, 7), (⟨2, 2, 2, 1, 0, 0, 0⟩, 8, 8), (⟨4, 2, 2, 0, 0, 0, 0⟩, 11, 9),
   (⟨1, 2, 3, 1, 0, 0, 0⟩, 7, 9), (⟨0, 3, 3, 1, 0, 0, 0⟩, 6, 9), (⟨2, 3, 3, 0, 0, 0, 0⟩, 10, 9),
   (⟨5, 3, 3, 0, 0, 0, 0⟩, 15, 12), (⟨2, 2, 4, 0, 0, 0, 0⟩, 10, 10), (⟨3, 4, 4, 0, 0, 0, 0⟩, 14, 12)]

theorem rws_cover {es : List Ent} {rc : List RC} {exs : List (Tup × ℕ × ℕ)}
    (h : (decide (rws es = rc.map RC.key) && rc.all (rcOK exs)) = true) {e : Ent} (he : e ∈ es)
    (hg : e.c.g = .R) {w : ℕ × ℕ} (hw : w ∈ e.w) :
    ∃ r ∈ rc, r.τ = e.τ ∧ r.a = w.1 ∧ r.b = w.2 ∧ r.d = e.c.d ∧ rcOK exs r = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hm : (e.τ, w.1, w.2, e.c.d) ∈ rws es :=
    List.mem_flatMap.2 ⟨e, he, by rw [if_pos hg]; exact List.mem_map.2 ⟨w, hw, rfl⟩⟩
  rw [h.1] at hm
  obtain ⟨r, hr, hk⟩ := List.mem_map.1 hm
  simp only [RC.key, Prod.mk.injEq] at hk
  exact ⟨r, hr, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, h.2 r hr⟩

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem rc_sound (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    {exs : List (Tup × ℕ × ℕ)}
    (hex : ∀ x ∈ exs, tupOf T u = x.1 → Cont T col u (fun _ => True) true x.2.1 x.2.2)
    {r : RC} (h : rcOK exs r = true) (hτ : tupOf T u = r.τ) :
    Cont T col u (fun _ => True) true r.a r.b ∧ sc T u r.a r.b (tupOf T u).eta = r.d := by
  unfold rcOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hsc, h⟩ := h
  refine ⟨?_, by rw [sc_eq, hτ]; exact of_decide_eq_true hsc⟩
  split_ifs at h with hk0 hk1
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha, hb, hgh, hgP, hfb⟩, h1⟩, h2⟩ := h
    rw [ha, hb, ← hτ]
    rw [← hτ] at hgh hgP hfb h1 h2
    exact avgW T col hcol u hgh hgP hfb (avgQ_sound h1) (avgQ_sound h2)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha, hb, hs, hg, hgP, hbm, hbP⟩, h1⟩, h2⟩ := h
    rw [ha, hb, ← hτ]
    rw [← hτ] at hs hg hgP hbm hbP h1 h2
    refine arbW T col hcol u hs hg hgP hbm hbP ?_
      (okQ_sound (Scr.sub_mono (Scr.cutV_mono _ _ _ _) _) h2)
    rcases Bool.or_eq_true_iff.1 h1 with h1 | h1
    · exact Or.inl (of_decide_eq_true h1)
    · exact Or.inr (okQ_sound (Scr.sub_mono (Scr.pureV_mono _ _ _) _) h1)
  · have hm : (r.τ, r.a, r.b) ∈ exs := of_decide_eq_true h
    exact hex _ hm hτ

end Tree

end SevenFifths
