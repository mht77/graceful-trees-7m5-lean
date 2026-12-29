import SFDsHL

/-!
# Small target sets: the gap vector of a guard set and the certificate tables
(`source-18b/highwork/high.tex`, "Small target sets")

`HL.form`: when every guard lies in `[1, w)`, in `I = [q + w + 1, M]` or (for `r = 1`) is `M + 1`,
the guard set misses the permitted sums of its gap vector. `HL.core_of_tab`: a table of
certificates covering the cap box gives the layouts.
-/

open Finset

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace HL

def boxOf : List ℕ → List (List ℕ)
  | [] => [[]]
  | c :: cs => (List.range (c + 1)).flatMap fun v => (boxOf cs).map (v :: ·)

theorem mem_boxOf (f g : ℕ → ℕ) (hfg : ∀ i, f i ≤ g i) (k j : ℕ) :
    (List.range' j k).map f ∈ boxOf ((List.range' j k).map g) := by
  induction k generalizing j with
  | zero => simp [boxOf]
  | succ k ih =>
    simp only [List.range'_succ, List.map_cons, boxOf, List.mem_flatMap, List.mem_range,
      List.mem_map]
    exact ⟨f j, by have := hfg j; omega, _, ih (j + 1), rfl⟩

namespace Shp

variable (s : Shp)

def caps : List ℕ := (List.range s.m).map s.cap
def key (p : ℕ → ℕ) : List ℕ := (List.range s.m).map fun i => min (p i) (s.cap i)

theorem key_mem (p : ℕ → ℕ) : s.key p ∈ boxOf s.caps := by
  unfold key caps
  rw [List.range_eq_range']
  exact mem_boxOf _ _ (fun i => min_le_right _ _) _ _

theorem key_get (p : ℕ → ℕ) {i : ℕ} (hi : i < s.m) : (s.key p).getD i 0 = min (p i) (s.cap i) := by
  unfold key
  simp [List.getD_eq_getElem?_getD, hi]

end Shp

/-- **The certificate tables**: a table covering every capped vector except zero. -/
theorem core_of_tab (s : Shp) (cs : List Cert) (hok : ∀ c ∈ cs, c.OK s)
    (hcov : ∀ k ∈ boxOf s.caps, k = List.replicate s.m 0 ∨ ∃ c ∈ cs, c.p0 = k)
    (p : ℕ → ℕ) (hnz : s.key p ≠ List.replicate s.m 0) (G : Finset ℕ)
    (hG : ∀ g ∈ G, ¬ s.Perm p g) :
    ∃ yp xp lp, Lay2 (p 0) G (s.n + 1 + s.K p) (s.D + 2 + s.K p) 0 2 s.n s.D s.pp s.lc
      (fun _ => 0) yp xp lp := by
  rcases hcov _ (s.key_mem p) with h | ⟨c, hc, e⟩
  · exact absurd h hnz
  · refine Cert.lift_ok s c (hok c hc) p (fun i hi => ?_) G hG
    rw [← s.key_get p hi]; unfold Cert.P; rw [e]

theorem core_of_tab1 (s : Shp) (cs : List Cert) (hok : ∀ c ∈ cs, c.OK s)
    (hcov : ∀ k ∈ boxOf s.caps, ∃ c ∈ cs, c.p0 = k) (p : ℕ → ℕ) (G : Finset ℕ)
    (hG : ∀ g ∈ G, ¬ s.Perm p g) :
    ∃ yp xp lp, Lay2 (p 0) G (s.n + 1 + s.K p) (s.D + 2 + s.K p) 0 2 s.n s.D s.pp s.lc
      (fun _ => 0) yp xp lp := by
  obtain ⟨c, hc, e⟩ := hcov _ (s.key_mem p)
  refine Cert.lift_ok s c (hok c hc) p (fun i hi => ?_) G hG
  rw [← s.key_get p hi]; unfold Cert.P; rw [e]

theorem ok_append {s : Shp} {l1 l2 : List Cert} (h1 : ∀ c ∈ l1, c.OK s) (h2 : ∀ c ∈ l2, c.OK s) :
    ∀ c ∈ l1 ++ l2, c.OK s := fun c hc => (List.mem_append.1 hc).elim (h1 c) (h2 c)

theorem lsum_succ_eq {k : ℕ} (f : ℕ → ℕ) : lsum (k + 1) f = lsum k f + f k := rfl

theorem lsum_pre {m τ : ℕ} (h : τ < m) (f : ℕ → ℕ) :
    lsum m (fun i => (if i ≤ τ then 1 else 0) * f i) = lsum (τ + 1) f := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
    · rw [lsum_succ_eq, ih h', if_neg (by omega)]; simp
    · subst h'
      rw [lsum_succ_eq, if_pos le_rfl, one_mul]
      congr 1
      exact (lsum_congr fun i hi => by rw [if_pos (by omega), one_mul])

theorem lsum_one {m : ℕ} (h : 1 < m) (f : ℕ → ℕ) :
    lsum m (fun i => (if i = 1 then 1 else 0) * f i) = f 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
    · rw [lsum_succ_eq, ih h', if_neg (by omega)]; simp
    · subst h'; rw [lsum_succ_eq, lsum_zero (fun i hi => by rw [if_neg (by omega)]; simp)]; simp

/-- **The gap vector** of a guard set of the form of case (b). -/
theorem form (s : Shp) (hr : s.r ≤ 1) (q : ℕ) (G : Finset ℕ) (w : ℕ) (hw0 : 0 < w)
    (hlow : ∀ g, 0 < g → g < w → g ∈ G) (h0 : 0 ∉ G) (hw : w ∉ G)
    (hG : ∀ g ∈ G, g < w ∨ (q + w < g ∧ g ≤ q + s.n + #G) ∨ (s.r = 1 ∧ g = q + s.n + #G + 1))
    (hT : #((Icc (q + w + 1) (q + s.n + #G)).filter (· ∉ G)) = s.n - 1 + s.r) :
    ∃ p : ℕ → ℕ, p 0 = q ∧ s.K p = #G ∧ ∀ g ∈ G, ¬ s.Perm p g := by
  classical
  set M := q + s.n + #G with hM
  set T := (Icc (q + w + 1) M).filter (· ∉ G) with hTdef
  set t := s.n - 1 + s.r with ht
  have hn : s.n = 2 + s.a + s.b := rfl
  have hm : s.m = t + 3 := by unfold Shp.m; omega
  have hwk : w ≤ #G + 1 := by
    have : Ioo 0 w ⊆ G := fun g hg => by simp only [mem_Ioo] at hg; exact hlow g hg.1 hg.2
    have := card_le_card this; rw [Nat.card_Ioo] at this; omega
  set e := T.orderEmbOfFin hT
  have eT : ∀ i : Fin t, e i ∈ T := fun i => T.orderEmbOfFin_mem hT i
  set tg : ℕ → ℕ := fun j => if j = 0 then q + w else if h : j ≤ t then e ⟨j - 1, by omega⟩ else M + 1
    with htg
  have tgT : ∀ j, 1 ≤ j → j ≤ t → tg j ∈ T := fun j h1 h2 => by
    simp only [htg, if_neg (show j ≠ 0 by omega), dif_pos h2]; exact eT _
  have tgI : ∀ j, 1 ≤ j → j ≤ t → q + w + 1 ≤ tg j ∧ tg j ≤ M ∧ tg j ∉ G := fun j h1 h2 => by
    have := tgT j h1 h2; simp only [hTdef, mem_filter, mem_Icc] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have tg0 : tg 0 = q + w := by simp [htg]
  have tgl : tg (t + 1) = M + 1 := by
    simp only [htg, if_neg (show t + 1 ≠ 0 by omega), dif_neg (show ¬ t + 1 ≤ t by omega)]
  have tge : ∀ j (h1 : 1 ≤ j) (h2 : j ≤ t), tg j = e ⟨j - 1, by omega⟩ := fun j h1 h2 => by
    simp only [htg, if_neg (show j ≠ 0 by omega), dif_pos h2]
  have hMw : q + w ≤ M := by have : 2 ≤ s.n := by omega
                             omega
  have tgs : ∀ j ≤ t, tg j < tg (j + 1) := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rcases Nat.eq_zero_or_pos t with h | h
      · rw [tg0, show 0 + 1 = t + 1 by omega, tgl]; omega
      · have := tgI 1 le_rfl h; rw [tg0, Nat.zero_add]; omega
    · rcases Nat.lt_or_ge j t with h | h
      · rw [tge j hj0 hj, tge (j + 1) (by omega) (by omega)]
        exact e.strictMono (Fin.mk_lt_mk.2 (by omega))
      · have := tgI j hj0 hj
        have e1 : j = t := by omega
        rw [e1] at this ⊢; rw [tgl]; omega
  set p : ℕ → ℕ := fun i => if i = 0 then q else if i = 1 then w - 1 else tg (i - 1) - tg (i - 2) - 1
    with hp
  have p0 : p 0 = q := by simp [hp]
  have p1 : p 1 = w - 1 := by simp [hp]
  have pj : ∀ j, p (j + 2) = tg (j + 1) - tg j - 1 := fun j => by
    show (if j + 2 = 0 then q else if j + 2 = 1 then w - 1 else tg (j + 2 - 1) - tg (j + 2 - 2) - 1) = _
    rw [if_neg (by omega), if_neg (by omega), show j + 2 - 1 = j + 1 by omega,
      show j + 2 - 2 = j by omega]
  have tel : ∀ j ≤ t + 1, lsum (j + 2) p = q + (w - 1) + tg j - tg 0 - j ∧ tg 0 + j ≤ tg j := by
    intro j hj
    induction j with
    | zero =>
      have : lsum 2 p = p 0 + p 1 := by simp [lsum]
      rw [this, p0, p1]; omega
    | succ j ih =>
      obtain ⟨i1, i2⟩ := ih (by omega)
      have := tgs j (by omega)
      rw [show j + 1 + 2 = (j + 2) + 1 by omega, lsum_succ_eq, i1, pj]
      constructor <;> omega
  have hall := tel (t + 1) le_rfl
  rw [show t + 1 + 2 = s.m by omega, tgl, tg0] at hall
  have hsplit := lsum_split (show 0 < s.m by omega) p
  have L0 : s.lo0 0 = 0 ∧ s.loc 0 = (fun _ => 0) ∧ hi0 0 = 0 ∧ hic 0 = fun _ => 0 := by
    exact ⟨rfl, rfl, rfl, rfl⟩
  have L1 : s.lo0 1 = 1 ∧ s.loc 1 = (fun i => if i = 1 then 1 else 0) ∧ hi0 1 = 1 ∧
      hic 1 = fun i => if i ≤ 1 then 1 else 0 := ⟨rfl, rfl, rfl, rfl⟩
  have Lm : ∀ τ, 2 ≤ τ → τ ≤ s.n + s.r → s.lo0 τ = τ ∧ s.loc τ = (fun i => if i ≤ τ then 1 else 0) ∧
      hi0 τ = τ ∧ hic τ = fun i => if i ≤ τ then 1 else 0 := fun τ h1 h2 => by
    unfold Shp.lo0 Shp.loc hi0 hic
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [if_neg (show τ ≠ 0 by omega), if_neg (show τ ≠ 1 by omega), if_pos h2]
  have Lt : ∀ τ, s.n + s.r < τ → s.lo0 τ = s.n + 1 + 2 * s.r ∧ s.loc τ = fun _ => 1 := fun τ h => by
    unfold Shp.lo0 Shp.loc
    refine ⟨?_, ?_⟩ <;> simp only [if_neg (show τ ≠ 0 by omega), if_neg (show τ ≠ 1 by omega),
      if_neg (show ¬ τ ≤ s.n + s.r by omega)]
  refine ⟨p, p0, ?_, fun g hg ⟨τ, hτ, hlo, hhi⟩ => ?_⟩
  · unfold Shp.K; omega
  · have hg' := hG g hg
    unfold Shp.ev at hlo hhi
    rcases Nat.lt_or_ge τ 2 with h2 | h2
    · interval_cases τ
      · obtain ⟨a1, a2, a3, a4⟩ := L0
        rw [a3, a4] at hhi
        have z : lsum s.m (fun i => (fun _ => 0) i * p i) = 0 := lsum_zero fun i _ => by simp
        have := hhi (by omega)
        rw [z] at this
        have : g = 0 := by omega
        exact h0 (this ▸ hg)
      · obtain ⟨a1, a2, a3, a4⟩ := L1
        rw [a1, a2, lsum_one (by omega)] at hlo
        rw [a3, a4, lsum_pre (show 1 < s.m by omega)] at hhi
        have := hhi (by omega)
        rw [show 1 + 1 = 0 + 2 by rfl, (tel 0 (by omega)).1, tg0] at this
        rw [p1] at hlo
        omega
    · by_cases hτ' : τ ≤ s.n + s.r
      · obtain ⟨a1, a2, a3, a4⟩ := Lm τ h2 hτ'
        rw [a1, a2, lsum_pre (show τ < s.m by omega)] at hlo
        rw [a3, a4, lsum_pre (show τ < s.m by omega)] at hhi
        have hj := tel (τ - 1) (by omega)
        rw [show τ - 1 + 2 = τ + 1 by omega] at hj
        rw [hj.1, tg0] at hlo hhi
        have := hhi hτ'
        have hgt : g = tg (τ - 1) := by omega
        exact (tgI (τ - 1) (by omega) (by omega)).2.2 (hgt ▸ hg)
      · obtain ⟨a1, a2⟩ := Lt τ (by omega)
        rw [a1, a2, show lsum s.m (fun i => (fun _ => 1) i * p i) = lsum s.m p from
          lsum_congr fun i _ => by simp] at hlo
        omega

end HL

end SevenFifths
