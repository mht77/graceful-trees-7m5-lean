import SFScLay

/-!
# Simultaneous lifting of gap certificates (`source-18b/highwork/high.tex`, proof of Theorem 1,
"Small target sets" and "Simultaneous lifting")

A shape `(a, b, d)` with `r ∈ {0, 1}`: parent `0` has `a` bare rows then its centre (one leaf),
parent `1` has `b` bare rows then its centre (`d` leaves). A vector `p` (coordinates
`q, z, g₁, …, g_{n+r}`) gives the permitted sums `Perm p`. `Cert.OK` is the Boolean test of
`verify.py` (`check_lift`) at the capped vector; `Cert.lift` turns it into a layout for every
vector with that cap.
-/

open Finset

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace HL

def lsum : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, f => lsum k f + f k

theorem lsum_add (k : ℕ) (f g : ℕ → ℕ) : lsum k (fun i => f i + g i) = lsum k f + lsum k g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [lsum, ih]; omega

theorem lsum_le {k : ℕ} {f g : ℕ → ℕ} (h : ∀ i < k, f i ≤ g i) : lsum k f ≤ lsum k g := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [lsum]
    have := h k (by omega)
    have := ih (fun i hi => h i (by omega))
    omega

theorem lsum_congr {k : ℕ} {f g : ℕ → ℕ} (h : ∀ i < k, f i = g i) : lsum k f = lsum k g :=
  le_antisymm (lsum_le fun i hi => (h i hi).le) (lsum_le fun i hi => (h i hi).ge)

theorem le_lsum {k j : ℕ} (hj : j < k) (f : ℕ → ℕ) : f j ≤ lsum k f := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [lsum]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · have := ih h; omega
    · subst h; omega

theorem lsum_zero {k : ℕ} {f : ℕ → ℕ} (h : ∀ i < k, f i = 0) : lsum k f = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [lsum]; rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem lsum_split {k : ℕ} (hk : 0 < k) (f : ℕ → ℕ) :
    lsum k f = f 0 + lsum k (fun i => if i = 0 then 0 else f i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [lsum]
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simp [lsum]
    · rw [ih hk', if_neg (by omega)]; omega

/-- From the facts on positions and edge sums to `Lay2` (two parents, no direct leaves). -/
theorem lay2_of {q : ℕ} {G : Finset ℕ} {X Y N D : ℕ} {pp lc yp xp lp : ℕ → ℕ}
    (hpp : ∀ r < N, pp r < 2) (hlc : ∀ l < D, lc l < N)
    (hy : ∀ i < 2, yp i < Y) (hl : ∀ l < D, lp l < Y)
    (hyi : yp 0 ≠ yp 1) (hyl : ∀ i < 2, ∀ l < D, yp i ≠ lp l)
    (hli : ∀ l < D, ∀ l' < D, lp l = lp l' → l = l')
    (hx : ∀ r < N, q + 1 ≤ xp r ∧ xp r < q + X)
    (hxi : ∀ r < N, ∀ r' < N, xp r = xp r' → r = r')
    (S : ℕ → ℕ)
    (hS0 : ∀ i < 2, S i = yp i) (hS1 : ∀ r < N, S (2 + r) = xp r + yp (pp r))
    (hS2 : ∀ l < D, S (2 + N + l) = lp l + xp (lc l))
    (hSi : ∀ e < 2 + N + D, ∀ e' < 2 + N + D, S e = S e' → e = e')
    (hSG : ∀ e < 2 + N + D, S e ∉ G) :
    Lay2 q G X Y 0 2 N D pp lc (fun _ => 0) yp xp lp where
  pp_lt := hpp
  lc_lt := hlc
  dl_lt j hj := absurd hj (Nat.not_lt_zero _)
  dl_inj j hj := absurd hj (Nat.not_lt_zero _)
  dl_G j hj := absurd hj (Nat.not_lt_zero _)
  dl_yp j hj := absurd hj (Nat.not_lt_zero _)
  dl_lp j hj := absurd hj (Nat.not_lt_zero _)
  yp_lt := hy
  yp_inj i hi i' hi' e := by
    interval_cases i <;> interval_cases i'
    · rfl
    · exact absurd e hyi
    · exact absurd e.symm hyi
    · rfl
  yp_G i hi := by rw [← hS0 i hi]; exact hSG i (by omega)
  yp_lp := hyl
  yp_row i hi r hr e := by
    have := hSi i (by omega) (2 + r) (by omega) (by rw [hS0 i hi, hS1 r hr]; exact e)
    omega
  yp_lf i hi l hl e := by
    have := hSi i (by omega) (2 + N + l) (by omega) (by rw [hS0 i hi, hS2 l hl]; exact e)
    omega
  xp_rng := hx
  xp_inj := hxi
  row_inj r hr r' hr' e := by
    have := hSi (2 + r) (by omega) (2 + r') (by omega) (by rw [hS1 r hr, hS1 r' hr']; exact e)
    omega
  row_G r hr := by rw [← hS1 r hr]; exact hSG _ (by omega)
  row_lf r hr l hl e := by
    have := hSi (2 + r) (by omega) (2 + N + l) (by omega) (by rw [hS1 r hr, hS2 l hl]; exact e)
    omega
  lp_lt := hl
  lp_inj := hli
  lf_inj l hl l' hl' e := by
    have := hSi (2 + N + l) (by omega) (2 + N + l') (by omega) (by rw [hS2 l hl, hS2 l' hl']; exact e)
    omega
  lf_G l hl := by rw [← hS2 l hl]; exact hSG _ (by omega)

def hi0 (τ : ℕ) : ℕ := if τ = 0 then 0 else if τ = 1 then 1 else τ
def hic (τ i : ℕ) : ℕ := if τ = 0 then 0 else if τ = 1 then (if i ≤ 1 then 1 else 0) else
  if i ≤ τ then 1 else 0

/-- A shape: `a, b` bare rows, `d` leaves at the second centre, `r` extra guards. -/
structure Shp where
  a : ℕ
  b : ℕ
  d : ℕ
  r : ℕ
  deriving DecidableEq

namespace Shp

variable (s : Shp)

def n : ℕ := 2 + s.a + s.b
def D : ℕ := 1 + s.d
def m : ℕ := 2 + s.n + s.r
def E : ℕ := 2 + s.n + s.D
def cap (i : ℕ) : ℕ := if i = 0 then 2 - s.r else 1
def pp (r : ℕ) : ℕ := if r ≤ s.a then 0 else 1
def lc (l : ℕ) : ℕ := if l = 0 then s.a else s.n - 1
def K (p : ℕ → ℕ) : ℕ := s.r + lsum s.m (fun i => if i = 0 then 0 else p i)

/-- Interval `τ < n + r + 2`: `{0}`, `[w, q + w]`, the targets `s_i` (`τ = i + 1`), `[M + 1 + r, ∞)`. -/
def lo0 (τ : ℕ) : ℕ := if τ = 0 then 0 else if τ = 1 then 1 else if τ ≤ s.n + s.r then τ else
  s.n + 1 + 2 * s.r
def loc (τ i : ℕ) : ℕ := if τ = 0 then 0 else if τ = 1 then (if i = 1 then 1 else 0) else
  if τ ≤ s.n + s.r then (if i ≤ τ then 1 else 0) else 1
def ev (c : ℕ) (co p : ℕ → ℕ) : ℕ := c + lsum s.m (fun i => co i * p i)

/-- The permitted sums at the vector `p`. -/
def Perm (p : ℕ → ℕ) (x : ℕ) : Prop :=
  ∃ τ < s.n + s.r + 2, s.ev (s.lo0 τ) (s.loc τ) p ≤ x ∧
    (τ ≤ s.n + s.r → x ≤ s.ev (hi0 τ) (hic τ) p)

end Shp

/-- A certificate: capped vector, parent, row and leaf positions, and one suffix cut pair per
coordinate. -/
structure Cert where
  p0 : List ℕ
  yv : List ℕ
  xs : List ℕ
  ls : List ℕ
  cx : List ℕ
  cy : List ℕ

namespace Cert

variable (s : Shp) (c : Cert)

def P (i : ℕ) : ℕ := c.p0.getD i 0
def X (r : ℕ) : ℕ := c.xs.getD r 0
def sp (j : ℕ) : ℕ := if j < 2 then c.yv.getD j 0 else c.ls.getD (j - 2) 0
def ex (e : ℕ) : ℕ := if e < 2 then 0 else if e < 2 + s.n then c.X (e - 2) else c.X (s.lc (e - 2 - s.n))
def ey (e : ℕ) : ℕ :=
  if e < 2 then c.yv.getD e 0 else if e < 2 + s.n then c.yv.getD (s.pp (e - 2)) 0 else
    c.ls.getD (e - 2 - s.n) 0
def S (e : ℕ) : ℕ := c.ex s e + c.ey s e
def st (i e : ℕ) : ℕ :=
  (if c.cx.getD i 0 ≤ c.ex s e then 1 else 0) + (if c.cy.getD i 0 ≤ c.ey s e then 1 else 0)

/-- `check_lift` of `verify.py`, for the coordinates at their cap. -/
def OK : Prop :=
  (∀ j < 2 + s.D, c.sp j < s.D + 2 + s.K c.P) ∧
  (∀ j < 2 + s.D, ∀ j' < j, c.sp j' ≠ c.sp j) ∧
  (∀ r < s.n, c.P 0 + 1 ≤ c.X r ∧ c.X r ≤ c.P 0 + s.n + s.K c.P) ∧
  (∀ r < s.n, ∀ r' < r, c.X r' ≠ c.X r) ∧
  (∀ i < s.m, c.P i = s.cap i → 1 ≤ c.cx.getD i 0) ∧
  (c.P 0 = s.cap 0 → (∀ r < s.n, c.cx.getD 0 0 ≤ c.X r) ∧ ∀ j < 2 + s.D, c.sp j < c.cy.getD 0 0) ∧
  (∀ e < s.E, ∀ e' < e, c.S s e' ≠ c.S s e) ∧
  (∀ e < s.E, ∀ e' < s.E, c.S s e < c.S s e' → ∀ i < s.m, c.P i = s.cap i → c.st s i e ≤ c.st s i e') ∧
  (∀ e < s.E, ∃ τ < s.n + s.r + 2, s.ev (s.lo0 τ) (s.loc τ) c.P ≤ c.S s e ∧
    (τ ≤ s.n + s.r → c.S s e ≤ s.ev (hi0 τ) (hic τ) c.P) ∧
    ∀ i < s.m, c.P i = s.cap i → s.loc τ i ≤ c.st s i e ∧ (τ ≤ s.n + s.r → c.st s i e ≤ hic τ i))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
instance : Decidable (c.OK s) := by unfold OK; infer_instance



end Cert

/-- A position lifted by the increments `d` of the coordinates whose cut `cu` it passes. -/
def lift (m : ℕ) (d cu : ℕ → ℕ) (x : ℕ) : ℕ := x + lsum m (fun i => d i * if cu i ≤ x then 1 else 0)

theorem lift_le {m : ℕ} {d cu : ℕ → ℕ} {x y : ℕ} (h : x ≤ y) :
    lsum m (fun i => d i * if cu i ≤ x then 1 else 0) ≤ lsum m (fun i => d i * if cu i ≤ y then 1 else 0) :=
  lsum_le fun i _ => Nat.mul_le_mul_left _ (by split_ifs <;> omega)

theorem lift_lt {m : ℕ} {d cu : ℕ → ℕ} {x y : ℕ} (h : x < y) : lift m d cu x < lift m d cu y := by
  unfold lift; have := lift_le (m := m) (d := d) (cu := cu) h.le; omega

theorem lift_inj {m : ℕ} {d cu : ℕ → ℕ} {x y : ℕ} (h : lift m d cu x = lift m d cu y) : x = y := by
  rcases lt_trichotomy x y with e | e | e
  · exact absurd h (lift_lt e).ne
  · exact e
  · exact absurd h (lift_lt e).ne'

theorem lift_add {m : ℕ} {d cx cy : ℕ → ℕ} (x y : ℕ) :
    lift m d cx x + lift m d cy y = x + y + lsum m (fun i => d i * ((if cx i ≤ x then 1 else 0) +
      (if cy i ≤ y then 1 else 0))) := by
  unfold lift
  rw [show (fun i => d i * ((if cx i ≤ x then 1 else 0) + (if cy i ≤ y then 1 else 0))) =
    fun i => d i * (if cx i ≤ x then 1 else 0) + d i * (if cy i ≤ y then 1 else 0) from
      funext fun i => Nat.mul_add _ _ _, lsum_add]
  omega

theorem lsum_cmp {m : ℕ} {d f g : ℕ → ℕ} (h : ∀ i < m, 0 < d i → f i ≤ g i) :
    lsum m (fun i => d i * f i) ≤ lsum m (fun i => d i * g i) :=
  lsum_le fun i hi => by
    rcases Nat.eq_zero_or_pos (d i) with e | e
    · simp [e]
    · exact Nat.mul_le_mul_left _ (h i hi e)

theorem ev_lift (s : Shp) {c0 : ℕ} {co p P d : ℕ → ℕ} (hpd : ∀ i < s.m, p i = P i + d i) :
    s.ev c0 co p = s.ev c0 co P + lsum s.m (fun i => d i * co i) := by
  unfold Shp.ev
  rw [lsum_congr (g := fun i => co i * P i + d i * co i) fun i hi => by rw [hpd i hi]; ring, lsum_add]
  omega

theorem K_lift (s : Shp) {p P d : ℕ → ℕ} (hpd : ∀ i < s.m, p i = P i + d i) :
    s.K p = s.K P + lsum s.m (fun i => if i = 0 then 0 else d i) := by
  unfold Shp.K
  rw [lsum_congr (g := fun i => (if i = 0 then 0 else P i) + (if i = 0 then 0 else d i))
    fun i hi => by split_ifs <;> simp [hpd i hi], lsum_add]
  omega

set_option maxHeartbeats 1000000 in
/-- **Simultaneous lifting**: a certificate at the capped vector gives a layout at every vector
with that cap, for any guards outside the permitted sums. -/
theorem Cert.lift_ok (s : Shp) (c : Cert) (h : c.OK s) (p : ℕ → ℕ)
    (hp : ∀ i < s.m, min (p i) (s.cap i) = c.P i) (G : Finset ℕ) (hG : ∀ g ∈ G, ¬ s.Perm p g) :
    ∃ yp xp lp, Lay2 (p 0) G (s.n + 1 + s.K p) (s.D + 2 + s.K p) 0 2 s.n s.D s.pp s.lc
      (fun _ => 0) yp xp lp := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  set d : ℕ → ℕ := fun i => p i - c.P i with hd
  have hpd : ∀ i < s.m, p i = c.P i + d i := fun i hi => by have := hp i hi; simp only [hd]; omega
  have hcap : ∀ i < s.m, 0 < d i → c.P i = s.cap i := fun i hi h => by
    have := hp i hi; simp only [hd] at h; omega
  have hm : 0 < s.m := by unfold Shp.m; omega
  set cx : ℕ → ℕ := fun i => c.cx.getD i 0
  set cy : ℕ → ℕ := fun i => c.cy.getD i 0
  set LX := lift s.m d cx
  set LY := lift s.m d cy
  have LX0 : LX 0 = 0 := by
    show 0 + _ = 0
    rw [lsum_zero fun i hi => ?_]
    rcases Nat.eq_zero_or_pos (d i) with e | e
    · simp [e]
    · have := h5 i hi (hcap i hi e); simp only [cx]; rw [if_neg (by omega)]; simp
  have hKp := K_lift s hpd
  have hsum : ∀ e, LX (c.ex s e) + LY (c.ey s e) = c.S s e + lsum s.m (fun i => d i * c.st s i e) :=
    fun e => lift_add _ _
  have hlt : ∀ e < s.E, ∀ e' < s.E, c.S s e < c.S s e' →
      LX (c.ex s e) + LY (c.ey s e) < LX (c.ex s e') + LY (c.ey s e') := fun e he e' he' hl => by
    rw [hsum, hsum]
    have := lsum_cmp (d := d) (f := fun i => c.st s i e) (g := fun i => c.st s i e')
      fun i hi hdi => h8 e he e' he' hl i hi (hcap i hi hdi)
    omega
  have hY : ∀ j < 2 + s.D, LY (c.sp j) < s.D + 2 + s.K p := fun j hj => by
    have := h1 j hj
    have hb : lsum s.m (fun i => d i * if cy i ≤ c.sp j then 1 else 0) ≤
        lsum s.m (fun i => if i = 0 then 0 else d i) := lsum_le fun i hi => by
      rcases Nat.eq_zero_or_pos (d i) with e | e
      · simp [e]
      · by_cases h0 : i = 0
        · subst h0
          have := (h6 (hcap 0 hm e)).2 j hj
          simp only [cy]; rw [if_neg (by omega)]; simp
        · rw [if_neg h0]; split_ifs <;> simp
    show c.sp j + _ < _
    omega
  have hYi : ∀ j < 2 + s.D, ∀ j' < 2 + s.D, LY (c.sp j) = LY (c.sp j') → j = j' := fun j hj j' hj' e => by
    have e' := lift_inj e
    by_contra hne
    rcases lt_or_gt_of_ne hne with l | l
    · exact h2 j' hj' j l e'
    · exact h2 j hj j' l e'.symm
  have sp0 : ∀ i < 2, c.sp i = c.yv.getD i 0 := fun i hi => by unfold Cert.sp; rw [if_pos hi]
  have sp2 : ∀ l, c.sp (2 + l) = c.ls.getD l 0 := fun l => by
    unfold Cert.sp; rw [if_neg (by omega)]; congr 1; omega
  have hnE : s.E = 2 + s.n + s.D := rfl
  refine ⟨fun i => LY (c.yv.getD i 0), fun r => LX (c.X r), fun l => LY (c.ls.getD l 0),
    lay2_of (S := fun e => LX (c.ex s e) + LY (c.ey s e)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro r _; unfold Shp.pp; split_ifs <;> omega
  · intro l hl; unfold Shp.lc Shp.n; unfold Shp.D at hl; split_ifs <;> omega
  · intro i hi; rw [← sp0 i hi]; exact hY i (by omega)
  · intro l hl; rw [← sp2 l]; exact hY _ (by omega)
  · intro e; rw [← sp0 0 (by omega), ← sp0 1 (by omega)] at e; have := hYi 0 (by omega) 1 (by omega) e; omega
  · intro i hi l hl e; rw [← sp0 i hi, ← sp2 l] at e; have := hYi i (by omega) (2 + l) (by omega) e; omega
  · intro l hl l' hl' e; rw [← sp2 l, ← sp2 l'] at e; have := hYi (2 + l) (by omega) (2 + l') (by omega) e; omega
  · intro r hr
    have hx := h3 r hr
    have lo : d 0 ≤ lsum s.m (fun i => d i * if cx i ≤ c.X r then 1 else 0) := by
      refine le_trans ?_ (le_lsum hm _)
      rcases Nat.eq_zero_or_pos (d 0) with e | e
      · omega
      · have := (h6 (hcap 0 hm e)).1 r hr; simp only [cx]; rw [if_pos this]; omega
    have up : lsum s.m (fun i => d i * if cx i ≤ c.X r then 1 else 0) ≤ lsum s.m d :=
      lsum_le fun i _ => by split_ifs <;> simp
    have sp := lsum_split hm d
    have p0 := hpd 0 hm
    show p 0 + 1 ≤ c.X r + _ ∧ c.X r + _ < p 0 + _
    constructor <;> omega
  · intro r hr r' hr' e
    have e' := lift_inj e
    by_contra hne
    rcases lt_or_gt_of_ne hne with l | l
    · exact h4 r' hr' r l e'
    · exact h4 r hr r' l e'.symm
  · intro i hi
    have : c.ex s i = 0 := by unfold Cert.ex; rw [if_pos hi]
    have h' : c.ey s i = c.yv.getD i 0 := by unfold Cert.ey; rw [if_pos hi]
    simp only [this, h', LX0, Nat.zero_add]
  · intro r hr
    have : c.ex s (2 + r) = c.X r := by unfold Cert.ex; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
    have h' : c.ey s (2 + r) = c.yv.getD (s.pp r) 0 := by
      unfold Cert.ey; rw [if_neg (by omega), if_pos (by omega)]; congr 2; omega
    simp only [this, h']
  · intro l hl
    have : c.ex s (2 + s.n + l) = c.X (s.lc l) := by
      unfold Cert.ex; rw [if_neg (by omega), if_neg (by omega)]; congr 2; omega
    have h' : c.ey s (2 + s.n + l) = c.ls.getD l 0 := by
      unfold Cert.ey; rw [if_neg (by omega), if_neg (by omega)]; congr 1; omega
    simp only [this, h']; omega
  · intro e he e' he' eq
    by_contra hne
    have hS : c.S s e ≠ c.S s e' := by
      rcases lt_or_gt_of_ne hne with l | l
      · exact h7 e' he' e l
      · exact (h7 e he e' l).symm
    rcases lt_or_gt_of_ne hS with l' | l'
    · exact absurd eq (hlt e he e' he' l').ne
    · exact absurd eq (hlt e' he' e he l').ne'
  · intro e he hg
    obtain ⟨τ, hτ, hlo, hhi, hst⟩ := h9 e he
    refine hG _ hg ⟨τ, hτ, ?_, fun ht => ?_⟩
    · rw [ev_lift s hpd, hsum]
      have := lsum_cmp (d := d) (f := s.loc τ) (g := fun i => c.st s i e)
        fun i hi hdi => (hst i hi (hcap i hi hdi)).1
      omega
    · rw [ev_lift s hpd, hsum]
      have := lsum_cmp (d := d) (g := hic τ) (f := fun i => c.st s i e)
        fun i hi hdi => (hst i hi (hcap i hi hdi)).2 ht
      have := hhi ht
      omega

end HL

end SevenFifths
