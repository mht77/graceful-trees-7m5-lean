import SFProfile

/-!
# The credit automaton of `source/cut/proof.tex` Lemma `prices` (l.140–177)

Letters of nonunit slope pairs, the credit lower bound of a phase of equal letters, and the
case lemmas behind the order of a rank group (key order: credit at least three; top group: an
explicit last member meeting the final requirement). Tree-free, and kept apart from
`SFPrices.lean` because these case splits dominate build memory.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

namespace Prices

inductive Ty | H | Hs | V | Vs | S | Sc | Sd | W
  deriving DecidableEq

namespace Ty
def gam : Ty → ℤ
  | .H => 0 | .Hs => -2 | .V => -2 | .Vs => -4 | .S => 3 | .Sc => 1 | .Sd => 1 | .W => 0
def isC : Ty → Bool
  | .H => true | .Hs => true | .V => false | .Vs => false | .S => true | .Sc => true | .Sd => true | .W => true
def isD : Ty → Bool
  | .H => false | .Hs => false | .V => true | .Vs => true | .S => true | .Sc => true | .Sd => true | .W => true
def recX : Ty → Bool
  | .H => false | .Hs => false | .V => false | .Vs => true | .S => false | .Sc => false | .Sd => true
  | .W => true
def recY : Ty → Bool
  | .H => false | .Hs => true | .V => false | .Vs => false | .S => false | .Sc => true | .Sd => false
  | .W => true
end Ty

def b2z (b : Bool) : ℤ := if b then 1 else 0

def acr (t : Ty) (bx by_ : Bool) : ℤ :=
  t.gam + 6 * (b2z (bx && !t.isD) + b2z (by_ && !t.isC)) +
    6 * (b2z (bx && t.recX) + b2z (by_ && t.recY))

def aph (t : Ty) (n : ℕ) (bx by_ : Bool) : ℤ :=
  if n = 0 then 0 else acr t bx by_ + ((n : ℤ) - 1) * acr t (bx && !t.isD) (by_ && !t.isC)

def aseq : List Ty → (Ty → ℕ) → Bool → Bool → ℤ
  | [], _, _, _ => 0
  | t :: o, c, bx, by_ => aph t (c t) bx by_ +
      aseq o c (bx && (c t == 0 || !t.isD)) (by_ && (c t == 0 || !t.isC))

def ordH : List Ty := [.Hs, .H, .Vs, .V, .W, .Sc, .Sd, .S]
def ordV : List Ty := [.Vs, .V, .Hs, .H, .W, .Sc, .Sd, .S]

def mk (h hs v vs s sc sd w : ℕ) : Ty → ℕ
  | .H => h | .Hs => hs | .V => v | .Vs => vs | .S => s | .Sc => sc | .Sd => sd | .W => w

set_option maxHeartbeats 1000000 in
theorem group_ge3H (h hs v vs s sc sd w : ℕ) (hne : 1 ≤ h + hs + v + vs + s + sc + sd + w)
    (hm : v + vs ≤ h + hs) : 3 ≤ aseq ordH (mk h hs v vs s sc sd w) true true := by
  by_cases e1 : h = 0 <;> by_cases e2 : hs = 0 <;> by_cases e3 : v = 0 <;> by_cases e4 : vs = 0 <;>
    by_cases e5 : s = 0 <;> by_cases e6 : sc = 0 <;> by_cases e7 : sd = 0 <;> by_cases e8 : w = 0 <;>
    simp [aseq, ordH, aph, acr, mk, Ty.gam, Ty.isC, Ty.isD, Ty.recX, Ty.recY, b2z, e1, e2, e3, e4,
      e5, e6, e7, e8] <;> omega


def keyOrd (c : Ty → ℕ) : List Ty := if c .V + c .Vs ≤ c .H + c .Hs then ordH else ordV

macro "acase" : tactic => `(tactic| (simp [aseq, ordH, ordV, keyOrd, aph, acr, mk, Ty.gam, Ty.isC, Ty.isD,
  Ty.recX, Ty.recY, b2z, *] <;> omega))

set_option maxHeartbeats 1000000 in
theorem group_ge3V (h hs v vs s sc sd w : ℕ) (hne : 1 ≤ h + hs + v + vs + s + sc + sd + w)
    (hm : h + hs < v + vs) : 3 ≤ aseq ordV (mk h hs v vs s sc sd w) true true := by
  by_cases e1 : h = 0 <;> by_cases e2 : hs = 0 <;> by_cases e3 : v = 0 <;> by_cases e4 : vs = 0 <;>
    by_cases e5 : s = 0 <;> by_cases e6 : sc = 0 <;> by_cases e7 : sd = 0 <;> by_cases e8 : w = 0 <;>
    acase

theorem brC1 (h hs : ℕ) (hA : 1 ≤ h + hs) :
    6 ≤ aseq ordH (mk h hs 0 0 0 0 0 0) true true ∧
      (h = 0 → 8 ≤ aseq ordH (mk h hs 0 0 0 0 0 0) true true) := by
  by_cases e1 : h = 0 <;> by_cases e2 : hs = 0 <;> constructor <;> (try intro) <;> acase

theorem brC2 (h hs v vs : ℕ) (hm : v + vs + 2 ≤ h + hs) :
    8 ≤ aseq ordH (mk h hs v vs 0 0 0 0) true true ∧
      (v = 0 → 10 ≤ aseq ordH (mk h hs v vs 0 0 0 0) true true) := by
  by_cases e1 : h = 0 <;> by_cases e2 : hs = 0 <;> by_cases e3 : v = 0 <;> by_cases e4 : vs = 0 <;>
    constructor <;> (try intro) <;> acase

theorem brC3 (h hs v vs : ℕ) (hA : 1 ≤ h + hs) (hm : h + hs + 1 ≤ v + vs) :
    6 ≤ aseq ordV (mk h hs v vs 0 0 0 0) true true ∧
      (h = 0 → 8 ≤ aseq ordV (mk h hs v vs 0 0 0 0) true true) := by
  by_cases e1 : h = 0 <;> by_cases e2 : hs = 0 <;> by_cases e3 : v = 0 <;> by_cases e4 : vs = 0 <;>
    constructor <;> (try intro) <;> acase

theorem brBsp (sc sd w : ℕ) :
    (1 ≤ sc → 6 ≤ aseq ordV (mk 0 0 1 0 0 (sc - 1 + 1) sd w) true true) ∧
      (sc = 0 → 1 ≤ sd + w → 8 ≤ aseq ordH (mk 1 0 0 0 0 0 sd w) true true) := by
  by_cases e6 : sc = 0 <;> by_cases e7 : sd = 0 <;> by_cases e8 : w = 0 <;>
    constructor <;> intros <;> acase

set_option maxHeartbeats 1000000 in
theorem brBgenH (h hs v vs sc sd w : ℕ) (t : Ty) (ht : t = .Sc ∨ t = .Sd ∨ t = .W)
    (hsc : t ≠ .Sc → sc = 0) (hsd : t = .W → sd = 0) (hnc : 1 ≤ h + hs + sc + sd + w)
    (hns : ¬ (h = 1 ∧ v = 1 ∧ hs = 0 ∧ vs = 0)) (hm : v + vs ≤ h + hs) :
    6 - t.gam ≤ aseq ordH (mk h hs v vs 0 sc sd w) true true := by
  rcases ht with rfl | rfl | rfl <;> (try simp only [ne_eq, reduceCtorEq, not_false_eq_true,
    forall_const, not_true_eq_false, IsEmpty.forall_iff] at hsc hsd) <;>
  by_cases e1 : h = 0 <;> by_cases e2 : hs = 0 <;> by_cases e3 : v = 0 <;> by_cases e4 : vs = 0 <;>
    by_cases e6 : sc = 0 <;> by_cases e7 : sd = 0 <;> by_cases e8 : w = 0 <;> acase

set_option maxHeartbeats 1000000 in
theorem brBgenV (h hs v vs sc sd w : ℕ) (t : Ty) (ht : t = .Sc ∨ t = .Sd ∨ t = .W)
    (hsc : t ≠ .Sc → sc = 0) (hsd : t = .W → sd = 0) (hnc : 1 ≤ h + hs + sc + sd + w)
    (hns : ¬ (h = 1 ∧ v = 1 ∧ hs = 0 ∧ vs = 0)) (hm : h + hs < v + vs) :
    6 - t.gam ≤ aseq ordV (mk h hs v vs 0 sc sd w) true true := by
  rcases ht with rfl | rfl | rfl <;> (try simp only [ne_eq, reduceCtorEq, not_false_eq_true,
    forall_const, not_true_eq_false, IsEmpty.forall_iff] at hsc hsd) <;>
  by_cases e1 : h = 0 <;> by_cases e2 : hs = 0 <;> by_cases e3 : v = 0 <;> by_cases e4 : vs = 0 <;>
    by_cases e6 : sc = 0 <;> by_cases e7 : sd = 0 <;> by_cases e8 : w = 0 <;> acase


/-! ## The top group -/

/-- The final requirement on the credit: `6` if a prefix member of the top group has `c = R`,
else `1`, or `-1` for a last member with `c < R`. -/
def needP (c : Ty → ℕ) (t : Ty) : ℤ :=
  if 1 ≤ c .H + c .Hs + c .S + c .Sc + c .Sd + c .W then 6 else if t.isC then 1 else -1

def dec (c : Ty → ℕ) (t : Ty) : Ty → ℕ := Function.update c t (c t - 1)

section DecMk
variable (h hs v vs s sc sd w : ℕ)
theorem dec_H : dec (mk h hs v vs s sc sd w) .H = mk (h - 1) hs v vs s sc sd w := by
  funext x; cases x <;> simp [dec, mk, Function.update]
theorem dec_Hs : dec (mk h hs v vs s sc sd w) .Hs = mk h (hs - 1) v vs s sc sd w := by
  funext x; cases x <;> simp [dec, mk, Function.update]
theorem dec_V : dec (mk h hs v vs s sc sd w) .V = mk h hs (v - 1) vs s sc sd w := by
  funext x; cases x <;> simp [dec, mk, Function.update]
theorem dec_Vs : dec (mk h hs v vs s sc sd w) .Vs = mk h hs v (vs - 1) s sc sd w := by
  funext x; cases x <;> simp [dec, mk, Function.update]
theorem dec_S : dec (mk h hs v vs s sc sd w) .S = mk h hs v vs (s - 1) sc sd w := by
  funext x; cases x <;> simp [dec, mk, Function.update]
theorem dec_Sc : dec (mk h hs v vs s sc sd w) .Sc = mk h hs v vs s (sc - 1) sd w := by
  funext x; cases x <;> simp [dec, mk, Function.update]
theorem dec_Sd : dec (mk h hs v vs s sc sd w) .Sd = mk h hs v vs s sc (sd - 1) w := by
  funext x; cases x <;> simp [dec, mk, Function.update]
theorem dec_W : dec (mk h hs v vs s sc sd w) .W = mk h hs v vs s sc sd (w - 1) := by
  funext x; cases x <;> simp [dec, mk, Function.update]
end DecMk

theorem aseq_zero (o : List Ty) (bx by_ : Bool) : aseq o (mk 0 0 0 0 0 0 0 0) bx by_ = 0 := by
  induction o generalizing bx by_ with
  | nil => rfl
  | cons t o ih => cases t <;> simp [aseq, aph, mk, ih]

theorem ge3 (h hs v vs s sc sd w : ℕ) (hne : 1 ≤ h + hs + v + vs + s + sc + sd + w) :
    3 ≤ aseq (keyOrd (mk h hs v vs s sc sd w)) (mk h hs v vs s sc sd w) true true := by
  unfold keyOrd
  by_cases hm : v + vs ≤ h + hs
  · rw [if_pos (by simpa only [mk] using hm)]; exact group_ge3H _ _ _ _ _ _ _ _ hne hm
  · rw [if_neg (by simpa only [mk] using hm)]; exact group_ge3V _ _ _ _ _ _ _ _ hne (by omega)

theorem keyOrd_cases (c : Ty → ℕ) : keyOrd c = ordH ∨ keyOrd c = ordV := by
  unfold keyOrd; split_ifs <;> simp

macro "fin_top" : tactic =>
  `(tactic| (simp only [Nat.sub_self, needP, mk, Ty.gam, Ty.isC, Bool.false_eq_true,
    ↓reduceIte] at *; split_ifs <;> omega))

/-- An order of the top group (`source/cut/proof.tex` l.140–177): a last member and a phase
order of the rest meeting the final requirement. -/
theorem top_okM (h hs v vs s sc sd w : ℕ) (low : ℤ) (hl : 0 ≤ low)
    (hne : 2 ≤ h + hs + v + vs + s + sc + sd + w ∨
      (1 ≤ h + hs + v + vs + s + sc + sd + w ∧ 3 ≤ low)) :
    ∃ t, 1 ≤ mk h hs v vs s sc sd w t ∧ ∃ o, (o = ordH ∨ o = ordV) ∧
      needP (dec (mk h hs v vs s sc sd w) t) t ≤
        low + aseq o (dec (mk h hs v vs s sc sd w) t) true true + t.gam := by
  by_cases hS : 1 ≤ s
  · refine ⟨.S, hS, keyOrd (mk h hs v vs (s - 1) sc sd w), keyOrd_cases _, ?_⟩
    rw [dec_S]
    by_cases hp : 1 ≤ h + hs + v + vs + (s - 1) + sc + sd + w
    · have := ge3 h hs v vs (s - 1) sc sd w hp; fin_top
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : h = 0 ∧ hs = 0 ∧ v = 0 ∧ vs = 0 ∧ sc = 0 ∧
        sd = 0 ∧ w = 0 := by omega
      have : s - 1 = 0 := by omega
      rw [this, aseq_zero]; fin_top
  have hs0 : s = 0 := by omega
  subst hs0
  by_cases hsym : 1 ≤ sc + sd + w
  · by_cases hsp : h = 1 ∧ v = 1 ∧ hs = 0 ∧ vs = 0
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hsp
      by_cases hsc : 1 ≤ sc
      · refine ⟨.H, by simp [mk], ordV, Or.inr rfl, ?_⟩
        rw [dec_H]
        have := (brBsp sc sd w).1 hsc
        rw [show sc - 1 + 1 = sc by omega] at this
        fin_top
      · refine ⟨.V, by simp [mk], ordH, Or.inl rfl, ?_⟩
        rw [dec_V]
        have := (brBsp sc sd w).2 (by omega) (by omega)
        have hsc0 : sc = 0 := by omega
        subst hsc0
        fin_top
    · -- the last member is the first of `Sc, Sd, W` present
      have key : ∀ t : Ty, (t = .Sc ∨ t = .Sd ∨ t = .W) → 1 ≤ mk h hs v vs 0 sc sd w t →
          (t ≠ .Sc → sc = 0) → (t = .W → sd = 0) →
          ∃ o, (o = ordH ∨ o = ordV) ∧ needP (dec (mk h hs v vs 0 sc sd w) t) t ≤
            low + aseq o (dec (mk h hs v vs 0 sc sd w) t) true true + t.gam := by
        intro t ht ht1 hsc hsd
        have hd : ∃ sc' sd' w', dec (mk h hs v vs 0 sc sd w) t = mk h hs v vs 0 sc' sd' w' ∧
            sc' + sd' + w' + 1 = sc + sd + w ∧ (t ≠ .Sc → sc' = 0) ∧ (t = .W → sd' = 0) := by
          rcases ht with rfl | rfl | rfl <;> simp only [mk] at ht1
          · exact ⟨sc - 1, sd, w, dec_Sc .., by omega, by simp, by simp⟩
          · exact ⟨sc, sd - 1, w, dec_Sd .., by omega, fun _ => hsc (by simp), by simp⟩
          · exact ⟨sc, sd, w - 1, dec_W .., by omega, fun _ => hsc (by simp), fun _ => hsd rfl⟩
        obtain ⟨sc', sd', w', hdec, hsum, hsc', hsd'⟩ := hd
        rw [hdec]
        have hg : 0 ≤ t.gam ∧ (t ≠ .W → 1 ≤ t.gam) := by
          rcases ht with rfl | rfl | rfl <;> simp [Ty.gam]
        have hc : t.isC = true := by rcases ht with rfl | rfl | rfl <;> rfl
        by_cases hnc : 1 ≤ h + hs + sc' + sd' + w'
        · by_cases hm : v + vs ≤ h + hs
          · refine ⟨ordH, Or.inl rfl, ?_⟩
            have := brBgenH h hs v vs sc' sd' w' t ht hsc' (fun e => hsd' e) hnc hsp hm
            simp only [needP, mk]; split_ifs <;> omega
          · refine ⟨ordV, Or.inr rfl, ?_⟩
            have := brBgenV h hs v vs sc' sd' w' t ht hsc' (fun e => hsd' e) hnc hsp (by omega)
            simp only [needP, mk]; split_ifs <;> omega
        · by_cases hp : 1 ≤ h + hs + v + vs + 0 + sc' + sd' + w'
          · refine ⟨keyOrd (mk h hs v vs 0 sc' sd' w'), keyOrd_cases _, ?_⟩
            have := ge3 h hs v vs 0 sc' sd' w' hp
            simp only [needP, mk, hc]; split_ifs <;> omega
          · refine ⟨ordH, Or.inl rfl, ?_⟩
            obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : h = 0 ∧ hs = 0 ∧ v = 0 ∧ vs = 0 ∧
              sc' = 0 ∧ sd' = 0 ∧ w' = 0 := by omega
            rw [aseq_zero]
            have hW : t ≠ .W ∨ 3 ≤ low := by omega
            simp only [needP, mk, hc]; split_ifs <;> rcases hW with hW | hW <;>
              [have := hg.2 hW; skip; have := hg.2 hW; skip] <;> omega
      by_cases hsc : 1 ≤ sc
      · obtain ⟨o, ho, hb⟩ := key .Sc (Or.inl rfl) hsc (fun h => absurd rfl h) (by simp)
        exact ⟨.Sc, hsc, o, ho, hb⟩
      · by_cases hsd : 1 ≤ sd
        · obtain ⟨o, ho, hb⟩ := key .Sd (Or.inr (Or.inl rfl)) hsd (fun _ => by omega) (by simp)
          exact ⟨.Sd, hsd, o, ho, hb⟩
        · obtain ⟨o, ho, hb⟩ := key .W (Or.inr (Or.inr rfl)) (by simp only [mk]; omega)
            (fun _ => by omega) (fun _ => by omega)
          exact ⟨.W, by simp only [mk]; omega, o, ho, hb⟩
  have h0 : sc = 0 ∧ sd = 0 ∧ w = 0 := by omega
  obtain ⟨rfl, rfl, rfl⟩ := h0
  by_cases hA : h + hs = 0
  · obtain ⟨rfl, rfl⟩ : h = 0 ∧ hs = 0 := by omega
    by_cases hv : 1 ≤ v
    · refine ⟨.V, hv, ordV, Or.inr rfl, ?_⟩
      rw [dec_V]
      by_cases hp : 1 ≤ (v - 1) + vs
      · have := group_ge3V 0 0 (v - 1) vs 0 0 0 0 (by omega) (by omega); fin_top
      · obtain ⟨rfl⟩ : vs = 0 := by omega
        rw [show v - 1 = 0 by omega, aseq_zero]; fin_top
    · refine ⟨.Vs, by simp only [mk]; omega, ordV, Or.inr rfl, ?_⟩
      rw [dec_Vs]
      have hv0 : v = 0 := by omega
      subst hv0
      by_cases hp : 1 ≤ vs - 1
      · have := group_ge3V 0 0 0 (vs - 1) 0 0 0 0 (by omega) (by omega); fin_top
      · rw [show vs - 1 = 0 by omega, aseq_zero]; fin_top
  by_cases hB : v + vs = 0
  · obtain ⟨rfl, rfl⟩ : v = 0 ∧ vs = 0 := by omega
    by_cases hh : 1 ≤ h
    · refine ⟨.H, hh, ordH, Or.inl rfl, ?_⟩
      rw [dec_H]
      by_cases hp : 1 ≤ (h - 1) + hs
      · have := (brC1 (h - 1) hs hp).1; fin_top
      · obtain ⟨rfl⟩ : hs = 0 := by omega
        rw [show h - 1 = 0 by omega, aseq_zero]; fin_top
    · have hh0 : h = 0 := by omega
      subst hh0
      refine ⟨.Hs, by simp only [mk]; omega, ordH, Or.inl rfl, ?_⟩
      rw [dec_Hs]
      by_cases hp : 1 ≤ hs - 1
      · have := (brC1 0 (hs - 1) (by omega)).2 rfl; fin_top
      · rw [show hs - 1 = 0 by omega, aseq_zero]; fin_top
  by_cases hAB : v + vs < h + hs
  · by_cases hv : 1 ≤ v
    · refine ⟨.V, hv, ordH, Or.inl rfl, ?_⟩
      rw [dec_V]
      have := (brC2 h hs (v - 1) vs (by omega)).1; fin_top
    · have hv0 : v = 0 := by omega
      subst hv0
      refine ⟨.Vs, by simp only [mk]; omega, ordH, Or.inl rfl, ?_⟩
      rw [dec_Vs]
      have := (brC2 h hs 0 (vs - 1) (by omega)).2 rfl; fin_top
  · by_cases hh : 1 ≤ h
    · refine ⟨.H, hh, ordV, Or.inr rfl, ?_⟩
      rw [dec_H]
      by_cases hp : 1 ≤ (h - 1) + hs
      · have := (brC3 (h - 1) hs v vs hp (by omega)).1; fin_top
      · have := group_ge3V (h - 1) hs v vs 0 0 0 0 (by omega) (by omega); fin_top
    · have hh0 : h = 0 := by omega
      subst hh0
      refine ⟨.Hs, by simp only [mk]; omega, ordV, Or.inr rfl, ?_⟩
      rw [dec_Hs]
      by_cases hp : 1 ≤ hs - 1
      · have := (brC3 0 (hs - 1) v vs (by omega) (by omega)).2 rfl; fin_top
      · have := group_ge3V 0 (hs - 1) v vs 0 0 0 0 (by omega) (by omega); fin_top



end Prices

end SevenFifths
