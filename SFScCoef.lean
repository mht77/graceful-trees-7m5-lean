import SFLists

/-!
# Lists that need the signed count (`coefficient`)

Each `czᵢ = (d, z)`: `z ≤ d` pointwise with nonzero count, so `d` passes (`listOK_coeff`); `z` is
chosen (work/sav/coefcost.py) to keep the kernel evaluation small. One theorem per pair (memory).
-/

namespace SevenFifths

def coefOK (p : List ℤ × List ℤ) : Bool :=
  p.2.length == p.1.length && (List.range p.1.length).all (fun j => decide (p.2.getD j 0 ≤ p.1.getD j 0))
    && Scr.coefficient p.2 != 0

theorem coefOK_sound {p : List ℤ × List ℤ} (h : coefOK p = true) : Scr.ListOK p.1 := by
  unfold coefOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at h
  exact Scr.listOK_coeff h.1.1 h.1.2 h.2

/-- DP cost 491. -/
def cz0 : List ℤ × List ℤ := ([-3, -2, -1, 0, 1, 2, 2, 2, 2], [-3, -2, -2, -2, 1, 2, 2, 2, 2])
/-- DP cost 674. -/
def cz1 : List ℤ × List ℤ := ([-2, -2, -1, 0, 1, 2, 2], [-2, -2, -1, 0, 1, 2, 2])
/-- DP cost 1051. -/
def cz2 : List ℤ × List ℤ := ([-3, -2, -1, 0, 1, 2, 2, 2], [-3, -2, -2, 0, 1, 2, 2, 2])
/-- DP cost 1051. -/
def cz3 : List ℤ × List ℤ := ([-3, -2, -1, 0, 1, 2, 3, 3], [-3, -2, -2, 0, 1, 2, 2, 2])
/-- DP cost 1816. -/
def cz4 : List ℤ × List ℤ := ([-2, -2, -2, -1, 0, 1, 2, 3, 3], [-2, -2, -2, -2, 0, 1, 1, 3, 3])
/-- DP cost 2218. -/
def cz5 : List ℤ × List ℤ := ([-3, -2, -1, 0, 0, 1, 2, 3, 3], [-3, -2, -1, 0, 0, 0, 2, 2, 2])
/-- DP cost 3720. -/
def cz6 : List ℤ × List ℤ := ([-3, -2, -1, -1, 0, 1, 2, 2, 3, 4, 4], [-3, -2, -1, -1, -1, 1, 1, 1, 1, 3, 1])
/-- DP cost 3757. -/
def cz7 : List ℤ × List ℤ := ([-2, -2, -1, -1, 0, 0, 1, 1, 2, 2, 2], [-2, -2, -1, -1, -1, -1, 1, 1, 2, 2, 2])
/-- DP cost 3757. -/
def cz8 : List ℤ × List ℤ := ([-2, -2, -1, -1, 0, 0, 1, 1, 2, 2, 3], [-2, -2, -1, -1, -1, -1, 1, 1, 2, 2, 2])
/-- DP cost 3885. -/
def cz9 : List ℤ × List ℤ := ([-3, -2, -1, -1, 0, 1, 1, 2, 3, 3], [-3, -3, -1, -1, -1, 1, 1, 1, 3, 3])
/-- DP cost 5882. -/
def cz10 : List ℤ × List ℤ := ([-2, -2, -1, -1, 0, 0, 0, 1, 1, 2, 2, 2], [-2, -2, -1, -1, 0, 0, 0, 0, 0, 2, 2, 2])
/-- DP cost 7568. -/
def cz11 : List ℤ × List ℤ := ([-2, -2, -1, -1, 0, 0, 1, 1, 2, 2], [-2, -2, -1, -1, 0, 0, 1, 1, 2, 2])
/-- DP cost 8059. -/
def cz12 : List ℤ × List ℤ := ([-3, -2, -2, -1, 0, 0, 1, 2, 2, 3, 3], [-3, -2, -2, -2, 0, 0, 1, 2, 2, 2, 2])
/-- DP cost 9265. -/
def cz13 : List ℤ × List ℤ := ([-2, -2, -1, -1, -1, 0, 0, 1, 1, 1, 2, 2, 2], [-2, -2, -1, -1, -1, -1, -1, 1, 1, 1, 2, 2, 2])
/-- DP cost 12561. -/
def cz14 : List ℤ × List ℤ := ([-4, -3, -2, -1, 0, 1, 2, 3, 4, 4, 4], [-4, -3, -2, -2, 0, 1, 2, 2, 2, 2, 2])
/-- DP cost 14326. -/
def cz15 : List ℤ × List ℤ := ([-2, -2, -2, -2, -1, 0, 1, 2, 3, 4], [-2, -2, -2, -2, -2, 0, 1, 2, 3, 4])
/-- DP cost 15646. -/
def cz16 : List ℤ × List ℤ := ([-3, -2, -2, -1, 0, 0, 1, 2, 2, 3, 4, 4], [-3, -3, -3, -3, 0, 0, 0, 2, 2, 2, 4, 2])
/-- DP cost 15989. -/
def cz17 : List ℤ × List ℤ := ([-2, -2, -2, -2, -2, -1, 0, 1, 2, 3, 4, 5], [-2, -2, -2, -2, -2, -2, 0, 1, 2, 3, 3, 3])
/-- DP cost 17366. -/
def cz18 : List ℤ × List ℤ := ([-4, -3, -2, -1, -1, 0, 1, 2, 2, 3, 4, 5, 5], [-4, -3, -3, -1, -1, -1, 1, 2, 2, 2, 2, 2, 2])
/-- DP cost 23606. -/
def cz19 : List ℤ × List ℤ := ([-4, -3, -2, -1, 0, 0, 1, 2, 3, 4, 5, 5], [-4, -4, -2, -2, 0, 0, 0, 0, 3, 3, 3, 3])
/-- DP cost 25992. -/
def cz20 : List ℤ × List ℤ := ([-4, -3, -2, -1, 0, 1, 2, 3, 4, 4], [-4, -3, -2, -1, -1, 1, 1, 3, 3, 3])
/-- DP cost 58795. -/
def cz21 : List ℤ × List ℤ := ([-4, -3, -2, -1, 0, 0, 1, 2, 3, 4, 4], [-4, -3, -2, -2, 0, 0, 0, 2, 3, 3, 3])

theorem cz0_ok : coefOK cz0 = true := by decide +kernel
theorem cz1_ok : coefOK cz1 = true := by decide +kernel
theorem cz2_ok : coefOK cz2 = true := by decide +kernel
theorem cz3_ok : coefOK cz3 = true := by decide +kernel
theorem cz4_ok : coefOK cz4 = true := by decide +kernel
theorem cz5_ok : coefOK cz5 = true := by decide +kernel
theorem cz6_ok : coefOK cz6 = true := by decide +kernel
theorem cz7_ok : coefOK cz7 = true := by decide +kernel
theorem cz8_ok : coefOK cz8 = true := by decide +kernel
theorem cz9_ok : coefOK cz9 = true := by decide +kernel
theorem cz10_ok : coefOK cz10 = true := by decide +kernel
theorem cz11_ok : coefOK cz11 = true := by decide +kernel
theorem cz12_ok : coefOK cz12 = true := by decide +kernel
theorem cz13_ok : coefOK cz13 = true := by decide +kernel
theorem cz14_ok : coefOK cz14 = true := by decide +kernel
theorem cz15_ok : coefOK cz15 = true := by decide +kernel
theorem cz16_ok : coefOK cz16 = true := by decide +kernel
theorem cz17_ok : coefOK cz17 = true := by decide +kernel
theorem cz18_ok : coefOK cz18 = true := by decide +kernel
theorem cz19_ok : coefOK cz19 = true := by decide +kernel
theorem cz20_ok : coefOK cz20 = true := by decide +kernel
theorem cz21_ok : coefOK cz21 = true := by decide +kernel

def coefZ : List (List ℤ × List ℤ) := [cz0, cz1, cz2, cz3, cz4, cz5, cz6, cz7, cz8, cz9, cz10, cz11, cz12, cz13, cz14, cz15, cz16, cz17, cz18, cz19, cz20, cz21]

theorem coefZ_ok : coefZ.all coefOK = true := by
  simp only [coefZ, List.all_cons, List.all_nil, cz0_ok, cz1_ok, cz2_ok, cz3_ok, cz4_ok, cz5_ok, cz6_ok, cz7_ok, cz8_ok, cz9_ok, cz10_ok, cz11_ok, cz12_ok, cz13_ok, cz14_ok, cz15_ok, cz16_ok, cz17_ok, cz18_ok, cz19_ok, cz20_ok, cz21_ok, Bool.and_self]

end SevenFifths
