import SFScDW
import SFScDet

/-! `firstChoices` facts through `okLD`. -/

namespace SevenFifths

namespace Scr

def fcFindD (second : List ℕ) (b : ℕ) : Option ℕ :=
  let inds : List ℕ := (second.reverse.zipIdx).flatMap fun p => List.replicate p.1 p.2
  (List.range' 1 (second.length - b)).find? fun (c : ℕ) =>
    okLD (inds.map fun (i : ℕ) => min ((i : ℤ) - (b : ℤ)) (c : ℤ))

theorem fcFindD_eq (second : List ℕ) (b : ℕ) : fcFindD second b = fcFind second b := by
  unfold fcFindD fcFind; simp only [okLD_eq]

def fcOKD (x : List ℕ × ℕ × ℕ) : Bool :=
  decide (1 ≤ x.2.1 ∧ x.2.1 < x.1.length) && fcFindD x.1 x.2.1 == some x.2.2

theorem fcOKD_sound {x : List ℕ × ℕ × ℕ} (h : fcOKD x = true) : (x.2.1, x.2.2) ∈ firstChoices x.1 := by
  unfold fcOKD at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, fcFindD_eq] at h
  have hne : x.1 ≠ [] := by intro h0; rw [h0] at h; simp at h
  refine fcOK_sound (HyFC := []) (by simp) (fl := false) ?_
  unfold fcOK
  simp only [Bool.false_eq_true, if_false, if_neg hne, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact h

theorem all_app {α : Type*} {p : α → Bool} {l1 l2 : List α} (h1 : l1.all p = true)
    (h2 : l2.all p = true) : (l1 ++ l2).all p = true := by
  simp [List.all_append, h1, h2]

end Scr

end SevenFifths
