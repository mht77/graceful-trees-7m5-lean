import SFFinShape
import SFScreen

/-!
# Word certificates on shapes: separated lifts and isomorphisms

`sepChk`: every root sum lies below every other sum, so translating the nonroot first positions
gives every larger `q` at zero guards. `isoChk`: an index bijection between two parent words, so
an enumeration by one word gives one by the other.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

/-- Root sums below all other sums. -/
def sepChk (w ps : List ℕ) : Bool :=
  (List.range w.length).all fun i => (List.range w.length).all fun j =>
    !(w.getD i 0 == 0) || (w.getD j 0 == 0) || decide (esum w ps i < esum w ps j)

/-- A separated zero-guard placement at `q0` gives every `q ≥ q0`. -/
theorem zero_lift {w : List ℕ} {sd : List Bool} (hsd : SideOK w sd) {q0 X Y : ℕ} {ps : List ℕ}
    (h : WOK w sd q0 ∅ X Y ps) (hs : sepChk w ps = true) (q : ℕ) (hq : q0 ≤ q) :
    ∃ ps', WOK w sd q ∅ X Y ps' := by
  simp only [sepChk, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, beq_iff_eq, decide_eq_true_eq] at hs
  have := h.qshift hsd (q - q0) (fun i hi j hj hi0 hj0 => by
    rcases hs i hi j hj with (h1 | h1) | h1
    · exact absurd hi0 h1
    · exact absurd h1 hj0
    · omega) (Z' := ∅) (by simp)
  rw [show q0 + (q - q0) = q by omega] at this
  exact ⟨_, this⟩

theorem gd (l : List ℕ) {j : ℕ} (h : j < l.length) : l.getD j 0 = l[j] := by
  simp [List.getD_eq_getElem?_getD, h]

/-- `σ` maps the indices of `w2` bijectively onto those of `w1`, fixing the root, with parents
corresponding. -/
def isoChk (w1 w2 σ : List ℕ) : Bool :=
  (w2.length == w1.length) && (σ.length == w1.length + 1) && (σ.getD 0 0 == 0) && σ.Nodup &&
    σ.all (· < w1.length + 1) &&
    (List.range w2.length).all fun j =>
      decide (1 ≤ σ.getD (j + 1) 0) && (w1.getD (σ.getD (j + 1) 0 - 1) 0 == σ.getD (w2.getD j 0) 0)

theorem shapeOn_iso {V : Type*} [DecidableEq V] {par : V → V} {S : Finset V} {u : V}
    {w1 w2 σ : List ℕ} (h : IsShapeOn par S u w1) (hc : isoChk w1 w2 σ = true) :
    IsShapeOn par S u w2 := by
  simp only [isoChk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hl2, hlσ⟩, h0⟩, hnd⟩, hlt⟩, hpar⟩ := hc
  obtain ⟨f, hf0, hfi, hS, hfp⟩ := h
  have hσlt : ∀ j < w1.length + 1, σ.getD j 0 < w1.length + 1 := fun j hj =>
    hlt _ (by rw [gd σ (by omega)]; exact List.getElem_mem _)
  have hσinj : ∀ i < w1.length + 1, ∀ j < w1.length + 1, σ.getD i 0 = σ.getD j 0 → i = j := by
    intro i hi j hj e
    rw [gd σ (by omega), gd σ (by omega)] at e
    exact (List.Nodup.getElem_inj_iff hnd).1 e
  have hσsurj : ∀ k < w1.length + 1, ∃ j < w1.length + 1, σ.getD j 0 = k := by
    intro k hk
    have hsub : (range (w1.length + 1)).image (fun j => σ.getD j 0) = range (w1.length + 1) := by
      refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
        exact mem_range.2 (hσlt j (mem_range.1 hj))
      · rw [card_image_of_injOn fun i hi j hj e => hσinj i (by simpa using hi) j (by simpa using hj) e]
    have : k ∈ (range (w1.length + 1)).image (fun j => σ.getD j 0) := by rw [hsub]; simpa using hk
    obtain ⟨j, hj, e⟩ := mem_image.1 this
    exact ⟨j, mem_range.1 hj, e⟩
  refine ⟨fun j => f (σ.getD j 0), by show f (σ.getD 0 0) = u; rw [h0, hf0], ?_, ?_, fun j hj => ?_⟩
  · intro i hi j hj e
    simp only [coe_range, Set.mem_Iio] at hi hj
    rw [hl2] at hi hj
    exact hσinj i hi j hj (hfi (by simpa using hσlt i hi) (by simpa using hσlt j hj) e)
  · rw [hS, hl2]
    ext v
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨j, hj, rfl⟩ := hσsurj k hk
      exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨_, hσlt j hj, rfl⟩
  · obtain ⟨h1, h2⟩ := hpar j hj
    have hk := hσlt (j + 1) (by omega)
    have := hfp (σ.getD (j + 1) 0 - 1) (by omega)
    rw [show σ.getD (j + 1) 0 - 1 + 1 = σ.getD (j + 1) 0 by omega, h2] at this
    exact this

/-- A word placement of a set enumerated by the word. -/
theorem fit_of_shapeOn {V : Type*} [Fintype V] [DecidableEq V] {par : V → V} {col : V → Bool} {S : Finset V}
    {u : V} (hP : IsPiece par col S u) {w : List ℕ} (h : IsShapeOn par S u w) {sd : List Bool}
    (hsd : SideOK w sd) {q : ℕ} {Z : Finset ℕ} {X Y : ℕ} {ps : List ℕ} (hw : WOK w sd q Z X Y ps) :
    ∃ pos, FitQ par col S u q Z X Y pos := by
  obtain ⟨f, hf0, hfi, hfd, hfp⟩ := h
  obtain ⟨pos, hp, -⟩ := fit_of_wok_on hP hf0 hfi hfd hfp hsd hw
  exact ⟨pos, hp⟩

end SevenFifths
