import SFPlMany

/-!
# Generic glue of four-edge arms onto a placement

A placement of the old piece and explicit arm positions `ap i j` (arm `i`, depth `j + 1`; odd `j`
on the root's side) whose positions and edge sums avoid each other and the guards give a placement
of the piece with the arms. Lemma `many`, arms.tex Lemma `step` and fifth Lemma `simple` are
arithmetic on top of this.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- The sum on the edge into arm vertex `j` of arm `i` (the root sits at zero). -/
def asm (ap : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ := if j = 0 then ap i 0 else ap i j + ap i (j - 1)

section Core

variable {V : Type*} [DecidableEq V] (par : V → V) (col : V → Bool)

theorem arms_glue {S : Finset V} {ρ : V} (hS : IsPiece par col S ρ) {r : ℕ} {av : ℕ → V}
    (hA : ArmsOK par col S ρ r av) {q X Y : ℕ} {Z : Finset ℕ} {p0 : V → ℕ}
    (hp : FitQ par col S ρ q Z X Y p0) (ap : ℕ → ℕ → ℕ)
    (h1 : ∀ i < r, ∀ j < 4, j % 2 = 1 → q + 1 ≤ ap i j ∧ ap i j < q + X)
    (h2 : ∀ i < r, ∀ j < 4, j % 2 = 0 → ap i j < Y)
    (hinj : ∀ i < r, ∀ j < 4, ∀ i' < r, ∀ j' < 4, j % 2 = j' % 2 → ap i j = ap i' j' →
      i = i' ∧ j = j')
    (hpos : ∀ v ∈ S, ∀ i < r, ∀ j < 4, (col v = col ρ ↔ j % 2 = 1) → p0 v ≠ ap i j)
    (hsinj : ∀ i < r, ∀ j < 4, ∀ i' < r, ∀ j' < 4, asm ap i j = asm ap i' j' → i = i' ∧ j = j')
    (hsS : ∀ v ∈ S, v ≠ ρ → ∀ i < r, ∀ j < 4, p0 v + p0 (par v) ≠ asm ap i j)
    (hZ : ∀ i < r, ∀ j < 4, asm ap i j ∉ Z) :
    ∃ pos, FitQ par col (S ∪ (range (4 * r)).image av) ρ q Z X Y pos ∧
      (∀ v ∈ S, pos v = p0 v) ∧ ∀ m < 4 * r, pos (av m) = ap (m / 4) (m % 4) := by
  classical
  let ix : V → ℕ := Function.invFunOn av (range (4 * r) : Set ℕ)
  have hix : ∀ m < 4 * r, ix (av m) = m := fun m hm =>
    hA.inj.leftInvOn_invFunOn (by simpa using hm)
  let pos : V → ℕ := fun v => if v ∈ S then p0 v else ap (ix v / 4) (ix v % 4)
  have hposA : ∀ m < 4 * r, pos (av m) = ap (m / 4) (m % 4) := fun m hm => by
    simp only [pos, if_neg (hA.out m hm), hix m hm]
  have hposS : ∀ v ∈ S, pos v = p0 v := fun v hv => by simp only [pos, if_pos hv]
  have hρ : pos ρ = 0 := by rw [hposS ρ hS.mem]; exact hp.root
  have hdiv : ∀ m, m = 4 * (m / 4) + m % 4 := fun m => by omega
  have parA : ∀ m < 4 * r, par (av m) = if m % 4 = 0 then ρ else av (m - 1) := fun m hm => by
    split_ifs with h0
    · rw [hdiv m, h0, Nat.add_zero]; exact hA.par0 _ (by omega)
    · have := hA.parS (m / 4) (by omega) (m % 4 - 1) (by omega)
      rwa [show 4 * (m / 4) + (m % 4 - 1) + 1 = m by omega,
        show 4 * (m / 4) + (m % 4 - 1) = m - 1 by omega] at this
  have colA : ∀ m < 4 * r, (col (av m) = col ρ ↔ m % 4 % 2 = 1) := fun m hm => by
    have := hA.col (m / 4) (by omega) (m % 4) (by omega)
    rwa [← hdiv m] at this
  have sumA : ∀ m < 4 * r, pos (av m) + pos (par (av m)) = asm ap (m / 4) (m % 4) :=
    fun m hm => by
      rw [parA m hm, hposA m hm]
      split_ifs with h0
      · rw [hρ, asm, if_pos h0, Nat.add_zero, h0]
      · rw [hposA (m - 1) (by omega), asm, if_neg h0,
          show (m - 1) / 4 = m / 4 by omega, show (m - 1) % 4 = m % 4 - 1 by omega]
  have sumS : ∀ v ∈ S, v ≠ ρ → pos v + pos (par v) = p0 v + p0 (par v) := fun v hv hvρ => by
    rw [hposS v hv, hposS _ (hS.par_mem v hv hvρ)]
  have memS' : ∀ v ∈ S ∪ (range (4 * r)).image av, v ∈ S ∨ ∃ m < 4 * r, v = av m := by
    intro v hv
    rcases mem_union.1 hv with h | h
    · exact Or.inl h
    · obtain ⟨m, hm, rfl⟩ := mem_image.1 h
      exact Or.inr ⟨m, mem_range.1 hm, rfl⟩
  have hq : ∀ m < 4 * r, m / 4 < r := fun m hm => by omega
  have h4 : ∀ m, m % 4 < 4 := fun m => Nat.mod_lt m (by norm_num)
  refine ⟨pos, ⟨hρ, ?_, ?_, ?_, ?_, ?_⟩, hposS, hposA⟩
  · intro v hv w' hw hc he
    rcases memS' v hv with hv | ⟨m, hm, rfl⟩ <;> rcases memS' w' hw with hw | ⟨m', hm', rfl⟩
    · rw [hposS v hv, hposS w' hw] at he; exact hp.inj v hv w' hw hc he
    · rw [hposS v hv, hposA m' hm'] at he
      exact absurd he (hpos v hv _ (hq m' hm') _ (h4 m') (by rw [hc]; exact colA m' hm'))
    · rw [hposA m hm, hposS w' hw] at he
      exact absurd he.symm (hpos w' hw _ (hq m hm) _ (h4 m) (by rw [← hc]; exact colA m hm))
    · rw [hposA m hm, hposA m' hm'] at he
      have hpar : m % 4 % 2 = m' % 4 % 2 := by
        have key : m % 4 % 2 = 1 ↔ m' % 4 % 2 = 1 := by rw [← colA m hm, ← colA m' hm', hc]
        by_cases h : m % 4 % 2 = 1
        · have := key.1 h; omega
        · have := key.not.1 h; omega
      have := hinj _ (hq m hm) _ (h4 m) _ (hq m' hm') _ (h4 m') hpar he
      rw [hdiv m, hdiv m', this.1, this.2]
  · intro v hv hc hvρ
    rcases memS' v hv with hv | ⟨m, hm, rfl⟩
    · rw [hposS v hv]; exact hp.mid v hv hc hvρ
    · rw [hposA m hm]; exact h1 _ (hq m hm) _ (h4 m) ((colA m hm).1 hc)
  · intro v hv hc
    rcases memS' v hv with hv | ⟨m, hm, rfl⟩
    · rw [hposS v hv]; exact hp.lt2 v hv hc
    · rw [hposA m hm]
      exact h2 _ (hq m hm) _ (h4 m) (by have := (colA m hm).not.1 hc; omega)
  · intro v hv w' hw hvρ hwρ he
    rcases memS' v hv with hv | ⟨m, hm, rfl⟩ <;> rcases memS' w' hw with hw | ⟨m', hm', rfl⟩
    · rw [sumS v hv hvρ, sumS w' hw hwρ] at he; exact hp.sums v hv w' hw hvρ hwρ he
    · rw [sumS v hv hvρ, sumA m' hm'] at he
      exact absurd he (hsS v hv hvρ _ (hq m' hm') _ (h4 m'))
    · rw [sumA m hm, sumS w' hw hwρ] at he
      exact absurd he.symm (hsS w' hw hwρ _ (hq m hm) _ (h4 m))
    · rw [sumA m hm, sumA m' hm'] at he
      have := hsinj _ (hq m hm) _ (h4 m) _ (hq m' hm') _ (h4 m') he
      rw [hdiv m, hdiv m', this.1, this.2]
  · intro v hv hvρ
    rcases memS' v hv with hv | ⟨m, hm, rfl⟩
    · rw [sumS v hv hvρ]; exact hp.avoid v hv hvρ
    · rw [sumA m hm]; exact hZ _ (hq m hm) _ (h4 m)

end Core

end SevenFifths
