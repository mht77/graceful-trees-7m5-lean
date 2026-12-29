import SFPlCov
import SFUnits

/-!
# `P_kpR`: the compact `K` glued after the `P` arms (`source-18b/zero/placements.tex`, compact
`K` test)

A placement of the piece with the `P` members at lengths `(W5, H5)` avoiding the single sum `H5`
at every `q`, and the compact unit of `K` (bases `(3, 3)`, one initial hole) translated by `H5`
on its own side and by `q + W5` on the other, give zero guards at `(W5 + 3, H5 + 4)`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- The single guard `H` at every `q`. -/
def CovRY (W H e t : ℕ) (tys : List (ℕ × ℕ)) (r : ℕ) : Prop :=
  ∀ q, ∃ (s : Sk) (G0 : List ℕ) (sl : ℕ), s.F G0 W H sl e ∧ s.Gd G0 sl q H ∧ ShOK s t tys r

/-- Light check of a list for `CovRY`: every `z ∈ [NN, H]` of the head is tolerated by a member. -/
def covY (L : List (Sk × List ℕ × ℕ)) (H : ℕ) : Bool :=
  match L with
  | [] => false
  | (s0, _, _) :: _ => decide (s0.NN ≤ H) &&
    (List.range' s0.NN (H + 1 - s0.NN)).all (fun z =>
      L.any fun x => decide (x.1.NN ≤ s0.NN) && x.1.genB x.2.1 x.2.2 z)

theorem covRY_of_list {W H e t r : ℕ} {tys : List (ℕ × ℕ)} {L : List (Sk × List ℕ × ℕ)}
    (hL : ∀ x ∈ L, x.1.F x.2.1 W H x.2.2 e ∧ ShOK x.1 t tys r) (hc : covY L H = true) :
    CovRY W H e t tys r := by
  match L, hL, hc with
  | [], _, hc => simp [covY] at hc
  | (s0, G00, sl0) :: L', hL, hc =>
    simp only [covY, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
      List.mem_range'_1] at hc
    obtain ⟨hNH, hhi⟩ := hc
    intro q
    have h0 := hL _ List.mem_cons_self
    by_cases hq : H < s0.NN + q
    · exact ⟨s0, G00, sl0, h0.1, s0.gd_hi h0.1 hNH (Or.inl hq), h0.2⟩
    · obtain ⟨x, hx, hN, hg⟩ := hhi (H - q) ⟨by omega, by omega⟩
      refine ⟨x.1, x.2.1, x.2.2, (hL x hx).1, x.1.gd_hi (hL x hx).1 (by omega) ?_, (hL x hx).2⟩
      rcases x.1.gen_of hg with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem kp_glue (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {k : V} {W : Finset V}
    (hW : W ⊆ memb T u) (hk : k ∈ memb T u) (hkW : k ∉ W) (hK : isK T k) {W5 H5 : ℕ}
    (hW5 : 1 ≤ W5)
    (hbase : ∀ q, ∃ pos, FitQ T.par col (piece T u W) u q {H5} W5 H5 pos) :
    Zero T.par col (piece T u (insert k W)) u (W5 + 3) (H5 + 4) := by
  intro q Z hZ
  subst hZ
  show ∃ pos, FitQ T.par col (piece T u (insert k W)) u q ∅ (W5 + 3) (H5 + 4) pos
  obtain ⟨hp0, hp1, hpx, hcx, hdisj⟩ := memb_data T col hcol hW hk hkW
  obtain ⟨p0, h0⟩ := hbase q
  obtain ⟨p1, h1⟩ := unit_c_proof T col hcol k .K (by decide) hK 1 ∅ (le_refl 1)
  simp only [card_empty, add_zero] at h1
  rw [piece_insert]
  refine glue_tr hp0 hp1 hpx hcx hdisj h0 h1 H5 (q + W5) (by omega)
    (by show q + W5 + 3 ≤ q + (W5 + 3); omega) (by omega) (by omega) (by omega)
    (by show H5 + 1 + 3 ≤ H5 + 4; omega)
    (fun v hv hc => ?_) (fun v hv hc => ?_) (fun v hv hvu => ?_) (by simp) (by simp) (by simp)
  · have := h0.lt2 v hv hc; omega
  · by_cases hvu : v = u
    · rw [hvu, h0.root]; omega
    · have := h0.mid v hv hc hvu; omega
  · have := h0.sum_le col hp0 (by omega) hv hvu
    refine ⟨by omega, fun e => h0.avoid v hv hvu (by rw [e]; simp)⟩

/-- `K P^r` from coverage of the single guard `H5` for the `P` members. -/
theorem kp_of_cov (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {k : V}
    (hk : k ∈ memb T u) (hK : isK T k) (hP : ∀ x ∈ memb T u, x ≠ k → isP T x) {W5 H5 e t : ℕ}
    {tys : List (ℕ × ℕ)} (hW5 : 1 ≤ W5) (h : CovRY W5 H5 e t tys #((memb T u).erase k))
    (htl : tLv T u = t) (hty : (pars T u).val.map (tyT T) = (tys : Multiset (ℕ × ℕ)))
    (hD : #(fLv T u) = #(cents T u) + e) :
    Zero T.par col (piece T u (memb T u)) u (W5 + 3) (H5 + 4) := by
  have hm : memb T u = insert k ((memb T u).erase k) := (insert_erase hk).symm
  rw [hm]
  refine kp_glue T col hcol u (erase_subset _ _) hk (notMem_erase _ _) hK hW5 fun q => ?_
  obtain ⟨s, G0, sl, hF, hG, a, b, c, d⟩ := h q
  exact armFit T col hcol u (erase_subset _ _)
    (fun x hx => hP x (mem_of_mem_erase hx) (ne_of_mem_erase hx)) s hF a b (by rw [htl, c])
    (by rw [hty, Sk.tys_eq, d]) hD q {H5} (by simp)
    (fun z hz => by rw [mem_singleton] at hz; rw [hz]; exact hG)

end Tree

end SevenFifths
