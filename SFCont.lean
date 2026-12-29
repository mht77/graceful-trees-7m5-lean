import SFStage
import SFJoin
import SFBridge

/-!
# Continuations from slots

`cont_of_slot`: a short-tree placement leaving a slot (`Slot`, `SFTup.lean`) gives the
continuation charge `Cont` (`source/deeper/proof.tex` l.600–613, `source/arc/proof.tex`
l.545–554, `source-18b/zerop/profiles.tex` Lemma 1, paragraph "Joining").
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- A length function of slope `c ≥ 1` (star only for `c ≥ 2`) absorbs `i` guards spent before it. -/
theorem len_join {a B c : ℕ} {s : Bool} (hc : 1 ≤ c) (hs : s = true → 2 ≤ c) {i k : ℕ}
    (hi : i ≤ k) : a + i + Sl.len B c s (k - i) ≤ Sl.len (a + B) c s k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = i + j := ⟨k - i, by omega⟩
  rw [Nat.add_sub_cancel_left]
  unfold Sl.len
  rw [Nat.mul_add]
  have h1 : i ≤ c * i := Nat.le_mul_of_pos_left i hc
  have h2 : j ≤ c * j := Nat.le_mul_of_pos_left j hc
  have h3 : s = true → 2 * i ≤ c * i := fun h => Nat.mul_le_mul_right i (hs h)
  generalize c * i = ci at *
  generalize c * j = cj at *
  cases s
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]; omega
  · have := h3 rfl
    simp only [Bool.true_and, decide_eq_true_eq]
    split_ifs <;> omega

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V) (col : V → Bool)

theorem piece_empty (u : V) : piece T u ∅ = shortT T u := by simp [piece]

/-- **Continuation from a slot**: the member is placed at `y` with `λ` initial holes on its own
side and at `W` on the other side; the guards from `W + y` on are translated down by `W + y`. -/
theorem cont_of_slot' (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {a b : ℕ}
    {forced : Bool} (h : Slot T.par col (shortT T u) u a b forced) :
    Cont T col u (fun _ => True) forced a b := by
  intro x hx _ σ A1 B1 hσ hp q Z _
  obtain ⟨hP0, hP1, hpx, hcx, hd⟩ := memb_data T col hcol (empty_subset _) hx (Finset.notMem_empty x)
  obtain ⟨p0, y, W, lam, hW, h0, hsec, hlt, hyZ, hWa, hyb, hf⟩ := h q Z
  rw [← piece_empty] at h0 hsec hlt
  set i := #(Z.filter (· < W + y)) with hi
  set Z1 := (Z.filter fun z => ¬ z < W + y).image (· - (W + y)) with hZ1
  have hc1 : #Z1 = #Z - i := by
    rw [hZ1, card_image_of_injOn]
    · have := card_filter_add_card_filter_not (s := Z) (fun z => z < W + y)
      omega
    · intro z1 hz1 z2 hz2 he
      simp only [coe_filter, Set.mem_ofPred_eq] at hz1 hz2
      simp only at he
      omega
  have hik : i ≤ #Z := card_filter_le _ _
  obtain ⟨p1, h1⟩ := hp lam Z1 (fun hfo => hf hfo)
  obtain ⟨v, hv, hvx, hvc⟩ := exists_gch T col hcol ((mem_memb T).1 hx).2
  have hX2 := h1.two_le hv hvc hvx
  obtain ⟨hc1σ, hd1σ, hscσ, hsdσ, -⟩ := hσ
  have eX : W + σ.lenY B1 #Z1 ≤ q + σ.swap.lenX (a + B1) #Z := by
    rw [Sl.swap_lenX, hc1]
    have := len_join (a := a) (B := B1) hd1σ (fun h => (hsdσ h).2) hik
    unfold Sl.lenY; omega
  have eY : y + lam + σ.lenX A1 #Z1 ≤ σ.swap.lenY (b + A1) #Z := by
    rw [Sl.swap_lenY, hc1]
    have := len_join (a := b) (B := A1) hc1σ (fun h => (hscσ h).2) hik
    unfold Sl.lenX; omega
  rw [show ({x} : Finset V) = insert x ∅ from rfl, piece_insert]
  refine glue_tr hP0 hP1 hpx hcx hd h0 h1 y W hW eX (by omega) (by omega) (by omega) eY
    (fun w hw hc => ⟨hsec w hw hc, h0.lt2 w hw hc⟩) (fun w hw hc => ?_)
    (fun w hw hwu => ⟨by have := hlt w hw hwu; omega,
      fun e => h0.avoid w hw hwu (by rw [e]; exact mem_insert_self _ _)⟩)
    (fun z hz _ => mem_insert_of_mem hz) hyZ (fun z hz hz' => ?_)
  · by_cases hwu : w = u
    · rw [hwu, h0.root]; omega
    · have := h0.mid w hw hc hwu; omega
  · rw [hZ1, mem_image]
    exact ⟨z, mem_filter.2 ⟨hz, by omega⟩, by omega⟩

/-- Under `JType` the short tree is the root and its leaf children. -/
theorem shortT_J {u : V} (hJ : JType T u) :
    shortT T u = insert u ((T.ch u).filter fun c => T.ch c = ∅) := by
  ext v
  rw [mem_shortT, mem_insert, mem_filter]
  refine or_congr_right ⟨fun ⟨c, hc, h3, hv⟩ => ?_, fun ⟨hc, hl⟩ => ?_⟩
  · rw [RTree.desc_leaf (hJ c hc h3), mem_singleton] at hv
    subst hv; exact ⟨hc, hJ v hc h3⟩
  · exact ⟨v, hc, fun h => ch_ne_of_ht3 T h hl, RTree.self_mem_desc v⟩

/-- **The bare slot** (`source/zero/scores.tex` l.209–211): with only leaf children outside `J`,
the leaves take the first `t` permitted second positions and the slot is the next one. -/
theorem slot_J (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {u : V} (hJ : JType T u) :
    Slot T.par col (shortT T u) u 1 (tLv T u) false := by
  classical
  intro q Z
  set Lv := (T.ch u).filter fun c => T.ch c = ∅ with hLv
  have ht : #Lv = tLv T u := by rw [hLv, tLv]
  have hS := shortT_J T hJ
  have hLch : ∀ v ∈ Lv, T.par v = u ∧ v ≠ T.root := fun v hv =>
    ⟨((RTree.mem_ch).1 (mem_filter.1 hv).1).2, ((RTree.mem_ch).1 (mem_filter.1 hv).1).1⟩
  have hLc : ∀ v ∈ Lv, col v ≠ col u := fun v hv => by
    have := hcol v (hLch v hv).2; rw [(hLch v hv).1] at this; exact Ne.symm this
  have huL : u ∉ Lv := fun h => RTree.par_ne_self (hLch u h).2 (hLch u h).1
  set f := Stage.grd Z 0 (fun _ => 0) with hf
  let idx : V → ℕ := fun v => if h : v ∈ Lv then (Lv.equivFin ⟨v, h⟩ : ℕ) else 0
  have hidx : ∀ v ∈ Lv, idx v < tLv T u := fun v hv => by
    simp only [idx, dif_pos hv]; rw [← ht]; exact (Lv.equivFin ⟨v, hv⟩).isLt
  have hinj : ∀ v ∈ Lv, ∀ w ∈ Lv, idx v = idx w → v = w := fun v hv w hw h => by
    simp only [idx, dif_pos hv, dif_pos hw] at h
    have := Lv.equivFin.injective (Fin.ext h)
    simpa using this
  set y := f (tLv T u) with hy
  let pos : V → ℕ := fun v => if v ∈ Lv then f (idx v) else 0
  have hpL : ∀ v ∈ Lv, pos v = f (idx v) := fun v hv => by simp only [pos, if_pos hv]
  have hpu : pos u = 0 := by simp only [pos, if_neg huL]
  have hmem : ∀ v ∈ shortT T u, v ≠ u → v ∈ Lv := fun v hv hvu => by
    rw [hS, mem_insert] at hv; exact hv.resolve_left hvu
  have hlt : ∀ v ∈ Lv, pos v < y := fun v hv => by
    rw [hpL v hv, hy]; exact Stage.grd_mono Z 0 _ (hidx v hv)
  have hsum : ∀ v ∈ Lv, pos v + pos (T.par v) = pos v := fun v hv => by
    rw [(hLch v hv).1, hpu, Nat.add_zero]
  have hcnt : y ≤ 0 + tLv T u + #(Z.filter fun z => 0 ≤ z ∧ z < y) := Stage.grd0_cnt Z 0 (tLv T u)
  have hsub : #(Z.filter fun z => 0 ≤ z ∧ z < y) ≤ #(Z.filter (· < q + 1 + y)) :=
    card_le_card fun z hz => by simp only [mem_filter] at hz ⊢; exact ⟨hz.1, by omega⟩
  refine ⟨pos, y, q + 1, 0, le_rfl, ⟨hpu, fun v hv w hw hc hp => ?_, fun v hv hc hvu => ?_,
    fun v hv hc => ?_, fun v hv w hw hvu hwu hp => ?_, fun v hv hvu => ?_⟩, fun v hv hc => ?_,
    fun v hv hvu => ?_, by simpa using Stage.grd_avoid Z 0 (fun _ => 0) (tLv T u), by omega, by simp only [Nat.add_zero]; omega,
    fun h => absurd h (by simp)⟩
  · by_cases hvu : v = u <;> by_cases hwu : w = u
    · rw [hvu, hwu]
    · exact absurd (hvu ▸ hc) (Ne.symm (hLc w (hmem w hw hwu)))
    · exact absurd (hwu ▸ hc) (hLc v (hmem v hv hvu))
    · have hv' := hmem v hv hvu; have hw' := hmem w hw hwu
      rw [hpL v hv', hpL w hw'] at hp
      exact hinj v hv' w hw' ((Stage.grd_mono Z 0 _).injective hp)
  · exact absurd hc (hLc v (hmem v hv hvu))
  · by_cases hvu : v = u
    · exact absurd (hvu ▸ rfl) hc
    · have := hlt v (hmem v hv hvu); omega
  · have hv' := hmem v hv hvu; have hw' := hmem w hw hwu
    rw [hsum v hv', hsum w hw', hpL v hv', hpL w hw'] at hp
    exact hinj v hv' w hw' ((Stage.grd_mono Z 0 _).injective hp)
  · have hv' := hmem v hv hvu
    rw [hsum v hv', hpL v hv', mem_insert, not_or]
    refine ⟨fun h => ?_, by simpa using Stage.grd_avoid Z 0 (fun _ => 0) (idx v)⟩
    have := hlt v hv'; rw [hpL v hv'] at this; omega
  · by_cases hvu : v = u
    · exact absurd (hvu ▸ rfl) hc
    · exact (hlt v (hmem v hv hvu)).ne
  · have hv' := hmem v hv hvu
    rw [hsum v hv']; have := hlt v hv'; omega

end Tree

end SevenFifths
