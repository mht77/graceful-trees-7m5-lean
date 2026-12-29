import SFJoin
import SFAuto

/-!
# Prices of lists of nonunits (`source/cut/proof.tex` Lemma `prices` l.111–196,
`source/zero/proof.tex` Lemma `calc` l.170–206 and l.256–268, `source/arc/proof.tex` §1–2)

The joins: arc Lemma 2 for general monotone data (`join_gen`, generalising `join_unit`) and the
ordinary available join (`join_av`, arc l.237–263), both with the path-first substitute of
`source/fifth/proof.tex` l.1296–1303 for the prefix request `q = 0, Z = {2}`. Then the slope
model (prefix slopes are coordinatewise maxima, a star survives on a strict record), the ordering
of a list (rank groups, majority orientation first, an explicit last member), and the two
interfaces `cont_nonunits`, `chain_nonunits` of `SFInd.lean`.
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SevenFifths

namespace Prices

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Arc Lemma 2 for monotone data -/

section GenJoin

variable {par : V → V} {col : V → Bool}

/-- The prefix request of a join at `i ≥ 1` exclusions: a placement at lengths
`(Xf i, allow H Z' (Yf i))`, or at `q = 0, Z' = {2}` the path-first substitute (lengths
`(Xf 1, Yf 1 + 1)` at guard `{1}`, second position `1` unused, sums below `Xf 1 + 1`). -/
def Req (S0 : Finset V) (ρ : V) (H : ℕ → ℕ) (Xf Yf : ℕ → ℕ) (q : ℕ) (Z' : Finset ℕ) : Prop :=
  (∃ p, FitQ par col S0 ρ q Z' (Xf #Z') (allow H Z' (Yf #Z')) p) ∨
    (q = 0 ∧ Z' = {2} ∧ 2 ≤ Yf 1 ∧ 3 ≤ Yf 2 ∧ ∃ p, FitQ par col S0 ρ 0 {1} (Xf 1) (Yf 1 + 1) p ∧
      (∀ v ∈ S0, col v ≠ col ρ → p v ≠ 1) ∧ ∀ v ∈ S0, v ≠ ρ → p v + p (par v) < Xf 1 + 1)

/-- The path substitute: the member's root at `1` with one initial hole, its other side from
`Xf 1` (`source/fifth/proof.tex` l.1296–1303). -/
theorem join_sub {S0 S1 : Finset V} {ρ x : V} (hp0 : IsPiece par col S0 ρ)
    (hp1 : IsPiece par col S1 x) (hpx : par x = ρ) (hcx : col x ≠ col ρ) (hdisj : Disjoint S0 S1)
    {Xf Yf : ℕ → ℕ} {Z : Finset ℕ} {Xo Yo A B : ℕ}
    (h1 : ∀ Z1 : Finset ℕ, #Z1 ≤ #Z → ∃ p, FitQ par col S1 x 1 Z1 A B p)
    (hY1 : 2 ≤ Yf 1) (hY2 : Yf 1 ≤ 2) {p : V → ℕ} (h0 : FitQ par col S0 ρ 0 {1} (Xf 1) (Yf 1 + 1) p)
    (hsec : ∀ v ∈ S0, col v ≠ col ρ → p v ≠ 1) (hsum : ∀ v ∈ S0, v ≠ ρ → p v + p (par v) < Xf 1 + 1)
    (hX1 : 1 ≤ Xf 1) (hZ : ∀ z ∈ Z, Xf 1 + 2 ≤ z) (hXo : Xf 1 + B ≤ Xo) (hYo : Yf 1 + A ≤ Yo)
    (hA : 2 ≤ A) :
    ∃ pos, FitQ par col (S0 ∪ S1) ρ 0 Z Xo Yo pos := by
  set Z1s := (Z.filter (1 + Xf 1 ≤ ·)).image (· - (1 + Xf 1)) with hZ1s
  obtain ⟨p1, hq1⟩ := h1 Z1s (card_image_le.trans (card_filter_le _ _))
  refine glue_tr hp0 hp1 hpx hcx hdisj h0 hq1 1 (Xf 1) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (fun v hv hc => ⟨hsec v hv hc, ?_⟩)
    (fun v hv hc => ?_) (fun v hv hvρ => ⟨by have := hsum v hv hvρ; omega, ?_⟩)
    (fun z hz hz' => ?_) (fun hz => by have := hZ 1 hz; omega) (fun z hz hz' => ?_)
  · have := h0.lt2 v hv hc; omega
  · by_cases hvρ : v = ρ
    · rw [hvρ, h0.root]; omega
    · have := h0.mid v hv hc hvρ; omega
  · intro e; exact h0.avoid v hv hvρ (by rw [e]; exact mem_singleton_self 1)
  · have := hZ z hz; omega
  · exact mem_image.2 ⟨z, mem_filter.2 ⟨hz, hz'⟩, rfl⟩

/-- **Arc Lemma 2 for monotone data**, one `(q, Z)` (`source/arc/proof.tex` l.77–164; the
reflected case with the marker `Lout - 1`, as in `join_unit`). -/
theorem join_gen {S0 S1 : Finset V} {ρ x : V} (hp0 : IsPiece par col S0 ρ)
    (hp1 : IsPiece par col S1 x) (hpx : par x = ρ) (hcx : col x ≠ col ρ) (hdisj : Disjoint S0 S1)
    {H : ℕ → ℕ} (hHm : Monotone H) (hHc : ∀ u b, u ≤ b → b - u < H b - H u + 2)
    {Xf Yf Af Bf Uf Vf : ℕ → ℕ} (hXm : Monotone Xf) (hYm : Monotone Yf) (hX1 : 1 ≤ Xf 1)
    (hA : ∀ j, 2 ≤ Af j)
    (hU : ∀ k i, 1 ≤ i → i ≤ k + 1 → Xf i + Bf (k + 1 - i) ≤ Uf k)
    (hV : ∀ k i, 1 ≤ i → i ≤ k + 1 → Yf i + Af (k + 1 - i) ≤ Vf k)
    (h1 : Prof par col S1 x Af Bf) (q : ℕ) (Z : Finset ℕ)
    (hpre : ∀ Z' : Finset ℕ, 1 ≤ #Z' → Req (par := par) (col := col) S0 ρ H Xf Yf q Z') :
    ∃ pos, FitQ par col (S0 ∪ S1) ρ q Z (Uf #Z) (allow H Z (Vf #Z)) pos := by
  set k := #Z with hk
  set Lout := allow H Z (Vf k) with hLout
  set b := #(Z.filter (· < Lout)) with hb
  have hLe : Lout = Vf k + H b := allow_eq hHm Z _
  set T : ℕ → ℕ := fun t => allow H Z (Yf t) with hT
  set yy : ℕ → ℕ := fun t => nf Z (T t) with hyy
  have hTm : Monotone T := fun t t' h => allow_mono_y H Z (hYm h)
  have hyym : Monotone yy := fun t t' h => nf_mono Z (hTm h)
  have hXge : ∀ t, 1 ≤ t → 1 ≤ Xf t := fun t ht => hX1.trans (hXm ht)
  set F : ℕ → ℕ := fun t => 1 + #(Z.filter (· < q + Xf t + yy t)) with hF
  have hFm : Monotone F := fun t t' h => by
    have := hyym h
    have := hXm h
    exact Nat.add_le_add_left (card_le_card (monotone_filter_right _ fun z _ hz => by omega)) 1
  have hFk : F (k + 1) ≤ k + 1 := by
    have := card_filter_le Z (· < q + Xf (k + 1) + yy (k + 1)); simp only [hF]; omega
  obtain ⟨i0, hi0k, hi0⟩ := exists_fixed hFm hFk
  have hex : ∃ i, F i = i := ⟨i0, hi0⟩
  set i := Nat.find hex with hidef
  have hi : F i = i := Nat.find_spec hex
  have hmin : ∀ t, F t = t → i ≤ t := fun t ht => Nat.find_min' hex ht
  have hik : i ≤ k + 1 := (hmin i0 hi0).trans hi0k
  have hi1 : 1 ≤ i := by rw [← hi]; simp only [hF]; omega
  have hcnt : #(Z.filter (· < q + Xf i + yy i)) = i - 1 := by
    have := hi; simp only [hF] at this; omega
  have hTle : ∀ t, 1 ≤ t → t ≤ k + 1 → T t + Af (k + 1 - t) ≤ Lout ∧
      #(Z.filter (· < T t)) ≤ b := by
    intro t ht1 ht
    have hVt := hV k t ht1 ht
    have h1' : T t ≤ Lout := allow_mono_y H Z (by omega)
    have hu : #(Z.filter (· < T t)) ≤ b :=
      card_le_card (monotone_filter_right _ fun z _ hz => by omega)
    have e : T t = Yf t + H #(Z.filter (· < T t)) := allow_eq hHm Z (Yf t)
    have := hHm hu
    refine ⟨?_, hu⟩
    omega
  have hUi : ∀ t, 1 ≤ t → t ≤ k + 1 → Xf t + Bf (k + 1 - t) ≤ Uf k := fun t h1 h2 => hU k t h1 h2
  by_cases hcase : yy i + Af (k + 1 - i) ≤ Lout
  · -- the direct join
    have hyZ : yy i ∉ Z := nf_notMem Z (T i)
    have hTy : T i ≤ yy i := le_nf Z (T i)
    set Z' := insert (yy i) (Z.filter (· < q + Xf i + yy i)) with hZ'
    have hZ'c : #Z' = i := by
      rw [hZ', card_insert_of_notMem (by simp [hyZ]), hcnt]; omega
    set Z1 := (Z.filter (yy i + (q + Xf i) ≤ ·)).image (· - (yy i + (q + Xf i))) with hZ1
    have hZ1c : #Z1 ≤ k + 1 - i := by
      have h3 := card_lt_add_ge Z (yy i + (q + Xf i))
      have h2 : Z.filter (· < yy i + (q + Xf i)) = Z.filter (· < q + Xf i + yy i) :=
        filter_congr fun z _ => ⟨fun h => by omega, fun h => by omega⟩
      rw [h2, hcnt] at h3
      have : #Z1 ≤ #(Z.filter (yy i + (q + Xf i) ≤ ·)) := card_image_le
      omega
    obtain ⟨p1, hq1⟩ := h1.pad 0 Z1 hZ1c
    have hXi := hXge i hi1
    have hUii := hUi i hi1 hik
    have hAj := hA (k + 1 - i)
    rcases hpre Z' (by omega) with ⟨p0, h0⟩ | ⟨hq0, hZ2, hY1, -, p0, h0, hsec, hsum⟩
    · rw [hZ'c] at h0
      have hA' : allow H Z' (Yf i) ≤ T i := by
        refine Nat.find_min' _ ?_
        have hs : Yf i + H #(Z.filter (· < T i)) ≤ T i := allow_spec H Z (Yf i)
        have : #(Z'.filter (· < T i)) ≤ #(Z.filter (· < T i)) := by
          refine card_le_card fun z hz => ?_
          obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
          rcases mem_insert.1 hz1 with rfl | hz1
          · omega
          · exact mem_filter.2 ⟨(mem_filter.1 hz1).1, hz2⟩
        have := hHm this
        omega
      refine glue_tr hp0 hp1 hpx hcx hdisj h0 hq1 (yy i) (q + Xf i) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (fun v hv hc => ?_) (fun v hv hc => ?_)
        (fun v hv hvρ => ⟨?_, ?_⟩) (fun z hz hz' => ?_) hyZ (fun z hz hz' => ?_)
      · have := h0.lt2 v hv hc; omega
      · by_cases hvρ : v = ρ
        · rw [hvρ, h0.root]; omega
        · have := h0.mid v hv hc hvρ; omega
      · have := h0.sum_le col hp0 (by omega) hv hvρ; omega
      · intro e; exact h0.avoid v hv hvρ (by rw [e, hZ']; exact mem_insert_self _ _)
      · rw [hZ']; exact mem_insert_of_mem (mem_filter.2 ⟨hz, by omega⟩)
      · exact mem_image.2 ⟨z, mem_filter.2 ⟨hz, hz'⟩, rfl⟩
    · -- the path substitute
      subst hq0
      have hy2 : yy i = 2 := by
        have : yy i ∈ Z' := mem_insert_self _ _
        rw [hZ2] at this; exact mem_singleton.1 this
      have hF0 : ∀ z ∈ Z, ¬ z < 0 + Xf i + yy i := by
        intro z hz hlt
        have : z ∈ Z' := mem_insert_of_mem (mem_filter.2 ⟨hz, hlt⟩)
        rw [hZ2, mem_singleton] at this
        exact hyZ (hy2 ▸ this ▸ hz)
      have hi' : i = 1 := by
        have : Z.filter (· < 0 + Xf i + yy i) = ∅ :=
          filter_eq_empty_iff.2 fun z hz => hF0 z hz
        rw [this, card_empty] at hcnt; omega
      rw [hi'] at hTy hy2 hF0
      have hT1 : Yf 1 ≤ T 1 := le_allow H Z (Yf 1)
      have hLo : Vf k ≤ Lout := le_allow H Z _
      have hV1 := hV k 1 le_rfl (by omega)
      have hU1 := hUi 1 le_rfl (by omega)
      simp only [Nat.add_sub_cancel] at hV1 hU1
      exact join_sub hp0 hp1 hpx hcx hdisj (A := Af k) (B := Bf k)
        (fun Z1 hZ1 => h1.pad 1 Z1 (k := k) hZ1) hY1 (by omega) h0 hsec hsum hX1
        (fun z hz => by have := hF0 z hz; rw [hy2] at this; omega) (by omega) (by omega) (hA k)
  · -- the reflected join
    push Not at hcase
    have hyZ : yy i ∉ Z := nf_notMem Z (T i)
    obtain ⟨hTi, hui⟩ := hTle i hi1 hik
    have eTi : T i = Yf i + H #(Z.filter (· < T i)) := allow_eq hHm Z (Yf i)
    have hHu := hHm hui
    have hLo : Vf k ≤ Lout := le_allow H Z _
    have hVi := hV k i hi1 hik
    have hAj := hA (k + 1 - i)
    -- the high marker `Lout - 1` is free (condition (1) of arc Lemma 2 with `m = 2`)
    have hL1 : Lout - 1 ∉ Z := by
      intro hz
      set d := H b - H #(Z.filter (· < T i)) with hd
      have hrun : ∀ s, T i ≤ s → s ≤ T i + d → s ∈ Z := fun s h1 h2 =>
        nf_min Z h1 (by simp only [hyy] at hcase ⊢; omega)
      set F2 := (Z.filter (· < Lout)).filter (T i ≤ ·) with hF2
      have hF2c : #F2 = b - #(Z.filter (· < T i)) := by
        have h4 : (Z.filter (· < Lout)).filter (· < T i) = Z.filter (· < T i) := by
          rw [filter_filter]
          exact filter_congr fun z _ => ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
        have h3 : #(Z.filter (· < T i)) + #F2 = b := by
          have := card_lt_add_ge (Z.filter (· < Lout)) (T i)
          rw [h4] at this; exact this
        omega
      have hsub : insert (Lout - 1) (Ico (T i) (T i + d + 1)) ⊆ F2 := by
        intro s hs
        rcases mem_insert.1 hs with rfl | hs
        · exact mem_filter.2 ⟨mem_filter.2 ⟨hz, by omega⟩, by omega⟩
        · obtain ⟨h1, h2⟩ := mem_Ico.1 hs
          exact mem_filter.2 ⟨mem_filter.2 ⟨hrun s h1 (by omega), by omega⟩, h1⟩
      have hc := card_le_card hsub
      rw [card_insert_of_notMem (by simp only [mem_Ico]; omega), Nat.card_Ico] at hc
      have := hHc _ _ hui
      omega
    set y := Lout - 1 with hydef
    set G : ℕ → ℕ := fun t => #((insert y Z).filter (· < q + Xf t + T t)) with hG
    have hGm : Monotone G := fun t t' h => by
      have := hTm h
      have := hXm h
      exact card_le_card (monotone_filter_right _ fun z _ hz => by omega)
    have hcard_ins : #(insert y Z) = k + 1 := card_insert_of_notMem hL1
    have hGi : G i ≤ i := by
      have : (insert y Z).filter (· < q + Xf i + T i) ⊆
          insert y (Z.filter (· < q + Xf i + yy i)) := by
        intro z hz
        obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
        rcases mem_insert.1 hz1 with rfl | hz1
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_filter.2 ⟨hz1, by have := le_nf Z (T i); omega⟩)
      have := (card_le_card this).trans (card_insert_le _ _)
      simp only [hG]; omega
    have hG1 : 1 ≤ G 1 := by
      by_contra hG0
      have hem : ∀ z ∈ Z, ¬ z < q + Xf 1 + T 1 := fun z hz hlt => by
        have : z ∈ (insert y Z).filter (· < q + Xf 1 + T 1) :=
          mem_filter.2 ⟨mem_insert_of_mem hz, hlt⟩
        have := card_pos.2 ⟨z, this⟩
        simp only [hG] at hG0; omega
      have hT1 : T 1 ∉ Z := fun h => hem _ h (by omega)
      have hy1 : yy 1 = T 1 := nf_self Z hT1
      have hF1 : F 1 = 1 := by
        have : Z.filter (· < q + Xf 1 + yy 1) = ∅ :=
          filter_eq_empty_iff.2 fun z hz => by rw [hy1]; exact hem z hz
        simp only [hF, this, card_empty]
      have hi1' : i = 1 := le_antisymm (hmin 1 hF1) hi1
      have := (hTle 1 le_rfl (by omega)).1
      rw [hi1', hy1] at hcase
      omega
    obtain ⟨t0, ht01, ht0i, hGt0⟩ := fixpt_between hGm hi1 hG1 hGi
    set i' := Nat.findGreatest (fun t => 1 ≤ t ∧ G t = t) i with hi'def
    have hi'P : 1 ≤ i' ∧ G i' = i' :=
      Nat.findGreatest_spec (P := fun t => 1 ≤ t ∧ G t = t) ht0i ⟨ht01, hGt0⟩
    have hi'i : i' ≤ i := Nat.findGreatest_le i
    have hgreat : ∀ t, t ≤ i → 1 ≤ t → G t = t → t ≤ i' := fun t h1 h2 h3 =>
      Nat.le_findGreatest h1 ⟨h2, h3⟩
    obtain ⟨hTi', hui'⟩ := hTle i' hi'P.1 (by omega)
    have hT'ge : Yf i' ≤ T i' := le_allow H Z (Yf i')
    have hXi' := hXge i' hi'P.1
    have hUi' := hUi i' hi'P.1 (by omega)
    have hAj' := hA (k + 1 - i')
    set P := q + Xf i' + T i' with hP
    set Z'' := (insert y Z).filter (· < P) with hZ''
    have hZ''c : #Z'' = i' := hi'P.2
    have hyT : T i' + 1 ≤ y := by omega
    rcases hpre Z'' (by omega) with ⟨p0, h0⟩ | ⟨hq0, hZ2, hY1, hY2, -⟩
    · rw [hZ''c] at h0
      have hA' : allow H Z'' (Yf i') ≤ T i' := by
        refine Nat.find_min' _ ?_
        have hs : Yf i' + H #(Z.filter (· < T i')) ≤ T i' := allow_spec H Z (Yf i')
        have : #(Z''.filter (· < T i')) ≤ #(Z.filter (· < T i')) := by
          refine card_le_card fun z hz => ?_
          obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
          rcases mem_insert.1 (mem_filter.1 hz1).1 with rfl | hz3
          · omega
          · exact mem_filter.2 ⟨hz3, hz2⟩
        have := hHm this
        omega
      set c := q + Xf i' + Bf (k + 1 - i') - 1 with hc
      set Z1 := ((insert y Z).filter (fun z => P ≤ z ∧ z ≤ y + c)).image (fun z => y + c - z)
        with hZ1
      have hZ1c : #Z1 ≤ k + 1 - i' := by
        have h3 := card_lt_add_ge (insert y Z) P
        have h4 : #Z1 ≤ #((insert y Z).filter (fun z => P ≤ z ∧ z ≤ y + c)) := card_image_le
        have h5 : #((insert y Z).filter (fun z => P ≤ z ∧ z ≤ y + c)) ≤
            #((insert y Z).filter (P ≤ ·)) :=
          card_le_card (monotone_filter_right _ fun z _ hz => hz.1)
        rw [← hZ'', hZ''c, hcard_ins] at h3
        omega
      obtain ⟨p1, hq1⟩ := h1.pad 0 Z1 hZ1c
      refine glue_rf hp0 hp1 hpx hcx hdisj h0 hq1 y c P (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (fun v hv hc => ?_)
        (fun v hv hc => ?_) (fun v hv hvρ => ⟨?_, ?_⟩) (by omega) (fun z hz hz' => ?_) hL1
        (fun z hz hz1 hz2 => ?_)
      · have := h0.lt2 v hv hc; omega
      · by_cases hvρ : v = ρ
        · rw [hvρ, h0.root]; omega
        · have := h0.mid v hv hc hvρ; omega
      · have := h0.sum_le col hp0 (by omega) hv hvρ; omega
      · intro e
        by_cases hyP : y < P
        · exact h0.avoid v hv hvρ (by rw [e]; exact mem_filter.2 ⟨mem_insert_self _ _, hyP⟩)
        · have := h0.sum_le col hp0 (by omega) hv hvρ; omega
      · exact mem_filter.2 ⟨mem_insert_of_mem hz, hz'⟩
      · exact mem_image.2 ⟨z, mem_filter.2 ⟨hz, hz1, hz2⟩, rfl⟩
    · -- the path substitute is never requested here (`source/fifth/proof.tex` l.1281–1294)
      exfalso
      rw [hq0] at hP
      have h2Z'' : (2 : ℕ) ∈ Z'' := by rw [hZ2]; exact mem_singleton_self 2
      have hi'1 : i' = 1 := by rw [← hZ''c, hZ2, card_singleton]
      obtain ⟨h2in, h2P⟩ := mem_filter.1 h2Z''
      have hV1 := hV k 1 le_rfl (by omega)
      have hA0 := hA (k + 1 - 1)
      have hy3 : 3 ≤ y := by omega
      have h2Z : (2 : ℕ) ∈ Z := by
        rcases mem_insert.1 h2in with h | h
        · omega
        · exact h
      have hT1ge : Yf 1 ≤ T 1 := le_allow H Z (Yf 1)
      have hX1' := hXge 1 le_rfl
      have hi2 : 2 ≤ i := by
        by_contra hlt
        have hi1' : i = 1 := by omega
        have : (2 : ℕ) ∈ Z.filter (· < q + Xf i + yy i) :=
          mem_filter.2 ⟨h2Z, by
            have e1 : T i ≤ yy i := le_nf Z (T i)
            have e2 : Yf i ≤ T i := le_allow H Z (Yf i)
            have e3 := hYm hi1
            have e4 := hXge i hi1
            omega⟩
        have := card_pos.2 ⟨2, this⟩
        omega
      have hG2 : G 2 ≤ 1 := by
        by_contra hG2
        obtain ⟨t, ht2, hti, hGt⟩ := fixpt_between hGm hi2 (by omega) hGi
        have := hgreat t hti (by omega) hGt
        omega
      have hT2 : Yf 2 ≤ T 2 := le_allow H Z (Yf 2)
      have hX2 := hXge 2 (by omega)
      have hT12 : T 1 ≤ T 2 := hTm (by omega)
      have hX12 : Xf 1 ≤ Xf 2 := hXm (by omega)
      have h2G : (2 : ℕ) ∈ (insert y Z).filter (· < q + Xf 2 + T 2) :=
        mem_filter.2 ⟨mem_insert_of_mem h2Z, by
          rw [hi'1] at hP
          omega⟩
      have hone : ∀ z ∈ (insert y Z).filter (· < q + Xf 2 + T 2), z = 2 := by
        intro z hz
        by_contra hz2
        have : ({2, z} : Finset ℕ) ⊆ (insert y Z).filter (· < q + Xf 2 + T 2) := by
          intro w hw
          rcases mem_insert.1 hw with rfl | hw
          · exact h2G
          · rw [mem_singleton.1 hw]; exact hz
        have := card_le_card this
        rw [card_pair (Ne.symm hz2)] at this
        simp only [hG] at hG2
        omega
      have hT2Z : T 2 ∉ Z := fun h =>
        absurd (hone _ (mem_filter.2 ⟨mem_insert_of_mem h, by omega⟩)) (by omega)
      have hy2 : yy 2 = T 2 := nf_self Z hT2Z
      have hF2 : F 2 = 2 := by
        have : Z.filter (· < q + Xf 2 + yy 2) = {2} := by
          ext z
          simp only [mem_filter, mem_singleton]
          constructor
          · rintro ⟨hz, hlt⟩
            exact hone z (mem_filter.2 ⟨mem_insert_of_mem hz, by rw [hy2] at hlt; exact hlt⟩)
          · rintro rfl; exact ⟨h2Z, by rw [hy2]; omega⟩
        simp only [hF, this, card_singleton]
      have hi2' : i = 2 := le_antisymm (hmin 2 hF2) hi2
      have := (hTle 2 (by omega) (by omega)).1
      rw [hi2', hy2] at hcase
      omega

/-- **The ordinary available join**, one `(q, Z)` (`source/arc/proof.tex` l.237–263): the member's
root at the permitted position with `Yf (i + 1)` permitted predecessors, the first cut at
`q + Xf (i + 1)`, `i` the number of guards below their sum; plain output lengths. -/
theorem join_av {S0 S1 : Finset V} {ρ x : V} (hp0 : IsPiece par col S0 ρ)
    (hp1 : IsPiece par col S1 x) (hpx : par x = ρ) (hcx : col x ≠ col ρ) (hdisj : Disjoint S0 S1)
    {H : ℕ → ℕ} (hHm : Monotone H) (hHle : ∀ b, H b ≤ b)
    {Xf Yf Af Bf Uf Vf : ℕ → ℕ} (hXm : Monotone Xf) (hYm : Monotone Yf) (hX1 : 1 ≤ Xf 1)
    (hA : ∀ j, 2 ≤ Af j)
    (hU : ∀ k i, i ≤ k → Xf (i + 1) + Bf (k - i) ≤ Uf k)
    (hV : ∀ k i, i ≤ k → Yf (i + 1) + i + Af (k - i) ≤ Vf k)
    (h1 : Prof par col S1 x Af Bf) (q : ℕ) (Z : Finset ℕ)
    (hpre : ∀ Z' : Finset ℕ, 1 ≤ #Z' → Req (par := par) (col := col) S0 ρ H Xf Yf q Z') :
    ∃ pos, FitQ par col (S0 ∪ S1) ρ q Z (Uf #Z) (Vf #Z) pos := by
  set k := #Z with hk
  set yf : ℕ → ℕ := fun i => pz Z (Yf (i + 1)) with hyf
  have hyfm : Monotone yf := fun a b hab => by
    have := hYm (show a + 1 ≤ b + 1 by omega)
    have := pz_gap Z this; simp only [hyf]; omega
  set φ : ℕ → ℕ := fun i => #(Z.filter (· < q + Xf (i + 1) + yf i)) with hφ
  have hφm : Monotone φ := fun a b hab => by
    have := hyfm hab
    have := hXm (show a + 1 ≤ b + 1 by omega)
    exact card_le_card (monotone_filter_right _ fun z _ hz => by omega)
  obtain ⟨i, hik, hi⟩ := exists_fixed hφm (k := k) (card_filter_le _ _)
  set w := q + Xf (i + 1) with hw
  set y := yf i with hy
  have hyZ : y ∉ Z := (pz_spec Z (Yf (i + 1))).1
  have hyeq : y = Yf (i + 1) + #(Z.filter (· < y)) := pz_eq Z (Yf (i + 1))
  have hcnt : #(Z.filter (· < w + y)) = i := hi
  have hu : #(Z.filter (· < y)) ≤ i := by
    rw [← hcnt]; exact card_le_card (monotone_filter_right _ fun z _ hz => by omega)
  have hXi : 1 ≤ Xf (i + 1) := hX1.trans (hXm (by omega))
  have hUi := hU k i hik
  have hVi := hV k i hik
  have hAi := hA (k - i)
  set Z' := insert y (Z.filter (· < w + y)) with hZ'
  have hZ'c : #Z' = i + 1 := by
    rw [hZ', card_insert_of_notMem (by simp [hyZ]), hcnt]
  set Z1 := (Z.filter (y + w ≤ ·)).image (· - (y + w)) with hZ1
  have hZ1c : #Z1 ≤ k - i := by
    have h3 := card_lt_add_ge Z (y + w)
    have h2 : Z.filter (· < y + w) = Z.filter (· < w + y) :=
      filter_congr fun z _ => ⟨fun h => by omega, fun h => by omega⟩
    rw [h2, hcnt] at h3
    have : #Z1 ≤ #(Z.filter (y + w ≤ ·)) := card_image_le
    omega
  obtain ⟨p1, hq1⟩ := h1.pad 0 Z1 hZ1c
  rcases hpre Z' (by omega) with ⟨p0, h0⟩ | ⟨hq0, hZ2, hY1, -, p0, h0, hsec, hsum⟩
  · rw [hZ'c] at h0
    have hA' : allow H Z' (Yf (i + 1)) ≤ y := by
      refine Nat.find_min' _ ?_
      have : #(Z'.filter (· < y)) ≤ #(Z.filter (· < y)) := by
        refine card_le_card fun z hz => ?_
        obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
        rcases mem_insert.1 hz1 with rfl | hz1
        · omega
        · exact mem_filter.2 ⟨(mem_filter.1 hz1).1, hz2⟩
      have := hHm this
      have := hHle #(Z.filter (· < y))
      omega
    refine glue_tr hp0 hp1 hpx hcx hdisj h0 hq1 y w (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (fun v hv hc => ?_) (fun v hv hc => ?_)
      (fun v hv hvρ => ⟨?_, ?_⟩) (fun z hz hz' => ?_) hyZ (fun z hz hz' => ?_)
    · have := h0.lt2 v hv hc; omega
    · by_cases hvρ : v = ρ
      · rw [hvρ, h0.root]; omega
      · have := h0.mid v hv hc hvρ; omega
    · have := h0.sum_le col hp0 (by omega) hv hvρ; omega
    · intro e; exact h0.avoid v hv hvρ (by rw [e, hZ']; exact mem_insert_self _ _)
    · rw [hZ']; exact mem_insert_of_mem (mem_filter.2 ⟨hz, by omega⟩)
    · exact mem_image.2 ⟨z, mem_filter.2 ⟨hz, hz'⟩, rfl⟩
  · -- the path substitute
    have hy2 : y = 2 := by
      have : y ∈ Z' := mem_insert_self _ _
      rw [hZ2] at this; exact mem_singleton.1 this
    have hF0 : ∀ z ∈ Z, ¬ z < w + y := by
      intro z hz hlt
      have : z ∈ Z' := mem_insert_of_mem (mem_filter.2 ⟨hz, hlt⟩)
      rw [hZ2, mem_singleton] at this
      exact hyZ (by rw [hy2, ← this]; exact hz)
    have hi0 : i = 0 := by
      have : Z.filter (· < w + y) = ∅ := filter_eq_empty_iff.2 fun z hz => hF0 z hz
      rw [this, card_empty] at hcnt; omega
    rw [hi0] at hyeq hw
    have hU0 := hU k 0 (by omega)
    have hV0 := hV k 0 (by omega)
    simp only [Nat.sub_zero, Nat.add_zero, zero_add] at hU0 hV0
    rw [hq0, zero_add] at hw
    have hY1le : Yf 1 ≤ 2 := by rw [zero_add] at hyeq; omega
    rw [hq0]
    exact join_sub hp0 hp1 hpx hcx hdisj (A := Af k) (B := Bf k)
      (fun Z1 hZ1 => h1.pad 1 Z1 (k := k) hZ1) hY1 hY1le h0 hsec hsum hX1
      (fun z hz => by have := hF0 z hz; rw [hw, zero_add] at this; omega) hU0 hV0 (hA k)

end GenJoin

/-! ## Linear data with stars -/

section Linear

/-- The coordinate formula of a join (`source/arc/proof.tex` l.170–223): an old slope `x` (used
from `i` exclusions on) against a member slope `d` with star `sd` on the remaining `j`. -/
theorem len_join (x d B : ℕ) (sd : Bool) (i j : ℕ) :
    x * i + Sl.len B d sd j ≤ Sl.len B (max x d) (sd && decide (x < d)) (i + j) := by
  generalize hm : max x d = m
  have h1 : x * i ≤ m * i := Nat.mul_le_mul_right i (hm ▸ le_max_left x d)
  have h2 : d * j ≤ m * j := Nat.mul_le_mul_right j (hm ▸ le_max_right x d)
  have h3 : x < d → 0 < i → x * i < m * i := fun h hi => by
    rw [← hm, max_eq_right h.le]; exact Nat.mul_lt_mul_of_pos_right h hi
  have h4 : x < d → m * j = d * j := fun h => by rw [← hm, max_eq_right h.le]
  have e : m * (i + j) = m * i + m * j := Nat.mul_add _ _ _
  unfold Sl.len
  rw [e]
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi; simp
    · have hi' : 0 < i + 0 := by omega
      cases sd <;> by_cases hxd : x < d <;> simp only [hxd, hi, hi', decide_true, decide_false,
        Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, Nat.mul_zero, Nat.add_zero, Nat.sub_zero, lt_irrefl, decide_false] <;>
        first | omega | (have := h3 hxd hi; omega)
  · have hij : 0 < i + j := by omega
    have hdj : 1 ≤ d * j ∨ d = 0 := by
      rcases Nat.eq_zero_or_pos d with h | h
      · exact Or.inr h
      · exact Or.inl (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
    cases sd <;> by_cases hxd : x < d <;> simp only [hxd, hj, hij, decide_true, decide_false,
        Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, Nat.sub_zero] <;>
      first | omega | (have := h4 hxd; omega)

theorem len_add (a b c : ℕ) (s : Bool) (hc : 1 ≤ c) (k : ℕ) :
    Sl.len (a + b) c s k = a + Sl.len b c s k := by
  simp only [Sl.len]
  split_ifs with h
  · have : 1 ≤ c * k := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by simp at h; omega))
    omega
  · omega

theorem len_pos (a c : ℕ) (s : Bool) (hc : 1 ≤ c) {k : ℕ} (hk : 1 ≤ k) :
    Sl.len a c s k + (if s then 1 else 0) = a + c * k := by
  have : 1 ≤ c * k := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hk' : 0 < k := by omega
  cases s
  · simp [Sl.len]
  · simp only [Sl.len, Bool.true_and, hk', decide_true, ↓reduceIte]; omega

theorem len_le_nostar (a c : ℕ) (s : Bool) (k : ℕ) : Sl.len a c s k ≤ Sl.len a c false k := by
  simp only [Sl.len, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega

theorem le_len (a c : ℕ) (s : Bool) (k : ℕ) (hc : 1 ≤ c) : a ≤ Sl.len a c s k := by
  simp only [Sl.len]
  split_ifs with h
  · have : 1 ≤ c * k := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by simp at h; omega))
    omega
  · omega

theorem len_mono_star {a c : ℕ} {s s' : Bool} (h : s' = true → s = true) (k : ℕ) :
    Sl.len a c s k ≤ Sl.len a c s' k := by
  cases s' with
  | false => exact len_le_nostar a c s k
  | true => rw [h rfl]

end Linear

/-! ## Joins of linear data -/

section LinJoin

variable {par : V → V} {col : V → Bool}

/-- A raw linear prefix at positive guard count: lengths `(P + x k, allow H Z (Q + y k))`. -/
def LinPre (S : Finset V) (ρ : V) (H : ℕ → ℕ) (P Q x y : ℕ) : Prop :=
  ∀ q (Z : Finset ℕ), 1 ≤ #Z → ∃ p, FitQ par col S ρ q Z (P + x * #Z) (allow H Z (Q + y * #Z)) p

/-- The prefix request form of a linear prefix (possibly through the path substitute). -/
def LinReq (S : Finset V) (ρ : V) (H : ℕ → ℕ) (P Q x y : ℕ) : Prop :=
  ∀ q (Z : Finset ℕ), 1 ≤ #Z →
    Req (par := par) (col := col) S ρ H (fun t => P + x * t) (fun t => Q + y * t) q Z

theorem LinPre.req {S : Finset V} {ρ : V} {H : ℕ → ℕ} {P Q x y : ℕ}
    (h : LinPre (par := par) (col := col) S ρ H P Q x y) :
    LinReq (par := par) (col := col) S ρ H P Q x y := fun q Z hZ => Or.inl (h q Z hZ)

theorem lin_mono (P x : ℕ) : Monotone fun t => P + x * t := fun a b h => by
  have := Nat.mul_le_mul_left x h; simp only; omega

/-- The common hypotheses of a join of a member `S1` at `x` to a prefix `S0` at `ρ`. -/
structure JoinData (S0 S1 : Finset V) (ρ x : V) : Prop where
  p0 : IsPiece par col S0 ρ
  p1 : IsPiece par col S1 x
  px : par x = ρ
  cx : col x ≠ col ρ
  dj : Disjoint S0 S1

/-- One join of a linear member to a linear prefix (arc Lemma 2): lengths
`(len (P+x+B) (max x d) ex', allow H Z (len (Q+y+A) (max y c) ey'))` at every `(q, Z)`. -/
theorem step_lin {S0 S1 : Finset V} {ρ x0 : V} (hd : JoinData (par := par) (col := col) S0 S1 ρ x0)
    {H : ℕ → ℕ} (hHm : Monotone H) (hHc : ∀ u b, u ≤ b → b - u < H b - H u + 2)
    {P Q x y : ℕ} (hx : 1 ≤ x) (hpre : LinReq (par := par) (col := col) S0 ρ H P Q x y)
    {σ : Sl} {A B : ℕ} (hc : 1 ≤ σ.c) (hA : 2 ≤ A)
    (h1 : Prof par col S1 x0 (σ.lenX A) (σ.lenY B)) (q : ℕ) (Z : Finset ℕ) :
    ∃ pos, FitQ par col (S0 ∪ S1) ρ q Z
      (Sl.len (P + x + B) (max x σ.d) (σ.sd && decide (x < σ.d)) #Z)
      (allow H Z (Sl.len (Q + y + A) (max y σ.c) (σ.sc && decide (y < σ.c)) #Z)) pos := by
  refine join_gen hd.p0 hd.p1 hd.px hd.cx hd.dj hHm hHc (lin_mono P x) (lin_mono Q y)
    (by simp; omega) (fun j => hA.trans (le_len A σ.c σ.sc j hc)) ?_ ?_ h1 q Z (hpre q)
  · intro k i hi1 hik
    obtain ⟨i1, rfl⟩ : ∃ i1, i = i1 + 1 := ⟨i - 1, by omega⟩
    have := len_join x σ.d B σ.sd i1 (k + 1 - (i1 + 1))
    rw [show i1 + (k + 1 - (i1 + 1)) = k by omega] at this
    rw [show P + x + B = (P + x) + B by ring,
      len_add (P + x) B _ _ (le_max_of_le_left hx) k]
    show P + x * (i1 + 1) + Sl.len B σ.d σ.sd (k + 1 - (i1 + 1)) ≤ _
    rw [Nat.mul_succ]; omega
  · intro k i hi1 hik
    obtain ⟨i1, rfl⟩ : ∃ i1, i = i1 + 1 := ⟨i - 1, by omega⟩
    have := len_join y σ.c A σ.sc i1 (k + 1 - (i1 + 1))
    rw [show i1 + (k + 1 - (i1 + 1)) = k by omega] at this
    rw [show Q + y + A = (Q + y) + A by ring,
      len_add (Q + y) A _ _ (le_max_of_le_right hc) k]
    show Q + y * (i1 + 1) + Sl.len A σ.c σ.sc (k + 1 - (i1 + 1)) ≤ _
    rw [Nat.mul_succ]; omega

/-- The final join through the ordinary available join (arc l.237–263): plain lengths
`(len (P+x+B) (max x d) ex', len (Q+y+A) (max (y+1) c) [sc ∧ y+1 < c])`. -/
theorem final_av {S0 S1 : Finset V} {ρ x0 : V} (hd : JoinData (par := par) (col := col) S0 S1 ρ x0)
    {H : ℕ → ℕ} (hHm : Monotone H) (hHle : ∀ b, H b ≤ b)
    {P Q x y : ℕ} (hx : 1 ≤ x) (hpre : LinReq (par := par) (col := col) S0 ρ H P Q x y)
    {σ : Sl} {A B : ℕ} (hc : 1 ≤ σ.c) (hA : 2 ≤ A)
    (h1 : Prof par col S1 x0 (σ.lenX A) (σ.lenY B)) :
    Prof par col (S0 ∪ S1) ρ (Sl.len (P + x + B) (max x σ.d) (σ.sd && decide (x < σ.d)))
      (Sl.len (Q + y + A) (max (y + 1) σ.c) (σ.sc && decide (y + 1 < σ.c))) := by
  intro q Z _
  refine join_av hd.p0 hd.p1 hd.px hd.cx hd.dj hHm hHle (lin_mono P x) (lin_mono Q y)
    (by simp; omega) (fun j => hA.trans (le_len A σ.c σ.sc j hc)) ?_ ?_ h1 q Z (hpre q)
  · intro k i hik
    have := len_join x σ.d B σ.sd i (k - i)
    rw [show i + (k - i) = k by omega] at this
    rw [show P + x + B = (P + x) + B by ring,
      len_add (P + x) B _ _ (le_max_of_le_left hx) k]
    show P + x * (i + 1) + Sl.len B σ.d σ.sd (k - i) ≤ _
    rw [Nat.mul_succ]; omega
  · intro k i hik
    have := len_join (y + 1) σ.c A σ.sc i (k - i)
    rw [show i + (k - i) = k by omega] at this
    rw [show Q + y + A = (Q + y) + A by ring,
      len_add (Q + y) A _ _ (le_max_of_le_right hc) k]
    show Q + y * (i + 1) + i + Sl.len A σ.c σ.sc (k - i) ≤ _
    have e : y * (i + 1) + i = y + (y + 1) * i := by ring
    omega

/-- The allowance conversion of a raw second length (`source/arc/proof.tex` l.66–69): with `h2`
the slope rises by one with a star, with `id` by one without. -/
theorem allow_conv (en : Bool) (Z : Finset ℕ) (b c : ℕ) (s : Bool) :
    allow (enH en) Z (Sl.len b c s #Z) ≤ Sl.len b (c + 1) (!en) #Z := by
  have h1 := allow_le_add (enH en) (enH_mono en) Z (Sl.len b c s #Z)
  have h2 : Sl.len b c s #Z ≤ b + c * #Z := by
    have := len_le_nostar b c s #Z; simpa [Sl.len] using this
  generalize Sl.len b c s #Z = L at h1 h2 ⊢
  have e : (c + 1) * #Z = c * #Z + #Z := by ring
  rcases Nat.eq_zero_or_pos #Z with hk | hk
  · cases en <;> simp [enH, SevenFifths.h2, Sl.len, hk] at h1 h2 ⊢ <;> omega
  · cases en
    · simp only [enH, Bool.false_eq_true, ↓reduceIte, SevenFifths.h2] at h1 ⊢
      simp only [Sl.len, Bool.not_false, Bool.true_and, hk, decide_true, ↓reduceIte]
      omega
    · simp only [enH, ↓reduceIte, id] at h1 ⊢
      simp only [Sl.len, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      omega

end LinJoin

/-! ## Slopes as automaton letters -/

/-- The letter of a slope pair: orientation and starred coordinate. -/
def tyOf (m : Sl) : Ty :=
  if m.d < m.c then (if m.sc then .Hs else .H)
  else if m.c < m.d then (if m.sd then .Vs else .V)
  else if m.sc && m.sd then .W else if m.sc then .Sc else if m.sd then .Sd else .S

/-- The credit of joining `m` to a prefix with maxima `(x, y)`: its price less six times the cost
of the new prefix (`source/arc/proof.tex` l.300–306). -/
def cr (m : Sl) (x y : ℕ) : ℤ :=
  m.price - 6 * (((max x m.d : ℕ) : ℤ) + ((max y m.c : ℕ) : ℤ) -
    b2z (m.sd && decide (x < m.d)) - b2z (m.sc && decide (y < m.c)))

theorem price_eq (m : Sl) (hl : m.Legal) : m.price = 12 * ((m.rank : ℕ) : ℤ) + (tyOf m).gam := by
  obtain ⟨c, d, sc, sd⟩ := m
  simp only [Sl.Legal, Sl.rank] at hl
  simp only [Sl.price, Sl.gam, Sl.rank, tyOf]
  cases sc <;> cases sd <;> simp only [Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false,
    Bool.false_eq_true, ↓reduceIte] at hl ⊢ <;>
    split_ifs <;> simp_all [Ty.gam] <;> omega

/-- The automaton bound for one member of rank `r` from maxima `x, y ≤ r`. -/
theorem cr_ge (m : Sl) (hl : m.Legal) (hn : ¬ m.IsUnit) {x y : ℕ} (hx : x ≤ m.rank)
    (hy : y ≤ m.rank) :
    acr (tyOf m) (decide (x < m.rank)) (decide (y < m.rank)) ≤ cr m x y ∧
      max x m.d ≤ m.rank ∧ max y m.c ≤ m.rank ∧
      decide (max x m.d < m.rank) = (decide (x < m.rank) && !(tyOf m).isD) ∧
      decide (max y m.c < m.rank) = (decide (y < m.rank) && !(tyOf m).isC) := by
  have hp := price_eq m hl
  obtain ⟨c, d, sc, sd⟩ := m
  simp only [Sl.Legal, Sl.IsUnit, Sl.rank] at hl hn hx hy hp ⊢
  simp only [cr, hp]
  rcases le_total c d with hcd | hcd
  · simp only [max_eq_right hcd] at hx hy hl ⊢
    rcases hcd.lt_or_eq with hlt | heq
    · have h1 : max y c ≤ d := max_le hy hlt.le
      cases sc <;> cases sd <;> simp_all [tyOf, acr, b2z, Ty.gam, Ty.isC, Ty.isD, Ty.recX,
        Ty.recY, max_def] <;> (try split_ifs) <;> (try simp_all) <;> omega
    · subst heq
      cases sc <;> cases sd <;> simp_all [tyOf, acr, b2z, Ty.gam, Ty.isC, Ty.isD, Ty.recX,
        Ty.recY, max_def] <;> (try split_ifs) <;> (try simp_all) <;> omega
  · simp only [max_eq_left hcd] at hx hy hl ⊢
    rcases hcd.lt_or_eq with hlt | heq
    · cases sc <;> cases sd <;> simp_all [tyOf, acr, b2z, Ty.gam, Ty.isC, Ty.isD, Ty.recX,
        Ty.recY, max_def] <;> (try split_ifs) <;> (try simp_all) <;> omega
    · subst heq
      cases sc <;> cases sd <;> simp_all [tyOf, acr, b2z, Ty.gam, Ty.isC, Ty.isD, Ty.recX,
        Ty.recY, max_def] <;> (try split_ifs) <;> (try simp_all) <;> omega

/-! ## Lists of members -/

section Lists

variable (σ : V → Sl)

/-- The prefix maxima of the second and first slopes after a list. -/
def mxs (x : ℕ) : List V → ℕ
  | [] => x
  | m :: l => mxs (max x (σ m).d) l

def mys (y : ℕ) : List V → ℕ
  | [] => y
  | m :: l => mys (max y (σ m).c) l

/-- The credit of a list from prefix maxima `(x, y)`. -/
def Kf (x y : ℕ) : List V → ℤ
  | [] => 0
  | m :: l => cr (σ m) x y + Kf (max x (σ m).d) (max y (σ m).c) l

theorem Kf_append (l1 l2 : List V) (x y : ℕ) :
    Kf σ x y (l1 ++ l2) = Kf σ x y l1 + Kf σ (mxs σ x l1) (mys σ y l1) l2 := by
  induction l1 generalizing x y with
  | nil => simp [Kf, mxs, mys]
  | cons m l ih => simp only [List.cons_append, Kf, mxs, mys, ih]; ring

theorem mxs_append (l1 l2 : List V) (x : ℕ) : mxs σ x (l1 ++ l2) = mxs σ (mxs σ x l1) l2 := by
  induction l1 generalizing x with
  | nil => rfl
  | cons m l ih => exact ih _

theorem mys_append (l1 l2 : List V) (y : ℕ) : mys σ y (l1 ++ l2) = mys σ (mys σ y l1) l2 := by
  induction l1 generalizing y with
  | nil => rfl
  | cons m l ih => exact ih _

theorem mxs_lt (l : List V) (x r : ℕ) : mxs σ x l < r ↔ x < r ∧ ∀ m ∈ l, (σ m).d < r := by
  induction l generalizing x with
  | nil => simp [mxs]
  | cons m l ih => simp only [mxs, ih, List.mem_cons, forall_eq_or_imp, max_lt_iff]; tauto

theorem mys_lt (l : List V) (y r : ℕ) : mys σ y l < r ↔ y < r ∧ ∀ m ∈ l, (σ m).c < r := by
  induction l generalizing y with
  | nil => simp [mys]
  | cons m l ih => simp only [mys, ih, List.mem_cons, forall_eq_or_imp, max_lt_iff]; tauto

theorem mxs_le (l : List V) (x r : ℕ) : mxs σ x l ≤ r ↔ x ≤ r ∧ ∀ m ∈ l, (σ m).d ≤ r := by
  induction l generalizing x with
  | nil => simp [mxs]
  | cons m l ih => simp only [mxs, ih, List.mem_cons, forall_eq_or_imp, max_le_iff]; tauto

theorem mys_le (l : List V) (y r : ℕ) : mys σ y l ≤ r ↔ y ≤ r ∧ ∀ m ∈ l, (σ m).c ≤ r := by
  induction l generalizing y with
  | nil => simp [mys]
  | cons m l ih => simp only [mys, ih, List.mem_cons, forall_eq_or_imp, max_le_iff]; tauto

/-- A legal nonunit. -/
def Good (m : Sl) : Prop := m.Legal ∧ ¬ m.IsUnit

theorem aph_succ (t : Ty) (n : ℕ) (bx by_ : Bool) :
    aph t (n + 1) bx by_ = acr t bx by_ + aph t n (bx && !t.isD) (by_ && !t.isC) := by
  simp only [aph, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
    Nat.cast_one, add_sub_cancel_right, Bool.and_assoc, Bool.and_self]
  split_ifs with h
  · subst h; simp
  · ring

theorem d_lt_iff (m : Sl) : m.d < m.rank ↔ (tyOf m).isD = false := by
  obtain ⟨c, d, sc, sd⟩ := m
  simp only [Sl.rank, tyOf]
  split_ifs <;> simp [Ty.isD, max_def] <;> split_ifs <;> omega

theorem c_lt_iff (m : Sl) : m.c < m.rank ↔ (tyOf m).isC = false := by
  obtain ⟨c, d, sc, sd⟩ := m
  simp only [Sl.rank, tyOf]
  split_ifs <;> simp [Ty.isC, max_def] <;> split_ifs <;> omega

/-- A phase: members of one letter `t` and rank `r`. -/
theorem phase (r : ℕ) (t : Ty) (g : List V)
    (hg : ∀ m ∈ g, Good (σ m) ∧ (σ m).rank = r ∧ tyOf (σ m) = t) (x y : ℕ) (hx : x ≤ r)
    (hy : y ≤ r) :
    aph t g.length (decide (x < r)) (decide (y < r)) ≤ Kf σ x y g ∧
      mxs σ x g ≤ r ∧ mys σ y g ≤ r := by
  induction g generalizing x y with
  | nil => exact ⟨by simp [aph, Kf], by simpa [mxs] using hx, by simpa [mys] using hy⟩
  | cons m l ih =>
    obtain ⟨⟨hl, hn⟩, hr, ht⟩ := hg m List.mem_cons_self
    subst hr
    obtain ⟨h1, h2, h3, h4, h5⟩ := cr_ge (σ m) hl hn hx hy
    obtain ⟨i1, i4, i5⟩ := ih (fun m' hm' => hg m' (List.mem_cons_of_mem _ hm')) _ _ h2 h3
    rw [ht] at h1 h4 h5
    rw [h4, h5] at i1
    refine ⟨?_, i4, i5⟩
    simp only [List.length_cons, aph_succ, Kf]; linarith

end Lists

section Groups

open Finset

variable (σ : V → Sl)

/-- The number of members of letter `t`. -/
def cnt (G : Finset V) (t : Ty) : ℕ := #(G.filter fun m => tyOf (σ m) = t)

/-- The members of `G` listed phase by phase in the order `o`. -/
noncomputable def glist (o : List Ty) (G : Finset V) : List V :=
  o.flatMap fun t => (G.filter fun m => tyOf (σ m) = t).toList

theorem flag_x (r : ℕ) (t : Ty) (g : List V) (hg : ∀ m ∈ g, (σ m).rank = r ∧ tyOf (σ m) = t)
    (x : ℕ) : decide (mxs σ x g < r) = (decide (x < r) && (g.length == 0 || !t.isD)) := by
  have key : mxs σ x g < r ↔ x < r ∧ (g = [] ∨ t.isD = false) := by
    rw [mxs_lt]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rcases g with _ | ⟨m, l⟩
      · exact Or.inl rfl
      · obtain ⟨hr, ht⟩ := hg m List.mem_cons_self
        have := (d_lt_iff (σ m)).1 (hr ▸ h2 m List.mem_cons_self)
        exact Or.inr (ht ▸ this)
    · rintro ⟨h1, h2 | h2⟩
      · subst h2; simp [h1]
      · refine ⟨h1, fun m hm => ?_⟩
        obtain ⟨hr, ht⟩ := hg m hm
        rw [← hr]; exact (d_lt_iff (σ m)).2 (ht ▸ h2)
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.length_eq_zero_iff, Bool.not_eq_true']
  exact key

theorem flag_y (r : ℕ) (t : Ty) (g : List V) (hg : ∀ m ∈ g, (σ m).rank = r ∧ tyOf (σ m) = t)
    (y : ℕ) : decide (mys σ y g < r) = (decide (y < r) && (g.length == 0 || !t.isC)) := by
  have key : mys σ y g < r ↔ y < r ∧ (g = [] ∨ t.isC = false) := by
    rw [mys_lt]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rcases g with _ | ⟨m, l⟩
      · exact Or.inl rfl
      · obtain ⟨hr, ht⟩ := hg m List.mem_cons_self
        have := (c_lt_iff (σ m)).1 (hr ▸ h2 m List.mem_cons_self)
        exact Or.inr (ht ▸ this)
    · rintro ⟨h1, h2 | h2⟩
      · subst h2; simp [h1]
      · refine ⟨h1, fun m hm => ?_⟩
        obtain ⟨hr, ht⟩ := hg m hm
        rw [← hr]; exact (c_lt_iff (σ m)).2 (ht ▸ h2)
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.length_eq_zero_iff, Bool.not_eq_true']
  exact key

/-- A rank group listed in phase order `o` from maxima `x, y ≤ r`. -/
theorem group (r : ℕ) (o : List Ty) (G : Finset V) (hG : ∀ m ∈ G, Good (σ m) ∧ (σ m).rank = r)
    (x y : ℕ) (hx : x ≤ r) (hy : y ≤ r) :
    aseq o (cnt σ G) (decide (x < r)) (decide (y < r)) ≤ Kf σ x y (glist σ o G) ∧
      mxs σ x (glist σ o G) ≤ r ∧ mys σ y (glist σ o G) ≤ r := by
  induction o generalizing x y with
  | nil => exact ⟨by simp [aseq, glist, Kf], by simpa [glist, mxs] using hx,
      by simpa [glist, mys] using hy⟩
  | cons t o ih =>
    set g := (G.filter fun m => tyOf (σ m) = t).toList with hgdef
    have hg : ∀ m ∈ g, Good (σ m) ∧ (σ m).rank = r ∧ tyOf (σ m) = t := by
      intro m hm
      rw [hgdef, mem_toList, mem_filter] at hm
      exact ⟨(hG m hm.1).1, (hG m hm.1).2, hm.2⟩
    have hg' : ∀ m ∈ g, (σ m).rank = r ∧ tyOf (σ m) = t := fun m hm =>
      ⟨(hg m hm).2.1, (hg m hm).2.2⟩
    have hlen : g.length = cnt σ G t := by rw [hgdef, length_toList]; rfl
    have he : glist σ (t :: o) G = g ++ glist σ o G := by simp [glist, hgdef]
    obtain ⟨p1, p2, p3⟩ := phase σ r t g hg x y hx hy
    obtain ⟨i1, i2, i3⟩ := ih _ _ p2 p3
    rw [flag_x σ r t g hg' x, flag_y σ r t g hg' y, hlen] at i1
    rw [he, Kf_append, mxs_append, mys_append]
    refine ⟨?_, i2, i3⟩
    rw [hlen] at p1
    simp only [aseq]
    have e1 : (cnt σ G t == 0 || !t.isD) = (cnt σ G t == 0 || !t.isD) := rfl
    linarith

theorem glist_spec (o : List Ty) (ho : o.Nodup) (hall : ∀ t : Ty, t ∈ o) (G : Finset V) :
    (glist σ o G).Nodup ∧ ∀ m, m ∈ glist σ o G ↔ m ∈ G := by
  refine ⟨?_, fun m => ?_⟩
  · rw [glist, List.nodup_flatMap]
    refine ⟨fun t _ => nodup_toList _, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.1 ho)
    intro a b _ _ hab
    simp only [Function.onFun]
    rw [List.disjoint_left]
    intro m h1 h2
    rw [mem_toList, mem_filter] at h1 h2
    exact hab (h1.2.symm.trans h2.2)
  · simp only [glist, List.mem_flatMap, mem_toList, mem_filter]
    exact ⟨fun ⟨t, _, h, _⟩ => h, fun h => ⟨_, hall _, h, rfl⟩⟩

theorem ordH_spec : ordH.Nodup ∧ ∀ t : Ty, t ∈ ordH := by
  refine ⟨by decide, fun t => ?_⟩; cases t <;> decide

theorem ordV_spec : ordV.Nodup ∧ ∀ t : Ty, t ∈ ordV := by
  refine ⟨by decide, fun t => ?_⟩; cases t <;> decide

theorem keyOrd_spec (c : Ty → ℕ) : (keyOrd c).Nodup ∧ ∀ t : Ty, t ∈ keyOrd c := by
  unfold keyOrd; split_ifs
  · exact ordH_spec
  · exact ordV_spec

theorem mk_eta (c : Ty → ℕ) : c = mk (c .H) (c .Hs) (c .V) (c .Vs) (c .S) (c .Sc) (c .Sd) (c .W) := by
  funext t; cases t <;> rfl

theorem group_ge3 (c : Ty → ℕ) (hne : ∃ t, 1 ≤ c t) : 3 ≤ aseq (keyOrd c) c true true := by
  have hs : 1 ≤ c .H + c .Hs + c .V + c .Vs + c .S + c .Sc + c .Sd + c .W := by
    obtain ⟨t, ht⟩ := hne; cases t <;> omega
  unfold keyOrd
  split_ifs with h <;> rw [mk_eta c]
  · exact group_ge3H _ _ _ _ _ _ _ _ hs h
  · exact group_ge3V _ _ _ _ _ _ _ _ hs (by omega)

end Groups

/-! ## The last member -/

/-- The output slopes of the last join: Lemma 2 with the allowance conversion when `c ≤ y`,
else the ordinary available join. -/
def fin (m : Sl) (x y : ℕ) (en : Bool) : Sl :=
  if m.c ≤ y then ⟨max x m.d, y + 1, m.sd && decide (x < m.d), !en⟩
  else ⟨max x m.d, m.c, m.sd && decide (x < m.d), m.sc && decide (y + 1 < m.c)⟩

/-- Dropping the stars that are not allowed. -/
def leg (τ : Sl) : Sl :=
  ⟨τ.c, τ.d, τ.sc && decide (τ.d ≤ τ.c) && decide (2 ≤ τ.c),
    τ.sd && decide (τ.c ≤ τ.d) && decide (2 ≤ τ.d) &&
      !((τ.sc && decide (τ.d ≤ τ.c) && decide (2 ≤ τ.c)) && !(decide (τ.c = 2) && decide (τ.d = 2)))⟩

theorem leg_legal (τ : Sl) (h1 : 1 ≤ τ.c) (h2 : 1 ≤ τ.d) : (leg τ).Legal := by
  obtain ⟨c, d, sc, sd⟩ := τ
  dsimp only at h1 h2
  simp only [leg, Sl.Legal, Sl.rank]
  cases sc <;> cases sd <;> simp <;> omega

theorem leg_lenX (τ : Sl) (A k : ℕ) : τ.lenX A k ≤ (leg τ).lenX A k :=
  len_mono_star (fun h => by simp only [leg, Bool.and_eq_true] at h; exact h.1.1) k

theorem leg_lenY (τ : Sl) (B k : ℕ) : τ.lenY B k ≤ (leg τ).lenY B k :=
  len_mono_star (fun h => by simp only [leg, Bool.and_eq_true] at h; exact h.1.1.1) k

theorem price_leg (c d : ℕ) (sc sd : Bool) (h1 : 1 ≤ c) (h1' : 1 ≤ d) :
    (leg ⟨c, d, sc, sd⟩).price =
      if d < c then 12 * (c : ℤ) + (if sc then -2 else 0)
      else if c < d then 12 * (d : ℤ) + (if sd then -4 else -2)
      else if sc && sd && decide (c = 2) then 24
      else 12 * (c : ℤ) + (if (sc || sd) && decide (2 ≤ c) then 1 else 3) := by
  simp only [leg, Sl.price, Sl.gam, Sl.rank]
  rcases lt_trichotomy d c with h | h | h
  · have : ¬ c ≤ d := by omega
    have h2 : 2 ≤ c := by omega
    cases sc <;> cases sd <;> simp [h, h.le, this, h2, max_eq_left h.le]
  · subst h
    rcases (show d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with e | e | e
    · subst e; cases sc <;> cases sd <;> decide
    · subst e; cases sc <;> cases sd <;> decide
    · have e1 : d ≠ 2 := by omega
      have e2 : 2 ≤ d := by omega
      cases sc <;> cases sd <;> simp [e1, e2]
  · have : ¬ d ≤ c := by omega
    have h2 : 2 ≤ d := by omega
    have h3 : ¬ d < c := by omega
    cases sc <;> cases sd <;> simp [h, h.le, this, h2, h3, max_eq_right h.le]

theorem gam_tyOf (c d : ℕ) (sc sd : Bool) :
    (tyOf ⟨c, d, sc, sd⟩).gam = if d < c then (if sc then -2 else 0)
      else if c < d then (if sd then -4 else -2)
      else if sc && sd then 0 else if sc || sd then 1 else 3 := by
  simp only [tyOf]
  split_ifs <;> simp_all [Ty.gam]

theorem isC_tyOf (c d : ℕ) (sc sd : Bool) : (tyOf ⟨c, d, sc, sd⟩).isC = decide (d ≤ c) := by
  simp only [tyOf]
  split_ifs <;> simp_all [Ty.isC] <;> omega

theorem pl_bound (a b : ℕ) (s t : Bool) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a = b → (leg ⟨a, b, s, t⟩).price ≤ 12 * (a : ℤ) + 3 ∧
      (t = true → 2 ≤ a → (leg ⟨a, b, s, t⟩).price ≤ 12 * (a : ℤ) + 1)) ∧
    (a < b → (leg ⟨a, b, s, t⟩).price ≤ 12 * (b : ℤ) - 2 ∧
      (t = true → (leg ⟨a, b, s, t⟩).price ≤ 12 * (b : ℤ) - 4)) ∧
    (b < a → (leg ⟨a, b, s, t⟩).price ≤ 12 * (a : ℤ)) := by
  rw [price_leg a b s t ha hb]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst h
    have h1 : ¬ a < a := lt_irrefl a
    simp only [h1, ↓reduceIte]
    rcases (show a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with e | e | e
    · subst e; cases s <;> cases t <;> simp
    · subst e; cases s <;> cases t <;> decide
    · have e1 : a ≠ 2 := by omega
      have e2 : 2 ≤ a := by omega
      cases s <;> cases t <;> simp [e1, e2]
  · have h1 : ¬ b < a := by omega
    simp only [h1, h, ↓reduceIte]
    cases t <;> simp <;> omega
  · simp only [h, ↓reduceIte]
    cases s <;> simp

/-- The output price of the last join: `12 R + 2` plus `6` if `y = R`, else `1` for a member
with `c = R` and `-1` otherwise; two more with the enlarged allowance. -/
theorem fin_bound (m : Sl) (hl : m.Legal) (hn : ¬ m.IsUnit) {x y : ℕ} (hx1 : 1 ≤ x)
    (hy1 : 1 ≤ y) (hx : x ≤ m.rank) (hy : y ≤ m.rank) (en : Bool) :
    (leg (fin m x y en)).price ≤ 12 * (m.rank : ℤ) + 2 + (if en then 2 else 0) +
      (if y = m.rank then 6 else if (tyOf m).isC then 1 else -1) := by
  obtain ⟨c, d, sc, sd⟩ := m
  rw [isC_tyOf]
  simp only [Sl.Legal, Sl.IsUnit, Sl.rank] at hl hn hx hy ⊢
  have hX : 1 ≤ max x d := le_max_of_le_left hx1
  by_cases hcy : c ≤ y
  · simp only [fin, hcy, ↓reduceIte]
    obtain ⟨b1, b2, b3⟩ := pl_bound (max x d) (y + 1) (sd && decide (x < d)) (!en) hX (by omega)
    rcases le_total x d with hxd | hxd <;>
      simp only [max_eq_right, max_eq_left, hxd] at b1 b2 b3 ⊢ <;>
    rcases le_total c d with hcd | hcd <;>
      simp only [max_eq_right, max_eq_left, hcd] at hx hy ⊢ <;>
    cases en <;> simp only [Bool.not_false, Bool.not_true, forall_const, Bool.false_eq_true,
      IsEmpty.forall_iff, and_true, ↓reduceIte, decide_eq_true_eq] at b1 b2 b3 ⊢ <;>
    split_ifs <;> omega
  · simp only [fin, hcy, ↓reduceIte]
    obtain ⟨b1, b2, b3⟩ := pl_bound (max x d) c (sd && decide (x < d))
      (sc && decide (y + 1 < c)) hX (by omega)
    rcases le_total x d with hxd | hxd <;>
      simp only [max_eq_right, max_eq_left, hxd] at b1 b2 b3 ⊢ <;>
    rcases le_total c d with hcd | hcd <;>
      simp only [max_eq_right, max_eq_left, hcd] at hx hy ⊢ <;>
    simp only [and_imp, decide_eq_true_eq] at b1 b2 b3 ⊢ <;>
    cases en <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> omega

/-- The price of the last join (`source/cut/proof.tex` l.140–177). -/
theorem fin_price (m : Sl) (hl : m.Legal) (hn : ¬ m.IsUnit) {x y : ℕ} (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    (hx : x ≤ m.rank) (hy : y ≤ m.rank) (en : Bool) (K : ℤ)
    (h6 : y = m.rank → 6 ≤ K + (tyOf m).gam)
    (hV : y < m.rank → (tyOf m).isC = false → -1 ≤ K + (tyOf m).gam)
    (h1 : y < m.rank → (tyOf m).isC = true → 1 ≤ K + (tyOf m).gam) :
    (leg (fin m x y en)).price ≤ m.price + K + 2 + (if en then 2 else 0) := by
  have hb := fin_bound m hl hn hx1 hy1 hx hy en
  rw [price_eq m hl]
  rcases hy.lt_or_eq with hlt | heq
  · have : y ≠ m.rank := hlt.ne
    by_cases hc : (tyOf m).isC = true
    · simp only [this, hc, ↓reduceIte] at hb
      have := h1 hlt hc; omega
    · simp only [Bool.not_eq_true] at hc
      simp only [this, hc, ↓reduceIte, Bool.false_eq_true] at hb
      have := hV hlt hc; omega
  · have := h6 heq
    subst heq
    simp only [↓reduceIte] at hb; omega

/-- A single nonunit after a unit prefix (`x = y = 1`): the bound up to the pair `(1, 2)`. -/
theorem fin_single (m : Sl) (hl : m.Legal) (hn : ¬ m.IsUnit) (en : Bool) :
    (leg (fin m 1 1 en)).price ≤ m.price + 2 + (if en then 2 else 0) +
      (if m.c = 1 ∧ m.d = 2 then (if m.sd then 2 else 1) else 0) := by
  rw [price_eq m hl]
  obtain ⟨c, d, sc, sd⟩ := m
  rw [gam_tyOf]
  simp only [Sl.Legal, Sl.IsUnit, Sl.rank] at hl hn ⊢
  by_cases hc1 : c ≤ 1
  · have hc : c = 1 := by omega
    subst hc
    have hd : 1 ≤ d := by omega
    simp only [fin, le_refl, ↓reduceIte, max_eq_right hd]
    rw [price_leg _ _ _ _ (by omega) (by omega)]
    rcases (show d = 2 ∨ 3 ≤ d by omega) with e | e
    · subst e; cases sc <;> cases sd <;> cases en <;> simp at hl ⊢
    · have e1 : ¬ d < 1 := by omega
      have e2 : 1 < d := by omega
      have e3 : ¬ d < 2 := by omega
      have e4 : ¬ d = 2 := by omega
      have e5 : d ≠ 1 + 1 := by omega
      cases sc <;> cases sd <;> cases en <;>
        simp [e1, e2, e3, e4, e5, max_eq_right hd] at hl ⊢ <;> omega
  · have hd : 1 ≤ d := by omega
    simp only [fin, hc1, ↓reduceIte, max_eq_right hd]
    rw [price_leg _ _ _ _ (by omega) (by omega)]
    rcases lt_trichotomy d c with h | h | h
    · have e1 : ¬ c < d := by omega
      have e2 : ¬ c = 1 := by omega
      cases sc <;> cases sd <;> cases en <;>
        simp [h, e1, e2, max_eq_left h.le] at hl ⊢ <;> omega
    · subst h
      have e2 : ¬ d = 1 := by omega
      cases sc <;> cases sd <;> cases en <;> simp [e2] at hl ⊢ <;> (try split_ifs) <;> omega
    · have e1 : ¬ d < c := by omega
      have e2 : ¬ c = 1 := by omega
      cases sc <;> cases sd <;> cases en <;>
        simp [h, e1, e2, max_eq_right h.le] at hl ⊢ <;> omega

/-! ## Orders of a set of members -/

section Order

variable (σ : V → Sl)

def tot (c : Ty → ℕ) : ℕ := c .H + c .Hs + c .V + c .Vs + c .S + c .Sc + c .Sd + c .W

theorem top_ok (c : Ty → ℕ) (low : ℤ) (hl : 0 ≤ low)
    (hne : 2 ≤ tot c ∨ (1 ≤ tot c ∧ 3 ≤ low)) :
    ∃ t, 1 ≤ c t ∧ ∃ o, (o = ordH ∨ o = ordV) ∧
      needP (dec c t) t ≤ low + aseq o (dec c t) true true + t.gam := by
  have := top_okM (c .H) (c .Hs) (c .V) (c .Vs) (c .S) (c .Sc) (c .Sd) (c .W) low hl hne
  rwa [← mk_eta c] at this

theorem rank_two {m : Sl} (h : Good m) : 2 ≤ m.rank := by
  obtain ⟨⟨h1, h2, -⟩, hn⟩ := h
  simp only [Sl.IsUnit] at hn
  simp only [Sl.rank]; omega

theorem cnt_insert {a : V} {G : Finset V} (ha : a ∉ G) (t : Ty) :
    cnt σ (insert a G) t = cnt σ G t + if tyOf (σ a) = t then 1 else 0 := by
  unfold cnt
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (fun h' => ha (mem_filter.1 h').1)]
  · rfl

theorem tot_cnt (G : Finset V) : tot (cnt σ G) = #G := by
  induction G using Finset.induction_on with
  | empty => simp [tot, cnt]
  | insert a G ha ih =>
    simp only [tot] at ih ⊢
    rw [cnt_insert σ ha, cnt_insert σ ha, cnt_insert σ ha, cnt_insert σ ha, cnt_insert σ ha,
      cnt_insert σ ha, cnt_insert σ ha, cnt_insert σ ha, card_insert_of_notMem ha]
    cases tyOf (σ a) <;> simp <;> omega

theorem cnt_pos {G : Finset V} {t : Ty} : 1 ≤ cnt σ G t ↔ ∃ m ∈ G, tyOf (σ m) = t := by
  unfold cnt
  rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, ← Ne, ← nonempty_iff_ne_empty,
    filter_nonempty_iff]

theorem cnt_erase {a : V} {G : Finset V} (ha : a ∈ G) :
    cnt σ (G.erase a) = dec (cnt σ G) (tyOf (σ a)) := by
  funext t
  unfold dec cnt
  by_cases ht : t = tyOf (σ a)
  · subst ht
    rw [Function.update_self, filter_erase, card_erase_of_mem]
    exact mem_filter.2 ⟨ha, rfl⟩
  · rw [Function.update_of_ne ht, filter_erase, erase_eq_of_notMem]
    simp only [mem_filter, not_and]
    exact fun _ h => ht h.symm

theorem cnt_zero_fun (G : Finset V) (hG : G = ∅) : cnt σ G = mk 0 0 0 0 0 0 0 0 := by
  subst hG; funext t; cases t <;> rfl

/-- The members of rank `r`. -/
def grp (M : Finset V) (r : ℕ) : Finset V := M.filter fun m => (σ m).rank = r

/-- The lower part: ranks `2, …, n + 1` ascending, each group in its key order. -/
noncomputable def lowL (M : Finset V) (n : ℕ) : List V :=
  (List.range' 2 n).flatMap fun r => glist σ (keyOrd (cnt σ (grp σ M r))) (grp σ M r)

theorem lowL_succ (M : Finset V) (n : ℕ) :
    lowL σ M (n + 1) = lowL σ M n ++
      glist σ (keyOrd (cnt σ (grp σ M (n + 2)))) (grp σ M (n + 2)) := by
  simp only [lowL, List.range'_concat, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Nat.one_mul, Nat.add_comm 2 n]

theorem lowL_mem (M : Finset V) (n : ℕ) (m : V) :
    m ∈ lowL σ M n ↔ m ∈ M ∧ 2 ≤ (σ m).rank ∧ (σ m).rank < n + 2 := by
  simp only [lowL, List.mem_flatMap, List.mem_range'_1, (glist_spec σ _ (keyOrd_spec _).1
    (keyOrd_spec _).2 _).2, grp, mem_filter]
  constructor
  · rintro ⟨r, ⟨h1, h2⟩, hm, rfl⟩; exact ⟨hm, h1, by omega⟩
  · rintro ⟨hm, h1, h2⟩; exact ⟨_, ⟨h1, by omega⟩, hm, rfl⟩

theorem lowL_nodup (M : Finset V) (n : ℕ) : (lowL σ M n).Nodup := by
  rw [lowL, List.nodup_flatMap]
  refine ⟨fun r _ => (glist_spec σ _ (keyOrd_spec _).1 (keyOrd_spec _).2 _).1, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.1 List.nodup_range')
  intro a b _ _ hab
  simp only [Function.onFun]
  rw [List.disjoint_left]
  intro m h1 h2
  rw [(glist_spec σ _ (keyOrd_spec _).1 (keyOrd_spec _).2 _).2, grp, mem_filter] at h1 h2
  exact hab (h1.2.symm.trans h2.2)

theorem aseq_nonneg_grp (o : List Ty) (G : Finset V) (hG : ∀ m ∈ G, Good (σ m)) :
    (G.Nonempty → 3 ≤ aseq (keyOrd (cnt σ G)) (cnt σ G) true true) ∧
      (G = ∅ → aseq o (cnt σ G) true true = 0) := by
  refine ⟨fun hne => group_ge3 _ ?_, fun h => by rw [cnt_zero_fun σ G h, aseq_zero]⟩
  obtain ⟨m, hm⟩ := hne
  exact ⟨tyOf (σ m), (cnt_pos σ).2 ⟨m, hm, rfl⟩⟩

/-- The lower part has nonnegative credit, at least three if nonempty, and maxima below. -/
theorem low_ok (M : Finset V) (hM : ∀ m ∈ M, Good (σ m)) (x0 y0 : ℕ) (hx0 : x0 ≤ 1)
    (hy0 : y0 ≤ 1) (n : ℕ) :
    0 ≤ Kf σ x0 y0 (lowL σ M n) ∧ mxs σ x0 (lowL σ M n) ≤ n + 1 ∧
      mys σ y0 (lowL σ M n) ≤ n + 1 ∧
      ((∃ m ∈ M, (σ m).rank < n + 2) → 3 ≤ Kf σ x0 y0 (lowL σ M n)) := by
  induction n with
  | zero =>
    refine ⟨by simp [lowL, Kf], by simp [lowL, mxs]; omega, by simp [lowL, mys]; omega, ?_⟩
    rintro ⟨m, hm, hr⟩; have := rank_two (hM m hm); omega
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    set G := grp σ M (n + 2) with hGdef
    have hG : ∀ m ∈ G, Good (σ m) ∧ (σ m).rank = n + 2 := fun m hm => by
      rw [hGdef, grp, mem_filter] at hm; exact ⟨hM m hm.1, hm.2⟩
    obtain ⟨g1, g2, g3⟩ := group σ (n + 2) (keyOrd (cnt σ G)) G hG (mxs σ x0 (lowL σ M n))
      (mys σ y0 (lowL σ M n)) (by omega) (by omega)
    rw [decide_eq_true (by omega : mxs σ x0 (lowL σ M n) < n + 2),
      decide_eq_true (by omega : mys σ y0 (lowL σ M n) < n + 2)] at g1
    have hG3 := aseq_nonneg_grp σ (keyOrd (cnt σ G)) G (fun m hm => (hG m hm).1)
    have hg0 : 0 ≤ aseq (keyOrd (cnt σ G)) (cnt σ G) true true := by
      rcases G.eq_empty_or_nonempty with h | h
      · rw [hG3.2 h]
      · have := hG3.1 h; omega
    rw [lowL_succ, Kf_append, mxs_append, mys_append]
    refine ⟨by linarith, by omega, by omega, ?_⟩
    rintro ⟨m, hm, hr⟩
    by_cases hr' : (σ m).rank < n + 2
    · have := i4 ⟨m, hm, hr'⟩; linarith
    · have hmG : m ∈ G := by rw [hGdef, grp, mem_filter]; exact ⟨hm, by omega⟩
      have := hG3.1 ⟨m, hmG⟩; linarith

theorem needP_six (c : Ty → ℕ) (t : Ty) (h : ∃ t', c t' ≥ 1 ∧ t'.isC = true) : needP c t = 6 := by
  obtain ⟨t', h1, h2⟩ := h
  unfold needP
  rw [if_pos]
  cases t' <;> simp [Ty.isC] at h2 <;> omega

theorem needP_ge (c : Ty → ℕ) (t : Ty) : (if t.isC then 1 else -1 : ℤ) ≤ needP c t := by
  unfold needP; split_ifs <;> simp_all

/-- **The order of a set of nonunits** (`source/cut/proof.tex` l.140–177): a prefix list and a
last member meeting the requirements of `fin_price` from start maxima `x₀, y₀ ≤ 1`. -/
theorem order_ok (M : Finset V) (hM : ∀ m ∈ M, Good (σ m)) (h2 : 2 ≤ #M) (x0 y0 : ℕ)
    (hx0 : x0 ≤ 1) (hy0 : y0 ≤ 1) :
    ∃ (Lp : List V) (ℓ : V), (ℓ :: Lp).Nodup ∧ (∀ m, m ∈ ℓ :: Lp ↔ m ∈ M) ∧ Lp ≠ [] ∧
      mxs σ x0 Lp ≤ (σ ℓ).rank ∧ mys σ y0 Lp ≤ (σ ℓ).rank ∧
      (mys σ y0 Lp = (σ ℓ).rank → 6 ≤ Kf σ x0 y0 Lp + (tyOf (σ ℓ)).gam) ∧
      (mys σ y0 Lp < (σ ℓ).rank → (tyOf (σ ℓ)).isC = false → -1 ≤ Kf σ x0 y0 Lp + (tyOf (σ ℓ)).gam) ∧
      (mys σ y0 Lp < (σ ℓ).rank → (tyOf (σ ℓ)).isC = true → 1 ≤ Kf σ x0 y0 Lp + (tyOf (σ ℓ)).gam) := by
  have hMne : M.Nonempty := card_pos.1 (by omega)
  obtain ⟨m0, hm0, hm0R⟩ := exists_mem_eq_sup M hMne fun m => (σ m).rank
  have hle : ∀ m ∈ M, (σ m).rank ≤ M.sup fun m => (σ m).rank :=
    fun m hm => le_sup (f := fun m => (σ m).rank) hm
  set R := M.sup fun m => (σ m).rank with hR
  have hR2 : 2 ≤ R := by rw [hm0R]; exact rank_two (hM m0 hm0)
  set G := grp σ M R with hGdef
  have hGm : ∀ m, m ∈ G ↔ m ∈ M ∧ (σ m).rank = R := fun m => by rw [hGdef, grp, mem_filter]
  set low := lowL σ M (R - 2) with hlow
  obtain ⟨l1, l2, l3, l4⟩ := low_ok σ M hM x0 y0 hx0 hy0 (R - 2)
  rw [← hlow, show R - 2 + 1 = R - 1 by omega] at l2 l3
  rw [← hlow, show R - 2 + 2 = R by omega] at l4
  rw [← hlow] at l1
  have hne : 2 ≤ tot (cnt σ G) ∨ (1 ≤ tot (cnt σ G) ∧ 3 ≤ Kf σ x0 y0 low) := by
    rw [tot_cnt]
    have hG1 : 1 ≤ #G := card_pos.2 ⟨m0, (hGm m0).2 ⟨hm0, hm0R.symm⟩⟩
    by_cases hG2 : 2 ≤ #G
    · exact Or.inl hG2
    · refine Or.inr ⟨hG1, l4 ?_⟩
      by_contra hcon
      push Not at hcon
      have : M ⊆ G := fun m hm => (hGm m).2 ⟨hm, le_antisymm (hle m hm) (hcon m hm)⟩
      have := card_le_card this; omega
  obtain ⟨t, ht, o, ho, hb⟩ := top_ok (cnt σ G) (Kf σ x0 y0 low) l1 hne
  obtain ⟨ℓ, hℓG, hℓt⟩ := (cnt_pos σ).1 ht
  subst hℓt
  have hℓR := ((hGm ℓ).1 hℓG).2
  set G' := G.erase ℓ with hG'
  have hG'm : ∀ m, m ∈ G' ↔ m ∈ M ∧ (σ m).rank = R ∧ m ≠ ℓ := fun m => by
    rw [hG', mem_erase, hGm]; tauto
  have ho' : o.Nodup ∧ ∀ t : Ty, t ∈ o := by rcases ho with rfl | rfl; exacts [ordH_spec, ordV_spec]
  set top := glist σ o G' with htop
  have htopm : ∀ m, m ∈ top ↔ m ∈ G' := (glist_spec σ o ho'.1 ho'.2 G').2
  have hlowm := lowL_mem σ M (R - 2)
  rw [← hlow, show R - 2 + 2 = R by omega] at hlowm
  obtain ⟨g1, g2, g3⟩ := group σ R o G' (fun m hm => ⟨hM m ((hG'm m).1 hm).1,
    ((hG'm m).1 hm).2.1⟩) (mxs σ x0 low) (mys σ y0 low) (by omega) (by omega)
  rw [decide_eq_true (by omega : mxs σ x0 low < R), decide_eq_true (by omega : mys σ y0 low < R),
    cnt_erase σ hℓG] at g1
  refine ⟨low ++ top, ℓ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, lowL_nodup σ M _, (glist_spec σ o ho'.1 ho'.2 G').1, ?_⟩
    · rw [List.mem_append, hlowm, htopm, hG'm]
      rintro (h | h)
      · omega
      · exact h.2.2 rfl
    · intro a ha b hb' hab; subst hab
      rw [hlowm] at ha; rw [htopm, hG'm] at hb'; omega
  · intro m
    rw [List.mem_cons, List.mem_append, hlowm, htopm, hG'm]
    constructor
    · rintro (rfl | h | h)
      exacts [((hGm _).1 hℓG).1, h.1, h.1]
    · intro hm
      by_cases e : m = ℓ
      · exact Or.inl e
      · have := hle m hm
        have := rank_two (hM m hm)
        right; by_cases hr : (σ m).rank < R
        · exact Or.inl ⟨hm, by omega, hr⟩
        · exact Or.inr ⟨hm, by omega, e⟩
  · obtain ⟨m, hm, hmℓ⟩ : ∃ m ∈ M, m ≠ ℓ := by
      by_contra hcon; push Not at hcon
      have : M ⊆ {ℓ} := fun m hm => mem_singleton.2 (hcon m hm)
      have := card_le_card this; simp at this; omega
    intro hnil
    have : m ∈ low ++ top := by
      rw [List.mem_append, hlowm, htopm, hG'm]
      have := hle m hm; have := rank_two (hM m hm)
      by_cases hr : (σ m).rank < R
      · exact Or.inl ⟨hm, by omega, hr⟩
      · exact Or.inr ⟨hm, by omega, hmℓ⟩
    rw [hnil] at this; simp at this
  · rw [mxs_append, hℓR]; exact g2
  · rw [mys_append, hℓR]; exact g3
  · intro hy
    rw [Kf_append]
    have : needP (dec (cnt σ G) (tyOf (σ ℓ))) (tyOf (σ ℓ)) = 6 := by
      rw [← cnt_erase σ hℓG]
      refine needP_six _ _ ?_
      by_contra hcon
      push Not at hcon
      have : mys σ y0 (low ++ top) < R := by
        rw [mys_lt]
        refine ⟨by omega, fun m hm => ?_⟩
        rw [List.mem_append, hlowm, htopm] at hm
        rcases hm with hm | hm
        · have : (σ m).c ≤ (σ m).rank := le_max_left _ _
          omega
        · have h1 : 1 ≤ cnt σ G' (tyOf (σ m)) := (cnt_pos σ).2 ⟨m, hm, rfl⟩
          have h2 : (tyOf (σ m)).isC = false := by simpa using hcon _ h1
          rw [← ((hG'm m).1 hm).2.1]
          exact (c_lt_iff (σ m)).2 h2
      rw [hℓR] at hy; omega
    linarith
  · intro _ hc
    rw [Kf_append]
    have := needP_ge (dec (cnt σ G) (tyOf (σ ℓ))) (tyOf (σ ℓ))
    rw [hc] at this; simp at this; linarith
  · intro _ hc
    rw [Kf_append]
    have := needP_ge (dec (cnt σ G) (tyOf (σ ℓ))) (tyOf (σ ℓ))
    rw [hc] at this; simp at this; linarith

end Order

/-! ## Joins at a vertex of `J` -/

section Tree

variable (T : RTree V) (col : V → Bool)

/-- A nonunit member with its profile. -/
def MemOK (σ : V → Sl) (nA nB : V → ℕ) (x : V) : Prop :=
  Good (σ x) ∧ 2 ≤ nA x ∧ Prof T.par col (T.desc x) x ((σ x).lenX (nA x)) ((σ x).lenY (nB x))

/-- `6(A + B) + p` of a member. -/
def cost (σ : V → Sl) (nA nB : V → ℕ) (x : V) : ℤ := 6 * ((nA x + nB x : ℕ) : ℤ) + (σ x).price

theorem le_mxs (σ : V → Sl) (L : List V) (x : ℕ) : x ≤ mxs σ x L := by
  induction L generalizing x with
  | nil => exact le_rfl
  | cons m L ih => exact (le_max_left _ _).trans (ih _)

theorem le_mys (σ : V → Sl) (L : List V) (y : ℕ) : y ≤ mys σ y L := by
  induction L generalizing y with
  | nil => exact le_rfl
  | cons m L ih => exact (le_max_left _ _).trans (ih _)

theorem lin_of_len {a c k P : ℕ} {s : Bool} (hc : 1 ≤ c) (hk : 1 ≤ k)
    (h : P + (if s then 1 else 0) = a) : Sl.len a c s k = P + c * k := by
  have := len_pos a c s hc hk; omega

theorem exists_P (a : ℕ) (s : Bool) (ha : 1 ≤ a) : ∃ P, P + (if s then 1 else 0) = a :=
  ⟨a - (if s then 1 else 0), Nat.sub_add_cancel (by split_ifs <;> omega)⟩

/-- Joining a list of nonunit members one by one (arc Lemma 2 each time). -/
theorem fold (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {H : ℕ → ℕ}
    (hHm : Monotone H) (hHc : ∀ u b, u ≤ b → b - u < H b - H u + 2) (σ : V → Sl)
    (nA nB : V → ℕ) :
    ∀ (L : List V) (W : Finset V) (P Q x y : ℕ), W ⊆ memb T u → L.Nodup →
      (∀ m ∈ L, m ∈ memb T u ∧ m ∉ W ∧ MemOK T col σ nA nB m) → 1 ≤ x → 1 ≤ y →
      LinReq (par := T.par) (col := col) (piece T u W) u H P Q x y →
      ∃ P' Q', LinReq (par := T.par) (col := col) (piece T u (W ∪ L.toFinset)) u H P' Q'
          (mxs σ x L) (mys σ y L) ∧
        6 * ((P' + Q' + mxs σ x L + mys σ y L : ℕ) : ℤ) + Kf σ x y L =
          6 * ((P + Q + x + y : ℕ) : ℤ) + (L.map (cost σ nA nB)).sum := by
  intro L
  induction L with
  | nil =>
    intro W P Q x y _ _ _ _ _ hpre
    exact ⟨P, Q, by simpa [mxs, mys] using hpre, by simp [Kf, mxs, mys]⟩
  | cons m L ih =>
    intro W P Q x y hW hnd hL hx hy hpre
    obtain ⟨hmM, hmW, hg, hA, hp⟩ := hL m List.mem_cons_self
    obtain ⟨hP0, hP1, hpx, hcx, hd⟩ := memb_data T col hcol hW hmM hmW
    have hc1 : 1 ≤ (σ m).c := hg.1.1
    have hd1 : 1 ≤ (σ m).d := hg.1.2.1
    have hst := step_lin (par := T.par) (col := col) ⟨hP0, hP1, hpx, hcx, hd⟩ hHm hHc hx hpre hc1
      hA hp
    set e1 := (σ m).sd && decide (x < (σ m).d) with he1
    set e2 := (σ m).sc && decide (y < (σ m).c) with he2
    obtain ⟨P1, hP1e⟩ := exists_P (P + x + nB m) e1 (by omega)
    obtain ⟨Q1, hQ1e⟩ := exists_P (Q + y + nA m) e2 (by omega)
    have hlin : LinPre (par := T.par) (col := col) (piece T u (insert m W)) u H P1 Q1
        (max x (σ m).d) (max y (σ m).c) := by
      intro q Z hZ
      obtain ⟨pos, hpos⟩ := hst q Z
      rw [piece_insert]
      rw [lin_of_len (le_max_of_le_left hx) hZ hP1e, lin_of_len (le_max_of_le_left hy) hZ hQ1e]
        at hpos
      exact ⟨pos, hpos⟩
    obtain ⟨hnm, hnd'⟩ := List.nodup_cons.1 hnd
    have hL' : ∀ m' ∈ L, m' ∈ memb T u ∧ m' ∉ insert m W ∧ MemOK T col σ nA nB m' := by
      intro m' hm'
      obtain ⟨a1, a2, a3⟩ := hL m' (List.mem_cons_of_mem _ hm')
      refine ⟨a1, ?_, a3⟩
      rw [mem_insert]
      rintro (rfl | h)
      exacts [hnm hm', a2 h]
    obtain ⟨P', Q', h1, h2⟩ := ih (insert m W) P1 Q1 _ _ (insert_subset hmM hW) hnd' hL'
      (le_max_of_le_left hx) (le_max_of_le_left hy) hlin.req
    refine ⟨P', Q', ?_, ?_⟩
    · have : W ∪ (m :: L).toFinset = insert m W ∪ L.toFinset := by
        rw [List.toFinset_cons, union_insert, insert_union]
      rw [this]; exact h1
    · simp only [mxs, mys, Kf, List.map_cons, List.sum_cons] at h2 ⊢
      have hP1' : (P1 : ℤ) + b2z e1 = P + x + nB m := by
        unfold b2z; split_ifs at hP1e ⊢ <;> omega
      have hQ1' : (Q1 : ℤ) + b2z e2 = Q + y + nA m := by
        unfold b2z; split_ifs at hQ1e ⊢ <;> omega
      simp only [cr, cost, ← he1, ← he2] at h2 ⊢
      push_cast at h2 ⊢
      linarith

theorem enH_le_id (en : Bool) (b : ℕ) : enH en b ≤ b := by
  have := enH_le en b; simpa [enH] using this

/-- The last join: Lemma 2 with the allowance conversion, or the ordinary available join. -/
theorem final_join (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) (en : Bool)
    (σ : V → Sl) (nA nB : V → ℕ) {W : Finset V} (hW : W ⊆ memb T u) {m : V}
    (hmM : m ∈ memb T u) (hmW : m ∉ W) (hok : MemOK T col σ nA nB m) {P Q x y : ℕ} (hx : 1 ≤ x)
    (hpre : LinReq (par := T.par) (col := col) (piece T u W) u (enH en) P Q x y) :
    Prof T.par col (piece T u (insert m W)) u ((leg (fin (σ m) x y en)).lenX (P + x + nB m))
      ((leg (fin (σ m) x y en)).lenY (Q + y + nA m)) := by
  obtain ⟨hg, hA, hp⟩ := hok
  obtain ⟨hP0, hP1, hpx, hcx, hd⟩ := memb_data T col hcol hW hmM hmW
  have jd : JoinData (par := T.par) (col := col) (piece T u W) (T.desc m) u m :=
    ⟨hP0, hP1, hpx, hcx, hd⟩
  rw [piece_insert]
  have key : Prof T.par col (piece T u W ∪ T.desc m) u ((fin (σ m) x y en).lenX (P + x + nB m))
      ((fin (σ m) x y en).lenY (Q + y + nA m)) := by
    by_cases hcy : (σ m).c ≤ y
    · intro q Z _
      obtain ⟨pos, hpos⟩ := step_lin jd (enH_mono en) (enH_cond en) hx hpre hg.1.1 hA hp q Z
      refine ⟨pos, hpos.mono ?_ ?_⟩
      · simp only [fin, hcy, ↓reduceIte, Sl.lenX, le_refl]
      · simp only [fin, hcy, ↓reduceIte, Sl.lenY]
        have := allow_conv en Z (Q + y + nA m) (max y (σ m).c)
          ((σ m).sc && decide (y < (σ m).c))
        rw [max_eq_left hcy] at this ⊢; exact this
    · have := final_av jd (enH_mono en) (enH_le_id en) hx hpre hg.1.1 hA hp
      simp only [fin, hcy, ↓reduceIte]
      rwa [max_eq_right (by omega : y + 1 ≤ (σ m).c)] at this
  intro q Z hqZ
  obtain ⟨pos, hpos⟩ := key q Z hqZ
  exact ⟨pos, hpos.mono (leg_lenX _ _ _) (leg_lenY _ _ _)⟩

theorem fin_good (m : Sl) (hg : Good m) (x y : ℕ) (en : Bool) (hx : 1 ≤ x) :
    Good (leg (fin m x y en)) := by
  obtain ⟨⟨h1, h2, -⟩, hn⟩ := hg
  simp only [Sl.IsUnit] at hn
  have hc : 1 ≤ (fin m x y en).c ∧ m.d ≤ (fin m x y en).c := by
    unfold fin; split_ifs <;> exact ⟨le_max_of_le_left hx, le_max_right _ _⟩
  have hd : 1 ≤ (fin m x y en).d ∧ m.c ≤ (fin m x y en).d := by
    unfold fin; split_ifs with h
    · exact ⟨by simp, by simp; omega⟩
    · exact ⟨h1, le_rfl⟩
  refine ⟨leg_legal _ hc.1 hd.1, ?_⟩
  simp only [Sl.IsUnit, leg]
  omega

/-- The run of a prefix list `L` and a last member `ℓ` after a linear prefix. -/
theorem run_core (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) (en : Bool)
    (σ : V → Sl) (nA nB : V → ℕ) {W : Finset V} (hW : W ⊆ memb T u) {L : List V} {ℓ : V}
    (hnd : (ℓ :: L).Nodup) (hL : ∀ m ∈ ℓ :: L, m ∈ memb T u ∧ m ∉ W ∧ MemOK T col σ nA nB m)
    {P Q x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hpre : LinReq (par := T.par) (col := col) (piece T u W) u (enH en) P Q x y) :
    ∃ X Y, Prof T.par col (piece T u (W ∪ (ℓ :: L).toFinset)) u
        ((leg (fin (σ ℓ) (mxs σ x L) (mys σ y L) en)).lenX X)
        ((leg (fin (σ ℓ) (mxs σ x L) (mys σ y L) en)).lenY Y) ∧
      6 * ((X + Y : ℕ) : ℤ) + Kf σ x y L = 6 * ((P + Q + x + y : ℕ) : ℤ) +
        (L.map (cost σ nA nB)).sum + 6 * ((nA ℓ + nB ℓ : ℕ) : ℤ) := by
  obtain ⟨hℓL, hnd'⟩ := List.nodup_cons.1 hnd
  obtain ⟨P', Q', h1, h2⟩ := fold T col hcol u (enH_mono en) (enH_cond en) σ nA nB L W P Q x y hW
    hnd' (fun m hm => hL m (List.mem_cons_of_mem _ hm)) hx hy hpre
  obtain ⟨hℓM, hℓW, hℓok⟩ := hL ℓ List.mem_cons_self
  have hW' : W ∪ L.toFinset ⊆ memb T u := union_subset hW fun m hm =>
    (hL m (List.mem_cons_of_mem _ (List.mem_toFinset.1 hm))).1
  have hℓW' : ℓ ∉ W ∪ L.toFinset := by
    rw [mem_union, List.mem_toFinset]; tauto
  have hf := final_join T col hcol u en σ nA nB hW' hℓM hℓW' hℓok
    (le_trans hx (le_mxs σ L x)) h1
  refine ⟨P' + mxs σ x L + nB ℓ, Q' + mys σ y L + nA ℓ, ?_, ?_⟩
  · have : W ∪ (ℓ :: L).toFinset = insert ℓ (W ∪ L.toFinset) := by
      rw [List.toFinset_cons, union_insert]
    rw [this]; exact hf
  · push_cast at h2 ⊢; linarith

end Tree

/-! ## Starts: the unit chain, the continuation, the marker -/

section Starts

variable (T : RTree V) (col : V → Bool)

/-- A unit chain is a linear prefix of slopes `(1, 1)`, the excluded pair through `PathAlt`. -/
theorem chain_req (u : V) {ex en : Bool} {W : Finset V} {X0 Y0 : ℕ}
    (h : Chain T col ex u W X0 Y0 en) :
    LinReq (par := T.par) (col := col) (piece T u W) u (enH en) X0 Y0 1 1 := by
  intro q Z hZ
  by_cases hs : ex = true ∧ q = 0 ∧ Z = {2}
  · obtain ⟨hex, rfl, rfl⟩ := hs
    rcases h.2 hex with ⟨pos, hp⟩ | ⟨hY, pos, hp, hsec, hsum⟩
    · exact Or.inl ⟨pos, by simpa using hp⟩
    · refine Or.inr ⟨rfl, rfl, by simp; omega, by simp; omega, pos, ?_, hsec, ?_⟩
      · simpa [add_assoc] using hp
      · intro v hv hvu; have := hsum v hv hvu; simp; omega
  · obtain ⟨pos, hp⟩ := h.1 q Z ⟨hZ, fun hex hq => hs ⟨hex, hq⟩⟩
    exact Or.inl ⟨pos, by simpa using hp⟩

/-- A vertex of the member's colour class opposite to the member, inside `piece u {x}`. -/
theorem exists_mid (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {u x : V}
    (hx : x ∈ memb T u) : ∃ w ∈ piece T u {x}, col w = col u ∧ w ≠ u := by
  obtain ⟨-, -, hpx, hcx, -⟩ := memb_data T col hcol (empty_subset _) hx (notMem_empty x)
  obtain ⟨v, hv, hvx, hcv⟩ := exists_gch T col hcol ((mem_memb T).1 hx).2
  have hD := RTree.desc_piece (T := T) col hcol x
  have hw := hD.par_mem v hv hvx
  have hc := hD.par_col v hv hvx
  refine ⟨T.par v, (mem_piece T).2 (Or.inr ⟨x, mem_singleton_self x, hw⟩), ?_, ?_⟩
  · exact bool3 (by rw [← hcv]; exact hc) (Ne.symm hcx)
  · intro e
    exact disjoint_left.1 (disj_short T hx) ((mem_shortT T).2 (Or.inl rfl)) (e ▸ hw)

/-- The first member through the continuation charge (cut l.120–135): a linear prefix with the
member's slopes transposed. -/
theorem cont_start (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {forced : Bool}
    {a b : ℕ} (hc : Cont T col u (fun _ => True) forced a b) (σ : V → Sl) (nA nB : V → ℕ)
    {m : V} (hm : m ∈ memb T u) (hok : MemOK T col σ nA nB m) :
    ∃ P1 Q1, LinReq (par := T.par) (col := col) (piece T u {m}) u (enH false) P1 Q1 (σ m).d
        (σ m).c ∧
      6 * ((P1 + Q1 + (σ m).d + (σ m).c : ℕ) : ℤ) + cr (σ m) 0 0 =
        6 * ((a + b : ℕ) : ℤ) + cost σ nA nB m := by
  obtain ⟨hg, hA, hp⟩ := hok
  have hP := hc m hm trivial (σ m) (nA m) (nB m) hg.1
    (ProfOn.mono hp (fun _ _ _ => trivial) (fun _ => le_rfl) (fun _ => le_rfl))
  have hc1 : 1 ≤ (σ m).c := hg.1.1
  have hd1 : 1 ≤ (σ m).d := hg.1.2.1
  have h2 : 2 ≤ a + nB m := by
    obtain ⟨w, hw, hcw, hwu⟩ := exists_mid T col hcol hm
    obtain ⟨pos, hpos⟩ := hP 0 ∅ trivial
    have := hpos.two_le hw hcw hwu
    simpa [Sl.swap, Sl.lenX, Sl.len] using this
  obtain ⟨P1, hP1⟩ := exists_P (a + nB m) (σ m).sd (by omega)
  obtain ⟨Q1, hQ1⟩ := exists_P (b + nA m) (σ m).sc (by omega)
  refine ⟨P1, Q1, fun q Z hZ => Or.inl ?_, ?_⟩
  · obtain ⟨pos, hpos⟩ := hP q Z trivial
    refine ⟨pos, hpos.mono ?_ ?_⟩
    · show Sl.len (a + nB m) (σ m).d (σ m).sd #Z ≤ _
      rw [lin_of_len hd1 hZ hP1]
    · show Sl.len (b + nA m) (σ m).c (σ m).sc #Z ≤ _
      rw [lin_of_len hc1 hZ hQ1]
      exact le_allow _ _ _
  · have e1 : (P1 : ℤ) + b2z (σ m).sd = a + nB m := by unfold b2z; split_ifs at hP1 ⊢ <;> omega
    have e2 : (Q1 : ℤ) + b2z (σ m).sc = b + nA m := by unfold b2z; split_ifs at hQ1 ⊢ <;> omega
    simp only [cr, cost, max_eq_right (Nat.zero_le _), decide_eq_true (by omega : 0 < (σ m).d),
      decide_eq_true (by omega : 0 < (σ m).c), Bool.and_true]
    push_cast
    linarith

/-- `markerLast` for a member given by its zero-guard placements (`source/cut/proof.tex`
l.242–252). -/
theorem markerLast_gen (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    {W : Finset V} {X0 Y0 : ℕ} (hW : W ⊆ memb T u) (h : Marker T.par col (piece T u W) u X0 Y0)
    {x : V} (hx : x ∈ memb T u) (hxW : x ∉ W) {A' B' : ℕ}
    (hp : ∀ q, ∃ p, FitQ T.par col (T.desc x) x q ∅ A' B' p) (hA : 2 ≤ A') :
    Concl.Y.Holds T.par col (piece T u (insert x W)) u (X0 + 1 + B') (Y0 + 1 + A') := by
  obtain ⟨hP0, hP1, hpx, hcx, hd⟩ := memb_data T col hcol hW hx hxW
  intro q Z hZ
  subst hZ
  obtain ⟨p0, y, hy, h0, hsec, hsum⟩ := h q
  obtain ⟨p1, h1⟩ := hp (Y0 - y)
  show ∃ pos, FitQ T.par col (piece T u (insert x W)) u q ∅ (X0 + 1 + B') (Y0 + 1 + A' - 1) pos
  rw [piece_insert]
  refine glue_tr hP0 hP1 hpx hcx hd h0 h1 y (q + X0 + 1) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (fun v hv hc => ⟨hsec v hv hc, ?_⟩) (fun v hv hc => ?_)
    (fun v hv hvu => ⟨by have := (hsum v hv hvu).2; omega, (hsum v hv hvu).1⟩)
    (by simp) (by simp) (by simp)
  · have := h0.lt2 v hv hc; omega
  · by_cases hvu : v = u
    · rw [hvu, h0.root]; omega
    · have := h0.mid v hv hc hvu; omega

/-- The marker branch of a single `(1, 2)` or `(1, 2*)` (zero l.256–264): output `(2(*), 2)` at
bases `(X₀ + 1 + B, Y₀ + A)`. -/
theorem marker_branch (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) {ex : Bool}
    {W : Finset V} (hW : W ⊆ memb T u) {X0 Y0 : ℕ} (h : Chain T col ex u W X0 Y0 false)
    (hmark : Marker T.par col (piece T u W) u X0 Y0) (σ : V → Sl) (nA nB : V → ℕ) {m : V}
    (hmM : m ∈ memb T u) (hmW : m ∉ W) (hok : MemOK T col σ nA nB m) (hc : (σ m).c = 1)
    (hd : (σ m).d = 2) :
    Prof T.par col (piece T u (insert m W)) u (Sl.len (X0 + 1 + nB m) 2 (σ m).sd)
      (Sl.len (Y0 + nA m) 2 false) := by
  obtain ⟨hg, hA, hp⟩ := hok
  intro q Z _
  rcases Z.eq_empty_or_nonempty with rfl | hZ
  · have hz := markerLast_gen T col hcol u hW hmark hmM hmW (A' := nA m) (B' := nB m)
      (fun q => by
        obtain ⟨p, hp'⟩ := hp q ∅ trivial
        exact ⟨p, by simpa [Sl.lenX, Sl.lenY, Sl.len] using hp'⟩) hA
    obtain ⟨pos, hpos⟩ := hz q ∅ rfl
    refine ⟨pos, hpos.mono ?_ ?_⟩ <;> simp [Sl.len] <;> omega
  · obtain ⟨hP0, hP1, hpx, hcx, hd'⟩ := memb_data T col hcol hW hmM hmW
    obtain ⟨pos, hpos⟩ := step_lin (par := T.par) (col := col) ⟨hP0, hP1, hpx, hcx, hd'⟩
      (enH_mono false) (enH_cond false) le_rfl (chain_req T col u h) hg.1.1 hA hp q Z
    rw [← piece_insert] at hpos
    have hk := hZ.card_pos
    have hconv := allow_conv false Z (Y0 + 1 + nA m) (max 1 (σ m).c)
      ((σ m).sc && decide (1 < (σ m).c))
    refine ⟨pos, hpos.mono ?_ (hconv.trans ?_)⟩
    · simp [hd]
    · simp only [hc, max_self, Sl.len, Bool.not_false, Bool.true_and, decide_eq_true hk,
        ↓reduceIte, Bool.false_and, Bool.false_eq_true]
      omega

theorem swap_good (m : Sl) (h : Good m) : Good m.swap := by
  obtain ⟨c, d, sc, sd⟩ := m
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hn⟩ := h
  simp only [Sl.swap, Sl.rank, Sl.IsUnit, Good, Sl.Legal] at *
  refine ⟨⟨h2, h1, fun hs => ?_, fun hs => ?_, fun a b => ?_⟩, by omega⟩
  · obtain ⟨e, f⟩ := h4 hs; exact ⟨by rw [max_comm]; exact e, f⟩
  · obtain ⟨e, f⟩ := h3 hs; exact ⟨by rw [max_comm]; exact e, f⟩
  · obtain ⟨e, f⟩ := h5 b a; exact ⟨f, e⟩

theorem price_swap (m : Sl) : m.swap.price ≤ m.price + 2 := by
  obtain ⟨c, d, sc, sd⟩ := m
  simp only [Sl.swap, Sl.price, Sl.gam, Sl.rank, max_comm d c]
  cases sc <;> cases sd <;> simp <;> split_ifs <;> omega

end Starts

/-! ## The two interfaces of `SFInd.lean` -/

section Interfaces

variable (T : RTree V) (col : V → Bool)

theorem sum_cost_list (σ : V → Sl) (nA nB : V → ℕ) (M : Finset V) (L : List V) (hL : L.Nodup)
    (hm : ∀ m, m ∈ L ↔ m ∈ M) :
    ∑ x ∈ M, (6 * ((nA x + nB x : ℕ) : ℤ) + (σ x).price) = (L.map (cost σ nA nB)).sum := by
  have : L.toFinset = M := by ext m; rw [List.mem_toFinset, hm]
  rw [← this, List.sum_toFinset _ hL]; rfl

theorem chain_nonunits_proof (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    {ex en : Bool} {W : Finset V} {X0 Y0 : ℕ} (hW : W ⊆ memb T u) (h : Chain T col ex u W X0 Y0 en)
    (N : Finset V) (hN : N ⊆ memb T u) (hNW : Disjoint N W) (hN0 : N.Nonempty)
    (σ : V → Sl) (nA nB : V → ℕ) (hσ : ∀ x ∈ N, (σ x).Legal ∧ ¬ (σ x).IsUnit ∧ 2 ≤ nA x ∧
      Prof T.par col (T.desc x) x ((σ x).lenX (nA x)) ((σ x).lenY (nB x)))
    (sp : ℤ) (hsp : (∀ x, N = {x} → (σ x).c = 1 → (σ x).d = 2 →
        (if (σ x).sd then 2 else 1) ≤ sp ∨ (en = false ∧ Marker T.par col (piece T u W) u X0 Y0))
      ∧ 0 ≤ sp) :
    ∃ (X Y : ℕ) (τ : Sl), τ.Legal ∧ ¬ τ.IsUnit ∧
      Prof T.par col (piece T u (W ∪ N)) u (τ.lenX X) (τ.lenY Y) ∧
      6 * ((X + Y : ℕ) : ℤ) + τ.price ≤ 6 * ((X0 + Y0 : ℕ) : ℤ) + 12 +
        ∑ x ∈ N, (6 * ((nA x + nB x : ℕ) : ℤ) + (σ x).price) + 2 + (if en then 2 else 0) + sp := by
  have hreq := chain_req T col u h
  have hgood : ∀ m ∈ N, m ∈ memb T u ∧ m ∉ W ∧ MemOK T col σ nA nB m := fun m hm =>
    ⟨hN hm, disjoint_left.1 hNW hm, ⟨(hσ m hm).1, (hσ m hm).2.1⟩, (hσ m hm).2.2.1,
      (hσ m hm).2.2.2⟩
  by_cases hN2 : 2 ≤ #N
  · obtain ⟨Lp, ℓ, hnd, hmem, -, hxR, hyR, h6, hV, h1⟩ :=
      order_ok σ N (fun m hm => (hgood m hm).2.2.1) hN2 1 1 le_rfl le_rfl
    obtain ⟨X, Y, hprof, heq⟩ := run_core T col hcol u en σ nA nB hW hnd
      (fun m hm => hgood m ((hmem m).1 hm)) le_rfl le_rfl hreq
    have hℓ := (hgood ℓ ((hmem ℓ).1 List.mem_cons_self)).2.2.1
    have hfg := fin_good (σ ℓ) hℓ (mxs σ 1 Lp) (mys σ 1 Lp) en (le_mxs σ Lp 1)
    refine ⟨X, Y, _, hfg.1, hfg.2, ?_, ?_⟩
    · have : (ℓ :: Lp).toFinset = N := by ext m; rw [List.mem_toFinset, hmem]
      rwa [this] at hprof
    · have hp := fin_price (σ ℓ) hℓ.1 hℓ.2 (le_mxs σ Lp 1) (le_mys σ Lp 1) hxR hyR en _ h6 hV h1
      rw [sum_cost_list σ nA nB N _ hnd hmem]
      simp only [List.map_cons, List.sum_cons, cost] at heq ⊢
      push_cast at heq ⊢
      have := hsp.2
      linarith
  · obtain ⟨m, rfl⟩ : ∃ m, N = {m} := card_eq_one.1 (by have := hN0.card_pos; omega)
    obtain ⟨hmM, hmW, hok⟩ := hgood m (mem_singleton_self m)
    have hWm : W ∪ {m} = insert m W := by rw [union_comm, insert_eq]
    rw [sum_singleton, hWm]
    by_cases hspec : (σ m).c = 1 ∧ (σ m).d = 2 ∧ ¬ ((if (σ m).sd then 2 else 1) ≤ sp)
    · obtain ⟨hen, hmark⟩ := (hsp.1 m rfl hspec.1 hspec.2.1).resolve_left hspec.2.2
      subst hen
      have hprof := marker_branch T col hcol u hW h hmark σ nA nB hmM hmW hok hspec.1 hspec.2.1
      have hl := hok.1.1
      refine ⟨X0 + 1 + nB m, Y0 + nA m, ⟨2, 2, (σ m).sd, false⟩, ?_, by simp [Sl.IsUnit], hprof, ?_⟩
      · simp [Sl.Legal, Sl.rank]
      · obtain ⟨hc, hd, -⟩ := hspec
        generalize σ m = s at hl hc hd ⊢
        obtain ⟨c, d, sc, sd⟩ := s
        simp only at hc hd ⊢
        subst hc hd
        have hsc : sc = false := by
          cases sc
          · rfl
          · have := hl.2.2.1 rfl; simp [Sl.rank] at this
        subst hsc
        cases sd <;> simp [Sl.price, Sl.gam, Sl.rank] <;> push_cast <;> linarith [hsp.2]
    · obtain ⟨X, Y, hprof, heq⟩ := run_core T col hcol u en σ nA nB hW (L := []) (ℓ := m)
        (List.nodup_singleton m) (fun m' hm' => by
          rw [List.mem_singleton] at hm'; subst hm'; exact ⟨hmM, hmW, hok⟩) le_rfl le_rfl hreq
      have hfg := fin_good (σ m) hok.1 1 1 en le_rfl
      refine ⟨X, Y, _, hfg.1, hfg.2, ?_, ?_⟩
      · have : W ∪ [m].toFinset = insert m W := by
          ext v; simp only [mem_union, List.mem_toFinset, List.mem_singleton, mem_insert]; tauto
        rw [this] at hprof; exact hprof
      · have hp := fin_single (σ m) hok.1.1 hok.1.2 en
        have hx : (if (σ m).c = 1 ∧ (σ m).d = 2 then (if (σ m).sd then 2 else 1) else 0 : ℤ) ≤ sp := by
          by_cases h1 : (σ m).c = 1 ∧ (σ m).d = 2
          · rw [if_pos h1]
            by_contra hc
            exact hspec ⟨h1.1, h1.2, hc⟩
          · rw [if_neg h1]; exact hsp.2
        simp only [mxs, mys, Kf, List.map_nil, List.sum_nil] at heq hp
        push_cast at heq ⊢
        linarith

theorem cont_nonunits_proof (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V)
    {forced : Bool} {a b : ℕ} (hc : Cont T col u (fun _ => True) forced a b)
    (hm : (memb T u).Nonempty) (σ : V → Sl) (nA nB : V → ℕ)
    (hσ : ∀ x ∈ memb T u, (σ x).Legal ∧ ¬ (σ x).IsUnit ∧
      2 ≤ nA x ∧ Prof T.par col (T.desc x) x ((σ x).lenX (nA x)) ((σ x).lenY (nB x))) :
    ∃ (X Y : ℕ) (τ : Sl), τ.Legal ∧ ¬ τ.IsUnit ∧
      Prof T.par col (piece T u (memb T u)) u (τ.lenX X) (τ.lenY Y) ∧
      6 * ((X + Y : ℕ) : ℤ) + τ.price ≤ 6 * ((a + b : ℕ) : ℤ) +
        ∑ x ∈ memb T u, (6 * ((nA x + nB x : ℕ) : ℤ) + (σ x).price) + 2 := by
  have hgood : ∀ m ∈ memb T u, MemOK T col σ nA nB m := fun m hm =>
    ⟨⟨(hσ m hm).1, (hσ m hm).2.1⟩, (hσ m hm).2.2.1, (hσ m hm).2.2.2⟩
  by_cases hM2 : 2 ≤ #(memb T u)
  · obtain ⟨Lp, ℓ, hnd, hmem, hne, hxR, hyR, h6, hV, h1⟩ :=
      order_ok σ (memb T u) (fun m hm => (hgood m hm).1) hM2 0 0 (Nat.zero_le _) (Nat.zero_le _)
    obtain ⟨m1, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hm1 : m1 ∈ memb T u := (hmem m1).1 (by simp)
    obtain ⟨P1, Q1, hreq, hid⟩ := cont_start T col hcol u hc σ nA nB hm1 (hgood m1 hm1)
    have hnd3 := hnd
    rw [List.nodup_cons, List.nodup_cons] at hnd3
    have hnd' : (ℓ :: rest).Nodup :=
      List.nodup_cons.2 ⟨fun h => hnd3.1 (List.mem_cons_of_mem _ h), hnd3.2.2⟩
    have hsub : ∀ m ∈ ℓ :: rest, m ∈ ℓ :: m1 :: rest := by
      intro m hm
      rcases List.mem_cons.1 hm with e | e
      · rw [e]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)
    have hdist : ∀ m ∈ ℓ :: rest, m ∉ ({m1} : Finset V) := by
      intro m hm e
      rw [mem_singleton] at e
      subst e
      rcases List.mem_cons.1 hm with e | e
      · exact hnd3.1 (e ▸ List.mem_cons_self)
      · exact hnd3.2.1 e
    have hL : ∀ m ∈ ℓ :: rest, m ∈ memb T u ∧ m ∉ ({m1} : Finset V) ∧ MemOK T col σ nA nB m :=
      fun m hm => ⟨(hmem m).1 (hsub m hm), hdist m hm, hgood m ((hmem m).1 (hsub m hm))⟩
    obtain ⟨X, Y, hprof, heq⟩ := run_core T col hcol u false σ nA nB
      (singleton_subset_iff.2 hm1) hnd' hL (hgood m1 hm1).1.1.2.1 (hgood m1 hm1).1.1.1 hreq
    have hℓ := (hgood ℓ ((hmem ℓ).1 List.mem_cons_self)).1
    have hx1 : 1 ≤ mxs σ (σ m1).d rest := le_trans (hgood m1 hm1).1.1.2.1 (le_mxs σ rest _)
    have hy1 : 1 ≤ mys σ (σ m1).c rest := le_trans (hgood m1 hm1).1.1.1 (le_mys σ rest _)
    have hfg := fin_good (σ ℓ) hℓ (mxs σ (σ m1).d rest) (mys σ (σ m1).c rest) false hx1
    simp only [mxs, mys, Kf, max_eq_right (Nat.zero_le _)] at hxR hyR h6 hV h1
    refine ⟨X, Y, _, hfg.1, hfg.2, ?_, ?_⟩
    · have : {m1} ∪ (ℓ :: rest).toFinset = memb T u := by
        ext m
        rw [mem_union, mem_singleton, List.mem_toFinset]
        refine ⟨fun h => (hmem m).1 ?_, fun h => ?_⟩
        · rcases h with rfl | h
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.1 h with rfl | h
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
        · rcases List.mem_cons.1 ((hmem m).2 h) with rfl | h
          · exact Or.inr List.mem_cons_self
          · rcases List.mem_cons.1 h with rfl | h
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem _ h)
      rw [this] at hprof; exact hprof
    · have hp := fin_price (σ ℓ) hℓ.1 hℓ.2 hx1 hy1 hxR hyR false _ h6 hV h1
      rw [sum_cost_list σ nA nB _ _ hnd hmem]
      simp only [List.map_cons, List.sum_cons, cost] at heq hid ⊢
      push_cast at heq hid hp ⊢
      linarith
  · obtain ⟨m, hmM⟩ : ∃ m, memb T u = {m} := card_eq_one.1 (by have := hm.card_pos; omega)
    have hm1 : m ∈ memb T u := by rw [hmM]; exact mem_singleton_self m
    obtain ⟨hg, hA, hp⟩ := hgood m hm1
    have hP := hc m hm1 trivial (σ m) (nA m) (nB m) hg.1
      (ProfOn.mono hp (fun _ _ _ => trivial) (fun _ => le_rfl) (fun _ => le_rfl))
    have hs := swap_good (σ m) hg
    refine ⟨a + nB m, b + nA m, (σ m).swap, hs.1, hs.2, by rw [hmM]; exact hP, ?_⟩
    rw [hmM, sum_singleton]
    have := price_swap (σ m)
    push_cast
    linarith

end Interfaces

end Prices

end SevenFifths
