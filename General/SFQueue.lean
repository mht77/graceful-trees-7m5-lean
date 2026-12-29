import SFQueueCore

/-!
# The queue estimate `2F ≤ n - μ`

`source/zero/proof.tex` (1), proved in `source/cut/proof.tex` l.41–64 from the queue of
`source/deeper/proof.tex` Lemmas 2–3. The tree side of `qgreedy2`: on each side `A`,
`F ≤ |A| - p_A` with `p_A` the links starting in `A`; one link per mark.
-/

open Finset PairedSurplus

namespace SevenFifths

section QueueTree2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Links for the queue with right singles: `w` a grandchild of `u` whose children are leaves, and
`w` has at most one child, or `u` has at most two children, all leaves except the middle vertex;
pairwise vertex-disjoint. -/
structure LM2 (T : RTree V) (M : Finset (V × V)) : Prop where
  gch : ∀ l ∈ M, l.2 ∈ T.gch l.1
  low : ∀ l ∈ M, ∀ x ∈ T.ch l.2, T.ch x = ∅
  allowed : ∀ l ∈ M, #(T.ch l.2) ≤ 1 ∨
    (#(T.ch l.1) ≤ 2 ∧ ∀ x ∈ T.ch l.1, x ≠ T.par l.2 → T.ch x = ∅)
  inj1 : ∀ l ∈ M, ∀ l' ∈ M, l.1 = l'.1 → l = l'
  inj2 : ∀ l ∈ M, ∀ l' ∈ M, l.2 = l'.2 → l = l'
  disj : ∀ l ∈ M, ∀ l' ∈ M, l.1 ≠ l'.2

variable (T : RTree V) (A : Finset V) (M : Finset (V × V))

/-- In the pair of the link `l` the lower end goes second unless it has two children or more
(the reversals of `source/deeper/proof.tex` l.53–57 and `source/cut/proof.tex` l.50–53); the
block of the child of the root keeps the natural order (initial convention, deeper l.69–72). -/
def qPx2 (l : V × V) : Prop := #(T.ch l.2) ≤ 1 ∨ (l.1 ≠ T.root ∧ T.par l.1 = T.root)

instance : DecidablePred (qPx2 T) := fun l => by unfold qPx2; infer_instance

/-- Offset of a vertex inside its block. -/
def qoff2 (u : V) : ℕ :=
  if ∃ l ∈ M, (l.1 = u ∧ ¬ qPx2 T l) ∨ (l.2 = u ∧ qPx2 T l) then 1 else 0

variable {T A M}

theorem link_spec2 (hM : LM2 T M) {l : V × V} (hl : l ∈ M) :
    l.2 ≠ T.root ∧ T.par l.2 ≠ T.root ∧ T.par (T.par l.2) = l.1 := by
  have h := hM.gch l hl
  simp only [RTree.gch, RTree.ch, mem_biUnion, mem_filter, mem_univ, true_and] at h
  obtain ⟨c, ⟨hc, hcp⟩, h2, h2p⟩ := h
  subst h2p
  exact ⟨h2, hc, hcp⟩

theorem link_col2 (hA : ∀ v, v ≠ T.root → (T.par v ∈ A ↔ v ∉ A)) (hM : LM2 T M)
    {l : V × V} (hl : l ∈ M) : (l.1 ∈ A ↔ l.2 ∈ A) ∧ (T.par l.2 ∈ A ↔ l.2 ∉ A) := by
  obtain ⟨h1, h2, h3⟩ := link_spec2 hM hl
  have a := hA l.2 h1
  have b := hA (T.par l.2) h2
  rw [h3] at b
  tauto

theorem qoff2_fst (hM : LM2 T M) {l : V × V} (hl : l ∈ M) :
    qoff2 T M l.1 = if qPx2 T l then 0 else 1 := by
  unfold qoff2
  by_cases hp : qPx2 T l
  · rw [if_pos hp, if_neg]
    rintro ⟨l', hl', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rw [hM.inj1 l' hl' l hl h1] at h2; exact h2 hp
    · exact hM.disj l hl l' hl' h1.symm
  · rw [if_neg hp, if_pos ⟨l, hl, Or.inl ⟨rfl, hp⟩⟩]

theorem qoff2_snd (hM : LM2 T M) {l : V × V} (hl : l ∈ M) :
    qoff2 T M l.2 = if qPx2 T l then 1 else 0 := by
  unfold qoff2
  by_cases hp : qPx2 T l
  · rw [if_pos hp, if_pos ⟨l, hl, Or.inr ⟨rfl, hp⟩⟩]
  · rw [if_neg hp, if_neg]
    rintro ⟨l', hl', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact hM.disj l' hl' l hl h1
    · rw [hM.inj2 l' hl' l hl h1] at h2; exact hp h2

theorem qoff2_none {u : V} (h : ∀ l ∈ M, l.1 ≠ u ∧ l.2 ≠ u) : qoff2 T M u = 0 := by
  unfold qoff2
  rw [if_neg]
  rintro ⟨l, hl, ⟨h1, -⟩ | ⟨h1, -⟩⟩
  · exact (h l hl).1 h1
  · exact (h l hl).2 h1

theorem qoff2_le (u : V) : qoff2 T M u ≤ 1 := by unfold qoff2; split_ifs <;> omega

theorem qtop_snd2 (hM : LM2 T M) {l : V × V} (hl : l ∈ M) : qtop T M l.2 = l.1 := by
  unfold qtop; rw [if_pos ⟨l, hl, rfl⟩]; exact (link_spec2 hM hl).2.2

theorem qtop_fst2 (hM : LM2 T M) {l : V × V} (hl : l ∈ M) : qtop T M l.1 = l.1 :=
  qtop_of fun l' hl' h => hM.disj l hl l' hl' h.symm

theorem qtop_mem2 (hA : ∀ v, v ≠ T.root → (T.par v ∈ A ↔ v ∉ A)) (hM : LM2 T M)
    {u : V} (hu : u ∈ A) : qtop T M u ∈ qGs A M := by
  by_cases h : ∃ l ∈ M, l.2 = u
  · obtain ⟨l, hl, rfl⟩ := h
    rw [qtop_snd2 hM hl, mem_qGs]
    exact ⟨(link_col2 hA hM hl).1.2 hu, fun l' hl' h' => hM.disj l hl l' hl' h'.symm⟩
  · push Not at h
    rw [qtop_of h, mem_qGs]
    exact ⟨hu, h⟩

theorem qoff2_lt (hM : LM2 T M) (u : V) : qoff2 T M u < qσ M (qtop T M u) := by
  by_cases h : ∃ l ∈ M, l.2 = u
  · obtain ⟨l, hl, rfl⟩ := h
    rw [qtop_snd2 hM hl, qσ_fst hl]; have := qoff2_le (T := T) (M := M) l.2; omega
  · push Not at h
    rw [qtop_of h]
    by_cases h' : ∃ l ∈ M, l.1 = u
    · obtain ⟨l, hl, rfl⟩ := h'
      rw [qσ_fst hl]; have := qoff2_le (T := T) (M := M) l.1; omega
    · push Not at h'
      rw [qoff2_none fun l hl => ⟨h' l hl, h l hl⟩]; exact qσ_pos u

theorem qoff2_inj (hM : LM2 T M) {u u' : V} (ht : qtop T M u = qtop T M u')
    (ho : qoff2 T M u = qoff2 T M u') : u = u' := by
  by_cases h : ∃ l ∈ M, l.2 = u <;> by_cases h' : ∃ l ∈ M, l.2 = u'
  · obtain ⟨l, hl, rfl⟩ := h
    obtain ⟨l', hl', rfl⟩ := h'
    rw [qtop_snd2 hM hl, qtop_snd2 hM hl'] at ht
    rw [hM.inj1 l hl l' hl' ht]
  · obtain ⟨l, hl, rfl⟩ := h
    push Not at h'
    rw [qtop_snd2 hM hl, qtop_of h'] at ht
    subst ht
    rw [qoff2_snd hM hl, qoff2_fst hM hl] at ho
    split_ifs at ho
  · obtain ⟨l', hl', rfl⟩ := h'
    push Not at h
    rw [qtop_snd2 hM hl', qtop_of h] at ht
    subst ht
    rw [qoff2_snd hM hl', qoff2_fst hM hl'] at ho
    split_ifs at ho
  · push Not at h h'
    rwa [qtop_of h, qtop_of h'] at ht

end QueueTree2

section Queue2

variable {V : Type*} [Fintype V] [DecidableEq V]


/-- Lemma `queue` of `source/deeper/proof.tex` with the links of `LM2`: with `r` links starting in
the side `A`, the surplus `|A| - r` is achievable (`LA + LB - 1` is the largest label). -/
theorem queue2 (T : RTree V) (hleaf : #(T.ch T.root) = 1) (A : Finset V)
    (hA : ∀ v, v ≠ T.root → (T.par v ∈ A ↔ v ∉ A)) {M : Finset (V × V)}
    (hM : LM2 T M) :
    ∃ (pos : V → ℕ) (LA LB : ℕ),
      (∀ v w, (v ∈ A ↔ w ∈ A) → pos v = pos w → v = w) ∧
      (∀ v ∈ A, pos v < LA) ∧ (∀ v, v ∉ A → pos v < LB) ∧
      (∀ v w, v ≠ T.root → w ≠ T.root → pos v + pos (T.par v) = pos w + pos (T.par w) → v = w) ∧
      LA + LB + #(M.filter (·.1 ∈ A)) ≤ Fintype.card V + #A := by
  obtain ⟨c0, hc0⟩ := card_eq_one.1 hleaf
  have hc0r : c0 ≠ T.root ∧ T.par c0 = T.root := by
    have : c0 ∈ T.ch T.root := by rw [hc0]; exact mem_singleton_self _
    simpa [RTree.ch] using this
  have hch0 : ∀ v, v ≠ T.root → T.par v = T.root → v = c0 := by
    intro v hv hpv
    have : v ∈ T.ch T.root := by simp [RTree.ch, hv, hpv]
    rw [hc0] at this; exact mem_singleton.1 this
  have hmemch : ∀ {u v : V}, v ∈ T.ch u ↔ v ≠ T.root ∧ T.par v = u := by
    intro u v; simp [RTree.ch]
  obtain ⟨S, hS⟩ : ∃ S : Finset V, ∀ v, v ∈ S ↔ v ∉ A ∧ v ≠ T.root :=
    ⟨univ.filter fun v => v ∉ A ∧ v ≠ T.root, fun v => by simp⟩
  have hparS : ∀ b ∈ S, T.par b ∈ A := fun b hb => (hA b ((hS b).1 hb).2).2 ((hS b).1 hb).1
  obtain ⟨g0, hg0⟩ : ∃ g0 : V, g0 = if T.root ∈ A then T.root else c0 := ⟨_, rfl⟩
  have hg0G : g0 ∈ qGs A M := by
    rw [mem_qGs]
    by_cases hr : T.root ∈ A
    · rw [hg0, if_pos hr]
      exact ⟨hr, fun l hl h => (link_spec2 hM hl).1 h⟩
    · rw [hg0, if_neg hr]
      refine ⟨by have := hA c0 hc0r.1; rw [hc0r.2] at this; tauto, fun l hl h => ?_⟩
      have := (link_spec2 hM hl).2.1
      rw [h] at this; exact this hc0r.2
  have hexc : ∀ v ∈ A, v ≠ T.root → T.par v = T.root → v = g0 ∧ T.root ∉ A := by
    intro v hv hvr hpv
    have hr : T.root ∉ A := by have := hA v hvr; rw [hpv] at this; tauto
    rw [hg0, if_neg hr]
    exact ⟨hch0 v hvr hpv, hr⟩
  set N := Fintype.card V with hN
  have hNpos : 0 < N := Fintype.card_pos_iff.2 ⟨c0⟩
  obtain ⟨e, he, heinj⟩ : ∃ e : V → ℕ, (∀ v, e v < N) ∧ ∀ v w, e v = e w → v = w :=
    ⟨fun v => (Fintype.equivFin V v : ℕ), fun v => (Fintype.equivFin V v).isLt,
      fun v w h => (Fintype.equivFin V).injective (Fin.ext h)⟩
  obtain ⟨rem, hrem⟩ : ∃ rem : V → ℕ, ∀ b, rem b =
      if qconn T M b then N + e b else if qoff2 T M (T.par b) = 1 then 2 * N + e b else e b :=
    ⟨_, fun _ => rfl⟩
  have hremlt : ∀ b, rem b < 3 * N := by
    intro b; have := he b; rw [hrem]; split_ifs <;> omega
  obtain ⟨grp, hgrp⟩ : ∃ grp : V → V, ∀ b, grp b = qtop T M (T.par b) := ⟨_, fun _ => rfl⟩
  have hgrpG : ∀ b ∈ S, grp b ∈ qGs A M := fun b hb => by
    rw [hgrp]; exact qtop_mem2 hA hM (hparS b hb)
  have hkeyS : ∀ b ∈ S, T.key (grp b) < T.key b := by
    intro b hb
    have hbr := ((hS b).1 hb).2
    have h1 := T.key_lt b hbr
    rw [hgrp]
    by_cases h : ∃ l ∈ M, l.2 = T.par b
    · obtain ⟨l, hl, hl2⟩ := h
      rw [← hl2, qtop_snd2 hM hl]
      obtain ⟨a1, a2, a3⟩ := link_spec2 hM hl
      have := T.key_lt _ a1
      have := T.key_lt _ a2
      rw [a3] at this
      rw [← hl2] at h1
      omega
    · push Not at h; rw [qtop_of h]; exact h1
  have hGr : ∀ t ∈ qGs A M, t ≠ g0 → t ≠ T.root := by
    intro t ht htg htr
    have : T.root ∈ A := htr ▸ (mem_qGs.1 ht).1
    rw [hg0, if_pos this] at htg; exact htg htr
  obtain ⟨K, hKR, hK0⟩ := T.exists_key (fun v => v ∈ S ∨ (v ∈ qGs A M ∧ v ≠ g0))
    (fun v => if v ∈ A then T.par v else grp v) (fun v => if v ∈ A then e v else rem v) (3 * N)
    (by
      rintro v (hv | ⟨hv, hvg⟩)
      · rw [if_neg ((hS v).1 hv).1]; exact hkeyS v hv
      · rw [if_pos (mem_qGs.1 hv).1]; exact T.key_lt v (hGr v hv hvg))
  have hKS : ∀ b ∈ S, K b = (K (grp b) + 1) * (3 * N) + rem b := by
    intro b hb
    rw [hKR b (Or.inl hb), if_neg ((hS b).1 hb).1, if_neg ((hS b).1 hb).1]
  have hKG : ∀ t ∈ qGs A M, t ≠ g0 → K t = (K (T.par t) + 1) * (3 * N) + e t := by
    intro t ht htg
    have htA := (mem_qGs.1 ht).1
    rw [hKR t (Or.inr ⟨ht, htg⟩), if_pos htA, if_pos htA]
  have hKg0 : K g0 = 0 := by
    apply hK0
    rintro (h | ⟨-, h⟩)
    · exact ((hS g0).1 h).1 (mem_qGs.1 hg0G).1
    · exact h rfl
  have hL : 1 ≤ 3 * N := by omega
  have hdivS : ∀ b ∈ S, K b / (3 * N) = K (grp b) + 1 ∧ K b % (3 * N) = rem b := fun b hb => by
    rw [hKS b hb]; exact divmod_aux (hremlt b)
  have hdivG : ∀ t ∈ qGs A M, t ≠ g0 → K t / (3 * N) = K (T.par t) + 1 ∧ K t % (3 * N) = e t :=
    fun t ht htg => by rw [hKG t ht htg]; exact divmod_aux (by have := he t; omega)
  have hKGpos : ∀ t ∈ qGs A M, t ≠ g0 → 3 * N ≤ K t := by
    intro t ht htg
    rw [hKG t ht htg]
    have := Nat.le_mul_of_pos_left (3 * N) (show 0 < K (T.par t) + 1 by omega)
    omega
  have hKlt : ∀ b ∈ S, K (grp b) < K b := by
    intro b hb
    rw [hKS b hb]
    have := Nat.le_mul_of_pos_right (K (grp b) + 1) hL
    omega
  have hconn : ∀ b ∈ S, qconn T M b → ∃ l ∈ M, T.par l.2 = b ∧ T.par b = l.1 ∧ grp b = l.1 ∧
      l.1 ∈ A ∧ l.2 ∈ A := by
    rintro b hb ⟨l, hl, rfl⟩
    obtain ⟨a1, a2, a3⟩ := link_spec2 hM hl
    have hc := link_col2 hA hM hl
    have h2 : l.2 ∈ A := by have := ((hS _).1 hb).1; tauto
    refine ⟨l, hl, rfl, a3, ?_, hc.1.2 h2, h2⟩
    rw [hgrp, a3, qtop_fst2 hM hl]
  have hconn1 : ∀ b ∈ S, ∀ b' ∈ S, qconn T M b → qconn T M b' → grp b = grp b' → b = b' := by
    intro b hb b' hb' hc hc' hg
    obtain ⟨l, hl, rfl, -, h1, -⟩ := hconn b hb hc
    obtain ⟨l', hl', rfl, -, h1', -⟩ := hconn b' hb' hc'
    rw [h1, h1'] at hg
    rw [hM.inj1 l hl l' hl' hg]
  have hlinkc : ∀ l ∈ M, ∀ l' ∈ M, T.par l.2 = T.par l'.2 → l = l' := by
    intro l hl l' hl' h
    apply hM.inj1 l hl l' hl'
    rw [← (link_spec2 hM hl).2.2, ← (link_spec2 hM hl').2.2, h]
  have hgrpmem : ∀ b ∈ S, ∀ l ∈ M, grp b = l.1 → T.par b = l.1 ∨ T.par b = l.2 := by
    intro b hb l hl hg
    rw [hgrp] at hg
    by_cases h : ∃ l' ∈ M, l'.2 = T.par b
    · obtain ⟨l', hl', h2⟩ := h
      rw [← h2, qtop_snd2 hM hl'] at hg
      rw [hM.inj1 l' hl' l hl hg] at h2
      exact Or.inr h2.symm
    · push Not at h; rw [qtop_of h] at hg; exact Or.inl hg
  -- an item at offset one that is not a connector is a leaf
  have hR1 : ∀ b ∈ S, ¬ qconn T M b → qoff2 T M (T.par b) = 1 → T.ch b = ∅ := by
    intro b hb hnc ho
    unfold qoff2 at ho
    split_ifs at ho with h
    obtain ⟨l, hl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
    · have hb' : b ∈ T.ch l.1 := hmemch.2 ⟨((hS b).1 hb).2, h1.symm⟩
      have hbc : b ≠ T.par l.2 := fun h => hnc ⟨l, hl, h.symm⟩
      rcases hM.allowed l hl with h3 | h3
      · exact absurd (Or.inl h3) h2
      · exact h3.2 b hb' hbc
    · exact hM.low l hl b (hmemch.2 ⟨((hS b).1 hb).2, h1.symm⟩)
  obtain ⟨lo, hlo⟩ : ∃ lo : V → ℕ, ∀ b, lo b = if qconn T M b then 0 else qoff2 T M (T.par b) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : V → ℕ, ∀ b, w b = if qconn T M b then 2 else 1 := ⟨_, fun _ => rfl⟩
  obtain ⟨kids, hkids⟩ : ∃ kids : V → Finset V, ∀ b, kids b = (T.ch b).filter (· ∈ qGs A M) :=
    ⟨_, fun _ => rfl⟩
  have hmemkids : ∀ {b t}, t ∈ kids b ↔ t ≠ T.root ∧ T.par t = b ∧ t ∈ qGs A M := by
    intro b t; rw [hkids, mem_filter, hmemch]; tauto
  have hrem_c : ∀ b, qconn T M b → rem b = N + e b := fun b h => by rw [hrem, if_pos h]
  have hrem_1 : ∀ b, ¬ qconn T M b → qoff2 T M (T.par b) = 1 → rem b = 2 * N + e b :=
    fun b h h' => by rw [hrem, if_neg h, if_pos h']
  have hrem_0 : ∀ b, ¬ qconn T M b → qoff2 T M (T.par b) ≠ 1 → rem b = e b :=
    fun b h h' => by rw [hrem, if_neg h, if_neg h']
  have hsameK : ∀ b ∈ S, ∀ b' ∈ S, grp b = grp b' → K b < K b' → rem b < rem b' := by
    intro b hb b' hb' hg hlt
    rw [hKS b hb, hKS b' hb', hg] at hlt
    omega
  have hkid0 : ∀ b ∈ S, ∀ t ∈ kids b, t ≠ g0 := by
    intro b hb t ht htg
    obtain ⟨htr, htp, -⟩ := hmemkids.1 ht
    by_cases hr : T.root ∈ A
    · rw [hg0, if_pos hr] at htg; exact htr htg
    · rw [hg0, if_neg hr] at htg
      rw [htg, hc0r.2] at htp
      exact ((hS b).1 hb).2 htp.symm
  have hKkid : ∀ b ∈ S, ∀ t ∈ kids b, K b + 1 ≤ K t := by
    intro b hb t ht
    obtain ⟨-, htp, htG⟩ := hmemkids.1 ht
    have := (hdivG t htG (hkid0 b hb t ht)).1
    rw [htp] at this
    have := Nat.div_le_self (K t) (3 * N)
    omega
  have hKinjS : Set.InjOn K S := by
    intro b hb b' hb' h
    have h1 := (hdivS b (mem_coe.1 hb)).2
    have h2 := (hdivS b' (mem_coe.1 hb')).2
    rw [h, h2, hrem, hrem] at h1
    have := he b; have := he b'
    apply heinj
    split_ifs at h1 <;> omega
  have hKinjG : Set.InjOn K (qGs A M) := by
    intro t ht t' ht' h
    have ht := mem_coe.1 ht
    have ht' := mem_coe.1 ht'
    by_cases htg : t = g0 <;> by_cases ht'g : t' = g0
    · rw [htg, ht'g]
    · have := hKGpos t' ht' ht'g; rw [htg, hKg0] at h; omega
    · have := hKGpos t ht htg; rw [ht'g, hKg0] at h; omega
    · have h1 := (hdivG t ht htg).2
      rw [h, (hdivG t' ht' ht'g).2] at h1
      exact heinj _ _ h1.symm
  obtain ⟨y, D, ny, hy, hyinj, hD, hpp, hii, hpi, hny0, hcnt⟩ :=
    qgreedy2 S K (qGs A M) K (qσ M) (qoff2 T M) grp lo w kids (if T.root ∈ A then 0 else 1)
    hKinjS hKinjG
    hgrpG
    (fun b _ t ht => (hmemkids.1 ht).2.2)
    (by
      intro b hb b' hb' hlt
      have := Nat.div_le_div_right (c := 3 * N) hlt.le
      rw [(hdivS b hb).1, (hdivS b' hb').1] at this
      omega)
    (fun b hb t ht => by have := hKkid b hb t ht; have := hKlt b hb; omega)
    (by
      intro b hb b' hb' hlt t ht t' ht'
      by_contra hle
      have := Nat.div_le_div_right (c := 3 * N) (not_lt.1 hle)
      obtain ⟨-, htp, htG⟩ := hmemkids.1 ht
      obtain ⟨-, ht'p, ht'G⟩ := hmemkids.1 ht'
      rw [(hdivG t htG (hkid0 b hb t ht)).1, (hdivG t' ht'G (hkid0 b' hb' t' ht')).1, htp,
        ht'p] at this
      omega)
    (fun b _ => by rw [hw]; split_ifs <;> omega)
    (by
      intro b hb
      rw [hlo, hw]
      split_ifs with hc
      · obtain ⟨l, hl, -, -, hg, -⟩ := hconn b hb hc
        rw [hg, qσ_fst hl]
      · rw [hgrp]; have := qoff2_lt (T := T) hM (T.par b); omega)
    (by
      intro b hb b' hb' hg hlt
      have hr := hsameK b hb b' hb' hg hlt
      have h1 := qoff2_le (T := T) (M := M) (T.par b)
      have h2 := qoff2_le (T := T) (M := M) (T.par b')
      have he1 := he b
      have he2 := he b'
      rw [hlo, hlo, hw]
      by_cases hc : qconn T M b
      · have hc' : ¬ qconn T M b' := fun hc' => by
          have := hconn1 b hb b' hb' hc hc' hg; subst this; omega
        rw [hrem_c b hc] at hr
        by_cases ho' : qoff2 T M (T.par b') = 1
        · rw [if_pos hc, if_pos hc, if_neg hc', ho']
        · rw [hrem_0 b' hc' ho'] at hr; omega
      · by_cases ho : qoff2 T M (T.par b) = 1
        · rw [hrem_1 b hc ho] at hr
          by_cases hc' : qconn T M b'
          · rw [hrem_c b' hc'] at hr; omega
          · by_cases ho' : qoff2 T M (T.par b') = 1
            · rw [if_neg hc, if_neg hc, if_neg hc', ho, ho']
            · rw [hrem_0 b' hc' ho'] at hr; omega
        · rw [if_neg hc, if_neg hc]; split_ifs <;> omega)
    (by
      intro b hb hw2 b' hb' b'' hb'' hg' hg'' hlt' hlt'' hne b0 hb0 hlt0
      have hc : qconn T M b := by by_contra hc; rw [hw, if_neg hc] at hw2; omega
      obtain ⟨l, hl, hlb, hpb, hgb, hl1A, -⟩ := hconn b hb hc
      -- the items after the connector sit at offset one
      have hoff1 : ∀ b1 ∈ S, grp b1 = grp b → K b < K b1 →
          ¬ qconn T M b1 ∧ qoff2 T M (T.par b1) = 1 := by
        intro b1 hb1 hg1 hlt1
        have hr := hsameK b hb b1 hb1 hg1.symm hlt1
        rw [hrem_c b hc] at hr
        have hc1 : ¬ qconn T M b1 := fun hc1 => by
          have := hconn1 b hb b1 hb1 hc hc1 hg1.symm; subst this; omega
        refine ⟨hc1, ?_⟩
        by_contra ho
        rw [hrem_0 b1 hc1 ho] at hr; have := he b1; omega
      obtain ⟨hc', ho'⟩ := hoff1 b' hb' hg' hlt'
      obtain ⟨hc'', ho''⟩ := hoff1 b'' hb'' hg'' hlt''
      have hm' := hgrpmem b' hb' l hl (hg'.trans hgb)
      have hm'' := hgrpmem b'' hb'' l hl (hg''.trans hgb)
      have hbr := ((hS b).1 hb).2
      have hb'r := ((hS b').1 hb').2
      have hb''r := ((hS b'').1 hb'').2
      by_cases hp : qPx2 T l
      · have hf := qoff2_fst hM hl
        rw [if_pos hp] at hf
        have hp' : T.par b' = l.2 := by
          rcases hm' with h | h
          · rw [h, hf] at ho'; omega
          · exact h
        have hp'' : T.par b'' = l.2 := by
          rcases hm'' with h | h
          · rw [h, hf] at ho''; omega
          · exact h
        have h2 : 1 < #(T.ch l.2) := by
          have hsub : ({b', b''} : Finset V) ⊆ T.ch l.2 := by
            intro x hx
            rcases mem_insert.1 hx with rfl | hx
            · exact hmemch.2 ⟨hb'r, hp'⟩
            · rw [mem_singleton.1 hx]; exact hmemch.2 ⟨hb''r, hp''⟩
          have := card_le_card hsub
          rw [card_pair hne] at this; omega
        have hexc' : l.1 ≠ T.root ∧ T.par l.1 = T.root := by
          rcases hp with h | h
          · omega
          · exact h
        have hleafs := ((hM.allowed l hl).resolve_left (by omega)).2
        have hg0b : grp b = g0 := hgb.trans (hexc l.1 hl1A hexc'.1 hexc'.2).1
        -- every earlier item lies in the first group, before the connector
        have hgb0 : grp b0 = g0 := by
          by_contra hg0
          have h1 := hKS b0 hb0
          have h2 := hKS b hb
          rw [hg0b, hKg0] at h2
          have := hKGpos (grp b0) (hgrpG b0 hb0) hg0
          have := Nat.mul_le_mul_right (3 * N) (show 2 ≤ K (grp b0) + 1 by omega)
          have := hremlt b
          omega
        have hr0 := hsameK b0 hb0 b hb (hgb0.trans hg0b.symm) hlt0
        rw [hrem_c b hc] at hr0
        have hc0 : ¬ qconn T M b0 := fun hc0 => by
          have := hconn1 b0 hb0 b hb hc0 hc (hgb0.trans hg0b.symm); subst this; omega
        have ho0 : qoff2 T M (T.par b0) ≠ 1 := fun ho0 => by
          rw [hrem_1 b0 hc0 ho0] at hr0; have := he b; omega
        have hpb0 : T.par b0 = l.1 := by
          rcases hgrpmem b0 hb0 l hl ((hgb0.trans hg0b.symm).trans hgb) with h | h
          · exact h
          · exfalso; rw [h, qoff2_snd hM hl, if_pos hp] at ho0; exact ho0 rfl
        have hleaf0 : T.ch b0 = ∅ :=
          hleafs b0 (hmemch.2 ⟨((hS b0).1 hb0).2, hpb0⟩) (fun h => hc0 ⟨l, hl, h.symm⟩)
        rw [hkids, hleaf0, filter_empty]
      · exfalso
        have hs := qoff2_snd hM hl
        rw [if_neg hp] at hs
        have hp' : T.par b' = l.1 := by
          rcases hm' with h | h
          · exact h
          · rw [h, hs] at ho'; omega
        have hp'' : T.par b'' = l.1 := by
          rcases hm'' with h | h
          · exact h
          · rw [h, hs] at ho''; omega
        have hall := ((hM.allowed l hl).resolve_left (fun h => hp (Or.inl h))).1
        have hsub : ({b, b', b''} : Finset V) ⊆ T.ch l.1 := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hmemch.2 ⟨hbr, hpb⟩
          · exact hmemch.2 ⟨hb'r, hp'⟩
          · exact hmemch.2 ⟨hb''r, hp''⟩
        have h3 : #({b, b', b''} : Finset V) = 3 := by
          rw [card_insert_of_notMem, card_pair hne]
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩
        have := card_le_card hsub
        omega)
    (fun t _ => by unfold qσ; split_ifs <;> omega)
    (by
      intro b hb hlo1
      by_cases hc : qconn T M b
      · rw [hlo, if_pos hc] at hlo1; omega
      · rw [hlo, if_neg hc] at hlo1
        rw [hkids, hR1 b hb hc hlo1, filter_empty])
    (by
      intro t ht
      have := qoff2_lt (T := T) hM t
      rw [qtop_of (mem_qGs.1 ht).2] at this
      exact ⟨this, qoff2_le t⟩)
  have hXg0 : gx (qGs A M) K (qσ M) D g0 = 0 := by
    unfold gx
    rw [hKg0]
    have h2 : D.filter (fun t' => K t' ≤ 0) = ∅ := by
      apply filter_false_of_mem
      intro t ht
      obtain ⟨b, hb, htb⟩ := hD t ht
      have := hKkid b hb t htb
      omega
    rw [h2]
    simp
  have hoffg0 : T.root ∉ A → qoff2 T M g0 = 0 := by
    intro hr
    rw [hg0, if_neg hr]
    by_cases h : ∃ l ∈ M, l.1 = c0
    · obtain ⟨l, hl, rfl⟩ := h
      rw [qoff2_fst hM hl, if_pos (show qPx2 T l from Or.inr hc0r)]
    · push Not at h
      apply qoff2_none
      intro l hl
      refine ⟨h l hl, fun h2 => ?_⟩
      have := (link_spec2 hM hl).2.1
      rw [h2] at this
      exact this hc0r.2
  obtain ⟨pos, hpos⟩ : ∃ pos : V → ℕ, ∀ v, pos v = if v ∈ A then
      gx (qGs A M) K (qσ M) D (qtop T M v) + qoff2 T M v else if v = T.root then 0 else y v :=
    ⟨_, fun _ => rfl⟩
  have hcls : ∀ v, v ≠ T.root →
      (∃ b ∈ S, ∃ ee < w b, pos v + pos (T.par v) =
          gx (qGs A M) K (qσ M) D (grp b) + lo b + ee + y b ∧
        ((v = b ∧ ee = (if qconn T M b then qoff2 T M (T.par b) else 0)) ∨
          (∃ l ∈ M, l.2 = v ∧ T.par v = b ∧ ee = qoff2 T M v))) ∨
      (∃ b ∈ S, ∃ t ∈ kids b, pos v + pos (T.par v) =
          y b + gx (qGs A M) K (qσ M) D t + qoff2 T M t ∧ v = t) ∨
      (pos v + pos (T.par v) = 0 ∧ T.par v = T.root ∧ v ∈ A) := by
    intro v hvr
    by_cases hv : v ∈ A
    · by_cases hnt : ∃ l ∈ M, l.2 = v
      · obtain ⟨l, hl, rfl⟩ := hnt
        left
        have hcA : T.par l.2 ∉ A := by have := (link_col2 hA hM hl).2; tauto
        have hcS : T.par l.2 ∈ S := (hS _).2 ⟨hcA, (link_spec2 hM hl).2.1⟩
        refine ⟨T.par l.2, hcS, qoff2 T M l.2, ?_, ?_, Or.inr ⟨l, hl, rfl, rfl, rfl⟩⟩
        · rw [hw, if_pos ⟨l, hl, rfl⟩]; have := qoff2_le (T := T) (M := M) l.2; omega
        · rw [hpos l.2, if_pos hv, hpos (T.par l.2), if_neg hcA, if_neg (link_spec2 hM hl).2.1,
            qtop_snd2 hM hl, hlo, if_pos ⟨l, hl, rfl⟩, hgrp, (link_spec2 hM hl).2.2,
            qtop_fst2 hM hl]
          omega
      · push Not at hnt
        have hvG : v ∈ qGs A M := mem_qGs.2 ⟨hv, hnt⟩
        have hpA : T.par v ∉ A := by have := hA v hvr; tauto
        by_cases hpr : T.par v = T.root
        · right; right
          refine ⟨?_, hpr, hv⟩
          obtain ⟨hvg, hr⟩ := hexc v hv hvr hpr
          rw [hpos v, if_pos hv, hpos (T.par v), if_neg hpA, if_pos hpr, qtop_of hnt, hvg, hXg0,
            hoffg0 hr]
        · right; left
          refine ⟨T.par v, (hS _).2 ⟨hpA, hpr⟩, v, hmemkids.2 ⟨hvr, rfl, hvG⟩, ?_, rfl⟩
          rw [hpos v, if_pos hv, hpos (T.par v), if_neg hpA, if_neg hpr, qtop_of hnt]
          omega
    · left
      have hvS : v ∈ S := (hS v).2 ⟨hv, hvr⟩
      refine ⟨v, hvS, if qconn T M v then qoff2 T M (T.par v) else 0, ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
      · rw [hw]; have := qoff2_le (T := T) (M := M) (T.par v); split_ifs <;> omega
      · rw [hpos v, if_neg hv, if_neg hvr, hpos (T.par v), if_pos (hparS v hvS), hlo, hgrp]
        split_ifs <;> omega
  have hy1 : ∀ b ∈ S, T.root ∉ A → 1 ≤ y b := by
    intro b hb hr; have := (hy b hb).1; rw [if_neg hr] at this; exact this
  refine ⟨pos, ∑ t ∈ qGs A M, qσ M t + #D, ny, ?_, ?_, ?_, ?_, ?_⟩
  · intro v w hvw h
    by_cases hv : v ∈ A
    · have hw' : w ∈ A := hvw.1 hv
      rw [hpos, hpos, if_pos hv, if_pos hw'] at h
      have htv := qtop_mem2 hA hM hv
      have htw := qtop_mem2 hA hM hw'
      have hov := qoff2_lt (T := T) hM v
      have how := qoff2_lt (T := T) hM w
      rcases lt_trichotomy (K (qtop T M v)) (K (qtop T M w)) with hl | hl | hl
      · have := gx_lt (σ := qσ M) (D := D) htv hl; omega
      · exact qoff2_inj hM (hKinjG htv htw hl) (by
          rw [hKinjG htv htw hl] at h; omega)
      · have := gx_lt (σ := qσ M) (D := D) htw hl; omega
    · have hw' : w ∉ A := fun h' => hv (hvw.2 h')
      rw [hpos, hpos, if_neg hv, if_neg hw'] at h
      by_cases hvr : v = T.root <;> by_cases hwr : w = T.root
      · rw [hvr, hwr]
      · rw [if_pos hvr, if_neg hwr] at h
        have := hy1 w ((hS w).2 ⟨hw', hwr⟩) (hvr ▸ hv); omega
      · rw [if_neg hvr, if_pos hwr] at h
        have := hy1 v ((hS v).2 ⟨hv, hvr⟩) (hwr ▸ hw'); omega
      · rw [if_neg hvr, if_neg hwr] at h
        have hvS := (hS v).2 ⟨hv, hvr⟩
        have hwS := (hS w).2 ⟨hw', hwr⟩
        exact hyinj v hvS w hwS h
  · intro v hv
    rw [hpos, if_pos hv]
    have := gx_top (κ := K) (σ := qσ M) (D := D) (qtop_mem2 hA hM hv)
    have := qoff2_lt (T := T) hM v
    omega
  · intro v hv
    rw [hpos, if_neg hv]
    split_ifs with hvr
    · have := hny0; rw [if_neg (hvr ▸ hv)] at this; omega
    · exact (hy v ((hS v).2 ⟨hv, hvr⟩)).2
  · intro v w hvr hwr hsum
    rcases hcls v hvr with ⟨b, hb, ee, hee, hs, hv⟩ | ⟨b, hb, t, ht, hs, hvt⟩ | ⟨hs, hpv, hvA⟩ <;>
      rcases hcls w hwr with ⟨b', hb', ee', hee', hs', hw⟩ | ⟨b', hb', t', ht', hs', hwt⟩ |
        ⟨hs', hpw, hwA⟩
    · obtain ⟨rfl, rfl⟩ := hpp b hb b' hb' ee hee ee' hee' (by rw [← hs, ← hs', hsum])
      rcases hv with ⟨rfl, hee1⟩ | ⟨l, hl, rfl, hpb, hee1⟩ <;>
        rcases hw with ⟨rfl, hee2⟩ | ⟨l', hl', rfl, hpb', hee2⟩
      · rfl
      · exfalso
        rw [if_pos ⟨l', hl', hpb'⟩, ← hpb', (link_spec2 hM hl').2.2, qoff2_fst hM hl'] at hee1
        rw [qoff2_snd hM hl'] at hee2
        split_ifs at hee1 hee2 <;> omega
      · exfalso
        rw [if_pos ⟨l, hl, hpb⟩, ← hpb, (link_spec2 hM hl).2.2, qoff2_fst hM hl] at hee2
        rw [qoff2_snd hM hl] at hee1
        split_ifs at hee1 hee2 <;> omega
      · rw [hlinkc l hl l' hl' (hpb.trans hpb'.symm)]
    · exact absurd (hs.symm.trans (hsum.trans hs')) (hpi b hb ee hee b' hb' t' ht')
    · exfalso
      have := hy1 b hb (hexc w hwA hwr hpw).2
      omega
    · exact absurd (hs'.symm.trans (hsum.symm.trans hs)) (hpi b' hb' ee' hee' b hb t ht)
    · rw [hvt, hwt]; exact hii b hb b' hb' t ht t' ht' (by rw [← hs, ← hs', hsum])
    · exfalso
      have := hy1 b hb (hexc w hwA hwr hpw).2
      omega
    · exfalso
      have := hy1 b' hb' (hexc v hvA hvr hpv).2
      omega
    · exfalso
      have := hy1 b' hb' (hexc v hvA hvr hpv).2
      omega
    · rw [hch0 v hvr hpv, hch0 w hwr hpw]
  · set r := #(M.filter (·.1 ∈ A)) with hr
    have hσ : ∑ t ∈ qGs A M, qσ M t = #(qGs A M) + r := by
      have h1 : ∑ t ∈ qGs A M, qσ M t =
          ∑ t ∈ qGs A M, (1 + if ∃ l ∈ M, l.1 = t then 1 else 0) := by
        refine sum_congr rfl fun t _ => ?_
        unfold qσ; split_ifs <;> rfl
      rw [h1, sum_add_distrib, ← card_eq_sum_ones, sum_boole, Nat.cast_id]
      congr 1
      rw [hr]
      have : (qGs A M).filter (fun t => ∃ l ∈ M, l.1 = t) = (M.filter (·.1 ∈ A)).image Prod.fst := by
        ext t
        simp only [mem_filter, mem_image, mem_qGs]
        constructor
        · rintro ⟨⟨htA, -⟩, l, hl, rfl⟩
          exact ⟨l, ⟨hl, htA⟩, rfl⟩
        · rintro ⟨l, ⟨hl, hlA⟩, rfl⟩
          exact ⟨⟨hlA, fun l' hl' h => hM.disj l hl l' hl' h.symm⟩, l, hl, rfl⟩
      rw [this, card_image_of_injOn]
      intro l hl l' hl' h
      exact hM.inj1 l (mem_filter.1 hl).1 l' (mem_filter.1 hl').1 h
    have hAc : #A = #(qGs A M) + r := by
      have h1 := card_filter_add_card_filter_not (s := A) (fun u => ∀ l ∈ M, l.2 ≠ u)
      have h2 : A.filter (fun u => ¬ ∀ l ∈ M, l.2 ≠ u) = (M.filter (·.2 ∈ A)).image Prod.snd := by
        ext u
        simp only [mem_filter, mem_image]
        push Not
        constructor
        · rintro ⟨huA, l, hl, rfl⟩
          exact ⟨l, ⟨hl, huA⟩, rfl⟩
        · rintro ⟨l, ⟨hl, hlA⟩, rfl⟩
          exact ⟨hlA, l, hl, rfl⟩
      have h3 : #((M.filter (·.2 ∈ A)).image Prod.snd) = #(M.filter (·.2 ∈ A)) := by
        apply card_image_of_injOn
        intro l hl l' hl' h
        exact hM.inj2 l (mem_filter.1 hl).1 l' (mem_filter.1 hl').1 h
      have h4 : M.filter (·.2 ∈ A) = M.filter (·.1 ∈ A) :=
        filter_congr fun l hl => (link_col2 hA hM hl).1.symm
      unfold qGs at *
      rw [h2, h3, h4] at h1
      omega
    have hS' : #S + (if T.root ∈ A then 0 else 1) + #A = Fintype.card V := by
      have hc := card_compl A
      have hle := card_le_univ A
      by_cases hrA : T.root ∈ A
      · have : S = Aᶜ := by
          ext v; rw [hS, mem_compl]
          exact ⟨fun h => h.1, fun h => ⟨h, fun h' => h (h' ▸ hrA)⟩⟩
        rw [this, if_pos hrA]; omega
      · have hins : insert T.root S = Aᶜ := by
          ext v; rw [mem_insert, hS, mem_compl]
          constructor
          · rintro (rfl | h); exacts [hrA, h.1]
          · intro h; by_cases hv : v = T.root; exacts [Or.inl hv, Or.inr ⟨h, hv⟩]
        have hnot : T.root ∉ S := fun h => ((hS _).1 h).2 rfl
        have h5 := card_insert_of_notMem hnot
        rw [hins] at h5
        rw [if_neg hrA]; omega
    have hkidsub : S.biUnion kids ⊆ (qGs A M).erase g0 := by
      intro t ht
      obtain ⟨b, hb, htb⟩ := mem_biUnion.1 ht
      exact mem_erase.2 ⟨hkid0 b hb t htb, (hmemkids.1 htb).2.2⟩
    have hk := card_le_card hkidsub
    rw [card_erase_of_mem hg0G] at hk
    have hGpos : 1 ≤ #(qGs A M) := card_pos.2 ⟨g0, hg0G⟩
    rw [hσ]
    omega

end Queue2

section Marks

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V)

theorem mem_lvl3 {u x : V} : x ∈ T.lvl 3 u ↔ ∃ c1 ∈ T.ch u, ∃ c2 ∈ T.ch c1, x ∈ T.ch c2 := by
  simp only [RTree.lvl, mem_biUnion, mem_singleton]
  constructor
  · rintro ⟨c2, ⟨c1, ⟨u', rfl, hc1⟩, hc2⟩, hx⟩; exact ⟨c1, hc1, c2, hc2, hx⟩
  · rintro ⟨c1, hc1, c2, hc2, hx⟩; exact ⟨c2, ⟨c1, ⟨u, rfl, hc1⟩, hc2⟩, hx⟩

theorem mem_lvl4 {u x c3 : V} (h : c3 ∈ T.lvl 3 u) (hx : x ∈ T.ch c3) : x ∈ T.lvl 4 u := by
  simp only [RTree.lvl, mem_biUnion] at h ⊢
  exact ⟨c3, h, hx⟩

theorem mem_gch' {u w : V} : w ∈ T.gch u ↔ ∃ c ∈ T.ch u, w ∈ T.ch c := by
  simp [RTree.gch, mem_biUnion]

theorem par_of_mem_ch {u v : V} (h : v ∈ T.ch u) : v ≠ T.root ∧ T.par v = u := by
  simpa [RTree.ch] using h

/-- A marked vertex has a link allowed in `LM2`. -/
theorem marked_link {u : V} (hu : T.Marked u) : ∃ w ∈ T.gch u, (∀ x ∈ T.ch w, T.ch x = ∅) ∧
    (#(T.ch w) ≤ 1 ∨ (#(T.ch u) ≤ 2 ∧ ∀ x ∈ T.ch u, x ≠ T.par w → T.ch x = ∅)) := by
  rcases hu with ⟨w, hw, h | ⟨x, hx, hx0⟩⟩ | ⟨h3, h4, hn, hl⟩
  · exact ⟨w, hw, by simp [h], Or.inl (by simp [h])⟩
  · refine ⟨w, hw, fun x' hx' => ?_, Or.inl (by simp [hx])⟩
    rw [hx, mem_singleton] at hx'
    rw [hx']; exact hx0
  · obtain ⟨c3, hc3⟩ := h3
    obtain ⟨c1, hc1, c2, hc2, hc3'⟩ := (mem_lvl3 T).1 hc3
    have hp2 := (par_of_mem_ch T hc2).2
    refine ⟨c2, (mem_gch' T).2 ⟨c1, hc1, hc2⟩, fun x hx => ?_, Or.inr ⟨?_, fun x hx hxp => ?_⟩⟩
    · by_contra hne
      obtain ⟨x', hx'⟩ := nonempty_iff_ne_empty.2 hne
      exact h4 ⟨x', mem_lvl4 T ((mem_lvl3 T).2 ⟨c1, hc1, c2, hc2, hx⟩) hx'⟩
    · have h1 := card_filter_add_card_filter_not (s := T.ch u) (fun c => T.ch c ≠ ∅)
      have h2 : (T.ch u).filter (fun c => ¬ T.ch c ≠ ∅) = (T.ch u).filter (fun c => T.ch c = ∅) :=
        filter_congr fun c _ => not_not
      rw [h2] at h1
      omega
    · by_contra hne
      have h1 : x ∈ (T.ch u).filter (fun c => T.ch c ≠ ∅) := mem_filter.2 ⟨hx, hne⟩
      have h2 : c1 ∈ (T.ch u).filter (fun c => T.ch c ≠ ∅) :=
        mem_filter.2 ⟨hc1, ne_empty_of_mem hc2⟩
      obtain ⟨z, hz⟩ := card_eq_one.1 hn
      rw [hz, mem_singleton] at h1 h2
      exact hxp (by rw [hp2, h1, h2])

theorem marked_inG {u : V} (hu : T.Marked u) : (T.gch u).Nonempty := by
  obtain ⟨w, hw, -⟩ := marked_link T hu
  exact ⟨w, hw⟩

/-- One allowed link at every mark. -/
theorem exists_marks_matching : ∃ M : Finset (V × V), LM2 T M ∧ #M = T.mu := by
  classical
  choose! f hf using fun u (hu : T.Marked u) => marked_link T hu
  refine ⟨(univ.filter T.Marked).image fun u => (u, f u), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro l hl
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hl
    exact (hf u (mem_filter.1 hu).2).1
  · intro l hl
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hl
    exact (hf u (mem_filter.1 hu).2).2.1
  · intro l hl
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hl
    exact (hf u (mem_filter.1 hu).2).2.2
  · intro l hl l' hl' h
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hl
    obtain ⟨u', hu', rfl⟩ := mem_image.1 hl'
    simp only at h
    rw [h]
  · intro l hl l' hl' h
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hl
    obtain ⟨u', hu', rfl⟩ := mem_image.1 hl'
    simp only at h
    have g1 := (mem_gch' T).1 (hf u (mem_filter.1 hu).2).1
    have g2 := (mem_gch' T).1 (hf u' (mem_filter.1 hu').2).1
    obtain ⟨c, hc, hwc⟩ := g1
    obtain ⟨c', hc', hwc'⟩ := g2
    have e1 := (par_of_mem_ch T hc).2
    have e2 := (par_of_mem_ch T hc').2
    have e3 := (par_of_mem_ch T hwc).2
    have e4 := (par_of_mem_ch T hwc').2
    rw [h] at e3
    have : u = u' := by rw [← e1, ← e2, ← e3, e4]
    rw [this]
  · intro l hl l' hl' h
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hl
    obtain ⟨u', hu', rfl⟩ := mem_image.1 hl'
    simp only at h
    obtain ⟨w, hw⟩ := marked_inG T (mem_filter.1 hu).2
    obtain ⟨c, hc, hwc⟩ := (mem_gch' T).1 hw
    have := (hf u' (mem_filter.1 hu').2).2.1 c (h ▸ hc)
    rw [this] at hwc
    exact absurd hwc (notMem_empty _)
  · rw [card_image_of_injective _ (fun a b h => by simpa using congrArg Prod.fst h)]
    unfold RTree.mu
    congr 1

end Marks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- (Q): with `F = LA + LB - n`, one side gives `2F ≤ n - μ`. -/
theorem queueBound (T : RTree V) (hleaf : #(T.ch T.root) = 1) (A : Finset V)
    (hA : ∀ v, v ≠ T.root → (T.par v ∈ A ↔ v ∉ A)) :
    ∃ (B : Finset V) (pos : V → ℕ) (LA LB : ℕ), (∀ v, v ≠ T.root → (T.par v ∈ B ↔ v ∉ B)) ∧
      PosOK T B pos LA LB ∧ 2 * (LA + LB) + T.mu ≤ 3 * Fintype.card V := by
  obtain ⟨M, hM, hcard⟩ := exists_marks_matching T
  have hAc : ∀ v, v ≠ T.root → (T.par v ∈ Aᶜ ↔ v ∉ Aᶜ) := by
    intro v hv; simp only [mem_compl]; have := hA v hv; tauto
  obtain ⟨p1, X1, Y1, i1, a1, b1, s1, c1⟩ := queue2 T hleaf A hA hM
  obtain ⟨p2, X2, Y2, i2, a2, b2, s2, c2⟩ := queue2 T hleaf Aᶜ hAc hM
  have hsplit : #(M.filter (·.1 ∈ A)) + #(M.filter (·.1 ∈ Aᶜ)) = #M := by
    have h1 := card_filter_add_card_filter_not (s := M) (fun l => l.1 ∈ A)
    have h2 : M.filter (fun l => ¬ l.1 ∈ A) = M.filter (·.1 ∈ Aᶜ) :=
      filter_congr fun l _ => by rw [mem_compl]
    rw [h2] at h1; exact h1
  have hN : #A + #Aᶜ = Fintype.card V := by
    rw [card_compl]; have := card_le_univ A; omega
  by_cases h : X1 + Y1 ≤ X2 + Y2
  · exact ⟨A, p1, X1, Y1, hA, ⟨i1, a1, b1, s1⟩, by omega⟩
  · exact ⟨Aᶜ, p2, X2, Y2, hAc, ⟨i2, a2, b2, s2⟩, by omega⟩


end SevenFifths
