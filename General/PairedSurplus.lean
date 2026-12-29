import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Pairing short branches in tree labellings

Formalisation of the main theorem of `proof.tex` (this folder). Lemma names follow the paper:
`queue`, `join`, `lists`, `bush`, `high`, `direction`; the theorem is `main` / `corollary'`.
-/

open Finset

namespace PairedSurplus

/-- The greedy step of the paper, stated without graphs. The elements of `S` are the vertices of
the larger class, ordered by the injective key `k`; `p v` is the index of the parent of `v` and
`C v` the set of indices of its children. -/
theorem greedy {β : Type*} [DecidableEq β] (k : β → ℕ) (S : Finset β) (p : β → ℕ)
    (C : β → Finset ℕ) (hk : Set.InjOn k S)
    (ha : ∀ v ∈ S, ∀ w ∈ S, k v < k w → p v ≤ p w)
    (hb : ∀ v ∈ S, ∀ w ∈ S, k v < k w → ∀ s ∈ insert (p v) (C v), ∀ c ∈ C w, s < c) :
    ∃ y : β → ℕ, Set.InjOn y S ∧
      (∀ v ∈ S, ∀ w ∈ S, ∀ s ∈ insert (p v) (C v), ∀ s' ∈ insert (p w) (C w),
        s + y v = s' + y w → v = w ∧ s = s') ∧
      (∀ v ∈ S, y v + 1 ≤ S.card + ∑ w ∈ S, (C w).card) := by
  classical
  let R : Finset β → (β → ℕ) → Finset ℕ := fun s y => s.biUnion fun v => (C v).image (· + y v)
  suffices H : ∀ s ⊆ S, ∃ y : β → ℕ, Set.InjOn y s ∧
      (∀ v ∈ s, ∀ w ∈ s, ∀ c ∈ insert (p v) (C v), ∀ c' ∈ insert (p w) (C w),
        c + y v = c' + y w → v = w ∧ c = c') ∧
      s.sup (fun v => y v + 1) ≤
        s.card + ((R s y).filter (· < s.sup fun v => p v + y v + 1)).card by
    obtain ⟨y, hinj, hsum, hcnt⟩ := H S subset_rfl
    refine ⟨y, hinj, hsum, fun v hv => ?_⟩
    have h1 : y v + 1 ≤ S.sup (fun v => y v + 1) := le_sup (f := fun v => y v + 1) hv
    have h2 : ((R S y).filter (· < S.sup fun v => p v + y v + 1)).card ≤ (R S y).card :=
      card_le_card (filter_subset _ _)
    have h3 : (R S y).card ≤ ∑ w ∈ S, (C w).card :=
      (card_biUnion_le).trans (sum_le_sum fun w _ => card_image_le)
    omega
  intro s
  induction s using Finset.induction_on_max_value k with
  | empty =>
    intro _
    exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | insert a s has hmax ih =>
    intro hsub
    have haS : a ∈ S := hsub (mem_insert_self a s)
    have hsS : s ⊆ S := (subset_insert a s).trans hsub
    obtain ⟨y, hinj, hsum, hcnt⟩ := ih hsS
    have hka : ∀ v ∈ s, k v < k a := by
      intro v hv
      refine lt_of_le_of_ne (hmax v hv) fun h => ?_
      have := hk (hsS hv) haS h
      exact has (this ▸ hv)
    set Y := s.sup (fun v => y v + 1) with hY
    set Q := s.sup (fun v => p v + y v + 1) with hQ
    have hyY : ∀ v ∈ s, y v + 1 ≤ Y := fun v hv => le_sup (f := fun v => y v + 1) hv
    have hpa : ∀ v ∈ s, p v ≤ p a := fun v hv => ha v (hsS hv) a haS (hka v hv)
    have hQY : Q ≤ p a + Y := by
      refine Finset.sup_le fun v hv => ?_
      have := hyY v hv
      have := hpa v hv
      omega
    let Sums : Finset ℕ := s.biUnion fun v => (insert (p v) (C v)).image (· + y v)
    have hex : ∃ n, Y ≤ n ∧ p a + n ∉ Sums := by
      refine ⟨Y + Sums.sup id + 1, by omega, fun h => ?_⟩
      have := le_sup (f := id) h
      simp only [id] at this
      omega
    let n := Nat.find hex
    have hn : Y ≤ n ∧ p a + n ∉ Sums := Nat.find_spec hex
    have hmin : ∀ n' < n, ¬ (Y ≤ n' ∧ p a + n' ∉ Sums) := fun n' h => Nat.find_min hex h
    have hyn : ∀ v ∈ s, y v < n := fun v hv => by have := hyY v hv; omega
    let y' := Function.update y a n
    have hy'a : y' a = n := by simp [y']
    have hy's : ∀ v ∈ s, y' v = y v := fun v hv => by
      have : v ≠ a := fun h => has (h ▸ hv)
      simp [y', this]
    refine ⟨y', ?_, ?_, ?_⟩
    · intro v hv w hw hvw
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hv hw
      rcases hv with rfl | hv <;> rcases hw with rfl | hw
      · rfl
      · rw [hy'a, hy's w hw] at hvw; have := hyn w hw; omega
      · rw [hy'a, hy's v hv] at hvw; have := hyn v hv; omega
      · rw [hy's v hv, hy's w hw] at hvw; exact hinj hv hw hvw
    · have old_new : ∀ v ∈ s, ∀ c ∈ insert (p v) (C v), ∀ c' ∈ insert (p a) (C a),
          c + y v ≠ c' + n := by
        intro v hv c hc c' hc' heq
        rcases mem_insert.1 hc' with rfl | hc'
        · apply hn.2
          exact mem_biUnion.2 ⟨v, hv, mem_image.2 ⟨c, hc, heq⟩⟩
        · have := hb v (hsS hv) a haS (hka v hv) c hc c' hc'
          have := hyn v hv
          omega
      intro v hv w hw c hc c' hc' heq
      rw [mem_insert] at hv hw
      rcases hv with rfl | hv <;> rcases hw with rfl | hw
      · rw [hy'a] at heq; exact ⟨rfl, by omega⟩
      · rw [hy'a, hy's w hw] at heq; exact absurd heq.symm (old_new w hw c' hc' c hc)
      · rw [hy'a, hy's v hv] at heq; exact absurd heq (old_new v hv c hc c' hc')
      · rw [hy's v hv, hy's w hw] at heq; exact hsum v hv w hw c hc c' hc' heq
    · set Q' := (insert a s).sup (fun v => p v + y' v + 1) with hQ'
      have hQ'a : p a + n + 1 ≤ Q' := by
        have := le_sup (f := fun v => p v + y' v + 1) (mem_insert_self a s)
        rw [hy'a] at this
        exact this
      have hQQ' : Q ≤ Q' := by
        refine Finset.sup_le fun v hv => ?_
        have := le_sup (f := fun v => p v + y' v + 1) (mem_insert_of_mem (b := a) hv)
        rw [hy's v hv] at this
        exact this
      have hlhs : (insert a s).sup (fun v => y' v + 1) ≤ n + 1 := by
        refine Finset.sup_le fun v hv => ?_
        rcases mem_insert.1 hv with rfl | hv
        · simp [hy'a]
        · rw [hy's v hv]; have := hyn v hv; omega
      let T : Finset ℕ := (Ico Y n).image (p a + ·)
      have hT : T.card = n - Y := by
        rw [card_image_of_injective _ (add_right_injective (p a)), Nat.card_Ico]
      have hdisj : Disjoint ((R s y).filter (· < Q)) T := by
        rw [disjoint_left]
        intro t ht htT
        obtain ⟨n', hn', rfl⟩ := mem_image.1 htT
        have := (mem_filter.1 ht).2
        have := (mem_Ico.1 hn').1
        omega
      have hsubset : (R s y).filter (· < Q) ∪ T ⊆ (R (insert a s) y').filter (· < Q') := by
        intro t ht
        rcases mem_union.1 ht with ht | ht
        · obtain ⟨ht, htQ⟩ := mem_filter.1 ht
          obtain ⟨v, hv, hvt⟩ := mem_biUnion.1 ht
          refine mem_filter.2 ⟨mem_biUnion.2 ⟨v, mem_insert_of_mem hv, ?_⟩, by omega⟩
          rwa [hy's v hv]
        · obtain ⟨n', hn', rfl⟩ := mem_image.1 ht
          obtain ⟨hYn', hn'n⟩ := mem_Ico.1 hn'
          have hin : p a + n' ∈ Sums := by
            by_contra hc; exact hmin n' hn'n ⟨hYn', hc⟩
          obtain ⟨v, hv, hvt⟩ := mem_biUnion.1 hin
          obtain ⟨c, hc, hct⟩ := mem_image.1 hvt
          rcases mem_insert.1 hc with rfl | hc
          · have := hyY v hv; have := hpa v hv; omega
          · refine mem_filter.2 ⟨mem_biUnion.2 ⟨v, mem_insert_of_mem hv, ?_⟩, by omega⟩
            rw [hy's v hv]
            exact mem_image.2 ⟨c, hc, hct⟩
      have hcard := card_le_card hsubset
      rw [card_union_of_disjoint hdisj, hT] at hcard
      rw [card_insert_of_notMem has]
      have := hn.1
      omega

section Tree

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A numerical key of a walk; a `cons` at the vertex `u` gives `(key + 1) * N + e u`. -/
def wkey (N : ℕ) (e : V → ℕ) : ∀ {u v : V}, G.Walk u v → ℕ
  | _, _, .nil => 0
  | u, _, .cons _ p => (wkey N e p + 1) * N + e u

/-- In a tree rooted at `r`, a parent map and an injective key that orders vertices
breadth-first: (ii) is the property that makes the parent indices nondecreasing. -/
theorem tree_key (hT : G.IsTree) (r : V) :
    ∃ (par : V → V) (k : V → ℕ), Function.Injective k ∧ par r = r ∧
      (∀ v, v ≠ r → G.Adj v (par v) ∧ k (par v) < k v) ∧
      (∀ v w, v ≠ r → w ≠ r → k v < k w → k (par v) ≤ k (par w)) ∧
      (∀ u v, G.Adj u v → (u ≠ r ∧ par u = v) ∨ (v ≠ r ∧ par v = u)) := by
  choose P hP hPu using fun v => hT.existsUnique_path v r
  set N := Fintype.card V with hN
  have hNpos : 0 < N := Fintype.card_pos_iff.2 ⟨r⟩
  let e : V → ℕ := fun v => (Fintype.equivFin V v : ℕ)
  have he : ∀ v, e v < N := fun v => (Fintype.equivFin V v).isLt
  have heinj : Function.Injective e := fun v w h => (Fintype.equivFin V).injective (Fin.ext h)
  let par : V → V := fun v => (P v).snd
  let k : V → ℕ := fun v => wkey N e (P v)
  have hnn : ∀ v, v ≠ r → ¬ (P v).Nil := fun v hv => SimpleGraph.Walk.not_nil_of_ne hv
  have htail : ∀ v, v ≠ r → (P v).tail = P (par v) := fun v _ => hPu _ _ (hP v).tail
  have hkrec : ∀ v, v ≠ r → k v = (k (par v) + 1) * N + e v := by
    intro v hv
    have h1 : wkey N e (SimpleGraph.Walk.cons ((P v).adj_snd (hnn v hv)) (P v).tail) =
        (wkey N e (P v).tail + 1) * N + e v := rfl
    rw [SimpleGraph.Walk.cons_tail_eq _ (hnn v hv)] at h1
    simp only [k]
    rw [h1, htail v hv]
  have hkN : ∀ v, v ≠ r → N ≤ k v ∧ k (par v) < k v := by
    intro v hv
    rw [hkrec v hv, Nat.succ_mul]
    have := Nat.le_mul_of_pos_right (k (par v)) hNpos
    omega
  have hdiv : ∀ v, v ≠ r → k v / N = k (par v) + 1 := by
    intro v hv
    rw [hkrec v hv, add_comm, Nat.add_mul_div_right _ _ hNpos, Nat.div_eq_of_lt (he v), zero_add]
  have hmod : ∀ v, v ≠ r → k v % N = e v := by
    intro v hv
    rw [hkrec v hv, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (he v)]
  have hkr : k r = 0 := by
    have : P r = SimpleGraph.Walk.nil := (hPu r .nil SimpleGraph.Walk.IsPath.nil).symm
    simp only [k, this, wkey]
  have hparr : par r = r := by
    have : P r = SimpleGraph.Walk.nil := (hPu r .nil SimpleGraph.Walk.IsPath.nil).symm
    simp only [par, this, SimpleGraph.Walk.snd, SimpleGraph.Walk.getVert]
  refine ⟨par, k, ?_, hparr, fun v hv => ⟨(P v).adj_snd (hnn v hv), (hkN v hv).2⟩, ?_, ?_⟩
  · intro v w h
    by_cases hv : v = r <;> by_cases hw : w = r
    · rw [hv, hw]
    · have := (hkN w hw).1; rw [hv, hkr] at h; omega
    · have := (hkN v hv).1; rw [hw, hkr] at h; omega
    · apply heinj
      rw [← hmod v hv, ← hmod w hw, h]
  · intro v w hv hw hvw
    have := Nat.div_le_div_right (c := N) hvw.le
    rw [hdiv v hv, hdiv w hw] at this
    omega
  · have key : ∀ u v, G.Adj u v → u ∉ (P v).support → u ≠ r ∧ par u = v := by
      intro u v huv hu
      have hpath : (SimpleGraph.Walk.cons huv (P v)).IsPath :=
        (SimpleGraph.Walk.cons_isPath_iff _ _).2 ⟨hP v, hu⟩
      have heq := hPu u _ hpath
      refine ⟨?_, ?_⟩
      · rintro rfl
        exact hu (P v).end_mem_support
      · simp only [par]
        rw [← heq]
        exact SimpleGraph.Walk.snd_cons _ _
    have hlt : ∀ u v, G.Adj u v → u ∈ (P v).support → (P u).length < (P v).length := by
      intro u v huv hu
      have hd : (P v).dropUntil u hu = P u := hPu u _ ((hP v).dropUntil hu)
      have hspec := congrArg SimpleGraph.Walk.length ((P v).take_spec hu)
      rw [SimpleGraph.Walk.length_append, hd] at hspec
      have : ((P v).takeUntil u hu).length ≠ 0 := by
        intro h0
        exact huv.ne (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
      omega
    intro u v huv
    by_cases hu : u ∈ (P v).support
    · by_cases hv : v ∈ (P u).support
      · exact absurd (hlt u v huv hu) (not_lt.2 (hlt v u huv.symm hv).le)
      · exact Or.inr (key v u huv.symm hv)
    · exact Or.inl (key u v huv hu)

end Tree

section HalfMain

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Theorem 1. `A` is either class of the 2-colouring of the tree; the labels are at most
`m + |A| - 1`, and the absolute edge differences are pairwise distinct. Moreover the labels of
`A` are exactly `0, ..., |A| - 1` and every vertex outside `A` has label at least `|A|`. -/
theorem halfSurplus (hT : G.IsTree) (A : Finset V) (hA : ∀ u v, G.Adj u v → (u ∈ A ↔ v ∉ A))
    (hm : 1 ≤ #G.edgeFinset) :
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ #G.edgeFinset + #A - 1) ∧
      (∀ u v u' v', G.Adj u v → G.Adj u' v' →
        Int.natAbs ((f u : ℤ) - f v) = Int.natAbs ((f u' : ℤ) - f v') → s(u, v) = s(u', v')) ∧
      A.image f = range #A ∧ ∀ v, v ∉ A → #A ≤ f v := by
  set m := #G.edgeFinset with hm_def
  obtain ⟨r, hrA⟩ : ∃ r, r ∈ A := by
    obtain ⟨e, he⟩ := card_pos.1 hm
    rw [SimpleGraph.mem_edgeFinset] at he
    revert he
    refine Sym2.ind (fun u0 v0 h => ?_) e
    rw [SimpleGraph.mem_edgeSet] at h
    by_cases hu0 : u0 ∈ A
    · exact ⟨u0, hu0⟩
    · exact ⟨v0, by have := hA u0 v0 h; tauto⟩
  obtain ⟨par, k, hkinj, -, hi, hii, hiii⟩ := tree_key hT r
  set a := #A with ha_def
  let x : V → ℕ := fun u => #(A.filter fun u' => k u' < k u)
  have hxle : ∀ u u', k u ≤ k u' → x u ≤ x u' := fun u u' h =>
    card_le_card fun t ht => by
      simp only [mem_filter] at ht ⊢
      exact ⟨ht.1, by omega⟩
  have hxlt : ∀ u ∈ A, ∀ u', k u < k u' → x u < x u' := by
    intro u hu u' h
    have hsub : insert u (A.filter fun u' => k u' < k u) ⊆ A.filter fun u'' => k u'' < k u' := by
      intro t ht
      rcases mem_insert.1 ht with rfl | ht
      · exact mem_filter.2 ⟨hu, h⟩
      · simp only [mem_filter] at ht ⊢
        exact ⟨ht.1, by omega⟩
    have := card_le_card hsub
    rw [card_insert_of_notMem (by simp)] at this
    exact this
  have hxA : ∀ u ∈ A, x u < a := by
    intro u hu
    have hsub : (A.filter fun u' => k u' < k u) ⊆ A.erase u := by
      intro t ht
      simp only [mem_filter] at ht
      exact mem_erase.2 ⟨by rintro rfl; omega, ht.1⟩
    have := card_le_card hsub
    rw [card_erase_of_mem hu] at this
    have : 0 < a := card_pos.2 ⟨u, hu⟩
    change x u ≤ a - 1 at *
    omega
  have hxinj : ∀ u ∈ A, ∀ u' ∈ A, x u = x u' → u = u' := by
    intro u hu u' hu' h
    rcases lt_trichotomy (k u) (k u') with h' | h' | h'
    · have := hxlt u hu u' h'; omega
    · exact hkinj h'
    · have := hxlt u' hu' u h'; omega
  have hBr : ∀ v, v ∉ A → v ≠ r := fun v hv h => hv (h ▸ hrA)
  have hparA : ∀ v, v ∉ A → par v ∈ A := fun v hv => by
    have := hA v (par v) (hi v (hBr v hv)).1; tauto
  have hparB : ∀ u ∈ A, u ≠ r → par u ∉ A := fun u hu hur => (hA u (par u) (hi u hur).1).1 hu
  let p : V → ℕ := fun v => x (par v)
  let C : V → Finset ℕ := fun v => ((A.erase r).filter fun u => par u = v).image x
  obtain ⟨y, hyinj, hsum, hybd⟩ := greedy k Aᶜ p C hkinj.injOn
    (by
      intro v hv w hw hvw
      rw [mem_compl] at hv hw
      exact hxle _ _ (hii v w (hBr v hv) (hBr w hw) hvw))
    (by
      intro v hv w hw hvw s hs c hc
      rw [mem_compl] at hv hw
      obtain ⟨c', hc', rfl⟩ := mem_image.1 hc
      obtain ⟨hc'A, hc'par⟩ := mem_filter.1 hc'
      obtain ⟨hc'r, hc'A⟩ := mem_erase.1 hc'A
      have hkc' : k w < k c' := hc'par ▸ (hi c' hc'r).2
      rcases mem_insert.1 hs with rfl | hs
      · exact hxlt _ (hparA v hv) _ (by have := (hi v (hBr v hv)).2; omega)
      · obtain ⟨s', hs', rfl⟩ := mem_image.1 hs
        obtain ⟨hs'A, hs'par⟩ := mem_filter.1 hs'
        obtain ⟨hs'r, hs'A⟩ := mem_erase.1 hs'A
        apply hxlt _ hs'A
        rcases lt_trichotomy (k s') (k c') with h | h | h
        · exact h
        · have := hkinj h
          subst this
          rw [hs'par] at hc'par
          subst hc'par
          omega
        · have := hii c' s' hc'r hs'r h
          rw [hc'par, hs'par] at this
          omega)
  have hsumC : ∑ w ∈ Aᶜ, #(C w) ≤ a - 1 := by
    calc ∑ w ∈ Aᶜ, #(C w) ≤ ∑ w ∈ Aᶜ, #((A.erase r).filter fun u => par u = w) :=
          sum_le_sum fun w _ => card_image_le
      _ = #(A.erase r) := (card_eq_sum_card_fiberwise fun u hu => by
          have hu' := mem_erase.1 hu
          exact mem_compl.2 (hparB u hu'.2 hu'.1)).symm
      _ = a - 1 := card_erase_of_mem hrA
  have hcardV : a + #Aᶜ = m + 1 := by
    rw [card_compl, hT.card_edgeFinset]
    have := card_le_univ A
    omega
  have ha1 : 1 ≤ a := card_pos.2 ⟨r, hrA⟩
  have hy : ∀ v, v ∉ A → y v + 1 ≤ m := by
    intro v hv
    have := hybd v (mem_compl.2 hv)
    omega
  set M := m + a - 1 with hM
  let f : V → ℕ := fun v => if v ∈ A then x v else M - y v
  have horient : ∀ u v, G.Adj u v → u ∈ A →
      v ∉ A ∧ Int.natAbs ((f u : ℤ) - f v) = M - (x u + y v) ∧ x u ∈ insert (p v) (C v) := by
    intro u v huv hu
    have hv := (hA u v huv).1 hu
    have h1 := hxA u hu
    have h2 := hy v hv
    refine ⟨hv, ?_, ?_⟩
    · simp only [f, if_pos hu, if_neg hv]
      omega
    · rcases hiii u v huv with ⟨hur, hpu⟩ | ⟨_, hpv⟩
      · exact mem_insert_of_mem (mem_image_of_mem x (mem_filter.2 ⟨mem_erase.2 ⟨hur, hu⟩, hpu⟩))
      · exact mem_insert.2 (Or.inl (by simp [p, hpv]))
  have hor : ∀ u v, G.Adj u v → ∃ a' b', a' ∈ A ∧ G.Adj a' b' ∧ s(u, v) = s(a', b') ∧
      Int.natAbs ((f u : ℤ) - f v) = Int.natAbs ((f a' : ℤ) - f b') := by
    intro u v huv
    by_cases hu : u ∈ A
    · exact ⟨u, v, hu, huv, rfl, rfl⟩
    · refine ⟨v, u, by have := hA u v huv; tauto, huv.symm, Sym2.eq_swap, by omega⟩
  refine ⟨f, ?_, ?_, ?_, ?_, fun v hv => ?_⟩
  · intro v w h
    by_cases hv : v ∈ A <;> by_cases hw : w ∈ A <;> simp only [f, hv, hw, if_true, if_false] at h
    · exact hxinj v hv w hw h
    · have := hxA v hv; have := hy w hw; omega
    · have := hxA w hw; have := hy v hv; omega
    · have := hy v hv; have := hy w hw
      exact hyinj (mem_compl.2 hv) (mem_compl.2 hw) (by omega)
  · intro v
    by_cases hv : v ∈ A
    · simp only [f, if_pos hv]
      have := hxA v hv
      omega
    · simp only [f, if_neg hv]
      omega
  · intro u v u' v' huv hu'v' hlen
    obtain ⟨a1, b1, ha1, hab1, he1, hl1⟩ := hor u v huv
    obtain ⟨a2, b2, ha2, hab2, he2, hl2⟩ := hor u' v' hu'v'
    rw [he1, he2]
    rw [hl1, hl2] at hlen
    obtain ⟨hb1, hl1', hm1⟩ := horient a1 b1 hab1 ha1
    obtain ⟨hb2, hl2', hm2⟩ := horient a2 b2 hab2 ha2
    rw [hl1', hl2'] at hlen
    have := hxA a1 ha1; have := hxA a2 ha2; have := hy b1 hb1; have := hy b2 hb2
    have hs : x a1 + y b1 = x a2 + y b2 := by omega
    obtain ⟨rfl, hx⟩ := hsum b1 (mem_compl.2 hb1) b2 (mem_compl.2 hb2) _ hm1 _ hm2 hs
    rw [hxinj a1 ha1 a2 ha2 hx]
  · refine eq_of_subset_of_card_le (fun t ht => ?_) ?_
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 ht
      simp only [f, if_pos hu, mem_range]
      exact hxA u hu
    · rw [card_range, card_image_of_injOn]
      intro u hu u' hu' h
      simp only [f, if_pos (mem_coe.1 hu), if_pos (mem_coe.1 hu')] at h
      exact hxinj u hu u' hu' h
  · simp only [f, if_neg hv]
    have := hy v hv
    omega

end HalfMain

section EdgeLen

variable {V : Type*} {G : SimpleGraph V}

/-- The length `|f u - f v|` of an edge `s(u, v)`. -/
def edgeLen (f : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v => Int.natAbs ((f u : ℤ) - f v), fun u v => by dsimp only; omega⟩

theorem injOn_edgeLen {f : V → ℕ}
    (h : ∀ u v u' v', G.Adj u v → G.Adj u' v' →
      Int.natAbs ((f u : ℤ) - f v) = Int.natAbs ((f u' : ℤ) - f v') → s(u, v) = s(u', v')) :
    Set.InjOn (edgeLen f) G.edgeSet := by
  intro e he e' he' hl
  revert he he' hl
  refine Sym2.ind (fun u v => ?_) e
  refine Sym2.ind (fun u' v' => ?_) e'
  intro he he' hl
  exact h u v u' v' he he' hl

end EdgeLen

/-! ## Permitted positions -/

/-- The number of integers in `[0, ℓ)` outside `Z`. -/
def free (Z : Finset ℕ) (ℓ : ℕ) : ℕ := #((range ℓ).filter (· ∉ Z))

theorem free_le (Z : Finset ℕ) (ℓ : ℕ) : free Z ℓ ≤ ℓ := by
  simpa [free] using card_filter_le (range ℓ) (· ∉ Z)

theorem le_free_add (Z : Finset ℕ) (ℓ : ℕ) : ℓ ≤ free Z ℓ + #Z := by
  have h : range ℓ ⊆ (range ℓ).filter (· ∉ Z) ∪ Z := fun x hx => by
    by_cases h : x ∈ Z
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
  have := (card_le_card h).trans (card_union_le _ _)
  simpa [free] using this

theorem free_mono (Z : Finset ℕ) {a b : ℕ} (h : a ≤ b) : free Z a ≤ free Z b :=
  card_le_card (filter_subset_filter _ (range_mono h))

theorem exists_free (Z : Finset ℕ) (s : ℕ) : ∃ ℓ, s ≤ free Z ℓ :=
  ⟨s + #Z, by have := le_free_add Z (s + #Z); omega⟩

/-- `L_Z(s)`: the least length of an initial interval containing `s` integers outside `Z`. -/
def LZ (Z : Finset ℕ) (s : ℕ) : ℕ := Nat.find (exists_free Z s)

theorem le_free_LZ (Z : Finset ℕ) (s : ℕ) : s ≤ free Z (LZ Z s) := Nat.find_spec (exists_free Z s)

theorem LZ_le (Z : Finset ℕ) (s : ℕ) : LZ Z s ≤ s + #Z :=
  Nat.find_min' _ (by have := le_free_add Z (s + #Z); omega)

theorem le_LZ (Z : Finset ℕ) (s : ℕ) : s ≤ LZ Z s := (le_free_LZ Z s).trans (free_le _ _)

theorem LZ_mono (Z : Finset ℕ) {a b : ℕ} (h : a ≤ b) : LZ Z a ≤ LZ Z b :=
  Nat.find_min' _ (h.trans (le_free_LZ Z b))

theorem lt_LZ {Z : Finset ℕ} {s ℓ : ℕ} (h : free Z ℓ < s) : ℓ < LZ Z s := by
  by_contra h'
  have := (le_free_LZ Z s).trans (free_mono Z (not_lt.1 h'))
  omega

theorem free_succ (Z : Finset ℕ) (ℓ : ℕ) :
    free Z (ℓ + 1) = free Z ℓ + if ℓ ∈ Z then 0 else 1 := by
  simp only [free, range_add_one, filter_insert]
  split_ifs with h
  · rfl
  · rw [card_insert_of_notMem (by simp)]

theorem free_add_le (Z : Finset ℕ) (a b : ℕ) : free Z (a + b) ≤ free Z a + b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, free_succ]
    split_ifs <;> omega

/-- `ℓ` splits into the free integers below it and the members of `Z` below it. -/
theorem free_add_card (Z : Finset ℕ) (ℓ : ℕ) : free Z ℓ + #(Z.filter (· < ℓ)) = ℓ := by
  have h1 : (range ℓ).filter (· ∈ Z) = Z.filter (· < ℓ) := by
    ext x; simp [and_comm]
  have := card_filter_add_card_filter_not (s := range ℓ) (fun x => x ∉ Z)
  simp only [not_not, h1, card_range] at this
  exact this

theorem add_le_LZ {Z : Finset ℕ} {y s : ℕ} (hy : free Z y = s) {t : ℕ} (ht : 1 ≤ t) :
    y + t ≤ LZ Z (s + t) := by
  by_contra h
  rw [not_le] at h
  have h1 := le_free_LZ Z (s + t)
  rcases le_or_gt (LZ Z (s + t)) y with h2 | h2
  · have := free_mono Z h2; omega
  · have := free_add_le Z y (LZ Z (s + t) - y)
    rw [Nat.add_sub_cancel' h2.le] at this
    omega

/-- The permitted integer with exactly `s` smaller permitted integers. -/
def pz (Z : Finset ℕ) (s : ℕ) : ℕ := LZ Z (s + 1) - 1

theorem pz_spec (Z : Finset ℕ) (s : ℕ) : pz Z s ∉ Z ∧ free Z (pz Z s) = s := by
  have h1 := le_free_LZ Z (s + 1)
  have h2 := le_LZ Z (s + 1)
  have h3 : free Z (LZ Z (s + 1) - 1) < s + 1 := by
    by_contra h
    have := Nat.find_min (exists_free Z (s + 1)) (m := LZ Z (s + 1) - 1) (by
      change LZ Z (s + 1) - 1 < LZ Z (s + 1); omega)
    exact this (not_lt.1 h)
  have h4 := free_succ Z (LZ Z (s + 1) - 1)
  rw [Nat.sub_add_cancel (by omega)] at h4
  unfold pz
  split_ifs at h4 with h
  · omega
  · exact ⟨h, by omega⟩

/-- A monotone self-map with `φ k ≤ k` has a fixed point `≤ k`. -/
theorem exists_fixed {φ : ℕ → ℕ} (hφ : Monotone φ) {k : ℕ} (hk : φ k ≤ k) :
    ∃ i ≤ k, φ i = i := by
  have hex : ∃ i, φ i ≤ i := ⟨k, hk⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hk, ?_⟩
  have hs := Nat.find_spec hex
  refine le_antisymm hs (not_lt.1 fun hlt => ?_)
  exact Nat.find_min hex hlt (hφ hs)

/-! ## Pieces and profiles -/

section Pieces

variable {V : Type*} [DecidableEq V] (par : V → V) (col : V → Bool)

/-- `S` is a piece rooted at `ρ`: closed under parents except at `ρ`, colours alternating. -/
structure IsPiece (S : Finset V) (ρ : V) : Prop where
  mem : ρ ∈ S
  par_mem : ∀ v ∈ S, v ≠ ρ → par v ∈ S
  par_col : ∀ v ∈ S, v ≠ ρ → col (par v) ≠ col v

/-- Positions `pos` on the piece `S` rooted at `ρ` (root at zero), injective on each colour,
below `LA` on the root's colour and below `LB` on the other, with distinct edge sums outside `Z`.
The edge at `v ≠ ρ` joins `v` and `par v`. -/
structure Fits (S : Finset V) (ρ : V) (Z : Finset ℕ) (LA LB : ℕ) (pos : V → ℕ) : Prop where
  root : pos ρ = 0
  inj : ∀ v ∈ S, ∀ w ∈ S, col v = col w → pos v = pos w → v = w
  lt1 : ∀ v ∈ S, col v = col ρ → pos v < LA
  lt2 : ∀ v ∈ S, col v ≠ col ρ → pos v < LB
  sums : ∀ v ∈ S, ∀ w ∈ S, v ≠ ρ → w ≠ ρ → pos v + pos (par v) = pos w + pos (par w) → v = w
  avoid : ∀ v ∈ S, v ≠ ρ → pos v + pos (par v) ∉ Z

/-- A plain profile `(A, B; c, d)`. -/
def Plain (S : Finset V) (ρ : V) (A B c d : ℕ) : Prop :=
  ∀ Z : Finset ℕ, ∃ pos, Fits par col S ρ Z (A + c * #Z) (B + d * #Z) pos

/-- An available profile `(A, B; c, d)`. -/
def Avail (S : Finset V) (ρ : V) (A B c d : ℕ) : Prop :=
  ∀ Z : Finset ℕ, ∃ pos, Fits par col S ρ Z (A + c * #Z) (LZ Z (B + d * #Z)) pos

/-! ### Bushes -/

/-- A bush at `u`: leaf children `Lf`, centres `Ce`, and the children `Gc` of the centres. -/
structure Bush (u : V) (Lf Ce Gc : Finset V) : Prop where
  lf : ∀ v ∈ Lf, par v = u ∧ col v ≠ col u
  ce : ∀ v ∈ Ce, par v = u ∧ col v ≠ col u
  gc : ∀ v ∈ Gc, par v ∈ Ce ∧ col v = col u
  ne : ∀ c ∈ Ce, ∃ v ∈ Gc, par v = c
  u_gc : u ∉ Gc
  lf_ce : Disjoint Lf Ce

/-- The vertex set of a bush. -/
def bushSet (u : V) (Lf Ce Gc : Finset V) : Finset V := insert u (Lf ∪ Ce ∪ Gc)

/-- The number `r` of centres with exactly one child. -/
def nSingle (Ce Gc : Finset V) : ℕ := #(Ce.filter fun c => #(Gc.filter (par · = c)) = 1)

/-- The number `B` of Lemma `bush`. -/
def bB (P r : ℕ) : ℕ := min (min (9 * P / 19) ((P + 2 * r) / 3)) ((4 * P + r) / 9)

/-- The number `C = P - B` of Lemma `bush`. -/
def bC (P r : ℕ) : ℕ := P - bB P r

/-- The number `Q` of Lemma `bush`. -/
def bQ (P r : ℕ) : ℕ := max ((3 * bB P r - P + 1) / 2) (9 * bB P r - 4 * P)

variable {par col}

omit [DecidableEq V] in
theorem Fits.mono {S : Finset V} {ρ : V} {Z : Finset ℕ} {LA LB LA' LB' : ℕ} {pos : V → ℕ}
    (h : Fits par col S ρ Z LA LB pos) (hA : LA ≤ LA') (hB : LB ≤ LB') :
    Fits par col S ρ Z LA' LB' pos :=
  ⟨h.root, h.inj, fun v hv hc => (h.lt1 v hv hc).trans_le hA,
    fun v hv hc => (h.lt2 v hv hc).trans_le hB, h.sums, h.avoid⟩

omit [DecidableEq V] in
theorem Plain.avail {S : Finset V} {ρ : V} {A B c d : ℕ} (h : Plain par col S ρ A B c d) :
    Avail par col S ρ A B c d := fun Z => by
  obtain ⟨pos, hp⟩ := h Z
  exact ⟨pos, hp.mono le_rfl (le_LZ _ _)⟩

/-- Lemma `join`. -/
theorem join {S0 S1 : Finset V} {ρ ρ1 : V} (h0 : IsPiece par col S0 ρ)
    (h1 : IsPiece par col S1 ρ1) (hpar : par ρ1 = ρ) (hcol : col ρ1 ≠ col ρ)
    (hdisj : Disjoint S0 S1) {A0 B0 c0 d0 A1 B1 c1 d1 : ℕ}
    (hp0 : Avail par col S0 ρ A0 B0 c0 d0) (hp1 : Plain par col S1 ρ1 A1 B1 c1 d1) :
    Avail par col (S0 ∪ S1) ρ (A0 + c0 + B1) (B0 + d0 + A1) (max c0 d1) (max d0 c1) ∧
    Plain par col (S0 ∪ S1) ρ (A0 + c0 + B1) (B0 + d0 + A1) (max c0 d1) (max (d0 + 1) c1) := by
  have bool3 : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b := by decide
  have hA0 : 1 ≤ A0 := by
    obtain ⟨p, hp⟩ := hp0 ∅
    have := hp.lt1 ρ h0.mem rfl
    rw [hp.root] at this; simp at this; omega
  have hA1 : 1 ≤ A1 := by
    obtain ⟨p, hp⟩ := hp1 ∅
    have := hp.lt1 ρ1 h1.mem rfl
    rw [hp.root] at this; simp at this; omega
  suffices H : ∀ Z : Finset ℕ, ∃ pos, Fits par col (S0 ∪ S1) ρ Z
      (A0 + c0 + B1 + max c0 d1 * #Z) (LZ Z (B0 + d0 + A1 + max d0 c1 * #Z)) pos ∧
      ∀ v ∈ S0 ∪ S1, col v ≠ col ρ → pos v < B0 + d0 + A1 + max (d0 + 1) c1 * #Z by
    refine ⟨fun Z => ?_, fun Z => ?_⟩
    · obtain ⟨pos, hp, -⟩ := H Z; exact ⟨pos, hp⟩
    · obtain ⟨pos, hp, hp'⟩ := H Z
      exact ⟨pos, ⟨hp.root, hp.inj, hp.lt1, hp', hp.sums, hp.avoid⟩⟩
  intro Z
  set k := #Z with hk
  let W : ℕ → ℕ := fun i => A0 + c0 * (i + 1)
  let Y : ℕ → ℕ := fun i => pz Z (B0 + d0 * (i + 1))
  have hW : Monotone W := fun a b h => by
    simp only [W]; have := Nat.mul_le_mul_left c0 (Nat.add_le_add_right h 1); omega
  have hY : Monotone Y := fun a b h => by
    simp only [Y, pz]
    have := LZ_mono Z (a := B0 + d0 * (a + 1) + 1) (b := B0 + d0 * (b + 1) + 1)
      (by have := Nat.mul_le_mul_left d0 (Nat.add_le_add_right h 1); omega)
    omega
  let φ : ℕ → ℕ := fun i => #(Z.filter (· < W i + Y i))
  have hφ : Monotone φ := fun a b h =>
    card_le_card (monotone_filter_right _ fun x _ hx => by
      have := hW h; have := hY h; omega)
  obtain ⟨i, hik, hi⟩ := exists_fixed hφ (k := k) (card_filter_le _ _)
  set w := W i with hw
  set y := Y i with hy
  set S := w + y with hS
  obtain ⟨hyZ, hyfree⟩ := pz_spec Z (B0 + d0 * (i + 1))
  change y ∉ Z at hyZ
  change free Z y = _ at hyfree
  have hwdef : w = A0 + c0 * (i + 1) := rfl
  have hwpos : 1 ≤ w := by rw [hwdef]; omega
  have hcnt : #(Z.filter (· < S)) = i := hi
  have hZy : #(Z.filter (· < y)) ≤ i :=
    hcnt ▸ card_le_card (monotone_filter_right _ fun x _ hx => by omega)
  have hyeq := free_add_card Z y
  -- the forbidden sets of the two parts
  let Z0 : Finset ℕ := insert y (Z.filter (· < S))
  have hZ0 : #Z0 = i + 1 := by
    rw [card_insert_of_notMem (by simp [hyZ]), hcnt]
  let Z1 : Finset ℕ := (Z.filter (S ≤ ·)).image (· - S)
  have hZ1 : #Z1 + i ≤ k := by
    have h1 : #Z1 ≤ #(Z.filter (S ≤ ·)) := card_image_le
    have h2 := card_filter_add_card_filter_not (s := Z) (fun x => x < S)
    simp only [not_lt] at h2
    rw [hcnt] at h2
    omega
  obtain ⟨p0, hp0'⟩ := hp0 Z0
  obtain ⟨p1, hp1'⟩ := hp1 Z1
  have hLB0 : LZ Z0 (B0 + d0 * (i + 1)) ≤ y := by
    refine Nat.find_min' _ ?_
    have : free Z0 y = free Z y := by
      unfold free
      congr 1
      ext x
      simp only [mem_filter, mem_range, Z0, mem_insert, not_or]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun h => h3 ⟨h, by omega⟩⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega, fun h => h2 h.1⟩
    rw [this, hyfree]
  rw [hZ0] at hp0'
  -- the combined positions
  let pos : V → ℕ := fun v => if v ∈ S1 then (if col v = col ρ1 then y + p1 v else w + p1 v)
    else p0 v
  have hpos0 : ∀ v ∈ S0, pos v = p0 v := fun v hv => by
    simp only [pos, if_neg (disjoint_left.1 hdisj hv)]
  have hpos1 : ∀ v ∈ S1, col v = col ρ1 → pos v = y + p1 v := fun v hv hc => by
    simp only [pos, if_pos hv, if_pos hc]
  have hpos1' : ∀ v ∈ S1, col v ≠ col ρ1 → pos v = w + p1 v := fun v hv hc => by
    simp only [pos, if_pos hv, if_neg hc]
  have hρ1 : ρ1 ≠ ρ := fun h => hcol (h ▸ rfl)
  -- the three kinds of edges
  have e0 : ∀ v ∈ S0, v ≠ ρ → pos v + pos (par v) < S ∧ pos v + pos (par v) ≠ y ∧
      pos v + pos (par v) = p0 v + p0 (par v) := by
    intro v hv hvρ
    have hpv := h0.par_mem v hv hvρ
    have hc := h0.par_col v hv hvρ
    rw [hpos0 v hv, hpos0 _ hpv]
    refine ⟨?_, fun h => hp0'.avoid v hv hvρ (h ▸ mem_insert_self _ _), rfl⟩
    by_cases hcv : col v = col ρ
    · have := hp0'.lt1 v hv hcv
      have := hp0'.lt2 _ hpv (by rw [← hcv]; exact hc)
      omega
    · have := hp0'.lt2 v hv hcv
      have := hp0'.lt1 _ hpv (bool3 _ _ _ hc (Ne.symm hcv))
      omega
  have e1 : pos ρ1 + pos (par ρ1) = y := by
    rw [hpos1 ρ1 h1.mem rfl, hpar, hpos0 ρ h0.mem, hp1'.root, hp0'.root]; simp
  have e2 : ∀ v ∈ S1, v ≠ ρ1 → pos v + pos (par v) = S + (p1 v + p1 (par v)) := by
    intro v hv hvρ
    have hpv := h1.par_mem v hv hvρ
    have hc := h1.par_col v hv hvρ
    by_cases hcv : col v = col ρ1
    · rw [hpos1 v hv hcv, hpos1' _ hpv (by rw [← hcv]; exact hc)]; omega
    · rw [hpos1' v hv hcv, hpos1 _ hpv (bool3 _ _ _ hc (Ne.symm hcv))]; omega
  have hside : ∀ v, col v ≠ col ρ ↔ col v = col ρ1 := by
    intro v
    constructor
    · intro h; exact bool3 _ _ _ h hcol
    · intro h; rw [h]; exact hcol
  refine ⟨pos, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hpos0 ρ h0.mem, hp0'.root]
  · intro v hv u hu hcvu heq
    rcases mem_union.1 hv with hv | hv <;> rcases mem_union.1 hu with hu | hu
    · rw [hpos0 v hv, hpos0 u hu] at heq; exact hp0'.inj v hv u hu hcvu heq
    · exfalso
      by_cases hc : col u = col ρ1
      · have := hp0'.lt2 v hv (by rw [hcvu, hside]; exact hc)
        rw [hpos0 v hv, hpos1 u hu hc] at heq; omega
      · have := hp0'.lt1 v hv (by by_contra h; exact hc (hcvu ▸ (hside v).1 h))
        rw [hpos0 v hv, hpos1' u hu hc] at heq; omega
    · exfalso
      by_cases hc : col v = col ρ1
      · have := hp0'.lt2 u hu (by rw [← hcvu, hside]; exact hc)
        rw [hpos0 u hu, hpos1 v hv hc] at heq; omega
      · have := hp0'.lt1 u hu (by by_contra h; exact hc (hcvu.symm ▸ (hside u).1 h))
        rw [hpos0 u hu, hpos1' v hv hc] at heq; omega
    · by_cases hc : col v = col ρ1
      · rw [hpos1 v hv hc, hpos1 u hu (hcvu ▸ hc)] at heq
        exact hp1'.inj v hv u hu hcvu (by omega)
      · rw [hpos1' v hv hc, hpos1' u hu (hcvu ▸ hc)] at heq
        exact hp1'.inj v hv u hu hcvu (by omega)
  · intro v hv hc
    have hm : c0 * (i + 1) + d1 * #Z1 ≤ c0 + max c0 d1 * k := by
      have h1 : c0 * i ≤ max c0 d1 * i := Nat.mul_le_mul_right _ (le_max_left _ _)
      have h2 : d1 * #Z1 ≤ max c0 d1 * #Z1 := Nat.mul_le_mul_right _ (le_max_right _ _)
      have h3 : max c0 d1 * (i + #Z1) ≤ max c0 d1 * k := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add] at h3
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rcases mem_union.1 hv with hv | hv
    · have := hp0'.lt1 v hv hc; rw [hpos0 v hv]; omega
    · have hc1 : col v ≠ col ρ1 := fun h => (hside v).2 h hc
      have := hp1'.lt2 v hv hc1; rw [hpos1' v hv hc1]; omega
  · intro v hv hc
    have hm : d0 * (i + 1) + c1 * #Z1 ≤ d0 + max d0 c1 * k := by
      have h1 : d0 * i ≤ max d0 c1 * i := Nat.mul_le_mul_right _ (le_max_left _ _)
      have h2 : c1 * #Z1 ≤ max d0 c1 * #Z1 := Nat.mul_le_mul_right _ (le_max_right _ _)
      have h3 : max d0 c1 * (i + #Z1) ≤ max d0 c1 * k := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add] at h3
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hy1 : y + 1 ≤ LZ Z (B0 + d0 * (i + 1) + 1) := by
      have := le_LZ Z (B0 + d0 * (i + 1) + 1)
      change pz Z _ + 1 ≤ _; unfold pz; omega
    rcases mem_union.1 hv with hv | hv
    · have := hp0'.lt2 v hv hc; rw [hpos0 v hv]
      have := LZ_mono Z (a := B0 + d0 * (i + 1) + 1) (b := B0 + d0 + A1 + max d0 c1 * k)
        (by omega)
      omega
    · have hc1 : col v = col ρ1 := (hside v).1 hc
      have h1 := hp1'.lt1 v hv hc1
      rw [hpos1 v hv hc1]
      have h2 := add_le_LZ hyfree (t := A1 + c1 * #Z1) (by omega)
      have h3 := LZ_mono Z (a := B0 + d0 * (i + 1) + (A1 + c1 * #Z1))
        (b := B0 + d0 + A1 + max d0 c1 * k) (by omega)
      omega
  · intro v hv u hu hvρ huρ heq
    have hρ1S0 : ρ1 ∉ S0 := disjoint_right.1 hdisj h1.mem
    rcases mem_union.1 hv with hv | hv <;> rcases mem_union.1 hu with hu | hu
    · obtain ⟨-, -, hv3⟩ := e0 v hv hvρ
      obtain ⟨-, -, hu3⟩ := e0 u hu huρ
      exact hp0'.sums v hv u hu hvρ huρ (by omega)
    · exfalso
      obtain ⟨hv1, hv2, -⟩ := e0 v hv hvρ
      by_cases hu1 : u = ρ1
      · subst hu1; omega
      · rw [e2 u hu hu1] at heq; omega
    · exfalso
      obtain ⟨hu1', hu2, -⟩ := e0 u hu huρ
      by_cases hv1 : v = ρ1
      · subst hv1; omega
      · rw [e2 v hv hv1] at heq; omega
    · by_cases hv1 : v = ρ1 <;> by_cases hu1 : u = ρ1
      · rw [hv1, hu1]
      · exfalso; rw [hv1, e1, e2 u hu hu1] at heq; omega
      · exfalso; rw [hu1, e1, e2 v hv hv1] at heq; omega
      · rw [e2 v hv hv1, e2 u hu hu1] at heq
        exact hp1'.sums v hv u hu hv1 hu1 (by omega)
  · intro v hv hvρ hZ
    rcases mem_union.1 hv with hv | hv
    · obtain ⟨hv1, -, hv3⟩ := e0 v hv hvρ
      apply hp0'.avoid v hv hvρ
      rw [← hv3]
      exact mem_insert_of_mem (mem_filter.2 ⟨hZ, hv1⟩)
    · by_cases hv1 : v = ρ1
      · subst hv1; rw [e1] at hZ; exact hyZ hZ
      · rw [e2 v hv hv1] at hZ
        apply hp1'.avoid v hv hv1
        exact mem_image.2 ⟨_, mem_filter.2 ⟨hZ, by omega⟩, by omega⟩
  · intro v hv hc
    have hm : (d0 + 1) * i + c1 * #Z1 ≤ max (d0 + 1) c1 * k := by
      have h1 : (d0 + 1) * i ≤ max (d0 + 1) c1 * i := Nat.mul_le_mul_right _ (le_max_left _ _)
      have h2 : c1 * #Z1 ≤ max (d0 + 1) c1 * #Z1 := Nat.mul_le_mul_right _ (le_max_right _ _)
      have h3 : max (d0 + 1) c1 * (i + #Z1) ≤ max (d0 + 1) c1 * k :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add] at h3
      omega
    have hyb : y ≤ B0 + d0 + (d0 + 1) * i := by
      have : d0 * (i + 1) + i = d0 + (d0 + 1) * i := by ring
      omega
    rcases mem_union.1 hv with hv | hv
    · have := hp0'.lt2 v hv hc; rw [hpos0 v hv]; omega
    · have hc1 : col v = col ρ1 := (hside v).1 hc
      have := hp1'.lt1 v hv hc1
      rw [hpos1 v hv hc1]
      omega


theorem bush_arith {P D r : ℕ} (hr : r ≤ P) (hD : 2 * P ≤ D + r) :
    bQ P r ≤ r ∧ 2 * bQ P r ≤ bC P r ∧ 57 * bC P r ≤ 30 * P + 8 * (D - P) + 54 := by
  simp only [bQ, bC, bB]
  omega


end Pieces

/-! ## Lemma `lists` -/

/-- Weight `-1` for a step of length exactly `-u`, else `1`. -/
def stepW (u a k : ℕ) : ℤˣ := if a + u = k then -1 else 1

theorem sign_steps {n u : ℕ} (hu : 1 ≤ u) (ρ : Equiv.Perm (Fin n))
    (hρ : ∀ k : Fin n, (ρ k : ℕ) + 2 * u = k ∨ (ρ k : ℕ) + u = k ∨ (ρ k : ℕ) = k ∨
      (ρ k : ℕ) = k + u) :
    Equiv.Perm.sign ρ = ∏ k, stepW u (ρ k) k := by
  suffices H : ∀ N, ∀ ρ : Equiv.Perm (Fin n), (∀ k : Fin n, (ρ k : ℕ) + 2 * u = k ∨
      (ρ k : ℕ) + u = k ∨ (ρ k : ℕ) = k ∨ (ρ k : ℕ) = k + u) →
      (∀ k : Fin n, N ≤ (k : ℕ) → ρ k = k) → Equiv.Perm.sign ρ = ∏ k, stepW u (ρ k) k from
    H n ρ hρ (fun k hk => absurd k.2 (by omega))
  intro N
  induction N with
  | zero =>
    intro ρ _ hfix
    have : ρ = 1 := Equiv.ext fun k => hfix k (Nat.zero_le _)
    subst this
    rw [Equiv.Perm.sign_one]
    symm
    apply Finset.prod_eq_one
    intro k _
    rw [Equiv.Perm.one_apply]
    unfold stepW
    rw [if_neg (by omega)]
  | succ N ih =>
    intro ρ hρ hfix
    by_cases hN : n ≤ N
    · exact ih ρ hρ fun k hk => absurd k.2 (by omega)
    set k0 : Fin n := ⟨N, by omega⟩ with hk0
    have hk0v : (k0 : ℕ) = N := rfl
    by_cases h0 : ρ k0 = k0
    · refine ih ρ hρ fun k hk => ?_
      rcases Nat.eq_or_lt_of_le hk with h | h
      · have : k = k0 := Fin.ext h.symm
        rw [this, h0]
      · exact hfix k h
    set w := ρ.symm k0 with hw
    have hρw : ρ w = k0 := by simp [hw]
    have hwk0 : w ≠ k0 := fun h => h0 (by rw [← h, hρw, h])
    have hwlt : (w : ℕ) < N := by
      by_contra hc
      have hc' : N + 1 ≤ (w : ℕ) := by
        rcases Nat.eq_or_lt_of_le (not_lt.mp hc) with h | h
        · exact absurd (Fin.ext h.symm) hwk0
        · exact h
      have := hfix w hc'
      rw [hρw] at this
      exact hwk0 this.symm
    have hρk0lt : (ρ k0 : ℕ) < N := by
      by_contra hc
      have hc' : N + 1 ≤ (ρ k0 : ℕ) := by
        rcases Nat.eq_or_lt_of_le (not_lt.mp hc) with h | h
        · exact absurd (Fin.ext h.symm) h0
        · exact h
      have := hfix (ρ k0) hc'
      exact h0 (ρ.injective this)
    have hwv : (w : ℕ) + u = N := by
      have := hρ w
      rw [hρw, hk0v] at this
      omega
    have hk0d : (ρ k0 : ℕ) + 2 * u = N ∨ (ρ k0 : ℕ) + u = N := by
      have := hρ k0
      rw [hk0v] at this
      omega
    have hne : k0 ≠ ρ k0 := fun h => h0 h.symm
    set ρ' := Equiv.swap k0 (ρ k0) * ρ with hρ'
    have happ : ∀ x, ρ' x = if x = k0 then k0 else if x = w then ρ k0 else ρ x := by
      intro x
      simp only [hρ', Equiv.Perm.mul_apply]
      split_ifs with h1 h2
      · subst h1; exact Equiv.swap_apply_right _ _
      · subst h2; rw [hρw]; exact Equiv.swap_apply_left _ _
      · refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
        · intro h; apply h2; rw [← hρw] at h; exact ρ.injective h
        · intro h; exact h1 (ρ.injective h)
    have hval : ∀ x : Fin n, x = k0 ↔ (x : ℕ) = N := fun x => by
      rw [Fin.ext_iff]
    have hvalw : ∀ x : Fin n, x = w ↔ (x : ℕ) = w := fun x => by
      rw [Fin.ext_iff]
    have hρ'd : ∀ k : Fin n, (ρ' k : ℕ) + 2 * u = k ∨ (ρ' k : ℕ) + u = k ∨ (ρ' k : ℕ) = k ∨
        (ρ' k : ℕ) = k + u := by
      intro k
      rw [happ k]
      split_ifs with h1 h2
      · subst h1; omega
      · subst h2; omega
      · exact hρ k
    have hfix' : ∀ k : Fin n, N ≤ (k : ℕ) → ρ' k = k := by
      intro k hk
      rw [happ k]
      split_ifs with h1 h2
      · exact h1.symm
      · subst h2; omega
      · rcases Nat.eq_or_lt_of_le hk with h | h
        · exact absurd (Fin.ext h.symm) h1
        · exact hfix k h
    have hih := ih ρ' hρ'd hfix'
    have key : ∃ z, ∀ x, stepW u (ρ' x) x = (if x = z then -1 else 1) * stepW u (ρ x) x := by
      have hk0w : k0 ≠ w := Ne.symm hwk0
      rcases hk0d with h | h
      · refine ⟨w, fun x => ?_⟩
        rw [happ x]
        by_cases h1 : x = k0
        · rw [if_pos h1, h1, if_neg hk0w]
          simp only [stepW]
          rw [if_neg (by omega), if_neg (by omega)]
          simp
        · by_cases h2 : x = w
          · rw [if_neg h1, if_pos h2, h2, if_pos rfl, hρw]
            simp only [stepW]
            rw [if_pos (by omega), if_neg (by omega)]
            simp
          · simp only [if_neg h1, if_neg h2, one_mul]
      · refine ⟨k0, fun x => ?_⟩
        rw [happ x]
        by_cases h1 : x = k0
        · rw [if_pos h1, h1, if_pos rfl]
          simp only [stepW]
          rw [if_neg (by omega), if_pos (by omega)]
          simp
        · by_cases h2 : x = w
          · rw [if_neg h1, if_pos h2, h2, if_neg hwk0, hρw]
            simp only [stepW]
            rw [if_neg (by omega), if_neg (by omega)]
            simp
          · simp only [if_neg h1, if_neg h2, one_mul]
    obtain ⟨z, hpt⟩ := key
    have hprod : ∏ x, stepW u (ρ' x) x = -∏ x, stepW u (ρ x) x := by
      rw [Finset.prod_congr rfl fun x _ => hpt x, Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simp
    have hsign : Equiv.Perm.sign ρ' = -Equiv.Perm.sign ρ := by
      rw [hρ', Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]
      simp
    rw [← neg_neg (Equiv.Perm.sign ρ), ← hsign, hih, hprod, neg_neg]

open MvPolynomial in
theorem coeff_top_mul {σ R : Type*} [CommRing R] {A1 B1 A2 B2 : MvPolynomial σ R} {d1 d2 : ℕ}
    (ha1 : A1.totalDegree ≤ d1) (hb1 : B1.totalDegree ≤ d1)
    (h1 : ∀ m : σ →₀ ℕ, d1 ≤ m.degree → coeff m A1 = coeff m B1)
    (ha2 : A2.totalDegree ≤ d2) (hb2 : B2.totalDegree ≤ d2)
    (h2 : ∀ m : σ →₀ ℕ, d2 ≤ m.degree → coeff m A2 = coeff m B2) :
    ∀ m : σ →₀ ℕ, d1 + d2 ≤ m.degree → coeff m (A1 * A2) = coeff m (B1 * B2) := by
  classical
  intro m hm
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : x.1 + x.2 = m := mem_antidiagonal.mp hx
  have hdeg : x.1.degree + x.2.degree = m.degree := by rw [← hx', map_add]
  have z : ∀ (P : MvPolynomial σ R) (d : ℕ) (mm : σ →₀ ℕ), P.totalDegree ≤ d → d < mm.degree →
      coeff mm P = 0 := fun P d mm hP hd => coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hP hd)
  by_cases h : d1 ≤ x.1.degree
  · by_cases h' : d2 ≤ x.2.degree
    · rw [h1 _ h, h2 _ h']
    · rw [z A1 d1 x.1 ha1 (by omega), z B1 d1 x.1 hb1 (by omega), zero_mul, zero_mul]
  · rw [z A2 d2 x.2 ha2 (by omega), z B2 d2 x.2 hb2 (by omega), mul_zero, mul_zero]

open MvPolynomial in
theorem coeff_top_prod {κ σ R : Type*} [CommRing R] (s : Finset κ)
    (A B : κ → MvPolynomial σ R) (d : κ → ℕ)
    (hA : ∀ k ∈ s, (A k).totalDegree ≤ d k) (hB : ∀ k ∈ s, (B k).totalDegree ≤ d k)
    (h : ∀ k ∈ s, ∀ m : σ →₀ ℕ, d k ≤ m.degree → coeff m (A k) = coeff m (B k)) :
    (∏ k ∈ s, A k).totalDegree ≤ ∑ k ∈ s, d k ∧ (∏ k ∈ s, B k).totalDegree ≤ ∑ k ∈ s, d k ∧
    ∀ m : σ →₀ ℕ, ∑ k ∈ s, d k ≤ m.degree → coeff m (∏ k ∈ s, A k) = coeff m (∏ k ∈ s, B k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨i1, i2, i3⟩ := ih (fun k hk => hA k (mem_insert_of_mem hk))
      (fun k hk => hB k (mem_insert_of_mem hk)) (fun k hk => h k (mem_insert_of_mem hk))
    have ma := mem_insert_self a s
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    exact ⟨(totalDegree_mul _ _).trans (add_le_add (hA a ma) i1),
      (totalDegree_mul _ _).trans (add_le_add (hB a ma) i2),
      coeff_top_mul (hA a ma) (hB a ma) (h a ma) i1 i2 i3⟩

open MvPolynomial in
theorem prod_X_pow_eq {n : ℕ} (e : Fin n → ℕ) :
    ∏ i, (X i : MvPolynomial (Fin n) ℤ) ^ e i =
      monomial (Finsupp.equivFunOnFinite.symm e) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp

open MvPolynomial in
/-- The Vandermonde product expanded over permutations. -/
theorem vdm_expand (n : ℕ) :
    (∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) ℤ)) =
      ∑ σ : Equiv.Perm (Fin n), C ((Equiv.Perm.sign σ : ℤ)) *
        monomial (Finsupp.equivFunOnFinite.symm fun i => (σ i : ℕ)) 1 := by
  rw [← Matrix.det_vandermonde, ← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← prod_X_pow_eq]
  simp [Matrix.vandermonde_apply]

open MvPolynomial in
theorem coeff_vdm_sq (n : ℕ) (t : Fin n → ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm t)
      ((∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) ℤ)) *
        ∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) ℤ)) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        if ∀ i, (σ i : ℕ) + τ i = t i then
          ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ)) else 0 := by
  classical
  rw [vdm_expand, Finset.sum_mul_sum, coeff_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [coeff_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [mul_mul_mul_comm, ← map_mul, monomial_mul, one_mul, coeff_C_mul, coeff_monomial]
  have : (Finsupp.equivFunOnFinite.symm (fun i => (σ i : ℕ)) +
      Finsupp.equivFunOnFinite.symm fun i => (τ i : ℕ)) = Finsupp.equivFunOnFinite.symm t ↔
      ∀ i, (σ i : ℕ) + τ i = t i := by
    rw [Finsupp.ext_iff]
    simp
  by_cases hc : ∀ i, (σ i : ℕ) + τ i = t i
  · rw [if_pos (this.mpr hc), if_pos hc, mul_one]
  · rw [if_neg (fun h => hc (this.mp h)), if_neg hc, mul_zero]

theorem pair_sign {n u : ℕ} (hu : 1 ≤ u) (π : Equiv.Perm (Fin n))
    (hπ : ∀ k : Fin n, (π k : ℕ) + 2 * u = k ∨ (π k : ℕ) + u = k ∨ (π k : ℕ) = k ∨
      (π k : ℕ) = k + u)
    (σ τ : Equiv.Perm (Fin n)) (h : ∀ i, (σ i : ℕ) + τ i = π i + (n - 1 - i)) :
    Equiv.Perm.sign σ * Equiv.Perm.sign τ =
      Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) * ∏ k, stepW u (π k) k := by
  set β : Equiv.Perm (Fin n) := Fin.revPerm * τ with hβ
  set ρ : Equiv.Perm (Fin n) := σ * β⁻¹ with hρ
  have hρβ : ∀ k, ρ (β k) = σ k := fun k => by simp [hρ]
  have hβv : ∀ k, (β k : ℕ) = n - 1 - τ k := fun k => by
    simp only [hβ, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
    omega
  have hρd : ∀ m : Fin n, (ρ m : ℕ) + 2 * u = m ∨ (ρ m : ℕ) + u = m ∨ (ρ m : ℕ) = m ∨
      (ρ m : ℕ) = m + u := by
    intro m
    obtain ⟨k, rfl⟩ := β.surjective m
    rw [hρβ, hβv]
    have := h k
    have := hπ k
    have := (τ k).2
    have := k.2
    omega
  have hprod : ∏ m, stepW u (ρ m) m = ∏ k, stepW u (π k) k := by
    rw [← Equiv.prod_comp β]
    refine prod_congr rfl fun k _ => ?_
    rw [hρβ, hβv]
    have := h k
    have := (τ k).2
    have := k.2
    unfold stepW
    split_ifs <;> first | rfl | (exfalso; omega)
  have hσ : σ = ρ * β := by simp [hρ]
  have e2 : Equiv.Perm.sign β = Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) *
      Equiv.Perm.sign τ := by rw [hβ, Equiv.Perm.sign_mul]
  have e3 := sign_steps hu ρ hρd
  clear_value ρ β
  rw [hσ, Equiv.Perm.sign_mul, e2, e3, hprod,
    mul_assoc, mul_assoc, Int.units_mul_self, mul_one, mul_comm]

open MvPolynomial in
theorem top_VW {n : ℕ} (y : Fin n → ℤ) :
    (∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) ℤ)).totalDegree ≤
      ∑ i : Fin n, ∑ _j ∈ Ioi i, 1 ∧
    (∏ i : Fin n, ∏ j ∈ Ioi i, ((X j + C (y j)) - (X i + C (y i)) : MvPolynomial (Fin n) ℤ)
      ).totalDegree ≤ ∑ i : Fin n, ∑ _j ∈ Ioi i, 1 ∧
    ∀ m : Fin n →₀ ℕ, ∑ i : Fin n, ∑ _j ∈ Ioi i, 1 ≤ m.degree →
      coeff m (∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin n) ℤ)) =
      coeff m (∏ i : Fin n, ∏ j ∈ Ioi i, ((X j + C (y j)) - (X i + C (y i)))) := by
  classical
  have hX : ∀ j : Fin n, (X j : MvPolynomial (Fin n) ℤ).totalDegree ≤ 1 :=
    fun j => (totalDegree_X j).le
  have inner := fun i : Fin n => coeff_top_prod (Ioi i)
    (fun j => (X j - X i : MvPolynomial (Fin n) ℤ)) (fun j => (X j + C (y j)) - (X i + C (y i)))
    (fun _ => 1)
    (fun j _ => (totalDegree_sub _ _).trans (max_le (hX j) (hX i)))
    (fun j _ => (totalDegree_sub _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le (hX j) (by rw [totalDegree_C]; omega)))
      ((totalDegree_add _ _).trans (max_le (hX i) (by rw [totalDegree_C]; omega)))))
    (fun _ _ m hm => by
      have hm0 : m ≠ 0 := by rintro rfl; simp at hm
      have hC : ∀ a : ℤ, coeff m (C a : MvPolynomial (Fin n) ℤ) = 0 := fun a => by
        rw [coeff_C, if_neg (Ne.symm hm0)]
      simp only [coeff_sub, coeff_add, hC]
      ring)
  exact coeff_top_prod univ _ _ _ (fun i _ => (inner i).1) (fun i _ => (inner i).2.1)
    (fun i _ => (inner i).2.2)

open MvPolynomial in
/-- Core of Lemma `lists`: the exponent of child `k` is `π k + (n - 1 - k)` for a permutation
`π` with steps in `{-2u, -u, 0, u}`. -/
theorem lists_core {n u : ℕ} (hu : 1 ≤ u) (π : Equiv.Perm (Fin n))
    (hπ : ∀ k : Fin n, (π k : ℕ) + 2 * u = k ∨ (π k : ℕ) + u = k ∨ (π k : ℕ) = k ∨
      (π k : ℕ) = k + u)
    (y : Fin n → ℤ) (S : Fin n → Finset ℤ) (hS : ∀ k, (π k : ℕ) + (n - 1 - k) < #(S k)) :
    ∃ x : Fin n → ℤ, (∀ k, x k ∈ S k) ∧ Function.Injective x ∧
      Function.Injective (fun k => x k + y k) := by
  classical
  set t : Fin n → ℕ := fun k => (π k : ℕ) + (n - 1 - k) with ht
  set T : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm t with hT
  set V : MvPolynomial (Fin n) ℤ := ∏ i : Fin n, ∏ j ∈ Ioi i, (X j - X i) with hV
  set W : MvPolynomial (Fin n) ℤ :=
    ∏ i : Fin n, ∏ j ∈ Ioi i, ((X j + C (y j)) - (X i + C (y i))) with hW
  set N : ℕ := ∑ i : Fin n, ∑ _j ∈ Ioi i, 1 with hN
  obtain ⟨hVd, hWd, hVW⟩ := top_VW y
  have hdegT : T.degree = N + N := by
    have h1 : N = ∑ k : Fin n, (n - 1 - k) := by
      rw [hN]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_const, smul_eq_mul, mul_one, Fin.card_Ioi]
    have h2 : ∑ k : Fin n, (π k : ℕ) = ∑ k : Fin n, (k : ℕ) := Equiv.sum_comp π (fun k => (k : ℕ))
    have h3 : ∑ k : Fin n, (k : ℕ) = ∑ k : Fin n, (n - 1 - k) := by
      rw [← Equiv.sum_comp Fin.revPerm (fun k => (k : ℕ))]
      refine sum_congr rfl fun k _ => ?_
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [Finsupp.degree_eq_sum, hT]
    simp only [Finsupp.coe_equivFunOnFinite_symm, ht]
    rw [sum_add_distrib, h2, h3, ← h1]
  have hsq : coeff T (V * V) ≠ 0 := by
    rw [hT, hV, coeff_vdm_sq]
    set c : ℤ := ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) *
      ∏ k, stepW u (π k) k : ℤˣ) : ℤ) with hc
    have hterm : ∀ σ τ : Equiv.Perm (Fin n), (if ∀ i, (σ i : ℕ) + τ i = t i then
        ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ)) else 0) =
        c * (if ∀ i, (σ i : ℕ) + τ i = t i then 1 else 0) := by
      intro σ τ
      split_ifs with hv
      · rw [mul_one, ← Units.val_mul, pair_sign hu π hπ σ τ hv]
      · rw [mul_zero]
    simp only [hterm, ← Finset.mul_sum]
    refine mul_ne_zero (Units.ne_zero _) (ne_of_gt ?_)
    refine Finset.sum_pos' (fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num) ⟨π,
      mem_univ _, Finset.sum_pos' (fun _ _ => by split_ifs <;> norm_num) ⟨Fin.revPerm,
      mem_univ _, ?_⟩⟩
    rw [if_pos]
    · norm_num
    · intro i
      simp only [ht, Fin.revPerm_apply, Fin.val_rev]
      omega
  have hne : coeff T (V * W) ≠ 0 := by
    rwa [← coeff_top_mul hVd hVd (fun _ _ => rfl) hVd hWd hVW T (by omega)]
  have htot : (V * W).totalDegree = T.degree :=
    le_antisymm ((totalDegree_mul _ _).trans ((add_le_add hVd hWd).trans hdegT.ge)) (le_totalDegree (mem_support_iff.mpr hne))
  obtain ⟨s, hsS, hev⟩ := combinatorial_nullstellensatz_exists_eval_nonzero (V * W) T hne htot S
    (fun i => by simpa [hT, ht] using hS i)
  rw [map_mul] at hev
  refine ⟨s, hsS, ?_, ?_⟩
  · have h1 := left_ne_zero_of_mul hev
    simp only [hV, map_prod, map_sub, eval_X] at h1
    rw [← Matrix.det_vandermonde] at h1
    exact Matrix.det_vandermonde_ne_zero_iff.mp h1
  · have h1 := right_ne_zero_of_mul hev
    simp only [hW, map_prod, map_sub, map_add, eval_X, eval_C] at h1
    rw [← Matrix.det_vandermonde (fun k => s k + y k)] at h1
    exact Matrix.det_vandermonde_ne_zero_iff.mp h1

theorem lists_core_nat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι ≃ Fin (Fintype.card ι)) {u : ℕ} (hu : 1 ≤ u) (π : Equiv.Perm (Fin (Fintype.card ι)))
    (hπ : ∀ k : Fin (Fintype.card ι), (π k : ℕ) + 2 * u = k ∨ (π k : ℕ) + u = k ∨
      (π k : ℕ) = k ∨ (π k : ℕ) = k + u)
    (y : ι → ℕ) (L : ι → Finset ℕ)
    (hL : ∀ i, (π (b i) : ℕ) + (Fintype.card ι - 1 - b i) < #(L i)) :
    ∃ x : ι → ℕ, (∀ i, x i ∈ L i) ∧ Function.Injective x ∧
      Function.Injective (fun i => x i + y i) := by
  obtain ⟨x', hx'S, hinj, hinj2⟩ := lists_core hu π hπ (fun k => (y (b.symm k) : ℤ))
    (fun k => (L (b.symm k)).image (Nat.cast : ℕ → ℤ))
    (fun k => by
      rw [card_image_of_injective _ Nat.cast_injective]
      simpa using hL (b.symm k))
  have hmem : ∀ i, ∃ m ∈ L i, (m : ℤ) = x' (b i) := fun i => by simpa using hx'S (b i)
  choose x hxL hxe using hmem
  refine ⟨x, hxL, fun i1 i2 h => ?_, fun i1 i2 h => ?_⟩
  · apply b.injective
    apply hinj
    rw [← hxe, ← hxe, h]
  · apply b.injective
    apply hinj2
    simp only [Equiv.symm_apply_apply]
    rw [← hxe, ← hxe]
    exact_mod_cast h

/-- `f` permutes `range L` with steps in `{-2u, -u, 0, u}`: `r` steps `-2u`, `s` steps `-u`,
`2r + s` steps `u`. -/
def Blk (u L r s : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ k < L, f k < L) ∧ (∀ k1 < L, ∀ k2 < L, f k1 = f k2 → k1 = k2) ∧
  (∀ k < L, f k + 2 * u = k ∨ f k + u = k ∨ f k = k ∨ f k = k + u) ∧
  #((range L).filter fun k => f k + 2 * u = k) = r ∧
  #((range L).filter fun k => f k + u = k) = s ∧
  #((range L).filter fun k => f k = k + u) = 2 * r + s

theorem card_filter_append (Q : ℕ → ℕ → Prop) [∀ a b, Decidable (Q a b)] (L1 L2 : ℕ)
    (hQ : ∀ a b, Q (a + L1) (b + L1) ↔ Q a b) (f1 f2 : ℕ → ℕ) :
    #((range (L1 + L2)).filter fun k => Q (if k < L1 then f1 k else f2 (k - L1) + L1) k) =
      #((range L1).filter fun k => Q (f1 k) k) + #((range L2).filter fun k => Q (f2 k) k) := by
  rw [card_filter, card_filter, card_filter, sum_range_add]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    rw [if_pos (mem_range.mp hk)]
  · refine sum_congr rfl fun k _ => ?_
    rw [if_neg (show ¬(L1 + k < L1) by omega), Nat.add_sub_cancel_left, add_comm L1 k]
    exact if_congr (hQ _ _) rfl rfl

theorem Blk.append {u L1 L2 r1 r2 s1 s2 : ℕ} {f1 f2 : ℕ → ℕ} (h1 : Blk u L1 r1 s1 f1)
    (h2 : Blk u L2 r2 s2 f2) :
    Blk u (L1 + L2) (r1 + r2) (s1 + s2) (fun k => if k < L1 then f1 k else f2 (k - L1) + L1) := by
  obtain ⟨a1, b1, c1, d1, e1, g1⟩ := h1
  obtain ⟨a2, b2, c2, d2, e2, g2⟩ := h2
  refine ⟨fun k hk => ?_, fun k1 hk1 k2 hk2 h => ?_, fun k hk => ?_, ?_, ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · have := a1 k h; omega
    · have := a2 (k - L1) (by omega); omega
  · dsimp only at h
    split_ifs at h with h3 h4 h4
    · exact b1 k1 h3 k2 h4 h
    · have := a1 k1 h3; omega
    · have := a1 k2 h4; omega
    · have := b2 (k1 - L1) (by omega) (k2 - L1) (by omega) (by omega); omega
  · dsimp only
    split_ifs with h
    · exact c1 k h
    · have := c2 (k - L1) (by omega); omega
  · rw [card_filter_append (fun a b => a + 2 * u = b) L1 L2 (fun a b => by omega), d1, d2]
  · rw [card_filter_append (fun a b => a + u = b) L1 L2 (fun a b => by omega), e1, e2]
  · rw [card_filter_append (fun a b => a = b + u) L1 L2 (fun a b => by omega), g1, g2]
    ring

/-- One block: `p` three-cycles `(k, k+u, k+2u)` and `q` transpositions `(k, k+u)`. -/
def blkF (u p q : ℕ) (k : ℕ) : ℕ :=
  if k < p + q then k + u else if k < u then k else if k < u + p then k + u
  else if k < u + p + q then k - u else if k < 2 * u then k else if k < 2 * u + p then k - 2 * u
  else k

theorem blk_basic {u p q ℓ : ℕ} (hu : 1 ≤ u) (hpq : p + q ≤ u) (hℓ : u + q ≤ ℓ)
    (hℓ' : 0 < p → 2 * u + p ≤ ℓ) : Blk u ℓ p q (blkF u p q) := by
  refine ⟨fun k hk => ?_, fun k1 hk1 k2 hk2 h => ?_, fun k hk => ?_, ?_, ?_, ?_⟩
  · unfold blkF; split_ifs <;> omega
  · unfold blkF at h; split_ifs at h <;> omega
  · unfold blkF; split_ifs <;> omega
  · have : (range ℓ).filter (fun k => blkF u p q k + 2 * u = k) = Ico (2 * u) (2 * u + p) := by
      ext k
      simp only [mem_filter, mem_range, mem_Ico]
      unfold blkF
      split_ifs <;> omega
    rw [this, Nat.card_Ico]
    omega
  · have : (range ℓ).filter (fun k => blkF u p q k + u = k) = Ico (u + p) (u + p + q) := by
      ext k
      simp only [mem_filter, mem_range, mem_Ico]
      unfold blkF
      split_ifs <;> omega
    rw [this, Nat.card_Ico]
    omega
  · have : (range ℓ).filter (fun k => blkF u p q k = k + u) = range (p + q) ∪ Ico u (u + p) := by
      ext k
      simp only [mem_filter, mem_range, mem_Ico, mem_union]
      unfold blkF
      split_ifs <;> omega
    rw [this, card_union_of_disjoint, card_range, Nat.card_Ico]
    · omega
    · rw [disjoint_left]
      intro k hk1 hk2
      simp only [mem_range, mem_Ico] at hk1 hk2
      omega

theorem blk_pairs {u : ℕ} (hu : 1 ≤ u) :
    ∀ s ℓ, 2 * s + u ≤ ℓ → ∃ f, Blk u ℓ 0 s f := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro ℓ hℓ
    by_cases hs : s ≤ u
    · exact ⟨_, blk_basic hu (by omega) (by omega) (by omega)⟩
    · obtain ⟨f, hf⟩ := ih (s - u) (by omega) (ℓ - 2 * u) (by omega)
      have h := (blk_basic (p := 0) (q := u) (ℓ := 2 * u) hu (by omega) (by omega)
        (by omega)).append hf
      rw [show 2 * u + (ℓ - 2 * u) = ℓ by omega, show 0 + 0 = 0 by rfl,
        show u + (s - u) = s by omega] at h
      exact ⟨_, h⟩

theorem blk_exists {u : ℕ} (hu : 1 ≤ u) :
    ∀ r s ℓ, u ≤ s → 3 * r + 2 * s + u ≤ ℓ → ∃ f, Blk u ℓ r s f := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro s ℓ hs hℓ
    by_cases hr : u ≤ r
    · obtain ⟨f, hf⟩ := ih (r - u) (by omega) s (ℓ - 3 * u) hs (by omega)
      have h := (blk_basic (p := u) (q := 0) (ℓ := 3 * u) hu (by omega) (by omega)
        (by omega)).append hf
      rw [show 3 * u + (ℓ - 3 * u) = ℓ by omega, show u + (r - u) = r by omega,
        show 0 + s = s by omega] at h
      exact ⟨_, h⟩
    · obtain ⟨f, hf⟩ := blk_pairs hu (s - (u - r)) (ℓ - (2 * u + r)) (by omega)
      have h := (blk_basic (p := r) (q := u - r) (ℓ := 2 * u + r) hu (by omega) (by omega)
        (by omega)).append hf
      rw [show 2 * u + r + (ℓ - (2 * u + r)) = ℓ by omega, show r + 0 = r by omega,
        show u - r + (s - (u - r)) = s by omega] at h
      exact ⟨_, h⟩

theorem blk_perm {u n r s : ℕ} {f : ℕ → ℕ} (h : Blk u n r s f) :
    ∃ π : Equiv.Perm (Fin n), (∀ k : Fin n, (π k : ℕ) + 2 * u = k ∨ (π k : ℕ) + u = k ∨
      (π k : ℕ) = k ∨ (π k : ℕ) = k + u) ∧
      #(univ.filter fun k : Fin n => (π k : ℕ) + 2 * u = k) = r ∧
      #(univ.filter fun k : Fin n => (π k : ℕ) + u = k) = s ∧
      #(univ.filter fun k : Fin n => (π k : ℕ) = k + u) = 2 * r + s := by
  obtain ⟨a, b, c, d, e, g⟩ := h
  let F : Fin n → Fin n := fun k => ⟨f k, a k k.2⟩
  have hF : Function.Injective F := fun k1 k2 hk =>
    Fin.ext (b k1 k1.2 k2 k2.2 (congrArg Fin.val hk))
  refine ⟨Equiv.ofBijective F (Finite.injective_iff_bijective.mp hF), fun k => c k k.2, ?_, ?_, ?_⟩
  · rw [← d, card_filter, card_filter,
      ← Fin.sum_univ_eq_sum_range (fun k => if f k + 2 * u = k then 1 else 0)]
    rfl
  · rw [← e, card_filter, card_filter,
      ← Fin.sum_univ_eq_sum_range (fun k => if f k + u = k then 1 else 0)]
    rfl
  · rw [← g, card_filter, card_filter,
      ← Fin.sum_univ_eq_sum_range (fun k => if f k = k + u then 1 else 0)]
    rfl

/-- Number of children of centre `c`. -/
def cntj {ι : Type*} [Fintype ι] (j : ι → ℕ) (c : ℕ) : ℕ := #(univ.filter fun i => j i = c)

theorem card_band {ι : Type*} [Fintype ι] (j : ι → ℕ) (lo len : ℕ) :
    #(univ.filter fun i => lo ≤ j i ∧ j i < lo + len) = ∑ k ∈ range len, cntj j (lo + k) := by
  classical
  induction len with
  | zero =>
    rw [sum_range_zero, card_eq_zero, filter_eq_empty_iff]
    intro i _
    omega
  | succ len ih =>
    rw [sum_range_succ, ← ih, cntj, ← card_union_of_disjoint]
    · congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_union]
      omega
    · rw [disjoint_filter]
      intro i _ h1 h2
      omega

theorem card_four {α : Type*} [Fintype α] (lab : α → ℕ) (h : ∀ x, lab x < 4) :
    #(univ.filter (lab · = 0)) + #(univ.filter (lab · = 1)) + #(univ.filter (lab · = 2)) +
      #(univ.filter (lab · = 3)) = Fintype.card α := by
  rw [← card_univ, card_eq_sum_card_fiberwise (s := univ) (f := lab) (t := range 4)
    (fun x _ => mem_range.mpr (h x))]
  simp only [sum_range_succ, sum_range_zero, zero_add]

theorem lists_bound {n u a e m pk k ji Lc : ℕ} {inP : Prop} [Decidable inP] (hu : 1 ≤ u)
    (hP : inP → a + e + m ≤ ji) (hk : k < n)
    (hd : pk + 2 * u = k ∨ pk + u = k ∨ pk = k ∨ pk = k + u)
    (h1 : (if pk + 2 * u = k then 0 else if pk + u = k then 1 else if pk = k + u then 3 else 2) =
      (if ji < a then 0 else if ji < a + e then 1 else if inP then 3 else 2))
    (h2 : n + (if ji < a then 0 else if ji < a + e then u else if ji < a + e + m then 2 * u
      else 3 * u) ≤ Lc + 2 * u) :
    pk + (n - 1 - k) < Lc := by
  by_cases hi : inP
  · have := hP hi
    rw [if_pos hi] at h1
    clear hP hi
    split_ifs at h1 h2 <;> omega
  · rw [if_neg hi] at h1
    clear hP hi
    split_ifs at h1 h2 <;> omega

/-- Lemma `lists`: centres numbered `j i < nc` with nondecreasing positive child counts, in
classes of sizes `a, e, m, 2a + e`, lists of sizes at least `n - 2u, n - u, n, n + u`. -/
theorem lists {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → ℕ) (L : ι → Finset ℕ)
    (j : ι → ℕ) (nc : ℕ) (hj : ∀ i, j i < nc)
    (hcnt : ∀ a b, a ≤ b → b < nc → #(univ.filter (j · = a)) ≤ #(univ.filter (j · = b)))
    (hpos : ∀ a < nc, 0 < #(univ.filter (j · = a)))
    (u a e m : ℕ) (hu : 1 ≤ u) (hm : u ≤ m) (he : u ≤ e) (hsum : a + e + m + (2 * a + e) = nc)
    (hL : ∀ i, Fintype.card ι + (if j i < a then 0 else if j i < a + e then u
      else if j i < a + e + m then 2 * u else 3 * u) ≤ #(L i) + 2 * u) :
    ∃ x : ι → ℕ, (∀ i, x i ∈ L i) ∧ Function.Injective x ∧
      Function.Injective (fun i => x i + y i) := by
  classical
  have bR : #(univ.filter fun i => j i < a) = ∑ k ∈ range a, cntj j k := by
    have := card_band j 0 a
    simp only [zero_add, Nat.zero_le, true_and] at this
    exact this
  have bS : #(univ.filter fun i => a ≤ j i ∧ j i < a + e) = ∑ k ∈ range e, cntj j (a + k) :=
    card_band j a e
  have bM : #(univ.filter fun i => a + e ≤ j i ∧ j i < a + e + m) =
      ∑ k ∈ range m, cntj j (a + e + k) := card_band j (a + e) m
  have bT : #(univ.filter fun i => a + e + m ≤ j i) =
      ∑ k ∈ range (2 * a + e), cntj j (a + e + m + k) := by
    rw [← card_band]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    have := hj i
    omega
  have bN : Fintype.card ι = ∑ k ∈ range nc, cntj j k := by
    have := card_band j 0 nc
    simp only [zero_add, Nat.zero_le, true_and] at this
    rw [← this, ← card_univ]
    congr 1
    ext i
    simp [hj i]
  have hsplit : ∑ k ∈ range nc, cntj j k = ∑ k ∈ range a, cntj j k +
      ∑ k ∈ range e, cntj j (a + k) + ∑ k ∈ range m, cntj j (a + e + k) +
      ∑ k ∈ range (2 * a + e), cntj j (a + e + m + k) := by
    rw [← hsum, sum_range_add, sum_range_add, sum_range_add]
  have hlt : a + e + m < nc := by omega
  have r1 : ∑ k ∈ range a, cntj j k ≤ a * cntj j (a + e + m) := by
    calc _ ≤ ∑ k ∈ range a, cntj j (a + e + m) :=
          sum_le_sum fun k hk => hcnt _ _ (by simp at hk; omega) hlt
      _ = _ := by rw [sum_const, card_range, smul_eq_mul]
  have r2 : ∑ k ∈ range e, cntj j (a + k) ≤ e * cntj j (a + e + m) := by
    calc _ ≤ ∑ k ∈ range e, cntj j (a + e + m) :=
          sum_le_sum fun k hk => hcnt _ _ (by simp at hk; omega) hlt
      _ = _ := by rw [sum_const, card_range, smul_eq_mul]
  have r3 : (2 * a + e) * cntj j (a + e + m) ≤ ∑ k ∈ range (2 * a + e), cntj j (a + e + m + k) := by
    calc _ = ∑ k ∈ range (2 * a + e), cntj j (a + e + m) := by
          rw [sum_const, card_range, smul_eq_mul]
      _ ≤ _ := sum_le_sum fun k hk => hcnt _ _ (by omega) (by simp at hk; omega)
  have r4 : m ≤ ∑ k ∈ range m, cntj j (a + e + k) := by
    calc m = ∑ k ∈ range m, 1 := by simp
      _ ≤ _ := sum_le_sum fun k hk => hpos _ (by simp at hk; omega)
  have r5 : e ≤ ∑ k ∈ range e, cntj j (a + k) := by
    calc e = ∑ k ∈ range e, 1 := by simp
      _ ≤ _ := sum_le_sum fun k hk => hpos _ (by simp at hk; omega)
  have r3' : (2 * a + e) * cntj j (a + e + m) =
      2 * (a * cntj j (a + e + m)) + e * cntj j (a + e + m) := by ring
  rw [← bR] at r1 hsplit
  rw [← bS] at r2 r5 hsplit
  rw [← bM] at r4 hsplit
  rw [← bT] at r3 hsplit
  rw [← bN] at hsplit
  set n := Fintype.card ι with hn
  set R := #(univ.filter fun i => j i < a) with hR
  set S := #(univ.filter fun i => a ≤ j i ∧ j i < a + e) with hS
  obtain ⟨f, hf⟩ := blk_exists hu R S n (by omega) (by omega)
  obtain ⟨π, hπ, cπ0, cπ1, cπ3⟩ := blk_perm hf
  obtain ⟨P, hPsub, hPcard⟩ := exists_subset_card_eq
    (s := univ.filter fun i => a + e + m ≤ j i) (n := 2 * R + S) (by omega)
  have hP4 : ∀ i ∈ P, a + e + m ≤ j i := fun i hi => (mem_filter.mp (hPsub hi)).2
  let lab : ι → ℕ := fun i => if j i < a then 0 else if j i < a + e then 1 else if i ∈ P then 3
    else 2
  let plab : Fin n → ℕ := fun k => if (π k : ℕ) + 2 * u = k then 0 else if (π k : ℕ) + u = k then 1
    else if (π k : ℕ) = k + u then 3 else 2
  have lab0 : #(univ.filter (lab · = 0)) = R := by
    rw [hR]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, lab]
    split_ifs <;> (try simp) <;> omega
  have lab1 : #(univ.filter (lab · = 1)) = S := by
    rw [hS]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, lab]
    split_ifs <;> (try simp) <;> omega
  have lab3 : #(univ.filter (lab · = 3)) = 2 * R + S := by
    rw [← hPcard]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, lab]
    by_cases hi : i ∈ P
    · have := hP4 i hi
      rw [if_neg (by omega), if_neg (by omega), if_pos hi]
      simp [hi]
    · rw [if_neg hi]
      split_ifs <;> simp [hi]
  have plab0 : #(univ.filter (plab · = 0)) = R := by
    rw [← cπ0]
    congr 1
    ext k
    simp only [mem_filter, mem_univ, true_and, plab]
    split_ifs <;> (try simp) <;> omega
  have plab1 : #(univ.filter (plab · = 1)) = S := by
    rw [← cπ1]
    congr 1
    ext k
    simp only [mem_filter, mem_univ, true_and, plab]
    split_ifs <;> (try simp) <;> omega
  have plab3 : #(univ.filter (plab · = 3)) = 2 * R + S := by
    rw [← cπ3]
    congr 1
    ext k
    simp only [mem_filter, mem_univ, true_and, plab]
    split_ifs <;> (try simp) <;> omega
  have L4 := card_four lab (fun i => by simp only [lab]; split_ifs <;> omega)
  have P4 := card_four plab (fun k => by simp only [plab]; split_ifs <;> omega)
  rw [Fintype.card_fin] at P4
  have hfib : ∀ c, #(univ.filter (lab · = c)) = #(univ.filter (plab · = c)) := by
    intro c
    by_cases hc : c < 4
    · rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 by omega) with rfl | rfl | rfl | rfl <;> omega
    · rw [card_eq_zero.mpr, card_eq_zero.mpr]
      · rw [filter_eq_empty_iff]
        intro k _
        simp only [plab]
        split_ifs <;> omega
      · rw [filter_eq_empty_iff]
        intro i _
        simp only [lab]
        split_ifs <;> omega
  let b : ι ≃ Fin n := Equiv.ofFiberEquiv (f := lab) (g := plab) fun c =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact hfib c)
  have hb : ∀ i, plab (b i) = lab i := fun i => Equiv.ofFiberEquiv_map _ i
  exact lists_core_nat b hu π hπ y L fun i =>
    lists_bound hu (hP4 i) (b i).2 (hπ (b i)) (hb i) (hL i)

/-- Lemma `lists` when all lists have at least `n` entries. -/
theorem lists_flat {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → ℕ) (L : ι → Finset ℕ)
    (hL : ∀ i, Fintype.card ι ≤ #(L i)) :
    ∃ x : ι → ℕ, (∀ i, x i ∈ L i) ∧ Function.Injective x ∧
      Function.Injective (fun i => x i + y i) :=
  lists_core_nat (Fintype.equivFin ι) le_rfl 1 (fun _ => Or.inr (Or.inr (Or.inl rfl))) y L
    fun i => by
      have := hL i
      have := (Fintype.equivFin ι i).2
      simp only [Equiv.Perm.one_apply]
      omega

/-! ## Lemma `bush` -/

section Bushes

variable {V : Type*} [DecidableEq V] {par : V → V} {col : V → Bool}

theorem free_LZ (Z : Finset ℕ) (s : ℕ) : free Z (LZ Z s) = s := by
  have h1 := le_free_LZ Z s
  rcases Nat.eq_zero_or_pos (LZ Z s) with h | h
  · rw [h] at h1 ⊢; simp [free] at h1 ⊢; omega
  · have h2 : free Z (LZ Z s - 1) < s := by
      by_contra hc
      exact Nat.find_min (exists_free Z s) (m := LZ Z s - 1)
        (by change LZ Z s - 1 < LZ Z s; omega) (not_lt.1 hc)
    have h3 := free_add_le Z (LZ Z s - 1) 1
    rw [Nat.sub_add_cancel h] at h3
    omega

theorem pz_lt_LZ (Z : Finset ℕ) {s s' : ℕ} (h : s < s') : pz Z s < LZ Z s' := by
  have := le_LZ Z (s + 1)
  have := LZ_mono Z (show s + 1 ≤ s' by omega)
  unfold pz; omega

theorem pz_inj (Z : Finset ℕ) {a b : ℕ} (h : pz Z a = pz Z b) : a = b := by
  rw [← (pz_spec Z a).2, ← (pz_spec Z b).2, h]

theorem pz_gap (Z : Finset ℕ) {a b : ℕ} (h : a ≤ b) : pz Z a + (b - a) ≤ pz Z b := by
  have ha := (pz_spec Z a).2
  have hb := (pz_spec Z b).2
  rcases le_or_gt (pz Z a) (pz Z b) with h1 | h1
  · have := free_add_le Z (pz Z a) (pz Z b - pz Z a)
    rw [Nat.add_sub_cancel' h1] at this
    omega
  · have := free_mono Z h1.le
    obtain rfl : a = b := by omega
    omega

theorem pz_eq (Z : Finset ℕ) (s : ℕ) : pz Z s = s + #(Z.filter (· < pz Z s)) := by
  have := free_add_card Z (pz Z s)
  rw [(pz_spec Z s).2] at this
  omega

/-- An enumeration of `s` by `0, …, #s - 1`, nondecreasing in `f`. -/
theorem exists_rank {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) :
    ∃ rk : α → ℕ, (∀ c ∈ s, rk c < #s) ∧ (∀ c ∈ s, ∀ c' ∈ s, rk c = rk c' → c = c') ∧
      (∀ c ∈ s, ∀ c' ∈ s, rk c ≤ rk c' → f c ≤ f c') ∧ (∀ a < #s, ∃ c ∈ s, rk c = a) := by
  induction s using Finset.induction_on_max_value f with
  | empty => exact ⟨fun _ => 0, by simp, by simp, by simp, by simp⟩
  | insert a s ha hmax ih =>
    obtain ⟨rk, h1, h2, h3, h4⟩ := ih
    have hm : ∀ c ∈ insert a s, c ≠ a → c ∈ s := fun c hc h => (mem_insert.1 hc).resolve_left h
    refine ⟨fun c => if c = a then #s else rk c, ?_, ?_, ?_, ?_⟩
    · intro c hc
      rw [card_insert_of_notMem ha]
      dsimp only
      split_ifs with h
      · omega
      · have := h1 c (hm c hc h); omega
    · intro c hc c' hc' heq
      by_cases h : c = a <;> by_cases h' : c' = a
      · rw [h, h']
      · simp only [if_pos h, if_neg h'] at heq; have := h1 c' (hm c' hc' h'); omega
      · simp only [if_neg h, if_pos h'] at heq; have := h1 c (hm c hc h); omega
      · simp only [if_neg h, if_neg h'] at heq; exact h2 c (hm c hc h) c' (hm c' hc' h') heq
    · intro c hc c' hc' hle
      by_cases h : c = a <;> by_cases h' : c' = a
      · rw [h, h']
      · simp only [if_pos h, if_neg h'] at hle; have := h1 c' (hm c' hc' h'); omega
      · rw [h']; exact hmax c (hm c hc h)
      · simp only [if_neg h, if_neg h'] at hle; exact h3 c (hm c hc h) c' (hm c' hc' h') hle
    · intro b hb
      rw [card_insert_of_notMem ha] at hb
      by_cases hb' : b = #s
      · exact ⟨a, mem_insert_self _ _, by simp [hb']⟩
      · obtain ⟨c, hc, hrc⟩ := h4 b (by omega)
        have : c ≠ a := fun h => ha (h ▸ hc)
        exact ⟨c, mem_insert_of_mem hc, by simp [this, hrc]⟩

theorem Bush.piece {u : V} {Lf Ce Gc : Finset V} (hb : Bush par col u Lf Ce Gc) :
    IsPiece par col (bushSet u Lf Ce Gc) u where
  mem := mem_insert_self _ _
  par_mem v hv hvu := by
    simp only [bushSet, mem_insert, mem_union] at hv ⊢
    rcases hv with rfl | (hv | hv) | hv
    · exact absurd rfl hvu
    · exact Or.inl (hb.lf v hv).1
    · exact Or.inl (hb.ce v hv).1
    · exact Or.inr (Or.inl (Or.inr (hb.gc v hv).1))
  par_col v hv hvu := by
    simp only [bushSet, mem_insert, mem_union] at hv
    rcases hv with rfl | (hv | hv) | hv
    · exact absurd rfl hvu
    · rw [(hb.lf v hv).1]; exact (hb.lf v hv).2.symm
    · rw [(hb.ce v hv).1]; exact (hb.ce v hv).2.symm
    · rw [(hb.gc v hv).2]; exact (hb.ce _ (hb.gc v hv).1).2

/-- A star: the root with leaf children only. -/
theorem star_avail {u : V} {Lf : Finset V} (hlf : ∀ v ∈ Lf, par v = u ∧ col v ≠ col u) :
    Avail par col (insert u Lf) u 1 #Lf 0 0 := fun Z => by
  obtain ⟨rk, hrk, hinj, -, -⟩ := exists_rank Lf (fun _ => 0)
  have hu : u ∉ Lf := fun h => (hlf u h).2 rfl
  have hne : ∀ v ∈ Lf, v ≠ u := fun v hv h => hu (h ▸ hv)
  refine ⟨fun v => if v = u then 0 else pz Z (rk v), by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv w hw hc heq
    by_cases hvu : v = u <;> by_cases hwu : w = u
    · rw [hvu, hwu]
    · have hw' := (mem_insert.1 hw).resolve_left hwu
      exact absurd (hvu ▸ hc).symm (hlf w hw').2
    · have hv' := (mem_insert.1 hv).resolve_left hvu
      exact absurd (hwu ▸ hc) (hlf v hv').2
    · have hv' := (mem_insert.1 hv).resolve_left hvu
      have hw' := (mem_insert.1 hw).resolve_left hwu
      simp only [if_neg hvu, if_neg hwu] at heq
      exact hinj v hv' w hw' (pz_inj Z heq)
  · intro v hv hc
    rcases mem_insert.1 hv with rfl | hv
    · simp
    · exact absurd hc (hlf v hv).2
  · intro v hv hc
    rcases mem_insert.1 hv with rfl | hv
    · exact absurd rfl hc
    · simp only [if_neg (hne v hv), zero_mul, add_zero]
      exact pz_lt_LZ Z (hrk v hv)
  · intro v hv w hw hvu hwu heq
    have hv' := (mem_insert.1 hv).resolve_left hvu
    have hw' := (mem_insert.1 hw).resolve_left hwu
    simp only [if_neg hvu, if_neg hwu, (hlf v hv').1, (hlf w hw').1, if_true, add_zero] at heq
    exact hinj v hv' w hw' (pz_inj Z heq)
  · intro v hv hvu
    have hv' := (mem_insert.1 hv).resolve_left hvu
    simp only [if_neg hvu, (hlf v hv').1, if_true, add_zero]
    exact (pz_spec Z _).1

theorem bush_num {P r : ℕ} (hr : r ≤ P) :
    bQ P r ≤ r ∧ 2 * bQ P r ≤ bC P r ∧ bQ P r ≤ bB P r ∧ bB P r + bC P r = P ∧
      2 * (bB P r - bQ P r) ≤ bC P r ∧ bB P r - bQ P r ≤ 4 * (bC P r - bB P r) ∧
      (1 ≤ P → 1 ≤ bC P r) := by
  simp only [bQ, bC, bB]
  omega

/-- The early grandchild positions `x_i = s_{2Q-1-i} - s_i`. -/
def bE (Z : Finset ℕ) (t Q : ℕ) : Finset ℕ :=
  (range Q).image fun m => pz Z (t + 2 * Q - 1 - m) - pz Z (t + m)

/-- The list of the late centre at position `pz Z (t + 2Q + a)`, below `X` and with all sums at
least `L_Z(t + 2Q + L)`. -/
def bList (Z : Finset ℕ) (t Q L X a : ℕ) : Finset ℕ :=
  (Ioc (LZ Z (t + 2 * Q + L) - 1 - pz Z (t + 2 * Q + a)) X).filter
    fun x => x ∉ bE Z t Q ∧ x + pz Z (t + 2 * Q + a) ∉ Z

theorem mem_bList {Z : Finset ℕ} {t Q L X a x : ℕ} (ha : a < L) (h : x ∈ bList Z t Q L X a) :
    1 ≤ x ∧ x ≤ X ∧ x ∉ bE Z t Q ∧ LZ Z (t + 2 * Q + L) ≤ x + pz Z (t + 2 * Q + a) ∧
      x + pz Z (t + 2 * Q + a) ∉ Z := by
  have hy : pz Z (t + 2 * Q + a) < LZ Z (t + 2 * Q + L) := pz_lt_LZ Z (by omega)
  simp only [bList, mem_filter, mem_Ioc] at h
  exact ⟨by omega, h.1.2, h.2.1, by omega, h.2.2⟩

/-- The list sizes of Lemma `bush`: at least `n + C - λ(L - a)`. -/
theorem card_bList (Z : Finset ℕ) {t Q L n C a : ℕ} (ha : a < L) (hnL : L ≤ n) :
    n + C ≤ #(bList Z t Q L (n + C - 1 + #Z) a) + (L - a) ∨
      n + C ≤ #(bList Z t Q L (n + C - 1 + #Z) a) + (Q + (L - a + 1) / 2) := by
  set ya := pz Z (t + 2 * Q + a) with hya
  set H := LZ Z (t + 2 * Q + L) with hH
  set X := n + C - 1 + #Z with hX
  set d := H - 1 - ya with hd
  have hyaH : ya < H := pz_lt_LZ Z (by omega)
  have hya' := pz_eq Z (t + 2 * Q + a)
  rw [← hya] at hya'
  have hH' := free_add_card Z H
  rw [hH, free_LZ, ← hH] at hH'
  have hzq : #(Z.filter (· < ya)) ≤ #(Z.filter (· < H)) :=
    card_le_card (monotone_filter_right _ fun x _ hx => by omega)
  have hk := card_filter_add_card_filter_not (s := Z) (fun x => x < H)
  have hIoc : #(Ioc d X) = X - d := Nat.card_Ioc d X
  let F1 := (Ioc d X).filter (· ∈ bE Z t Q)
  let F2 := (Ioc d X).filter (fun x => x + ya ∈ Z)
  have hsub : Ioc d X ⊆ bList Z t Q L X a ∪ F1 ∪ F2 := by
    intro x hx
    by_cases h1 : x ∈ bE Z t Q
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hx, h1⟩))
    · by_cases h2 : x + ya ∈ Z
      · exact mem_union_right _ (mem_filter.2 ⟨hx, h2⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hx, h1, h2⟩))
  have hc1 := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hF2 : #F2 ≤ #(Z.filter (fun x => ¬ x < H)) := by
    refine card_le_card_of_injOn (· + ya) (fun x hx => ?_) (fun x _ y _ h => by simpa using h)
    simp only [F2, coe_filter, Set.mem_ofPred_eq, mem_Ioc] at hx
    simp only [coe_filter, Set.mem_ofPred_eq]
    exact ⟨hx.2, by omega⟩
  have hF1 : #F1 ≤ #((range Q).filter (fun m => 2 * m + (H + t + a + 1) ≤ 2 * ya)) := by
    refine le_trans (card_le_card (s := F1) (t := ((range Q).filter
      (fun m => 2 * m + (H + t + a + 1) ≤ 2 * ya)).image
      (fun m => pz Z (t + 2 * Q - 1 - m) - pz Z (t + m))) ?_) card_image_le
    intro x hx
    simp only [F1, mem_filter, mem_Ioc, bE, mem_image, mem_range] at hx
    obtain ⟨⟨hdx, -⟩, m, hm, rfl⟩ := hx
    refine mem_image.2 ⟨m, mem_filter.2 ⟨mem_range.2 hm, ?_⟩, rfl⟩
    have g1 := pz_gap Z (a := t + 2 * Q - 1 - m) (b := t + 2 * Q + a) (by omega)
    have g2 := pz_eq Z (t + m)
    rw [← hya] at g1
    omega
  have hR1 : #((range Q).filter (fun m => 2 * m + (H + t + a + 1) ≤ 2 * ya)) ≤ Q :=
    (card_filter_le _ _).trans (card_range Q).le
  have hR2 : #((range Q).filter (fun m => 2 * m + (H + t + a + 1) ≤ 2 * ya)) ≤
      (2 * ya + 2 - (H + t + a + 1)) / 2 := by
    refine (card_le_card fun m hm => ?_).trans (card_range _).le
    simp only [mem_filter, mem_range] at hm ⊢
    omega
  omega

/-- The late grandchildren of Lemma `bush`, placed by Lemma `lists`. -/
theorem late_place {ι : Type*} [Fintype ι] [DecidableEq ι] (Z : Finset ℕ) (j : ι → ℕ)
    {t Q L B C : ℕ} (hj : ∀ i, j i < L)
    (hcnt : ∀ a b, a ≤ b → b < L → #(univ.filter (j · = a)) ≤ #(univ.filter (j · = b)))
    (hpos : ∀ a < L, 0 < #(univ.filter (j · = a)))
    (hQC : 2 * Q ≤ C) (hQB : Q ≤ B) (hL : L = C + (B - Q)) (h2T : 2 * (B - Q) ≤ C)
    (h4T : B - Q ≤ 4 * (C - B)) :
    ∃ x : ι → ℕ, (∀ i, x i ∈ bList Z t Q L (Fintype.card ι + C - 1 + #Z) (j i)) ∧
      Function.Injective x ∧ Function.Injective (fun i => x i + pz Z (t + 2 * Q + j i)) := by
  have hnL : L ≤ Fintype.card ι := by
    rw [← card_univ, ← card_range L]
    refine card_le_card_of_surjOn j fun a ha => ?_
    obtain ⟨i, hi⟩ := card_pos.1 (hpos a (mem_range.1 (mem_coe.1 ha)))
    exact ⟨i, mem_coe.2 (mem_univ _), (mem_filter.1 hi).2⟩
  have hc := fun i => card_bList Z (t := t) (Q := Q) (C := C) (hj i) hnL
  by_cases hT : B - Q = 0
  · exact lists_flat _ _ fun i => by have := hc i; have := hj i; omega
  · exact lists _ _ j L hj hcnt hpos ((B - Q + 1) / 2) (B - Q - (B - Q + 1) / 2) ((B - Q + 1) / 2)
      (C - 2 * (B - Q) + (B - Q + 1) / 2) (by omega) (by omega) le_rfl (by omega)
      fun i => by have := hc i; have := hj i; split_ifs <;> omega

/-- Lemma `bush` without a further child, with the second range `L_Z(t + P + Q)`. -/
theorem bush {u : V} {Lf Ce Gc : Finset V} (hb : Bush par col u Lf Ce Gc) (hP : Ce.Nonempty)
    (Z : Finset ℕ) :
    ∃ pos, Fits par col (bushSet u Lf Ce Gc) u Z
      (#Gc + bC #Ce (nSingle par Ce Gc) - bQ #Ce (nSingle par Ce Gc) + #Z)
      (LZ Z (#Lf + #Ce + bQ #Ce (nSingle par Ce Gc))) pos := by
  have hr : nSingle par Ce Gc ≤ #Ce := card_filter_le _ _
  obtain ⟨hQr, hQC, hQB, hBC, h2T, h4T, hC1⟩ := bush_num hr
  have hC1 := hC1 (card_pos.2 hP)
  set B := bB #Ce (nSingle par Ce Gc) with hB_def
  set C := bC #Ce (nSingle par Ce Gc) with hC_def
  set Q := bQ #Ce (nSingle par Ce Gc) with hQ_def
  have hu_lf : u ∉ Lf := fun h => (hb.lf u h).2 rfl
  have hu_ce : u ∉ Ce := fun h => (hb.ce u h).2 rfl
  have hgc : ∀ g ∈ Gc, g ∉ Lf ∧ g ∉ Ce ∧ g ≠ u := fun g hg =>
    ⟨fun h => (hb.lf g h).2 (hb.gc g hg).2, fun h => (hb.ce g h).2 (hb.gc g hg).2,
      fun h => hb.u_gc (h ▸ hg)⟩
  have hce_lf : ∀ c ∈ Ce, c ∉ Lf := fun c hc h => disjoint_left.1 hb.lf_ce h hc
  have hmem : ∀ v ∈ bushSet u Lf Ce Gc, v = u ∨ v ∈ Lf ∨ v ∈ Ce ∨ v ∈ Gc := by
    intro v hv; simp only [bushSet, mem_insert, mem_union] at hv; tauto
  have side : ∀ v ∈ bushSet u Lf Ce Gc, (col v = col u ↔ v = u ∨ v ∈ Gc) := by
    intro v hv
    rcases hmem v hv with h | h | h | h
    · simp [h]
    · exact ⟨fun h' => absurd h' (hb.lf v h).2,
        fun h' => h'.elim (fun e => absurd (e ▸ h) hu_lf) (fun e => absurd h (hgc v e).1)⟩
    · exact ⟨fun h' => absurd h' (hb.ce v h).2,
        fun h' => h'.elim (fun e => absurd (e ▸ h) hu_ce) (fun e => absurd h (hgc v e).2.1)⟩
    · exact ⟨fun _ => Or.inr h, fun _ => (hb.gc v h).2⟩
  obtain ⟨Ea, hEa, hEaQ⟩ := exists_subset_card_eq
    (s := Ce.filter fun c => #(Gc.filter (par · = c)) = 1) (n := Q) hQr
  have hEaCe : ∀ c ∈ Ea, c ∈ Ce := fun c hc => (mem_filter.1 (hEa hc)).1
  have hEa1 : ∀ c ∈ Ea, #(Gc.filter (par · = c)) = 1 := fun c hc => (mem_filter.1 (hEa hc)).2
  have hLa : #(Ce \ Ea) = #Ce - Q := by
    rw [card_sdiff_of_subset (fun c hc => hEaCe c hc), hEaQ]
  set La := Ce \ Ea with hLa_def
  set L := #Ce - Q with hL_def
  have hmLa : ∀ c, c ∈ La ↔ c ∈ Ce ∧ c ∉ Ea := fun c => mem_sdiff
  obtain ⟨rf, rf1, rf2, -, -⟩ := exists_rank Lf (fun _ => 0)
  obtain ⟨re, re1, re2, -, -⟩ := exists_rank Ea (fun _ => 0)
  obtain ⟨rl, rl1, rl2, rl3, rl4⟩ := exists_rank La (fun c => #(Gc.filter (par · = c)))
  rw [hLa] at rl1 rl4
  rw [hEaQ] at re1
  set GL := Gc.filter (fun g => par g ∈ La) with hGL
  set GE := Gc.filter (fun g => par g ∉ La) with hGE
  have hGEp : ∀ g ∈ GE, g ∈ Gc ∧ par g ∈ Ea := fun g hg => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hg
    exact ⟨h1, by by_contra h; exact h2 ((hmLa _).2 ⟨(hb.gc g h1).1, h⟩)⟩
  have hDsplit : #GL + #GE = #Gc := card_filter_add_card_filter_not _
  have hQGE : Q ≤ #GE := by
    rw [← hEaQ]
    refine card_le_card_of_surjOn par fun c hc => ?_
    obtain ⟨g, hg, hgc⟩ := hb.ne c (hEaCe c hc)
    exact ⟨g, mem_filter.2 ⟨hg, by rw [hgc]; exact fun h => ((hmLa c).1 h).2 hc⟩, hgc⟩
  have hsingle : ∀ g ∈ Gc, ∀ g' ∈ Gc, par g = par g' → par g ∈ Ea → g = g' := by
    intro g hg g' hg' he hc
    exact card_le_one.1 (hEa1 _ hc).le g (mem_filter.2 ⟨hg, rfl⟩) g'
      (mem_filter.2 ⟨hg', he.symm⟩)
  let j : GL → ℕ := fun i => rl (par i.1)
  have hj : ∀ i, j i < L := fun i => rl1 _ (mem_filter.1 i.2).2
  have hfib : ∀ c ∈ La, #(univ.filter (fun i : GL => j i = rl c)) = #(Gc.filter (par · = c)) := by
    intro c hc
    refine card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi
      have h1 := mem_filter.1 i.2
      exact mem_filter.2 ⟨h1.1, rl2 _ h1.2 c hc (mem_filter.1 hi).2⟩
    · intro i _ i' _ h; exact Subtype.ext h
    · intro g hg
      obtain ⟨h1, h2⟩ := mem_filter.1 hg
      exact ⟨⟨g, mem_filter.2 ⟨h1, h2 ▸ hc⟩⟩, mem_filter.2 ⟨mem_univ _, by simp only [j, h2]⟩, rfl⟩
  have hcnt : ∀ a b, a ≤ b → b < L → #(univ.filter (j · = a)) ≤ #(univ.filter (j · = b)) := by
    intro a b hab hb'
    obtain ⟨c, hc, rfl⟩ := rl4 a (by omega)
    obtain ⟨c', hc', rfl⟩ := rl4 b hb'
    rw [hfib c hc, hfib c' hc']
    exact rl3 c hc c' hc' hab
  have hpos : ∀ a < L, 0 < #(univ.filter (j · = a)) := by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := rl4 a ha
    rw [hfib c hc]
    obtain ⟨g, hg, hgc⟩ := hb.ne c ((hmLa c).1 hc).1
    exact card_pos.2 ⟨g, mem_filter.2 ⟨hg, hgc⟩⟩
  obtain ⟨x, hx1, hx2, hx3⟩ := late_place Z j (t := #Lf) (Q := Q) (L := L) (B := B) (C := C)
    hj hcnt hpos hQC hQB (by omega) h2T h4T
  rw [Fintype.card_coe] at hx1
  let xe : ℕ → ℕ := fun m => pz Z (#Lf + 2 * Q - 1 - m) - pz Z (#Lf + m)
  have xe_spec : ∀ m < Q, xe m + pz Z (#Lf + m) = pz Z (#Lf + 2 * Q - 1 - m) ∧ 1 ≤ xe m ∧
      xe m + 2 * m + 1 ≤ 2 * Q + #Z := by
    intro m hm
    have g1 := pz_gap Z (a := #Lf + m) (b := #Lf + 2 * Q - 1 - m) (by omega)
    have g2 := pz_eq Z (#Lf + m)
    have g3 := pz_eq Z (#Lf + 2 * Q - 1 - m)
    have g4 : #(Z.filter (· < pz Z (#Lf + 2 * Q - 1 - m))) ≤ #Z := card_filter_le _ _
    simp only [xe]
    omega
  have xe_inj : ∀ m < Q, ∀ m' < Q, xe m = xe m' → m = m' := by
    intro m hm m' hm' h
    have s1 := (xe_spec m hm).1
    have s2 := (xe_spec m' hm').1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have g1 := pz_gap Z (a := #Lf + m) (b := #Lf + m') (by omega)
      have g2 := pz_gap Z (a := #Lf + 2 * Q - 1 - m') (b := #Lf + 2 * Q - 1 - m) (by omega)
      omega
    · have g1 := pz_gap Z (a := #Lf + m') (b := #Lf + m) (by omega)
      have g2 := pz_gap Z (a := #Lf + 2 * Q - 1 - m) (b := #Lf + 2 * Q - 1 - m') (by omega)
      omega
  have xe_mem : ∀ m < Q, xe m ∈ bE Z #Lf Q := fun m hm => mem_image.2 ⟨m, mem_range.2 hm, rfl⟩
  let σ : V → ℕ := fun v => if v ∈ Lf then rf v else if v ∈ Ea then #Lf + re v
    else #Lf + 2 * Q + rl v
  let xl : V → ℕ := fun v => if h : v ∈ GL then x ⟨v, h⟩ else 0
  let pos : V → ℕ := fun v => if v ∈ Gc then (if par v ∈ La then xl v else xe (re (par v)))
    else if v = u then 0 else pz Z (σ v)
  let τ : V → ℕ := fun v => if v ∈ Gc then #Lf + 2 * Q - 1 - re (par v) else σ v
  have pos_u : pos u = 0 := by simp [pos, hb.u_gc]
  have pos_s2 : ∀ v, v ∈ Lf ∨ v ∈ Ce → pos v = pz Z (σ v) := by
    intro v hv
    have h1 : v ∉ Gc := fun h => by
      rcases hv with hv | hv
      · exact (hgc v h).1 hv
      · exact (hgc v h).2.1 hv
    have h2 : v ≠ u := by
      rintro rfl
      rcases hv with hv | hv
      · exact hu_lf hv
      · exact hu_ce hv
    simp only [pos, if_neg h1, if_neg h2]
  have pos_GL : ∀ (g) (h : g ∈ GL), pos g = x ⟨g, h⟩ := by
    intro g h
    have := mem_filter.1 h
    simp only [pos, if_pos this.1, if_pos this.2, xl, dif_pos h]
  have pos_GE : ∀ g ∈ GE, pos g = xe (re (par g)) := by
    intro g h
    have := mem_filter.1 h
    simp only [pos, if_pos this.1, if_neg this.2]
  have σ_Lf : ∀ v ∈ Lf, σ v = rf v := fun v hv => by simp only [σ, if_pos hv]
  have σ_Ea : ∀ v ∈ Ea, σ v = #Lf + re v := fun v hv => by
    simp only [σ, if_neg (hce_lf v (hEaCe v hv)), if_pos hv]
  have σ_La : ∀ v ∈ La, σ v = #Lf + 2 * Q + rl v := fun v hv => by
    obtain ⟨h1, h2⟩ := (hmLa v).1 hv
    simp only [σ, if_neg (hce_lf v h1), if_neg h2]
  have hcls : ∀ v ∈ bushSet u Lf Ce Gc, v ≠ u → v ∉ GL →
      pos v + pos (par v) = pz Z (τ v) ∧
      ((v ∈ Lf ∧ τ v = rf v ∧ rf v < #Lf) ∨ (v ∈ Ea ∧ τ v = #Lf + re v ∧ re v < Q) ∨
       (v ∈ GE ∧ τ v = #Lf + 2 * Q - 1 - re (par v) ∧ re (par v) < Q) ∨
       (v ∈ La ∧ τ v = #Lf + 2 * Q + rl v ∧ rl v < L)) := by
    intro v hv hvu hvGL
    rcases hmem v hv with h | h | h | h
    · exact absurd h hvu
    · have h1 : v ∉ Gc := fun h' => (hgc v h').1 h
      have hτ : τ v = σ v := by simp only [τ, if_neg h1]
      refine ⟨?_, Or.inl ⟨h, by rw [hτ, σ_Lf v h], rf1 v h⟩⟩
      rw [pos_s2 v (Or.inl h), (hb.lf v h).1, pos_u, hτ, add_zero]
    · have h1 : v ∉ Gc := fun h' => (hgc v h').2.1 h
      have hτ : τ v = σ v := by simp only [τ, if_neg h1]
      have hs : pos v + pos (par v) = pz Z (τ v) := by
        rw [pos_s2 v (Or.inr h), (hb.ce v h).1, pos_u, hτ, add_zero]
      by_cases hE : v ∈ Ea
      · exact ⟨hs, Or.inr (Or.inl ⟨hE, by rw [hτ, σ_Ea v hE], re1 v hE⟩)⟩
      · have hL : v ∈ La := (hmLa v).2 ⟨h, hE⟩
        exact ⟨hs, Or.inr (Or.inr (Or.inr ⟨hL, by rw [hτ, σ_La v hL], rl1 v hL⟩))⟩
    · have hGE' : v ∈ GE := mem_filter.2 ⟨h, fun h' => hvGL (mem_filter.2 ⟨h, h'⟩)⟩
      obtain ⟨-, hpE⟩ := hGEp v hGE'
      have hm : re (par v) < Q := re1 _ hpE
      have hτ : τ v = #Lf + 2 * Q - 1 - re (par v) := by simp only [τ, if_pos h]
      refine ⟨?_, Or.inr (Or.inr (Or.inl ⟨hGE', hτ, hm⟩))⟩
      rw [pos_GE v hGE', pos_s2 _ (Or.inr (hEaCe _ hpE)), σ_Ea _ hpE, hτ]
      exact (xe_spec _ hm).1
  have hτlt : ∀ v ∈ bushSet u Lf Ce Gc, v ≠ u → v ∉ GL → τ v < #Lf + 2 * Q + L := by
    intro v hv hvu hvL
    rcases (hcls v hv hvu hvL).2 with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩ <;>
      omega
  have hτinj : ∀ v ∈ bushSet u Lf Ce Gc, ∀ w ∈ bushSet u Lf Ce Gc, v ≠ u → w ≠ u → v ∉ GL →
      w ∉ GL → τ v = τ w → v = w := by
    intro v hv w hw hvu hwu hvL hwL he
    obtain ⟨-, hcv⟩ := hcls v hv hvu hvL
    obtain ⟨-, hcw⟩ := hcls w hw hwu hwL
    rcases hcv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    rcases hcw with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩ <;>
    first
    | (exfalso; omega)
    | exact rf2 v h1 w h1' (by omega)
    | exact re2 v h1 w h1' (by omega)
    | exact rl2 v h1 w h1' (by omega)
    | exact hsingle v (hGEp v h1).1 w (hGEp w h1').1
        (re2 _ (hGEp v h1).2 _ (hGEp w h1').2 (by omega)) (hGEp v h1).2
  have hGLsum : ∀ (v) (h : v ∈ GL),
      pos v + pos (par v) = x ⟨v, h⟩ + pz Z (#Lf + 2 * Q + j ⟨v, h⟩) := by
    intro v h
    have h' := mem_filter.1 h
    rw [pos_GL v h, pos_s2 _ (Or.inr ((hmLa _).1 h'.2).1), σ_La _ h'.2]
  have hGLmem : ∀ (v) (h : v ∈ GL), _ := fun v h => mem_bList (hj ⟨v, h⟩) (hx1 ⟨v, h⟩)
  refine ⟨pos, pos_u, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv w hw hc heq
    by_cases hvG : v ∈ Gc <;> by_cases hwG : w ∈ Gc
    · by_cases hvL : v ∈ GL <;> by_cases hwL : w ∈ GL
      · rw [pos_GL v hvL, pos_GL w hwL] at heq
        exact congrArg Subtype.val (hx2 heq)
      · have hwE : w ∈ GE := mem_filter.2 ⟨hwG, fun h => hwL (mem_filter.2 ⟨hwG, h⟩)⟩
        rw [pos_GL v hvL, pos_GE w hwE] at heq
        exact absurd (heq ▸ xe_mem _ (re1 _ (hGEp w hwE).2)) (hGLmem v hvL).2.2.1
      · have hvE : v ∈ GE := mem_filter.2 ⟨hvG, fun h => hvL (mem_filter.2 ⟨hvG, h⟩)⟩
        rw [pos_GL w hwL, pos_GE v hvE] at heq
        exact absurd (heq.symm ▸ xe_mem _ (re1 _ (hGEp v hvE).2)) (hGLmem w hwL).2.2.1
      · have hvE : v ∈ GE := mem_filter.2 ⟨hvG, fun h => hvL (mem_filter.2 ⟨hvG, h⟩)⟩
        have hwE : w ∈ GE := mem_filter.2 ⟨hwG, fun h => hwL (mem_filter.2 ⟨hwG, h⟩)⟩
        rw [pos_GE v hvE, pos_GE w hwE] at heq
        have h1 := xe_inj _ (re1 _ (hGEp v hvE).2) _ (re1 _ (hGEp w hwE).2) heq
        exact hsingle v hvG w hwG (re2 _ (hGEp v hvE).2 _ (hGEp w hwE).2 h1) (hGEp v hvE).2
    · exfalso
      have hwu : w = u := ((side w hw).1 (hc ▸ (side v hv).2 (Or.inr hvG))).resolve_right hwG
      rw [hwu, pos_u] at heq
      by_cases hvL : v ∈ GL
      · rw [pos_GL v hvL] at heq; have := (hGLmem v hvL).1; omega
      · have hvE : v ∈ GE := mem_filter.2 ⟨hvG, fun h => hvL (mem_filter.2 ⟨hvG, h⟩)⟩
        rw [pos_GE v hvE] at heq; have := (xe_spec _ (re1 _ (hGEp v hvE).2)).2.1; omega
    · exfalso
      have hvu : v = u := ((side v hv).1 (hc ▸ (side w hw).2 (Or.inr hwG))).resolve_right hvG
      rw [hvu, pos_u] at heq
      by_cases hwL : w ∈ GL
      · rw [pos_GL w hwL] at heq; have := (hGLmem w hwL).1; omega
      · have hwE : w ∈ GE := mem_filter.2 ⟨hwG, fun h => hwL (mem_filter.2 ⟨hwG, h⟩)⟩
        rw [pos_GE w hwE] at heq; have := (xe_spec _ (re1 _ (hGEp w hwE).2)).2.1; omega
    · by_cases hvu : v = u
      · subst hvu
        exact (((side w hw).1 hc.symm).resolve_right hwG).symm
      by_cases hwu : w = u
      · subst hwu
        exact ((side v hv).1 hc).resolve_right hvG
      have hvL : v ∉ GL := fun h => hvG (mem_filter.1 h).1
      have hwL : w ∉ GL := fun h => hwG (mem_filter.1 h).1
      have e1 := (hcls v hv hvu hvL).1
      have e2 := (hcls w hw hwu hwL).1
      have hpv : par v = u := by
        rcases hmem v hv with h | h | h | h
        · exact absurd h hvu
        · exact (hb.lf v h).1
        · exact (hb.ce v h).1
        · exact absurd h hvG
      have hpw : par w = u := by
        rcases hmem w hw with h | h | h | h
        · exact absurd h hwu
        · exact (hb.lf w h).1
        · exact (hb.ce w h).1
        · exact absurd h hwG
      rw [hpv, pos_u, add_zero] at e1
      rw [hpw, pos_u, add_zero] at e2
      exact hτinj v hv w hw hvu hwu hvL hwL (pz_inj Z (e1 ▸ e2 ▸ heq))
  · intro v hv hc
    rcases (side v hv).1 hc with h | h
    · rw [h, pos_u]; omega
    · by_cases hvL : v ∈ GL
      · rw [pos_GL v hvL]; have := (hGLmem v hvL).2.1; omega
      · have hvE : v ∈ GE := mem_filter.2 ⟨h, fun h' => hvL (mem_filter.2 ⟨h, h'⟩)⟩
        rw [pos_GE v hvE]; have := (xe_spec _ (re1 _ (hGEp v hvE).2)).2.2; omega
  · intro v hv hc
    have hvu : v ≠ u := fun h => hc (h ▸ rfl)
    have hvG : v ∉ Gc := fun h => hc ((side v hv).2 (Or.inr h))
    have hvL : v ∉ GL := fun h => hvG (mem_filter.1 h).1
    have e1 := (hcls v hv hvu hvL).1
    have hpv : par v = u := by
      rcases hmem v hv with h | h | h | h
      · exact absurd h hvu
      · exact (hb.lf v h).1
      · exact (hb.ce v h).1
      · exact absurd h hvG
    rw [hpv, pos_u, add_zero] at e1
    rw [e1]
    exact pz_lt_LZ Z (by have := hτlt v hv hvu hvL; omega)
  · intro v hv w hw hvu hwu heq
    by_cases hvL : v ∈ GL <;> by_cases hwL : w ∈ GL
    · rw [hGLsum v hvL, hGLsum w hwL] at heq
      exact congrArg Subtype.val (hx3 heq)
    · exfalso
      rw [hGLsum v hvL, (hcls w hw hwu hwL).1] at heq
      have := (hGLmem v hvL).2.2.2.1
      have := pz_lt_LZ Z (hτlt w hw hwu hwL)
      omega
    · exfalso
      rw [hGLsum w hwL, (hcls v hv hvu hvL).1] at heq
      have := (hGLmem w hwL).2.2.2.1
      have := pz_lt_LZ Z (hτlt v hv hvu hvL)
      omega
    · rw [(hcls v hv hvu hvL).1, (hcls w hw hwu hwL).1] at heq
      exact hτinj v hv w hw hvu hwu hvL hwL (pz_inj Z heq)
  · intro v hv hvu
    by_cases hvL : v ∈ GL
    · rw [hGLsum v hvL]; exact (hGLmem v hvL).2.2.2.2
    · rw [(hcls v hv hvu hvL).1]; exact (pz_spec Z _).1

/-- Lemma `bush` with a further child `v0` carrying the piece `S1`. -/
theorem bush_cont {u v0 : V} {Lf Ce Gc S1 : Finset V} (hb : Bush par col u Lf Ce Gc)
    (hv0 : par v0 = u) (hc0 : col v0 ≠ col u) (h1 : IsPiece par col S1 v0)
    (hdisj : Disjoint S1 (bushSet u Lf Ce Gc)) {A' B' c' d' : ℕ} (hc' : 1 ≤ c') (hd' : 1 ≤ d')
    (hp : Plain par col S1 v0 A' B' c' d') :
    Plain par col (bushSet u Lf Ce Gc ∪ S1) u
      (1 + #Gc + bC #Ce (nSingle par Ce Gc) - bQ #Ce (nSingle par Ce Gc) + B')
      (#Lf + #Ce + bQ #Ce (nSingle par Ce Gc) + A') d' c' := by
  have hpiece := hb.piece
  by_cases hP : Ce.Nonempty
  · have hr : nSingle par Ce Gc ≤ #Ce := card_filter_le _ _
    have hn := bush_num hr
    have h0 : Avail par col (bushSet u Lf Ce Gc) u
        (#Gc + bC #Ce (nSingle par Ce Gc) - bQ #Ce (nSingle par Ce Gc))
        (#Lf + #Ce + bQ #Ce (nSingle par Ce Gc)) 1 0 := fun Z => by
      obtain ⟨pos, hp⟩ := bush hb hP Z
      exact ⟨pos, by simpa using hp⟩
    have hj := (join hpiece h1 hv0 hc0 hdisj.symm h0 hp).2
    intro Z
    obtain ⟨pos, hpos⟩ := hj Z
    refine ⟨pos, hpos.mono ?_ ?_⟩
    · rw [max_eq_right hd']; omega
    · rw [Nat.zero_add, max_eq_right hc']; omega
  · rw [not_nonempty_iff_eq_empty] at hP
    subst hP
    have hG : Gc = ∅ := eq_empty_of_forall_notMem fun v hv => by simpa using (hb.gc v hv).1
    subst hG
    have hs : bushSet u Lf ∅ ∅ = insert u Lf := by simp [bushSet]
    rw [hs] at hpiece hdisj ⊢
    have hj := (join hpiece h1 hv0 hc0 hdisj.symm (star_avail hb.lf) hp).2
    have e : nSingle par (∅ : Finset V) ∅ = 0 := by simp [nSingle]
    have e2 : bC 0 0 = 0 ∧ bQ 0 0 = 0 := by simp [bC, bQ, bB]
    simp only [card_empty, e, e2.1, e2.2]
    intro Z
    obtain ⟨pos, hpos⟩ := hj Z
    refine ⟨pos, hpos.mono ?_ ?_⟩
    · rw [max_eq_right (Nat.zero_le d')]
    · rw [max_eq_right hc']


/-- The second half of Lemma `join`, for any first part fitting in `(w, y)` with the sums below
`w + y` and `y` itself forbidden. -/
theorem join_gen {S0 S1 : Finset V} {ρ ρ1 : V} (h0 : IsPiece par col S0 ρ)
    (h1 : IsPiece par col S1 ρ1) (hpar : par ρ1 = ρ) (hcol : col ρ1 ≠ col ρ)
    (hdisj : Disjoint S0 S1) {A1 B1 c1 d1 : ℕ} (hp1 : Plain par col S1 ρ1 A1 B1 c1 d1)
    (Z : Finset ℕ) {w y i : ℕ} (hyZ : y ∉ Z) (hcnt : #(Z.filter (· < w + y)) = i)
    (hp0 : ∃ p0, Fits par col S0 ρ (insert y (Z.filter (· < w + y))) w y p0) :
    ∃ pos, Fits par col (S0 ∪ S1) ρ Z (w + B1 + d1 * (#Z - i)) (y + A1 + c1 * (#Z - i)) pos := by
  have bool3 : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b := by decide
  set k := #Z with hk
  set S := w + y with hS
  obtain ⟨p0, hp0'⟩ := hp0
  have hwpos : 1 ≤ w := by
    have := hp0'.lt1 ρ h0.mem rfl
    rw [hp0'.root] at this; omega
  let Z1 : Finset ℕ := (Z.filter (S ≤ ·)).image (· - S)
  have hZ1 : #Z1 + i ≤ k := by
    have h1 : #Z1 ≤ #(Z.filter (S ≤ ·)) := card_image_le
    have h2 := card_filter_add_card_filter_not (s := Z) (fun x => x < S)
    simp only [not_lt] at h2
    rw [hcnt] at h2
    omega
  obtain ⟨p1, hp1'⟩ := hp1 Z1
  let pos : V → ℕ := fun v => if v ∈ S1 then (if col v = col ρ1 then y + p1 v else w + p1 v)
    else p0 v
  have hpos0 : ∀ v ∈ S0, pos v = p0 v := fun v hv => by
    simp only [pos, if_neg (disjoint_left.1 hdisj hv)]
  have hpos1 : ∀ v ∈ S1, col v = col ρ1 → pos v = y + p1 v := fun v hv hc => by
    simp only [pos, if_pos hv, if_pos hc]
  have hpos1' : ∀ v ∈ S1, col v ≠ col ρ1 → pos v = w + p1 v := fun v hv hc => by
    simp only [pos, if_pos hv, if_neg hc]
  have e0 : ∀ v ∈ S0, v ≠ ρ → pos v + pos (par v) < S ∧ pos v + pos (par v) ≠ y ∧
      pos v + pos (par v) = p0 v + p0 (par v) := by
    intro v hv hvρ
    have hpv := h0.par_mem v hv hvρ
    have hc := h0.par_col v hv hvρ
    rw [hpos0 v hv, hpos0 _ hpv]
    refine ⟨?_, fun h => hp0'.avoid v hv hvρ (h ▸ mem_insert_self _ _), rfl⟩
    by_cases hcv : col v = col ρ
    · have := hp0'.lt1 v hv hcv
      have := hp0'.lt2 _ hpv (by rw [← hcv]; exact hc)
      omega
    · have := hp0'.lt2 v hv hcv
      have := hp0'.lt1 _ hpv (bool3 _ _ _ hc (Ne.symm hcv))
      omega
  have e1 : pos ρ1 + pos (par ρ1) = y := by
    rw [hpos1 ρ1 h1.mem rfl, hpar, hpos0 ρ h0.mem, hp1'.root, hp0'.root]; simp
  have e2 : ∀ v ∈ S1, v ≠ ρ1 → pos v + pos (par v) = S + (p1 v + p1 (par v)) := by
    intro v hv hvρ
    have hpv := h1.par_mem v hv hvρ
    have hc := h1.par_col v hv hvρ
    by_cases hcv : col v = col ρ1
    · rw [hpos1 v hv hcv, hpos1' _ hpv (by rw [← hcv]; exact hc)]; omega
    · rw [hpos1' v hv hcv, hpos1 _ hpv (bool3 _ _ _ hc (Ne.symm hcv))]; omega
  have hside : ∀ v, col v ≠ col ρ ↔ col v = col ρ1 := by
    intro v
    constructor
    · intro h; exact bool3 _ _ _ h hcol
    · intro h; rw [h]; exact hcol
  refine ⟨pos, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hpos0 ρ h0.mem, hp0'.root]
  · intro v hv u hu hcvu heq
    rcases mem_union.1 hv with hv | hv <;> rcases mem_union.1 hu with hu | hu
    · rw [hpos0 v hv, hpos0 u hu] at heq; exact hp0'.inj v hv u hu hcvu heq
    · exfalso
      by_cases hc : col u = col ρ1
      · have := hp0'.lt2 v hv (by rw [hcvu, hside]; exact hc)
        rw [hpos0 v hv, hpos1 u hu hc] at heq; omega
      · have := hp0'.lt1 v hv (by by_contra h; exact hc (hcvu ▸ (hside v).1 h))
        rw [hpos0 v hv, hpos1' u hu hc] at heq; omega
    · exfalso
      by_cases hc : col v = col ρ1
      · have := hp0'.lt2 u hu (by rw [← hcvu, hside]; exact hc)
        rw [hpos0 u hu, hpos1 v hv hc] at heq; omega
      · have := hp0'.lt1 u hu (by by_contra h; exact hc (hcvu.symm ▸ (hside u).1 h))
        rw [hpos0 u hu, hpos1' v hv hc] at heq; omega
    · by_cases hc : col v = col ρ1
      · rw [hpos1 v hv hc, hpos1 u hu (hcvu ▸ hc)] at heq
        exact hp1'.inj v hv u hu hcvu (by omega)
      · rw [hpos1' v hv hc, hpos1' u hu (hcvu ▸ hc)] at heq
        exact hp1'.inj v hv u hu hcvu (by omega)
  · intro v hv hc
    have hm : d1 * #Z1 ≤ d1 * (k - i) := Nat.mul_le_mul_left _ (by omega)
    rcases mem_union.1 hv with hv | hv
    · have := hp0'.lt1 v hv hc; rw [hpos0 v hv]; omega
    · have hc1 : col v ≠ col ρ1 := fun h => (hside v).2 h hc
      have := hp1'.lt2 v hv hc1; rw [hpos1' v hv hc1]; omega
  · intro v hv hc
    have hm : c1 * #Z1 ≤ c1 * (k - i) := Nat.mul_le_mul_left _ (by omega)
    rcases mem_union.1 hv with hv | hv
    · have := hp0'.lt2 v hv hc; rw [hpos0 v hv]; omega
    · have hc1 : col v = col ρ1 := (hside v).1 hc
      have := hp1'.lt1 v hv hc1; rw [hpos1 v hv hc1]; omega
  · intro v hv u hu hvρ huρ heq
    rcases mem_union.1 hv with hv | hv <;> rcases mem_union.1 hu with hu | hu
    · obtain ⟨-, -, hv3⟩ := e0 v hv hvρ
      obtain ⟨-, -, hu3⟩ := e0 u hu huρ
      exact hp0'.sums v hv u hu hvρ huρ (by omega)
    · exfalso
      obtain ⟨hv1, hv2, -⟩ := e0 v hv hvρ
      by_cases hu1 : u = ρ1
      · subst hu1; omega
      · rw [e2 u hu hu1] at heq; omega
    · exfalso
      obtain ⟨hu1', hu2, -⟩ := e0 u hu huρ
      by_cases hv1 : v = ρ1
      · subst hv1; omega
      · rw [e2 v hv hv1] at heq; omega
    · by_cases hv1 : v = ρ1 <;> by_cases hu1 : u = ρ1
      · rw [hv1, hu1]
      · exfalso; rw [hv1, e1, e2 u hu hu1] at heq; omega
      · exfalso; rw [hu1, e1, e2 v hv hv1] at heq; omega
      · rw [e2 v hv hv1, e2 u hu hu1] at heq
        exact hp1'.sums v hv u hu hv1 hu1 (by omega)
  · intro v hv hvρ hZ
    rcases mem_union.1 hv with hv | hv
    · obtain ⟨hv1, -, hv3⟩ := e0 v hv hvρ
      apply hp0'.avoid v hv hvρ
      rw [← hv3]
      exact mem_insert_of_mem (mem_filter.2 ⟨hZ, hv1⟩)
    · by_cases hv1 : v = ρ1
      · subst hv1; rw [e1] at hZ; exact hyZ hZ
      · rw [e2 v hv hv1] at hZ
        apply hp1'.avoid v hv hv1
        exact mem_image.2 ⟨_, mem_filter.2 ⟨hZ, by omega⟩, by omega⟩

/-- In Lemma `high`, the initial tree at `u` fits in `(1 + Bv + i, y)` avoiding the sums of `Z`
below `1 + Bv + i + y` and `y` itself. -/
theorem high_init {u v : V} {Lf Sv : Finset V} {Av Bv : ℕ}
    (hlf : ∀ w ∈ Lf, par w = u ∧ col w ≠ col u) (hv : par v = u) (hcv : col v ≠ col u)
    (hSv : IsPiece par col Sv v) (hfit : ∀ Z, ∃ pos, Fits par col Sv v Z (Av + #Z) (LZ Z Bv) pos)
    (hAB : Bv ≤ Av) (hu : u ∉ Lf ∪ Sv) (hd1 : Disjoint Lf Sv) (Z : Finset ℕ) {i : ℕ}
    (hcnt : #(Z.filter (· < 1 + Bv + i + pz Z (#Lf + Av + i + 1))) = i) :
    ∃ p0, Fits par col (insert u (Lf ∪ Sv)) u
      (insert (pz Z (#Lf + Av + i + 1)) (Z.filter (· < 1 + Bv + i + pz Z (#Lf + Av + i + 1))))
      (1 + Bv + i) (pz Z (#Lf + Av + i + 1)) p0 := by
  have bool3 : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b := by decide
  set t := #Lf with ht
  set y := pz Z (t + Av + i + 1) with hy
  set S := 1 + Bv + i + y with hS
  set y0 := pz Z t with hy0
  have hy0y : y0 + (Av + i + 1) ≤ y := by
    have := pz_gap Z (show t ≤ t + Av + i + 1 by omega)
    rw [show t + Av + i + 1 - t = Av + i + 1 by omega] at this
    exact this
  let Z'' : Finset ℕ := (Z.filter (fun z => y0 < z ∧ z < S)).image (· - (y0 + 1))
  have hZ'' : #Z'' ≤ i := by
    refine card_image_le.trans (hcnt ▸ card_le_card fun x hx => ?_)
    simp only [mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.2⟩
  let Z' : Finset ℕ := insert (y - (y0 + 1)) Z''
  have hZ' : #Z' ≤ i + 1 := (card_insert_le _ _).trans (by omega)
  obtain ⟨p, hp⟩ := hfit Z'
  have hLZ : LZ Z' Bv ≤ Bv + i := by
    refine Nat.find_min' _ ?_
    have h1 := free_add_card Z' (Bv + i)
    have h2 : #(Z'.filter (· < Bv + i)) ≤ i := by
      refine (card_le_card fun x hx => ?_).trans hZ''
      simp only [mem_filter, Z', mem_insert] at hx
      rcases hx with ⟨hx | hx, hlt⟩
      · omega
      · exact hx
    omega
  obtain ⟨rk, hrk, hinj, -, -⟩ := exists_rank Lf (fun _ => 0)
  have huS : u ∉ Sv := fun h => hu (mem_union_right _ h)
  have huL : u ∉ Lf := fun h => hu (mem_union_left _ h)
  have hLS : ∀ x ∈ Lf, x ∉ Sv := fun x hx => disjoint_left.1 hd1 hx
  have hLu : ∀ x ∈ Lf, x ≠ u := fun x hx h => huL (h ▸ hx)
  let pos : V → ℕ := fun x => if x ∈ Sv then (if col x = col v then y0 + p x else 1 + p x)
    else if x = u then 0 else pz Z (rk x)
  have hposS : ∀ x ∈ Sv, col x = col v → pos x = y0 + p x := fun x hx hc => by
    simp only [pos, if_pos hx, if_pos hc]
  have hposS' : ∀ x ∈ Sv, col x ≠ col v → pos x = 1 + p x := fun x hx hc => by
    simp only [pos, if_pos hx, if_neg hc]
  have hposL : ∀ x ∈ Lf, pos x = pz Z (rk x) := fun x hx => by
    simp only [pos, if_neg (hLS x hx), if_neg (hLu x hx)]
  have hposu : pos u = 0 := by simp only [pos, if_neg huS, if_true]
  have hposv : pos v = y0 := by rw [hposS v hSv.mem rfl, hp.root]; rfl
  have hLlt : ∀ x ∈ Lf, pz Z (rk x) < y0 := fun x hx => by
    have h1 : pz Z (rk x) + (t - rk x) ≤ y0 := pz_gap Z (hrk x hx).le
    have h2 : rk x < t := hrk x hx
    omega
  have hLcol : ∀ x ∈ Lf, col x = col v := fun x hx => bool3 _ _ _ (hlf x hx).2 hcv
  have hScol : ∀ x ∈ Sv, col x = col u → col x ≠ col v := fun x _ h h' => hcv (h' ▸ h)
  have hScol' : ∀ x ∈ Sv, col x ≠ col u → col x = col v := fun x _ h => bool3 _ _ _ h hcv
  have eS : ∀ x ∈ Sv, x ≠ v → pos x + pos (par x) = y0 + 1 + (p x + p (par x)) := by
    intro x hx hxv
    have hpx := hSv.par_mem x hx hxv
    have hc := hSv.par_col x hx hxv
    by_cases hcx : col x = col v
    · rw [hposS x hx hcx, hposS' _ hpx (by rw [← hcx]; exact hc)]; omega
    · rw [hposS' x hx hcx, hposS _ hpx (bool3 _ _ _ hc (Ne.symm hcx))]; omega
  have eL : ∀ x ∈ Lf, pos x + pos (par x) = pz Z (rk x) := fun x hx => by
    rw [hposL x hx, (hlf x hx).1, hposu, add_zero]
  have ev : pos v + pos (par v) = y0 := by rw [hv, hposu, hposv, add_zero]
  have hcases : ∀ x ∈ insert u (Lf ∪ Sv), x = u ∨ x ∈ Lf ∨ x ∈ Sv := fun x hx => by
    rcases mem_insert.1 hx with h | h
    · exact Or.inl h
    · exact Or.inr (mem_union.1 h)
  refine ⟨pos, ⟨hposu, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a ha b hb hc heq
    rcases hcases a ha with hau | ha | ha <;> rcases hcases b hb with hbu | hb | hb
    · rw [hau, hbu]
    · rw [hau] at hc; exact absurd hc.symm (hlf b hb).2
    · exfalso; rw [hau] at hc heq
      rw [hposu, hposS' b hb (hScol b hb hc.symm)] at heq; omega
    · rw [hbu] at hc; exact absurd hc (hlf a ha).2
    · rw [hposL a ha, hposL b hb] at heq; exact hinj a ha b hb (pz_inj Z heq)
    · exfalso
      rw [hposL a ha, hposS b hb (hc ▸ hLcol a ha)] at heq
      have := hLlt a ha; omega
    · exfalso; rw [hbu] at hc heq
      rw [hposu, hposS' a ha (hScol a ha hc)] at heq; omega
    · exfalso
      rw [hposL b hb, hposS a ha (hc ▸ hLcol b hb)] at heq
      have := hLlt b hb; omega
    · by_cases hca : col a = col v
      · rw [hposS a ha hca, hposS b hb (hc ▸ hca)] at heq
        exact hp.inj a ha b hb hc (by omega)
      · rw [hposS' a ha hca, hposS' b hb (hc ▸ hca)] at heq
        exact hp.inj a ha b hb hc (by omega)
  · intro x hx hc
    rcases hcases x hx with rfl | hx | hx
    · rw [hposu]; omega
    · exact absurd hc (hlf x hx).2
    · have h1 := hScol x hx hc
      have := hp.lt2 x hx h1
      rw [hposS' x hx h1]; omega
  · intro x hx hc
    rcases hcases x hx with rfl | hx | hx
    · exact absurd rfl hc
    · rw [hposL x hx]; have := hLlt x hx; omega
    · have h1 := hScol' x hx hc
      have := hp.lt1 x hx h1
      rw [hposS x hx h1]; omega
  · intro a ha b hb hau hbu heq
    rcases hcases a ha with h | ha | ha
    · exact absurd h hau
    all_goals rcases hcases b hb with h | hb | hb
    all_goals try exact absurd h hbu
    · rw [eL a ha, eL b hb] at heq; exact hinj a ha b hb (pz_inj Z heq)
    · exfalso
      rw [eL a ha] at heq
      have := hLlt a ha
      by_cases hbv : b = v
      · subst hbv; rw [ev] at heq; omega
      · rw [eS b hb hbv] at heq; omega
    · exfalso
      rw [eL b hb] at heq
      have := hLlt b hb
      by_cases hav : a = v
      · subst hav; rw [ev] at heq; omega
      · rw [eS a ha hav] at heq; omega
    · by_cases hav : a = v <;> by_cases hbv : b = v
      · rw [hav, hbv]
      · exfalso; rw [hav, ev, eS b hb hbv] at heq; omega
      · exfalso; rw [hbv, ev, eS a ha hav] at heq; omega
      · rw [eS a ha hav, eS b hb hbv] at heq
        exact hp.sums a ha b hb hav hbv (by omega)
  · intro x hx hxu hZ
    rcases hcases x hx with h | hx | hx
    · exact hxu h
    · rw [eL x hx] at hZ
      have := hLlt x hx
      rcases mem_insert.1 hZ with h | h
      · omega
      · exact (pz_spec Z _).1 (mem_filter.1 h).1
    · by_cases hxv : x = v
      · subst hxv
        rw [ev] at hZ
        rcases mem_insert.1 hZ with h | h
        · omega
        · exact (pz_spec Z _).1 (mem_filter.1 h).1
      · rw [eS x hx hxv] at hZ
        apply hp.avoid x hx hxv
        rcases mem_insert.1 hZ with h | h
        · exact mem_insert.2 (Or.inl (by omega))
        · refine mem_insert_of_mem (mem_image.2 ⟨_, mem_filter.2 ⟨(mem_filter.1 h).1, ?_, ?_⟩, ?_⟩)
          · omega
          · exact (mem_filter.1 h).2
          · omega

/-- Lemma `high`: the join of a second child after a terminal first child `v` without leaf
children, at a vertex `u` without centres, saves one in `A`. -/
theorem high {u v ρ1 : V} {Lf Sv S1 : Finset V} {Av Bv A1 B1 c1 d1 : ℕ}
    (hlf : ∀ w ∈ Lf, par w = u ∧ col w ≠ col u) (hv : par v = u) (hcv : col v ≠ col u)
    (hSv : IsPiece par col Sv v) (hfit : ∀ Z, ∃ pos, Fits par col Sv v Z (Av + #Z) (LZ Z Bv) pos)
    (hAB : Bv ≤ Av) (h1 : IsPiece par col S1 ρ1) (hpar1 : par ρ1 = u) (hcol1 : col ρ1 ≠ col u)
    (hp1 : Plain par col S1 ρ1 A1 B1 c1 d1) (hu : u ∉ Lf ∪ Sv ∪ S1) (hd1 : Disjoint Lf Sv)
    (hd2 : Disjoint (Lf ∪ Sv) S1) :
    Avail par col (insert u (Lf ∪ Sv) ∪ S1) u (1 + Bv + B1) (#Lf + Av + 1 + A1)
      (max 1 d1) (max 1 c1) ∧
    Plain par col (insert u (Lf ∪ Sv) ∪ S1) u (1 + Bv + B1) (#Lf + Av + 1 + A1)
      (max 1 d1) (max 2 c1) := by
  have hA1 : 1 ≤ A1 := by
    obtain ⟨p, hp⟩ := hp1 ∅
    have := hp.lt1 ρ1 h1.mem rfl
    rw [hp.root] at this; simp at this; omega
  have hu' : u ∉ Lf ∪ Sv := fun h => hu (mem_union_left _ h)
  have h0 : IsPiece par col (insert u (Lf ∪ Sv)) u := by
    refine ⟨mem_insert_self _ _, fun x hx hxu => ?_, fun x hx hxu => ?_⟩
    · rcases mem_insert.1 hx with h | hx
      · exact absurd h hxu
      rcases mem_union.1 hx with hx | hx
      · rw [(hlf x hx).1]; exact mem_insert_self _ _
      · by_cases hxv : x = v
        · rw [hxv, hv]; exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_union_right _ (hSv.par_mem x hx hxv))
    · rcases mem_insert.1 hx with h | hx
      · exact absurd h hxu
      rcases mem_union.1 hx with hx | hx
      · rw [(hlf x hx).1]; exact (hlf x hx).2.symm
      · by_cases hxv : x = v
        · rw [hxv, hv]; exact hcv.symm
        · exact hSv.par_col x hx hxv
  have hdisj : Disjoint (insert u (Lf ∪ Sv)) S1 :=
    disjoint_insert_left.2 ⟨fun h => hu (mem_union_right _ h), hd2⟩
  suffices H : ∀ Z : Finset ℕ, ∃ pos, Fits par col (insert u (Lf ∪ Sv) ∪ S1) u Z
      (1 + Bv + B1 + max 1 d1 * #Z) (LZ Z (#Lf + Av + 1 + A1 + max 1 c1 * #Z)) pos ∧
      ∀ x ∈ insert u (Lf ∪ Sv) ∪ S1, col x ≠ col u →
        pos x < #Lf + Av + 1 + A1 + max 2 c1 * #Z by
    refine ⟨fun Z => ?_, fun Z => ?_⟩
    · obtain ⟨pos, hp, -⟩ := H Z; exact ⟨pos, hp⟩
    · obtain ⟨pos, hp, hp'⟩ := H Z
      exact ⟨pos, ⟨hp.root, hp.inj, hp.lt1, hp', hp.sums, hp.avoid⟩⟩
  intro Z
  let Y : ℕ → ℕ := fun i => pz Z (#Lf + Av + i + 1)
  have hY : Monotone Y := fun a b h => by
    simp only [Y, pz]
    have := LZ_mono Z (a := #Lf + Av + a + 1 + 1) (b := #Lf + Av + b + 1 + 1) (by omega)
    omega
  let φ : ℕ → ℕ := fun i => #(Z.filter (· < 1 + Bv + i + Y i))
  have hφ : Monotone φ := fun a b h =>
    card_le_card (monotone_filter_right _ fun x _ hx => by
      have := hY h; omega)
  obtain ⟨i, hik, hi⟩ := exists_fixed hφ (k := #Z) (card_filter_le _ _)
  have hcnt : #(Z.filter (· < 1 + Bv + i + pz Z (#Lf + Av + i + 1))) = i := hi
  obtain ⟨hyZ, hyfree⟩ := pz_spec Z (#Lf + Av + i + 1)
  obtain ⟨pos, hpos⟩ := join_gen h0 h1 hpar1 hcol1 hdisj hp1 Z hyZ hcnt
    (high_init hlf hv hcv hSv hfit hAB hu' hd1 Z hcnt)
  have hZy : #(Z.filter (· < pz Z (#Lf + Av + i + 1))) ≤ i := by
    refine le_of_le_of_eq (card_le_card (monotone_filter_right _ fun x _ hx => ?_)) hcnt
    omega
  have hyeq := pz_eq Z (#Lf + Av + i + 1)
  have hd : d1 * (#Z - i) ≤ max 1 d1 * (#Z - i) := Nat.mul_le_mul_right _ (le_max_right _ _)
  have hd' : i ≤ max 1 d1 * i := Nat.le_mul_of_pos_left _ (by omega)
  have hc : c1 * (#Z - i) ≤ max 1 c1 * (#Z - i) := Nat.mul_le_mul_right _ (le_max_right _ _)
  have hc' : i ≤ max 1 c1 * i := Nat.le_mul_of_pos_left _ (by omega)
  have hc2 : c1 * (#Z - i) ≤ max 2 c1 * (#Z - i) := Nat.mul_le_mul_right _ (le_max_right _ _)
  have hc2' : 2 * i ≤ max 2 c1 * i := Nat.mul_le_mul_right _ (le_max_left _ _)
  have e1 : max 1 d1 * i + max 1 d1 * (#Z - i) = max 1 d1 * #Z := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hik]
  have e2 : max 1 c1 * i + max 1 c1 * (#Z - i) = max 1 c1 * #Z := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hik]
  have e3 : max 2 c1 * i + max 2 c1 * (#Z - i) = max 2 c1 * #Z := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hik]
  refine ⟨pos, hpos.mono (by omega) ?_, fun x hx hcx => ?_⟩
  · have h2 := add_le_LZ hyfree (t := A1 + c1 * (#Z - i)) (by omega)
    have h3 := LZ_mono Z (a := #Lf + Av + i + 1 + (A1 + c1 * (#Z - i)))
      (b := #Lf + Av + 1 + A1 + max 1 c1 * #Z) (by omega)
    omega
  · have := hpos.lt2 x hx hcx
    omega

end Bushes

/-! ## Rooted trees -/

/-- A rooted tree given by a parent map; `key` decreases towards the root. -/
structure RTree (V : Type*) where
  root : V
  par : V → V
  key : V → ℕ
  par_root : par root = root
  key_lt : ∀ v, v ≠ root → key (par v) < key v

namespace RTree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V)

/-- Children. -/
def ch (u : V) : Finset V := univ.filter fun v => v ≠ T.root ∧ T.par v = u

/-- Grandchildren. -/
def gch (u : V) : Finset V := (T.ch u).biUnion T.ch

/-- `u` has a grandchild, i.e. `u` belongs to the subtree `G` of the paper. -/
def InG (u : V) : Prop := (T.gch u).Nonempty

/-- A matching of allowed links `(v, w)`: `w` a grandchild of `v`, and `v` has one child or `w`
has none; the links are pairwise vertex-disjoint. -/
structure LinkMatching (M : Finset (V × V)) : Prop where
  gch : ∀ l ∈ M, l.2 ∈ T.gch l.1
  allowed : ∀ l ∈ M, #(T.ch l.1) = 1 ∨ T.ch l.2 = ∅
  inj1 : ∀ l ∈ M, ∀ l' ∈ M, l.1 = l'.1 → l = l'
  inj2 : ∀ l ∈ M, ∀ l' ∈ M, l.2 = l'.2 → l = l'
  disj : ∀ l ∈ M, ∀ l' ∈ M, l.1 ≠ l'.2

end RTree

/-- Block positions: groups in `κ` order, block sizes `σ`, one extra gap before each group in
`D` (the shifts). -/
def gx {γ : Type*} (Gs : Finset γ) (κ σ : γ → ℕ) (D : Finset γ) (t : γ) : ℕ :=
  ∑ t' ∈ Gs.filter (fun t' => κ t' < κ t), σ t' + #(D.filter fun t' => κ t' ≤ κ t)

section GX

variable {γ : Type*} [DecidableEq γ] {Gs : Finset γ} {κ σ : γ → ℕ}

theorem gx_lt {D : Finset γ} {t t' : γ} (ht : t ∈ Gs) (h : κ t < κ t') :
    gx Gs κ σ D t + σ t ≤ gx Gs κ σ D t' := by
  unfold gx
  have h1 : insert t (Gs.filter fun t'' => κ t'' < κ t) ⊆ Gs.filter fun t'' => κ t'' < κ t' := by
    intro u hu
    rcases mem_insert.1 hu with rfl | hu
    · exact mem_filter.2 ⟨ht, h⟩
    · have := mem_filter.1 hu; exact mem_filter.2 ⟨this.1, by omega⟩
  have h2 := sum_le_sum_of_subset (f := σ) h1
  rw [sum_insert (by simp)] at h2
  have h3 : #(D.filter fun t'' => κ t'' ≤ κ t) ≤ #(D.filter fun t'' => κ t'' ≤ κ t') :=
    card_le_card (monotone_filter_right _ fun u hu => by omega)
  omega

omit [DecidableEq γ] in
theorem gx_mono {D : Finset γ} {t t' : γ} (h : κ t ≤ κ t') :
    gx Gs κ σ D t ≤ gx Gs κ σ D t' := by
  unfold gx
  have h1 : (Gs.filter fun t'' => κ t'' < κ t) ⊆ Gs.filter fun t'' => κ t'' < κ t' := by
    intro u hu
    have := mem_filter.1 hu; exact mem_filter.2 ⟨this.1, by omega⟩
  have h2 := sum_le_sum_of_subset (f := σ) h1
  have h3 : #(D.filter fun t'' => κ t'' ≤ κ t) ≤ #(D.filter fun t'' => κ t'' ≤ κ t') :=
    card_le_card (monotone_filter_right _ fun u hu => by omega)
  omega

theorem gx_insert {D : Finset γ} {u : γ} (hu : u ∉ D) (t : γ) :
    gx Gs κ σ (insert u D) t = gx Gs κ σ D t + if κ u ≤ κ t then 1 else 0 := by
  unfold gx
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [hu])]; omega
  · rfl

theorem gx_top {D : Finset γ} {t : γ} (ht : t ∈ Gs) :
    gx Gs κ σ D t + σ t ≤ ∑ t' ∈ Gs, σ t' + #D := by
  unfold gx
  have h1 : insert t (Gs.filter fun t'' => κ t'' < κ t) ⊆ Gs := by
    intro u hu
    rcases mem_insert.1 hu with rfl | hu
    · exact ht
    · exact (mem_filter.1 hu).1
  have h2 := sum_le_sum_of_subset (f := σ) h1
  rw [sum_insert (by simp)] at h2
  have h3 := card_filter_le D fun t'' => κ t'' ≤ κ t
  omega

end GX

section QG

variable {β γ : Type*} [DecidableEq β] [DecidableEq γ]
  (S : Finset β) (k : β → ℕ) (Gs : Finset γ) (κ σ τ : γ → ℕ) (grp : β → γ) (lo w : β → ℕ)
  (kids : β → Finset γ) (y0 : ℕ)

/-- Recorded incoming edges after the items of key `< n`: pairs (item, reserved group). -/
def qtags (n : ℕ) : Finset (β × γ) :=
  ((S.filter (k · < n)) ×ˢ Gs).filter fun x => x.2 ∈ kids x.1

omit [DecidableEq β] in
theorem mem_qtags {n : ℕ} {x : β × γ} :
    x ∈ qtags S k Gs kids n ↔ x.1 ∈ S ∧ k x.1 < n ∧ x.2 ∈ Gs ∧ x.2 ∈ kids x.1 := by
  unfold qtags; simp only [mem_filter, mem_product]; tauto

/-- The invariant of the queue greedy after the items of key `< n` (paper l.80–107). -/
structure QInv (n : ℕ) (y : β → ℕ) (D : Finset γ) (Ch : Finset (β × γ)) (ny : ℕ) : Prop where
  ylt : ∀ b ∈ S, k b < n → y0 ≤ y b ∧ y b < ny
  y0le : y0 ≤ ny
  ymono : ∀ b ∈ S, ∀ b' ∈ S, k b < n → k b' < n → k b < k b' → y b < y b'
  pord : ∀ b ∈ S, ∀ b' ∈ S, k b < n → k b' < n → k b < k b' → ∀ e < w b,
    gx Gs κ σ D (grp b) + lo b + e + y b < gx Gs κ σ D (grp b') + lo b' + y b'
  pi : ∀ b ∈ S, k b < n → ∀ e < w b, ∀ x ∈ qtags S k Gs kids n,
    gx Gs κ σ D (grp b) + lo b + e + y b ≠ y x.1 + gx Gs κ σ D x.2 + τ x.2
  imono : ∀ x ∈ qtags S k Gs kids n, ∀ x' ∈ qtags S k Gs kids n, κ x.2 < κ x'.2 →
    y x.1 + gx Gs κ σ D x.2 + τ x.2 < y x'.1 + gx Gs κ σ D x'.2 + τ x'.2
  fut : ∀ b'' ∈ S, n ≤ k b'' →
    (∀ b ∈ S, k b < n → ∀ e < w b,
      gx Gs κ σ D (grp b) + lo b + e + y b < gx Gs κ σ D (grp b'') + lo b'' + ny) ∧
    (∀ x ∈ Ch, y x.1 + gx Gs κ σ D x.2 + τ x.2 < gx Gs κ σ D (grp b'') + lo b'' + ny)
  chsub : Ch ⊆ qtags S k Gs kids n
  dsub : ∀ t ∈ D, ∃ x ∈ Ch, x.2 = t
  cnt : ny + #D ≤ y0 + #(S.filter (k · < n)) + #Ch

omit [DecidableEq β] in
theorem QInv.zero : QInv S k Gs κ σ τ grp lo w kids y0 0 (fun _ => y0) ∅ ∅ y0 := by
  refine ⟨fun b _ h => absurd h (Nat.not_lt_zero _), le_rfl, fun b _ _ _ h => absurd h
    (Nat.not_lt_zero _), fun b _ _ _ h => absurd h (Nat.not_lt_zero _),
    fun b _ h => absurd h (Nat.not_lt_zero _), fun x hx => ?_, fun b'' _ _ =>
    ⟨fun b _ h => absurd h (Nat.not_lt_zero _), by simp⟩, empty_subset _, by simp, by simp⟩
  exact absurd ((mem_qtags S k Gs kids).1 hx).2.1 (Nat.not_lt_zero _)

variable {S k Gs κ σ τ grp lo w kids y0}

variable (hk : Set.InjOn k S) (hκ : Set.InjOn κ Gs)
    (hgrp : ∀ b ∈ S, grp b ∈ Gs) (hkids : ∀ b ∈ S, kids b ⊆ Gs)
    (h3 : ∀ b ∈ S, ∀ b' ∈ S, k b < k b' → κ (grp b) ≤ κ (grp b'))
    (h4 : ∀ b ∈ S, ∀ t ∈ kids b, κ (grp b) < κ t)
    (h5 : ∀ b ∈ S, ∀ b' ∈ S, k b < k b' → ∀ t ∈ kids b, ∀ t' ∈ kids b', κ t < κ t')
    (hw : ∀ b ∈ S, 1 ≤ w b ∧ w b ≤ 2)
    (h6 : ∀ b ∈ S, lo b + w b ≤ σ (grp b))
    (h7 : ∀ b ∈ S, ∀ b' ∈ S, grp b = grp b' → k b < k b' → lo b + w b ≤ lo b' + 1)
    (h8 : ∀ b ∈ S, ∀ b' ∈ S, w b = 2 → grp b = grp b' → k b < k b' → ∀ b'' ∈ S, k b ≤ k b'')
    (hτ : ∀ t ∈ Gs, τ t < σ t ∧ τ t ≤ 1)
    (g0 : γ) (hg0 : ∀ t ∈ Gs, κ g0 ≤ κ t)
    (h11 : ∀ b ∈ S, grp b = g0 ∨ ∃ b' ∈ S, k b' < k b ∧ grp b ∈ kids b')

omit [DecidableEq γ] in
include hk h5 in
theorem kids_disj {b b' : β} (hb : b ∈ S) (hb' : b' ∈ S) {t : γ} (ht : t ∈ kids b)
    (ht' : t ∈ kids b') : b = b' := by
  rcases lt_trichotomy (k b) (k b') with h | h | h
  · have := h5 b hb b' hb' h t ht t ht'; omega
  · exact hk hb hb' h
  · have := h5 b' hb' b hb h t ht' t ht; omega

include hk hκ hgrp h3 h4 h5 hw h6 h7 hτ in
/-- One step of the greedy for the item `a` of key `n`, given its position `yA` (the least
`y ≥ ny` whose start avoids the recorded incoming sums) and the new shift set `D'` with the
newly charged shifted tag set `E`. -/
theorem qstep_core {n : ℕ} {y : β → ℕ} {D D' : Finset γ} {Ch E : Finset (β × γ)} {ny yA : ℕ}
    {a : β} (hI : QInv S k Gs κ σ τ grp lo w kids y0 n y D Ch ny) (ha : a ∈ S) (hka : k a = n)
    (n1 : ny ≤ yA)
    (n2 : ∀ x ∈ qtags S k Gs kids n,
      y x.1 + gx Gs κ σ D x.2 + τ x.2 ≠ gx Gs κ σ D (grp a) + lo a + yA)
    (n3 : ∀ m, ny ≤ m → m < yA → ∃ x ∈ qtags S k Gs kids n,
      y x.1 + gx Gs κ σ D x.2 + τ x.2 = gx Gs κ σ D (grp a) + lo a + m)
    (c1 : ∀ t, κ t ≤ κ (grp a) → gx Gs κ σ D' t = gx Gs κ σ D t)
    (c2 : ∀ t, gx Gs κ σ D t ≤ gx Gs κ σ D' t)
    (c3 : ∀ x ∈ qtags S k Gs kids n, gx Gs κ σ D' x.2 = gx Gs κ σ D x.2 ∨
      (gx Gs κ σ D (grp a) + lo a + yA + 1 ≤ y x.1 + gx Gs κ σ D x.2 + τ x.2 ∧
        gx Gs κ σ D' x.2 = gx Gs κ σ D x.2 + 1))
    (c4 : w a = 2 → ∀ x ∈ qtags S k Gs kids n,
      y x.1 + gx Gs κ σ D' x.2 + τ x.2 ≠ gx Gs κ σ D (grp a) + lo a + yA + 1)
    (c5 : ∀ x ∈ qtags S k Gs kids n, ∀ x' ∈ qtags S k Gs kids n, κ x.2 < κ x'.2 →
      y x.1 + gx Gs κ σ D' x.2 + τ x.2 < y x'.1 + gx Gs κ σ D' x'.2 + τ x'.2)
    (c6 : E ⊆ qtags S k Gs kids n)
    (c6' : ∀ x ∈ E, gx Gs κ σ D (grp a) + lo a + yA + 1 ≤ y x.1 + gx Gs κ σ D x.2 + τ x.2)
    (c6'' : ∀ b'' ∈ S, n + 1 ≤ k b'' → ∀ x ∈ E,
      y x.1 + gx Gs κ σ D' x.2 + τ x.2 < gx Gs κ σ D' (grp b'') + lo b'' + (yA + 1))
    (c7 : ∀ t ∈ D', t ∈ D ∨ ∃ x ∈ E, x.2 = t) (c7' : #D' ≤ #D + #E) :
    QInv S k Gs κ σ τ grp lo w kids y0 (n + 1) (Function.update y a yA) D'
      (Ch ∪ (qtags S k Gs kids n).filter (fun x =>
        gx Gs κ σ D (grp a) + lo a + ny ≤ y x.1 + gx Gs κ σ D x.2 + τ x.2 ∧
          y x.1 + gx Gs κ σ D x.2 + τ x.2 < gx Gs κ σ D (grp a) + lo a + yA) ∪ E) (yA + 1) := by
  have hka' : ∀ b ∈ S, k b < n + 1 → k b < n ∨ b = a := by
    intro b hb hlt
    by_cases h : k b < n
    · exact Or.inl h
    · exact Or.inr (hk hb ha (by omega))
  have hne : ∀ b, k b < n → b ≠ a := fun b h h' => by rw [h', hka] at h; omega
  have hya : Function.update y a yA a = yA := Function.update_self _ _ _
  have hyo : ∀ b, k b < n → Function.update y a yA b = y b :=
    fun b h => Function.update_of_ne (hne b h) _ _
  have hmq := fun {m : ℕ} {x : β × γ} => mem_qtags (n := m) (x := x) S k Gs kids
  have F1 := (hI.fut a ha hka.ge).1
  have F2 := (hI.fut a ha hka.ge).2
  have hPu : ∀ b ∈ S, k b < n + 1 → gx Gs κ σ D' (grp b) = gx Gs κ σ D (grp b) := by
    intro b hb hlt
    apply c1
    rcases hka' b hb hlt with h | h
    · exact h3 b hb a ha (by omega)
    · rw [h]
  have hwa := hw a ha
  have hGa : gx Gs κ σ D' (grp a) = gx Gs κ σ D (grp a) := c1 _ le_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb hlt
    rcases hka' b hb hlt with h | h
    · rw [hyo b h]; have := hI.ylt b hb h; omega
    · rw [h, hya]; have := hI.y0le; omega
  · have := hI.y0le; omega
  · intro b hb b' hb' hlt hlt' hbb
    rcases hka' b hb hlt with h | h <;> rcases hka' b' hb' hlt' with h' | h'
    · rw [hyo b h, hyo b' h']; exact hI.ymono b hb b' hb' h h' hbb
    · rw [hyo b h, h', hya]; have := (hI.ylt b hb h).2; omega
    · rw [h] at hbb; omega
    · rw [h, h'] at hbb; omega
  · intro b hb b' hb' hlt hlt' hbb e he
    rw [hPu b hb hlt, hPu b' hb' hlt']
    rcases hka' b hb hlt with h | h <;> rcases hka' b' hb' hlt' with h' | h'
    · rw [hyo b h, hyo b' h']; exact hI.pord b hb b' hb' h h' hbb e he
    · rw [h', hyo b h, hya]; have := F1 b hb h e he; omega
    · rw [h] at hbb; omega
    · rw [h, h'] at hbb; omega
  · intro b hb hlt e he x hx
    obtain ⟨hx1, hxk, hxG, hxk2⟩ := hmq.1 hx
    rw [hPu b hb hlt]
    rcases hka' b hb hlt with h | h <;> rcases hka' x.1 hx1 hxk with h' | h'
    · have hxo := hmq.2 ⟨hx1, h', hxG, hxk2⟩
      rw [hyo b h, hyo x.1 h']
      rcases c3 x hxo with hc | ⟨hc1, hc2⟩
      · rw [hc]; exact hI.pi b hb h e he x hxo
      · rw [hc2]; have := F1 b hb h e he; omega
    · rw [hyo b h, h', hya]
      have hκ1 : κ (grp b) < κ x.2 :=
        lt_of_le_of_lt (h3 b hb a ha (by omega)) (h4 a ha x.2 (h' ▸ hxk2))
      have := gx_lt (D := D') (σ := σ) (hgrp b hb) hκ1
      rw [hPu b hb hlt] at this
      have := h6 b hb; have := (hI.ylt b hb h).2
      omega
    · have hxo := hmq.2 ⟨hx1, h', hxG, hxk2⟩
      rw [h] at he ⊢
      rw [hya, hyo x.1 h']
      rcases c3 x hxo with hc | ⟨hc1, hc2⟩
      · rcases (show e = 0 ∨ e = 1 by omega) with he0 | he1
        · rw [hc]; have := n2 x hxo; omega
        · have := c4 (by omega) x hxo; omega
      · rw [hc2]; omega
    · rw [h] at he ⊢
      rw [h', hya]
      have := gx_lt (D := D') (σ := σ) (hgrp a ha) (h4 a ha x.2 (h' ▸ hxk2))
      rw [hGa] at this
      have := h6 a ha
      omega
  · intro x hx x' hx' hκx
    obtain ⟨hx1, hxk, hxG, hxk2⟩ := hmq.1 hx
    obtain ⟨hx1', hxk', hxG', hxk2'⟩ := hmq.1 hx'
    rcases hka' x.1 hx1 hxk with h | h <;> rcases hka' x'.1 hx1' hxk' with h' | h'
    · rw [hyo x.1 h, hyo x'.1 h']
      exact c5 x (hmq.2 ⟨hx1, h, hxG, hxk2⟩) x' (hmq.2 ⟨hx1', h', hxG', hxk2'⟩) hκx
    · rw [hyo x.1 h, h', hya]
      have := gx_lt (D := D') (σ := σ) hxG hκx
      have := (hτ x.2 hxG).1; have := (hI.ylt x.1 hx1 h).2
      omega
    · exfalso
      have := h5 x'.1 hx1' a ha (by omega) x'.2 hxk2' x.2 (h ▸ hxk2)
      omega
    · rw [h, h', hya]
      have := gx_lt (D := D') (σ := σ) hxG hκx
      have := (hτ x.2 hxG).1
      omega
  · intro b'' hb'' hn''
    have hkey : gx Gs κ σ D (grp a) + lo a + w a ≤ gx Gs κ σ D' (grp b'') + lo b'' + 1 := by
      by_cases hg : grp b'' = grp a
      · rw [hg, hGa]; have := h7 a ha b'' hb'' hg.symm (by omega); omega
      · have hlt : κ (grp a) < κ (grp b'') := lt_of_le_of_ne (h3 a ha b'' hb'' (by omega))
          (fun h => hg (hκ (hgrp b'' hb'') (hgrp a ha) h.symm))
        have := gx_lt (D := D') (σ := σ) (hgrp a ha) hlt
        rw [hGa] at this
        have := h6 a ha
        omega
    have hold := hI.fut b'' hb'' (by omega)
    have hc2'' := c2 (grp b'')
    refine ⟨?_, ?_⟩
    · intro b hb hlt e he
      rw [hPu b hb hlt]
      rcases hka' b hb hlt with h | h
      · rw [hyo b h]; have := hold.1 b hb h e he; omega
      · rw [h] at he ⊢; rw [hya]; omega
    · intro x hx
      rcases mem_union.1 hx with hx | hx
      · rcases mem_union.1 hx with hx | hx
        · have hxo := hI.chsub hx
          obtain ⟨-, hxk, -, -⟩ := hmq.1 hxo
          rw [hyo x.1 hxk]
          have h1 := hold.2 x hx; have h2 := F2 x hx
          rcases c3 x hxo with hc | ⟨hc1, -⟩
          · rw [hc]; omega
          · omega
        · obtain ⟨hxo, hr1, hr2⟩ := mem_filter.1 hx
          obtain ⟨-, hxk, -, -⟩ := hmq.1 hxo
          rw [hyo x.1 hxk]
          rcases c3 x hxo with hc | ⟨hc1, -⟩
          · rw [hc]; omega
          · omega
      · obtain ⟨-, hxk, -, -⟩ := hmq.1 (c6 hx)
        rw [hyo x.1 hxk]
        exact c6'' b'' hb'' hn'' x hx
  · intro x hx
    have hsub : qtags S k Gs kids n ⊆ qtags S k Gs kids (n + 1) := by
      intro x hx
      obtain ⟨h1, h2, h3, h4⟩ := hmq.1 hx
      exact hmq.2 ⟨h1, by omega, h3, h4⟩
    rcases mem_union.1 hx with hx | hx
    · rcases mem_union.1 hx with hx | hx
      · exact hsub (hI.chsub hx)
      · exact hsub (mem_filter.1 hx).1
    · exact hsub (c6 hx)
  · intro t ht
    rcases c7 t ht with h | ⟨x, hx, hxt⟩
    · obtain ⟨x, hx, hxt⟩ := hI.dsub t h
      exact ⟨x, mem_union.2 (Or.inl (mem_union.2 (Or.inl hx))), hxt⟩
    · exact ⟨x, mem_union.2 (Or.inr hx), hxt⟩
  · set Rej := (qtags S k Gs kids n).filter (fun x =>
        gx Gs κ σ D (grp a) + lo a + ny ≤ y x.1 + gx Gs κ σ D x.2 + τ x.2 ∧
          y x.1 + gx Gs κ σ D x.2 + τ x.2 < gx Gs κ σ D (grp a) + lo a + yA) with hRej
    have hs : S.filter (k · < n + 1) = insert a (S.filter (k · < n)) := by
      ext b
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hb, hlt⟩
        rcases hka' b hb hlt with h | h
        · exact Or.inr ⟨hb, h⟩
        · exact Or.inl h
      · rintro (rfl | ⟨hb, hlt⟩)
        · exact ⟨ha, by omega⟩
        · exact ⟨hb, by omega⟩
    have hanot : a ∉ S.filter (k · < n) := fun h => by
      have := (mem_filter.1 h).2; omega
    rw [hs, card_insert_of_notMem hanot]
    have hd1 : Disjoint Ch Rej := by
      rw [disjoint_left]
      intro x hx hx'
      have := F2 x hx
      have := (mem_filter.1 hx').2.1
      omega
    have hd2 : Disjoint (Ch ∪ Rej) E := by
      rw [disjoint_left]
      intro x hx hx'
      have := c6' x hx'
      rcases mem_union.1 hx with hx | hx
      · have := F2 x hx; omega
      · have := (mem_filter.1 hx).2.2; omega
    rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1]
    have hRc : yA - ny ≤ #Rej := by
      have hsub : Ico (gx Gs κ σ D (grp a) + lo a + ny) (gx Gs κ σ D (grp a) + lo a + yA) ⊆
          Rej.image (fun x => y x.1 + gx Gs κ σ D x.2 + τ x.2) := by
        intro m hm
        obtain ⟨hm1, hm2⟩ := mem_Ico.1 hm
        obtain ⟨x, hx, hxe⟩ := n3 (m - (gx Gs κ σ D (grp a) + lo a)) (by omega) (by omega)
        exact mem_image.2 ⟨x, mem_filter.2 ⟨hx, by omega, by omega⟩, by omega⟩
      have := (card_le_card hsub).trans card_image_le
      rw [Nat.card_Ico] at this
      omega
    have := hI.cnt
    omega

include hk hκ hgrp h3 h4 h5 hw h6 h7 h8 hτ hg0 h11 in
/-- One step of the greedy: process the item of key `n`, if any (paper l.61–107). -/
theorem qstep {n : ℕ} {y : β → ℕ} {D : Finset γ} {Ch : Finset (β × γ)} {ny : ℕ}
    (hI : QInv S k Gs κ σ τ grp lo w kids y0 n y D Ch ny) :
    ∃ (y' : β → ℕ) (D' : Finset γ) (Ch' : Finset (β × γ)) (ny' : ℕ),
      QInv S k Gs κ σ τ grp lo w kids y0 (n + 1) y' D' Ch' ny' := by
  have hmq := fun {m : ℕ} {x : β × γ} => mem_qtags (n := m) (x := x) S k Gs kids
  by_cases hex : ∃ a ∈ S, k a = n
  swap
  · push Not at hex
    have hlt : ∀ b ∈ S, k b < n + 1 → k b < n :=
      fun b hb h => lt_of_le_of_ne (by omega) (hex b hb)
    have htags : qtags S k Gs kids (n + 1) = qtags S k Gs kids n := by
      ext x; rw [hmq, hmq]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, hlt _ h1 h2, h3, h4⟩
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, by omega, h3, h4⟩
    have hfilt : S.filter (k · < n + 1) = S.filter (k · < n) :=
      filter_congr fun b hb => ⟨hlt b hb, fun h => by omega⟩
    refine ⟨y, D, Ch, ny, fun b hb h => hI.ylt b hb (hlt b hb h), hI.y0le,
      fun b hb b' hb' h h' => hI.ymono b hb b' hb' (hlt b hb h) (hlt b' hb' h'),
      fun b hb b' hb' h h' => hI.pord b hb b' hb' (hlt b hb h) (hlt b' hb' h'),
      fun b hb h => by rw [htags]; exact hI.pi b hb (hlt b hb h), by rw [htags]; exact hI.imono,
      fun b'' hb'' h => ?_, by rw [htags]; exact hI.chsub, hI.dsub,
      by rw [hfilt]; exact hI.cnt⟩
    have := hI.fut b'' hb'' (by omega)
    exact ⟨fun b hb h => this.1 b hb (hlt b hb h), this.2⟩
  obtain ⟨a, ha, hka⟩ := hex
  have F2 := (hI.fut a ha hka.ge).2
  set Inc := (qtags S k Gs kids n).image (fun x => y x.1 + gx Gs κ σ D x.2 + τ x.2) with hInc
  have hexy : ∃ m, ny ≤ m ∧ gx Gs κ σ D (grp a) + lo a + m ∉ Inc := by
    refine ⟨ny + Inc.sup id + 1, by omega, fun h => ?_⟩
    have := le_sup (f := id) h
    simp only [id] at this
    omega
  obtain ⟨hyA1, hyA2⟩ := Nat.find_spec hexy
  set yA := Nat.find hexy with hyA
  have n2 : ∀ x ∈ qtags S k Gs kids n,
      y x.1 + gx Gs κ σ D x.2 + τ x.2 ≠ gx Gs κ σ D (grp a) + lo a + yA :=
    fun x hx h => hyA2 (mem_image.2 ⟨x, hx, h⟩)
  have n3 : ∀ m, ny ≤ m → m < yA → ∃ x ∈ qtags S k Gs kids n,
      y x.1 + gx Gs κ σ D x.2 + τ x.2 = gx Gs κ σ D (grp a) + lo a + m := by
    intro m h1 h2
    have := Nat.find_min hexy h2
    have hm : gx Gs κ σ D (grp a) + lo a + m ∈ Inc := by
      by_contra hc; exact this ⟨h1, hc⟩
    obtain ⟨x, hx, hxe⟩ := mem_image.1 hm
    exact ⟨x, hx, hxe⟩
  -- incoming sums up to the current group are at most the start (paper l.90–93)
  have F3 : ∀ x ∈ qtags S k Gs kids n, κ x.2 ≤ κ (grp a) →
      y x.1 + gx Gs κ σ D x.2 + τ x.2 ≤ gx Gs κ σ D (grp a) + lo a + yA := by
    intro x hx hle
    obtain ⟨hx1, hxk, hxG, hxk2⟩ := hmq.1 hx
    rcases h11 a ha with hg | ⟨b', hb', hkb', hgb'⟩
    · exfalso
      have := h4 x.1 hx1 x.2 hxk2
      have := hg0 (grp x.1) (hgrp x.1 hx1)
      rw [hg] at hle
      omega
    · have hkb'n : k b' < n := by rw [← hka]; exact hkb'
      have hx' : (b', grp a) ∈ qtags S k Gs kids n := hmq.2 ⟨hb', hkb'n, hgrp a ha, hgb'⟩
      have hb'y := (hI.ylt b' hb' hkb'n).2
      have hτa := (hτ (grp a) (hgrp a ha)).2
      rcases eq_or_lt_of_le hle with heq | hlt
      · have ht : x.2 = grp a := hκ hxG (hgrp a ha) heq
        have hb : x.1 = b' := kids_disj hk h5 hx1 hb' hxk2 (ht ▸ hgb')
        rw [ht, hb]; omega
      · have : y x.1 + gx Gs κ σ D x.2 + τ x.2 < y b' + gx Gs κ σ D (grp a) + τ (grp a) :=
          hI.imono x hx (b', grp a) hx' hlt
        omega
  by_cases hsh : w a = 2 ∧ gx Gs κ σ D (grp a) + lo a + yA + 1 ∈ Inc
  · obtain ⟨hw2, hin⟩ := hsh
    obtain ⟨xs, hxs, hxse⟩ := mem_image.1 hin
    obtain ⟨hxs1, hxsk, hxsG, hxsk2⟩ := hmq.1 hxs
    -- the hit is at a strictly later group (paper l.97)
    have hκs : κ (grp a) < κ xs.2 := by
      by_contra hle
      have := F3 xs hxs (not_lt.1 hle)
      omega
    have hxsD : xs.2 ∉ D := by
      intro hD
      obtain ⟨x, hx, hxt⟩ := hI.dsub _ hD
      obtain ⟨hx1, hxk, hxG, hxk2⟩ := hmq.1 (hI.chsub hx)
      have h1 : x.1 = xs.1 := kids_disj hk h5 hx1 hxs1 hxk2 (hxt ▸ hxsk2)
      have hxx : x = xs := Prod.ext h1 hxt
      have := F2 x hx
      rw [hxx] at this
      have := (hw a ha).1
      omega
    have hge : ∀ x ∈ qtags S k Gs kids n, κ xs.2 ≤ κ x.2 →
        gx Gs κ σ D (grp a) + lo a + yA + 1 ≤ y x.1 + gx Gs κ σ D x.2 + τ x.2 := by
      intro x hx hle
      obtain ⟨hx1, hxk, hxG, hxk2⟩ := hmq.1 hx
      rcases eq_or_lt_of_le hle with heq | hlt
      · have ht : xs.2 = x.2 := hκ hxsG hxG heq
        have hb : xs.1 = x.1 := kids_disj hk h5 hxs1 hx1 hxsk2 (ht ▸ hxk2)
        have : xs = x := Prod.ext hb ht
        rw [← this]; omega
      · have := hI.imono xs hxs x hx hlt; omega
    have hlt' : ∀ x ∈ qtags S k Gs kids n, ¬ κ xs.2 ≤ κ x.2 →
        y x.1 + gx Gs κ σ D x.2 + τ x.2 < gx Gs κ σ D (grp a) + lo a + yA + 1 := by
      intro x hx hle
      have := hI.imono x hx xs hxs (not_le.1 hle); omega
    have hins := fun t => gx_insert (Gs := Gs) (κ := κ) (σ := σ) hxsD t
    refine ⟨Function.update y a yA, insert xs.2 D, _, yA + 1,
      qstep_core hk hκ hgrp h3 h4 h5 hw h6 h7 hτ (E := {xs}) hI ha hka hyA1 n2 n3
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · intro t ht; rw [hins, if_neg (by omega)]; omega
    · intro t; rw [hins]; omega
    · intro x hx
      rw [hins]
      by_cases hle : κ xs.2 ≤ κ x.2
      · right; rw [if_pos hle]; exact ⟨hge x hx hle, rfl⟩
      · left; rw [if_neg hle]; omega
    · intro _ x hx
      rw [hins]
      by_cases hle : κ xs.2 ≤ κ x.2
      · rw [if_pos hle]; have := hge x hx hle; omega
      · rw [if_neg hle]; have := hlt' x hx hle; omega
    · intro x hx x' hx' hlt
      rw [hins, hins]
      have := hI.imono x hx x' hx' hlt
      split_ifs <;> omega
    · exact singleton_subset_iff.2 hxs
    · intro x hx; rw [mem_singleton.1 hx]; omega
    · -- the shifted sum is below all later starts (paper l.103–106)
      intro b'' hb'' hn'' x hx
      rw [mem_singleton.1 hx, hins, if_pos le_rfl]
      have hg : grp b'' ≠ grp a := by
        intro hg
        have := h8 a ha b'' hb'' hw2 hg.symm (by omega) xs.1 hxs1
        omega
      have hlt : κ (grp a) < κ (grp b'') := lt_of_le_of_ne (h3 a ha b'' hb'' (by omega))
        (fun h => hg (hκ (hgrp b'' hb'') (hgrp a ha) h.symm))
      have := gx_lt (D := insert xs.2 D) (σ := σ) (hgrp a ha) hlt
      rw [hins (grp a), if_neg (by omega)] at this
      have := h6 a ha
      omega
    · intro t ht
      rcases mem_insert.1 ht with h | h
      · right; exact ⟨xs, mem_singleton_self _, h.symm⟩
      · left; exact h
    · rw [card_singleton]; exact card_insert_le _ _
  · refine ⟨Function.update y a yA, D, _, yA + 1,
      qstep_core hk hκ hgrp h3 h4 h5 hw h6 h7 hτ (E := ∅) hI ha hka hyA1 n2 n3
        (fun _ _ => rfl) (fun _ => le_rfl) (fun _ _ => Or.inl rfl) ?_ hI.imono (empty_subset _)
        (by simp) (by simp) (fun t ht => Or.inl ht) (by simp)⟩
    intro hw2 x hx h
    exact hsh ⟨hw2, mem_image.2 ⟨x, hx, h⟩⟩

end QG

/-- The queue greedy (Lemma `queue`, paper l.59–107), stated without trees. Items `S` (the
`B`-vertices other than the root) are processed in `k` order; groups `Gs` are reserved in `κ`
order and occupy blocks of `σ` positions starting at `gx`. Item `b` proposes the `w b` sums
`gx (grp b) + lo b + e + y b` (`e < w b`); a group `t ∈ kids b` gets the incoming sum
`y b + gx t + τ t`. `D` is the set of shifted groups. -/
theorem qgreedy {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset β) (k : β → ℕ) (Gs : Finset γ) (κ σ τ : γ → ℕ) (grp : β → γ) (lo w : β → ℕ)
    (kids : β → Finset γ) (g0 : γ) (y0 : ℕ)
    (hk : Set.InjOn k S) (hκ : Set.InjOn κ Gs)
    (hgrp : ∀ b ∈ S, grp b ∈ Gs) (hkids : ∀ b ∈ S, kids b ⊆ Gs)
    (h3 : ∀ b ∈ S, ∀ b' ∈ S, k b < k b' → κ (grp b) ≤ κ (grp b'))
    (h4 : ∀ b ∈ S, ∀ t ∈ kids b, κ (grp b) < κ t)
    (h5 : ∀ b ∈ S, ∀ b' ∈ S, k b < k b' → ∀ t ∈ kids b, ∀ t' ∈ kids b', κ t < κ t')
    (hw : ∀ b ∈ S, 1 ≤ w b ∧ w b ≤ 2)
    (h6 : ∀ b ∈ S, lo b + w b ≤ σ (grp b))
    (h7 : ∀ b ∈ S, ∀ b' ∈ S, grp b = grp b' → k b < k b' → lo b + w b ≤ lo b' + 1)
    (h8 : ∀ b ∈ S, ∀ b' ∈ S, w b = 2 → grp b = grp b' → k b < k b' → ∀ b'' ∈ S, k b ≤ k b'')
    (hτ : ∀ t ∈ Gs, τ t < σ t ∧ τ t ≤ 1)
    (hg0 : ∀ t ∈ Gs, κ g0 ≤ κ t)
    (h11 : ∀ b ∈ S, grp b = g0 ∨ ∃ b' ∈ S, k b' < k b ∧ grp b ∈ kids b') :
    ∃ (y : β → ℕ) (D : Finset γ) (ny : ℕ),
      (∀ b ∈ S, y0 ≤ y b ∧ y b < ny) ∧
      (∀ b ∈ S, ∀ b' ∈ S, k b < k b' → y b < y b') ∧
      (∀ t ∈ D, ∃ b ∈ S, t ∈ kids b) ∧
      (∀ b ∈ S, ∀ b' ∈ S, ∀ e < w b, ∀ e' < w b',
        gx Gs κ σ D (grp b) + lo b + e + y b = gx Gs κ σ D (grp b') + lo b' + e' + y b' →
          b = b' ∧ e = e') ∧
      (∀ b ∈ S, ∀ b' ∈ S, ∀ t ∈ kids b, ∀ t' ∈ kids b',
        y b + gx Gs κ σ D t + τ t = y b' + gx Gs κ σ D t' + τ t' → t = t') ∧
      (∀ b ∈ S, ∀ e < w b, ∀ b' ∈ S, ∀ t ∈ kids b',
        gx Gs κ σ D (grp b) + lo b + e + y b ≠ y b' + gx Gs κ σ D t + τ t) ∧
      y0 ≤ ny ∧ ny + #D ≤ y0 + #S + #(S.biUnion kids) := by
  have hmq := fun {m : ℕ} {x : β × γ} => mem_qtags (n := m) (x := x) S k Gs kids
  have hall : ∀ n, ∃ y D Ch ny, QInv S k Gs κ σ τ grp lo w kids y0 n y D Ch ny := by
    intro n
    induction n with
    | zero => exact ⟨_, _, _, _, QInv.zero S k Gs κ σ τ grp lo w kids y0⟩
    | succ n ih =>
      obtain ⟨y, D, Ch, ny, hI⟩ := ih
      exact qstep hk hκ hgrp h3 h4 h5 hw h6 h7 h8 hτ g0 hg0 h11 hI
  have hkn : ∀ b ∈ S, k b < S.sup k + 1 := fun b hb => Nat.lt_succ_of_le (le_sup hb)
  obtain ⟨y, D, Ch, ny, hI⟩ := hall (S.sup k + 1)
  refine ⟨y, D, ny, fun b hb => hI.ylt b hb (hkn b hb),
    fun b hb b' hb' h => hI.ymono b hb b' hb' (hkn b hb) (hkn b' hb') h, ?_, ?_, ?_, ?_,
    hI.y0le, ?_⟩
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := hI.dsub t ht
    obtain ⟨h1, -, -, h4⟩ := hmq.1 (hI.chsub hx)
    exact ⟨x.1, h1, h4⟩
  · intro b hb b' hb' e he e' he' h
    rcases lt_trichotomy (k b) (k b') with hl | hl | hl
    · have := hI.pord b hb b' hb' (hkn b hb) (hkn b' hb') hl e he; omega
    · have := hk hb hb' hl; subst this; exact ⟨rfl, by omega⟩
    · have := hI.pord b' hb' b hb (hkn b' hb') (hkn b hb) hl e' he'; omega
  · intro b hb b' hb' t ht t' ht' h
    have hx : (b, t) ∈ qtags S k Gs kids (S.sup k + 1) :=
      hmq.2 ⟨hb, hkn b hb, hkids b hb ht, ht⟩
    have hx' : (b', t') ∈ qtags S k Gs kids (S.sup k + 1) :=
      hmq.2 ⟨hb', hkn b' hb', hkids b' hb' ht', ht'⟩
    rcases lt_trichotomy (κ t) (κ t') with hl | hl | hl
    · have : y b + gx Gs κ σ D t + τ t < y b' + gx Gs κ σ D t' + τ t' :=
        hI.imono _ hx _ hx' hl
      omega
    · exact hκ (hkids b hb ht) (hkids b' hb' ht') hl
    · have : y b' + gx Gs κ σ D t' + τ t' < y b + gx Gs κ σ D t + τ t :=
        hI.imono _ hx' _ hx hl
      omega
  · intro b hb e he b' hb' t ht
    exact hI.pi b hb (hkn b hb) e he (b', t) (hmq.2 ⟨hb', hkn b' hb', hkids b' hb' ht, ht⟩)
  · have hS : S.filter (k · < S.sup k + 1) = S := filter_true_of_mem hkn
    have hc := hI.cnt
    rw [hS] at hc
    have hinj : Set.InjOn Prod.snd (Ch : Set (β × γ)) := by
      intro x hx x' hx' h
      obtain ⟨h1, -, -, h4⟩ := hmq.1 (hI.chsub hx)
      obtain ⟨h1', -, -, h4'⟩ := hmq.1 (hI.chsub hx')
      exact Prod.ext (kids_disj hk h5 h1 h1' h4 (h ▸ h4')) h
    have hsub : Ch.image Prod.snd ⊆ S.biUnion kids := by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ht
      obtain ⟨h1, -, -, h4⟩ := hmq.1 (hI.chsub hx)
      exact mem_biUnion.2 ⟨x.1, h1, h4⟩
    have := card_le_card hsub
    rw [card_image_of_injOn hinj] at this
    omega

section QueueTree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Recursion along a map `P` wherever it lowers the key. -/
def RTree.descend (T : RTree V) (P : V → V) (F : V → ℕ → ℕ) (v : V) : ℕ :=
  if _h : T.key (P v) < T.key v then F v (T.descend P F (P v)) else F v 0
termination_by T.key v

omit [Fintype V] [DecidableEq V] in
theorem RTree.exists_key (T : RTree V) (R : V → Prop) [DecidablePred R] (P : V → V)
    (lab : V → ℕ) (L : ℕ) (hP : ∀ v, R v → T.key (P v) < T.key v) :
    ∃ K : V → ℕ, (∀ v, R v → K v = (K (P v) + 1) * L + lab v) ∧ ∀ v, ¬ R v → K v = 0 := by
  let F : V → ℕ → ℕ := fun v q => if R v then (q + 1) * L + lab v else 0
  refine ⟨T.descend P F, fun v hv => ?_, fun v hv => ?_⟩
  · rw [RTree.descend, dif_pos (hP v hv)]
    simp only [F, if_pos hv]
  · rw [RTree.descend]
    split_ifs <;> simp [F, hv]

variable (T : RTree V) (A : Finset V) (M : Finset (V × V))

/-- The top of the group of `u`: its grandparent if `u` is the lower end of a link. -/
def qtop (u : V) : V := if ∃ l ∈ M, l.2 = u then T.par (T.par u) else u

/-- The group tops: vertices of `A` that are not the lower end of a link. -/
def qGs : Finset V := A.filter fun u => ∀ l ∈ M, l.2 ≠ u

/-- In the pair of the link `l`, the lower end `l.2` is put second (paper l.53–57, with the
initial exception l.69–72). -/
def qPx (l : V × V) : Prop := T.ch l.2 = ∅ ∨ (l.1 ≠ T.root ∧ T.par l.1 = T.root)

instance : DecidablePred (qPx T) := fun l => by unfold qPx; infer_instance

/-- Offset of a vertex inside its block. -/
def qoff (u : V) : ℕ := if ∃ l ∈ M, (l.1 = u ∧ ¬ qPx T l) ∨ (l.2 = u ∧ qPx T l) then 1 else 0

/-- Block size of a group top. -/
def qσ (t : V) : ℕ := if ∃ l ∈ M, l.1 = t then 2 else 1

/-- Connectors: middle vertices of links. -/
def qconn (b : V) : Prop := ∃ l ∈ M, T.par l.2 = b

instance : DecidablePred (qconn T M) := fun b => by unfold qconn; infer_instance

/-- The connector of the initial exception (paper l.69–75), processed first. -/
def qxc (b : V) : Prop :=
  ∃ l ∈ M, T.par l.2 = b ∧ l.1 ≠ T.root ∧ T.par l.1 = T.root ∧ T.ch l.2 ≠ ∅

instance : DecidablePred (qxc T M) := fun b => by unfold qxc; infer_instance

variable {T A M}

theorem link_spec (hM : T.LinkMatching M) {l : V × V} (hl : l ∈ M) :
    l.2 ≠ T.root ∧ T.par l.2 ≠ T.root ∧ T.par (T.par l.2) = l.1 := by
  have h := hM.gch l hl
  simp only [RTree.gch, RTree.ch, mem_biUnion, mem_filter, mem_univ, true_and] at h
  obtain ⟨c, ⟨hc, hcp⟩, h2, h2p⟩ := h
  subst h2p
  exact ⟨h2, hc, hcp⟩

theorem link_col (hA : ∀ v, v ≠ T.root → (T.par v ∈ A ↔ v ∉ A)) (hM : T.LinkMatching M)
    {l : V × V} (hl : l ∈ M) : (l.1 ∈ A ↔ l.2 ∈ A) ∧ (T.par l.2 ∈ A ↔ l.2 ∉ A) := by
  obtain ⟨h1, h2, h3⟩ := link_spec hM hl
  have a := hA l.2 h1
  have b := hA (T.par l.2) h2
  rw [h3] at b
  tauto

theorem qoff_fst (hM : T.LinkMatching M) {l : V × V} (hl : l ∈ M) :
    qoff T M l.1 = if qPx T l then 0 else 1 := by
  unfold qoff
  by_cases hp : qPx T l
  · rw [if_pos hp, if_neg]
    rintro ⟨l', hl', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · rw [hM.inj1 l' hl' l hl h1] at h2; exact h2 hp
    · exact hM.disj l hl l' hl' h1.symm
  · rw [if_neg hp, if_pos ⟨l, hl, Or.inl ⟨rfl, hp⟩⟩]

theorem qoff_snd (hM : T.LinkMatching M) {l : V × V} (hl : l ∈ M) :
    qoff T M l.2 = if qPx T l then 1 else 0 := by
  unfold qoff
  by_cases hp : qPx T l
  · rw [if_pos hp, if_pos ⟨l, hl, Or.inr ⟨rfl, hp⟩⟩]
  · rw [if_neg hp, if_neg]
    rintro ⟨l', hl', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact hM.disj l' hl' l hl h1
    · rw [hM.inj2 l' hl' l hl h1] at h2; exact hp h2

theorem qoff_none {u : V} (h : ∀ l ∈ M, l.1 ≠ u ∧ l.2 ≠ u) : qoff T M u = 0 := by
  unfold qoff
  rw [if_neg]
  rintro ⟨l, hl, ⟨h1, -⟩ | ⟨h1, -⟩⟩
  · exact (h l hl).1 h1
  · exact (h l hl).2 h1

theorem qoff_le (u : V) : qoff T M u ≤ 1 := by unfold qoff; split_ifs <;> omega

omit [Fintype V] in
theorem qσ_fst {l : V × V} (hl : l ∈ M) : qσ M l.1 = 2 := by
  unfold qσ; rw [if_pos ⟨l, hl, rfl⟩]

omit [Fintype V] in
theorem qσ_pos (t : V) : 1 ≤ qσ M t := by unfold qσ; split_ifs <;> omega

theorem qtop_snd (hM : T.LinkMatching M) {l : V × V} (hl : l ∈ M) : qtop T M l.2 = l.1 := by
  unfold qtop; rw [if_pos ⟨l, hl, rfl⟩]; exact (link_spec hM hl).2.2

omit [Fintype V] in
theorem qtop_of {u : V} (h : ∀ l ∈ M, l.2 ≠ u) : qtop T M u = u := by
  unfold qtop; rw [if_neg]; rintro ⟨l, hl, h'⟩; exact h l hl h'

theorem qtop_fst (hM : T.LinkMatching M) {l : V × V} (hl : l ∈ M) : qtop T M l.1 = l.1 :=
  qtop_of fun l' hl' h => hM.disj l hl l' hl' h.symm

theorem mem_qGs {u : V} : u ∈ qGs A M ↔ u ∈ A ∧ ∀ l ∈ M, l.2 ≠ u := by
  unfold qGs; simp

theorem qtop_mem (hA : ∀ v, v ≠ T.root → (T.par v ∈ A ↔ v ∉ A)) (hM : T.LinkMatching M)
    {u : V} (hu : u ∈ A) : qtop T M u ∈ qGs A M := by
  by_cases h : ∃ l ∈ M, l.2 = u
  · obtain ⟨l, hl, rfl⟩ := h
    rw [qtop_snd hM hl, mem_qGs]
    exact ⟨(link_col hA hM hl).1.2 hu, fun l' hl' h' => hM.disj l hl l' hl' h'.symm⟩
  · push Not at h
    rw [qtop_of h, mem_qGs]
    exact ⟨hu, h⟩

theorem qoff_lt (hM : T.LinkMatching M) (u : V) : qoff T M u < qσ M (qtop T M u) := by
  by_cases h : ∃ l ∈ M, l.2 = u
  · obtain ⟨l, hl, rfl⟩ := h
    rw [qtop_snd hM hl, qσ_fst hl]; have := qoff_le (T := T) (M := M) l.2; omega
  · push Not at h
    rw [qtop_of h]
    by_cases h' : ∃ l ∈ M, l.1 = u
    · obtain ⟨l, hl, rfl⟩ := h'
      rw [qσ_fst hl]; have := qoff_le (T := T) (M := M) l.1; omega
    · push Not at h'
      rw [qoff_none fun l hl => ⟨h' l hl, h l hl⟩]; exact qσ_pos u

theorem qoff_inj (hM : T.LinkMatching M) {u u' : V} (ht : qtop T M u = qtop T M u')
    (ho : qoff T M u = qoff T M u') : u = u' := by
  by_cases h : ∃ l ∈ M, l.2 = u <;> by_cases h' : ∃ l ∈ M, l.2 = u'
  · obtain ⟨l, hl, rfl⟩ := h
    obtain ⟨l', hl', rfl⟩ := h'
    rw [qtop_snd hM hl, qtop_snd hM hl'] at ht
    rw [hM.inj1 l hl l' hl' ht]
  · obtain ⟨l, hl, rfl⟩ := h
    push Not at h'
    rw [qtop_snd hM hl, qtop_of h'] at ht
    subst ht
    rw [qoff_snd hM hl, qoff_fst hM hl] at ho
    split_ifs at ho
  · obtain ⟨l', hl', rfl⟩ := h'
    push Not at h
    rw [qtop_snd hM hl', qtop_of h] at ht
    subst ht
    rw [qoff_snd hM hl', qoff_fst hM hl'] at ho
    split_ifs at ho
  · push Not at h h'
    rwa [qtop_of h, qtop_of h'] at ht

theorem divmod_aux {a q L : ℕ} (ha : a < L) : (q * L + a) / L = q ∧ (q * L + a) % L = a := by
  constructor
  · rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
  · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

end QueueTree

section Queue

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Lemma `queue`: with `r` matched links inside the side `A`, the surplus `|A| - 1 - r` is
achievable. Here `LA + LB - 1` is the largest label and `|V| = m + 1`. -/
theorem queue (T : RTree V) (hleaf : #(T.ch T.root) = 1) (A : Finset V)
    (hA : ∀ v, v ≠ T.root → (T.par v ∈ A ↔ v ∉ A)) {M : Finset (V × V)}
    (hM : T.LinkMatching M) :
    ∃ (pos : V → ℕ) (LA LB : ℕ),
      (∀ v w, (v ∈ A ↔ w ∈ A) → pos v = pos w → v = w) ∧
      (∀ v ∈ A, pos v < LA) ∧ (∀ v, v ∉ A → pos v < LB) ∧
      (∀ v w, v ≠ T.root → w ≠ T.root → pos v + pos (T.par v) = pos w + pos (T.par w) → v = w) ∧
      LA + LB + 1 + #(M.filter (·.1 ∈ A)) ≤ Fintype.card V + #A := by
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
      exact ⟨hr, fun l hl h => (link_spec hM hl).1 h⟩
    · rw [hg0, if_neg hr]
      refine ⟨by have := hA c0 hc0r.1; rw [hc0r.2] at this; tauto, fun l hl h => ?_⟩
      have := (link_spec hM hl).2.1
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
      if qxc T M b then e b else if qconn T M b then 2 * N + e b else N + e b := ⟨_, fun _ => rfl⟩
  have hremlt : ∀ b, rem b < 3 * N := by
    intro b; have := he b; rw [hrem]; split_ifs <;> omega
  obtain ⟨grp, hgrp⟩ : ∃ grp : V → V, ∀ b, grp b = qtop T M (T.par b) := ⟨_, fun _ => rfl⟩
  have hgrpG : ∀ b ∈ S, grp b ∈ qGs A M := fun b hb => by
    rw [hgrp]; exact qtop_mem hA hM (hparS b hb)
  have hkeyS : ∀ b ∈ S, T.key (grp b) < T.key b := by
    intro b hb
    have hbr := ((hS b).1 hb).2
    have h1 := T.key_lt b hbr
    rw [hgrp]
    by_cases h : ∃ l ∈ M, l.2 = T.par b
    · obtain ⟨l, hl, hl2⟩ := h
      rw [← hl2, qtop_snd hM hl]
      obtain ⟨a1, a2, a3⟩ := link_spec hM hl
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
    obtain ⟨a1, a2, a3⟩ := link_spec hM hl
    have hc := link_col hA hM hl
    have h2 : l.2 ∈ A := by have := ((hS _).1 hb).1; tauto
    refine ⟨l, hl, rfl, a3, ?_, hc.1.2 h2, h2⟩
    rw [hgrp, a3, qtop_fst hM hl]
  have hconn1 : ∀ b ∈ S, ∀ b' ∈ S, qconn T M b → qconn T M b' → grp b = grp b' → b = b' := by
    intro b hb b' hb' hc hc' hg
    obtain ⟨l, hl, rfl, -, h1, -⟩ := hconn b hb hc
    obtain ⟨l', hl', rfl, -, h1', -⟩ := hconn b' hb' hc'
    rw [h1, h1'] at hg
    rw [hM.inj1 l hl l' hl' hg]
  have hlinkc : ∀ l ∈ M, ∀ l' ∈ M, T.par l.2 = T.par l'.2 → l = l' := by
    intro l hl l' hl' h
    apply hM.inj1 l hl l' hl'
    rw [← (link_spec hM hl).2.2, ← (link_spec hM hl').2.2, h]
  have hxc : ∀ b, qxc T M b → qconn T M b := by
    rintro b ⟨l, hl, h, -⟩; exact ⟨l, hl, h⟩
  have hgrpmem : ∀ b ∈ S, ∀ l ∈ M, grp b = l.1 → T.par b = l.1 ∨ T.par b = l.2 := by
    intro b hb l hl hg
    rw [hgrp] at hg
    by_cases h : ∃ l' ∈ M, l'.2 = T.par b
    · obtain ⟨l', hl', h2⟩ := h
      rw [← h2, qtop_snd hM hl'] at hg
      rw [hM.inj1 l' hl' l hl hg] at h2
      exact Or.inr h2.symm
    · push Not at h; rw [qtop_of h] at hg; exact Or.inl hg
  -- in the exception group every other item hangs below the lower end
  have hX5 : ∀ c ∈ S, qxc T M c → ∀ b ∈ S, grp b = grp c → b ≠ c →
      ¬ qconn T M b ∧ qoff T M (T.par b) = 1 := by
    intro c hc hxcc b hb hg hbc
    obtain ⟨l, hl, hlc, hl1r, hl1p, hl2⟩ := hxcc
    obtain ⟨l', hl', hl'c, -, hgc, -⟩ := hconn c hc ⟨l, hl, hlc⟩
    have hll' : l = l' := hlinkc l hl l' hl' (hlc.trans hl'c.symm)
    subst hll'
    refine ⟨fun hcb => hbc (hconn1 b hb c hc hcb ⟨l, hl, hlc⟩ hg), ?_⟩
    rw [hgc] at hg
    rcases hgrpmem b hb l hl hg with h | h
    · exfalso
      rcases hM.allowed l hl with h1 | h1
      · obtain ⟨x, hx⟩ := card_eq_one.1 h1
        have hb' : b ∈ T.ch l.1 := hmemch.2 ⟨((hS b).1 hb).2, h⟩
        have hc' : c ∈ T.ch l.1 := hmemch.2 ⟨((hS c).1 hc).2, by rw [← hlc]; exact (link_spec hM hl).2.2⟩
        rw [hx, mem_singleton] at hb' hc'
        exact hbc (hb'.trans hc'.symm)
      · exact hl2 h1
    · rw [h, qoff_snd hM hl, if_pos (show qPx T l from Or.inr ⟨hl1r, hl1p⟩)]
  -- a nonconnector at offset one lies in the exception group
  have hX4 : ∀ b ∈ S, ¬ qconn T M b → qoff T M (T.par b) = 1 →
      ∃ c ∈ S, qxc T M c ∧ grp c = grp b := by
    intro b hb hnc ho
    have ho' := ho
    unfold qoff at ho'
    split_ifs at ho' with h
    obtain ⟨l, hl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
    · exfalso
      have hch : T.ch l.2 ≠ ∅ := fun h' => h2 (Or.inl h')
      rcases hM.allowed l hl with h3 | h3
      · obtain ⟨x, hx⟩ := card_eq_one.1 h3
        have hb' : b ∈ T.ch l.1 := hmemch.2 ⟨((hS b).1 hb).2, h1.symm⟩
        have hc' : T.par l.2 ∈ T.ch l.1 := hmemch.2 ⟨(link_spec hM hl).2.1, (link_spec hM hl).2.2⟩
        rw [hx, mem_singleton] at hb' hc'
        exact hnc ⟨l, hl, hc'.trans hb'.symm⟩
      · exact hch h3
    · have hch : T.ch l.2 ≠ ∅ := by
        intro h'
        have : b ∈ T.ch l.2 := hmemch.2 ⟨((hS b).1 hb).2, h1.symm⟩
        rw [h'] at this; exact absurd this (notMem_empty _)
      have hexc' : l.1 ≠ T.root ∧ T.par l.1 = T.root := by
        rcases h2 with h2 | h2
        · exact absurd h2 hch
        · exact h2
      have hcS : T.par l.2 ∈ S := by
        rw [hS]
        refine ⟨?_, (link_spec hM hl).2.1⟩
        have := (link_col hA hM hl).2
        have : l.2 ∈ A := by rw [h1]; exact hparS b hb
        tauto
      refine ⟨T.par l.2, hcS, ⟨l, hl, rfl, hexc'.1, hexc'.2, hch⟩, ?_⟩
      obtain ⟨l', hl', hl'c, -, hgc, -⟩ := hconn _ hcS ⟨l, hl, rfl⟩
      rw [hgc, hgrp, ← h1, qtop_snd hM hl, hlinkc l hl l' hl' hl'c.symm]
  obtain ⟨lo, hlo⟩ : ∃ lo : V → ℕ, ∀ b, lo b = if qconn T M b then 0 else qoff T M (T.par b) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : V → ℕ, ∀ b, w b = if qconn T M b then 2 else 1 := ⟨_, fun _ => rfl⟩
  obtain ⟨kids, hkids⟩ : ∃ kids : V → Finset V, ∀ b, kids b = (T.ch b).filter (· ∈ qGs A M) :=
    ⟨_, fun _ => rfl⟩
  have hmemkids : ∀ {b t}, t ∈ kids b ↔ t ≠ T.root ∧ T.par t = b ∧ t ∈ qGs A M := by
    intro b t; rw [hkids, mem_filter, hmemch]; tauto
  have hrem_xc : ∀ b, qxc T M b → rem b = e b := fun b h => by rw [hrem, if_pos h]
  have hrem_c : ∀ b, qconn T M b → ¬ qxc T M b → rem b = 2 * N + e b := fun b h h' => by
    rw [hrem, if_neg h', if_pos h]
  have hrem_n : ∀ b, ¬ qconn T M b → rem b = N + e b := fun b h => by
    rw [hrem, if_neg (fun h' => h (hxc b h')), if_neg h]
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
  have hxc_of : ∀ b ∈ S, qconn T M b → (∃ b' ∈ S, grp b = grp b' ∧ K b < K b') → qxc T M b := by
    rintro b hb hc ⟨b', hb', hg, hlt⟩
    by_contra hx
    have hr := hsameK b hb b' hb' hg hlt
    rw [hrem_c b hc hx] at hr
    by_cases hc' : qconn T M b'
    · have := hconn1 b hb b' hb' hc hc' hg; subst this; omega
    · rw [hrem_n b' hc'] at hr; have := he b'; omega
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
  obtain ⟨y, D, ny, hy, hymono, hD, hpp, hii, hpi, hny0, hcnt⟩ :=
    qgreedy S K (qGs A M) K (qσ M) (qoff T M) grp lo w kids g0 (if T.root ∈ A then 0 else 1)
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
      · rw [hgrp]; have := qoff_lt (T := T) hM (T.par b); omega)
    (by
      intro b hb b' hb' hg hlt
      have hr := hsameK b hb b' hb' hg hlt
      rw [hlo, hlo, hw]
      by_cases hc : qconn T M b
      · have hx := hxc_of b hb hc ⟨b', hb', hg, hlt⟩
        have hne : b' ≠ b := by rintro rfl; omega
        obtain ⟨h1, h2⟩ := hX5 b hb hx b' hb' hg.symm hne
        rw [if_pos hc, if_pos hc, if_neg h1, h2]
      · rw [if_neg hc, if_neg hc]
        have hle := qoff_le (T := T) (M := M) (T.par b)
        by_cases ho : qoff T M (T.par b) = 1
        · obtain ⟨c, hcS, hxc', hgc⟩ := hX4 b hb hc ho
          by_cases hbc : b' = c
          · subst hbc; exfalso
            rw [hrem_n b hc, hrem_xc b' hxc'] at hr; have := he b'; omega
          · obtain ⟨h1, h2⟩ := hX5 c hcS hxc' b' hb' (hg.symm.trans hgc.symm) hbc
            rw [if_neg h1, h2]; omega
        · split_ifs <;> omega)
    (by
      intro b hb b' hb' hw2 hg hlt b'' hb''
      have hc : qconn T M b := by by_contra hc; rw [hw, if_neg hc] at hw2; omega
      have hx := hxc_of b hb hc ⟨b', hb', hg, hlt⟩
      obtain ⟨l, hl, hlb, hl1r, hl1p, hl2⟩ := hx
      obtain ⟨l', hl', hl'b, -, hgb, hl'A, -⟩ := hconn b hb hc
      have := hlinkc l hl l' hl' (hlb.trans hl'b.symm); subst this
      have hg0b : grp b = g0 := hgb.trans (hexc l.1 hl'A hl1r hl1p).1
      rw [hKS b hb, hg0b, hKg0, hrem_xc b ⟨l, hl, hlb, hl1r, hl1p, hl2⟩, hKS b'' hb'']
      by_cases hg'' : grp b'' = g0
      · rw [hg'', hKg0]
        by_cases hbb : b'' = b
        · subst hbb; rw [hrem_xc b'' ⟨l, hl, hlb, hl1r, hl1p, hl2⟩]
        · have := hX5 b hb ⟨l, hl, hlb, hl1r, hl1p, hl2⟩ b'' hb'' (hg''.trans hg0b.symm) hbb
          rw [hrem_n b'' this.1]; have := he b; omega
      · have := hKGpos (grp b'') (hgrpG b'' hb'') hg''
        have := Nat.mul_le_mul_right (3 * N) (show 2 ≤ K (grp b'') + 1 by omega)
        have := he b
        omega)
    (by
      intro t ht
      have := qoff_lt (T := T) hM t
      rw [qtop_of (mem_qGs.1 ht).2] at this
      exact ⟨this, qoff_le t⟩)
    (fun t _ => by rw [hKg0]; omega)
    (by
      intro b hb
      by_cases htg : grp b = g0
      · exact Or.inl htg
      right
      have htG := hgrpG b hb
      have htr := hGr _ htG htg
      have htA := (mem_qGs.1 htG).1
      have hpA : T.par (grp b) ∉ A := by have := hA _ htr; tauto
      have hpr : T.par (grp b) ≠ T.root := fun h => htg (hexc _ htA htr h).1
      have hpS : T.par (grp b) ∈ S := (hS _).2 ⟨hpA, hpr⟩
      refine ⟨T.par (grp b), hpS, ?_, hmemkids.2 ⟨htr, rfl, htG⟩⟩
      have := (hdivG _ htG htg).1
      have := Nat.div_le_self (K (grp b)) (3 * N)
      have := hKlt b hb
      omega)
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
  have hoffg0 : T.root ∉ A → qoff T M g0 = 0 := by
    intro hr
    rw [hg0, if_neg hr]
    by_cases h : ∃ l ∈ M, l.1 = c0
    · obtain ⟨l, hl, rfl⟩ := h
      rw [qoff_fst hM hl, if_pos (show qPx T l from Or.inr hc0r)]
    · push Not at h
      apply qoff_none
      intro l hl
      refine ⟨h l hl, fun h2 => ?_⟩
      have := (link_spec hM hl).2.1
      rw [h2] at this
      exact this hc0r.2
  obtain ⟨pos, hpos⟩ : ∃ pos : V → ℕ, ∀ v, pos v = if v ∈ A then
      gx (qGs A M) K (qσ M) D (qtop T M v) + qoff T M v else if v = T.root then 0 else y v :=
    ⟨_, fun _ => rfl⟩
  have hcls : ∀ v, v ≠ T.root →
      (∃ b ∈ S, ∃ ee < w b, pos v + pos (T.par v) =
          gx (qGs A M) K (qσ M) D (grp b) + lo b + ee + y b ∧
        ((v = b ∧ ee = (if qconn T M b then qoff T M (T.par b) else 0)) ∨
          (∃ l ∈ M, l.2 = v ∧ T.par v = b ∧ ee = qoff T M v))) ∨
      (∃ b ∈ S, ∃ t ∈ kids b, pos v + pos (T.par v) =
          y b + gx (qGs A M) K (qσ M) D t + qoff T M t ∧ v = t) ∨
      (pos v + pos (T.par v) = 0 ∧ T.par v = T.root ∧ v ∈ A) := by
    intro v hvr
    by_cases hv : v ∈ A
    · by_cases hnt : ∃ l ∈ M, l.2 = v
      · obtain ⟨l, hl, rfl⟩ := hnt
        left
        have hcA : T.par l.2 ∉ A := by have := (link_col hA hM hl).2; tauto
        have hcS : T.par l.2 ∈ S := (hS _).2 ⟨hcA, (link_spec hM hl).2.1⟩
        refine ⟨T.par l.2, hcS, qoff T M l.2, ?_, ?_, Or.inr ⟨l, hl, rfl, rfl, rfl⟩⟩
        · rw [hw, if_pos ⟨l, hl, rfl⟩]; have := qoff_le (T := T) (M := M) l.2; omega
        · rw [hpos l.2, if_pos hv, hpos (T.par l.2), if_neg hcA, if_neg (link_spec hM hl).2.1,
            qtop_snd hM hl, hlo, if_pos ⟨l, hl, rfl⟩, hgrp, (link_spec hM hl).2.2,
            qtop_fst hM hl]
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
      refine ⟨v, hvS, if qconn T M v then qoff T M (T.par v) else 0, ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
      · rw [hw]; have := qoff_le (T := T) (M := M) (T.par v); split_ifs <;> omega
      · rw [hpos v, if_neg hv, if_neg hvr, hpos (T.par v), if_pos (hparS v hvS), hlo, hgrp]
        split_ifs <;> omega
  have hy1 : ∀ b ∈ S, T.root ∉ A → 1 ≤ y b := by
    intro b hb hr; have := (hy b hb).1; rw [if_neg hr] at this; exact this
  refine ⟨pos, ∑ t ∈ qGs A M, qσ M t + #D, ny, ?_, ?_, ?_, ?_, ?_⟩
  · intro v w hvw h
    by_cases hv : v ∈ A
    · have hw' : w ∈ A := hvw.1 hv
      rw [hpos, hpos, if_pos hv, if_pos hw'] at h
      have htv := qtop_mem hA hM hv
      have htw := qtop_mem hA hM hw'
      have hov := qoff_lt (T := T) hM v
      have how := qoff_lt (T := T) hM w
      rcases lt_trichotomy (K (qtop T M v)) (K (qtop T M w)) with hl | hl | hl
      · have := gx_lt (σ := qσ M) (D := D) htv hl; omega
      · exact qoff_inj hM (hKinjG htv htw hl) (by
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
        rcases lt_trichotomy (K v) (K w) with hl | hl | hl
        · have := hymono v hvS w hwS hl; omega
        · exact hKinjS hvS hwS hl
        · have := hymono w hwS v hvS hl; omega
  · intro v hv
    rw [hpos, if_pos hv]
    have := gx_top (κ := K) (σ := qσ M) (D := D) (qtop_mem hA hM hv)
    have := qoff_lt (T := T) hM v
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
        rw [if_pos ⟨l', hl', hpb'⟩, ← hpb', (link_spec hM hl').2.2, qoff_fst hM hl'] at hee1
        rw [qoff_snd hM hl'] at hee2
        split_ifs at hee1 hee2 <;> omega
      · exfalso
        rw [if_pos ⟨l, hl, hpb⟩, ← hpb, (link_spec hM hl).2.2, qoff_fst hM hl] at hee2
        rw [qoff_snd hM hl] at hee1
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
        filter_congr fun l hl => (link_col hA hM hl).1.symm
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

end Queue

/-! ## Lemma `direction` -/

namespace RTree

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RTree V)

/-- Descendants of `u`, including `u`. -/
noncomputable def desc (u : V) : Finset V := univ.filter fun v => ∃ n, T.par^[n] v = u

/-- Leaf children. -/
noncomputable def lf (u : V) : Finset V := (T.ch u).filter fun v => T.ch v = ∅

/-- Centres: children of height one. -/
noncomputable def ce (u : V) : Finset V := (T.ch u).filter fun v => T.ch v ≠ ∅ ∧ ¬ T.InG v

/-- Children of the centres. -/
noncomputable def gc (u : V) : Finset V := (T.ce u).biUnion T.ch

/-- Children in `G`. -/
noncomputable def gch' (u : V) : Finset V := (T.ch u).filter T.InG

/-- `u` has a grandchild without children (the set `P` of the paper). -/
abbrev InP (u : V) : Prop := ∃ x ∈ T.gch u, T.ch x = ∅

/-- Terminal vertices of `G`. -/
abbrev Term (u : V) : Prop := T.InG u ∧ T.gch' u = ∅

/-- The exception of the assignment rule (l.501–506): `u ∉ P`, one child in `G`, `t_u > 0`. -/
abbrev Exc (u : V) : Prop := ¬ T.InP u ∧ #(T.gch' u) = 1 ∧ 0 < #(T.lf u)

/-- The number `l` of terminal vertices assigned to `w` (l.501–507). -/
noncomputable def lAsg (w : V) : ℕ :=
  (if T.Exc w then 0 else #((T.gch' w).filter T.Term)) +
    #((T.gch' w).filter fun u => T.Exc u ∧ ∃ v ∈ T.gch' u, T.Term v)

/-- `w` gets the extra unit of Lemma `high` (l.517–522). -/
abbrev Hi (w : V) : Prop := ¬ T.InP w ∧ 2 ≤ #(T.gch' w) ∧ 0 < T.lAsg w

/-- Guaranteed savings at `w`, in quarter units: `max(0, 5l/4 - 5/2) + [high]`. -/
noncomputable def sv4 (w : V) : ℕ := (5 * T.lAsg w - 10) + if T.Hi w then 4 else 0

/-- The number `C_u` of Lemma `bush` at `u`. -/
noncomputable def cw (w : V) : ℕ := bC #(T.ce w) (nSingle T.par (T.ce w) (T.gc w))

end RTree

/-- `4 γ(h)`. -/
def gam4 (h : ℕ) : ℕ := if h = 0 then 5 else if h = 1 then 2 else 0

/-- `4 p(c, d) = 8 max(c, d) + 4 γ(|c - d|)`. -/
def pot4 (c d : ℕ) : ℕ := 8 * max c d + gam4 (c - d + (d - c))

/-- Slopes and accumulated charge after the bush with the first child (slopes interchange). -/
def jinit (x : ℕ × ℕ) : ℕ × ℕ × ℕ := (x.2, x.1, 0)

/-- An available join with a child of slopes `x`: charge `c + d`, new slopes. -/
def jstep (st : ℕ × ℕ × ℕ) (x : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (max st.1 x.2, max st.2.1 x.1, st.2.2 + st.1 + st.2.1)

/-- The last, plain join. -/
def jlast (st : ℕ × ℕ × ℕ) (x : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (max st.1 x.2, max (st.2.1 + 1) x.1, st.2.2 + st.1 + st.2.1)

/-- Final slopes and total charge `L` for children ordered `x1 :: mid ++ [xs]`. -/
def jrun (x1 : ℕ × ℕ) (mid : List (ℕ × ℕ)) (xs : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  jlast (mid.foldl jstep (jinit x1)) xs

theorem gam4_cases (h : ℕ) :
    (h = 0 ∧ gam4 h = 5) ∨ (h = 1 ∧ gam4 h = 2) ∨ (2 ≤ h ∧ gam4 h = 0) := by
  unfold gam4; split_ifs <;> omega

theorem pot4_le (c d r : ℕ) (hc : c ≤ r) (hd : d ≤ r + 1) :
    pot4 c d ≤ 8 * r + 10 ∧ (c < r → pot4 c d ≤ 8 * r + 8) ∧ (d ≤ r → pot4 c d ≤ 8 * r + 5) := by
  unfold pot4
  rcases gam4_cases (c - d + (d - c)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> omega

/-- Prefix invariant: slopes below the current rank `R`, and `4 (L + a + b) + W ≤ Π`. -/
theorem jinit_inv (x : ℕ × ℕ) :
    (jinit x).1 ≤ max x.1 x.2 ∧ (jinit x).2.1 ≤ max x.1 x.2 ∧
      4 * ((jinit x).2.2 + (jinit x).1 + (jinit x).2.1) +
          (gam4 (x.1 - x.2 + (x.2 - x.1)) + 4 * (2 * max x.1 x.2 - x.1 - x.2)) ≤ pot4 x.1 x.2 := by
  unfold jinit pot4; simp only; omega

theorem bonus5 (x : ℕ × ℕ) : 5 ≤ gam4 (x.1 - x.2 + (x.2 - x.1)) + 4 * (2 * max x.1 x.2 - x.1 - x.2) := by
  rcases gam4_cases (x.1 - x.2 + (x.2 - x.1)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> omega

theorem jstep_inv (st : ℕ × ℕ × ℕ) (x : ℕ × ℕ) (R W P : ℕ) (ha : st.1 ≤ R) (hb : st.2.1 ≤ R)
    (hR : R ≤ max x.1 x.2) (h : 4 * (st.2.2 + st.1 + st.2.1) + W ≤ P) :
    (jstep st x).1 ≤ max x.1 x.2 ∧ (jstep st x).2.1 ≤ max x.1 x.2 ∧
      4 * ((jstep st x).2.2 + (jstep st x).1 + (jstep st x).2.1) +
          (W + gam4 (x.1 - x.2 + (x.2 - x.1)) +
            4 * (2 * max x.1 x.2 - (jstep st x).1 - (jstep st x).2.1)) ≤ P + pot4 x.1 x.2 := by
  obtain ⟨a, b, L⟩ := st
  unfold jstep pot4; simp only at *; omega

theorem jfold_inv (l : List (ℕ × ℕ)) :
    ∀ (st : ℕ × ℕ × ℕ) (R W P : ℕ), st.1 ≤ R → st.2.1 ≤ R →
      4 * (st.2.2 + st.1 + st.2.1) + W ≤ P → (∀ y ∈ l, R ≤ max y.1 y.2) →
      l.Pairwise (fun x y => max x.1 x.2 ≤ max y.1 y.2) →
      ∃ R', (R' = R ∨ ∃ y ∈ l, max y.1 y.2 = R') ∧ (l.foldl jstep st).1 ≤ R' ∧
        (l.foldl jstep st).2.1 ≤ R' ∧
        4 * ((l.foldl jstep st).2.2 + (l.foldl jstep st).1 + (l.foldl jstep st).2.1) +
            (W + (l.map fun p => gam4 (p.1 - p.2 + (p.2 - p.1))).sum) ≤
          P + (l.map fun p => pot4 p.1 p.2).sum := by
  induction l with
  | nil => intro st R W P ha hb h _ _; exact ⟨R, Or.inl rfl, ha, hb, by simpa using h⟩
  | cons x l ih =>
    intro st R W P ha hb h hR hs
    rw [List.pairwise_cons] at hs
    obtain ⟨h1, h2, h3⟩ := jstep_inv st x R W P ha hb (hR x (by simp)) h
    obtain ⟨R', hR', h4, h5, h6⟩ := ih (jstep st x) (max x.1 x.2)
      (W + gam4 (x.1 - x.2 + (x.2 - x.1))) (P + pot4 x.1 x.2) h1 h2
      (le_trans (by omega) h3) hs.1 hs.2
    refine ⟨R', ?_, h4, h5, ?_⟩
    · rcases hR' with rfl | ⟨y, hy, rfl⟩
      · exact Or.inr ⟨x, by simp, rfl⟩
      · exact Or.inr ⟨y, by simp [hy], rfl⟩
    · simp only [List.foldl_cons, List.map_cons, List.sum_cons] at *; omega

theorem jfold_snd_le (l : List (ℕ × ℕ)) (B : ℕ) :
    ∀ st : ℕ × ℕ × ℕ, st.2.1 ≤ B → (∀ y ∈ l, y.1 ≤ B) → (l.foldl jstep st).2.1 ≤ B := by
  induction l with
  | nil => intro st h _; simpa using h
  | cons x l ih =>
    intro st h hl
    exact ih _ (by unfold jstep; simp only; have := hl x (by simp); omega)
      (fun y hy => hl y (by simp [hy]))

theorem caseI (x1 xs : ℕ × ℕ) (mid : List (ℕ × ℕ))
    (hs : (x1 :: (mid ++ [xs])).Pairwise (fun x y => max x.1 x.2 ≤ max y.1 y.2)) :
    4 * (jrun x1 mid xs).2.2 + pot4 (jrun x1 mid xs).1 (jrun x1 mid xs).2.1 +
        ((x1 :: (mid ++ [xs])).map fun p => gam4 (p.1 - p.2 + (p.2 - p.1))).sum ≤
      ((x1 :: (mid ++ [xs])).map fun p => pot4 p.1 p.2).sum + 10 := by
  rw [List.pairwise_cons, List.pairwise_append] at hs
  obtain ⟨hx1, hmid, -, hmx⟩ := hs
  obtain ⟨i1, i2, i3⟩ := jinit_inv x1
  obtain ⟨R', hR', h4, h5, h6⟩ := jfold_inv mid (jinit x1) (max x1.1 x1.2)
    (gam4 (x1.1 - x1.2 + (x1.2 - x1.1))) (pot4 x1.1 x1.2) i1 i2 (le_trans (by omega) i3)
    (fun y hy => hx1 y (by simp [hy])) hmid
  have hR : R' ≤ max xs.1 xs.2 := by
    rcases hR' with rfl | ⟨y, hy, rfl⟩
    · exact hx1 xs (by simp)
    · exact hmx y hy xs (by simp)
  unfold jrun jlast
  have hp := pot4_le (max (mid.foldl jstep (jinit x1)).1 xs.2)
    (max ((mid.foldl jstep (jinit x1)).2.1 + 1) xs.1) (max xs.1 xs.2) (by omega) (by omega)
  simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append, List.map_nil,
    List.sum_nil] at *
  have hxs : pot4 xs.1 xs.2 = 8 * max xs.1 xs.2 + gam4 (xs.1 - xs.2 + (xs.2 - xs.1)) := rfl
  omega

theorem caseII (x1 xs : ℕ × ℕ) (mid : List (ℕ × ℕ))
    (hs : (x1 :: (mid ++ [xs])).Pairwise (fun x y => max x.1 x.2 ≤ max y.1 y.2))
    (hc : ∀ y ∈ x1 :: mid, y.1 < max xs.1 xs.2) :
    4 * (jrun x1 mid xs).2.2 + pot4 (jrun x1 mid xs).1 (jrun x1 mid xs).2.1 ≤
      ((x1 :: (mid ++ [xs])).map fun p => pot4 p.1 p.2).sum := by
  rw [List.pairwise_cons, List.pairwise_append] at hs
  obtain ⟨hx1, hmid, -, hmx⟩ := hs
  obtain ⟨i1, i2, i3⟩ := jinit_inv x1
  have hb5 := bonus5 x1
  obtain ⟨R', hR', h4, h5, h6⟩ := jfold_inv mid (jinit x1) _ _ _ i1 i2 i3
    (fun y hy => hx1 y (by simp [hy])) hmid
  have hR : R' ≤ max xs.1 xs.2 := by
    rcases hR' with rfl | ⟨y, hy, rfl⟩
    · exact hx1 xs (by simp)
    · exact hmx y hy xs (by simp)
  have hb := jfold_snd_le mid (max xs.1 xs.2 - 1) (jinit x1)
    (by have := hc x1 (by simp); show x1.1 ≤ _; omega)
    (fun y hy => by have := hc y (by simp [hy]); omega)
  have hc1 := hc x1 (by simp)
  unfold jrun jlast
  have hp := pot4_le (max (mid.foldl jstep (jinit x1)).1 xs.2)
    (max ((mid.foldl jstep (jinit x1)).2.1 + 1) xs.1) (max xs.1 xs.2) (by omega) (by omega)
  simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append, List.map_nil,
    List.sum_nil] at *
  have hp3 := hp.2.2 (by omega)
  have hxs : pot4 xs.1 xs.2 = 8 * max xs.1 xs.2 + gam4 (xs.1 - xs.2 + (xs.2 - xs.1)) := rfl
  omega

/-- Invariant for the order by rank, then `d` (case of two children with `c = r`). -/
def BInv (R : ℕ) (st : ℕ × ℕ × ℕ) (e : ℕ × ℕ) (P m : ℕ) : Prop :=
  st.1 ≤ max e.1 e.2 ∧ st.2.1 ≤ max e.1 e.2 ∧ max e.1 e.2 ≤ R ∧
    ∃ D, 4 * (st.2.2 + st.1 + st.2.1) + D ≤ P ∧ 5 ≤ D ∧ (2 ≤ m → 10 ≤ D) ∧
      (1 ≤ m → st.2.1 = R) ∧
      (1 ≤ m → st.1 < R → 8 ≤ D ∨ (6 ≤ D ∧ e.2 + 1 = R ∧ max e.1 e.2 = R)) ∧
      (st.1 = R → e.2 = R)

theorem binit (R : ℕ) (x : ℕ × ℕ) (hx : max x.1 x.2 ≤ R) :
    BInv R (jinit x) x (pot4 x.1 x.2) (if x.1 = R then 1 else 0) := by
  unfold BInv jinit pot4
  simp only
  refine ⟨by omega, by omega, hx, gam4 (x.1 - x.2 + (x.2 - x.1)) + 4 * (2 * max x.1 x.2 - x.1 - x.2),
    ?_⟩
  rcases gam4_cases (x.1 - x.2 + (x.2 - x.1)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;>
    split_ifs <;> omega

theorem bstep (R : ℕ) (st : ℕ × ℕ × ℕ) (e x : ℕ × ℕ) (P m : ℕ) (h : BInv R st e P m)
    (hex : max e.1 e.2 < max x.1 x.2 ∨ (max e.1 e.2 = max x.1 x.2 ∧ e.2 ≤ x.2))
    (hx : max x.1 x.2 ≤ R) :
    BInv R (jstep st x) x (P + pot4 x.1 x.2) (m + if x.1 = R then 1 else 0) := by
  obtain ⟨a, b, L⟩ := st
  obtain ⟨e1, e2⟩ := e
  obtain ⟨c, d⟩ := x
  obtain ⟨h1, h2, h3, D, h4, h5, h6, h7, h8, h9⟩ := h
  simp only [BInv, jstep, pot4] at *
  have hg : c = d → gam4 (c - d + (d - c)) = 5 := fun h => by subst h; simp [gam4]
  generalize gam4 (c - d + (d - c)) = g at hg ⊢
  have hr1 : c ≤ max c d := le_max_left _ _
  have hr2 : d ≤ max c d := le_max_right _ _
  have hre : max e1 e2 ≤ max c d := by omega
  have hre2 : e2 ≤ max e1 e2 := le_max_right _ _
  have ha' : max a d ≤ max c d := max_le (by omega) hr2
  have hb' : max b c ≤ max c d := max_le (by omega) hr1
  generalize max c d = r at *
  refine ⟨ha', hb', hx, D + g + 4 * (2 * r - max a d - max b c), by omega, by omega, ?_, ?_, ?_, ?_⟩
  · by_cases hcR : c = R
    · rw [if_pos hcR]; intro hm
      rcases Nat.lt_or_ge m 2 with hm2 | hm2
      · have hm1 : 1 ≤ m := by omega
        by_cases hdR : d = R
        · have := hg (by omega); omega
        · have hdR' : d < R := by omega
          have haR : a < R := by
            by_contra hcon
            have := h9 (by omega)
            omega
          rcases h8 hm1 haR with h | h <;> omega
      · have := h6 hm2; omega
    · rw [if_neg hcR]; intro hm; have := h6 hm; omega
  · intro hm
    by_cases hcR : c = R
    · omega
    · rw [if_neg hcR] at hm; have := h7 hm; omega
  · intro hm hlt
    by_cases hm1 : 1 ≤ m
    · rcases h8 hm1 (by omega) with h | h
      · left; omega
      · right; omega
    · have hcR : c = R := by by_contra hc; rw [if_neg hc] at hm; omega
      left; omega
  · intro hmax
    by_cases haR : a = R
    · have := h9 haR; omega
    · omega

theorem bfold (R : ℕ) (l : List (ℕ × ℕ)) :
    ∀ (st : ℕ × ℕ × ℕ) (e : ℕ × ℕ) (P m : ℕ), BInv R st e P m →
      (∀ y ∈ l, max e.1 e.2 < max y.1 y.2 ∨ (max e.1 e.2 = max y.1 y.2 ∧ e.2 ≤ y.2)) →
      l.Pairwise (fun x y => max x.1 x.2 < max y.1 y.2 ∨ (max x.1 x.2 = max y.1 y.2 ∧ x.2 ≤ y.2)) →
      (∀ y ∈ l, max y.1 y.2 ≤ R) →
      ∃ e', (e' = e ∨ e' ∈ l) ∧ BInv R (l.foldl jstep st) e'
        (P + (l.map fun p => pot4 p.1 p.2).sum) (m + (l.filter fun p => p.1 = R).length) := by
  induction l with
  | nil => intro st e P m h _ _ _; exact ⟨e, Or.inl rfl, by simpa using h⟩
  | cons x l ih =>
    intro st e P m h he hs hR
    rw [List.pairwise_cons] at hs
    have h' := bstep R st e x P m h (he x (by simp)) (hR x (by simp))
    obtain ⟨e', he', h''⟩ := ih _ x _ _ h' hs.1 hs.2 (fun y hy => hR y (by simp [hy]))
    refine ⟨e', ?_, ?_⟩
    · rcases he' with rfl | h
      · exact Or.inr (by simp)
      · exact Or.inr (by simp [h])
    · have e1 : P + ((x :: l).map fun p => pot4 p.1 p.2).sum =
          P + pot4 x.1 x.2 + (l.map fun p => pot4 p.1 p.2).sum := by
        simp only [List.map_cons, List.sum_cons]; omega
      have e2 : m + ((x :: l).filter fun p => p.1 = R).length =
          m + (if x.1 = R then 1 else 0) + (l.filter fun p => p.1 = R).length := by
        by_cases hx : x.1 = R <;> simp [hx]; omega
      rw [List.foldl_cons, e1, e2]; exact h''

theorem bfinal (R : ℕ) (st : ℕ × ℕ × ℕ) (e xs : ℕ × ℕ) (P m : ℕ) (h : BInv R st e P m)
    (hex : max e.1 e.2 < max xs.1 xs.2 ∨ (max e.1 e.2 = max xs.1 xs.2 ∧ e.2 ≤ xs.2))
    (hR : max xs.1 xs.2 = R) (hm : 2 ≤ m + if xs.1 = R then 1 else 0) :
    4 * (jlast st xs).2.2 + pot4 (jlast st xs).1 (jlast st xs).2.1 ≤ P + pot4 xs.1 xs.2 := by
  obtain ⟨a, b, L⟩ := st
  obtain ⟨h1, h2, h3, D, h4, h5, h6, h7, h8, h9⟩ := h
  simp only [jlast] at *
  have hp := pot4_le (max a xs.2) (max (b + 1) xs.1) R (by omega) (by omega)
  have hxs : pot4 xs.1 xs.2 = 8 * max xs.1 xs.2 + gam4 (xs.1 - xs.2 + (xs.2 - xs.1)) := rfl
  rcases gam4_cases (xs.1 - xs.2 + (xs.2 - xs.1)) with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
    rw [g2] at hxs <;> split_ifs at hm <;> omega

theorem caseB (x1 xs : ℕ × ℕ) (mid : List (ℕ × ℕ))
    (hs : (x1 :: (mid ++ [xs])).Pairwise
      (fun x y => max x.1 x.2 < max y.1 y.2 ∨ (max x.1 x.2 = max y.1 y.2 ∧ x.2 ≤ y.2)))
    (hm : 2 ≤ ((x1 :: (mid ++ [xs])).filter fun p => p.1 = max xs.1 xs.2).length) :
    4 * (jrun x1 mid xs).2.2 + pot4 (jrun x1 mid xs).1 (jrun x1 mid xs).2.1 ≤
      ((x1 :: (mid ++ [xs])).map fun p => pot4 p.1 p.2).sum := by
  rw [List.pairwise_cons, List.pairwise_append] at hs
  obtain ⟨hx1, hmid, -, hmx⟩ := hs
  have hle : ∀ y ∈ mid, max y.1 y.2 ≤ max xs.1 xs.2 := fun y hy => by
    rcases hmx y hy xs (by simp) with h | h <;> omega
  have hx1R : max x1.1 x1.2 ≤ max xs.1 xs.2 := by
    rcases hx1 xs (by simp) with h | h <;> omega
  obtain ⟨e', he', h'⟩ := bfold (max xs.1 xs.2) mid _ x1 _ _ (binit _ x1 hx1R)
    (fun y hy => hx1 y (by simp [hy])) hmid hle
  have hex : max e'.1 e'.2 < max xs.1 xs.2 ∨ (max e'.1 e'.2 = max xs.1 xs.2 ∧ e'.2 ≤ xs.2) := by
    rcases he' with rfl | h
    · exact hx1 xs (by simp)
    · exact hmx e' h xs (by simp)
  have hcnt : ((x1 :: (mid ++ [xs])).filter fun p => p.1 = max xs.1 xs.2).length =
      (if x1.1 = max xs.1 xs.2 then 1 else 0) +
        (mid.filter fun p => p.1 = max xs.1 xs.2).length +
        (if xs.1 = max xs.1 xs.2 then 1 else 0) := by
    rw [List.filter_cons, List.filter_append, List.filter_cons, List.filter_nil]
    split_ifs <;> simp only [List.length_cons, List.length_append, List.length_nil,
      decide_eq_true_eq] at * <;> omega
  have := bfinal _ _ e' xs _ _ h' hex rfl (by omega)
  unfold jrun
  simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append, List.map_nil,
    List.sum_nil] at *
  omega

theorem gsum_ge (q : List (ℕ × ℕ)) :
    5 * (q.filter fun p => p = (1, 1)).length ≤
      (q.map fun p => gam4 (p.1 - p.2 + (p.2 - p.1))).sum := by
  induction q with
  | nil => simp
  | cons x q ih =>
    by_cases hx : x = (1, 1)
    · subst hx
      rw [List.filter_cons_of_pos (by simp), List.length_cons, List.map_cons, List.sum_cons]
      show 5 * (_ + 1) ≤ 5 + _
      omega
    · rw [List.filter_cons_of_neg (by simpa using hx), List.map_cons, List.sum_cons]
      omega

theorem sorted_first {α : Type*} (r : α → α → Prop) [DecidableRel r]
    (htr : ∀ a b c, r a b → r b c → r a c) (hto : ∀ a b, r a b ∨ r b a) (cl : List α)
    (v0 : Option α) (hv : ∀ v ∈ v0, v ∈ cl ∧ ∀ y ∈ cl, r v y) :
    ∃ o : List α, o.Perm cl ∧ o.Pairwise r ∧ ∀ v ∈ v0, o.head? = some v := by
  classical
  have hs : ∀ l : List α, (l.mergeSort fun a b => decide (r a b)).Pairwise r := fun l =>
    (List.pairwise_mergeSort (le := fun a b => decide (r a b))
      (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; exact htr a b c h1 h2)
      (by intro a b; simpa using hto a b) l).imp (by intro a b h; simpa using h)
  cases v0 with
  | none => exact ⟨_, List.mergeSort_perm _ _, hs cl, by simp⟩
  | some v =>
    obtain ⟨hv1, hv2⟩ := hv v rfl
    refine ⟨v :: (cl.erase v).mergeSort (fun a b => decide (r a b)), ?_, ?_, ?_⟩
    · exact ((List.mergeSort_perm _ _).cons v).trans (List.perm_cons_erase hv1).symm
    · rw [List.pairwise_cons]
      exact ⟨fun y hy => hv2 y (List.mem_of_mem_erase (List.mem_mergeSort.1 hy)), hs _⟩
    · intro w hw; simp only [Option.mem_def, Option.some.injEq] at hw; simp [hw]

theorem split_last {α : Type*} (o : List α) (h : 2 ≤ o.length) :
    ∃ x1 mid xs, o = x1 :: (mid ++ [xs]) := by
  match o, h with
  | x1 :: y :: t, _ =>
    exact ⟨x1, (y :: t).dropLast, (y :: t).getLast (by simp),
      by rw [List.dropLast_append_getLast]⟩

theorem pot_finish {α : Type*} (cl o : List α) (f : α → ℕ × ℕ) (hp : o.Perm cl) (x1 xs : α)
    (mid : List α) (ho : o = x1 :: (mid ++ [xs])) (N : ℕ)
    (h : N + (5 * ((f x1 :: (mid.map f ++ [f xs])).filter fun p => p = (1, 1)).length - 10) ≤
      ((f x1 :: (mid.map f ++ [f xs])).map fun p => pot4 p.1 p.2).sum) :
    N + (5 * (cl.filter fun x => f x = (1, 1)).length - 10) ≤
      (cl.map fun x => pot4 (f x).1 (f x).2).sum := by
  have hQ : f x1 :: (mid.map f ++ [f xs]) = o.map f := by simp [ho]
  rw [hQ, List.filter_map, List.length_map, List.map_map] at h
  rw [← (hp.filter _).length_eq, ← (hp.map _).sum_eq]
  exact h

theorem pw_last {β : Type*} {r : β → β → Prop} {A : List β} {z : β} (h : (A ++ [z]).Pairwise r) :
    ∀ p ∈ A, r p z := fun p hp => (List.pairwise_append.1 h).2.2 p hp z (by simp)

/-- The potential inequality of Lemma `direction` (l.460–498), with the slack
`max(0, 5l/4 - 5/2)` for `l` children of slopes `(1,1)` (l.511–515), and a prescribed child of
slopes `(1,1)` put first (l.519–521). All in quarter units. -/
theorem potential {α : Type*} (cl : List α) (hlen : 2 ≤ cl.length) (f : α → ℕ × ℕ)
    (hpos : ∀ x ∈ cl, 1 ≤ (f x).1 ∧ 1 ≤ (f x).2) (v0 : Option α)
    (hv0 : ∀ v ∈ v0, v ∈ cl ∧ f v = (1, 1)) :
    ∃ x1 mid xs, (x1 :: (mid ++ [xs])).Perm cl ∧ (∀ v ∈ v0, x1 = v) ∧
      4 * (jrun (f x1) (mid.map f) (f xs)).2.2 +
        pot4 (jrun (f x1) (mid.map f) (f xs)).1 (jrun (f x1) (mid.map f) (f xs)).2.1 +
        (5 * (cl.filter fun x => f x = (1, 1)).length - 10) ≤
      (cl.map fun x => pot4 (f x).1 (f x).2).sum := by
  classical
  have hvC : ∀ v ∈ v0, v ∈ cl ∧ ∀ y ∈ cl, (fun x y => max (f x).1 (f x).2 < max (f y).1 (f y).2 ∨
      (max (f x).1 (f x).2 = max (f y).1 (f y).2 ∧ (f x).1 ≤ (f y).1)) v y := by
    intro v hv
    refine ⟨(hv0 v hv).1, fun y hy => ?_⟩
    have := hpos y hy
    simp only [(hv0 v hv).2]; omega
  obtain ⟨o1, hp1, hs1, hh1⟩ := sorted_first _ (by intro a b c; omega) (by intro a b; omega)
    cl v0 hvC
  obtain ⟨x1, mid, xs, rfl⟩ := split_last o1 (hp1.length_eq ▸ hlen)
  have hx1 : ∀ v ∈ v0, x1 = v := fun v hv => by simpa using hh1 v hv
  have hQ1 : (f x1 :: (mid.map f ++ [f xs])).Pairwise (fun p q => max p.1 p.2 < max q.1 q.2 ∨
      (max p.1 p.2 = max q.1 q.2 ∧ p.1 ≤ q.1)) := by
    rw [show f x1 :: (mid.map f ++ [f xs]) = (x1 :: (mid ++ [xs])).map f by simp,
      List.pairwise_map]
    exact hs1
  have hl := gsum_ge (f x1 :: (mid.map f ++ [f xs]))
  by_cases hl2 : 2 ≤ ((f x1 :: (mid.map f ++ [f xs])).filter fun p => p = (1, 1)).length
  · refine ⟨x1, mid, xs, hp1, hx1, pot_finish cl _ f hp1 x1 xs mid rfl _ ?_⟩
    have := caseI (f x1) (f xs) (mid.map f) (hQ1.imp (fun h => by omega))
    omega
  by_cases hA : ∀ y ∈ f x1 :: mid.map f, y.1 < max (f xs).1 (f xs).2
  · refine ⟨x1, mid, xs, hp1, hx1, pot_finish cl _ f hp1 x1 xs mid rfl _ ?_⟩
    have := caseII (f x1) (f xs) (mid.map f) (hQ1.imp (fun h => by omega)) hA
    omega
  simp only [not_forall, not_lt] at hA
  obtain ⟨y, hy, hyR⟩ := hA
  rw [← List.cons_append] at hQ1
  have hyxs := pw_last hQ1 y hy
  have hy1 : y.1 ≤ max y.1 y.2 := le_max_left _ _
  have hxs1 : (f xs).1 = max (f xs).1 (f xs).2 := by omega
  have hyx : y.1 = max (f xs).1 (f xs).2 := by omega
  have hcnt1 : 2 ≤ ((f x1 :: (mid.map f ++ [f xs])).filter
      fun p => p.1 = max (f xs).1 (f xs).2).length := by
    rw [← List.cons_append, List.filter_append, List.length_append]
    have h1 : 0 < ((f x1 :: mid.map f).filter fun p => p.1 = max (f xs).1 (f xs).2).length :=
      List.length_pos_of_mem (List.mem_filter.2 ⟨hy, by simp [hyx]⟩)
    have h2 : ([f xs].filter fun p => p.1 = max (f xs).1 (f xs).2).length = 1 := by
      rw [List.filter_singleton, ← hxs1]; simp
    omega
  have hvD : ∀ v ∈ v0, v ∈ cl ∧ ∀ y ∈ cl, (fun x y => max (f x).1 (f x).2 < max (f y).1 (f y).2 ∨
      (max (f x).1 (f x).2 = max (f y).1 (f y).2 ∧ (f x).2 ≤ (f y).2)) v y := by
    intro v hv
    refine ⟨(hv0 v hv).1, fun y hy => ?_⟩
    have := hpos y hy
    simp only [(hv0 v hv).2]; omega
  obtain ⟨o2, hp2, hs2, hh2⟩ := sorted_first _ (by intro a b c; omega) (by intro a b; omega)
    cl v0 hvD
  obtain ⟨x2, mid2, xs2, rfl⟩ := split_last o2 (hp2.length_eq ▸ hlen)
  have hx2 : ∀ v ∈ v0, x2 = v := fun v hv => by simpa using hh2 v hv
  have hQ2 : (f x2 :: (mid2.map f ++ [f xs2])).Pairwise (fun p q => max p.1 p.2 < max q.1 q.2 ∨
      (max p.1 p.2 = max q.1 q.2 ∧ p.2 ≤ q.2)) := by
    rw [show f x2 :: (mid2.map f ++ [f xs2]) = (x2 :: (mid2 ++ [xs2])).map f by simp,
      List.pairwise_map]
    exact hs2
  have hperm : (f x2 :: (mid2.map f ++ [f xs2])).Perm (f x1 :: (mid.map f ++ [f xs])) := by
    have := (hp2.trans hp1.symm).map f
    simpa using this
  have hle1 : ∀ p ∈ f x1 :: (mid.map f ++ [f xs]), max p.1 p.2 ≤ max (f xs).1 (f xs).2 := by
    intro p hp
    rw [← List.cons_append, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · have := pw_last hQ1 p hp; omega
    · exact le_rfl
  have hle2 : ∀ p ∈ f x2 :: (mid2.map f ++ [f xs2]), max p.1 p.2 ≤ max (f xs2).1 (f xs2).2 := by
    intro p hp
    rw [← List.cons_append, List.mem_append, List.mem_singleton] at hp
    rw [← List.cons_append] at hQ2
    rcases hp with hp | rfl
    · have := pw_last hQ2 p hp; omega
    · exact le_rfl
  have hRR : max (f xs2).1 (f xs2).2 = max (f xs).1 (f xs).2 := by
    have a1 := hle1 (f xs2) (hperm.mem_iff.1 (by simp))
    have a2 := hle2 (f xs) (hperm.mem_iff.2 (by simp))
    omega
  have hcnt2 : 2 ≤ ((f x2 :: (mid2.map f ++ [f xs2])).filter
      fun p => p.1 = max (f xs2).1 (f xs2).2).length := by
    rw [hRR, (hperm.filter _).length_eq]; exact hcnt1
  have hl2' : ¬ 2 ≤ ((f x2 :: (mid2.map f ++ [f xs2])).filter fun p => p = (1, 1)).length := by
    rw [(hperm.filter _).length_eq]; exact hl2
  refine ⟨x2, mid2, xs2, hp2, hx2, pot_finish cl _ f hp2 x2 xs2 mid2 rfl _ ?_⟩
  have := caseB (f x2) (f xs2) (mid2.map f) hQ2 hcnt2
  omega


section Direction

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace RTree

variable (T : RTree V)

omit [Fintype V] in
theorem key_iter_le (x : V) : ∀ k, T.key (T.par^[k] x) ≤ T.key x
  | 0 => le_rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    have := key_iter_le x k
    by_cases h : T.par^[k] x = T.root
    · rw [h, T.par_root]; rw [h] at this; exact this
    · exact (T.key_lt _ h).le.trans this

variable {T}

theorem mem_ch {u v : V} : v ∈ T.ch u ↔ v ≠ T.root ∧ T.par v = u := by simp [ch]

omit [DecidableEq V] in
theorem mem_desc {u v : V} : v ∈ T.desc u ↔ ∃ n, T.par^[n] v = u := by simp [desc]

omit [DecidableEq V] in
theorem self_mem_desc (u : V) : u ∈ T.desc u := mem_desc.2 ⟨0, rfl⟩

theorem not_anc_of_ch {u x : V} (hx : x ∈ T.ch u) (n : ℕ) : T.par^[n] u ≠ x := by
  intro h
  have h1 := T.key_iter_le u n
  have h2 := T.key_lt x (mem_ch.1 hx).1
  rw [h] at h1; rw [(mem_ch.1 hx).2] at h2
  omega

theorem desc_ch_sub {u x : V} (hx : x ∈ T.ch u) : T.desc x ⊆ T.desc u := by
  intro v hv
  obtain ⟨n, hn⟩ := mem_desc.1 hv
  exact mem_desc.2 ⟨n + 1, by rw [Function.iterate_succ_apply', hn, (mem_ch.1 hx).2]⟩

theorem not_mem_desc_ch {u x : V} (hx : x ∈ T.ch u) : u ∉ T.desc x := fun h => by
  obtain ⟨n, hn⟩ := mem_desc.1 h
  exact not_anc_of_ch hx n hn

theorem card_desc_ch_lt {u x : V} (hx : x ∈ T.ch u) : #(T.desc x) < #(T.desc u) :=
  card_lt_card ((desc_ch_sub hx).ssubset_of_not_subset fun h =>
    not_mem_desc_ch hx (h (self_mem_desc u)))

theorem anc_eq {u x y w : V} (hx : x ∈ T.ch u) (hy : y ∈ T.ch u) {a b : ℕ}
    (ha : T.par^[a] w = x) (hb : T.par^[b] w = y) (hab : a ≤ b) : x = y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [add_comm, Function.iterate_add_apply, ha] at hb
  cases k with
  | zero => exact hb
  | succ k =>
    rw [Function.iterate_succ_apply, (mem_ch.1 hx).2] at hb
    exact absurd hb (not_anc_of_ch hy k)

theorem desc_unique {u x y w : V} (hx : x ∈ T.ch u) (hy : y ∈ T.ch u) (hwx : w ∈ T.desc x)
    (hwy : w ∈ T.desc y) : x = y := by
  obtain ⟨a, ha⟩ := mem_desc.1 hwx
  obtain ⟨b, hb⟩ := mem_desc.1 hwy
  rcases le_total a b with h | h
  · exact anc_eq hx hy ha hb h
  · exact (anc_eq hy hx hb ha h).symm

theorem disj_desc {u x y : V} (hx : x ∈ T.ch u) (hy : y ∈ T.ch u) (hxy : x ≠ y) :
    Disjoint (T.desc x) (T.desc y) :=
  disjoint_left.2 fun _ h1 h2 => hxy (desc_unique hx hy h1 h2)

theorem mem_desc_iff {u v : V} : v ∈ T.desc u ↔ v = u ∨ ∃ x ∈ T.ch u, v ∈ T.desc x := by
  constructor
  · intro hv
    obtain ⟨n, hn⟩ := mem_desc.1 hv
    induction n generalizing v with
    | zero => exact Or.inl hn
    | succ n ih =>
      rw [Function.iterate_succ_apply] at hn
      rcases ih (mem_desc.2 ⟨n, hn⟩) hn with h | ⟨x, hx, hpx⟩
      · by_cases hv : v = T.root
        · left
          have := T.par_root
          rw [← hv] at this
          rw [← h, this]
        · exact Or.inr ⟨v, mem_ch.2 ⟨hv, h⟩, self_mem_desc v⟩
      · refine Or.inr ⟨x, hx, ?_⟩
        obtain ⟨m, hm⟩ := mem_desc.1 hpx
        exact mem_desc.2 ⟨m + 1, by rw [Function.iterate_succ_apply, hm]⟩
  · rintro (rfl | ⟨x, hx, hv⟩)
    · exact self_mem_desc v
    · exact desc_ch_sub hx hv

omit [DecidableEq V] in
theorem root_of_mem_desc {u : V} (h : T.root ∈ T.desc u) : u = T.root := by
  obtain ⟨n, hn⟩ := mem_desc.1 h
  rw [← hn]
  clear hn
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, T.par_root]

omit [Fintype V] [DecidableEq V] in
theorem par_ne_self {v : V} (hv : v ≠ T.root) : T.par v ≠ v := fun h => by
  have := T.key_lt v hv
  rw [h] at this
  exact lt_irrefl _ this

theorem not_inG_of_ch_empty {v : V} (h : T.ch v = ∅) : ¬ T.InG v := by
  simp [InG, gch, h]

theorem ch_ne_of_inG {v : V} (h : T.InG v) : T.ch v ≠ ∅ := fun h' =>
  not_inG_of_ch_empty h' h

theorem desc_leaf {x : V} (h : T.ch x = ∅) : T.desc x = {x} := by
  ext v
  rw [mem_desc_iff, h, mem_singleton]
  simp

theorem ch_empty_of_ch_ce {c y : V} (hc : ¬ T.InG c) (hy : y ∈ T.ch c) : T.ch y = ∅ := by
  by_contra h
  obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.2 h
  exact hc ⟨z, mem_biUnion.2 ⟨y, hy, hz⟩⟩

theorem desc_centre {x : V} (h : ¬ T.InG x) : T.desc x = insert x (T.ch x) := by
  ext v
  rw [mem_desc_iff, mem_insert]
  refine or_congr_right ⟨fun ⟨y, hy, hv⟩ => ?_, fun hv => ⟨v, hv, self_mem_desc v⟩⟩
  rw [desc_leaf (ch_empty_of_ch_ce h hy), mem_singleton] at hv
  exact hv ▸ hy

theorem mem_lf {u v : V} : v ∈ T.lf u ↔ v ∈ T.ch u ∧ T.ch v = ∅ := by simp [lf]

theorem mem_ce {u v : V} : v ∈ T.ce u ↔ v ∈ T.ch u ∧ T.ch v ≠ ∅ ∧ ¬ T.InG v := by simp [ce]

theorem mem_gch' {u v : V} : v ∈ T.gch' u ↔ v ∈ T.ch u ∧ T.InG v := by simp [gch']

theorem mem_gc {u v : V} : v ∈ T.gc u ↔ ∃ c ∈ T.ce u, v ∈ T.ch c := by simp [gc]

theorem ch_cases {u x : V} (hx : x ∈ T.ch u) : x ∈ T.lf u ∨ x ∈ T.ce u ∨ x ∈ T.gch' u := by
  by_cases h1 : T.ch x = ∅
  · exact Or.inl (mem_lf.2 ⟨hx, h1⟩)
  by_cases h2 : T.InG x
  · exact Or.inr (Or.inr (mem_gch'.2 ⟨hx, h2⟩))
  · exact Or.inr (Or.inl (mem_ce.2 ⟨hx, h1, h2⟩))

/-- Membership in `desc u`, split along the bush and the `G`-children. -/
theorem mem_desc_split {u v : V} : v ∈ T.desc u ↔
    v ∈ bushSet u (T.lf u) (T.ce u) (T.gc u) ∨ ∃ x ∈ T.gch' u, v ∈ T.desc x := by
  rw [mem_desc_iff]
  simp only [bushSet, mem_insert, mem_union]
  constructor
  · rintro (h | ⟨x, hx, hv⟩)
    · exact Or.inl (Or.inl h)
    rcases ch_cases hx with h | h | h
    · rw [desc_leaf (mem_lf.1 h).2, mem_singleton] at hv
      exact Or.inl (Or.inr (Or.inl (Or.inl (hv ▸ h))))
    · rw [desc_centre (mem_ce.1 h).2.2, mem_insert] at hv
      rcases hv with rfl | hv
      · exact Or.inl (Or.inr (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inr (Or.inr (mem_gc.2 ⟨x, h, hv⟩)))
    · exact Or.inr ⟨x, h, hv⟩
  · rintro ((h | (h | h) | h) | ⟨x, hx, hv⟩)
    · exact Or.inl h
    · exact Or.inr ⟨v, (mem_lf.1 h).1, self_mem_desc v⟩
    · exact Or.inr ⟨v, (mem_ce.1 h).1, self_mem_desc v⟩
    · obtain ⟨c, hc, hv⟩ := mem_gc.1 h
      exact Or.inr ⟨c, (mem_ce.1 hc).1, desc_ch_sub hv (self_mem_desc v)⟩
    · exact Or.inr ⟨x, (mem_gch'.1 hx).1, hv⟩

/-- Every vertex of the bush other than `u` lies below a child of `u` outside `G`. -/
theorem bush_below {u v : V} (hv : v ∈ T.lf u ∪ T.ce u ∪ T.gc u) :
    ∃ x ∈ T.ch u, ¬ T.InG x ∧ v ∈ T.desc x ∧ ¬ T.InG v := by
  simp only [mem_union] at hv
  rcases hv with (h | h) | h
  · exact ⟨v, (mem_lf.1 h).1, not_inG_of_ch_empty (mem_lf.1 h).2, self_mem_desc v,
      not_inG_of_ch_empty (mem_lf.1 h).2⟩
  · exact ⟨v, (mem_ce.1 h).1, (mem_ce.1 h).2.2, self_mem_desc v, (mem_ce.1 h).2.2⟩
  · obtain ⟨c, hc, hv⟩ := mem_gc.1 h
    exact ⟨c, (mem_ce.1 hc).1, (mem_ce.1 hc).2.2, desc_ch_sub hv (self_mem_desc v),
      not_inG_of_ch_empty (ch_empty_of_ch_ce (mem_ce.1 hc).2.2 hv)⟩

theorem u_not_mem_bush {u : V} : u ∉ T.lf u ∪ T.ce u ∪ T.gc u := fun h => by
  obtain ⟨x, hx, -, hu, -⟩ := bush_below h
  exact not_mem_desc_ch hx hu

theorem disj_bush_desc {u x : V} (hx : x ∈ T.gch' u) :
    Disjoint (bushSet u (T.lf u) (T.ce u) (T.gc u)) (T.desc x) := by
  rw [disjoint_left]
  intro v hv hvx
  rcases mem_insert.1 hv with rfl | hv
  · exact not_mem_desc_ch (mem_gch'.1 hx).1 hvx
  · obtain ⟨y, hy, hyG, hvy, -⟩ := bush_below hv
    have := desc_unique hy (mem_gch'.1 hx).1 hvy hvx
    exact hyG (this ▸ (mem_gch'.1 hx).2)

theorem bush_at (col : V → Bool) (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) :
    Bush T.par col u (T.lf u) (T.ce u) (T.gc u) where
  lf v hv := by
    obtain ⟨h1, h2⟩ := mem_ch.1 (mem_lf.1 hv).1
    exact ⟨h2, fun h => hcol v h1 (h2 ▸ h.symm)⟩
  ce v hv := by
    obtain ⟨h1, h2⟩ := mem_ch.1 (mem_ce.1 hv).1
    exact ⟨h2, fun h => hcol v h1 (h2 ▸ h.symm)⟩
  gc v hv := by
    obtain ⟨c, hc, hv⟩ := mem_gc.1 hv
    obtain ⟨h1, h2⟩ := mem_ch.1 hv
    obtain ⟨h3, h4⟩ := mem_ch.1 (mem_ce.1 hc).1
    refine ⟨h2 ▸ hc, ?_⟩
    have e1 := hcol v h1
    have e2 := hcol c h3
    rw [h2] at e1; rw [h4] at e2
    revert e1 e2
    cases col v <;> cases col c <;> cases col u <;> simp
  ne c hc := by
    obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.2 (mem_ce.1 hc).2.1
    exact ⟨v, mem_gc.2 ⟨c, hc, hv⟩, (mem_ch.1 hv).2⟩
  u_gc h := u_not_mem_bush (mem_union_right _ h)
  lf_ce := disjoint_left.2 fun v h1 h2 => (mem_ce.1 h2).2.1 (mem_lf.1 h1).2

omit [DecidableEq V] in
theorem desc_piece (col : V → Bool) (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) :
    IsPiece T.par col (T.desc u) u where
  mem := self_mem_desc u
  par_mem v hv hvu := by
    obtain ⟨n, hn⟩ := mem_desc.1 hv
    cases n with
    | zero => exact absurd hn hvu
    | succ n => exact mem_desc.2 ⟨n, by rwa [Function.iterate_succ_apply] at hn⟩
  par_col v hv hvu := by
    refine hcol v fun h => hvu ?_
    rw [h] at hv ⊢
    exact (root_of_mem_desc hv).symm

theorem card_ce_le_gc (u : V) : #(T.ce u) ≤ #(T.gc u) := by
  refine card_le_card_biUnion (fun c _ c' _ hcc' => ?_) fun c hc =>
    nonempty_iff_ne_empty.2 (mem_ce.1 hc).2.1
  refine disjoint_left.2 fun v h1 h2 => hcc' ?_
  rw [← (mem_ch.1 h1).2, (mem_ch.1 h2).2]

theorem card_bushSet (u : V) :
    #(bushSet u (T.lf u) (T.ce u) (T.gc u)) = 1 + #(T.lf u) + #(T.ce u) + #(T.gc u) := by
  have d1 : Disjoint (T.lf u) (T.ce u) :=
    disjoint_left.2 fun v h1 h2 => (mem_ce.1 h2).2.1 (mem_lf.1 h1).2
  have d2 : Disjoint (T.lf u ∪ T.ce u) (T.gc u) := by
    refine disjoint_left.2 fun v h1 h2 => ?_
    obtain ⟨c, hc, hv⟩ := mem_gc.1 h2
    have hvu : T.par v = u := by
      rcases mem_union.1 h1 with h | h
      · exact (mem_ch.1 (mem_lf.1 h).1).2
      · exact (mem_ch.1 (mem_ce.1 h).1).2
    have hcu := mem_ch.1 (mem_ce.1 hc).1
    rw [(mem_ch.1 hv).2] at hvu
    exact par_ne_self hcu.1 (hcu.2.trans hvu.symm)
  rw [bushSet, card_insert_of_notMem u_not_mem_bush, card_union_of_disjoint d2,
    card_union_of_disjoint d1]
  omega

theorem card_desc (u : V) :
    #(T.desc u) = #(bushSet u (T.lf u) (T.ce u) (T.gc u)) + ∑ x ∈ T.gch' u, #(T.desc x) := by
  have e : T.desc u = bushSet u (T.lf u) (T.ce u) (T.gc u) ∪ (T.gch' u).biUnion T.desc := by
    ext v; rw [mem_desc_split, mem_union, mem_biUnion]
  rw [e, card_union_of_disjoint, card_biUnion]
  · exact fun x hx y hy hxy => disj_desc (mem_gch'.1 hx).1 (mem_gch'.1 hy).1 hxy
  · exact disjoint_biUnion_right _ _ _ |>.2 fun x hx => disj_bush_desc hx

/-- Sums over `G`-vertices of `desc u` split at the `G`-children. -/
theorem sum_desc_split (u : V) (p : V → Prop) [DecidablePred p] (hp : ∀ w, p w → T.InG w)
    (g : V → ℕ) :
    ∑ w ∈ (T.desc u).filter p, g w =
      (if p u then g u else 0) + ∑ x ∈ T.gch' u, ∑ w ∈ (T.desc x).filter p, g w := by
  have e : (T.desc u).filter p =
      ({u} : Finset V).filter p ∪ (T.gch' u).biUnion fun x => (T.desc x).filter p := by
    ext v
    simp only [mem_filter, mem_union, mem_biUnion, mem_singleton]
    rw [mem_desc_split]
    constructor
    · rintro ⟨h | ⟨x, hx, hv⟩, hpv⟩
      · rcases mem_insert.1 h with rfl | h
        · exact Or.inl ⟨rfl, hpv⟩
        · exact absurd (hp v hpv) (bush_below h).choose_spec.2.2.2
      · exact Or.inr ⟨x, hx, hv, hpv⟩
    · rintro (⟨rfl, hpv⟩ | ⟨x, hx, hv, hpv⟩)
      · exact ⟨Or.inl (mem_insert_self _ _), hpv⟩
      · exact ⟨Or.inr ⟨x, hx, hv⟩, hpv⟩
  rw [e, sum_union, sum_biUnion, sum_filter, sum_singleton]
  · exact fun x hx y hy hxy => disjoint_filter_filter
      (disj_desc (mem_gch'.1 hx).1 (mem_gch'.1 hy).1 hxy)
  · refine disjoint_biUnion_right _ _ _ |>.2 fun x hx => disjoint_filter_filter ?_
    exact disjoint_singleton_left.2 (not_mem_desc_ch (mem_gch'.1 hx).1)

end RTree

omit [Fintype V] in
theorem IsPiece.union' {par : V → V} {col : V → Bool} {S0 S1 : Finset V} {ρ ρ1 : V}
    (h0 : IsPiece par col S0 ρ) (h1 : IsPiece par col S1 ρ1) (hpar : par ρ1 = ρ)
    (hcol : col ρ1 ≠ col ρ) : IsPiece par col (S0 ∪ S1) ρ where
  mem := mem_union_left _ h0.mem
  par_mem v hv hvρ := by
    rcases mem_union.1 hv with hv | hv
    · exact mem_union_left _ (h0.par_mem v hv hvρ)
    · by_cases h : v = ρ1
      · rw [h, hpar]; exact mem_union_left _ h0.mem
      · exact mem_union_right _ (h1.par_mem v hv h)
  par_col v hv hvρ := by
    rcases mem_union.1 hv with hv | hv
    · exact h0.par_col v hv hvρ
    · by_cases h : v = ρ1
      · rw [h, hpar]; exact hcol.symm
      · exact h1.par_col v hv h

/-- Available joins along a list of children (Lemma `join`, l.452–455). -/
theorem join_fold {par : V → V} {col : V → Bool} {ρ : V} (D : V → Finset V) (A B c d : V → ℕ)
    (l : List V)
    (hpc : ∀ x ∈ l, IsPiece par col (D x) x ∧ par x = ρ ∧ col x ≠ col ρ ∧
      Plain par col (D x) x (A x) (B x) (c x) (d x))
    (hdl : l.Pairwise fun x y => Disjoint (D x) (D y)) :
    ∀ (S0 : Finset V) (A0 B0 : ℕ) (st : ℕ × ℕ × ℕ), IsPiece par col S0 ρ →
      (∀ x ∈ l, Disjoint S0 (D x)) → Avail par col S0 ρ A0 B0 st.1 st.2.1 →
      ∃ S A1 B1, (∀ v, v ∈ S ↔ v ∈ S0 ∨ ∃ x ∈ l, v ∈ D x) ∧ IsPiece par col S ρ ∧
        Avail par col S ρ A1 B1 ((l.map fun x => (c x, d x)).foldl jstep st).1
          ((l.map fun x => (c x, d x)).foldl jstep st).2.1 ∧
        A1 + B1 + st.2.2 = A0 + B0 + (l.map fun x => A x + B x).sum +
          ((l.map fun x => (c x, d x)).foldl jstep st).2.2 := by
  induction l with
  | nil =>
    intro S0 A0 B0 st h0 _ hp0
    exact ⟨S0, A0, B0, by simp, h0, hp0, by simp⟩
  | cons x l ih =>
    intro S0 A0 B0 st h0 hd hp0
    obtain ⟨hpx, hparx, hcolx, hplx⟩ := hpc x List.mem_cons_self
    have hj := (join h0 hpx hparx hcolx (hd x List.mem_cons_self) hp0 hplx).1
    have hdl' := List.pairwise_cons.1 hdl
    obtain ⟨S, A1, B1, hS, hpS, hav, hsum⟩ := ih (fun y hy => hpc y (List.mem_cons_of_mem _ hy))
      hdl'.2 (S0 ∪ D x) (A0 + st.1 + B x) (B0 + st.2.1 + A x) (jstep st (c x, d x))
      (h0.union' hpx hparx hcolx)
      (fun y hy => disjoint_union_left.2 ⟨hd y (List.mem_cons_of_mem _ hy), hdl'.1 y hy⟩) hj
    refine ⟨S, A1, B1, fun v => ?_, hpS, ?_, ?_⟩
    · rw [hS v, mem_union]
      simp only [List.mem_cons, exists_eq_or_imp]
      tauto
    · rw [List.map_cons, List.foldl_cons]; exact hav
    · simp only [List.map_cons, List.sum_cons, List.foldl_cons, jstep] at hsum ⊢
      omega

omit [Fintype V] in
/-- The last, plain join. -/
theorem join_last {par : V → V} {col : V → Bool} {S0 D : Finset V} {ρ x : V}
    {A0 B0 A1 B1 c1 d1 : ℕ} (st : ℕ × ℕ × ℕ) (h0 : IsPiece par col S0 ρ)
    (h1 : IsPiece par col D x) (hpar : par x = ρ) (hcol : col x ≠ col ρ) (hdisj : Disjoint S0 D)
    (hp0 : Avail par col S0 ρ A0 B0 st.1 st.2.1) (hp1 : Plain par col D x A1 B1 c1 d1) :
    Plain par col (S0 ∪ D) ρ (A0 + st.1 + B1) (B0 + st.2.1 + A1) (jlast st (c1, d1)).1
      (jlast st (c1, d1)).2.1 :=
  (join h0 h1 hpar hcol hdisj hp0 hp1).2

namespace RTree

variable {T : RTree V}

/-- The conclusion of `direction_rec`, plus the available form of the fit at terminal vertices. -/
def DRes (T : RTree V) (col : V → Bool) (u : V) (A B c d : ℕ) : Prop :=
  Plain T.par col (T.desc u) u A B c d ∧ 1 ≤ c ∧ 1 ≤ d ∧
    (T.gch' u = ∅ → c = 1 ∧ d = 1) ∧ (∀ v, T.gch' u = {v} → T.Term v → c = 1 ∧ d = 1) ∧
    4 * (A + B) + pot4 c d +
        ∑ w ∈ (T.desc u).filter (fun w => T.InG w ∧ ¬ T.Term w), T.sv4 w ≤
      4 * #(T.desc u) +
        ∑ w ∈ (T.desc u).filter T.InG, (4 * T.cw w + if T.Term w then 9 else 0) ∧
    (T.Term u → (∀ Z, ∃ pos, Fits T.par col (T.desc u) u Z (A + #Z) (LZ Z B) pos) ∧
      (T.lf u = ∅ → B ≤ A))

theorem ce_nonempty {u : V} (hu : T.InG u) (ht : T.gch' u = ∅) : (T.ce u).Nonempty := by
  obtain ⟨z, hz⟩ := hu
  obtain ⟨x, hx, hzx⟩ := mem_biUnion.1 hz
  rcases ch_cases hx with h | h | h
  · rw [(mem_lf.1 h).2] at hzx; simp at hzx
  · exact ⟨x, h⟩
  · rw [ht] at h; simp at h

theorem dir_term (col : V → Bool) (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {u : V}
    (hu : T.InG u) (ht : T.gch' u = ∅) : ∃ A B c d, DRes T col u A B c d := by
  have hb := T.bush_at col hcol u
  have hP := ce_nonempty hu ht
  have hdesc : T.desc u = bushSet u (T.lf u) (T.ce u) (T.gc u) := by
    ext v; rw [mem_desc_split, ht]; simp
  have hr : nSingle T.par (T.ce u) (T.gc u) ≤ #(T.ce u) := card_filter_le _ _
  obtain ⟨-, hQC, -⟩ := bush_num hr
  have hcard := card_bushSet (T := T) u
  have hcg := card_ce_le_gc (T := T) u
  have hfit := bush hb hP
  rw [← hdesc] at hfit hcard
  have hT : T.Term u := ⟨hu, ht⟩
  refine ⟨#(T.gc u) + bC #(T.ce u) (nSingle T.par (T.ce u) (T.gc u)) -
    bQ #(T.ce u) (nSingle T.par (T.ce u) (T.gc u)),
    #(T.lf u) + #(T.ce u) + bQ #(T.ce u) (nSingle T.par (T.ce u) (T.gc u)), 1, 1, ?_⟩
  unfold DRes
  rw [sum_desc_split u _ (fun w h => h.1), sum_desc_split u _ (fun w h => h),
    if_neg (fun h => h.2 hT), if_pos hu, if_pos hT]
  have e1 : ∑ x ∈ T.gch' u, ∑ w ∈ (T.desc x).filter (fun w => T.InG w ∧ ¬ T.Term w),
      T.sv4 w = 0 := by rw [ht, sum_empty]
  have e2 : ∑ x ∈ T.gch' u, ∑ w ∈ (T.desc x).filter T.InG,
      (4 * T.cw w + if T.Term w then 9 else 0) = 0 := by rw [ht, sum_empty]
  have h13 : pot4 1 1 = 13 := by simp [pot4, gam4]
  rw [e1, e2, h13, show T.cw u = bC #(T.ce u) (nSingle T.par (T.ce u) (T.gc u)) from rfl]
  generalize bQ #(T.ce u) (nSingle T.par (T.ce u) (T.gc u)) = Q at hQC hfit ⊢
  generalize bC #(T.ce u) (nSingle T.par (T.ce u) (T.gc u)) = C at hQC hfit ⊢
  refine ⟨fun Z => ?_, le_rfl, le_rfl, fun _ => ⟨rfl, rfl⟩,
    fun v hv => by rw [ht] at hv; simp at hv, by omega, fun _ => ⟨hfit, fun hl => by rw [hl, card_empty]; omega⟩⟩
  obtain ⟨pos, hp⟩ := hfit Z
  exact ⟨pos, hp.mono (by rw [one_mul]) ((LZ_le _ _).trans (by rw [one_mul]))⟩

theorem sv4_unary {u : V} (h1 : #(T.gch' u) = 1) : T.sv4 u = 0 := by
  have a1 : (if T.Exc u then 0 else #((T.gch' u).filter T.Term)) ≤ 1 := by
    split_ifs
    · omega
    · exact (card_filter_le _ _).trans h1.le
  have a2 : #((T.gch' u).filter fun x => T.Exc x ∧ ∃ v ∈ T.gch' x, T.Term v) ≤ 1 :=
    (card_filter_le _ _).trans h1.le
  have hHi : ¬ T.Hi u := fun h => by have := h.2.1; omega
  unfold sv4
  rw [if_neg hHi]
  unfold lAsg
  omega

theorem pot4_comm (c d : ℕ) : pot4 c d = pot4 d c := by
  unfold pot4; rw [max_comm, add_comm (c - d)]

theorem dir_one (col : V → Bool) (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {u v : V}
    (hu : T.InG u) (hv1 : T.gch' u = {v}) {A' B' c' d' : ℕ} (hv : DRes T col v A' B' c' d') :
    ∃ A B c d, DRes T col u A B c d := by
  obtain ⟨hpl, hc', hd', h4, -, hineq, -⟩ := hv
  have hvm : v ∈ T.gch' u := by rw [hv1]; exact mem_singleton_self v
  have hvch := (mem_gch'.1 hvm).1
  have hb := T.bush_at col hcol u
  have hcont := bush_cont hb (mem_ch.1 hvch).2
    (fun h => hcol v (mem_ch.1 hvch).1 ((mem_ch.1 hvch).2 ▸ h.symm))
    (desc_piece col hcol v) (disj_bush_desc hvm).symm hc' hd' hpl
  have hdesc : T.desc u = bushSet u (T.lf u) (T.ce u) (T.gc u) ∪ T.desc v := by
    ext w; rw [mem_desc_split, mem_union, hv1]; simp
  rw [← hdesc] at hcont
  have hr : nSingle T.par (T.ce u) (T.gc u) ≤ #(T.ce u) := card_filter_le _ _
  obtain ⟨-, hQC, -⟩ := bush_num hr
  have hcard := card_desc (T := T) u
  rw [card_bushSet, hv1, sum_singleton] at hcard
  have hnT : ¬ T.Term u := fun h => by rw [h.2] at hv1; simp at hv1
  have hsv := sv4_unary (T := T) (u := u) (by rw [hv1]; simp)
  refine ⟨_, _, d', c', hcont, hd', hc', fun h => by rw [h] at hv1; simp at hv1, ?_, ?_,
    fun h => absurd h hnT⟩
  · intro w hw hwt
    rw [hv1] at hw
    rw [← singleton_inj.1 hw] at hwt
    exact (h4 hwt.2).symm
  · rw [sum_desc_split u _ (fun w h => h.1), sum_desc_split u _ (fun w h => h),
      if_pos ⟨hu, hnT⟩, if_pos hu, if_neg hnT, hv1, sum_singleton, sum_singleton, pot4_comm, hsv,
      show T.cw u = bC #(T.ce u) (nSingle T.par (T.ce u) (T.gc u)) from rfl]
    generalize bQ #(T.ce u) (nSingle T.par (T.ce u) (T.gc u)) = Q at hQC ⊢
    generalize bC #(T.ce u) (nSingle T.par (T.ce u) (T.gc u)) = C at hQC ⊢
    omega

omit [Fintype V] in
theorem length_filter_toList (s : Finset V) (p : V → Prop) [DecidablePred p] :
    (s.toList.filter fun x => decide (p x)).length = #(s.filter p) := by
  rw [← List.toFinset_card_of_nodup ((nodup_toList s).filter _)]
  congr 1
  ext x; simp

theorem lAsg_le {u : V} (c d : V → ℕ)
    (h4 : ∀ x ∈ T.gch' u, T.gch' x = ∅ → c x = 1 ∧ d x = 1)
    (h5 : ∀ x ∈ T.gch' u, ∀ v, T.gch' x = {v} → T.Term v → c x = 1 ∧ d x = 1) :
    T.lAsg u ≤ #((T.gch' u).filter fun x => (c x, d x) = (1, 1)) := by
  have a1 : (if T.Exc u then 0 else #((T.gch' u).filter T.Term)) ≤
      #((T.gch' u).filter T.Term) := by split_ifs <;> omega
  have hd : Disjoint ((T.gch' u).filter T.Term)
      ((T.gch' u).filter fun x => T.Exc x ∧ ∃ v ∈ T.gch' x, T.Term v) :=
    disjoint_filter.2 fun x _ h1 h2 => by have := h2.1.2.1; rw [h1.2] at this; simp at this
  have hsub : (T.gch' u).filter T.Term ∪
      (T.gch' u).filter (fun x => T.Exc x ∧ ∃ v ∈ T.gch' x, T.Term v) ⊆
      (T.gch' u).filter fun x => (c x, d x) = (1, 1) := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨hx, ht⟩ := mem_filter.1 hx
      obtain ⟨e1, e2⟩ := h4 x hx ht.2
      exact mem_filter.2 ⟨hx, by rw [e1, e2]⟩
    · obtain ⟨hx, he, v, hv, ht⟩ := mem_filter.1 hx
      obtain ⟨a, ha⟩ := card_eq_one.1 he.2.1
      rw [ha, mem_singleton] at hv
      obtain ⟨e1, e2⟩ := h5 x hx a ha (hv ▸ ht)
      exact mem_filter.2 ⟨hx, by rw [e1, e2]⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint hd] at this
  unfold lAsg
  omega

theorem hi_facts {u : V} (h : T.Hi u) :
    T.ce u = ∅ ∧ ∃ v0 ∈ T.gch' u, T.Term v0 ∧ T.lf v0 = ∅ := by
  obtain ⟨hnP, h2, hl⟩ := h
  refine ⟨eq_empty_of_forall_notMem fun c hc => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 (mem_ce.1 hc).2.1
    exact hnP ⟨y, mem_biUnion.2 ⟨c, (mem_ce.1 hc).1, hy⟩, ch_empty_of_ch_ce (mem_ce.1 hc).2.2 hy⟩
  have hE : ((T.gch' u).filter fun x => T.Exc x ∧ ∃ v ∈ T.gch' x, T.Term v) = ∅ := by
    refine filter_eq_empty_iff.2 fun x hx hE => ?_
    obtain ⟨y, hy⟩ := card_pos.1 hE.1.2.2
    exact hnP ⟨y, mem_biUnion.2 ⟨x, (mem_gch'.1 hx).1, (mem_lf.1 hy).1⟩, (mem_lf.1 hy).2⟩
  have hnE : ¬ T.Exc u := fun h => by have := h.2.1; omega
  unfold lAsg at hl
  rw [hE, if_neg hnE, card_empty, add_zero] at hl
  obtain ⟨v0, hv0⟩ := card_pos.1 hl
  obtain ⟨hv0m, hv0t⟩ := mem_filter.1 hv0
  refine ⟨v0, hv0m, hv0t, eq_empty_of_forall_notMem fun y hy => ?_⟩
  exact hnP ⟨y, mem_biUnion.2 ⟨v0, (mem_gch'.1 hv0m).1, (mem_lf.1 hy).1⟩, (mem_lf.1 hy).2⟩

end RTree

namespace RTree

variable {T : RTree V}

theorem col_ch {col : V → Bool} (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {u x : V}
    (hx : x ∈ T.ch u) : col x ≠ col u := fun h =>
  hcol x (mem_ch.1 hx).1 (by rw [(mem_ch.1 hx).2, h])

theorem order_facts {u x1 xs : V} {mid : List V}
    (hperm : (x1 :: (mid ++ [xs])).Perm (T.gch' u).toList) :
    (∀ x, x ∈ T.gch' u ↔ x = x1 ∨ x ∈ mid ∨ x = xs) ∧ x1 ∉ mid ∧ x1 ≠ xs ∧ xs ∉ mid ∧
      mid.Nodup := by
  have hnd : (x1 :: (mid ++ [xs])).Nodup := hperm.nodup_iff.2 (nodup_toList _)
  obtain ⟨h1, h2⟩ := List.nodup_cons.1 hnd
  obtain ⟨h3, h4⟩ := List.nodup_cons.1 (List.nodup_append_comm.1 h2)
  refine ⟨fun x => ?_, fun h => h1 (List.mem_append_left _ h),
    fun h => h1 (h ▸ List.mem_append_right _ (List.mem_singleton_self _)), h3, h4⟩
  rw [← mem_toList, ← hperm.mem_iff]
  simp

theorem sum_order {u x1 xs : V} {mid : List V}
    (hperm : (x1 :: (mid ++ [xs])).Perm (T.gch' u).toList) (g : V → ℕ) :
    ∑ x ∈ T.gch' u, g x = g x1 + (mid.map g).sum + g xs := by
  rw [← sum_map_toList, ← (hperm.map g).sum_eq]
  simp [List.sum_append]
  omega

theorem many_plain (col : V → Bool) (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v)
    {u x1 xs : V} {mid : List V} (hperm : (x1 :: (mid ++ [xs])).Perm (T.gch' u).toList)
    (A B c d : V → ℕ)
    (hD : ∀ x ∈ T.gch' u, Plain T.par col (T.desc x) x (A x) (B x) (c x) (d x) ∧
      1 ≤ c x ∧ 1 ≤ d x) :
    ∃ A' B', Plain T.par col (T.desc u) u A' B'
        (jrun (c x1, d x1) (mid.map fun x => (c x, d x)) (c xs, d xs)).1
        (jrun (c x1, d x1) (mid.map fun x => (c x, d x)) (c xs, d xs)).2.1 ∧
      A' + B' = 1 + #(T.gc u) + bC #(T.ce u) (nSingle T.par (T.ce u) (T.gc u)) -
          bQ #(T.ce u) (nSingle T.par (T.ce u) (T.gc u)) +
        (#(T.lf u) + #(T.ce u) + bQ #(T.ce u) (nSingle T.par (T.ce u) (T.gc u))) +
        ∑ x ∈ T.gch' u, (A x + B x) +
        (jrun (c x1, d x1) (mid.map fun x => (c x, d x)) (c xs, d xs)).2.2 := by
  obtain ⟨hmem, h1m, h1s, hsm, hnd⟩ := order_facts hperm
  have hx1 : x1 ∈ T.gch' u := (hmem x1).2 (Or.inl rfl)
  have hxs : xs ∈ T.gch' u := (hmem xs).2 (Or.inr (Or.inr rfl))
  have hmid : ∀ x ∈ mid, x ∈ T.gch' u := fun x hx => (hmem x).2 (Or.inr (Or.inl hx))
  have hch : ∀ x ∈ T.gch' u, x ∈ T.ch u := fun x hx => (mem_gch'.1 hx).1
  have hb := T.bush_at col hcol u
  have h0 := bush_cont hb (mem_ch.1 (hch x1 hx1)).2 (col_ch hcol (hch x1 hx1))
    (desc_piece col hcol x1) (disj_bush_desc hx1).symm (hD x1 hx1).2.1 (hD x1 hx1).2.2
    (hD x1 hx1).1
  obtain ⟨S, A1, B1, hS, hpS, hav, hsum⟩ := join_fold T.desc A B c d mid
    (fun x hx => ⟨desc_piece col hcol x, (mem_ch.1 (hch x (hmid x hx))).2,
      col_ch hcol (hch x (hmid x hx)), (hD x (hmid x hx)).1⟩)
    (List.Pairwise.imp_of_mem (fun ha hb hab =>
      disj_desc (hch _ (hmid _ ha)) (hch _ (hmid _ hb)) hab) hnd)
    _ _ _ (jinit (c x1, d x1))
    (hb.piece.union' (desc_piece col hcol x1) (mem_ch.1 (hch x1 hx1)).2
      (col_ch hcol (hch x1 hx1)))
    (fun y hy => disjoint_union_left.2 ⟨disj_bush_desc (hmid y hy),
      disj_desc (hch x1 hx1) (hch y (hmid y hy)) (fun h => h1m (h ▸ hy))⟩)
    h0.avail
  have hdl : Disjoint S (T.desc xs) := by
    rw [disjoint_left]
    intro v hv hvs
    rcases (hS v).1 hv with h | ⟨y, hy, hvy⟩
    · rcases mem_union.1 h with h | h
      · exact disjoint_left.1 (disj_bush_desc hxs) h hvs
      · exact disjoint_left.1 (disj_desc (hch x1 hx1) (hch xs hxs) h1s) h hvs
    · exact disjoint_left.1 (disj_desc (hch y (hmid y hy)) (hch xs hxs)
        (fun e => hsm (e ▸ hy))) hvy hvs
  have hl := join_last _ hpS (desc_piece col hcol xs) (mem_ch.1 (hch xs hxs)).2
    (col_ch hcol (hch xs hxs)) hdl hav (hD xs hxs).1
  have hSet : S ∪ T.desc xs = T.desc u := by
    ext v
    rw [mem_union, hS, mem_union, mem_desc_split (u := u)]
    constructor
    · rintro (((h | h) | ⟨y, hy, h⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨x1, hx1, h⟩
      · exact Or.inr ⟨y, hmid y hy, h⟩
      · exact Or.inr ⟨xs, hxs, h⟩
    · rintro (h | ⟨x, hx, h⟩)
      · exact Or.inl (Or.inl (Or.inl h))
      rcases (hmem x).1 hx with rfl | hx | rfl
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr ⟨x, hx, h⟩)
      · exact Or.inr h
  rw [hSet] at hl
  refine ⟨_, _, hl, ?_⟩
  rw [sum_order hperm]
  simp only [jrun, jlast, jinit] at hsum ⊢
  omega

theorem many_hi (col : V → Bool) (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v)
    {u v0 xs : V} {mid : List V} (hperm : (v0 :: (mid ++ [xs])).Perm (T.gch' u).toList)
    (A B c d : V → ℕ)
    (hD : ∀ x ∈ T.gch' u, Plain T.par col (T.desc x) x (A x) (B x) (c x) (d x) ∧
      1 ≤ c x ∧ 1 ≤ d x) (hce : T.ce u = ∅) (hv0 : c v0 = 1 ∧ d v0 = 1)
    (hfit : ∀ Z, ∃ pos, Fits T.par col (T.desc v0) v0 Z (A v0 + #Z) (LZ Z (B v0)) pos)
    (hAB : B v0 ≤ A v0) :
    ∃ A' B', Plain T.par col (T.desc u) u A' B'
        (jrun (c v0, d v0) (mid.map fun x => (c x, d x)) (c xs, d xs)).1
        (jrun (c v0, d v0) (mid.map fun x => (c x, d x)) (c xs, d xs)).2.1 ∧
      A' + B' + 1 = 1 + #(T.lf u) + ∑ x ∈ T.gch' u, (A x + B x) +
        (jrun (c v0, d v0) (mid.map fun x => (c x, d x)) (c xs, d xs)).2.2 := by
  obtain ⟨hmem, h1m, h1s, hsm, hnd⟩ := order_facts hperm
  have hx1 : v0 ∈ T.gch' u := (hmem v0).2 (Or.inl rfl)
  have hxs : xs ∈ T.gch' u := (hmem xs).2 (Or.inr (Or.inr rfl))
  have hmid : ∀ x ∈ mid, x ∈ T.gch' u := fun x hx => (hmem x).2 (Or.inr (Or.inl hx))
  have hch : ∀ x ∈ T.gch' u, x ∈ T.ch u := fun x hx => (mem_gch'.1 hx).1
  have hgc : T.gc u = ∅ := by unfold gc; rw [hce, biUnion_empty]
  have hb := T.bush_at col hcol u
  have hbs : bushSet u (T.lf u) (T.ce u) (T.gc u) = insert u (T.lf u) := by
    rw [hce, hgc]; simp [bushSet]
  have hstar : IsPiece T.par col (insert u (T.lf u ∪ T.desc v0)) u := by
    have := hb.piece.union' (desc_piece col hcol v0) (mem_ch.1 (hch v0 hx1)).2
      (col_ch hcol (hch v0 hx1))
    rwa [hbs, insert_union] at this
  have hlfb : T.lf u ⊆ bushSet u (T.lf u) (T.ce u) (T.gc u) := by
    rw [hbs]; exact subset_insert _ _
  have hdb : ∀ x ∈ T.gch' u, Disjoint (insert u (T.lf u)) (T.desc x) := fun x hx => by
    rw [← hbs]; exact disj_bush_desc hx
  have hd1 : Disjoint (T.lf u) (T.desc v0) :=
    (disj_bush_desc hx1).mono_left hlfb
  have hd2 : ∀ x ∈ T.gch' u, x ≠ v0 → Disjoint (T.lf u ∪ T.desc v0) (T.desc x) :=
    fun x hx hne => disjoint_union_left.2 ⟨(disj_bush_desc hx).mono_left hlfb,
      disj_desc (hch v0 hx1) (hch x hx) (Ne.symm hne)⟩
  have hu : ∀ x ∈ T.gch' u, u ∉ T.lf u ∪ T.desc v0 ∪ T.desc x := fun x hx h => by
    rcases mem_union.1 h with h | h
    · rcases mem_union.1 h with h | h
      · exact u_not_mem_bush (mem_union_left _ (mem_union_left _ h))
      · exact not_mem_desc_ch (hch v0 hx1) h
    · exact not_mem_desc_ch (hch x hx) h
  have hsplit : ∀ v, v ∈ T.desc u ↔ v ∈ insert u (T.lf u) ∨ ∃ x ∈ T.gch' u, v ∈ T.desc x := by
    intro v; rw [mem_desc_split, hbs]
  cases mid with
  | nil =>
    have hh := (high hb.lf (mem_ch.1 (hch v0 hx1)).2 (col_ch hcol (hch v0 hx1))
      (desc_piece col hcol v0) hfit hAB (desc_piece col hcol xs) (mem_ch.1 (hch xs hxs)).2
      (col_ch hcol (hch xs hxs)) (hD xs hxs).1 (hu xs hxs) hd1 (hd2 xs hxs h1s.symm)).2
    have hSet : insert u (T.lf u ∪ T.desc v0) ∪ T.desc xs = T.desc u := by
      ext v
      rw [hsplit, mem_union, mem_insert, mem_union, mem_insert]
      constructor
      · rintro ((h | h | h) | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨v0, hx1, h⟩
        · exact Or.inr ⟨xs, hxs, h⟩
      · rintro ((h | h) | ⟨x, hx, h⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        rcases (hmem x).1 hx with rfl | hx | rfl
        · exact Or.inl (Or.inr (Or.inr h))
        · simp at hx
        · exact Or.inr h
    rw [hSet] at hh
    have ej : jrun (c v0, d v0) (([] : List V).map fun x => (c x, d x)) (c xs, d xs) =
        (max 1 (d xs), max 2 (c xs), 2) := by
      simp [jrun, jlast, jinit, hv0.1, hv0.2]
    rw [ej]
    refine ⟨_, _, hh, ?_⟩
    rw [sum_order hperm]
    simp only [List.map_nil, List.sum_nil]
    omega
  | cons x2 mid' =>
    have hx2 : x2 ∈ T.gch' u := hmid x2 List.mem_cons_self
    have h12 : v0 ≠ x2 := fun h => h1m (h ▸ List.mem_cons_self)
    have hh := (high hb.lf (mem_ch.1 (hch v0 hx1)).2 (col_ch hcol (hch v0 hx1))
      (desc_piece col hcol v0) hfit hAB (desc_piece col hcol x2) (mem_ch.1 (hch x2 hx2)).2
      (col_ch hcol (hch x2 hx2)) (hD x2 hx2).1 (hu x2 hx2) hd1 (hd2 x2 hx2 h12.symm)).1
    have hmid' : ∀ x ∈ mid', x ∈ T.gch' u := fun x hx => hmid x (List.mem_cons_of_mem _ hx)
    obtain ⟨h2m, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨S, A1, B1, hS, hpS, hav, hsum⟩ := join_fold T.desc A B c d mid'
      (fun x hx => ⟨desc_piece col hcol x, (mem_ch.1 (hch x (hmid' x hx))).2,
        col_ch hcol (hch x (hmid' x hx)), (hD x (hmid' x hx)).1⟩)
      (List.Pairwise.imp_of_mem (fun ha hb hab =>
        disj_desc (hch _ (hmid' _ ha)) (hch _ (hmid' _ hb)) hab) hnd')
      _ _ _ (max 1 (d x2), max 1 (c x2), 2)
      (hstar.union' (desc_piece col hcol x2) (mem_ch.1 (hch x2 hx2)).2
        (col_ch hcol (hch x2 hx2)))
      (fun y hy => by
        refine disjoint_union_left.2 ⟨?_, disj_desc (hch x2 hx2) (hch y (hmid' y hy))
          (fun h => h2m (h ▸ hy))⟩
        rw [← insert_union]
        refine disjoint_union_left.2 ⟨hdb y (hmid' y hy), ?_⟩
        exact disj_desc (hch v0 hx1) (hch y (hmid' y hy))
          (fun h => h1m (h ▸ List.mem_cons_of_mem _ hy)))
      hh
    have hdl : Disjoint S (T.desc xs) := by
      rw [disjoint_left]
      intro v hv hvs
      rcases (hS v).1 hv with h | ⟨y, hy, hvy⟩
      · rcases mem_union.1 h with h | h
        · rw [← insert_union] at h
          rcases mem_union.1 h with h | h
          · exact disjoint_left.1 (hdb xs hxs) h hvs
          · exact disjoint_left.1 (disj_desc (hch v0 hx1) (hch xs hxs) h1s) h hvs
        · exact disjoint_left.1 (disj_desc (hch x2 hx2) (hch xs hxs)
            (fun e => hsm (e ▸ List.mem_cons_self))) h hvs
      · exact disjoint_left.1 (disj_desc (hch y (hmid' y hy)) (hch xs hxs)
          (fun e => hsm (e ▸ List.mem_cons_of_mem _ hy))) hvy hvs
    have hl := join_last _ hpS (desc_piece col hcol xs) (mem_ch.1 (hch xs hxs)).2
      (col_ch hcol (hch xs hxs)) hdl hav (hD xs hxs).1
    have hSet : S ∪ T.desc xs = T.desc u := by
      ext v
      rw [mem_union, hS, mem_union, hsplit, mem_insert, mem_union, mem_insert]
      constructor
      · rintro ((((h | h | h) | h) | ⟨y, hy, h⟩) | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨v0, hx1, h⟩
        · exact Or.inr ⟨x2, hx2, h⟩
        · exact Or.inr ⟨y, hmid' y hy, h⟩
        · exact Or.inr ⟨xs, hxs, h⟩
      · rintro (h | ⟨x, hx, h⟩)
        · rcases h with h | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
          · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h))))
        rcases (hmem x).1 hx with rfl | hx | rfl
        · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr h))))
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact Or.inl (Or.inl (Or.inr h))
          · exact Or.inl (Or.inr ⟨x, hx, h⟩)
        · exact Or.inr h
    rw [hSet] at hl
    have ej : jrun (c v0, d v0) ((x2 :: mid').map fun x => (c x, d x)) (c xs, d xs) =
        jlast ((mid'.map fun x => (c x, d x)).foldl jstep (max 1 (d x2), max 1 (c x2), 2))
          (c xs, d xs) := by
      rw [jrun, List.map_cons, List.foldl_cons]
      congr 2
      simp [jstep, jinit, hv0.1, hv0.2]
    rw [ej]
    refine ⟨_, _, hl, ?_⟩
    rw [sum_order hperm]
    simp only [List.map_cons, List.sum_cons, jlast] at hsum ⊢
    omega

end RTree

namespace RTree

variable {T : RTree V}

theorem jrun_pos (x1 xs : ℕ × ℕ) (mid : List (ℕ × ℕ)) (h1 : 1 ≤ xs.1) (h2 : 1 ≤ xs.2) :
    1 ≤ (jrun x1 mid xs).1 ∧ 1 ≤ (jrun x1 mid xs).2.1 :=
  ⟨le_max_of_le_right h2, le_max_of_le_right h1⟩

theorem dir_many (col : V → Bool) (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) {u : V}
    (hu : T.InG u) (h2 : 2 ≤ #(T.gch' u))
    (IH : ∀ x ∈ T.gch' u, ∃ A B c d, DRes T col x A B c d) :
    ∃ A B c d, DRes T col u A B c d := by
  choose! A B c d hD using IH
  have hDp : ∀ x ∈ T.gch' u, Plain T.par col (T.desc x) x (A x) (B x) (c x) (d x) ∧
      1 ≤ c x ∧ 1 ≤ d x := fun x hx => ⟨(hD x hx).1, (hD x hx).2.1, (hD x hx).2.2.1⟩
  have hlen : 2 ≤ (T.gch' u).toList.length := by rwa [length_toList]
  have hpos : ∀ x ∈ (T.gch' u).toList,
      1 ≤ ((fun x => (c x, d x)) x).1 ∧ 1 ≤ ((fun x => (c x, d x)) x).2 :=
    fun x hx => ⟨(hD x (mem_toList.1 hx)).2.1, (hD x (mem_toList.1 hx)).2.2.1⟩
  have hl := lAsg_le c d (fun x hx => (hD x hx).2.2.2.1) (fun x hx => (hD x hx).2.2.2.2.1)
  have hr : nSingle T.par (T.ce u) (T.gc u) ≤ #(T.ce u) := card_filter_le _ _
  obtain ⟨-, hQC, -⟩ := bush_num hr
  have key : ∃ A' B' c' d' L, Plain T.par col (T.desc u) u A' B' c' d' ∧ 1 ≤ c' ∧ 1 ≤ d' ∧
      A' + B' + (if T.Hi u then 1 else 0) =
        1 + #(T.gc u) + bC #(T.ce u) (nSingle T.par (T.ce u) (T.gc u)) -
          bQ #(T.ce u) (nSingle T.par (T.ce u) (T.gc u)) +
        (#(T.lf u) + #(T.ce u) + bQ #(T.ce u) (nSingle T.par (T.ce u) (T.gc u))) +
        ∑ x ∈ T.gch' u, (A x + B x) + L ∧
      4 * L + pot4 c' d' + (5 * #((T.gch' u).filter fun x => (c x, d x) = (1, 1)) - 10) ≤
        ∑ x ∈ T.gch' u, pot4 (c x) (d x) := by
    by_cases hHi : T.Hi u
    · obtain ⟨hce, v0, hv0m, hv0t, hv0lf⟩ := hi_facts hHi
      have hv011 := (hD v0 hv0m).2.2.2.1 hv0t.2
      obtain ⟨hfit, hAB⟩ := (hD v0 hv0m).2.2.2.2.2.2 hv0t
      obtain ⟨x1, mid, xs, hperm, hx1, hpot⟩ := potential (T.gch' u).toList hlen
        (fun x => (c x, d x)) hpos (some v0) (fun v hv => by
          rw [Option.mem_def, Option.some_inj] at hv
          subst hv
          exact ⟨mem_toList.2 hv0m, by rw [hv011.1, hv011.2]⟩)
      obtain rfl : x1 = v0 := hx1 v0 rfl
      obtain ⟨hmem, -⟩ := order_facts hperm
      have hxs : xs ∈ T.gch' u := (hmem xs).2 (Or.inr (Or.inr rfl))
      obtain ⟨A', B', hpl, hsz⟩ := many_hi col hcol hperm A B c d hDp hce hv011 hfit (hAB hv0lf)
      dsimp only at hpot
      rw [length_filter_toList, sum_map_toList] at hpot
      refine ⟨A', B', _, _, _, hpl, (jrun_pos _ _ _ (hD xs hxs).2.1 (hD xs hxs).2.2.1).1,
        (jrun_pos _ _ _ (hD xs hxs).2.1 (hD xs hxs).2.2.1).2, ?_, hpot⟩
      have hgc : T.gc u = ∅ := by unfold gc; rw [hce, biUnion_empty]
      have hC0 : bC 0 (nSingle T.par (∅ : Finset V) ∅) = 0 := by simp [bC]
      rw [if_pos hHi]
      rw [hce, hgc, card_empty, hC0] at hQC ⊢
      omega
    · obtain ⟨x1, mid, xs, hperm, -, hpot⟩ := potential (T.gch' u).toList hlen
        (fun x => (c x, d x)) hpos none (by simp)
      obtain ⟨hmem, -⟩ := order_facts hperm
      have hxs : xs ∈ T.gch' u := (hmem xs).2 (Or.inr (Or.inr rfl))
      obtain ⟨A', B', hpl, hsz⟩ := many_plain col hcol hperm A B c d hDp
      dsimp only at hpot
      rw [length_filter_toList, sum_map_toList] at hpot
      refine ⟨A', B', _, _, _, hpl, (jrun_pos _ _ _ (hD xs hxs).2.1 (hD xs hxs).2.2.1).1,
        (jrun_pos _ _ _ (hD xs hxs).2.1 (hD xs hxs).2.2.1).2, ?_, hpot⟩
      rw [if_neg hHi, add_zero]
      exact hsz
  obtain ⟨A', B', c', d', L, hpl, hc1, hd1, hsz, hpot⟩ := key
  have hnT : ¬ T.Term u := fun h => by rw [h.2] at h2; simp at h2
  refine ⟨A', B', c', d', hpl, hc1, hd1, fun h => by rw [h] at h2; simp at h2,
    fun v hv => by rw [hv] at h2; simp at h2, ?_, fun h => absurd h hnT⟩
  rw [sum_desc_split u _ (fun w h => h.1), sum_desc_split u _ (fun w h => h),
    if_pos ⟨hu, hnT⟩, if_pos hu, if_neg hnT,
    show T.cw u = bC #(T.ce u) (nSingle T.par (T.ce u) (T.gc u)) from rfl]
  have hIH : ∑ x ∈ T.gch' u, (4 * (A x + B x) + pot4 (c x) (d x) +
        ∑ w ∈ (T.desc x).filter (fun w => T.InG w ∧ ¬ T.Term w), T.sv4 w) ≤
      ∑ x ∈ T.gch' u, (4 * #(T.desc x) +
        ∑ w ∈ (T.desc x).filter T.InG, (4 * T.cw w + if T.Term w then 9 else 0)) :=
    sum_le_sum fun x hx => (hD x hx).2.2.2.2.2.1
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at hIH
  have hcard := card_desc (T := T) u
  rw [card_bushSet] at hcard
  have hsv : T.sv4 u = (5 * T.lAsg u - 10) + if T.Hi u then 4 else 0 := rfl
  rw [hsv]
  split_ifs at hsz ⊢ <;> omega

theorem dir_aux (col : V → Bool) (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) :
    ∀ n u, #(T.desc u) = n → T.InG u → ∃ A B c d, DRes T col u A B c d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hn hu
    have IH : ∀ x ∈ T.gch' u, ∃ A B c d, DRes T col x A B c d := fun x hx =>
      ih _ (hn ▸ card_desc_ch_lt (mem_gch'.1 hx).1) x rfl (mem_gch'.1 hx).2
    by_cases h0 : T.gch' u = ∅
    · exact dir_term col hcol hu h0
    by_cases h1 : #(T.gch' u) = 1
    · obtain ⟨v, hv⟩ := card_eq_one.1 h1
      obtain ⟨A, B, c, d, h⟩ := IH v (by rw [hv]; exact mem_singleton_self v)
      exact dir_one col hcol hu hv h
    · have : #(T.gch' u) ≠ 0 := fun h => h0 (card_eq_zero.1 h)
      exact dir_many col hcol hu (by omega) IH

end RTree

/-- The recursive construction of Lemma `direction` over `G` (l.452–499, 517–522), with the
potential `4 p(c, d)` and the guaranteed savings, in quarter units: for `u ∈ G`,
`4 f_u + 4 p(c_u, d_u) + Σ savings ≤ Σ (4 C_w + 9 [w terminal])` over `G ∩ desc u`, where
`f_u = A + B - |desc u|`. Terminal vertices, and vertices whose only `G`-child is terminal, get
slopes `(1, 1)`. -/
theorem direction_rec (T : RTree V) (col : V → Bool)
    (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) (u : V) (hu : T.InG u) :
    ∃ A B c d : ℕ, Plain T.par col (T.desc u) u A B c d ∧ 1 ≤ c ∧ 1 ≤ d ∧
      (T.gch' u = ∅ → c = 1 ∧ d = 1) ∧ (∀ v, T.gch' u = {v} → T.Term v → c = 1 ∧ d = 1) ∧
      4 * (A + B) + pot4 c d +
          ∑ w ∈ (T.desc u).filter (fun w => T.InG w ∧ ¬ T.Term w), T.sv4 w ≤
        4 * #(T.desc u) +
          ∑ w ∈ (T.desc u).filter T.InG, (4 * T.cw w + if T.Term w then 9 else 0) := by
  obtain ⟨A, B, c, d, h1, h2, h3, h4, h5, h6, -⟩ := RTree.dir_aux (T := T) col hcol _ u rfl hu
  exact ⟨A, B, c, d, h1, h2, h3, h4, h5, h6⟩

namespace RTree

variable {T : RTree V}

theorem desc_root : T.desc T.root = univ := by
  refine eq_univ_of_forall fun v => mem_desc.2 ?_
  induction h : T.key v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    by_cases hv : v = T.root
    · exact ⟨0, hv⟩
    · obtain ⟨n, hn⟩ := ih _ (h ▸ T.key_lt v hv) (T.par v) rfl
      exact ⟨n + 1, by rw [Function.iterate_succ_apply, hn]⟩

theorem inG_of_inP {w : V} (h : T.InP w) : T.InG w :=
  let ⟨x, hx, _⟩ := h; ⟨x, hx⟩

theorem inP_of_ce {w c : V} (hc : c ∈ T.ce w) : T.InP w := by
  obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 (mem_ce.1 hc).2.1
  exact ⟨y, mem_biUnion.2 ⟨c, (mem_ce.1 hc).1, hy⟩, ch_empty_of_ch_ce (mem_ce.1 hc).2.2 hy⟩

theorem inP_of_term {v : V} (h : T.Term v) : T.InP v :=
  let ⟨_, hc⟩ := ce_nonempty h.1 h.2; inP_of_ce hc

theorem par_par_of_gch {w x : V} (h : x ∈ T.gch w) : T.par (T.par x) = w := by
  obtain ⟨y, hy, hx⟩ := mem_biUnion.1 h
  rw [(mem_ch.1 hx).2, (mem_ch.1 hy).2]

theorem gc_filter (w : V) {c : V} (hc : c ∈ T.ce w) :
    (T.gc w).filter (T.par · = c) = T.ch c := by
  ext y
  simp only [mem_filter, mem_gc]
  constructor
  · rintro ⟨⟨c', -, hy⟩, rfl⟩
    exact mem_ch.2 ⟨(mem_ch.1 hy).1, rfl⟩
  · intro hy
    exact ⟨⟨c, hc, hy⟩, (mem_ch.1 hy).2⟩

theorem two_ce_le (w : V) : 2 * #(T.ce w) ≤ #(T.gc w) + nSingle T.par (T.ce w) (T.gc w) := by
  have e1 : #(T.gc w) = ∑ c ∈ T.ce w, #(T.ch c) :=
    card_biUnion fun c _ c' _ hcc' => disjoint_left.2 fun v h1 h2 =>
      hcc' (by rw [← (mem_ch.1 h1).2, (mem_ch.1 h2).2])
  have e2 : nSingle T.par (T.ce w) (T.gc w) = ∑ c ∈ T.ce w, if #(T.ch c) = 1 then 1 else 0 := by
    rw [nSingle, card_filter]
    exact sum_congr rfl fun c hc => by rw [gc_filter w hc]
  rw [e1, e2, ← sum_add_distrib, card_eq_sum_ones, mul_sum, mul_one]
  refine sum_le_sum fun c hc => ?_
  have := card_pos.2 (nonempty_iff_ne_empty.2 (mem_ce.1 hc).2.1)
  split_ifs <;> omega

theorem cw_bound (w : V) :
    76 * T.cw w ≤ 20 * (#(T.ce w) + #(T.gc w)) + (if T.InP w then 72 else 0) := by
  have hr : nSingle T.par (T.ce w) (T.gc w) ≤ #(T.ce w) := card_filter_le _ _
  have hb := bush_arith hr (two_ce_le w)
  have hPD := card_ce_le_gc (T := T) w
  have hC : T.cw w ≤ #(T.ce w) := Nat.sub_le _ _
  have e : T.cw w = bC #(T.ce w) (nSingle T.par (T.ce w) (T.gc w)) := rfl
  split_ifs with hP
  · omega
  · have h0 : #(T.ce w) = 0 :=
      card_eq_zero.2 (eq_empty_of_forall_notMem fun c hc => hP (inP_of_ce hc))
    omega

theorem sum_G_le : ∀ n u, #(T.desc u) = n →
    ∑ w ∈ (T.desc u).filter T.InG, (#(T.ce w) + #(T.gc w) + 1) ≤ #(T.desc u) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hn
    rw [sum_desc_split u _ (fun w h => h), card_desc, card_bushSet]
    have : ∑ x ∈ T.gch' u, ∑ w ∈ (T.desc x).filter T.InG, (#(T.ce w) + #(T.gc w) + 1) ≤
        ∑ x ∈ T.gch' u, #(T.desc x) :=
      sum_le_sum fun x hx => ih _ (hn ▸ card_desc_ch_lt (mem_gch'.1 hx).1) x rfl
    split_ifs <;> omega

theorem sv4_bound (w : V) :
    48 * T.lAsg w ≤ 19 * T.sv4 w +
      (if 0 < T.lAsg w ∧ (T.InP w ∨ #(T.gch' w) ≤ 1) then 76 else 0) + 20 := by
  have hs : T.sv4 w = (5 * T.lAsg w - 10) + if T.Hi w then 4 else 0 := rfl
  rw [hs]
  by_cases hl : 0 < T.lAsg w
  · by_cases hHi : T.Hi w
    · rw [if_pos hHi]; split_ifs <;> omega
    · have : T.InP w ∨ #(T.gch' w) ≤ 1 := by
        by_contra h
        rw [not_or, not_le] at h
        exact hHi ⟨h.1, by omega, hl⟩
      rw [if_neg hHi, if_pos ⟨hl, this⟩]
      omega
  · split_ifs <;> omega

theorem no_exc_child {w : V} (hP : ¬ T.InP w) :
    ((T.gch' w).filter fun x => T.Exc x ∧ ∃ v ∈ T.gch' x, T.Term v) = ∅ := by
  refine filter_eq_empty_iff.2 fun x hx hE => ?_
  obtain ⟨y, hy⟩ := card_pos.1 hE.1.2.2
  exact hP ⟨y, mem_biUnion.2 ⟨x, (mem_gch'.1 hx).1, (mem_lf.1 hy).1⟩, (mem_lf.1 hy).2⟩

theorem ul_facts {w : V} (hP : ¬ T.InP w) (h1 : #(T.gch' w) = 1) (hl : 0 < T.lAsg w) :
    #(T.ch w) = 1 ∧ ∃ x ∈ T.gch w, T.ch x ≠ ∅ ∧ ¬ T.InG x := by
  unfold lAsg at hl
  rw [no_exc_child hP, card_empty, add_zero] at hl
  have hE : ¬ T.Exc w := fun h => by rw [if_pos h] at hl; exact lt_irrefl _ hl
  rw [if_neg hE] at hl
  have hlf : T.lf w = ∅ := by
    by_contra h
    exact hE ⟨hP, h1, card_pos.2 (nonempty_iff_ne_empty.2 h)⟩
  have hsub : T.ch w ⊆ T.gch' w := fun x hx => by
    rcases ch_cases hx with h | h | h
    · rw [hlf] at h; simp at h
    · exact absurd (inP_of_ce h) hP
    · exact h
  refine ⟨le_antisymm (h1 ▸ card_le_card hsub) ?_, ?_⟩
  · rw [← h1]; exact card_filter_le _ _
  · obtain ⟨v, hv⟩ := card_pos.1 hl
    obtain ⟨hvm, hvt⟩ := mem_filter.1 hv
    obtain ⟨x, hx⟩ := ce_nonempty hvt.1 hvt.2
    exact ⟨x, mem_biUnion.2 ⟨v, (mem_gch'.1 hvm).1, (mem_ce.1 hx).1⟩, (mem_ce.1 hx).2.1,
      (mem_ce.1 hx).2.2⟩

theorem term_le_lAsg (hleaf : #(T.ch T.root) = 1) (hg : ∀ c ∈ T.ch T.root, T.InG c) :
    #(univ.filter T.Term) ≤ ∑ w ∈ univ.filter (fun w => T.InG w ∧ ¬ T.Term w), T.lAsg w := by
  obtain ⟨c0, hc0⟩ := card_eq_one.1 hleaf
  have hc0m : c0 ∈ T.ch T.root := by rw [hc0]; exact mem_singleton_self _
  let S : V → Finset V := fun w => (if T.Exc w then ∅ else (T.gch' w).filter T.Term) ∪
    ((T.gch' w).filter fun u => T.Exc u ∧ ∃ v ∈ T.gch' u, T.Term v).biUnion
      fun u => (T.gch' u).filter T.Term
  have hS : ∀ w, #(S w) ≤ T.lAsg w := fun w => by
    refine (card_union_le _ _).trans ?_
    have h2 : #(((T.gch' w).filter fun u => T.Exc u ∧ ∃ v ∈ T.gch' u, T.Term v).biUnion
        fun u => (T.gch' u).filter T.Term) ≤
        #((T.gch' w).filter fun u => T.Exc u ∧ ∃ v ∈ T.gch' u, T.Term v) := by
      refine card_biUnion_le.trans ?_
      rw [card_eq_sum_ones ((T.gch' w).filter fun u => T.Exc u ∧ ∃ v ∈ T.gch' u, T.Term v)]
      refine sum_le_sum fun u hu => ?_
      exact (card_filter_le _ _).trans (mem_filter.1 hu).2.1.2.1.le
    unfold lAsg
    split_ifs
    · rw [card_empty]; omega
    · omega
  have hcov : univ.filter T.Term ⊆ (univ.filter fun w => T.InG w ∧ ¬ T.Term w).biUnion S := by
    intro v hv
    have hvT := (mem_filter.1 hv).2
    have hvr : v ≠ T.root := fun h => by
      have := hvT.2; rw [h] at this
      have hm : c0 ∈ T.gch' T.root := mem_gch'.2 ⟨hc0m, hg c0 hc0m⟩
      rw [this] at hm; simp at hm
    obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 (ch_ne_of_inG hvT.1)
    have hvch : v ∈ T.ch (T.par v) := mem_ch.2 ⟨hvr, rfl⟩
    have hvg : v ∈ T.gch' (T.par v) := mem_gch'.2 ⟨hvch, hvT.1⟩
    have hpG : T.InG (T.par v) := ⟨y, mem_biUnion.2 ⟨v, hvch, hy⟩⟩
    have hpN : ¬ T.Term (T.par v) := fun h => by rw [h.2] at hvg; simp at hvg
    rw [mem_biUnion]
    by_cases hE : T.Exc (T.par v)
    · have hpr : T.par v ≠ T.root := fun h => by
        obtain ⟨z, hz⟩ := card_pos.1 hE.2.2
        rw [h, mem_lf, hc0, mem_singleton] at hz
        exact ch_ne_of_inG (hg c0 hc0m) (hz.1 ▸ hz.2)
      have hpch : T.par v ∈ T.ch (T.par (T.par v)) := mem_ch.2 ⟨hpr, rfl⟩
      have hpg : T.par v ∈ T.gch' (T.par (T.par v)) := mem_gch'.2 ⟨hpch, hpG⟩
      refine ⟨T.par (T.par v), mem_filter.2 ⟨mem_univ _,
        ⟨v, mem_biUnion.2 ⟨T.par v, hpch, hvch⟩⟩, fun h => ?_⟩, ?_⟩
      · rw [h.2] at hpg; simp at hpg
      · refine mem_union_right _ (mem_biUnion.2 ⟨T.par v, ?_, mem_filter.2 ⟨hvg, hvT⟩⟩)
        exact mem_filter.2 ⟨hpg, hE, v, hvg, hvT⟩
    · refine ⟨T.par v, mem_filter.2 ⟨mem_univ _, hpG, hpN⟩, mem_union_left _ ?_⟩
      show v ∈ (if T.Exc (T.par v) then ∅ else (T.gch' (T.par v)).filter T.Term)
      rw [if_neg hE]
      exact mem_filter.2 ⟨hvg, hvT⟩
  exact (card_le_card hcov).trans (card_biUnion_le.trans (sum_le_sum fun w _ => hS w))

theorem miss_card :
    #((univ.filter fun w => T.InG w ∧ ¬ T.Term w).filter
        fun w => 0 < T.lAsg w ∧ (T.InP w ∨ #(T.gch' w) ≤ 1)) ≤
      #((univ.filter T.InP).filter fun w => ¬ T.Term w) +
        #(univ.filter fun w => ¬ T.InP w ∧ #(T.gch' w) = 1 ∧ 0 < T.lAsg w) := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro w hw
  simp only [mem_filter, mem_univ, true_and, mem_union] at hw ⊢
  obtain ⟨⟨hG, hT⟩, hl, h⟩ := hw
  by_cases hP : T.InP w
  · exact Or.inl ⟨hP, hT⟩
  · right
    refine ⟨hP, ?_, hl⟩
    have h1 : #(T.gch' w) ≤ 1 := h.resolve_left hP
    have : 0 < #(T.gch' w) := card_pos.2 (nonempty_iff_ne_empty.2 fun h => hT ⟨hG, h⟩)
    omega

theorem exists_match : ∃ M : Finset (V × V), T.LinkMatching M ∧
    #(univ.filter T.InP) + #(univ.filter fun w => ¬ T.InP w ∧ #(T.gch' w) = 1 ∧ 0 < T.lAsg w) ≤
      #M := by
  let f : V → V := fun w => if h : T.InP w then h.choose else w
  let g : V → V := fun w => if h : ∃ x ∈ T.gch w, T.ch x ≠ ∅ ∧ ¬ T.InG x then h.choose else w
  let Ps := univ.filter T.InP
  let Us := univ.filter fun w => ¬ T.InP w ∧ #(T.gch' w) = 1 ∧ 0 < T.lAsg w
  have hf : ∀ w, T.InP w → f w ∈ T.gch w ∧ T.ch (f w) = ∅ := fun w h => by
    simp only [f, dif_pos h]; exact h.choose_spec
  have hg : ∀ w ∈ Us, #(T.ch w) = 1 ∧ g w ∈ T.gch w ∧ T.ch (g w) ≠ ∅ ∧ ¬ T.InG (g w) :=
    fun w hw => by
      obtain ⟨hP, h1, hl⟩ := (mem_filter.1 hw).2
      obtain ⟨hc, hx⟩ := ul_facts hP h1 hl
      simp only [g, dif_pos hx]; exact ⟨hc, hx.choose_spec⟩
  let M := Ps.image (fun w => (w, f w)) ∪ Us.image (fun w => (w, g w))
  have hQ : ∀ l ∈ M, l.2 ∈ T.gch l.1 ∧ ¬ T.InG l.2 ∧ T.InG l.1 ∧
      ((T.InP l.1 ∧ T.ch l.2 = ∅ ∧ l.2 = f l.1) ∨
        (¬ T.InP l.1 ∧ #(T.ch l.1) = 1 ∧ l.2 = g l.1)) := by
    intro l hl
    rcases mem_union.1 hl with h | h
    · obtain ⟨w, hw, rfl⟩ := mem_image.1 h
      have hP := (mem_filter.1 hw).2
      obtain ⟨h1, h2⟩ := hf w hP
      exact ⟨h1, not_inG_of_ch_empty h2, ⟨_, h1⟩, Or.inl ⟨hP, h2, rfl⟩⟩
    · obtain ⟨w, hw, rfl⟩ := mem_image.1 h
      obtain ⟨h1, h2, -, h4⟩ := hg w hw
      exact ⟨h2, h4, ⟨_, h2⟩, Or.inr ⟨(mem_filter.1 hw).2.1, h1, rfl⟩⟩
  refine ⟨M, ⟨fun l hl => (hQ l hl).1, fun l hl => ?_, fun l hl l' hl' h => ?_,
    fun l hl l' hl' h => ?_, fun l hl l' hl' h => ?_⟩, ?_⟩
  · rcases (hQ l hl).2.2.2 with h | h
    · exact Or.inr h.2.1
    · exact Or.inl h.2.1
  · refine Prod.ext h ?_
    rcases (hQ l hl).2.2.2 with h1 | h1 <;> rcases (hQ l' hl').2.2.2 with h2 | h2
    · rw [h1.2.2, h2.2.2, h]
    · exact absurd (h ▸ h1.1) h2.1
    · exact absurd (h ▸ h2.1) h1.1
    · rw [h1.2.2, h2.2.2, h]
  · refine Prod.ext ?_ h
    rw [← par_par_of_gch (hQ l hl).1, ← par_par_of_gch (hQ l' hl').1, h]
  · exact (hQ l' hl').2.1 (h ▸ (hQ l hl).2.2.1)
  · have hd : Disjoint (Ps.image fun w => (w, f w)) (Us.image fun w => (w, g w)) := by
      refine disjoint_left.2 fun l h1 h2 => ?_
      obtain ⟨w, hw, rfl⟩ := mem_image.1 h1
      obtain ⟨w', hw', e⟩ := mem_image.1 h2
      obtain ⟨rfl, -⟩ := Prod.mk.inj e
      exact (mem_filter.1 hw').2.1 (mem_filter.1 hw).2
    rw [card_union_of_disjoint hd, card_image_of_injective _ fun a b h => (Prod.mk.inj h).1,
      card_image_of_injective _ fun a b h => (Prod.mk.inj h).1]

end RTree

/-- Lemma `direction` (for `g ≥ 2`), together with the matching it uses: the cost
`f = LA + LB - |V|` satisfies `76 f ≤ 20 (m + 1) + 175 ν - 247`. -/
theorem direction (T : RTree V) (hleaf : #(T.ch T.root) = 1) (hg : ∀ c ∈ T.ch T.root, T.InG c)
    (col : V → Bool) (hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v) :
    ∃ M : Finset (V × V), T.LinkMatching M ∧ ∃ (pos : V → ℕ) (LA LB : ℕ),
      Fits T.par col univ T.root ∅ LA LB pos ∧
      76 * (LA + LB) + 247 ≤ 96 * Fintype.card V + 175 * #M := by
  obtain ⟨c0, hc0⟩ := card_eq_one.1 hleaf
  have hc0m : c0 ∈ T.ch T.root := by rw [hc0]; exact mem_singleton_self _
  have hroot : T.InG T.root := by
    obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 (RTree.ch_ne_of_inG (hg c0 hc0m))
    exact ⟨y, mem_biUnion.2 ⟨c0, hc0m, hy⟩⟩
  obtain ⟨A, B, c, d, hpl, hc, hd, -, -, hineq⟩ := direction_rec T col hcol T.root hroot
  obtain ⟨M, hM, hMc⟩ := RTree.exists_match (T := T)
  obtain ⟨pos, hpos⟩ := hpl ∅
  rw [card_empty, mul_zero, mul_zero, add_zero, add_zero, RTree.desc_root] at hpos
  refine ⟨M, hM, pos, A, B, hpos, ?_⟩
  rw [RTree.desc_root] at hineq
  have hpot : 13 ≤ pot4 c d := by
    unfold pot4 gam4
    split_ifs <;> omega
  have eGT : (univ.filter T.InG).filter T.Term = univ.filter T.Term := by
    ext v; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have eGP : (univ.filter T.InG).filter T.InP = univ.filter T.InP := by
    ext v; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨RTree.inG_of_inP h, h⟩⟩
  have ePT : (univ.filter T.InP).filter T.Term = univ.filter T.Term := by
    ext v; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨RTree.inP_of_term h, h⟩⟩
  have eGN : (univ.filter T.InG).filter (fun w => ¬ T.Term w) =
      univ.filter fun w => T.InG w ∧ ¬ T.Term w := filter_filter _ _ _
  have hz : #(univ.filter T.Term) + #(univ.filter fun w => T.InG w ∧ ¬ T.Term w) =
      #(univ.filter T.InG) := by
    rw [← eGT, ← eGN]; exact card_filter_add_card_filter_not _
  have hp : #(univ.filter T.Term) + #((univ.filter T.InP).filter fun w => ¬ T.Term w) =
      #(univ.filter T.InP) := by
    rw [← ePT]; exact card_filter_add_card_filter_not _
  have e1 : ∑ w ∈ univ.filter T.InG, (4 * T.cw w + if T.Term w then 9 else 0) =
      4 * ∑ w ∈ univ.filter T.InG, T.cw w + 9 * #(univ.filter T.Term) := by
    rw [sum_add_distrib, ← mul_sum, ← sum_filter, eGT, sum_const, smul_eq_mul]
    ring
  rw [e1, card_univ] at hineq
  have h2 := sum_le_sum fun w (_ : w ∈ univ.filter fun w => T.InG w ∧ ¬ T.Term w) =>
    RTree.sv4_bound (T := T) w
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul] at h2
  have h4 := RTree.term_le_lAsg hleaf hg
  have h3 := RTree.miss_card (T := T)
  have h5 := sum_le_sum fun w (_ : w ∈ univ.filter T.InG) => RTree.cw_bound (T := T) w
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter, eGP, sum_const, smul_eq_mul] at h5
  have h6 := RTree.sum_G_le (T := T) _ T.root rfl
  rw [RTree.desc_root, sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_univ] at h6
  omega

end Direction

/-! ## From positions to labellings, and the main theorem -/

section Final

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
/-- Reflecting the second side turns distinct sums into distinct differences. -/
theorem labelling_of_pos (T : RTree V)
    (hE : ∀ u v, G.Adj u v → (u ≠ T.root ∧ T.par u = v) ∨ (v ≠ T.root ∧ T.par v = u))
    (A : Finset V) (hA : ∀ u v, G.Adj u v → (u ∈ A ↔ v ∉ A)) (pos : V → ℕ) (LA LB : ℕ)
    (hinj : ∀ v w, (v ∈ A ↔ w ∈ A) → pos v = pos w → v = w)
    (hLA : ∀ v ∈ A, pos v < LA) (hLB : ∀ v, v ∉ A → pos v < LB)
    (hsum : ∀ v w, v ≠ T.root → w ≠ T.root →
      pos v + pos (T.par v) = pos w + pos (T.par w) → v = w) :
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v + 1 ≤ LA + LB) ∧
      Set.InjOn (edgeLen f) G.edgeSet ∧ ∀ u ∈ A, ∀ v, v ∉ A → f u < f v := by
  let f : V → ℕ := fun v => if v ∈ A then pos v else LA + LB - 1 - pos v
  have key : ∀ u v, G.Adj u v → u ∈ A →
      Int.natAbs ((f u : ℤ) - f v) = LA + LB - 1 - (pos u + pos v) := by
    intro u v huv hu
    have hv := (hA u v huv).1 hu
    have h1 := hLA u hu
    have h2 := hLB v hv
    simp only [f, if_pos hu, if_neg hv]
    omega
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro v w h
    by_cases hv : v ∈ A <;> by_cases hw : w ∈ A <;>
      simp only [f, hv, hw, if_true, if_false] at h
    · exact hinj v w (by tauto) h
    · have := hLA v hv; have := hLB w hw; omega
    · have := hLA w hw; have := hLB v hv; omega
    · have := hLB v hv; have := hLB w hw
      exact hinj v w (by tauto) (by omega)
  · intro v
    by_cases hv : v ∈ A
    · have := hLA v hv; simp only [f, if_pos hv]; omega
    · have := hLB v hv; simp only [f, if_neg hv]; omega
  · apply injOn_edgeLen
    -- orient each edge with its first endpoint in `A`
    have hor : ∀ u v, G.Adj u v → ∃ a b, a ∈ A ∧ G.Adj a b ∧ s(u, v) = s(a, b) ∧
        Int.natAbs ((f u : ℤ) - f v) = Int.natAbs ((f a : ℤ) - f b) := by
      intro u v huv
      by_cases hu : u ∈ A
      · exact ⟨u, v, hu, huv, rfl, rfl⟩
      · refine ⟨v, u, by have := hA u v huv; tauto, huv.symm, Sym2.eq_swap, by omega⟩
    have hchild : ∀ a b, G.Adj a b → ∃ c, c ≠ T.root ∧ s(a, b) = s(c, T.par c) ∧
        pos a + pos b = pos c + pos (T.par c) := by
      intro a b hab
      rcases hE a b hab with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
      · exact ⟨a, ha, rfl, rfl⟩
      · exact ⟨b, hb, Sym2.eq_swap, by omega⟩
    intro u v u' v' huv hu'v' hlen
    obtain ⟨a1, b1, ha1, hab1, he1, hl1⟩ := hor u v huv
    obtain ⟨a2, b2, ha2, hab2, he2, hl2⟩ := hor u' v' hu'v'
    rw [he1, he2]
    rw [hl1, hl2, key a1 b1 hab1 ha1, key a2 b2 hab2 ha2] at hlen
    have hb1 := (hA a1 b1 hab1).1 ha1
    have hb2 := (hA a2 b2 hab2).1 ha2
    have := hLA a1 ha1; have := hLA a2 ha2; have := hLB b1 hb1; have := hLB b2 hb2
    obtain ⟨c1, hc1, hce1, hcs1⟩ := hchild a1 b1 hab1
    obtain ⟨c2, hc2, hce2, hcs2⟩ := hchild a2 b2 hab2
    rw [hce1, hce2, hsum c1 c2 hc1 hc2 (by omega)]
  · intro u hu v hv
    have := hLA u hu; have := hLB v hv
    simp only [f, if_pos hu, if_neg hv]
    omega

omit [DecidableRel G.Adj] in
/-- A tree rooted at `r`, as an `RTree` whose parent edges are exactly the edges of `G`. -/
theorem exists_rtree (hT : G.IsTree) (r : V) :
    ∃ T : RTree V, T.root = r ∧ (∀ v, v ≠ r → G.Adj v (T.par v)) ∧
      ∀ u v, G.Adj u v → (u ≠ r ∧ T.par u = v) ∨ (v ≠ r ∧ T.par v = u) := by
  obtain ⟨par, k, -, hpr, hi, -, hiii⟩ := tree_key hT r
  exact ⟨⟨r, par, k, hpr, fun v hv => (hi v hv).2⟩, rfl, fun v hv => (hi v hv).1, hiii⟩

/-- If the child of the leaf root has no grandchild, one colour class has one vertex. -/
theorem star_of_not_inG (T : RTree V) (hleaf : #(T.ch T.root) = 1) {c : V}
    (hc : c ∈ T.ch T.root) (hnot : ¬ T.InG c) (A : Finset V)
    (hA : ∀ v, v ≠ T.root → (T.par v ∈ A ↔ v ∉ A)) : #A ≤ 1 ∨ #Aᶜ ≤ 1 := by
  obtain ⟨c', hc'⟩ := card_eq_one.1 hleaf
  have hcc : c = c' := by rw [hc'] at hc; exact mem_singleton.1 hc
  subst hcc
  have hcr : c ≠ T.root ∧ T.par c = T.root := by simpa [RTree.ch] using hc
  have claim : ∀ n, ∀ v, T.key v = n → v = T.root ∨ v = c ∨ T.par v = c := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv
      by_cases hvr : v = T.root
      · exact Or.inl hvr
      · have hlt := T.key_lt v hvr
        rcases ih _ (hv ▸ hlt) (T.par v) rfl with h | h | h
        · right; left
          have : v ∈ T.ch T.root := by simp [RTree.ch, hvr, h]
          rw [hc'] at this; exact mem_singleton.1 this
        · exact Or.inr (Or.inr h)
        · exfalso; apply hnot
          have hpv : T.par v ≠ T.root := by
            intro h'; rw [h', T.par_root] at h; exact hcr.1 h.symm
          refine ⟨v, mem_biUnion.2 ⟨T.par v, ?_, ?_⟩⟩
          · simp [RTree.ch, hpv, h]
          · simp [RTree.ch, hvr]
  have hall : ∀ v, v = T.root ∨ v = c ∨ T.par v = c := fun v => claim _ v rfl
  have hcA := hA c hcr.1
  rw [hcr.2] at hcA
  by_cases hrA : T.root ∈ A
  · right
    refine card_le_one.2 fun v hv w hw => ?_
    have key : ∀ x, x ∉ A → x = c := by
      intro x hx
      rcases hall x with h | h | h
      · exact absurd (h ▸ hrA) hx
      · exact h
      · have hxr : x ≠ T.root := fun h' => hx (h' ▸ hrA)
        have := hA x hxr
        rw [h] at this
        exact absurd (this.2 hx) (hcA.1 hrA)
    rw [key v (mem_compl.1 hv), key w (mem_compl.1 hw)]
  · left
    refine card_le_one.2 fun v hv w hw => ?_
    have key : ∀ x, x ∈ A → x = c := by
      intro x hx
      rcases hall x with h | h | h
      · exact absurd (h ▸ hx) hrA
      · exact h
      · have hxr : x ≠ T.root := fun h' => hrA (h' ▸ hx)
        have := hA x hxr
        rw [h] at this
        have hcA' : c ∈ A := by by_contra h'; exact hrA (hcA.2 h')
        exact absurd hx (this.1 hcA')
    rw [key v hv, key w hw]

/-- The new bound, for trees whose classes both have at least two vertices. -/
theorem improved (hT : G.IsTree) (A : Finset V) (hA : ∀ u v, G.Adj u v → (u ∈ A ↔ v ∉ A))
    (hm : 3 ≤ #G.edgeFinset) (ha : 2 ≤ #A) (ha' : 2 ≤ #Aᶜ) :
    ∃ f : V → ℕ, Function.Injective f ∧
      (∀ v, f v ≤ #G.edgeFinset + (65 * #G.edgeFinset - 134) / 142) ∧
      Set.InjOn (edgeLen f) G.edgeSet ∧
      ((∀ u ∈ A, ∀ v, v ∉ A → f u < f v) ∨ (∀ u ∈ A, ∀ v, v ∉ A → f v < f u)) := by
  have hN : #G.edgeFinset + 1 = Fintype.card V := hT.card_edgeFinset
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨r, hr⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨T, rfl, hadj, hE⟩ := exists_rtree hT r
  have hch : T.ch T.root = G.neighborFinset T.root := by
    ext v
    simp only [RTree.ch, mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hv, hpv⟩; exact hpv ▸ (hadj v hv).symm
    · intro h
      rcases hE _ _ h with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact absurd rfl h1
      · exact ⟨h1, h2⟩
  have hleaf : #(T.ch T.root) = 1 := by rw [hch, SimpleGraph.card_neighborFinset_eq_degree, hr]
  have hAT : ∀ v, v ≠ T.root → (T.par v ∈ A ↔ v ∉ A) := fun v hv => by
    have := hA v (T.par v) (hadj v hv); tauto
  have hg : ∀ c ∈ T.ch T.root, T.InG c := by
    intro c hc
    by_contra hnot
    rcases star_of_not_inG T hleaf hc hnot A hAT with h | h <;> omega
  let col : V → Bool := fun v => decide (v ∈ A)
  have hcol : ∀ v, v ≠ T.root → col (T.par v) ≠ col v := by
    intro v hv
    have := hAT v hv
    simp only [col, ne_eq, decide_eq_decide]
    tauto
  obtain ⟨M, hM, pos, LA, LB, hfit, hcost⟩ := direction T hleaf hg col hcol
  have hAcT : ∀ v, v ≠ T.root → (T.par v ∈ Aᶜ ↔ v ∉ Aᶜ) := fun v hv => by
    simp only [mem_compl]; have := hAT v hv; tauto
  obtain ⟨p1, X1, Y1, i1, l1, m1, s1, c1⟩ := queue T hleaf A hAT hM
  obtain ⟨p2, X2, Y2, i2, l2, m2, s2, c2⟩ := queue T hleaf Aᶜ hAcT hM
  have hAc : #A + #Aᶜ = Fintype.card V := by rw [card_compl]; have := card_le_univ A; omega
  have hMs : #(M.filter (·.1 ∈ A)) + #(M.filter (·.1 ∈ Aᶜ)) = #M := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun l _ h h' => (mem_compl.1 h') h)]
    congr 1
    ext l; simp only [mem_union, mem_filter, mem_compl]; tauto
  have hEA : ∀ u v, G.Adj u v → (u ∈ Aᶜ ↔ v ∉ Aᶜ) := fun u v h => by
    simp only [mem_compl]; have := hA u v h; tauto
  set m := #G.edgeFinset with hm_def
  -- the three constructions; at least one has surplus at most `(65 m - 134) / 142`
  by_cases h1 : X1 + Y1 ≤ m + 1 + (65 * m - 134) / 142
  · obtain ⟨f, hf1, hf2, hf3, hf4⟩ := labelling_of_pos T hE A hA p1 X1 Y1 i1 l1 m1 s1
    exact ⟨f, hf1, fun v => by have := hf2 v; omega, hf3, Or.inl hf4⟩
  by_cases h2 : X2 + Y2 ≤ m + 1 + (65 * m - 134) / 142
  · obtain ⟨f, hf1, hf2, hf3, hf4⟩ := labelling_of_pos T hE Aᶜ hEA p2 X2 Y2 i2 l2 m2 s2
    refine ⟨f, hf1, fun v => by have := hf2 v; omega, hf3, Or.inr fun u hu v hv => ?_⟩
    exact hf4 v (mem_compl.2 hv) u (by simpa using hu)
  -- otherwise the direction construction is good enough
  have hfit' : ∀ v w, (v ∈ A ↔ w ∈ A) → pos v = pos w → v = w := by
    intro v w hvw h
    exact hfit.inj v (mem_univ _) w (mem_univ _) (by simp only [col, decide_eq_decide]; exact hvw) h
  have hsum' := fun v w hv hw h => hfit.sums v (mem_univ _) w (mem_univ _) hv hw h
  have hside : ∀ v, (v ∈ A ↔ T.root ∈ A) → pos v < LA := fun v hv =>
    hfit.lt1 v (mem_univ _) (by simp only [col, decide_eq_decide]; exact hv)
  have hside' : ∀ v, ¬ (v ∈ A ↔ T.root ∈ A) → pos v < LB := fun v hv =>
    hfit.lt2 v (mem_univ _) (by simp only [col, ne_eq, decide_eq_decide]; exact hv)
  have hfin : LA + LB ≤ m + 1 + (65 * m - 134) / 142 := by omega
  by_cases hrA : T.root ∈ A
  · obtain ⟨f, hf1, hf2, hf3, hf4⟩ := labelling_of_pos T hE A hA pos LA LB hfit'
      (fun v hv => hside v (by tauto)) (fun v hv => hside' v (by tauto)) hsum'
    exact ⟨f, hf1, fun v => by have := hf2 v; omega, hf3, Or.inl hf4⟩
  · obtain ⟨f, hf1, hf2, hf3, hf4⟩ := labelling_of_pos T hE Aᶜ hEA pos LA LB
      (fun v w h h' => hfit' v w (by simp only [mem_compl] at h; tauto) h')
      (fun v hv => hside v (by simp only [mem_compl] at hv; tauto))
      (fun v hv => hside' v (by simp only [mem_compl, not_not] at hv; tauto)) hsum'
    refine ⟨f, hf1, fun v => by have := hf2 v; omega, hf3, Or.inr fun u hu v hv => ?_⟩
    exact hf4 v (mem_compl.2 hv) u (by simpa using hu)

/-- **Theorem.** Every finite tree with `m` edges and a bipartition class `A` has an injective
labelling with pairwise distinct edge differences, labels at most `m + F`, where `F = 0` for
`m ≤ 2` and `F = min (a - 1) ⌊(65 m - 134) / 142⌋` otherwise, `a = min |A| |Aᶜ|`; the two
classes receive separated labels. -/
theorem main (hT : G.IsTree) (A : Finset V) (hA : ∀ u v, G.Adj u v → (u ∈ A ↔ v ∉ A)) :
    ∃ f : V → ℕ, Function.Injective f ∧
      (∀ v, f v ≤ #G.edgeFinset + (if #G.edgeFinset ≤ 2 then 0 else
        min (min #A #Aᶜ - 1) ((65 * #G.edgeFinset - 134) / 142))) ∧
      Set.InjOn (edgeLen f) G.edgeSet ∧
      ((∀ u ∈ A, ∀ v, v ∉ A → f u < f v) ∨ (∀ u ∈ A, ∀ v, v ∉ A → f v < f u)) := by
  have hN : #G.edgeFinset + 1 = Fintype.card V := hT.card_edgeFinset
  have hAc : #A + #Aᶜ = Fintype.card V := by rw [card_compl]; have := card_le_univ A; omega
  set m := #G.edgeFinset with hm_def
  rcases Nat.eq_zero_or_pos m with hm0 | hm1
  · -- a single vertex
    refine ⟨fun _ => 0, fun v w _ => ?_, fun v => by simp, fun e he => ?_, Or.inl ?_⟩
    · exact Fintype.card_le_one_iff.1 (by omega) v w
    · exfalso
      have : e ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.2 he
      have : #G.edgeFinset ≠ 0 := card_ne_zero_of_mem this
      omega
    · intro u hu v hv
      exact absurd (Fintype.card_le_one_iff.1 (by omega) u v ▸ hu) hv
  -- both classes are nonempty
  obtain ⟨e, he⟩ := card_pos.1 hm1
  have hcls : 1 ≤ #A ∧ 1 ≤ #Aᶜ := by
    rw [SimpleGraph.mem_edgeFinset] at he
    revert he
    refine Sym2.ind (fun u0 v0 h => ?_) e
    rw [SimpleGraph.mem_edgeSet] at h
    have := hA u0 v0 h
    by_cases hu0 : u0 ∈ A
    · exact ⟨card_pos.2 ⟨u0, hu0⟩, card_pos.2 ⟨v0, mem_compl.2 (this.1 hu0)⟩⟩
    · exact ⟨card_pos.2 ⟨v0, by tauto⟩, card_pos.2 ⟨u0, mem_compl.2 hu0⟩⟩
  have hAc' : ∀ u v, G.Adj u v → (u ∈ Aᶜ ↔ v ∉ Aᶜ) := fun u v h => by
    simp only [mem_compl]; have := hA u v h; tauto
  -- the half-surplus bound with the smaller class
  have half : ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ m + min #A #Aᶜ - 1) ∧
      Set.InjOn (edgeLen f) G.edgeSet ∧
      ((∀ u ∈ A, ∀ v, v ∉ A → f u < f v) ∨ (∀ u ∈ A, ∀ v, v ∉ A → f v < f u)) := by
    rcases le_total #A #Aᶜ with h | h
    · obtain ⟨f, h1, h2, h3, h4, h5⟩ := halfSurplus hT A hA hm1
      refine ⟨f, h1, fun v => (h2 v).trans (by omega), injOn_edgeLen h3, Or.inl ?_⟩
      intro u hu v hv
      have : f u ∈ range #A := h4 ▸ mem_image_of_mem f hu
      have := h5 v hv
      simp only [mem_range] at *
      omega
    · obtain ⟨f, h1, h2, h3, h4, h5⟩ := halfSurplus hT Aᶜ hAc' hm1
      refine ⟨f, h1, fun v => (h2 v).trans (by omega), injOn_edgeLen h3, Or.inr ?_⟩
      intro u hu v hv
      have : f v ∈ range #Aᶜ := h4 ▸ mem_image_of_mem f (mem_compl.2 hv)
      have := h5 u (by simpa using hu)
      simp only [mem_range] at *
      omega
  by_cases hsmall : m ≤ 2 ∨ min #A #Aᶜ - 1 ≤ (65 * m - 134) / 142
  · obtain ⟨f, h1, h2, h3, h4⟩ := half
    refine ⟨f, h1, fun v => ?_, h3, h4⟩
    have := h2 v
    split_ifs with h
    · omega
    · omega
  · simp only [not_or, not_le] at hsmall
    obtain ⟨hm3, hlt⟩ := hsmall
    obtain ⟨f, h1, h2, h3, h4⟩ := improved hT A hA (by omega) (by omega) (by omega)
    refine ⟨f, h1, fun v => ?_, h3, h4⟩
    have := h2 v
    rw [if_neg (by omega)]
    omega

/-- **Corollary.** The theorem for every finite tree, with `a` the size of the smaller colour
class of a proper 2-colouring. -/
theorem corollary' (hT : G.IsTree) :
    ∃ f : V → ℕ, Function.Injective f ∧
      (∀ v, f v ≤ #G.edgeFinset + (if #G.edgeFinset ≤ 2 then 0 else
        min (min #(univ.filter fun v => hT.coloringTwo v = 0)
                 #(univ.filter fun v => hT.coloringTwo v ≠ 0) - 1)
            ((65 * #G.edgeFinset - 134) / 142))) ∧
      Set.InjOn (edgeLen f) G.edgeSet := by
  set A : Finset V := univ.filter fun v => hT.coloringTwo v = 0 with hAdef
  have hA : ∀ u v, G.Adj u v → (u ∈ A ↔ v ∉ A) := by
    intro u v huv
    have := hT.coloringTwo.valid huv
    simp only [A, mem_filter, mem_univ, true_and]
    revert this
    generalize hT.coloringTwo u = i
    generalize hT.coloringTwo v = j
    fin_cases i <;> fin_cases j <;> simp
  have hc : (univ.filter fun v => hT.coloringTwo v ≠ 0) = Aᶜ := by
    ext v; simp [A]
  obtain ⟨f, h1, h2, h3, -⟩ := main hT A hA
  exact ⟨f, h1, by rw [hc]; exact h2, h3⟩

end Final

end PairedSurplus

#print axioms PairedSurplus.main
#print axioms PairedSurplus.corollary'
