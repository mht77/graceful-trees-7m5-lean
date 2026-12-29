import SFStage

/-!
# Clipped lists (`source-18b/zerolists/proof.tex` Lemmas `chains` and `clips`)
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

namespace Clip

open Scr

/-- **zerolists Lemma `chains`**: steps `-a` or nonnegative multiples of `a`; the sign is
`(-1)^#(-a steps)`. -/
theorem sign_chainA {n a : ℕ} (ha : 1 ≤ a) (ρ : Equiv.Perm (Fin n))
    (hρ : ∀ m, (ρ m : ℕ) + a = m ∨ ((m : ℕ) ≤ ρ m ∧ a ∣ (ρ m : ℕ) - m)) :
    Equiv.Perm.sign ρ = (-1) ^ #(univ.filter fun m => (ρ m : ℕ) + a = m) := by
  classical
  suffices H : ∀ N, ∀ ρ : Equiv.Perm (Fin n),
      (∀ m, (ρ m : ℕ) + a = m ∨ ((m : ℕ) ≤ ρ m ∧ a ∣ (ρ m : ℕ) - m)) →
      (∀ k : Fin n, N ≤ (k : ℕ) → ρ k = k) →
      Equiv.Perm.sign ρ = (-1) ^ #(univ.filter fun m => (ρ m : ℕ) + a = m) from
    H n ρ hρ (fun k hk => absurd k.2 (by omega))
  intro N
  induction N with
  | zero =>
    intro ρ _ hfix
    have : ρ = 1 := Equiv.ext fun k => hfix k (Nat.zero_le _)
    subst this
    rw [Equiv.Perm.sign_one]
    have : (univ.filter fun m : Fin n => ((1 : Equiv.Perm (Fin n)) m : ℕ) + a = m) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro m _
      show ¬ ((m : ℕ) + a = m)
      omega
    rw [this, card_empty, pow_zero]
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
    have hρk0 : (ρ k0 : ℕ) + a = N := by
      rcases hρ k0 with h | h
      · rw [hk0v] at h; exact h
      · exfalso
        have h := h.1
        rw [hk0v] at h
        rcases Nat.eq_or_lt_of_le h with h' | h'
        · exact h0 (Fin.ext h'.symm)
        · have := hfix (ρ k0) h'
          exact h0 (ρ.injective this)
    have hwd : a ∣ N - (w : ℕ) := by
      rcases hρ w with h | h
      · rw [hρw, hk0v] at h; omega
      · rw [hρw, hk0v] at h; exact h.2
    have hwa : (w : ℕ) + a ≤ N := by
      have := Nat.le_of_dvd (by omega) hwd; omega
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
    have hρ'd : ∀ m, (ρ' m : ℕ) + a = m ∨ ((m : ℕ) ≤ ρ' m ∧ a ∣ (ρ' m : ℕ) - m) := by
      intro m
      rw [happ m]
      split_ifs with h1 h2
      · right; rw [h1]; simp
      · right; rw [h2]
        refine ⟨by omega, ?_⟩
        have e : (ρ k0 : ℕ) - (w : ℕ) = (N - (w : ℕ)) - a := by omega
        rw [e]; exact Nat.dvd_sub hwd (dvd_refl a)
      · exact hρ m
    have hfix' : ∀ k : Fin n, N ≤ (k : ℕ) → ρ' k = k := by
      intro k hk
      rw [happ k]
      split_ifs with h1 h2
      · exact h1.symm
      · subst h2; omega
      · rcases Nat.eq_or_lt_of_le hk with h | h
        · exact absurd (Fin.ext h.symm) h1
        · exact hfix k h
    have hcnt : (univ.filter fun m => (ρ m : ℕ) + a = m) =
        insert k0 (univ.filter fun m => (ρ' m : ℕ) + a = m) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      rw [happ x]
      by_cases h1 : x = k0
      · subst h1; simp [hρk0, hk0v]
      · by_cases h2 : x = w
        · subst h2; simp only [h1, if_false, if_true, false_or, hρw, hk0v]; omega
        · simp [h1, h2]
    have hnot : k0 ∉ univ.filter fun m => (ρ' m : ℕ) + a = m := by
      simp [happ]; omega
    rw [hcnt, card_insert_of_notMem hnot, pow_succ, ← ih ρ' hρ'd hfix']
    rw [hρ', Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]
    simp [mul_comm]

theorem dispMS_inv {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    dispMS ρ⁻¹ = (dispMS ρ).map Neg.neg := by
  unfold dispMS
  rw [Multiset.map_map]
  rw [← map_univ_perm (fun m : Fin n => ((ρ⁻¹ m : Fin n) : ℤ) - m) ρ]
  congr 1
  funext k
  simp

/-- Uniform sign for steps `-a` or nonnegative multiples of `a`, and for the reversed steps. -/
theorem chain_ne {n a : ℕ} (ha : 1 ≤ a) {Z : Multiset ℤ}
    (hZ : ∀ x ∈ Z, x = -(a : ℤ) ∨ (0 ≤ x ∧ (a : ℤ) ∣ x)) (ρ0 : Equiv.Perm (Fin n))
    (h0 : dispMS ρ0 = Z) : dispSum n Z ≠ 0 ∧ dispSum n (Z.map Neg.neg) ≠ 0 := by
  classical
  have hu : ∀ ρ : Equiv.Perm (Fin n), dispMS ρ = Z →
      Equiv.Perm.sign ρ = (-1) ^ Multiset.count (-(a : ℤ)) Z := by
    intro ρ hρ
    rw [sign_chainA ha ρ (fun m => ?_)]
    · congr 1
      rw [← hρ]
      exact count_disp ρ _ _ (fun m => by omega)
    · have hm : (ρ m : ℤ) - m ∈ Z := by
        rw [← hρ]; exact Multiset.mem_map_of_mem _ (mem_univ m)
      rcases hZ _ hm with h | ⟨h1, h2⟩
      · left; omega
      · right
        refine ⟨by omega, ?_⟩
        have e : (((ρ m : ℕ) - (m : ℕ) : ℕ) : ℤ) = (ρ m : ℤ) - m := by push_cast [show (m : ℕ) ≤ ρ m by omega]; ring
        rw [← e] at h2
        exact_mod_cast h2
  refine ⟨dispSum_ne_of_uniform ρ0 h0 _ hu, dispSum_ne_of_uniform ρ0⁻¹ (by rw [dispMS_inv, h0])
    ((-1) ^ Multiset.count (-(a : ℤ)) Z)
    fun ρ hρ => ?_⟩
  rw [← Equiv.Perm.sign_inv]
  refine hu _ ?_
  rw [dispMS_inv, hρ, Multiset.map_map]
  simp

/-- A block of `2u + r` sites (`r ≤ u`): classes `< r` carry a triple (steps `2u, -u, -u`), the
others a pair (steps `u, -u`). -/
def mb (u r s : ℕ) : List ℕ :=
  List.range' (s + 2 * u) r ++ (List.range' (s + u + r) (u - r) ++ (List.range' s u ++ List.range' (s + u) r))

def mbs (u : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, s => mb u u s ++ mbs u k (s + 3 * u)

theorem rng2 (s a b : ℕ) : List.range' s (a + b) = List.range' s a ++ List.range' (s + a) b :=
  by rw [List.range'_append_1]

theorem perm_of_mem {l : List ℕ} {s n : ℕ} (hl : l.Nodup) (hlen : l.length = n)
    (hm : ∀ x ∈ l, s ≤ x ∧ x < s + n) : l.Perm (List.range' s n) := by
  classical
  refine List.perm_of_nodup_nodup_toFinset_eq hl List.nodup_range' ?_
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · rw [List.mem_toFinset] at hx ⊢
    rw [List.mem_range'_1]; exact hm x hx
  · rw [List.toFinset_card_of_nodup hl, List.toFinset_card_of_nodup List.nodup_range',
      List.length_range', hlen]

theorem mb_perm {u r : ℕ} (h : r ≤ u) (s : ℕ) : (mb u r s).Perm (List.range' s (2 * u + r)) := by
  refine perm_of_mem ?_ (by simp [mb]; omega) (fun x hx => ?_)
  · simp only [mb, List.nodup_append, List.nodup_range', List.mem_append, List.mem_range'_1, true_and]
    constructorm* _ ∧ _ <;> first | exact List.nodup_range' | (intros; omega)
  · simp only [mb, List.mem_append, List.mem_range'_1] at hx
    omega

theorem dl_mb {u r : ℕ} (h : r ≤ u) (s : ℕ) : (dl (mb u r s) s : Multiset ℤ) =
    Multiset.replicate r (2 * (u : ℤ)) + Multiset.replicate (u - r) (u : ℤ) +
      Multiset.replicate u (-(u : ℤ)) + Multiset.replicate r (-(u : ℤ)) := by
  rw [mb, dl_append, dl_append, dl_append, dl_range', dl_range', dl_range', dl_range']
  simp only [List.length_range', ← Multiset.coe_add, Multiset.coe_replicate]
  have e1 : ((s + 2 * u : ℕ) : ℤ) - s = 2 * u := by push_cast; ring
  have e2 : ((s + u + r : ℕ) : ℤ) - ((s + r : ℕ) : ℤ) = u := by push_cast; ring
  have e3 : ((s : ℕ) : ℤ) - ((s + r + (u - r) : ℕ) : ℤ) = -u := by push_cast [Nat.cast_sub h]; ring
  have e4 : ((s + u : ℕ) : ℤ) - ((s + r + (u - r) + u : ℕ) : ℤ) = -u := by
    push_cast [Nat.cast_sub h]; ring
  rw [e1, e2, e3, e4]
  abel

theorem mbs_perm (u : ℕ) : ∀ (k s : ℕ), (mbs u k s).Perm (List.range' s (k * (3 * u)))
  | 0, s => by simp [mbs]
  | k + 1, s => by
    simp only [mbs]
    have ih := mbs_perm u k (s + 3 * u)
    rw [show (k + 1) * (3 * u) = (2 * u + u) + k * (3 * u) by ring, rng2,
      show s + (2 * u + u) = s + 3 * u by ring]
    exact List.Perm.append (mb_perm le_rfl s) ih

theorem mbs_len (u k s : ℕ) : (mbs u k s).length = k * (3 * u) := by
  rw [(mbs_perm u k s).length_eq, List.length_range']

theorem dl_mbs (u : ℕ) : ∀ (k s : ℕ), (dl (mbs u k s) s : Multiset ℤ) =
    Multiset.replicate (k * u) (2 * (u : ℤ)) + Multiset.replicate (k * u) (-(u : ℤ)) +
      Multiset.replicate (k * u) (-(u : ℤ))
  | 0, s => by simp [mbs, dl]
  | k + 1, s => by
    simp only [mbs]
    rw [dl_append, ← Multiset.coe_add, dl_mb le_rfl, (mb_perm le_rfl s).length_eq, List.length_range',
      show s + (2 * u + u) = s + 3 * u by ring, dl_mbs u k (s + 3 * u)]
    simp only [Nat.sub_self, Multiset.replicate_zero, add_zero]
    rw [show (k + 1) * u = u + k * u by ring]
    simp only [Multiset.replicate_add]
    abel

/-- `r` triples and `p ≥ u` pairs at step `u` fit in `n ≥ 3r + 2p + u` sites. -/
theorem exists_tp {u r p n : ℕ} (hu : 1 ≤ u) (hp : u ≤ p) (hn : 3 * r + 2 * p + u ≤ n) :
    ∃ ρ : Equiv.Perm (Fin n), dispMS ρ =
      Multiset.replicate r (2 * (u : ℤ)) + Multiset.replicate p (u : ℤ) +
        Multiset.replicate (2 * r + p) (-(u : ℤ)) + Multiset.replicate (n - (3 * r + 2 * p)) 0 := by
  classical
  set Q3 := r / u
  set r3 := r % u
  have hr3 : r3 < u := Nat.mod_lt _ (by omega)
  have hr : r = Q3 * u + r3 := by have := Nat.div_add_mod r u; simp only [Q3, r3]; linarith
  set p' := p - (u - r3)
  set Q2 := p' / u
  set r2 := p' % u
  have hr2 : r2 < u := Nat.mod_lt _ (by omega)
  have hp' : p' = Q2 * u + r2 := by have := Nat.div_add_mod p' u; simp only [Q2, r2]; linarith
  set s1 := Q3 * (3 * u)
  set s2 := s1 + (2 * u + r3)
  set s3 := s2 + Q2 * (u + u)
  set s4 := s3 + (u + r2)
  have hs4 : s4 ≤ n := by
    simp only [s4, s3, s2, s1]
    have : Q3 * (3 * u) = 3 * (Q3 * u) := by ring
    have : Q2 * (u + u) = 2 * (Q2 * u) := by ring
    omega
  set m := n - s4
  set L := mbs u Q3 0 ++ (mb u r3 s1 ++ (Scr.blks u u Q2 s2 ++ (Stage.pblk u r2 s3 ++
    List.range' s4 m)))
  have hL : L.Perm (List.range n) := by
    have h4 : List.range' s3 (u + r2 + m) = List.range' s3 (u + r2) ++ List.range' s4 m := rng2 _ _ _
    have h3 : List.range' s2 (Q2 * (u + u) + (u + r2 + m)) =
        List.range' s2 (Q2 * (u + u)) ++ List.range' s3 (u + r2 + m) := rng2 _ _ _
    have h2 : List.range' s1 ((2 * u + r3) + (Q2 * (u + u) + (u + r2 + m))) =
        List.range' s1 (2 * u + r3) ++ List.range' s2 (Q2 * (u + u) + (u + r2 + m)) := rng2 _ _ _
    have h1 : List.range' 0 (s1 + ((2 * u + r3) + (Q2 * (u + u) + (u + r2 + m)))) =
        List.range' 0 s1 ++ List.range' s1 ((2 * u + r3) + (Q2 * (u + u) + (u + r2 + m))) := by
      rw [rng2, zero_add]
    rw [List.range_eq_range', show n = s1 + ((2 * u + r3) + (Q2 * (u + u) + (u + r2 + m))) by omega,
      h1, h2, h3, h4]
    refine List.Perm.append (by simpa using mbs_perm u Q3 0) (List.Perm.append (mb_perm hr3.le _)
      (List.Perm.append (Scr.blks_perm u u Q2 _) (List.Perm.append (Stage.pblk_perm hr2.le _) ?_)))
    rfl
  obtain ⟨ρ0, hρ0⟩ := Scr.exists_perm_of_list hL
  refine ⟨ρ0, ?_⟩
  rw [hρ0]
  have l1 : (mbs u Q3 0).length = s1 := mbs_len u Q3 0
  have l2 : (mb u r3 s1).length = 2 * u + r3 := by rw [(mb_perm hr3.le s1).length_eq, List.length_range']
  have l3 : (Scr.blks u u Q2 s2).length = Q2 * (u + u) := by
    rw [(Scr.blks_perm u u Q2 s2).length_eq, List.length_range']
  have l4 : (Stage.pblk u r2 s3).length = u + r2 := by
    rw [(Stage.pblk_perm hr2.le s3).length_eq, List.length_range']
  simp only [L]
  rw [dl_append, dl_append, dl_append, dl_append, l1, zero_add, l2, l3, l4,
    show s1 + (2 * u + r3) = s2 from rfl, show s2 + Q2 * (u + u) = s3 from rfl,
    show s3 + (u + r2) = s4 from rfl, ← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_add,
    ← Multiset.coe_add, dl_mbs, dl_mb hr3.le, Scr.dl_blks, Stage.dl_pblk hr2.le, Scr.dl_range']
  simp only [Multiset.coe_replicate, sub_self]
  have ep : p = (u - r3) + Q2 * u + r2 := by omega
  have e2 : 2 * r + p = Q3 * u + Q3 * u + u + r3 + Q2 * u + r2 := by omega
  have e0 : n - (3 * r + 2 * p) = (u - r2) + m := by
    have : Q3 * (3 * u) = 3 * (Q3 * u) := by ring
    have : Q2 * (u + u) = 2 * (Q2 * u) := by ring
    simp only [m, s4, s3, s2, s1] at *
    omega
  rw [e0, e2, ep, hr]
  simp only [Multiset.replicate_add]
  abel

theorem listOK_of_fn {d : List ℤ} (f : ℕ → ℤ) (hz : ∀ i < d.length, f i ≤ d.getD i 0)
    (h : dispSum d.length ((List.range d.length).map f : Multiset ℤ) ≠ 0) : ListOK d := by
  refine listOK_of_list (z := (List.range d.length).map f) ?_ (by simpa using h)
  rw [List.forall₂_iff_get]
  refine ⟨by simp, fun i h1 h2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
  have := hz i h2
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at this

theorem map_range'_const {f : ℕ → ℤ} {s m : ℕ} {c : ℤ} (h : ∀ i, s ≤ i → i < s + m → f i = c) :
    (List.range' s m).map f = List.replicate m c := by
  refine List.eq_replicate_iff.2 ⟨by simp, fun b hb => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
  rw [List.mem_range'_1] at hi
  exact h i hi.1 hi.2

theorem range_split4 {n a b c : ℕ} (h : a + b + c ≤ n) : List.range n =
    List.range' 0 a ++ (List.range' a b ++ (List.range' (a + b) (n - (a + b + c)) ++
      List.range' (n - c) c)) := by
  have e : n = a + (b + ((n - (a + b + c)) + c)) := by omega
  rw [List.range_eq_range']
  conv_lhs => rw [e, rng2, rng2, rng2]
  simp only [zero_add]
  rw [show a + b + (n - (a + b + c)) = n - c by omega]

/-- Triples and pairs at step `u`: rows `< 2r + p` at `-u`, then zeros, then `p` rows at `u`,
then `r` rows at `2u`. -/
theorem listOK_tp {d : List ℤ} {u r p : ℕ} (hu : 1 ≤ u) (hp : u ≤ p)
    (hn : 3 * r + 2 * p + u ≤ d.length)
    (hd : ∀ i < d.length, (if i < 2 * r + p then -(u : ℤ) else if i < d.length - (r + p) then 0
      else if i < d.length - r then (u : ℤ) else 2 * u) ≤ d.getD i 0) : ListOK d := by
  set n := d.length
  refine listOK_of_fn _ hd ?_
  obtain ⟨ρ, hρ⟩ := exists_tp (n := n) hu hp hn
  have e : ((List.range n).map (fun i => if i < 2 * r + p then -(u : ℤ) else if i < n - (r + p) then 0
      else if i < n - r then (u : ℤ) else 2 * u) : Multiset ℤ) =
      Multiset.replicate r (2 * (u : ℤ)) + Multiset.replicate p (u : ℤ) +
        Multiset.replicate (2 * r + p) (-(u : ℤ)) + Multiset.replicate (n - (3 * r + 2 * p)) 0 := by
    rw [range_split4 (a := 2 * r + p) (b := n - (3 * r + 2 * p)) (c := r) (by omega),
      List.map_append, List.map_append, List.map_append,
      map_range'_const (c := -(u : ℤ)) (fun i _ h2 => by rw [if_pos (by omega)]),
      map_range'_const (c := 0) (fun i h1 h2 => by rw [if_neg (by omega), if_pos (by omega)]),
      map_range'_const (c := (u : ℤ)) (fun i h1 h2 => by
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]),
      map_range'_const (c := 2 * (u : ℤ)) (fun i h1 h2 => by
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)])]
    simp only [← Multiset.coe_add, Multiset.coe_replicate]
    rw [show n - (2 * r + p + (n - (3 * r + 2 * p)) + r) = p by omega]
    abel
  rw [e]
  refine (chain_ne hu (fun x hx => ?_) ρ hρ).1
  simp only [Multiset.mem_add, Multiset.mem_replicate] at hx
  rcases hx with ((⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩
  · right; exact ⟨by omega, ⟨2, by ring⟩⟩
  · right; exact ⟨by omega, dvd_refl _⟩
  · left; rfl
  · right; exact ⟨le_rfl, dvd_zero _⟩

/-- The reversed layout: `r` rows at `-2u`, `p` rows at `-u`, zeros, `2r + p` rows at `u`. -/
theorem listOK_tpneg {d : List ℤ} {u r p : ℕ} (hu : 1 ≤ u) (hp : u ≤ p)
    (hn : 3 * r + 2 * p + u ≤ d.length)
    (hd : ∀ i < d.length, (if i < r then -(2 * (u : ℤ)) else if i < r + p then -(u : ℤ)
      else if i < d.length - (2 * r + p) then 0 else (u : ℤ)) ≤ d.getD i 0) : ListOK d := by
  set n := d.length
  refine listOK_of_fn _ hd ?_
  obtain ⟨ρ, hρ⟩ := exists_tp (n := n) hu hp hn
  have e : ((List.range n).map (fun i => if i < r then -(2 * (u : ℤ)) else if i < r + p then -(u : ℤ)
      else if i < n - (2 * r + p) then 0 else (u : ℤ)) : Multiset ℤ) =
      (Multiset.replicate r (2 * (u : ℤ)) + Multiset.replicate p (u : ℤ) +
        Multiset.replicate (2 * r + p) (-(u : ℤ)) + Multiset.replicate (n - (3 * r + 2 * p)) 0).map
        Neg.neg := by
    rw [range_split4 (a := r) (b := p) (c := 2 * r + p) (by omega),
      List.map_append, List.map_append, List.map_append,
      map_range'_const (c := -(2 * (u : ℤ))) (fun i _ h2 => by rw [if_pos (by omega)]),
      map_range'_const (c := -(u : ℤ)) (fun i h1 h2 => by rw [if_neg (by omega), if_pos (by omega)]),
      map_range'_const (c := 0) (fun i h1 h2 => by
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]),
      map_range'_const (c := (u : ℤ)) (fun i h1 h2 => by
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)])]
    simp only [← Multiset.coe_add, Multiset.coe_replicate, Multiset.map_add, Multiset.map_replicate,
      neg_neg, neg_zero]
    rw [show n - (r + p + (2 * r + p)) = n - (3 * r + 2 * p) by omega]
    abel
  rw [e]
  refine (chain_ne hu (fun x hx => ?_) ρ hρ).2
  simp only [Multiset.mem_add, Multiset.mem_replicate] at hx
  rcases hx with ((⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩) | ⟨-, rfl⟩
  · right; exact ⟨by omega, ⟨2, by ring⟩⟩
  · right; exact ⟨by omega, dvd_refl _⟩
  · left; rfl
  · right; exact ⟨le_rfl, dvd_zero _⟩

/-- **zerolists Lemma `clips`, part 1**: `d_i ≥ min(i, 3a) - 2a`, `n ≥ 6a`. -/
theorem clips1 {d : List ℤ} {a : ℕ} (hn : 6 * a ≤ d.length)
    (hd : ∀ i < d.length, ((min i (3 * a) : ℕ) : ℤ) - 2 * a ≤ d.getD i 0) : ListOK d := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · refine listOK_nonneg fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have := hd i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, ha] at this
    simpa using this
  refine listOK_tpneg (u := a) (r := a) (p := a) ha le_rfl (by omega) fun i hi => ?_
  refine le_trans ?_ (hd i hi)
  split_ifs <;> push_cast [Nat.cast_min] <;> omega

/-- **zerolists Lemma `clips`, part 2**, in the form used: `d_i ≥ min(max(0, i - e), C) - u`,
`n = P + e`, `6u ≤ P + k`, `3u ≤ C`, `k = P - e`. -/
theorem clips2 {d : List ℤ} {P e C u : ℕ} (hl : d.length = P + e) (hu : 1 ≤ u)
    (h6 : 6 * u + e ≤ 2 * P) (hC : 3 * u ≤ C) (hCP : C + 1 ≤ P)
    (hd : ∀ i < d.length, ((min (i - e) C : ℕ) : ℤ) - u ≤ d.getD i 0) : ListOK d := by
  set r := 3 * u + e - P
  set p := e + u - 2 * r
  have hr : r ≤ P - 3 * u := by omega
  refine listOK_tp (u := u) (r := r) (p := p) hu (by omega) (by omega) fun i hi => ?_
  refine le_trans ?_ (hd i hi)
  rw [hl] at hi ⊢
  split_ifs <;> push_cast [Nat.cast_min] <;> omega

end Clip

end SevenFifths
