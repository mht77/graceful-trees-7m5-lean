import SFPlRel

/-!
# Guard coverage for the compressed arm test

`CovR`: at a fixed number `r` of arms, every `q` and every single guard `z` is admissible for some
checked skeleton of a given shape. Two sources: a finite list of skeletons with a light Boolean
`covF` (small `r`), and a `Plan` of relative families with a light Boolean `covB` (every
`r ≥ r1` at once).
-/

open Finset PairedSurplus

set_option linter.unusedSectionVars false

namespace SevenFifths

/-- Shape data of a skeleton. -/
def ShOK (s : Sk) (t : ℕ) (tys : List (ℕ × ℕ)) (r : ℕ) : Prop :=
  s.tchk = true ∧ s.r = r ∧ s.t = t ∧ s.tysE = tys

/-- One guard, every `q`. -/
def CovR (W H e t : ℕ) (tys : List (ℕ × ℕ)) (r : ℕ) : Prop :=
  ∀ q z, ∃ (s : Sk) (G0 : List ℕ) (sl : ℕ), s.F G0 W H sl e ∧ s.Gd G0 sl q z ∧ ShOK s t tys r

/-- No guard. -/
def Cov0R (W H e t : ℕ) (tys : List (ℕ × ℕ)) (r : ℕ) : Prop :=
  ∃ s : Sk, s.F [] W H 0 e ∧ ShOK s t tys r

namespace Sk

variable (s : Sk)

theorem dA_mem {j : ℕ} (hj : j < s.t) : s.dA j ∈ s.dl := Arm.getD_mem' hj
theorem yA_mem {i : ℕ} (hi : i < s.L) : s.yA i ∈ s.yp := Arm.getD_mem' hi
theorem wA_mem {i : ℕ} (hi : i < s.r) : s.wA i ∈ s.wl := by
  rw [wl_eq]; exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩

theorem gd_lo {W H sl e z q : ℕ} (hF : s.F [z] W H sl e) (hz : z < s.NN) : s.Gd [z] sl q z :=
  ⟨fun j hj h => (hF.d1 j hj).2.1 (by rw [← h]; simp),
    fun i hi h => (hF.y1 i hi).2 (by rw [← h]; simp),
    fun i hi h => (hF.w1 i hi).2.1 (by rw [← h]; simp), Or.inl (by omega)⟩

theorem gd_hi {G0 : List ℕ} {W H sl e z q : ℕ} (hF : s.F G0 W H sl e) (hz : s.NN ≤ z)
    (h : z < s.NN + q ∨ z - q ∈ G0 ∨ ((∀ k < s.N, z - q ≠ s.gA k) ∧
      (∀ i < s.r, z - q ≠ s.s1 i ∧ z - q ≠ s.a + s.b + 3 * i ∧ z - q ≠ s.a + s.b + 3 * i + 1) ∧
      (1 ≤ sl ∨ s.a + s.b ≤ z - q))) : s.Gd G0 sl q z :=
  ⟨fun j hj h => by have := (hF.d1 j hj).1; omega, fun i hi h => by have := (hF.y1 i hi).1; omega,
    fun i hi h => by have := (hF.w1 i hi).1; omega, h⟩

def roots : List ℕ := s.dl ++ s.yp ++ s.wl

def upl : List ℕ := (List.range s.r).flatMap fun i => [s.a + s.b + 3 * i, s.a + s.b + 3 * i + 1]

/-- A guard value (relative to `q`) that the skeleton tolerates. -/
def genB (G0 : List ℕ) (sl z : ℕ) : Bool :=
  G0.contains z || (Arm.nm z s.gl && Arm.nm z s.s1l && Arm.nm z s.upl &&
    (decide (1 ≤ sl) || decide (s.a + s.b ≤ z)))

theorem gen_of {G0 : List ℕ} {sl z : ℕ} (h : s.genB G0 sl z = true) : z ∈ G0 ∨
    ((∀ k < s.N, z ≠ s.gA k) ∧
      (∀ i < s.r, z ≠ s.s1 i ∧ z ≠ s.a + s.b + 3 * i ∧ z ≠ s.a + s.b + 3 * i + 1) ∧
      (1 ≤ sl ∨ s.a + s.b ≤ z)) := by
  simp only [genB, Bool.or_eq_true, Bool.and_eq_true, Arm.nm_iff, decide_eq_true_eq,
    List.contains_iff_mem] at h
  rcases h with h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · exact Or.inl h
  · right
    rw [gl_eq] at h1; rw [s1l_eq] at h2
    refine ⟨fun k hk e => h1 (by rw [e]; exact List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩),
      fun i hi => ⟨fun e => h2 (by rw [e]; exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩),
        fun e => h3 (by rw [e]; exact List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, by simp⟩),
        fun e => h3 (by rw [e]; exact List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, by simp⟩)⟩, h4⟩

/-- All sums of a checked skeleton lie below `a + b + 3r`. -/
theorem gen_top {G0 : List ℕ} {W H sl e z : ℕ} (hF : s.F G0 W H sl e) (hsl : 1 ≤ sl)
    (hz : s.a + s.b + 3 * s.r ≤ z) :
    (∀ k < s.N, z ≠ s.gA k) ∧
      (∀ i < s.r, z ≠ s.s1 i ∧ z ≠ s.a + s.b + 3 * i ∧ z ≠ s.a + s.b + 3 * i + 1) ∧
      (1 ≤ sl ∨ s.a + s.b ≤ z) := by
  have nb := hF.nb
  refine ⟨fun k hk e => ?_, fun i hi => ⟨fun e => ?_, by omega, by omega⟩, Or.inl hsl⟩
  · have h1 := hF.x1 k hk
    have h2 := (hF.y1 _ h1.2.2.1).1
    unfold gA at e; omega
  · have := (hF.w1 i hi).2.2.2.2.1; omega

end Sk

/-- The light check of a finite list of skeletons at `r` arms: the head is a guard-free base
with slack; every root-range guard has a member avoiding it, every guard value below the base's
top sum has a member tolerating it. -/
def covF (L : List (Sk × List ℕ × ℕ)) (r : ℕ) : Bool :=
  match L with
  | [] => false
  | (s0, G00, sl0) :: _ =>
    G00.isEmpty && decide (1 ≤ sl0) &&
    (List.range s0.NN).all (fun z => L.any fun x => Arm.nm z x.1.roots && decide (z < x.1.NN)) &&
    (List.range' s0.NN (s0.a + s0.b + 3 * r - s0.NN)).all (fun z =>
      L.any fun x => decide (x.1.NN ≤ s0.NN) && x.1.genB x.2.1 x.2.2 z)

theorem covR_of_list {W H e t r : ℕ} {tys : List (ℕ × ℕ)} {L : List (Sk × List ℕ × ℕ)}
    (hL : ∀ x ∈ L, x.1.F x.2.1 W H x.2.2 e ∧ ShOK x.1 t tys r) (hc : covF L r = true) :
    CovR W H e t tys r := by
  match L, hL, hc with
  | [], _, hc => simp [covF] at hc
  | (s0, G00, sl0) :: L', hL, hc =>
    simp only [covF, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
      List.isEmpty_iff, List.mem_range, List.mem_range'_1] at hc
    obtain ⟨⟨⟨hG, hsl⟩, hlo⟩, hhi⟩ := hc
    subst hG
    intro q z
    have h0 := hL _ List.mem_cons_self
    have hr0 : s0.r = r := h0.2.2.1
    by_cases hz : z < s0.NN
    · obtain ⟨x, hx, hn⟩ := hlo z hz
      simp only [Arm.nm_iff] at hn
      obtain ⟨hn, hlt⟩ := hn
      refine ⟨x.1, x.2.1, x.2.2, (hL x hx).1, ⟨fun j hj e => hn ?_, fun i hi e => hn ?_,
        fun i hi e => hn ?_, Or.inl (by omega)⟩, (hL x hx).2⟩
      · rw [e]; exact List.mem_append_left _ (List.mem_append_left _ (x.1.dA_mem hj))
      · rw [e]; exact List.mem_append_left _ (List.mem_append_right _ (x.1.yA_mem hi))
      · rw [e]; exact List.mem_append_right _ (x.1.wA_mem hi)
    · by_cases hq : z < s0.NN + q
      · exact ⟨s0, [], sl0, h0.1, s0.gd_hi h0.1 (by omega) (Or.inl hq), h0.2⟩
      · by_cases hb : z - q < s0.a + s0.b + 3 * r
        · obtain ⟨x, hx, hn⟩ := hhi (z - q) ⟨by omega, by omega⟩
          obtain ⟨hN, hg⟩ := hn
          refine ⟨x.1, x.2.1, x.2.2, (hL x hx).1, x.1.gd_hi (hL x hx).1 (by omega) ?_, (hL x hx).2⟩
          rcases x.1.gen_of hg with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · exact ⟨s0, [], sl0, h0.1, s0.gd_hi h0.1 (by omega)
            (Or.inr (Or.inr (s0.gen_top h0.1 hsl (by rw [hr0]; omega)))), h0.2⟩

namespace Rel

variable {R : Rel} {d k : ℕ}

theorem mem_keysE : (R.mem d k).keysE = R.s0.keysE := by
  simp [Sk.keysE, mem, s0, List.map_map, Function.comp_def]

theorem mem_tysE : (R.mem d k).tysE = R.s0.tysE := by
  unfold Sk.tysE; rw [mem_keysE, mem_L]

theorem mem_tchk : (R.mem d k).tchk = R.s0.tchk := by
  unfold Sk.tchk; rw [mem_keysE, mem_tysE]

end Rel

/-- The heavy facts of one family `(R, class, slack)` at `r1` arms. -/
def FamOK (W H e t : ℕ) (tys : List (ℕ × ℕ)) (r1 : ℕ) (f : Rel × Rel.Gc × ℕ) : Prop :=
  f.1.chk W H f.2.2 e (f.1.gh f.2.1) = true ∧ f.1.gok f.2.1 = true ∧ f.1.r1 = r1 ∧
    f.1.s0.tchk = true ∧ f.1.dl.length = t ∧ f.1.s0.tysE = tys

/-- `FamOK` as one Boolean. -/
def famB (W H e t : ℕ) (tys : List (ℕ × ℕ)) (r1 : ℕ) (f : Rel × Rel.Gc × ℕ) : Bool :=
  f.1.chk W H f.2.2 e (f.1.gh f.2.1) && f.1.gok f.2.1 && f.1.r1 == r1 && f.1.s0.tchk &&
    f.1.dl.length == t && f.1.s0.tysE == tys

theorem famOK_of {W H e t r1 : ℕ} {tys : List (ℕ × ℕ)} {f : Rel × Rel.Gc × ℕ}
    (h : famB W H e t tys r1 f = true) : FamOK W H e t tys r1 f := by
  simp only [famB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- A member of a checked family. -/
theorem fam_mem {W H e t r1 : ℕ} {tys : List (ℕ × ℕ)} {f : Rel × Rel.Gc × ℕ}
    (hf : FamOK W H e t tys r1 f) {d k sl' : ℕ} (hk : f.1.kok f.2.1 d k)
    (hsl : sl' + f.1.pen d k ≤ f.2.2) :
    (f.1.mem d k).F (f.1.gG f.2.1 d k) (W + 3 * d) (H + 3 * d) sl' e ∧
      ShOK (f.1.mem d k) t tys (r1 + d) :=
  ⟨Rel.F_cls hf.1 hf.2.1 hk hsl, by rw [Rel.mem_tchk]; exact hf.2.2.2.1,
    by rw [Rel.mem_r, hf.2.2.1], by rw [Rel.mem_t]; exact hf.2.2.2.2.1,
    by rw [Rel.mem_tysE]; exact hf.2.2.2.2.2⟩

/-- The default switch index of a class without its own index. -/
def k0 (R : Rel) (d : ℕ) : ℕ := if R.pz = 1 then 0 else R.r1 + d

theorem kok_k0 {R : Rel} {c : Rel.Gc} (hc : c ≠ .hit) (d : ℕ) : R.kok c d (k0 R d) := by
  unfold Rel.kok k0
  refine ⟨by split_ifs <;> omega, fun h => by simp [h], fun h => absurd h hc⟩

theorem pen_k0 {R : Rel} (d : ℕ) : R.pen d (k0 R d) = 0 := by
  unfold Rel.pen k0; split_ifs <;> omega

def dfe : Rel × Rel.Gc × ℕ := (⟨0, 0, 0, 0, 0, 0, 0, [], [], []⟩, .none, 0)

/-- Families for every `r ≥ r1`: base `ib` (no guard, slack one), `ig1`, `ig2` (top sums one and
two lower), hole family `ih`, and the low and grandchild-sum guard families in `fe`. -/
structure Plan where
  r1 : ℕ
  fe : List (Rel × Rel.Gc × ℕ)
  ib : ℕ
  ig1 : ℕ
  ig2 : ℕ
  ih : ℕ

namespace Plan

variable (P : Plan)

def gB : Rel × Rel.Gc × ℕ := P.fe.getD P.ib dfe
def gG1 : Rel × Rel.Gc × ℕ := P.fe.getD P.ig1 dfe
def gG2 : Rel × Rel.Gc × ℕ := P.fe.getD P.ig2 dfe
def gH : Rel × Rel.Gc × ℕ := P.fe.getD P.ih dfe

/-- The light coverage check. -/
def covB : Bool :=
  [decide (P.ib < P.fe.length), decide (P.ig1 < P.fe.length), decide (P.ig2 < P.fe.length),
    decide (P.ih < P.fe.length),
    decide (P.gB.2.1 = .none), decide (1 ≤ P.gB.2.2), decide (P.gB.1.hb = 0), decide (P.gB.1.pz = 0),
    decide (P.gG1.2.1 = .none), decide (P.gG1.1.a + P.gG1.1.b + 1 = P.gB.1.a + P.gB.1.b),
    decide (P.gG1.1.NN ≤ P.gB.1.NN),
    decide (P.gG2.2.1 = .none), decide (P.gG2.1.a + P.gG2.1.b + 2 = P.gB.1.a + P.gB.1.b),
    decide (P.gG2.1.NN ≤ P.gB.1.NN),
    decide (P.gH.2.1 = .hole),
    (List.range (P.gH.1.lo + 1)).all (fun z => P.fe.any fun f => decide (f.2.1 = .cst z)),
    (List.range' (P.gH.1.lo + P.r1 + 1) (P.gB.1.NN - (P.gH.1.lo + P.r1 + 1))).all (fun z =>
      P.fe.any fun f => decide (f.2.1 = .up z) && decide (z < f.1.NN)),
    P.gB.1.s0.gl.all (fun g => P.fe.any fun f =>
      (decide (f.2.1 = .up g) && decide (f.1.NN ≤ P.gB.1.NN)) ||
      (decide (f.2.1 = .none) && decide (1 ≤ f.2.2) && Arm.nm g f.1.s0.gl && decide (g < f.1.lI) &&
        decide (f.1.NN ≤ P.gB.1.NN)))].all id

end Plan

theorem mem_getD {l : List (Rel × Rel.Gc × ℕ)} {i : ℕ} (h : i < l.length) : l.getD i dfe ∈ l :=
  Arm.getD_mem' h

/-- Generic-guard facts of a member: sums below `lI + 2d` are the grandchild sums. -/
theorem mem_sums {W H sl e : ℕ} {Gh : List ℕ} {R : Rel} (h : R.Hy W H sl e Gh) {d k : ℕ}
    (hpz : R.pz = 1 → k = 0) :
    (R.mem d k).NN = R.NN + d ∧ (R.mem d k).a + (R.mem d k).b = R.a + R.b + 3 * d ∧
    (R.mem d k).N = R.s0.N ∧ (R.mem d k).r = R.r1 + d ∧
    (∀ j < R.s0.N, (R.mem d k).gA j = R.s0.gA j + d ∧ R.s0.gA j < R.lI ∧ R.s0.gA j ∈ R.s0.gl) ∧
    (∀ i < R.r1 + d, R.lI + 2 * d ≤ (R.mem d k).s1 i ∧
      (R.mem d k).s1 i < R.lI + 2 * d + (R.r1 + d) + R.pen d k) ∧
    R.lI + R.r1 + 1 ≤ R.a + R.b := by
  refine ⟨rfl, by show R.a + d + (R.b + 2 * d) = _; omega, Rel.mem_N, Rel.mem_r, fun j hj => ⟨Rel.mem_gA hj
    (h.x1 j hj).2.2.1, (h.x1 j hj).2.2.2.2, by
      rw [Sk.gl_eq]; exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩,
    fun i hi => ⟨(Rel.mem_s1 h hpz hi).1, (Rel.mem_s1 h hpz hi).2.1⟩, h.lIab⟩

theorem plan_cov {W H e t : ℕ} {tys : List (ℕ × ℕ)} (P : Plan)
    (hH : ∀ f ∈ P.fe, FamOK W H e t tys P.r1 f) (hB : P.covB = true) (d : ℕ) :
    CovR (W + 3 * d) (H + 3 * d) e t tys (P.r1 + d) := by
  simp only [Plan.covB, List.all_cons, List.all_nil, id, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true, List.mem_range, List.mem_range'_1,
    Bool.or_eq_true, Arm.nm_iff] at hB
  obtain ⟨b1, b2, b3, b4, bB1, bB2, bB3, bB4, g11, g12, g13, g21, g22, g23, hh, hcs, hul, hgs⟩ := hB
  set B := P.gB with hBdef
  have hBf : FamOK W H e t tys P.r1 B := hH _ (mem_getD b1)
  have hG1 : FamOK W H e t tys P.r1 P.gG1 := hH _ (mem_getD b2)
  have hG2 : FamOK W H e t tys P.r1 P.gG2 := hH _ (mem_getD b3)
  have hHf : FamOK W H e t tys P.r1 P.gH := hH _ (mem_getD b4)
  have hyB := B.1.hy_of_chk hBf.1
  have hyH := P.gH.1.hy_of_chk hHf.1
  have hr1B := hBf.2.2.1
  have hr1H := hHf.2.2.1
  intro q z
  by_cases hzN : z < B.1.NN + d
  · -- root range
    by_cases hz1 : z ≤ P.gH.1.lo
    · obtain ⟨f, hf, hfc'⟩ := hcs z (by omega)
      have hF := hH f hf
      have hy := f.1.hy_of_chk hF.1
      have hg := hF.2.1
      rw [hfc'] at hg
      simp only [Rel.gok, Bool.and_eq_true, decide_eq_true_eq] at hg
      obtain ⟨hm, hs⟩ := fam_mem hF (sl' := f.2.2) (kok_k0 (by rw [hfc']; simp) d)
        (by rw [pen_k0]; omega)
      rw [hfc'] at hm; simp only [Rel.gG] at hm
      refine ⟨_, _, _, hm, Sk.gd_lo _ hm ?_, hs⟩
      have := hy.top; have := hg.1.1; show z < f.1.NN + d; omega
    · by_cases hz2 : z ≤ P.gH.1.lo + P.r1 + d
      · have hhole : P.gH.1.hb = 1 := by
          have := hHf.2.1; rw [hh] at this; simpa [Rel.gok] using this
        have hpz : P.gH.1.pz = 0 := by have := hyH.hbpz hhole; omega
        have hk : P.gH.1.kok P.gH.2.1 d (P.gH.1.lo + P.r1 + d - z) := by
          refine ⟨by omega, fun h => by omega, fun h => ?_⟩
          rw [hh] at h; cases h
        have hpen : P.gH.1.pen d (P.gH.1.lo + P.r1 + d - z) = 0 := by unfold Rel.pen; simp [hhole]
        obtain ⟨hm, hs⟩ := fam_mem hHf hk (sl' := P.gH.2.2) (by omega)
        have hgG : P.gH.1.gG P.gH.2.1 d (P.gH.1.lo + P.r1 + d - z) = [z] := by
          rw [hh]; simp only [Rel.gG, hr1H]; congr 1; omega
        rw [hgG] at hm
        refine ⟨_, _, _, hm, Sk.gd_lo _ hm ?_, hs⟩
        have := hyH.top; show z < P.gH.1.NN + d; omega
      · obtain ⟨f, hf, hfc', hlt⟩ := hul (z - d) ⟨by omega, by omega⟩
        have hF := hH f hf
        obtain ⟨hm, hs⟩ := fam_mem hF (sl' := f.2.2) (kok_k0 (by rw [hfc']; simp) d) (by rw [pen_k0]; omega)
        have hgG : f.1.gG f.2.1 d (k0 f.1 d) = [z] := by
          rw [hfc']; simp only [Rel.gG]; congr 1; omega
        rw [hgG] at hm
        exact ⟨_, _, _, hm, Sk.gd_lo _ hm (by show z < f.1.NN + d; omega), hs⟩
  · have hBc : B.2.1 = .none := bB1
    obtain ⟨hBm, hBs⟩ := fam_mem hBf (k := k0 B.1 d) (sl' := B.2.2) (kok_k0 (by rw [hBc]; simp) d)
      (by rw [pen_k0]; omega)
    have hk0B : k0 B.1 d = B.1.r1 + d := by unfold k0; simp [bB4]
    rw [hBc] at hBm
    simp only [Rel.gG] at hBm
    obtain ⟨eN, eab, eNN, er, egA, es1, hlab⟩ := mem_sums hyB (d := d) (k := k0 B.1 d)
      (fun h => by omega)
    by_cases hq : z < B.1.NN + d + q
    · exact ⟨_, _, _, hBm, Sk.gd_hi _ hBm (by rw [eN]; omega) (Or.inl (by rw [eN]; omega)), hBs⟩
    · -- z' = z - q at least the base's NN at d
      by_cases hgz : z - q - d ∈ B.1.s0.gl
      · obtain ⟨f, hf, hfc⟩ := hgs _ hgz
        have hF := hH f hf
        have hy := f.1.hy_of_chk hF.1
        rcases hfc with ⟨hfc', hfN⟩ | ⟨⟨⟨⟨hfc', hfs⟩, hng⟩, hglt⟩, hfN⟩
        · obtain ⟨hm, hs⟩ := fam_mem hF (sl' := f.2.2) (kok_k0 (by rw [hfc']; simp) d)
            (by rw [pen_k0]; omega)
          have hgG : f.1.gG f.2.1 d (k0 f.1 d) = [z - q] := by
            rw [hfc']; simp only [Rel.gG]; congr 1; omega
          rw [hgG] at hm
          exact ⟨_, _, _, hm, Sk.gd_hi _ hm (by show f.1.NN + d ≤ z; omega)
            (Or.inr (Or.inl (by simp))), hs⟩
        · obtain ⟨hm, hs⟩ := fam_mem hF (k := k0 f.1 d) (sl' := f.2.2)
            (kok_k0 (by rw [hfc']; simp) d) (by rw [pen_k0]; omega)
          rw [hfc'] at hm; simp only [Rel.gG] at hm
          obtain ⟨fN, fab, fNN, fr, fgA, fs1, flab⟩ := mem_sums hy (d := d) (k := k0 f.1 d)
            (fun h => by unfold k0; simp [h])
          refine ⟨_, _, _, hm, Sk.gd_hi _ hm (by rw [fN]; omega) (Or.inr (Or.inr
            ⟨fun j hj e => ?_, fun i hi => ⟨fun e => ?_, by omega, by omega⟩, Or.inl hfs⟩)), hs⟩
          · rw [fNN] at hj
            obtain ⟨e1, -, e3⟩ := fgA j hj
            rw [e1] at e
            exact hng (by rw [show z - q - d = f.1.s0.gA j by omega]; exact e3)
          · rw [fr] at hi
            have := (fs1 i hi).1; omega
      · by_cases hs1 : B.1.lI + 2 * d ≤ z - q ∧ z - q < B.1.lI + 2 * d + (B.1.r1 + d)
        · -- hit
          have hkh : B.1.kok .hit d (z - q - B.1.lI - 2 * d) := ⟨by omega, fun h => by omega,
            fun _ => by omega⟩
          have hpen : B.1.pen d (z - q - B.1.lI - 2 * d) = 1 := by
            unfold Rel.pen; rw [if_pos ⟨bB3, bB4, by omega⟩]
          have hc0 : B.1.chk W H B.2.2 e [] = true := by have := hBf.1; rwa [hBc] at this
          obtain ⟨hm, hs⟩ := fam_mem (f := (B.1, .hit, B.2.2)) ⟨hc0, by simp [Rel.gok, bB3, bB4],
            hBf.2.2⟩ (d := d) (sl' := 0) hkh
            (by show 0 + B.1.pen d (z - q - B.1.lI - 2 * d) ≤ B.2.2; omega)
          have hgG : B.1.gG Rel.Gc.hit d (z - q - B.1.lI - 2 * d) = [z - q] := by
            simp only [Rel.gG]; congr 1; omega
          rw [hgG] at hm
          exact ⟨_, _, _, hm, Sk.gd_hi _ hm (by show B.1.NN + d ≤ z; omega)
            (Or.inr (Or.inl (by simp))), hs⟩
        · by_cases hup : B.1.a + B.1.b + 3 * d ≤ z - q ∧
              z - q < B.1.a + B.1.b + 3 * d + 3 * (B.1.r1 + d) ∧
              ((z - q - (B.1.a + B.1.b + 3 * d)) % 3 = 0 ∨ (z - q - (B.1.a + B.1.b + 3 * d)) % 3 = 1)
          · -- the top sums: the families with `b` one or two lower
            have key : ∀ (G : Rel × Rel.Gc × ℕ), FamOK W H e t tys P.r1 G → G.2.1 = .none →
                G.1.NN ≤ B.1.NN → (∀ i, z - q ≠ G.1.a + G.1.b + 3 * d + 3 * i ∧
                  z - q ≠ G.1.a + G.1.b + 3 * d + 3 * i + 1) → G.1.a + G.1.b < B.1.a + B.1.b →
                ∃ (s : Sk) (G0 : List ℕ) (sl : ℕ), s.F G0 (W + 3 * d) (H + 3 * d) sl e ∧
                  s.Gd G0 sl q z ∧ ShOK s t tys (P.r1 + d) := by
              intro G hG hGc hGN hne hlt
              have hy := G.1.hy_of_chk hG.1
              obtain ⟨hm, hs⟩ := fam_mem hG (k := k0 G.1 d) (sl' := G.2.2)
                (kok_k0 (by rw [hGc]; simp) d) (by rw [pen_k0]; omega)
              rw [hGc] at hm; simp only [Rel.gG] at hm
              obtain ⟨fN, fab, fNN, fr, fgA, fs1, flab⟩ := mem_sums hy (d := d) (k := k0 G.1 d)
                (fun h => by unfold k0; simp [h])
              refine ⟨_, _, _, hm, Sk.gd_hi _ hm (by rw [fN]; omega) (Or.inr (Or.inr
                ⟨fun j hj e => ?_, fun i hi => ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩,
                  Or.inr (by omega)⟩)), hs⟩
              · rw [fNN] at hj
                have := (fgA j hj).1; have := (fgA j hj).2.1; omega
              · rw [fr] at hi
                have := (fs1 i hi).2; rw [pen_k0] at this; omega
              · exact (hne i).1 (by omega)
              · exact (hne i).2 (by omega)
            rcases hup.2.2 with hm3 | hm3
            · exact key _ hG2 g21 g23 (fun i => ⟨by omega, by omega⟩) (by omega)
            · exact key _ hG1 g11 g13 (fun i => ⟨by omega, by omega⟩) (by omega)
          · -- the base with its slack
            refine ⟨_, _, _, hBm, Sk.gd_hi _ hBm (by rw [eN]; omega) (Or.inr (Or.inr
              ⟨fun j hj e => ?_, fun i hi => ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩,
                Or.inl bB2⟩)), hBs⟩
            · rw [eNN] at hj
              obtain ⟨e1, -, e3⟩ := egA j hj
              rw [e1] at e
              exact hgz (by rw [show z - q - d = B.1.s0.gA j by omega]; exact e3)
            · rw [er] at hi
              have h1 := Rel.mem_s1_eq0 (R := B.1) (d := d) (k := k0 B.1 d) bB3 bB4 hyB.r1p hi
              simp only [show ¬ (k0 B.1 d ≤ i) by rw [hk0B]; omega, if_false] at h1
              omega
            · rw [er] at hi; omega
            · rw [er] at hi; omega

/-- A zero-guard family for every `r ≥ r1`. -/
theorem zfam_cov {W H e t : ℕ} {tys : List (ℕ × ℕ)} {R : Rel} {r1 : ℕ}
    (hZ : FamOK W H e t tys r1 (R, .none, 0)) (d : ℕ) :
    Cov0R (W + 3 * d) (H + 3 * d) e t tys (r1 + d) := by
  obtain ⟨hm, hs⟩ := fam_mem hZ (k := k0 R d) (sl' := 0) (kok_k0 (by simp) d)
    (by simp [pen_k0])
  exact ⟨_, hm, hs⟩

end SevenFifths
