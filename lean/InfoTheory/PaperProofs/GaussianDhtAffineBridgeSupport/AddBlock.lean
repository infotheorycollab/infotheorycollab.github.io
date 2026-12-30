import InfoTheory.PaperProofs.GaussianDhtAffineBridgeSupport.AddSwap

/-! # The finite-block converse for independent letters of three kinds -/

open Real Finset Function

noncomputable section

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.GaussianDhtAffineBridge

variable {J : Type} [Fintype J] [DecidableEq J] {X Y M : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [Fintype M] [DecidableEq M] {B : J → Type} [∀ j, Fintype (B j)]

theorem marg_tX (p : X → ℝ) {B : Type} [Fintype B] :
    ∑ s, rl (∑ x, tX (Y := Y) (B := B) p x s) 1 = ∑ x, rl (p x) 1 := by
  simpa using sum_rl_tX_one (Y := Y) (B := B) (fun _ => (1 : ℝ)) p

theorem marg_tY (p : X → ℝ) (W : X → Y → ℝ) {B : Type} [Fintype B] :
    ∑ s, rl (∑ x, tY (B := B) p W x s) 1 = ∑ y, rl (out W p y) 1 := by
  simpa using sum_rl_tY_one (B := B) (fun _ => (1 : ℝ)) p W

theorem marg_tB (p : X → ℝ) {B : Type} [Fintype B] (W : X → B → ℝ) :
    ∑ s, rl (∑ x, tB (Y := Y) p W x s) 1 = ∑ y, rl (out W p y) 1 := by
  simpa using sum_rl_tB_one (Y := Y) (fun _ => (1 : ℝ)) p W

namespace Sys

variable (𝒮 : Sys J X Y B)

/-- The letters in neither special class. -/
def Ss : Finset J := univ \ (𝒮.Ws ∪ 𝒮.Os)

/-- The divergence of the message and all observations. -/
def blockDiv (enc : (J → X) → M → ℝ) : ℝ :=
  klw (V := fun j => X ⊕ Y ⊕ B j) enc (fun j => tY (𝒮.p j) (𝒮.W j)) fun j => tY (𝒮.p j) (𝒮.K j)

variable {𝒮}

theorem sum_three (f : J → ℝ) :
    ∑ j, f j = ∑ j ∈ 𝒮.Ws, f j + ∑ j ∈ 𝒮.Ss, f j + ∑ j ∈ 𝒮.Os, f j := by
  have h1 := sum_sdiff (f := f) (subset_univ (𝒮.Ws ∪ 𝒮.Os))
  rw [sum_union 𝒮.disj] at h1
  simp only [Ss]
  linarith

theorem Ws_union_Ss : 𝒮.Ws ∪ 𝒮.Ss = univ \ 𝒮.Os := by
  ext i
  have : i ∈ 𝒮.Ws → i ∉ 𝒮.Os := fun h => disjoint_left.mp 𝒮.disj h
  simp only [Ss, mem_union, mem_sdiff, mem_univ, true_and]
  tauto

/-- **Finite-block converse.** One family of auxiliaries, one per letter, bounds the divergence in
two ways and satisfies the rate constraint. -/
theorem block_bound {enc : (J → X) → M → ℝ} (he : IsEnc enc) : ∃ EW CW ES RS EO RO : ℝ,
    SumReg (fun j => RegC (𝒮.p j) (𝒮.W j) (𝒮.K j)) 𝒮.Ws EW CW ∧
    SumReg (fun j => RegC (𝒮.p j) (𝒮.W j) (𝒮.K j)) 𝒮.Ss ES RS ∧
    SumReg (fun j => RegX (𝒮.p j) (𝒮.W j) (𝒮.K j)) 𝒮.Os EO RO ∧
    𝒮.blockDiv enc ≤ EW + ES + EO ∧
    𝒮.blockDiv enc ≤ ES + EO + (log (Fintype.card M) - CW - RS - RO) ∧
    CW + RS + RO ≤ log (Fintype.card M) := by
  obtain ⟨EW, CW, w1, w2, w3⟩ := stageW (𝒮 := 𝒮) he 𝒮.Ws Subset.rfl
  obtain ⟨ES, RS, s1, s2, s2', s3⟩ := stageS (𝒮 := 𝒮) he 𝒮.Ss
    (disjoint_left.mpr fun i h h' => (mem_sdiff.mp h).2 (mem_union_left _ h'))
  obtain ⟨EO, RO, o1, o2, o2', o3⟩ := stageO (𝒮 := 𝒮) he 𝒮.Os Subset.rfl
  have hs := swap (𝒮 := 𝒮) he (Subset.rfl : 𝒮.Os ⊆ 𝒮.Os)
  rw [Ws_union_Ss] at s2 s2' s3
  have hD : 𝒮.blockDiv enc = 𝒮.Dv enc false univ 𝒮.Os := by
    simp only [blockDiv, Dv]
    congr 1 <;> funext j <;> simp [st]
  have n1 := (good (𝒮 := 𝒮) (c := false) (q := false) (A := ∅) he (empty_subset _)).nh_le
  have n2 := (good (𝒮 := 𝒮) (c := false) (q := false) (A := univ \ 𝒮.Os) he Subset.rfl).neg_nh_le
  have n3 := (good (𝒮 := 𝒮) (c := true) (q := false) (A := univ \ 𝒮.Os) he Subset.rfl).neg_nh_le
  have m1 (j : J) : ∑ s, rl (marg (𝒮.st false false ∅ ∅) j s) 1 = 𝒮.RX j := by
    simp only [marg, st_X (𝒮 := 𝒮) (c := false) (q := false) (A := ∅) (C := ∅) (j := j) (by simp)
      (by simp) (by simp)]
    exact marg_tX _
  have m2 (c : Bool) (j : J) (hj : j ∈ 𝒮.Os) :
      ∑ s, rl (marg (𝒮.st c false (univ \ 𝒮.Os) 𝒮.Os) j s) 1 = 𝒮.RT j := by
    simp only [marg, st_T (𝒮 := 𝒮) (c := c) (q := false) (A := univ \ 𝒮.Os) (C := 𝒮.Os) (j := j)
      (fun h => disjoint_left.mp 𝒮.disj h.2 hj) (by simp [hj]) hj, Bool.false_eq_true, ↓reduceIte]
    rw [marg_tB, out_const]
    simp [mass, 𝒮.p_sum, RT]
  have m3 (c : Bool) (j : J) (hj : ¬(c = true ∧ j ∈ 𝒮.Ws)) (hj' : j ∉ 𝒮.Os) :
      ∑ s, rl (marg (𝒮.st c false (univ \ 𝒮.Os) 𝒮.Os) j s) 1 = 𝒮.RY j := by
    simp only [marg, st_Y (𝒮 := 𝒮) (c := c) (q := false) (A := univ \ 𝒮.Os) (C := 𝒮.Os) (j := j)
      hj (by simp [hj']), Bool.false_eq_true, ↓reduceIte]
    exact marg_tY _ _
  have m4 (j : J) (hj : j ∈ 𝒮.Ws) :
      ∑ s, rl (marg (𝒮.st true false (univ \ 𝒮.Os) 𝒮.Os) j s) 1 = 𝒮.RZ j := by
    simp only [marg, st_W (𝒮 := 𝒮) (q := false) (A := univ \ 𝒮.Os) (C := 𝒮.Os) rfl hj]
    rw [marg_tB]
    simp only [RZ, out, sum_tB_WS]
  have hSs {j : J} (hj : j ∈ 𝒮.Ss) : j ∉ 𝒮.Ws ∧ j ∉ 𝒮.Os := by simpa [Ss] using hj
  rw [sum_three (𝒮 := 𝒮)] at n1 n2 n3
  simp only [m1] at n1
  rw [sum_congr rfl fun j hj => m3 false j (by simp) (disjoint_left.mp 𝒮.disj hj),
    sum_congr rfl fun j hj => m3 false j (by simp) (hSs hj).2,
    sum_congr rfl fun j hj => m2 false j hj] at n2
  rw [sum_congr rfl fun j hj => m4 j hj,
    sum_congr rfl fun j hj => m3 true j (fun h => (hSs hj).1 h.2) (hSs hj).2,
    sum_congr rfl fun j hj => m2 true j hj] at n3
  rw [sum_sub_distrib] at w3 s3 o3 hs
  refine ⟨EW, CW, ES, RS, EO, RO, w1, s1, o1, ?_, ?_, ?_⟩ <;>
    simp only [Nv] at * <;> linarith

end Sys

end InfoTheory.PaperProofs.GaussianDhtAffineBridge
