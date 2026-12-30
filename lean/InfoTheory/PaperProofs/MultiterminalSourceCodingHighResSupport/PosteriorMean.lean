import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.EntropyHelpers

/-!
# Lemma 1 (`lem:posterior-mean`): Posterior-Mean Representation of Berger–Tung Pairs on DSBS(p)

For any finite-alphabet auxiliary pair `(U₁, U₂)` forming the long Markov chain
`U₁ - X₁ - X₂ - U₂` over `DSBS(p)`, defines the posterior means
`a(u₁) = E[S₁ | U₁ = u₁] ∈ [-1, 1]` and `b(u₂) = E[S₂ | U₂ = u₂] ∈ [-1, 1]`, and proves:
1. `P(u₁, u₂) = P(u₁) P(u₂) (1 + ρ a(u₁) b(u₂))`
2. `E[S₁ | u₁, u₂] = (a(u₁) + ρ b(u₂)) / (1 + ρ a(u₁) b(u₂))` and symmetrically for `S₂`
3. `I(U₁; U₂) = E_⊗[ψ(ρ A B)]` and `I(X₁, X₂; U₁, U₂) = E[φ(A)] + E[φ(B)] - E_⊗[ψ(ρ A B)]`
4. MAP expected Hamming distortions `D₁ = (1 - E_⊗|A + ρ B|) / 2`, `D₂ = (1 - E_⊗|ρ A + B|) / 2`
5. Converse construction from any pair of finitely supported zero-mean laws on `[-1, 1]`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Problems.MultiterminalSourceCoding

namespace InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

section PosteriorMeanDefs

variable {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]

/-- Marginal distribution of `U₁` from a joint distribution on `Bool × Bool × U₁ × U₂`. -/
noncomputable def margU₁ (Q : ProbDist (Bool × Bool × U₁ × U₂)) : ProbDist U₁ :=
  Q.map (fun t => t.2.2.1)

/-- Marginal distribution of `U₂` from a joint distribution on `Bool × Bool × U₁ × U₂`. -/
noncomputable def margU₂ (Q : ProbDist (Bool × Bool × U₁ × U₂)) : ProbDist U₂ :=
  Q.map (fun t => t.2.2.2)

/-- Posterior mean `a(u₁) = E[S₁ | U₁ = u₁] ∈ [-1, 1]` where `S₁ = (-1)^{X₁}`. -/
noncomputable def btPosteriorA (Q : ProbDist (Bool × Bool × U₁ × U₂)) (u₁ : U₁) : ℝ :=
  let PU₁ := (margU₁ Q).pmf u₁
  let PX₁U₁ := Q.map (fun t => (t.1, t.2.2.1))
  if PU₁ = 0 then 0 else (PX₁U₁.pmf (false, u₁) - PX₁U₁.pmf (true, u₁)) / PU₁

/-- Posterior mean `b(u₂) = E[S₂ | U₂ = u₂] ∈ [-1, 1]` where `S₂ = (-1)^{X₂}`. -/
noncomputable def btPosteriorB (Q : ProbDist (Bool × Bool × U₁ × U₂)) (u₂ : U₂) : ℝ :=
  let PU₂ := (margU₂ Q).pmf u₂
  let PX₂U₂ := Q.map (fun t => (t.2.1, t.2.2.2))
  if PU₂ = 0 then 0 else (PX₂U₂.pmf (false, u₂) - PX₂U₂.pmf (true, u₂)) / PU₂

/-- Helper: `P(X₁ = x₁, U₁ = u₁) = P(U₁ = u₁) * (1 + a(u₁) * S(x₁)) / 2`. -/
theorem pmf_X1_U1_eq (Q : ProbDist (Bool × Bool × U₁ × U₂)) (x₁ : Bool) (u₁ : U₁) :
    (Q.map (fun t => (t.1, t.2.2.1))).pmf (x₁, u₁) =
      (margU₁ Q).pmf u₁ * (1 + btPosteriorA Q u₁ * boolSign x₁) / 2 := by
  classical
  set PX₁U₁ := Q.map (fun t => (t.1, t.2.2.1))
  have hsum : PX₁U₁.pmf (false, u₁) + PX₁U₁.pmf (true, u₁) = (margU₁ Q).pmf u₁ := by
    have hfst : PX₁U₁.snd = margU₁ Q := by
      rw [← map_snd_eq_snd, map_comp_eq]; rfl
    have := congrArg (fun R => ProbDist.pmf R u₁) hfst
    simpa [ProbDist.snd, Fintype.sum_bool, add_comm] using this
  by_cases h0 : (margU₁ Q).pmf u₁ = 0
  · have hf0 : PX₁U₁.pmf (false, u₁) = 0 :=
      le_antisymm (by linarith [PX₁U₁.nonneg (true, u₁)]) (PX₁U₁.nonneg (false, u₁))
    have ht0 : PX₁U₁.pmf (true, u₁) = 0 :=
      le_antisymm (by linarith [PX₁U₁.nonneg (false, u₁)]) (PX₁U₁.nonneg (true, u₁))
    cases x₁ <;> simp [h0, hf0, ht0]
  · unfold btPosteriorA
    simp only [h0, ↓reduceIte]
    cases x₁ <;> simp [boolSign] <;> field_simp [h0] <;> linarith

/-- Helper: `P(X₂ = x₂, U₂ = u₂) = P(U₂ = u₂) * (1 + b(u₂) * S(x₂)) / 2`. -/
theorem pmf_X2_U2_eq (Q : ProbDist (Bool × Bool × U₁ × U₂)) (x₂ : Bool) (u₂ : U₂) :
    (Q.map (fun t => (t.2.1, t.2.2.2))).pmf (x₂, u₂) =
      (margU₂ Q).pmf u₂ * (1 + btPosteriorB Q u₂ * boolSign x₂) / 2 := by
  classical
  set PX₂U₂ := Q.map (fun t => (t.2.1, t.2.2.2))
  have hsum : PX₂U₂.pmf (false, u₂) + PX₂U₂.pmf (true, u₂) = (margU₂ Q).pmf u₂ := by
    have hfst : PX₂U₂.snd = margU₂ Q := by
      rw [← map_snd_eq_snd, map_comp_eq]; rfl
    have := congrArg (fun R => ProbDist.pmf R u₂) hfst
    simpa [ProbDist.snd, Fintype.sum_bool, add_comm] using this
  by_cases h0 : (margU₂ Q).pmf u₂ = 0
  · have hf0 : PX₂U₂.pmf (false, u₂) = 0 :=
      le_antisymm (by linarith [PX₂U₂.nonneg (true, u₂)]) (PX₂U₂.nonneg (false, u₂))
    have ht0 : PX₂U₂.pmf (true, u₂) = 0 :=
      le_antisymm (by linarith [PX₂U₂.nonneg (false, u₂)]) (PX₂U₂.nonneg (true, u₂))
    cases x₂ <;> simp [h0, hf0, ht0]
  · unfold btPosteriorB
    simp only [h0, ↓reduceIte]
    cases x₂ <;> simp [boolSign] <;> field_simp [h0] <;> linarith

/-- `-1 ≤ a(u₁) ≤ 1`. -/
theorem btPosteriorA_mem_Icc (Q : ProbDist (Bool × Bool × U₁ × U₂)) (u₁ : U₁) :
    -1 ≤ btPosteriorA Q u₁ ∧ btPosteriorA Q u₁ ≤ 1 := by
  classical
  set PX₁U₁ := Q.map (fun t => (t.1, t.2.2.1))
  have hsum : PX₁U₁.pmf (false, u₁) + PX₁U₁.pmf (true, u₁) = (margU₁ Q).pmf u₁ := by
    have hfst : PX₁U₁.snd = margU₁ Q := by rw [← map_snd_eq_snd, map_comp_eq]; rfl
    have := congrArg (fun R => ProbDist.pmf R u₁) hfst
    simpa [ProbDist.snd, Fintype.sum_bool, add_comm] using this
  unfold btPosteriorA; dsimp only
  split_ifs with h0
  · norm_num
  · have hpos : 0 < (margU₁ Q).pmf u₁ := lt_of_le_of_ne ((margU₁ Q).nonneg u₁) (Ne.symm h0)
    have hf := PX₁U₁.nonneg (false, u₁)
    have ht := PX₁U₁.nonneg (true, u₁)
    constructor
    · rw [le_div_iff₀ hpos]; linarith
    · rw [div_le_iff₀ hpos]; linarith

/-- `-1 ≤ b(u₂) ≤ 1`. -/
theorem btPosteriorB_mem_Icc (Q : ProbDist (Bool × Bool × U₁ × U₂)) (u₂ : U₂) :
    -1 ≤ btPosteriorB Q u₂ ∧ btPosteriorB Q u₂ ≤ 1 := by
  classical
  set PX₂U₂ := Q.map (fun t => (t.2.1, t.2.2.2))
  have hsum : PX₂U₂.pmf (false, u₂) + PX₂U₂.pmf (true, u₂) = (margU₂ Q).pmf u₂ := by
    have hfst : PX₂U₂.snd = margU₂ Q := by rw [← map_snd_eq_snd, map_comp_eq]; rfl
    have := congrArg (fun R => ProbDist.pmf R u₂) hfst
    simpa [ProbDist.snd, Fintype.sum_bool, add_comm] using this
  unfold btPosteriorB; dsimp only
  split_ifs with h0
  · norm_num
  · have hpos : 0 < (margU₂ Q).pmf u₂ := lt_of_le_of_ne ((margU₂ Q).nonneg u₂) (Ne.symm h0)
    have hf := PX₂U₂.nonneg (false, u₂)
    have ht := PX₂U₂.nonneg (true, u₂)
    constructor
    · rw [le_div_iff₀ hpos]; linarith
    · rw [div_le_iff₀ hpos]; linarith

/-- Zero mean `E[a(U₁)] = 0` when `(X₁, X₂) ~ DSBS(p)`. -/
theorem btPosteriorA_mean_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Q : ProbDist (Bool × Bool × U₁ × U₂))
    (hmarg : Q.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0 hp1) :
    ∑ u₁ : U₁, (margU₁ Q).pmf u₁ * btPosteriorA Q u₁ = 0 := by
  classical
  set PX₁U₁ := Q.map (fun t => (t.1, t.2.2.1))
  have hterm : ∀ u₁ : U₁, (margU₁ Q).pmf u₁ * btPosteriorA Q u₁ =
      PX₁U₁.pmf (false, u₁) - PX₁U₁.pmf (true, u₁) := by
    intro u₁
    have hsum : PX₁U₁.pmf (false, u₁) + PX₁U₁.pmf (true, u₁) = (margU₁ Q).pmf u₁ := by
      have hfst : PX₁U₁.snd = margU₁ Q := by rw [← map_snd_eq_snd, map_comp_eq]; rfl
      have := congrArg (fun R => ProbDist.pmf R u₁) hfst
      simpa [ProbDist.snd, Fintype.sum_bool, add_comm] using this
    unfold btPosteriorA; dsimp only
    split_ifs with h0
    · have hf0 : PX₁U₁.pmf (false, u₁) = 0 :=
        le_antisymm (by linarith [PX₁U₁.nonneg (true, u₁)]) (PX₁U₁.nonneg (false, u₁))
      have ht0 : PX₁U₁.pmf (true, u₁) = 0 :=
        le_antisymm (by linarith [PX₁U₁.nonneg (false, u₁)]) (PX₁U₁.nonneg (true, u₁))
      simp [h0, hf0, ht0]
    · dsimp only [PX₁U₁]; field_simp [h0]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hfst : PX₁U₁.fst = (dsbsDist p hp0 hp1).fst := by
    rw [← map_fst_eq_fst, map_comp_eq, ← map_fst_eq_fst, ← hmarg, map_comp_eq]; rfl
  have hf : ∑ u₁ : U₁, PX₁U₁.pmf (false, u₁) = 1 / 2 := by
    change PX₁U₁.fst.pmf false = 1 / 2
    rw [hfst]; simp [ProbDist.fst, dsbsDist]; ring
  have ht : ∑ u₁ : U₁, PX₁U₁.pmf (true, u₁) = 1 / 2 := by
    change PX₁U₁.fst.pmf true = 1 / 2
    rw [hfst]; simp [ProbDist.fst, dsbsDist]; ring
  linarith

/-- Zero mean `E[b(U₂)] = 0` when `(X₁, X₂) ~ DSBS(p)`. -/
theorem btPosteriorB_mean_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Q : ProbDist (Bool × Bool × U₁ × U₂))
    (hmarg : Q.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0 hp1) :
    ∑ u₂ : U₂, (margU₂ Q).pmf u₂ * btPosteriorB Q u₂ = 0 := by
  classical
  set PX₂U₂ := Q.map (fun t => (t.2.1, t.2.2.2))
  have hterm : ∀ u₂ : U₂, (margU₂ Q).pmf u₂ * btPosteriorB Q u₂ =
      PX₂U₂.pmf (false, u₂) - PX₂U₂.pmf (true, u₂) := by
    intro u₂
    have hsum : PX₂U₂.pmf (false, u₂) + PX₂U₂.pmf (true, u₂) = (margU₂ Q).pmf u₂ := by
      have hfst : PX₂U₂.snd = margU₂ Q := by rw [← map_snd_eq_snd, map_comp_eq]; rfl
      have := congrArg (fun R => ProbDist.pmf R u₂) hfst
      simpa [ProbDist.snd, Fintype.sum_bool, add_comm] using this
    unfold btPosteriorB; dsimp only
    split_ifs with h0
    · have hf0 : PX₂U₂.pmf (false, u₂) = 0 :=
        le_antisymm (by linarith [PX₂U₂.nonneg (true, u₂)]) (PX₂U₂.nonneg (false, u₂))
      have ht0 : PX₂U₂.pmf (true, u₂) = 0 :=
        le_antisymm (by linarith [PX₂U₂.nonneg (false, u₂)]) (PX₂U₂.nonneg (true, u₂))
      simp [h0, hf0, ht0]
    · dsimp only [PX₂U₂]; field_simp [h0]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hfst : PX₂U₂.fst = (dsbsDist p hp0 hp1).snd := by
    rw [← map_fst_eq_fst, map_comp_eq, ← map_snd_eq_snd, ← hmarg, map_comp_eq]; rfl
  have hf : ∑ u₂ : U₂, PX₂U₂.pmf (false, u₂) = 1 / 2 := by
    change PX₂U₂.fst.pmf false = 1 / 2
    rw [hfst]; simp [ProbDist.snd, dsbsDist]; ring
  have ht : ∑ u₂ : U₂, PX₂U₂.pmf (true, u₂) = 1 / 2 := by
    change PX₂U₂.fst.pmf true = 1 / 2
    rw [hfst]; simp [ProbDist.snd, dsbsDist]; ring
  linarith

/-- Exact joint PMF factorization under the long Markov chain `U₁ - X₁ - X₂ - U₂`:
    `P(x₁, x₂, u₁, u₂) = P(u₁) P(u₂) ((1 + ρ S(x₁) S(x₂)) / 4) (1 + a(u₁) S(x₁)) (1 + b(u₂) S(x₂))`. -/
theorem bt_joint_pmf_sign_factor {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Q : ProbDist (Bool × Bool × U₁ × U₂))
    (hmarg : Q.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0 hp1)
    (hmk1 : condMutualInfo (Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) = 0)
    (hmk2 : condMutualInfo (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) = 0)
    (x₁ x₂ : Bool) (u₁ : U₁) (u₂ : U₂) :
    Q.pmf (x₁, x₂, u₁, u₂) =
      (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ *
      ((1 + rho p * boolSign x₁ * boolSign x₂) / 4) *
      (1 + btPosteriorA Q u₁ * boolSign x₁) *
      (1 + btPosteriorB Q u₂ * boolSign x₂) := by
  classical
  -- Step 1: `R₁ = (U₁, (X₂, U₂), X₁)` satisfies `R₁ = condIndepDist R₁`.
  let R₁ := Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))
  have hR₁ : R₁ = condIndepDist R₁ := (condMutualInfo_eq_zero_iff R₁).mp hmk1
  have hR₁_pmf : R₁.pmf (u₁, (x₂, u₂), x₁) = Q.pmf (x₁, x₂, u₁, u₂) := by
    let e : (Bool × Bool × U₁ × U₂) ≃ (U₁ × (Bool × U₂) × Bool) :=
      { toFun := fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1)
        invFun := fun s => (s.2.2, s.2.1.1, s.1, s.2.1.2)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩, _⟩ => rfl }
    change (Q.map e).pmf (u₁, (x₂, u₂), x₁) = Q.pmf (e.symm (u₁, (x₂, u₂), x₁))
    unfold ProbDist.map; dsimp only
    rw [Finset.sum_eq_single (e.symm (u₁, (x₂, u₂), x₁))]
    · simp
    · intro a _ hne
      have : e a ≠ (u₁, (x₂, u₂), x₁) := fun h => hne (e.symm_apply_eq.mpr h.symm).symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Step 2: `R₁_z = X₁` has pmf `1/2`.
  have hX₁_pmf : (R₁.map (fun t => t.2.2)).pmf x₁ = 1 / 2 := by
    have heq : R₁.map (fun t => t.2.2) = (dsbsDist p hp0 hp1).fst := by
      dsimp only [R₁]; rw [map_comp_eq, ← map_fst_eq_fst, ← hmarg, map_comp_eq]; rfl
    rw [heq]; cases x₁ <;> simp [ProbDist.fst, dsbsDist] <;> ring
  have h1 : Q.pmf (x₁, x₂, u₁, u₂) =
      2 * (Q.map (fun t => (t.1, t.2.2.1))).pmf (x₁, u₁) *
          (Q.map (fun t => (t.1, t.2.1, t.2.2.2))).pmf (x₁, x₂, u₂) := by
    rw [← hR₁_pmf, hR₁]
    change (if (R₁.map (fun t => t.2.2)).pmf x₁ = 0 then 0 else
      (R₁.map (fun t => (t.1, t.2.2))).pmf (u₁, x₁) *
      (R₁.map (fun t => (t.2.1, t.2.2))).pmf ((x₂, u₂), x₁) /
      (R₁.map (fun t => t.2.2)).pmf x₁) = _
    rw [hX₁_pmf, if_neg (by norm_num)]
    have hA : (R₁.map (fun t => (t.1, t.2.2))).pmf (u₁, x₁) =
        (Q.map (fun t => (t.1, t.2.2.1))).pmf (x₁, u₁) := by
      dsimp only [R₁]; rw [map_comp_eq]
      unfold ProbDist.map; dsimp only
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h : t.1 = x₁ ∧ t.2.2.1 = u₁ <;> simp [Prod.mk.injEq, and_comm, h]
    have hB : (R₁.map (fun t => (t.2.1, t.2.2))).pmf ((x₂, u₂), x₁) =
        (Q.map (fun t => (t.1, t.2.1, t.2.2.2))).pmf (x₁, x₂, u₂) := by
      dsimp only [R₁]; rw [map_comp_eq]
      unfold ProbDist.map; dsimp only
      refine Finset.sum_congr rfl fun t _ => ?_
      have : ((t.2.1, t.2.2.2), t.1) = ((x₂, u₂), x₁) ↔ (t.1, t.2.1, t.2.2.2) = (x₁, x₂, u₂) := by
        simp [Prod.mk.injEq]; tauto
      simp [this]
    rw [hA, hB]; ring
  -- Step 3: From `hmk2` (`U₂ - X₂ - (X₁, U₁)`), marginalizing `U₁` gives `U₂ - X₂ - X₁`.
  -- Specifically, `R₂' = (U₂, X₁, X₂)` satisfies `P(u₂, x₁, x₂) = 2 * P(x₁, x₂) * P(x₂, u₂)`.
  have hmk2_short : condMutualInfo (Q.map (fun t => (t.2.2.2, t.1, t.2.1))) = 0 := by
    -- Data processing: `0 ≤ I(U₂; X₁ | X₂) ≤ I(U₂; X₁, U₁ | X₂) = 0`.
    have hge : 0 ≤ condMutualInfo (Q.map (fun t => (t.2.2.2, t.1, t.2.1))) :=
      condMutualInfo_nonneg _
    have hle : condMutualInfo (Q.map (fun t => (t.2.2.2, t.1, t.2.1))) ≤
        condMutualInfo (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) := by
      -- Express as `condMutualInfo_map_snd_le` or `condMutualInfo` chain rule:
      -- `I(A; B | C) ≤ I(A; (B, D) | C)` because `I(A; (B, D) | C) - I(A; B | C) = I(A; D | B, C) ≥ 0`.
      let T := Q.map (fun t => (t.2.2.2, t.2.2.1, (t.1, t.2.1)))
      have hTnn : 0 ≤ condMutualInfo T := condMutualInfo_nonneg T
      have hdiff : condMutualInfo (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) -
          condMutualInfo (Q.map (fun t => (t.2.2.2, t.1, t.2.1))) = condMutualInfo T := by
        unfold condMutualInfo T
        dsimp only
        rw [map_comp_eq, map_comp_eq, map_comp_eq, map_comp_eq, map_comp_eq, map_comp_eq,
          map_comp_eq, map_comp_eq, map_comp_eq]
        -- Align equivalent joint tuples via `shannonEntropy_map_equiv`
        let e1 : (U₂ × Bool × Bool) ≃ (U₂ × (Bool × Bool)) :=
          { toFun := fun t => (t.1, (t.2.1, t.2.2))
            invFun := fun t => (t.1, t.2.1, t.2.2)
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        let e2 : ((Bool × U₁) × Bool) ≃ (U₁ × (Bool × Bool)) :=
          { toFun := fun t => (t.1.2, (t.1.1, t.2))
            invFun := fun t => ((t.2.1, t.1), t.2.2)
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
        let e3 : (U₂ × (Bool × U₁) × Bool) ≃ (U₂ × U₁ × (Bool × Bool)) :=
          { toFun := fun t => (t.1, t.2.1.2, (t.2.1.1, t.2.2))
            invFun := fun t => (t.1, (t.2.2.1, t.2.1), t.2.2.2)
            left_inv := fun ⟨_, ⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, _, ⟨_, _⟩⟩ => rfl }
        have h1e : shannonEntropy (Q.map (fun t => (t.2.2.2, (t.1, t.2.1)))) =
            shannonEntropy (Q.map (fun t => (t.2.2.2, t.1, t.2.1))) := by
          have : Q.map (fun t => (t.2.2.2, (t.1, t.2.1))) =
              (Q.map (fun t => (t.2.2.2, t.1, t.2.1))).map e1 := by rw [map_comp_eq]; rfl
          rw [this, shannonEntropy_map_equiv e1]
        have h2e : shannonEntropy (Q.map (fun t => (t.2.2.1, (t.1, t.2.1)))) =
            shannonEntropy (Q.map (fun t => ((t.1, t.2.2.1), t.2.1))) := by
          have : Q.map (fun t => (t.2.2.1, (t.1, t.2.1))) =
              (Q.map (fun t => ((t.1, t.2.2.1), t.2.1))).map e2 := by rw [map_comp_eq]; rfl
          rw [this, shannonEntropy_map_equiv e2]
        have h3e : shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.2.1, (t.1, t.2.1)))) =
            shannonEntropy (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) := by
          have : Q.map (fun t => (t.2.2.2, t.2.2.1, (t.1, t.2.1))) =
              (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))).map e3 := by rw [map_comp_eq]; rfl
          rw [this, shannonEntropy_map_equiv e3]
        change shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.1))) +
            shannonEntropy (Q.map (fun t => ((t.1, t.2.2.1), t.2.1))) -
            shannonEntropy (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) -
            shannonEntropy (Q.map (fun t => t.2.1)) -
          (shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.1))) +
            shannonEntropy (Q.map (fun t => (t.1, t.2.1))) -
            shannonEntropy (Q.map (fun t => (t.2.2.2, t.1, t.2.1))) -
            shannonEntropy (Q.map (fun t => t.2.1))) =
          shannonEntropy (Q.map (fun t => (t.2.2.2, (t.1, t.2.1)))) +
            shannonEntropy (Q.map (fun t => (t.2.2.1, (t.1, t.2.1)))) -
            shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.2.1, (t.1, t.2.1)))) -
            shannonEntropy (Q.map (fun t => (t.1, t.2.1)))
        rw [h1e, h2e, h3e]; ring
      linarith
    linarith
  let R₂ := Q.map (fun t => (t.2.2.2, t.1, t.2.1))
  have hR₂ : R₂ = condIndepDist R₂ := (condMutualInfo_eq_zero_iff R₂).mp hmk2_short
  have hX₂_pmf : (R₂.map (fun t => t.2.2)).pmf x₂ = 1 / 2 := by
    have heq : R₂.map (fun t => t.2.2) = (dsbsDist p hp0 hp1).snd := by
      dsimp only [R₂]; rw [map_comp_eq, ← map_snd_eq_snd, ← hmarg, map_comp_eq]; rfl
    rw [heq]; cases x₂ <;> simp [ProbDist.snd, dsbsDist] <;> ring
  have h2 : (Q.map (fun t => (t.1, t.2.1, t.2.2.2))).pmf (x₁, x₂, u₂) =
      2 * (dsbsDist p hp0 hp1).pmf (x₁, x₂) *
          (Q.map (fun t => (t.2.1, t.2.2.2))).pmf (x₂, u₂) := by
    have hR₂_pmf : R₂.pmf (u₂, x₁, x₂) = (Q.map (fun t => (t.1, t.2.1, t.2.2.2))).pmf (x₁, x₂, u₂) := by
      dsimp only [R₂]; unfold ProbDist.map; dsimp only
      refine Finset.sum_congr rfl fun t _ => ?_
      have : (t.2.2.2, t.1, t.2.1) = (u₂, x₁, x₂) ↔ (t.1, t.2.1, t.2.2.2) = (x₁, x₂, u₂) := by
        simp [Prod.mk.injEq]; tauto
      simp [this]
    rw [← hR₂_pmf, hR₂]
    change (if (R₂.map (fun t => t.2.2)).pmf x₂ = 0 then 0 else
      (R₂.map (fun t => (t.1, t.2.2))).pmf (u₂, x₂) *
      (R₂.map (fun t => (t.2.1, t.2.2))).pmf (x₁, x₂) /
      (R₂.map (fun t => t.2.2)).pmf x₂) = _
    rw [hX₂_pmf, if_neg (by norm_num)]
    have hA : (R₂.map (fun t => (t.1, t.2.2))).pmf (u₂, x₂) =
        (Q.map (fun t => (t.2.1, t.2.2.2))).pmf (x₂, u₂) := by
      dsimp only [R₂]; rw [map_comp_eq]; unfold ProbDist.map; dsimp only
      refine Finset.sum_congr rfl fun t _ => ?_
      have : (t.2.2.2, t.2.1) = (u₂, x₂) ↔ (t.2.1, t.2.2.2) = (x₂, u₂) := by
        simp [Prod.mk.injEq]; tauto
      simp [this]
    have hB : (R₂.map (fun t => (t.2.1, t.2.2))).pmf (x₁, x₂) = (dsbsDist p hp0 hp1).pmf (x₁, x₂) := by
      rw [← hmarg]; dsimp only [R₂]; rw [map_comp_eq]; rfl
    rw [hA, hB]; ring
  rw [h1, h2, pmf_X1_U1_eq, pmf_X2_U2_eq, dsbsDist_pmf_sign]
  ring

/-- **Lemma 1(1)**: `P(u₁, u₂) = P(u₁) P(u₂) (1 + ρ a(u₁) b(u₂))`. -/
theorem bt_uv_pmf {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Q : ProbDist (Bool × Bool × U₁ × U₂))
    (hmarg : Q.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0 hp1)
    (hmk1 : condMutualInfo (Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) = 0)
    (hmk2 : condMutualInfo (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) = 0)
    (u₁ : U₁) (u₂ : U₂) :
    (Q.map (fun t => (t.2.2.1, t.2.2.2))).pmf (u₁, u₂) =
      (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ *
      (1 + rho p * btPosteriorA Q u₁ * btPosteriorB Q u₂) := by
  classical
  have hsum : (Q.map (fun t => (t.2.2.1, t.2.2.2))).pmf (u₁, u₂) =
      ∑ x₁ : Bool, ∑ x₂ : Bool, Q.pmf (x₁, x₂, u₁, u₂) := by
    unfold ProbDist.map; dsimp only
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single u₁]
    · rw [Finset.sum_eq_single u₂]
      · simp
      · intro v₂ _ hv₂; simp [Prod.mk.injEq, hv₂]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro v₁ _ hv₁
      exact Finset.sum_eq_zero fun v₂ _ => by simp [Prod.mk.injEq, hv₁]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  simp_rw [bt_joint_pmf_sign_factor hp0 hp1 Q hmarg hmk1 hmk2]
  simp [Fintype.sum_bool, boolSign]
  ring

/-- **Lemma 1(2)** (numerator form):
    `∑_{x₁, x₂} S(x₁) P(x₁, x₂, u₁, u₂) = P(u₁) P(u₂) (a(u₁) + ρ b(u₂))` and
    `∑_{x₁, x₂} S(x₂) P(x₁, x₂, u₁, u₂) = P(u₁) P(u₂) (ρ a(u₁) + b(u₂))`. -/
theorem bt_cond_mean_num {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Q : ProbDist (Bool × Bool × U₁ × U₂))
    (hmarg : Q.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0 hp1)
    (hmk1 : condMutualInfo (Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) = 0)
    (hmk2 : condMutualInfo (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) = 0)
    (u₁ : U₁) (u₂ : U₂) :
    (∑ x₁ : Bool, ∑ x₂ : Bool, boolSign x₁ * Q.pmf (x₁, x₂, u₁, u₂)) =
      (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ * (btPosteriorA Q u₁ + rho p * btPosteriorB Q u₂) ∧
    (∑ x₁ : Bool, ∑ x₂ : Bool, boolSign x₂ * Q.pmf (x₁, x₂, u₁, u₂)) =
      (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ * (rho p * btPosteriorA Q u₁ + btPosteriorB Q u₂) := by
  simp_rw [bt_joint_pmf_sign_factor hp0 hp1 Q hmarg hmk1 hmk2]
  simp [Fintype.sum_bool, boolSign]
  constructor <;> ring

/-- **Lemma 1(3a)**: `I(U₁; U₂) = E_⊗[ψ(ρ A B)]`. -/
theorem bt_mutualInfo_U1_U2 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Q : ProbDist (Bool × Bool × U₁ × U₂))
    (hmarg : Q.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0 hp1)
    (hmk1 : condMutualInfo (Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) = 0)
    (hmk2 : condMutualInfo (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) = 0) :
    mutualInfo (Q.map (fun t => (t.2.2.1, t.2.2.2))) =
      ∑ u₁ : U₁, ∑ u₂ : U₂,
        (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ * psiBits (rho p * btPosteriorA Q u₁ * btPosteriorB Q u₂) := by
  set PUV := Q.map (fun t => (t.2.2.1, t.2.2.2))
  have hfst : PUV.fst = margU₁ Q := by rw [← map_fst_eq_fst, map_comp_eq]; rfl
  have hsnd : PUV.snd = margU₂ Q := by rw [← map_snd_eq_snd, map_comp_eq]; rfl
  rw [mutualInfo_eq_klDivergence, hfst, hsnd]
  unfold klDivergence
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
  rw [bt_uv_pmf hp0 hp1 Q hmarg hmk1 hmk2 u₁ u₂]
  simp only [ProbDist.prod]
  set p1 := (margU₁ Q).pmf u₁
  set p2 := (margU₂ Q).pmf u₂
  set x := rho p * btPosteriorA Q u₁ * btPosteriorB Q u₂
  have hp1_nn : 0 ≤ p1 := (margU₁ Q).nonneg u₁
  have hp2_nn : 0 ≤ p2 := (margU₂ Q).nonneg u₂
  unfold psiBits
  by_cases hprod : p1 * p2 = 0
  · simp [hprod, mul_assoc]
  · have hprod_pos : 0 < p1 * p2 := lt_of_le_of_ne (mul_nonneg hp1_nn hp2_nn) (Ne.symm hprod)
    by_cases hx : 1 + x ≤ 0
    · have hle : p1 * p2 * (1 + x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hprod_pos.le hx
      simp [hle, hx]
    · push_neg at hx
      have hpos : 0 < p1 * p2 * (1 + x) := mul_pos hprod_pos hx
      rw [if_neg (not_le.mpr hpos), if_neg (not_le.mpr hx)]
      rw [mul_div_cancel_left₀ (1 + x) hprod_pos.ne']
      ring

/-- Helper: `I(X₁; U₁) = E[φ(A)]`. -/
theorem bt_mutualInfo_X1_U1 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Q : ProbDist (Bool × Bool × U₁ × U₂))
    (hmarg : Q.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0 hp1) :
    mutualInfo (Q.map (fun t => (t.1, t.2.2.1))) =
      ∑ u₁ : U₁, (margU₁ Q).pmf u₁ * phiBits (btPosteriorA Q u₁) := by
  set PXU := Q.map (fun t => (t.1, t.2.2.1))
  have hfst : PXU.fst = ProbDist.bernoulli (1 / 2) (by norm_num) (by norm_num) := by
    refine probDist_ext fun b => ?_
    have : PXU.fst = (dsbsDist p hp0 hp1).fst := by
      rw [← map_fst_eq_fst, map_comp_eq, ← map_fst_eq_fst, ← hmarg, map_comp_eq]; rfl
    rw [this]; cases b <;> simp [ProbDist.fst, dsbsDist, ProbDist.bernoulli] <;> ring
  have hsnd : PXU.snd = margU₁ Q := by rw [← map_snd_eq_snd, map_comp_eq]; rfl
  unfold mutualInfo
  rw [hfst, shannonEntropy_bernoulli, binaryEntropy_half, hsnd]
  have hsum1 : (1 : ℝ) = ∑ u₁ : U₁, (margU₁ Q).pmf u₁ := (margU₁ Q).sum_one.symm
  unfold shannonEntropy
  rw [Fintype.sum_prod_type_right]
  have hterm : ∀ u₁ : U₁,
      (margU₁ Q).pmf u₁ + negPLogP ((margU₁ Q).pmf u₁) -
        ∑ x₁ : Bool, negPLogP (PXU.pmf (x₁, u₁)) =
      (margU₁ Q).pmf u₁ * phiBits (btPosteriorA Q u₁) := by
    intro u₁
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    set q := (margU₁ Q).pmf u₁
    set a := btPosteriorA Q u₁
    have ha := btPosteriorA_mem_Icc Q u₁
    have hq_nn : 0 ≤ q := (margU₁ Q).nonneg u₁
    have hscale : ∀ r : ℝ, 0 ≤ r →
        negPLogP (q * r) = q * negPLogP r + r * negPLogP q := by
      intro r hr
      rcases hq_nn.eq_or_lt with hq0 | hqpos
      · rw [← hq0]; simp [negPLogP]
      rcases hr.eq_or_lt with hr0 | hrpos
      · rw [← hr0]; simp [negPLogP]
      have hqr : 0 < q * r := mul_pos hqpos hrpos
      simp only [negPLogP, not_le.mpr hqr, not_le.mpr hqpos, not_le.mpr hrpos, ↓reduceIte, log2]
      rw [Real.log_mul hqpos.ne' hrpos.ne']
      ring
    rw [Fintype.sum_bool]
    have hf : PXU.pmf (false, u₁) = q * ((1 + a) / 2) := by
      rw [pmf_X1_U1_eq]; simp [boolSign, q, a]; ring
    have ht : PXU.pmf (true, u₁) = q * ((1 - a) / 2) := by
      rw [pmf_X1_U1_eq]; simp [boolSign, q, a]; ring
    rw [hf, ht, hscale ((1 + a) / 2) (by linarith [ha.1]), hscale ((1 - a) / 2) (by linarith [ha.2])]
    unfold phiBits binaryEntropy
    have h1sub : 1 - (1 + a) / 2 = (1 - a) / 2 := by ring
    rw [h1sub]
    ring
  calc 1 + ∑ u₁ : U₁, negPLogP ((margU₁ Q).pmf u₁) -
        ∑ u₁ : U₁, ∑ x₁ : Bool, negPLogP (PXU.pmf (x₁, u₁))
      = ∑ u₁ : U₁, ((margU₁ Q).pmf u₁ + negPLogP ((margU₁ Q).pmf u₁) -
          ∑ x₁ : Bool, negPLogP (PXU.pmf (x₁, u₁))) := by
        rw [hsum1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = ∑ u₁ : U₁, (margU₁ Q).pmf u₁ * phiBits (btPosteriorA Q u₁) :=
        Finset.sum_congr rfl fun u₁ _ => hterm u₁

/-- Helper: `I(X₂; U₂) = E[φ(B)]`. -/
theorem bt_mutualInfo_X2_U2 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Q : ProbDist (Bool × Bool × U₁ × U₂))
    (hmarg : Q.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0 hp1) :
    mutualInfo (Q.map (fun t => (t.2.1, t.2.2.2))) =
      ∑ u₂ : U₂, (margU₂ Q).pmf u₂ * phiBits (btPosteriorB Q u₂) := by
  let Q' : ProbDist (Bool × Bool × U₂ × U₁) :=
    Q.map (fun t => (t.2.1, t.1, t.2.2.2, t.2.2.1))
  have hmarg' : Q'.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0 hp1 := by
    dsimp only [Q']; rw [map_comp_eq]
    have : Q.map (fun t => (t.2.1, t.1)) = (dsbsDist p hp0 hp1).map Prod.swap := by
      rw [← hmarg, map_comp_eq]; rfl
    change Q.map (fun t => (t.2.1, t.1)) = dsbsDist p hp0 hp1
    rw [this]
    refine probDist_ext fun xy => ?_
    cases xy with | mk x₁ x₂ =>
    cases x₁ <;> cases x₂ <;> simp [ProbDist.map, dsbsDist, Fintype.sum_prod_type]
  have h1 : Q'.map (fun t => (t.1, t.2.2.1)) = Q.map (fun t => (t.2.1, t.2.2.2)) := by
    dsimp only [Q']; rw [map_comp_eq]; rfl
  have h2 : margU₁ Q' = margU₂ Q := by
    unfold margU₁ margU₂; dsimp only [Q']; rw [map_comp_eq]; rfl
  have h3 : ∀ u₂, btPosteriorA Q' u₂ = btPosteriorB Q u₂ := fun u₂ => by
    unfold btPosteriorA btPosteriorB
    rw [h2, h1]
  rw [← h1, bt_mutualInfo_X1_U1 hp0 hp1 Q' hmarg', h2]
  exact Finset.sum_congr rfl fun u₂ _ => by rw [h3 u₂]

/-- **Lemma 1(3b)**: `I(X₁, X₂; U₁, U₂) = E[φ(A)] + E[φ(B)] - E_⊗[ψ(ρ A B)]`. -/
theorem bt_mutualInfo_X1X2_U1U2 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Q : ProbDist (Bool × Bool × U₁ × U₂))
    (hmarg : Q.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0 hp1)
    (hmk1 : condMutualInfo (Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) = 0)
    (hmk2 : condMutualInfo (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) = 0) :
    mutualInfo (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) =
      (∑ u₁ : U₁, (margU₁ Q).pmf u₁ * phiBits (btPosteriorA Q u₁)) +
      (∑ u₂ : U₂, (margU₂ Q).pmf u₂ * phiBits (btPosteriorB Q u₂)) -
      (∑ u₁ : U₁, ∑ u₂ : U₂,
        (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ * psiBits (rho p * btPosteriorA Q u₁ * btPosteriorB Q u₂)) := by
  rw [← bt_mutualInfo_X1_U1 hp0 hp1 Q hmarg, ← bt_mutualInfo_X2_U2 hp0 hp1 Q hmarg,
      ← bt_mutualInfo_U1_U2 hp0 hp1 Q hmarg hmk1 hmk2]
  -- Algebraic entropy identity: from `hmk1` (`U₁ - X₁ - (X₂, U₂)`) and `hmk2` (`U₂ - X₂ - (X₁, U₁)`),
  -- `H(X₁, X₂, U₁, U₂) = H(X₁, U₁) + H(X₂, U₂) + H(X₁, X₂) - H(X₁) - H(X₂)`.
  -- Proof: `hmk1` says `H(U₁, X₁) + H(X₂, U₂, X₁) - H(U₁, X₂, U₂, X₁) - H(X₁) = 0`.
  -- `hmk2_short` (`U₂ - X₂ - X₁`) says `H(U₂, X₂) + H(X₁, X₂) - H(U₂, X₁, X₂) - H(X₂) = 0`.
  -- Adding these two gives `H(U₁, X₁) + H(U₂, X₂) + H(X₁, X₂) - H(X₁) - H(X₂) = H(U₁, X₂, U₂, X₁)`!
  -- Let's verify `I(U₂; X₁ | X₂) = 0`:
  have hmk2_short : condMutualInfo (Q.map (fun t => (t.2.2.2, t.1, t.2.1))) = 0 := by
    have hge := condMutualInfo_nonneg (Q.map (fun t => (t.2.2.2, t.1, t.2.1)))
    let T := Q.map (fun t => (t.2.2.2, t.2.2.1, (t.1, t.2.1)))
    have hTnn := condMutualInfo_nonneg T
    have hdiff : condMutualInfo (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) -
        condMutualInfo (Q.map (fun t => (t.2.2.2, t.1, t.2.1))) = condMutualInfo T := by
      unfold condMutualInfo T; dsimp only
      rw [map_comp_eq, map_comp_eq, map_comp_eq, map_comp_eq, map_comp_eq, map_comp_eq,
        map_comp_eq, map_comp_eq, map_comp_eq]
      let e1 : (U₂ × Bool × Bool) ≃ (U₂ × (Bool × Bool)) :=
        ⟨fun t => (t.1, (t.2.1, t.2.2)), fun t => (t.1, t.2.1, t.2.2),
         fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
      let e2 : ((Bool × U₁) × Bool) ≃ (U₁ × (Bool × Bool)) :=
        ⟨fun t => (t.1.2, (t.1.1, t.2)), fun t => ((t.2.1, t.1), t.2.2),
         fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, ⟨_, _⟩⟩ => rfl⟩
      let e3 : (U₂ × (Bool × U₁) × Bool) ≃ (U₂ × U₁ × (Bool × Bool)) :=
        ⟨fun t => (t.1, t.2.1.2, (t.2.1.1, t.2.2)), fun t => (t.1, (t.2.2.1, t.2.1), t.2.2.2),
         fun ⟨_, ⟨_, _⟩, _⟩ => rfl, fun ⟨_, _, ⟨_, _⟩⟩ => rfl⟩
      have h1e : shannonEntropy (Q.map (fun t => (t.2.2.2, (t.1, t.2.1)))) =
          shannonEntropy (Q.map (fun t => (t.2.2.2, t.1, t.2.1))) := by
        have : Q.map (fun t => (t.2.2.2, (t.1, t.2.1))) =
            (Q.map (fun t => (t.2.2.2, t.1, t.2.1))).map e1 := by rw [map_comp_eq]; rfl
        rw [this, shannonEntropy_map_equiv e1]
      have h2e : shannonEntropy (Q.map (fun t => (t.2.2.1, (t.1, t.2.1)))) =
          shannonEntropy (Q.map (fun t => ((t.1, t.2.2.1), t.2.1))) := by
        have : Q.map (fun t => (t.2.2.1, (t.1, t.2.1))) =
            (Q.map (fun t => ((t.1, t.2.2.1), t.2.1))).map e2 := by rw [map_comp_eq]; rfl
        rw [this, shannonEntropy_map_equiv e2]
      have h3e : shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.2.1, (t.1, t.2.1)))) =
          shannonEntropy (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) := by
        have : Q.map (fun t => (t.2.2.2, t.2.2.1, (t.1, t.2.1))) =
            (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))).map e3 := by rw [map_comp_eq]; rfl
        rw [this, shannonEntropy_map_equiv e3]
      change shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.1))) +
          shannonEntropy (Q.map (fun t => ((t.1, t.2.2.1), t.2.1))) -
          shannonEntropy (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) -
          shannonEntropy (Q.map (fun t => t.2.1)) -
        (shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.1))) +
          shannonEntropy (Q.map (fun t => (t.1, t.2.1))) -
          shannonEntropy (Q.map (fun t => (t.2.2.2, t.1, t.2.1))) -
          shannonEntropy (Q.map (fun t => t.2.1))) =
        shannonEntropy (Q.map (fun t => (t.2.2.2, (t.1, t.2.1)))) +
          shannonEntropy (Q.map (fun t => (t.2.2.1, (t.1, t.2.1)))) -
          shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.2.1, (t.1, t.2.1)))) -
          shannonEntropy (Q.map (fun t => (t.1, t.2.1)))
      rw [h1e, h2e, h3e]; ring
    linarith
  -- Unfold all entropies and align equivalent tuple permutations
  unfold condMutualInfo at hmk1 hmk2_short
  unfold mutualInfo
  dsimp only at hmk1 hmk2_short ⊢
  simp only [← map_fst_eq_fst, ← map_snd_eq_snd, map_comp_eq] at hmk1 hmk2_short ⊢
  have eq1 : shannonEntropy (Q.map (fun t => (t.2.2.1, t.1))) =
      shannonEntropy (Q.map (fun t => (t.1, t.2.2.1))) := by
    have : Q.map (fun t => (t.2.2.1, t.1)) = (Q.map (fun t => (t.1, t.2.2.1))).map (Equiv.prodComm _ _) := by
      rw [map_comp_eq]; rfl
    rw [this, shannonEntropy_map_equiv (Equiv.prodComm _ _)]
  have eq2 : shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.1))) =
      shannonEntropy (Q.map (fun t => (t.2.1, t.2.2.2))) := by
    have : Q.map (fun t => (t.2.2.2, t.2.1)) = (Q.map (fun t => (t.2.1, t.2.2.2))).map (Equiv.prodComm _ _) := by
      rw [map_comp_eq]; rfl
    rw [this, shannonEntropy_map_equiv (Equiv.prodComm _ _)]
  have eq3 : shannonEntropy (Q.map (fun t => ((t.2.1, t.2.2.2), t.1))) =
      shannonEntropy (Q.map (fun t => (t.2.2.2, t.1, t.2.1))) := by
    let e : (U₂ × Bool × Bool) ≃ ((Bool × U₂) × Bool) :=
      ⟨fun t => ((t.2.2, t.1), t.2.1), fun t => (t.1.2, t.2, t.1.1),
       fun ⟨_, _, _⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
    have : Q.map (fun t => ((t.2.1, t.2.2.2), t.1)) =
        (Q.map (fun t => (t.2.2.2, t.1, t.2.1))).map e := by rw [map_comp_eq]; rfl
    rw [this, shannonEntropy_map_equiv e]
  have eq4 : shannonEntropy (Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) =
      shannonEntropy (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) := by
    let e : ((Bool × Bool) × (U₁ × U₂)) ≃ (U₁ × (Bool × U₂) × Bool) :=
      ⟨fun t => (t.2.1, (t.1.2, t.2.2), t.1.1), fun t => ((t.2.2, t.2.1.1), (t.1, t.2.1.2)),
       fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl, fun ⟨_, ⟨_, _⟩, _⟩ => rfl⟩
    have : Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1)) =
        (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))).map e := by rw [map_comp_eq]; rfl
    rw [this, shannonEntropy_map_equiv e]
  change shannonEntropy (Q.map (fun t => (t.2.2.1, t.1))) +
      shannonEntropy (Q.map (fun t => ((t.2.1, t.2.2.2), t.1))) -
      shannonEntropy (Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) -
      shannonEntropy (Q.map (fun t => t.1)) = 0 at hmk1
  change shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.1))) +
      shannonEntropy (Q.map (fun t => (t.1, t.2.1))) -
      shannonEntropy (Q.map (fun t => (t.2.2.2, t.1, t.2.1))) -
      shannonEntropy (Q.map (fun t => t.2.1)) = 0 at hmk2_short
  rw [eq1, eq3, eq4] at hmk1
  rw [eq2] at hmk2_short
  change shannonEntropy (Q.map (fun t => (t.1, t.2.1))) +
      shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.2.2))) -
      shannonEntropy (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) =
    (shannonEntropy (Q.map (fun t => t.1)) + shannonEntropy (Q.map (fun t => t.2.2.1)) -
      shannonEntropy (Q.map (fun t => (t.1, t.2.2.1)))) +
    (shannonEntropy (Q.map (fun t => t.2.1)) + shannonEntropy (Q.map (fun t => t.2.2.2)) -
      shannonEntropy (Q.map (fun t => (t.2.1, t.2.2.2)))) -
    (shannonEntropy (Q.map (fun t => t.2.2.1)) + shannonEntropy (Q.map (fun t => t.2.2.2)) -
      shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.2.2))))
  linarith

/-- **Lemma 1(4)**: MAP distortion lower bound and exact attainment. -/
theorem bt_map_distortion_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Q : ProbDist (Bool × Bool × U₁ × U₂))
    (hmarg : Q.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0 hp1)
    (hmk1 : condMutualInfo (Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) = 0)
    (hmk2 : condMutualInfo (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) = 0)
    (g₁ g₂ : U₁ × U₂ → Bool) :
    (1 - ∑ u₁ : U₁, ∑ u₂ : U₂,
        (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ * |btPosteriorA Q u₁ + rho p * btPosteriorB Q u₂|) / 2 ≤
      ∑ t : Bool × Bool × U₁ × U₂, Q.pmf t * binHamming.dist t.1 (g₁ (t.2.2.1, t.2.2.2)) ∧
    (1 - ∑ u₁ : U₁, ∑ u₂ : U₂,
        (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ * |rho p * btPosteriorA Q u₁ + btPosteriorB Q u₂|) / 2 ≤
      ∑ t : Bool × Bool × U₁ × U₂, Q.pmf t * binHamming.dist t.2.1 (g₂ (t.2.2.1, t.2.2.2)) := by
  have hham : ∀ x y : Bool, binHamming.dist x y = (1 - boolSign x * boolSign y) / 2 := fun x y => by
    cases x <;> cases y <;> norm_num [binHamming, boolSign]
  -- Reorder the 4-way sum cleanly via `Fintype.sum_equiv`
  have hreord : ∀ (f : Bool → Bool → U₁ → U₂ → ℝ),
      (∑ t : Bool × Bool × U₁ × U₂, f t.1 t.2.1 t.2.2.1 t.2.2.2) =
        ∑ u₁ : U₁, ∑ u₂ : U₂, ∑ x₁ : Bool, ∑ x₂ : Bool, f x₁ x₂ u₁ u₂ := by
    intro f
    let e : (Bool × Bool × U₁ × U₂) ≃ (U₁ × U₂ × Bool × Bool) :=
      ⟨fun t => (t.2.2.1, t.2.2.2, t.1, t.2.1), fun s => (s.2.2.1, s.2.2.2, s.1, s.2.1),
       fun ⟨_, _, _, _⟩ => rfl, fun ⟨_, _, _, _⟩ => rfl⟩
    rw [Fintype.sum_equiv e (fun t => f t.1 t.2.1 t.2.2.1 t.2.2.2)
      (fun s => f s.2.2.1 s.2.2.2 s.1 s.2.1) (fun _ => rfl)]
    simp only [Fintype.sum_prod_type]
  have h1' : (∑ t : Bool × Bool × U₁ × U₂, Q.pmf t * binHamming.dist t.1 (g₁ (t.2.2.1, t.2.2.2))) =
      (1 - ∑ u₁ : U₁, ∑ u₂ : U₂, (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ *
        (btPosteriorA Q u₁ + rho p * btPosteriorB Q u₂) * boolSign (g₁ (u₁, u₂))) / 2 := by
    have hsplit : (∑ t : Bool × Bool × U₁ × U₂, Q.pmf t * binHamming.dist t.1 (g₁ (t.2.2.1, t.2.2.2))) =
        (∑ t : Bool × Bool × U₁ × U₂, Q.pmf t -
          ∑ t : Bool × Bool × U₁ × U₂, Q.pmf t * (boolSign t.1 * boolSign (g₁ (t.2.2.1, t.2.2.2)))) / 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => by rw [hham]; ring
    rw [hsplit, Q.sum_one]
    congr 2
    rw [hreord (fun x₁ x₂ u₁ u₂ => Q.pmf (x₁, x₂, u₁, u₂) * (boolSign x₁ * boolSign (g₁ (u₁, u₂))))]
    refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
    have hpull : (∑ x₁ : Bool, ∑ x₂ : Bool, Q.pmf (x₁, x₂, u₁, u₂) * (boolSign x₁ * boolSign (g₁ (u₁, u₂)))) =
        (∑ x₁ : Bool, ∑ x₂ : Bool, boolSign x₁ * Q.pmf (x₁, x₂, u₁, u₂)) * boolSign (g₁ (u₁, u₂)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₂ _ => by ring
    rw [hpull, (bt_cond_mean_num hp0 hp1 Q hmarg hmk1 hmk2 u₁ u₂).1]
  have h2' : (∑ t : Bool × Bool × U₁ × U₂, Q.pmf t * binHamming.dist t.2.1 (g₂ (t.2.2.1, t.2.2.2))) =
      (1 - ∑ u₁ : U₁, ∑ u₂ : U₂, (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ *
        (rho p * btPosteriorA Q u₁ + btPosteriorB Q u₂) * boolSign (g₂ (u₁, u₂))) / 2 := by
    have hsplit : (∑ t : Bool × Bool × U₁ × U₂, Q.pmf t * binHamming.dist t.2.1 (g₂ (t.2.2.1, t.2.2.2))) =
        (∑ t : Bool × Bool × U₁ × U₂, Q.pmf t -
          ∑ t : Bool × Bool × U₁ × U₂, Q.pmf t * (boolSign t.2.1 * boolSign (g₂ (t.2.2.1, t.2.2.2)))) / 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => by rw [hham]; ring
    rw [hsplit, Q.sum_one]
    congr 2
    rw [hreord (fun x₁ x₂ u₁ u₂ => Q.pmf (x₁, x₂, u₁, u₂) * (boolSign x₂ * boolSign (g₂ (u₁, u₂))))]
    refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
    have hpull : (∑ x₁ : Bool, ∑ x₂ : Bool, Q.pmf (x₁, x₂, u₁, u₂) * (boolSign x₂ * boolSign (g₂ (u₁, u₂)))) =
        (∑ x₁ : Bool, ∑ x₂ : Bool, boolSign x₂ * Q.pmf (x₁, x₂, u₁, u₂)) * boolSign (g₂ (u₁, u₂)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₂ _ => by ring
    rw [hpull, (bt_cond_mean_num hp0 hp1 Q hmarg hmk1 hmk2 u₁ u₂).2]
  rw [h1', h2']
  constructor
  · refine div_le_div_of_nonneg_right (sub_le_sub_left ?_ 1) (by norm_num)
    refine Finset.sum_le_sum fun u₁ _ => Finset.sum_le_sum fun u₂ _ => ?_
    have hnn := mul_nonneg ((margU₁ Q).nonneg u₁) ((margU₂ Q).nonneg u₂)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hnn
    calc (btPosteriorA Q u₁ + rho p * btPosteriorB Q u₂) * boolSign (g₁ (u₁, u₂))
        ≤ |(btPosteriorA Q u₁ + rho p * btPosteriorB Q u₂) * boolSign (g₁ (u₁, u₂))| := le_abs_self _
      _ = |btPosteriorA Q u₁ + rho p * btPosteriorB Q u₂| := by rw [abs_mul, boolSign_abs, mul_one]
  · refine div_le_div_of_nonneg_right (sub_le_sub_left ?_ 1) (by norm_num)
    refine Finset.sum_le_sum fun u₁ _ => Finset.sum_le_sum fun u₂ _ => ?_
    have hnn := mul_nonneg ((margU₁ Q).nonneg u₁) ((margU₂ Q).nonneg u₂)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hnn
    calc (rho p * btPosteriorA Q u₁ + btPosteriorB Q u₂) * boolSign (g₂ (u₁, u₂))
        ≤ |(rho p * btPosteriorA Q u₁ + btPosteriorB Q u₂) * boolSign (g₂ (u₁, u₂))| := le_abs_self _
      _ = |rho p * btPosteriorA Q u₁ + btPosteriorB Q u₂| := by rw [abs_mul, boolSign_abs, mul_one]

/-- Exact MAP distortion attainment for `g₁^*(u₁, u₂) = decide (a(u₁) + ρ b(u₂) < 0)`. -/
theorem bt_map_distortion_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Q : ProbDist (Bool × Bool × U₁ × U₂))
    (hmarg : Q.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0 hp1)
    (hmk1 : condMutualInfo (Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) = 0)
    (hmk2 : condMutualInfo (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) = 0) :
    let g₁ : U₁ × U₂ → Bool := fun u => decide (btPosteriorA Q u.1 + rho p * btPosteriorB Q u.2 < 0)
    let g₂ : U₁ × U₂ → Bool := fun u => decide (rho p * btPosteriorA Q u.1 + btPosteriorB Q u.2 < 0)
    (∑ t : Bool × Bool × U₁ × U₂, Q.pmf t * binHamming.dist t.1 (g₁ (t.2.2.1, t.2.2.2))) =
      (1 - ∑ u₁ : U₁, ∑ u₂ : U₂,
        (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ * |btPosteriorA Q u₁ + rho p * btPosteriorB Q u₂|) / 2 ∧
    (∑ t : Bool × Bool × U₁ × U₂, Q.pmf t * binHamming.dist t.2.1 (g₂ (t.2.2.1, t.2.2.2))) =
      (1 - ∑ u₁ : U₁, ∑ u₂ : U₂,
        (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ * |rho p * btPosteriorA Q u₁ + btPosteriorB Q u₂|) / 2 := by
  classical
  intro g₁ g₂
  have hham : ∀ x y : Bool, binHamming.dist x y = (1 - boolSign x * boolSign y) / 2 := fun x y => by
    cases x <;> cases y <;> norm_num [binHamming, boolSign]
  have hreord : ∀ (f : Bool → Bool → U₁ → U₂ → ℝ),
      (∑ t : Bool × Bool × U₁ × U₂, f t.1 t.2.1 t.2.2.1 t.2.2.2) =
        ∑ u₁ : U₁, ∑ u₂ : U₂, ∑ x₁ : Bool, ∑ x₂ : Bool, f x₁ x₂ u₁ u₂ := by
    intro f
    let e : (Bool × Bool × U₁ × U₂) ≃ (U₁ × U₂ × Bool × Bool) :=
      ⟨fun t => (t.2.2.1, t.2.2.2, t.1, t.2.1), fun s => (s.2.2.1, s.2.2.2, s.1, s.2.1),
       fun ⟨_, _, _, _⟩ => rfl, fun ⟨_, _, _, _⟩ => rfl⟩
    rw [Fintype.sum_equiv e (fun t => f t.1 t.2.1 t.2.2.1 t.2.2.2)
      (fun s => f s.2.2.1 s.2.2.2 s.1 s.2.1) (fun _ => rfl)]
    simp only [Fintype.sum_prod_type]
  have hsign_abs : ∀ z : ℝ, z * boolSign (decide (z < 0)) = |z| := fun z => by
    by_cases hz : z < 0
    · simp [hz, boolSign, abs_of_neg hz]
    · push_neg at hz; simp [not_lt.mpr hz, boolSign, abs_of_nonneg hz]
  constructor
  · have hsplit : (∑ t : Bool × Bool × U₁ × U₂, Q.pmf t * binHamming.dist t.1 (g₁ (t.2.2.1, t.2.2.2))) =
        (∑ t : Bool × Bool × U₁ × U₂, Q.pmf t -
          ∑ t : Bool × Bool × U₁ × U₂, Q.pmf t * (boolSign t.1 * boolSign (g₁ (t.2.2.1, t.2.2.2)))) / 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => by rw [hham]; ring
    rw [hsplit, Q.sum_one]
    congr 2
    rw [hreord (fun x₁ x₂ u₁ u₂ => Q.pmf (x₁, x₂, u₁, u₂) * (boolSign x₁ * boolSign (g₁ (u₁, u₂))))]
    refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
    have hpull : (∑ x₁ : Bool, ∑ x₂ : Bool, Q.pmf (x₁, x₂, u₁, u₂) * (boolSign x₁ * boolSign (g₁ (u₁, u₂)))) =
        (∑ x₁ : Bool, ∑ x₂ : Bool, boolSign x₁ * Q.pmf (x₁, x₂, u₁, u₂)) * boolSign (g₁ (u₁, u₂)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₂ _ => by ring
    rw [hpull, (bt_cond_mean_num hp0 hp1 Q hmarg hmk1 hmk2 u₁ u₂).1, mul_assoc, hsign_abs]
  · have hsplit : (∑ t : Bool × Bool × U₁ × U₂, Q.pmf t * binHamming.dist t.2.1 (g₂ (t.2.2.1, t.2.2.2))) =
        (∑ t : Bool × Bool × U₁ × U₂, Q.pmf t -
          ∑ t : Bool × Bool × U₁ × U₂, Q.pmf t * (boolSign t.2.1 * boolSign (g₂ (t.2.2.1, t.2.2.2)))) / 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => by rw [hham]; ring
    rw [hsplit, Q.sum_one]
    congr 2
    rw [hreord (fun x₁ x₂ u₁ u₂ => Q.pmf (x₁, x₂, u₁, u₂) * (boolSign x₂ * boolSign (g₂ (u₁, u₂))))]
    refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
    have hpull : (∑ x₁ : Bool, ∑ x₂ : Bool, Q.pmf (x₁, x₂, u₁, u₂) * (boolSign x₂ * boolSign (g₂ (u₁, u₂)))) =
        (∑ x₁ : Bool, ∑ x₂ : Bool, boolSign x₂ * Q.pmf (x₁, x₂, u₁, u₂)) * boolSign (g₂ (u₁, u₂)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₂ _ => by ring
    rw [hpull, (bt_cond_mean_num hp0 hp1 Q hmarg hmk1 hmk2 u₁ u₂).2, mul_assoc, hsign_abs]

/-! ### Converse Construction from Zero-Mean Laws on `[-1, 1]` -/

/-- Construct a valid Berger–Tung joint distribution on `Bool × Bool × U₁ × U₂` from any
    pair of zero-mean finite laws `(P₁, a)` and `(P₂, b)` on `[-1, 1]`. -/
noncomputable def btFromPosteriorMeans {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P₁ : ProbDist U₁) (P₂ : ProbDist U₂) (a : U₁ → ℝ) (b : U₂ → ℝ)
    (ha : ∀ u₁, -1 ≤ a u₁ ∧ a u₁ ≤ 1) (hb : ∀ u₂, -1 ≤ b u₂ ∧ b u₂ ≤ 1)
    (ha0 : ∑ u₁ : U₁, P₁.pmf u₁ * a u₁ = 0) (hb0 : ∑ u₂ : U₂, P₂.pmf u₂ * b u₂ = 0) :
    ProbDist (Bool × Bool × U₁ × U₂) where
  pmf := fun t =>
    (dsbsDist p hp0 hp1).pmf (t.1, t.2.1) *
    (P₁.pmf t.2.2.1 * (1 + a t.2.2.1 * boolSign t.1)) *
    (P₂.pmf t.2.2.2 * (1 + b t.2.2.2 * boolSign t.2.1))
  nonneg := fun t => by
    have h1 : 0 ≤ 1 + a t.2.2.1 * boolSign t.1 := by
      cases t.1 <;> simp [boolSign] <;> linarith [(ha t.2.2.1).1, (ha t.2.2.1).2]
    have h2 : 0 ≤ 1 + b t.2.2.2 * boolSign t.2.1 := by
      cases t.2.1 <;> simp [boolSign] <;> linarith [(hb t.2.2.2).1, (hb t.2.2.2).2]
    exact mul_nonneg (mul_nonneg ((dsbsDist p hp0 hp1).nonneg _)
      (mul_nonneg (P₁.nonneg _) h1)) (mul_nonneg (P₂.nonneg _) h2)
  sum_one := by
    have hsum1 : ∀ x₁ : Bool, ∑ u₁ : U₁, P₁.pmf u₁ * (1 + a u₁ * boolSign x₁) = 1 := fun x₁ => by
      simp_rw [mul_add, mul_one, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul,
        P₁.sum_one, ha0, zero_mul, add_zero]
    have hsum2 : ∀ x₂ : Bool, ∑ u₂ : U₂, P₂.pmf u₂ * (1 + b u₂ * boolSign x₂) = 1 := fun x₂ => by
      simp_rw [mul_add, mul_one, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul,
        P₂.sum_one, hb0, zero_mul, add_zero]
    simp only [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hsum2, mul_one, ← Finset.mul_sum, hsum1, mul_one]
    rw [← Fintype.sum_prod_type]
    exact (dsbsDist p hp0 hp1).sum_one

/-- **Lemma 1 (Converse)**: `btFromPosteriorMeans` has marginal `DSBS(p)`, satisfies the long
    Markov chain `U₁ - X₁ - X₂ - U₂`, has marginals `P₁, P₂`, and recovers posterior means `a, b`
    on the support of `P₁, P₂`. -/
theorem posterior_mean_converse {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P₁ : ProbDist U₁) (P₂ : ProbDist U₂) (a : U₁ → ℝ) (b : U₂ → ℝ)
    (ha : ∀ u₁, -1 ≤ a u₁ ∧ a u₁ ≤ 1) (hb : ∀ u₂, -1 ≤ b u₂ ∧ b u₂ ≤ 1)
    (ha0 : ∑ u₁ : U₁, P₁.pmf u₁ * a u₁ = 0) (hb0 : ∑ u₂ : U₂, P₂.pmf u₂ * b u₂ = 0) :
    let Q := btFromPosteriorMeans hp0 hp1 P₁ P₂ a b ha hb ha0 hb0
    Q.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0 hp1 ∧
    condMutualInfo (Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) = 0 ∧
    condMutualInfo (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) = 0 ∧
    margU₁ Q = P₁ ∧ margU₂ Q = P₂ ∧
    (∀ u₁, 0 < P₁.pmf u₁ → btPosteriorA Q u₁ = a u₁) ∧
    (∀ u₂, 0 < P₂.pmf u₂ → btPosteriorB Q u₂ = b u₂) := by
  classical
  intro Q
  have hsum1 : ∀ x₁ : Bool, ∑ u₁ : U₁, P₁.pmf u₁ * (1 + a u₁ * boolSign x₁) = 1 := fun x₁ => by
    simp_rw [mul_add, mul_one, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul,
      P₁.sum_one, ha0, zero_mul, add_zero]
  have hsum2 : ∀ x₂ : Bool, ∑ u₂ : U₂, P₂.pmf u₂ * (1 + b u₂ * boolSign x₂) = 1 := fun x₂ => by
    simp_rw [mul_add, mul_one, ← mul_assoc, Finset.sum_add_distrib, ← Finset.sum_mul,
      P₂.sum_one, hb0, zero_mul, add_zero]
  have hmarg : Q.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0 hp1 := by
    refine probDist_ext fun xy => ?_
    cases xy with | mk x₁ x₂ =>
    unfold ProbDist.map; dsimp only
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x₁]
    · rw [Finset.sum_eq_single x₂]
      · simp only [↓reduceIte, Q, btFromPosteriorMeans]
        simp_rw [← Finset.mul_sum, hsum2, mul_one, ← Finset.mul_sum, hsum1, mul_one]
      · intro y₂ _ hy₂; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hy₂]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y₁ _ hy₁
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp [Prod.mk.injEq, hy₁]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hX₁U₁ : ∀ x₁ u₁, (Q.map (fun t => (t.1, t.2.2.1))).pmf (x₁, u₁) =
      P₁.pmf u₁ * (1 + a u₁ * boolSign x₁) / 2 := by
    intro x₁ u₁
    unfold ProbDist.map; dsimp only
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x₁]
    · trans ∑ x₂ : Bool, (dsbsDist p hp0 hp1).pmf (x₁, x₂) * (P₁.pmf u₁ * (1 + a u₁ * boolSign x₁))
      · refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [Finset.sum_eq_single u₁]
        · simp only [↓reduceIte, Q, btFromPosteriorMeans]
          rw [← Finset.mul_sum, hsum2, mul_one]
        · intro v₁ _ hv₁; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hv₁]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [← Finset.sum_mul]
        have : ∑ x₂ : Bool, (dsbsDist p hp0 hp1).pmf (x₁, x₂) = 1 / 2 := by
          cases x₁ <;> simp [dsbsDist] <;> ring
        rw [this]; ring
    · intro y₁ _ hy₁
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        simp [Prod.mk.injEq, hy₁]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hX₂U₂ : ∀ x₂ u₂, (Q.map (fun t => (t.2.1, t.2.2.2))).pmf (x₂, u₂) =
      P₂.pmf u₂ * (1 + b u₂ * boolSign x₂) / 2 := by
    intro x₂ u₂
    unfold ProbDist.map; dsimp only
    simp only [Fintype.sum_prod_type]
    trans ∑ x₁ : Bool, (dsbsDist p hp0 hp1).pmf (x₁, x₂) * (P₂.pmf u₂ * (1 + b u₂ * boolSign x₂))
    · refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_eq_single x₂]
      · trans ∑ u₁ : U₁, (dsbsDist p hp0 hp1).pmf (x₁, x₂) *
            (P₁.pmf u₁ * (1 + a u₁ * boolSign x₁)) * (P₂.pmf u₂ * (1 + b u₂ * boolSign x₂))
        · refine Finset.sum_congr rfl fun u₁ _ => ?_
          rw [Finset.sum_eq_single u₂]
          · simp only [↓reduceIte, Q, btFromPosteriorMeans]
          · intro v₂ _ hv₂; simp [Prod.mk.injEq, hv₂]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [← Finset.sum_mul, ← Finset.mul_sum, hsum1, mul_one]
      · intro y₂ _ hy₂
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hy₂]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [← Finset.sum_mul]
      have : ∑ x₁ : Bool, (dsbsDist p hp0 hp1).pmf (x₁, x₂) = 1 / 2 := by
        cases x₂ <;> simp [dsbsDist] <;> ring
      rw [this]; ring
  have hU₁ : margU₁ Q = P₁ := by
    refine probDist_ext fun u₁ => ?_
    have : (margU₁ Q).pmf u₁ = (Q.map (fun t => (t.1, t.2.2.1))).snd.pmf u₁ := by
      rw [← map_snd_eq_snd, map_comp_eq]; rfl
    rw [this]; unfold ProbDist.snd; dsimp only
    rw [Fintype.sum_bool, hX₁U₁, hX₁U₁]; simp [boolSign]; ring
  have hU₂ : margU₂ Q = P₂ := by
    refine probDist_ext fun u₂ => ?_
    have : (margU₂ Q).pmf u₂ = (Q.map (fun t => (t.2.1, t.2.2.2))).snd.pmf u₂ := by
      rw [← map_snd_eq_snd, map_comp_eq]; rfl
    rw [this]; unfold ProbDist.snd; dsimp only
    rw [Fintype.sum_bool, hX₂U₂, hX₂U₂]; simp [boolSign]; ring
  have hmk1 : condMutualInfo (Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) = 0 := by
    rw [condMutualInfo_eq_zero_iff]
    refine probDist_ext fun s => ?_
    rcases s with ⟨u₁, ⟨x₂, u₂⟩, x₁⟩
    let R₁ := Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))
    have hR₁_pmf : R₁.pmf (u₁, (x₂, u₂), x₁) = Q.pmf (x₁, x₂, u₁, u₂) := by
      unfold R₁ ProbDist.map; dsimp only
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x₁]
      · rw [Finset.sum_eq_single x₂]
        · rw [Finset.sum_eq_single u₁]
          · rw [Finset.sum_eq_single u₂]
            · simp
            · intro v₂ _ hv₂; simp [Prod.mk.injEq, hv₂]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro v₁ _ hv₁; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hv₁]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y₂ _ hy₂; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hy₂]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y₁ _ hy₁
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [Prod.mk.injEq, hy₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hRz : (R₁.map (fun t => t.2.2)).pmf x₁ = 1 / 2 := by
      have : R₁.map (fun t => t.2.2) = (dsbsDist p hp0 hp1).fst := by
        dsimp only [R₁]; rw [map_comp_eq, ← map_fst_eq_fst, ← hmarg, map_comp_eq]; rfl
      rw [this]; cases x₁ <;> simp [ProbDist.fst, dsbsDist] <;> ring
    have hRxz : (R₁.map (fun t => (t.1, t.2.2))).pmf (u₁, x₁) =
        P₁.pmf u₁ * (1 + a u₁ * boolSign x₁) / 2 := by
      have : (R₁.map (fun t => (t.1, t.2.2))).pmf (u₁, x₁) =
          (Q.map (fun t => (t.1, t.2.2.1))).pmf (x₁, u₁) := by
        dsimp only [R₁]; rw [map_comp_eq]; unfold ProbDist.map; dsimp only
        refine Finset.sum_congr rfl fun t _ => ?_
        have : (t.2.2.1, t.1) = (u₁, x₁) ↔ (t.1, t.2.2.1) = (x₁, u₁) := by
          simp [Prod.mk.injEq]; tauto
        simp [this]
      rw [this, hX₁U₁]
    have hRyz : (R₁.map (fun t => (t.2.1, t.2.2))).pmf ((x₂, u₂), x₁) =
        (dsbsDist p hp0 hp1).pmf (x₁, x₂) * (P₂.pmf u₂ * (1 + b u₂ * boolSign x₂)) := by
      dsimp only [R₁]; rw [map_comp_eq]; unfold ProbDist.map; dsimp only
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x₁]
      · rw [Finset.sum_eq_single x₂]
        · trans ∑ u₁' : U₁, (dsbsDist p hp0 hp1).pmf (x₁, x₂) *
              (P₁.pmf u₁' * (1 + a u₁' * boolSign x₁)) * (P₂.pmf u₂ * (1 + b u₂ * boolSign x₂))
          · refine Finset.sum_congr rfl fun u₁' _ => ?_
            rw [Finset.sum_eq_single u₂]
            · simp only [Function.comp_apply, ↓reduceIte, Q, btFromPosteriorMeans]
            · intro v₂ _ hv₂; simp [Prod.mk.injEq, hv₂]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [← Finset.sum_mul, ← Finset.mul_sum, hsum1, mul_one]
        · intro y₂ _ hy₂; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hy₂]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y₁ _ hy₁
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [Prod.mk.injEq, hy₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    change R₁.pmf (u₁, (x₂, u₂), x₁) =
      if (R₁.map (fun t => t.2.2)).pmf x₁ = 0 then 0 else
        (R₁.map (fun t => (t.1, t.2.2))).pmf (u₁, x₁) *
        (R₁.map (fun t => (t.2.1, t.2.2))).pmf ((x₂, u₂), x₁) /
        (R₁.map (fun t => t.2.2)).pmf x₁
    rw [hR₁_pmf, hRz, if_neg (by norm_num), hRxz, hRyz]
    simp only [Q, btFromPosteriorMeans]; ring
  have hmk2 : condMutualInfo (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) = 0 := by
    rw [condMutualInfo_eq_zero_iff]
    refine probDist_ext fun s => ?_
    rcases s with ⟨u₂, ⟨x₁, u₁⟩, x₂⟩
    let R₂ := Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))
    have hR₂_pmf : R₂.pmf (u₂, (x₁, u₁), x₂) = Q.pmf (x₁, x₂, u₁, u₂) := by
      unfold R₂ ProbDist.map; dsimp only
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x₁]
      · rw [Finset.sum_eq_single x₂]
        · rw [Finset.sum_eq_single u₁]
          · rw [Finset.sum_eq_single u₂]
            · simp
            · intro v₂ _ hv₂; simp [Prod.mk.injEq, hv₂]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro v₁ _ hv₁; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hv₁]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y₂ _ hy₂; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hy₂]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y₁ _ hy₁
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [Prod.mk.injEq, hy₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hRz : (R₂.map (fun t => t.2.2)).pmf x₂ = 1 / 2 := by
      have : R₂.map (fun t => t.2.2) = (dsbsDist p hp0 hp1).snd := by
        dsimp only [R₂]; rw [map_comp_eq, ← map_snd_eq_snd, ← hmarg, map_comp_eq]; rfl
      rw [this]; cases x₂ <;> simp [ProbDist.snd, dsbsDist] <;> ring
    have hRxz : (R₂.map (fun t => (t.1, t.2.2))).pmf (u₂, x₂) =
        P₂.pmf u₂ * (1 + b u₂ * boolSign x₂) / 2 := by
      have : (R₂.map (fun t => (t.1, t.2.2))).pmf (u₂, x₂) =
          (Q.map (fun t => (t.2.1, t.2.2.2))).pmf (x₂, u₂) := by
        dsimp only [R₂]; rw [map_comp_eq]; unfold ProbDist.map; dsimp only
        refine Finset.sum_congr rfl fun t _ => ?_
        have : (t.2.2.2, t.2.1) = (u₂, x₂) ↔ (t.2.1, t.2.2.2) = (x₂, u₂) := by
          simp [Prod.mk.injEq]; tauto
        simp [this]
      rw [this, hX₂U₂]
    have hRyz : (R₂.map (fun t => (t.2.1, t.2.2))).pmf ((x₁, u₁), x₂) =
        (dsbsDist p hp0 hp1).pmf (x₁, x₂) * (P₁.pmf u₁ * (1 + a u₁ * boolSign x₁)) := by
      dsimp only [R₂]; rw [map_comp_eq]; unfold ProbDist.map; dsimp only
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x₁]
      · rw [Finset.sum_eq_single x₂]
        · rw [Finset.sum_eq_single u₁]
          · simp only [Function.comp_apply, ↓reduceIte, Q, btFromPosteriorMeans]
            rw [← Finset.mul_sum, hsum2, mul_one]
          · intro v₁ _ hv₁; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hv₁]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y₂ _ hy₂; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hy₂]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y₁ _ hy₁
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [Prod.mk.injEq, hy₁]
      · intro h; exact absurd (Finset.mem_univ _) h
    change R₂.pmf (u₂, (x₁, u₁), x₂) =
      if (R₂.map (fun t => t.2.2)).pmf x₂ = 0 then 0 else
        (R₂.map (fun t => (t.1, t.2.2))).pmf (u₂, x₂) *
        (R₂.map (fun t => (t.2.1, t.2.2))).pmf ((x₁, u₁), x₂) /
        (R₂.map (fun t => t.2.2)).pmf x₂
    rw [hR₂_pmf, hRz, if_neg (by norm_num), hRxz, hRyz]
    simp only [Q, btFromPosteriorMeans]; ring
  refine ⟨hmarg, hmk1, hmk2, hU₁, hU₂, ?_, ?_⟩
  · intro u₁ hu₁
    unfold btPosteriorA
    rw [hU₁, if_neg hu₁.ne', hX₁U₁, hX₁U₁]
    simp [boolSign]; field_simp [hu₁.ne']; ring
  · intro u₂ hu₂
    unfold btPosteriorB
    rw [hU₂, if_neg hu₂.ne', hX₂U₂, hX₂U₂]
    simp [boolSign]; field_simp [hu₂.ne']; ring

end PosteriorMeanDefs

end InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes
