import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CensoredLinearProgram

/-! A countable mixture of censored unit flows preserves every finite linear
flow statistic, including the output distribution and conditional entropy. -/

noncomputable section

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace CensoredFlow

variable {q : ℝ} {N : ℕ}

/-- Average a countable family of finite unit flows while preserving every
linear function of their edge coordinates. -/
theorem exists_countableMixture (a : ℕ → ℝ) (ha : HasSum a 1) (ha0 : ∀ u, 0 ≤ a u)
    (F : ℕ → CensoredFlow q N) :
    ∃ G : CensoredFlow q N, ∀ L : (Edge N → ℝ) →ₗ[ℝ] ℝ,
      HasSum (fun u => a u * L (F u).coordinates) (L G.coordinates) := by
  let w (u : ℕ) : Edge N → ℝ := a u • (F u).coordinates
  have hsum : Summable w := Pi.summable.mpr (fun e => by
    apply (ha.summable.mul_right (2 ^ (N + 1) : ℝ)).of_nonneg_of_le
    · intro u
      exact mul_nonneg (ha0 u) ((F u).nonneg _ _)
    · intro u
      exact mul_le_mul_of_nonneg_left ((F u).coordinates_mem_box e (Set.mem_univ e)).2 (ha0 u))
  let v := ∑' u, w u
  have hv (e : Edge N) : 0 ≤ v e := by
    change 0 ≤ (∑' u, w u) e
    rw [Pi.tsum_apply hsum]
    exact tsum_nonneg (fun u => mul_nonneg (ha0 u) ((F u).nonneg _ _))
  have hLin (L : (Edge N → ℝ) →ₗ[ℝ] ℝ) :
      HasSum (fun u => a u * L (F u).coordinates) (L v) := by
    have h := hsum.hasSum.map L.toAddMonoidHom L.continuous_of_finiteDimensional
    simpa only [w, v, Function.comp_def, LinearMap.toAddMonoidHom_coe, map_smul, smul_eq_mul] using h
  have hC (i : ℕ) (hi : i ≤ N) : conservationEval N i v = if i = 0 then 1 else 0 := by
    have h := hLin (conservationEval N i)
    simp_rw [conservationEval_coordinates _ _ hi] at h
    exact h.unique (by simpa only [one_mul] using ha.mul_right (if i = 0 then 1 else 0))
  let G : CensoredFlow q N := ofCoordinates v hv hC
  refine ⟨G, fun L => ?_⟩
  have heq : G.coordinates = v := coordinates_ofCoordinates v hv hC
  rw [heq]
  exact hLin L

/-- Both the output and the conditional entropy of the censored mixture are the
averages of the corresponding statistics of the component flows. -/
theorem exists_countableMixture_functionals (a : ℕ → ℝ) (ha : HasSum a 1) (ha0 : ∀ u, 0 ≤ a u)
    (F : ℕ → CensoredFlow q N) :
    ∃ G : CensoredFlow q N,
      (∀ j, HasSum (fun u => a u * (F u).outP j) (G.outP j)) ∧
      HasSum (fun u => a u * (F u).condEnt) G.condEnt := by
  obtain ⟨G, hG⟩ := exists_countableMixture a ha ha0 F
  refine ⟨G, fun j => ?_, ?_⟩
  · simpa only [outputEval_coordinates] using hG (outputEval q N j)
  · simpa only [objectiveEval_coordinates, mul_neg, neg_neg] using (hG (objectiveEval q N)).neg

end CensoredFlow

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``CensoredFlow.exists_countableMixture, ``CensoredFlow.exists_countableMixture_functionals] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
