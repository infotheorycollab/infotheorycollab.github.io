import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealGaussianMatrix
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealRecoveryOperational
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace Module
open scoped RealInnerProductSpace

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

theorem stdGaussian_real_inner_sq_integrable_mean {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (v : E) :
    Integrable (fun x => ⟪v,x⟫^2) (stdGaussian E) ∧
      (∫ x, ⟪v,x⟫^2 ∂stdGaussian E) = ‖v‖^2 := by
  let L := innerSL ℝ v
  have hLp : MemLp L 2 (stdGaussian E) :=
    IsGaussian.memLp_dual (stdGaussian E) L 2 (by norm_num)
  have hI : (∫ x, L x ∂stdGaussian E) = 0 := integral_strongDual_stdGaussian L
  have H := variance_dual_stdGaussian L
  rw [variance_of_integral_eq_zero hLp.aemeasurable hI, innerSL_apply_norm] at H
  exact ⟨hLp.integrable_sq,H⟩

/-- The exact Gaussian norm-square moment in real Euclidean space. -/
theorem stdGaussian_real_norm_sq_integrable_mean (d : ℕ) :
    let E := EuclideanSpace ℝ (Fin d)
    Integrable (fun x : E => ‖x‖^2) (stdGaussian E) ∧
      (∫ x : E, ‖x‖^2 ∂stdGaussian E) = d := by
  intro E
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hcoord (x : E) (j : Fin d) : x j = ⟪b j, x⟫ := by
    rw [← b.repr_apply_apply]
    rfl
  have hnorm (x : E) : ‖x‖^2 = ∑ i, ⟪b i, x⟫^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ => congrArg (fun z : ℝ => z^2) (hcoord x j)
  have h (j : Fin d) := stdGaussian_real_inner_sq_integrable_mean (b j)
  simp_rw [hnorm]
  refine ⟨integrable_finsetSum _ (fun j _ => (h j).1), ?_⟩
  rw [integral_finsetSum _ (fun j _ => (h j).1)]
  simp_rw [(h _).2, b.orthonormal.norm_eq_one]
  simp

/-- Fixed-design expected energy is the sum of the squared Euclidean row norms. -/
theorem real_sensing_sq_integrable_mean {m d : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin d)) :
    let E := EuclideanSpace ℝ (Fin d)
    Integrable (fun x : E => ‖realSensingMap a x‖^2) (stdGaussian E) ∧
      (∫ x : E, ‖realSensingMap a x‖^2 ∂stdGaussian E) = ∑ i, ‖a i‖^2 := by
  intro E
  have hnorm (x : E) : ‖realSensingMap a x‖^2 = ∑ i, ⟪a i, x⟫^2 :=
    EuclideanSpace.real_norm_sq_eq _
  have h (i : Fin m) := stdGaussian_real_inner_sq_integrable_mean (a i)
  simp_rw [hnorm]
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  exact Finset.sum_congr rfl fun i _ => (h i).2

/-- The sum of the row energies of an independent standard Gaussian square design. -/
theorem real_gaussian_design_row_energy_mean (d : ℕ) :
    let E := EuclideanSpace ℝ (Fin d)
    let ν := Measure.pi (fun _ : Fin d => stdGaussian E)
    Integrable (fun a => ∑ i, ‖a i‖^2) ν ∧
      (∫ a, ∑ i, ‖a i‖^2 ∂ν) = (d : ℝ)^2 := by
  intro E ν
  have H := stdGaussian_real_norm_sq_integrable_mean d
  have h (i : Fin d) : Integrable (fun a : Fin d → E => ‖a i‖^2) ν :=
    (measurePreserving_eval (fun _ : Fin d => stdGaussian E) i).integrable_comp_of_integrable H.1
  refine ⟨integrable_finsetSum _ (fun i _ => h i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => h i)]
  have hmean (i : Fin d) : (∫ a, ‖a i‖^2 ∂ν) = (d : ℝ) := by
    rw [← integral_map (μ := ν) (measurable_pi_apply i).aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun y : E => ‖y‖^2) (ν.map (Function.eval i))),
      (measurePreserving_eval (fun _ : Fin d => stdGaussian E) i).map_eq]
    exact H.2
  rw [pow_two]
  simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
