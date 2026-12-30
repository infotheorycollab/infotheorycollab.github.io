import InfoTheory.PaperProofs.UncoupledLdpcBecMoments
import InfoTheory.PaperProofs.UncoupledLdpcStabilityCounterexample

open InfoTheory.PaperProofs.UncoupledLdpcStabilityCounterexample
namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation

/-- A monomial edge law, index zero corresponding to degree two. -/
noncomputable def monomialEdge (n : ℕ) : DegreeLaw Unit where
  shift := fun _ => n
  weight := fun _ => 1
  total := by simp

theorem monomialEdge_polynomial (n : ℕ) :
    (monomialEdge n).polynomial = fun x => x ^ (n+1) := by
  funext x
  simp [DegreeLaw.polynomial, monomialEdge]

theorem monomialEdge_integral (n : ℕ) :
    (monomialEdge n).polynomialIntegral = 1 / ((n+2 : ℕ) : ℝ) := by
  simp [DegreeLaw.polynomialIntegral, monomialEdge]

/-- Every positive even moment tracks the same scalar state on the actual
disjoint-union output spaces of the (2,3)-regular density evolution. -/
theorem equality_de_moment (t k : ℕ) (hk : 0 < k) :
    (densityVariable (monomialEdge 0) (monomialEdge 1)
      (binaryErasure (1/2) (by norm_num)) t).channel.moment k = 1-erasure t := by
  induction t with
  | zero => exact moment_binaryErasure (1/2) (by norm_num) k hk
  | succ t ih =>
    let a := (densityVariable (monomialEdge 0) (monomialEdge 1)
      (binaryErasure (1/2) (by norm_num)) t).channel
    let b := checkUpdate (monomialEdge 1) a
    change (variableUpdate (monomialEdge 0) (binaryErasure (1/2) (by norm_num)) b).moment k = _
    rw [variableUpdate, moment_mixture]
    simp only [Fintype.sum_unique, monomialEdge, ENNReal.toReal_one, one_mul]
    change ((binaryErasure (1/2) (by norm_num)).variableNode b).moment k = _
    have hb : b.moment k = (1-erasure t)^2 := by
      unfold b
      rw [moment_checkUpdate, monomialEdge_polynomial, show a.moment k = _ from ih]
    rw [moment_bec_variable, hb, erasure]
    ring

theorem equality_de_entropy (t : ℕ) :
    (densityVariable (monomialEdge 0) (monomialEdge 1)
      (binaryErasure (1/2) (by norm_num)) t).channel.entropy = erasure t :=
  entropy_of_erasure_moments _ _ (equality_de_moment t)

/-- The stability product of the actual degree polynomials and channel equals
one at positive design rate, yet the actual BMS density evolution decodes. -/
theorem stability_equality_counterexample :
    let lam := monomialEdge 0
    let rho := monomialEdge 1
    let c := binaryErasure (1/2) (by norm_num)
    c.IsOutputSymmetric ∧ c.entropy = 1/2 ∧
    1 - rho.polynomialIntegral / lam.polynomialIntegral = 1/3 ∧
    c.bhattacharyya * deriv lam.polynomial 0 * deriv rho.polynomial 1 = 1 ∧
    Decodes lam rho c := by
  refine ⟨binaryErasure_outputSymmetric _ _, entropy_binaryErasure _ _, ?_, ?_, ?_⟩
  · norm_num [monomialEdge_integral]
  · rw [bhattacharyya_binaryErasure, monomialEdge_polynomial, monomialEdge_polynomial,
      deriv_pow_field, deriv_pow_field]
    norm_num
  · unfold Decodes
    simp only [equality_de_entropy]
    exact erasure_decodes

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation

open Lean InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation in
run_cmd do
  for result in [``monomialEdge_polynomial, ``monomialEdge_integral, ``equality_de_moment,
      ``equality_de_entropy, ``stability_equality_counterexample] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
