import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalWitnessDensity
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.StrictCandidateLowerPrecision
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalPolynomialEncoding

/-! Draft: accepted rational lower outputs are dense below the finite-budget constant. -/
open Filter MeasureTheory Polynomial
open scoped Topology
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem accepted_rational_lower_near_constant {A ε : ℝ} (hA : 0 < A)
    (hcomp : entropyBudgetComputable A) (hε : 0 < ε) :
    ∃ (name : ℕ → ℕ), Computable name ∧ ∃ (l u R : ℚ) (a : List ℚ) (N n k m : ℕ),
      1 < l ∧ l < u ∧ 0 < R ∧ 0 < N ∧ 1 ≤ k ∧
      (executableBudgetUpper l u R a N n k 0 : ℝ) < 1 ∧
      (executableBudgetUpper l u R a N n k 2 : ℝ) < 4*(rationalBudgetLower name m : ℝ) ∧
      (rationalBudgetLower name m : ℝ) ≤ A ∧
      entropyApproximationConstant A-ε < (executableObjectiveLower l u a N : ℝ) ∧
      (executableObjectiveLower l u a N : ℝ) ≤ entropyApproximationConstant A := by
  have hthird : 0 < ε/3 := by linarith
  obtain ⟨ν,L,U,hL,hLU,hν,hvar,hint,hmom,hsm,hgap,hband,hnear⟩ :=
    exists_smoothCosineWitness_near_constant hA hthird
  obtain ⟨l,u,hl,hlu,q,hzero,htwo,hobj⟩ :=
    rational_spectrum_approximates_strict_witness ν hν hvar hmom hsm hL hLU hgap hband hthird
  obtain ⟨a,ha⟩ := exists_rationalPolynomialOfList q
  rw [← ha] at hzero htwo hobj
  obtain ⟨name,hname,R,N,n,k,m,hR,hN,hk,hpass0,hpass2,hlow,houtput⟩ :=
    strict_candidate_lower_precise hl hlu.le a hcomp hzero htwo hthird
  have hbound : (executableObjectiveLower l u a N : ℝ) ≤ entropyApproximationConstant A := by
    apply executable_rational_lower_certificate hA.le hl hlu.le hR a hN n k hk hpass0.le
    linarith
  refine ⟨name,hname,l,u,R,a,N,n,k,m,hl,hlu,hR,hN,hk,hpass0,hpass2,hlow,?_,hbound⟩
  linarith [(abs_lt.mp hobj).1]

run_cmd do
  for declaration in #[``accepted_rational_lower_near_constant] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
