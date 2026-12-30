import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedLowerAcceptance
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.CodedObjectiveLower
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.FixedNameCandidateLowerPrecision
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalWitnessDensity
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BudgetRationalCodeCoverage

/-! The fixed-name coded lower acceptance test has arbitrarily accurate witnesses. -/
open Filter MeasureTheory Polynomial
open scoped Topology
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem coded_lower_near_constant {A ε : ℝ} (hA : 0 < A) (name : ℕ → ℕ)
    (hfast : ∀ m, |((decodeBudgetRational (name m) : ℚ) : ℝ)-A| ≤ (1/2 : ℝ)^m)
    (hε : 0 < ε) :
    ∃ (cs : List ℕ) (l u R N n k m : ℕ),
      lowerCandidateAccept name (cs,(l,(u,(R,(N,(n,(k,m))))))) = true ∧
      entropyApproximationConstant A-ε <
        (decodeBudgetRational (codedObjectiveLower (cs,(l,(u,N)))) : ℝ) ∧
      (decodeBudgetRational (codedObjectiveLower (cs,(l,(u,N)))) : ℝ) ≤ entropyApproximationConstant A := by
  have hthird : 0 < ε/3 := by linarith
  obtain ⟨ν,L,U,hL,hLU,hν,hvar,hint,hmom,hsm,hgap,hband,hnear⟩ :=
    exists_smoothCosineWitness_near_constant hA hthird
  obtain ⟨l,u,hl,hlu,q,hzero,htwo,hobj⟩ :=
    rational_spectrum_approximates_strict_witness ν hν hvar hmom hsm hL hLU hgap hband hthird
  obtain ⟨a,ha⟩ := exists_rationalPolynomialOfList q
  rw [← ha] at hzero htwo hobj
  obtain ⟨R,N,n,k,m,hR,hN,hk,hpass0,hpass2,hlow,houtput⟩ :=
    fixed_name_candidate_lower_precise hl hlu.le a name hfast hzero htwo hthird
  have hbound : (executableObjectiveLower l u a N : ℝ) ≤ entropyApproximationConstant A := by
    apply executable_rational_lower_certificate hA.le hl hlu.le hR a hN n k hk hpass0.le
    linarith
  obtain ⟨lc,hlc⟩ := decodeBudgetRational_surjective l
  obtain ⟨uc,huc⟩ := decodeBudgetRational_surjective u
  obtain ⟨Rc,hRc⟩ := decodeBudgetRational_surjective R
  obtain ⟨cs,hcs⟩ := (List.map_surjective_iff.mpr decodeBudgetRational_surjective) a
  refine ⟨cs,lc,uc,Rc,N,n,k,m,?_,?_,?_⟩
  · apply (lowerCandidateAccept_correct name cs lc uc Rc N n k m).mpr
    rw [hlc,huc,hRc,hcs]
    refine ⟨hl,hlu,hR,hN,hk,?_,?_⟩
    · exact_mod_cast hpass0
    · exact_mod_cast hpass2
  · rw [decode_codedObjectiveLower, hlc, huc, hcs]
    linarith [(abs_lt.mp hobj).1]
  · rw [decode_codedObjectiveLower, hlc, huc, hcs]
    exact hbound

run_cmd do
  for declaration in #[``coded_lower_near_constant] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
