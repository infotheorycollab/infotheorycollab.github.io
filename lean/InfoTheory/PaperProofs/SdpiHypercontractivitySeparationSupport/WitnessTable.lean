import InfoTheory.PaperProofs.SdpiHypercontractivitySeparationSupport.WitnessTableModel
import InfoTheory.PaperProofs.SdpiHypercontractivitySeparationSupport.WitnessTableCert

/-! Exact downward rounding of the Gibbs bounds and KL gaps in both rows of Table I. -/

open InfoTheory

namespace InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.WitnessTable

open InfoTheory.PaperProofs.SdpiHypercontractivitySeparationSupport.WitnessTableCert

private theorem gibbsA : gibbsBound 7 5 4 = GibbsA.F := by
  norm_num [gibbsBound, normalizer, output, input, seed, Wcirc, Fin.sum_univ_four, GibbsA.F]

private theorem gibbsB : gibbsBound 8 6 5 = GibbsB.F := by
  norm_num [gibbsBound, normalizer, output, input, seed, Wcirc, Fin.sum_univ_four, GibbsB.F]

set_option maxHeartbeats 2000000 in
private theorem gapA : violation 7 5 4 (by norm_num) (by norm_num) (by norm_num) = GapA.F := by
  norm_num [violation, klDivergence, log2, tilt, Wcirc, U4, DMC.joint, ProbDist.fst, ProbDist.snd,
    normalizer, output, input, seed, Fin.sum_univ_four, Fintype.sum_prod_type, GapA.F]
  ring

set_option maxHeartbeats 2000000 in
private theorem gapB : violation 8 6 5 (by norm_num) (by norm_num) (by norm_num) = GapB.F := by
  norm_num [violation, klDivergence, log2, tilt, Wcirc, U4, DMC.joint, ProbDist.fst, ProbDist.snd,
    normalizer, output, input, seed, Fin.sum_univ_four, Fintype.sum_prod_type, GapB.F]
  ring

theorem tableI_rowA :
    (∑ x : Fin 4, input 7 5 4 x ^ (5 / 4 : ℝ)) = 24081 ∧
    0.0003603625 ≤ gibbsBound 7 5 4 ∧ gibbsBound 7 5 4 < 0.0003603626 ∧
    0.0003941468 ≤ violation 7 5 4 (by norm_num) (by norm_num) (by norm_num) ∧
    violation 7 5 4 (by norm_num) (by norm_num) (by norm_num) < 0.0003941469 := by
  rw [gibbsA, gapA]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [seed_power 7 5 4 (by norm_num) (by norm_num) (by norm_num)]
    norm_num [seed, Fin.sum_univ_four]
  · convert GibbsA.main.1 using 1 <;> norm_num
  · convert GibbsA.main.2 using 1 <;> norm_num
  · convert GapA.main.1 using 1 <;> norm_num
  · convert GapA.main.2 using 1 <;> norm_num

theorem tableI_rowB :
    (∑ x : Fin 4, input 8 6 5 x ^ (5 / 4 : ℝ)) = 51445 ∧
    0.0009133001 ≤ gibbsBound 8 6 5 ∧ gibbsBound 8 6 5 < 0.0009133002 ∧
    0.0009161390 ≤ violation 8 6 5 (by norm_num) (by norm_num) (by norm_num) ∧
    violation 8 6 5 (by norm_num) (by norm_num) (by norm_num) < 0.0009161391 := by
  rw [gibbsB, gapB]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [seed_power 8 6 5 (by norm_num) (by norm_num) (by norm_num)]
    norm_num [seed, Fin.sum_univ_four]
  · convert GibbsB.main.1 using 1 <;> norm_num
  · convert GibbsB.main.2 using 1 <;> norm_num
  · convert GapB.main.1 using 1 <;> norm_num
  · convert GapB.main.2 using 1 <;> norm_num

end InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.WitnessTable

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.WitnessTable.tableI_rowA,
      ``InfoTheory.PaperProofs.SdpiHypercontractivitySeparation.WitnessTable.tableI_rowB] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
