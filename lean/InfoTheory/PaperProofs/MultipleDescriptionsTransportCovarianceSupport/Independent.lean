import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.CentralInformation

namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance
open InfoTheory.Bridge InfoTheory.Known.Operational

variable {A B : Type} [Fintype A] [Fintype B] {n : ℕ}

/-- Coordinatewise postprocessing preserves independence even with
different laws at different positions. -/
theorem independent_map (P : Fin n → ProbDist A) (f : A → B) :
    (piProdDist P).map (fun x i => f (x i)) = piProdDist (fun i => (P i).map f) := by
  classical
  apply probDist_eq_of_pmf
  intro y
  simp only [ProbDist.map, piProdDist]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : (fun i => f (x i)) = y
  · subst y
    simp
  · obtain ⟨i, hi⟩ : ∃ i, f (x i) ≠ y i := by
      by_contra! h'
      exact h (funext h')
    rw [ite_eq_right h]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

def unzip (x : Fin n → A × B) := ((fun i => (x i).1), (fun i => (x i).2))

theorem independent_info (P : Fin n → ProbDist (A × B)) :
    mutualInfo ((piProdDist P).map unzip) = ∑ i, mutualInfo (P i) := by
  have hi : Function.Injective (@unzip A B n) := by
    intro x y h
    funext i
    exact Prod.ext (congrFun (congrArg Prod.fst h) i) (congrFun (congrArg Prod.snd h) i)
  have h₁ : ((piProdDist P).map unzip).fst = piProdDist (fun i => (P i).fst) := by
    rw [← map_fst_eq_fst, map_comp_eq]
    simpa only [map_fst_eq_fst, Function.comp_def, unzip] using independent_map P Prod.fst
  have h₂ : ((piProdDist P).map unzip).snd = piProdDist (fun i => (P i).snd) := by
    rw [← map_snd_eq_snd, map_comp_eq]
    simpa only [map_snd_eq_snd, Function.comp_def, unzip] using independent_map P Prod.snd
  unfold mutualInfo
  rw [h₁, h₂, shannonEntropy_map_of_injective _ hi, shannonEntropy_piProdDist,
    shannonEntropy_piProdDist, shannonEntropy_piProdDist, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]

run_cmd do
  for result in [``independent_map, ``unzip, ``independent_info] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance
