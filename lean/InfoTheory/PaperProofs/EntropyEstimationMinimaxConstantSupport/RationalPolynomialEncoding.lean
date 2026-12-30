import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ComputableSpectrum

/-! Executable coefficient-list representation of rational polynomials. -/
open Polynomial
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def rationalPolynomialOfList (a : List ℚ) : ℚ[X] :=
  ⟨{ support := (Finset.range a.length).filter (fun n => a[n]?.getD 0 ≠ 0)
     toFun := fun n => a[n]?.getD 0
     mem_support_toFun := by
       intro n
       simp only [Finset.mem_filter, Finset.mem_range]
       constructor
       · exact fun h => h.2
       · intro hn
         have hh : n < a.length := by
           by_contra h
           have hn' : a[n]? = none := List.getElem?_eq_none (by omega)
           simp [hn'] at hn
         exact ⟨hh, hn⟩ }⟩

theorem rationalPolynomialOfList_coeff (a : List ℚ) (n : ℕ) :
    (rationalPolynomialOfList a).coeff n = a[n]?.getD 0 := by
  rfl

theorem exists_rationalPolynomialOfList (p : ℚ[X]) : ∃ a, rationalPolynomialOfList a = p := by
  let a : List ℚ := List.ofFn (fun i : Fin (p.natDegree+1) => p.coeff i)
  refine ⟨a, ?_⟩
  ext n
  rw [rationalPolynomialOfList_coeff]
  by_cases h : n < p.natDegree+1
  · have hh : n < a.length := by simpa only [a, List.length_ofFn] using h
    rw [List.getElem?_eq_getElem hh]
    simp only [Option.getD_some, a, List.getElem_ofFn]
  · have hz : p.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [a, h, hz]

run_cmd do
  for declaration in #[``rationalPolynomialOfList, ``rationalPolynomialOfList_coeff, ``exists_rationalPolynomialOfList] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
