import InfoTheory.Known.Coding
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Set Filter Topology
open scoped Classical BigOperators



open Finset

variable {n : ℕ}

def coeff (a : Fin n → ℤ) (U : Finset (Fin n)) (r : ℕ) :=
  ∑ T ∈ U.powersetCard r, ∏ i ∈ T, a i

theorem coeff_insert (a : Fin n → ℤ) (U : Finset (Fin n)) (i : Fin n) (hi : i ∉ U)
    (r : ℕ) : coeff a (insert i U) (r+1) =
      coeff a U (r+1) + a i * coeff a U r := by
  have aux {r : ℕ} {T : Finset (Fin n)} (h : T ∈ U.powersetCard r) : i ∉ T :=
    fun h' => hi ((mem_powersetCard.mp h).1 h')
  unfold coeff
  rw [powersetCard_succ_insert hi, sum_union, sum_image, mul_sum]
  · exact congrArg (_ + ·) (sum_congr rfl fun _ h => prod_insert (aux h))
  · intro T hT V hV he
    simpa [aux hT, aux hV] using congrArg (fun W : Finset (Fin n) => W.erase i) he
  · rw [Finset.disjoint_left]
    intro T hT hT'
    obtain ⟨V, _, rfl⟩ := mem_image.mp hT'
    exact aux hT (mem_insert_self _ _)

theorem coeff_one (a : Fin n → ℤ) (U : Finset (Fin n)) :
    coeff a U 1 = ∑ i ∈ U, a i := by
  simp [coeff, powersetCard_one]

theorem coeff_two (a : Fin n → ℤ) (U : Finset (Fin n)) :
    2 * coeff a U 2 = (∑ i ∈ U, a i)^2 - ∑ i ∈ U, a i^2 := by
  induction U using Finset.induction_on with
  | empty => simp [coeff, powersetCard_eq_filter, Finset.sum_filter]
  | @insert i U hi ih =>
    rw [coeff_insert a U i hi 1, coeff_one, sum_insert hi, sum_insert hi]
    linear_combination ih

open Lean in
run_cmd do
  for n in #[``coeff, ``coeff_insert, ``coeff_one, ``coeff_two] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
