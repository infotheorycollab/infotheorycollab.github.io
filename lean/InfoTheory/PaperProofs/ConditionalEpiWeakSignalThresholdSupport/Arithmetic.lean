import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory Real Filter
open scoped ENNReal Topology

namespace Reverse
open scoped RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

theorem product_power {ι : Type*} (s : Finset ι) (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (r : ℝ) :
    (∏ i ∈ s, z i) ^ r = ∏ i ∈ s, z i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow (hz a)
      (Finset.prod_nonneg fun i _ => hz i),ih]

def rootDet (T : E →ₗ[ℝ] E) := T.det ^ (1 / (finrank ℝ E : ℝ))

theorem arithmetic {T : E →ₗ[ℝ] E} (h : T.IsPositive) :
    rootDet T ≤ LinearMap.trace ℝ E T / finrank ℝ E ∧
    (rootDet T = LinearMap.trace ℝ E T / finrank ℝ E →
      T = (LinearMap.trace ℝ E T / finrank ℝ E) • LinearMap.id) := by
  let n := finrank ℝ E
  have hn : 0 < n := finrank_pos
  let z := h.isSymmetric.eigenvalues (n := n) rfl
  have hz : ∀ i, 0 ≤ z i := h.nonneg_eigenvalues rfl
  let w : Fin n → ℝ := fun _ => 1 / (n : ℝ)
  have hw : ∀ i ∈ Finset.univ, 0 < w i := by intros; unfold w; positivity
  have hs : ∑ i, w i = 1 := by simp [w,hn.ne']
  have hd : rootDet T = ∏ i, z i ^ w i := by
    rw [rootDet,h.isSymmetric.det_eq_prod_eigenvalues (n := n) rfl]
    exact product_power _ z hz _
  have ht : LinearMap.trace ℝ E T / finrank ℝ E = ∑ i, w i * z i := by
    rw [h.isSymmetric.trace_eq_sum_eigenvalues (n := n) rfl]
    change (∑ i, z i) / (n : ℝ) = ∑ i, (1 / (n : ℝ)) * z i
    rw [← Finset.mul_sum]
    ring
  rw [hd,ht]
  refine ⟨Real.geom_mean_le_arith_mean_weighted _ w z (fun i hi => (hw i hi).le)
    hs (fun i _ => hz i), fun he => ?_⟩
  have hc := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' _ w z hw hs
    (fun i _ => hz i)).mp he
  apply (h.isSymmetric.eigenvectorBasis (n := n) rfl).toBasis.ext
  intro i
  rw [OrthonormalBasis.coe_toBasis,h.isSymmetric.apply_eigenvectorBasis]
  exact congrArg (fun a : ℝ => a • h.isSymmetric.eigenvectorBasis rfl i)
    (hc i (Finset.mem_univ _))

end Reverse

open Lean in
run_cmd do
  for n in #[``Reverse.product_power, ``Reverse.arithmetic] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
