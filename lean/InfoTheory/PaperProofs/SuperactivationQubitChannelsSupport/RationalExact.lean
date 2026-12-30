import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.RationalPost
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BranchExact

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical

open InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter


namespace Noise

lemma depol_rule {p r : Tuple} (hp : Weights p) (hr : Weights r)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) (he : r = fun i => (1-δ)*p i + δ/4) :
    ∃ q : Tuple, Weights q ∧ (∀ i, 0 < q i) ∧
      BranchRule (Pauli r hr) (Pauli p hp) (rootBranch q) σ := by
  let q : Tuple := coeffs (fun _ => 1-δ)
  have hq : ∀ i, 0 < q i := by
    intro i
    fin_cases i <;> simp [q,coeffs] <;> linarith [hδ.1,hδ.2]
  have hw : Weights q := ⟨fun i => (hq i).le,coeff_sum _⟩
  refine ⟨q,hw,hq,rule_post hp hw hr ?_⟩
  have hc := compose (bloch p) (fun _ => 1-δ)
  rw [inverse hp] at hc
  rw [hc,he,← coeff_noise hp]
  congr 1
  funext i
  exact mul_comm _ _

theorem depol_exact {p r : Tuple} (hp : Weights p) (hr : Weights r)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) (he : r = fun i => (1-δ)*p i + δ/4) :
    CompleteExact (Pauli r hr) (Pauli p hp) := by
  obtain ⟨q,_,hq,h⟩ := depol_rule hp hr hδ he
  refine complete_exact _ _ _ _ h unit_sigma (fun i => ?_)
  rw [rootBranch,isUnit_iff_isUnit_det,det_smul,det_one,mul_one]
  exact (isUnit_iff_ne_zero.mpr
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hq i)).ne')).pow _
end Noise

open Lean in
run_cmd do
  for n in #[``Noise.depol_rule, ``Noise.depol_exact] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
