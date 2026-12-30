import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Information
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Finset Bridge
namespace Posterior
variable {X Z I V : Type} [Fintype X] [Fintype Z] [Fintype I] [Fintype V]

private theorem reindex (P : ProbDist (X × V × I × Z)) :
    ∃ Q : ProbDist (X × (V × I) × Z),
      (∀ x v i z, Q.pmf (x,(v,i),z) = P.pmf (x,v,i,z)) ∧ condEntropy Q = condEntropy P := by
  let e := (Equiv.prodAssoc V I Z).symm
  let d := Equiv.prodCongr (Equiv.refl X) e
  refine ⟨P.map d,?_,?_⟩
  · intro x v i z
    have h (y) : (P.map d).pmf y = P.pmf (d.symm y) := by
      classical
      simp [ProbDist.map,Equiv.apply_eq_iff_eq_symm_apply]
    exact h _
  · have he : (P.map d).snd = P.snd.map e := by
      rw [drop,drop,map_comp_eq,map_comp_eq]
      rfl
    unfold condEntropy
    rw [he,shannonEntropy_map_equiv,shannonEntropy_map_equiv]

theorem private_average (P : ProbDist (X × V × I × Z)) (W : X → ProbDist Z)
    (w : I → ℝ) (q : I → X → ℝ) (b : I → V → ℝ) (r : I → V → X → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, q i ∈ simplex X)
    (hb : ∀ i v, 0 ≤ b i v) (hr : ∀ i v, r i v ∈ simplex X)
    (hm : ∀ i x, ∑ v, b i v * r i v x = q i x)
    (h : ∀ x v i z, P.pmf (x,v,i,z) = w i * b i v * (r i v x * (W x).pmf z)) :
    condMutualInfo P = ∑ i, w i * (entropy W (q i) - ∑ v, b i v * entropy W (r i v)) := by
  let U := P.map (fun t => (t.1,t.2.2))
  have hu (x i z) : U.pmf (x,i,z) = w i * (q i x * (W x).pmf z) := by
    unfold U
    rw [marginal]
    simp only [h,mul_assoc,← mul_sum]
    simp only [← mul_assoc,← sum_mul,hm]
  obtain ⟨Q,hq',he⟩ := reindex P
  rw [cmi, given U W w q hw hq hu, ← he]
  rw [given Q W (fun vi => w vi.2 * b vi.2 vi.1) (fun vi => r vi.2 vi.1)
    (fun vi => mul_nonneg (hw _) (hb _ _)) (fun vi => hr _ _)
    (by rintro x ⟨v,i⟩ z; exact (hq' x v i z).trans (h x v i z))]
  rw [Fintype.sum_prod_type_right,← sum_sub_distrib]
  simp only [mul_sub,mul_sum,mul_assoc]

end Posterior

open Lean in
run_cmd do
  for n in #[``Posterior.private_average] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
