import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Grouping
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Bayes
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Layers
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Finset
namespace Posterior
variable {X Z A : Type} [Fintype X] [Fintype Z] [Fintype A] [Nonempty A]
  (W : X → ProbDist Z) (d : X → A → ℝ) {q : X → ℝ}

theorem bayes_nonneg (hd : ∀ x a, 0 ≤ d x a) (r : X → ℝ) (hr : r ∈ simplex X) :
    0 ≤ bayes W d r := by
  obtain ⟨g,h⟩ := attained W d r
  rw [h]
  exact sum_nonneg fun z _ => sum_nonneg fun x _ =>
    mul_nonneg (mul_nonneg (hr.1 x) ((W x).nonneg z)) (hd x (g z))

/-- Merge private labels with the same reconstruction map. The replacement
preserves distortion with that decision rule, and raises conditional entropy.
The new alphabet contains at most one label per map, including null labels. -/
theorem merge (s : Split q) (g : Fin s.n → Z → A) :
    ∃ (t : Split q) (f : Fin t.n → Z → A),
      t.n = Fintype.card A ^ Fintype.card Z ∧
      s.avg (entropy W) ≤ t.avg (entropy W) ∧
      (∑ i, t.w i * risk W d (t.r i) (f i)) =
        ∑ i, s.w i * risk W d (s.r i) (g i) := by
  classical
  let e := Fintype.equivFin (Z → A)
  obtain ⟨b,r,v,hb,hm,he⟩ := s.group (e ∘ g)
  let t : Split q := ⟨_,b,r,hb,fun j => (v j).own,hm⟩
  refine ⟨t,e.symm,by simp [t,Fintype.card_fun],?_,?_⟩
  · have h := he (fun _ => entropy W)
    refine h.ge.trans ?_
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left
      ((Layer.ofChannel W d).entropy_bound (v i)) (hb.1 i)
  · have h := he (fun j p => risk W d p (e.symm j))
    simpa only [risk_avg,Function.comp_apply,Equiv.symm_apply_apply,t] using h

theorem reduce_private (s : Split q) :
    ∃ t : Split q, t.n = Fintype.card A ^ Fintype.card Z ∧
      s.avg (entropy W) ≤ t.avg (entropy W) ∧ t.avg (bayes W d) ≤ s.avg (bayes W d) := by
  choose g hg using fun i => attained W d (s.r i)
  obtain ⟨t,f,hc,hh,he⟩ := merge W d s g
  refine ⟨t,hc,hh,?_⟩
  unfold Split.avg
  simp only [hg]
  rw [← he]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bayes_le W d _ _) (t.weights.1 i)

end Posterior

open Lean in
run_cmd do
  for n in #[``Posterior.bayes_nonneg, ``Posterior.merge, ``Posterior.reduce_private] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
