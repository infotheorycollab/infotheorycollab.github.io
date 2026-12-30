import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Cuts
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Minimax
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Finset
namespace Moments
variable {X : Type} [Fintype X] (A B : Layer X) (q : X → ℝ) (P : Prices)

def payoff (w : ℝ) (s : Stats) :=
  P.branch w (A.H q - s (true,none)) (B.H q - s (false,none))
    (s (true,none) - s (true,some true)) (s (false,none) - s (false,some true))
    (s (true,some false)) (s (false,some false))

theorem payoff_cont (w : ℝ) : Continuous (payoff A B q P w) := by
  unfold payoff Prices.branch
  fun_prop

theorem payoff_affine (w : ℝ) (x y : Stats) (a b : ℝ) (he : a+b = 1) :
    payoff A B q P w (a • x + b • y) = a * payoff A B q P w x + b * payoff A B q P w y := by
  rw [show b = 1-a by linarith]
  simp only [payoff,Prices.branch,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem payoff_eq (w : ℝ) (t : Tree q) :
    payoff A B q P w (profile A B t) = P.score A B w t := by
  unfold payoff Prices.score Layer.priv
  simp only [mul_sub,sum_sub_distrib]
  rfl

theorem saddle (hq : q ∈ simplex X) :
    ∃ t : Tree q, ∃ w ∈ Icc (0:ℝ) 1,
      max (P.score A B 1 t) (P.score A B 0 t) ≤ P.dual A B w q := by
  let s : Tree q := ⟨Split.pure hq,fun i => Split.pure ((Split.pure hq).rows i),
    fun i => Split.pure ((Split.pure hq).rows i)⟩
  have hn : (body A B q).Nonempty := ⟨_,(body_iff A B).mpr ⟨s,rfl⟩⟩
  obtain ⟨x,hx,w,hw,h⟩ := two_payoffs (body_compact A B) hn (body_convex A B)
    _ _ (payoff_cont A B q P 1) (payoff_cont A B q P 0)
    (payoff_affine A B q P 1) (payoff_affine A B q P 0)
  obtain ⟨t,rfl⟩ := (body_iff A B).mp hx
  refine ⟨t,w,hw,(P.infimum A B hq w).2 ?_⟩
  rintro _ ⟨v,rfl⟩
  have hv := h _ ((body_iff A B).mpr ⟨v,rfl⟩)
  simp only [payoff_eq] at hv
  change max (P.score A B 1 t) (P.score A B 0 t) ≤ P.score A B w v
  unfold Prices.score at *
  rw [P.branch_mix w]
  exact hv

end Moments

open Lean in
run_cmd do
  for n in #[``Moments.payoff_cont, ``Moments.payoff_affine, ``Moments.payoff_eq, ``Moments.saddle] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
