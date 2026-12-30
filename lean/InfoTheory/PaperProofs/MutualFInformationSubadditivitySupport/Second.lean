import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Expansion

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


set_option maxHeartbeats 500000 in
theorem correction_deriv (hk : DifferentiableAt ℝ (deriv f) 1) (p : Law X) (A : X → ℝ)
    (hv : p.E v = 0) :
    HasDerivAt (correction f p A v) (deriv (deriv f) 1 * cross p A v) 0 := by
  have he : deriv (deriv f) 1 * cross p A v =
      p.E (fun x => (A x - 1) * (deriv (deriv f) 1 * v x)) := by
    calc
      _ = p.E (fun x => deriv (deriv f) 1 * (A x * v x - v x)) := by
        rw [p.mul,p.sub,hv,sub_zero]; rfl
      _ = _ := p.congr fun x _ => by ring
  rw [he]
  apply p.derivative (fun u x => (A x-1)*deriv f (path v u x))
  intro x
  exact (hk.hasDerivAt.comp_of_eq 0 (path_deriv v x) (by simp)).const_mul (A x-1)

theorem K_deriv (hf : Smooth f) (hk : DifferentiableAt ℝ (deriv f) 1) (h1 : f 1 = 0)
    (ha : Column p A) (hb : p.E B = 1) :
    HasDerivAt (fun u => K f p A (path (shift B) u))
      (T f p A B - deriv (deriv f) 1 * d p A B) 0 := by
  have hv := shift_mean hb
  simpa only [add_sub_cancel_right,path_shift,cross_shift ha.2] using
    (K_expansion hf hk.continuousAt h1 ha hv).fun_sub (correction_deriv hk p A hv)

open Lean in
run_cmd do
  for n in #[``correction_deriv, ``K_deriv] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
