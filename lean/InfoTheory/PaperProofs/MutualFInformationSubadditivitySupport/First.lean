import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Path

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


theorem scaled_deriv (a v m : ℝ) :
    HasDerivAt (fun u => a*(1+u*v)/(1+u*m)) (a*v-a*m) 0 := by
  have lin (w : ℝ) : HasDerivAt (fun u => 1+u*w) w 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const w).const_add 1
  simpa using ((lin v).const_mul a).fun_div (lin m) (by simp)

set_option maxHeartbeats 600000 in
theorem F_deriv (hf : Smooth f) (ha : Column p A) (hv : p.E v = 0) :
    HasDerivAt (fun u => F f p A (path v u)) (T f p A (path v 1)) 0 := by
  let m := cross p A v
  have h1 : HasDerivAt (fun u => 1+u*m) m 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const m).const_add 1
  have h2 := p.derivative (fun u x => f (A x*path v u x/(1+u*m))) 0
    (fun x => deriv f (A x)*(A x*v x-A x*m)) (by
      intro x
      have h := scaled_deriv (A x) (v x) m
      have e : A x*(1+0*v x)/(1+0*m) = A x := by simp
      exact (hf _ (ha.1 x)).hasDerivAt.comp_of_eq 0 h e.symm)
  have h3 := p.derivative (fun u x => f (path v u x)) 0
    (fun x => deriv f 1*v x) (by
      intro x
      exact (hf 1 one_pos).hasDerivAt.comp_of_eq 0 (path_deriv v x) (by simp))
  unfold F J
  simp_rw [path_cross ha.2]
  convert ((h1.mul h2).sub_const (p.E (fun x => f (A x)))).sub h3 using 1
  simp only [T,d,path_cross ha.2, path,zero_mul,add_zero,mul_one,div_one,
    one_mul,add_sub_cancel_left,Law.mul (a := deriv f 1),hv,mul_zero,sub_zero]
  rw [← p.mul, ← p.add, ← p.mul, ← p.add]
  apply p.congr
  intro x _
  dsimp [m]
  ring

open Lean in
run_cmd do
  for n in #[``scaled_deriv, ``F_deriv] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
