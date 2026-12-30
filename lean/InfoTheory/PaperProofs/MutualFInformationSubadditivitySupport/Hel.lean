import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Named

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



def hellinger (x : ℝ) := (Real.sqrt x - 1)^2

theorem hellinger_profile : Profile hellinger 1 (1/2) := by
  apply profile_of_deriv (g := fun x => 1-x^(-(1/2 : ℝ))) (by norm_num)
  · simp [hellinger]
  · intro x hx
    rw [hellinger,hellinger,Real.sqrt_inv]
    have hr := Real.sqrt_pos.2 hx
    conv_rhs => lhs; rw [← Real.sq_sqrt hx.le]
    field_simp <;> ring
  · have h : ContinuousAt hellinger 0 := by unfold hellinger; fun_prop
    simpa [show hellinger 0 = 1 by norm_num [hellinger]] using
      (h.continuousWithinAt (s := Ioi 0)).tendsto
  · intro x hx
    have hr := Real.hasDerivAt_rpow_const (x := x) (p := 1/2) (Or.inl hx.ne')
    have h := ((hasDerivAt_id' x).add_const 1).fun_sub (hr.const_mul 2)
    rw [show (1:ℝ)/2-1 = -(1/2) by norm_num,← mul_assoc,
      show (2:ℝ)*(1/2)=1 by norm_num,one_mul] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    unfold hellinger
    rw [← Real.sqrt_eq_rpow]
    nlinarith [Real.sq_sqrt hy.le]
  · intro x hx y _ he
    exact sub_le_sub_left (Real.rpow_le_rpow_of_nonpos hx he (by norm_num)) _
  · simp
  · have h := (Real.hasDerivAt_rpow_const (x := 1) (p := -(1/2)) (Or.inl one_ne_zero)).const_sub 1
    simpa using h

open Lean in
run_cmd do
  for n in #[``hellinger, ``hellinger_profile] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
