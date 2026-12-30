import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Named

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



def triangular (x : ℝ) := (x-1)^2/(x+1)

theorem triangular_profile : Profile triangular 1 1 := by
  apply profile_of_deriv (g := fun x => 1-4/(x+1)^2) one_pos
  · simp [triangular]
  · intro x hx
    unfold triangular
    have he : 0 < x⁻¹ + 1 := by positivity
    field_simp <;> ring
  · have h : ContinuousAt triangular 0 := by unfold triangular; fun_prop (disch := norm_num)
    simpa [show triangular 0 = 1 by norm_num [triangular]] using
      (h.continuousWithinAt (s := Ioi 0)).tendsto
  · intro x hx
    have h := (((hasDerivAt_id' x).sub_const 1).fun_pow 2).fun_div
      ((hasDerivAt_id' x).add_const 1) (by positivity)
    convert h using 1
    · rfl
    · norm_num
      field_simp <;> ring
  · intro x hx y _ he
    have hx' : 0 < x+1 := add_pos hx one_pos
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hx' 2)
      (pow_le_pow_left₀ hx'.le (add_le_add_left he 1) 2)
  · norm_num
  · have e := (hasDerivAt_const (1:ℝ) (4:ℝ)).fun_div
      (((hasDerivAt_id' (1:ℝ)).add_const 1).fun_pow 2) (by norm_num)
    convert e.const_sub 1 using 1
    norm_num

open Lean in
run_cmd do
  for n in #[``triangular, ``triangular_profile] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
