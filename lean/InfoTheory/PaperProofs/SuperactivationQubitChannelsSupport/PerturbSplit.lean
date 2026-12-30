import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.PerturbAxis
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker Topology
open Filter Tie
namespace Perturb

set_option maxHeartbeats 1200000 in
lemma odd_axis (x y : ℝ) :
    rho (odd x y) = (((x+y)/2:ℝ):ℂ) • (σ 1 ⊗ₖ σ 1) + (((y-x)/2:ℝ):ℂ) • (σ 2 ⊗ₖ σ 2) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [rho,odd,Fin.sum_univ_four,bell_apply,σ,pauliI,pauliX,pauliY,pauliZ,Matrix.one_apply] <;> ring

lemma mixture {a b c t x y : ℝ} (ha : 2*c < a) (hb : 2*c < b)
    (hx : |t*((x+y)/2)| < c) (hy : |t*((y-x)/2)| < c) :
    Mixture (rho (even a b) + (t:ℂ) • rho (odd x y)) := by
  have h₁ := axis (sigma_star 1) (sigma_sq 1)
    (by simp [σ,pauliX,trace,Fin.sum_univ_two]) (c:=c) (d:=t*((x+y)/2))
    (by linarith [(abs_lt.mp hx).1]) (by linarith [(abs_lt.mp hx).2])
  have h₂ := axis (sigma_star 2) (sigma_sq 2)
    (by simp [σ,pauliY,trace,Fin.sum_univ_two]) (c:=c) (d:=t*((y-x)/2))
    (by linarith [(abs_lt.mp hy).1]) (by linarith [(abs_lt.mp hy).2])
  have hr : rho (even a b) =
      rho (even (a-2*c) (b-2*c)) + (c:ℂ) • (1:Joint) + (c:ℂ) • (1:Joint) := by
    rw [← rho_one,← rho_scale,← rho_add,← rho_add]
    congr 1
    funext i
    fin_cases i <;> simp [even] <;> ring
  rw [hr,odd_axis,smul_add,smul_smul,smul_smul,← Complex.ofReal_mul,← Complex.ofReal_mul]
  convert (even_mix (sub_pos.mpr ha) (sub_pos.mpr hb)).add (h₁.add h₂) using 1
  abel


open Lean in
run_cmd do
  for n in #[``odd_axis, ``mixture] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end Perturb
end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
