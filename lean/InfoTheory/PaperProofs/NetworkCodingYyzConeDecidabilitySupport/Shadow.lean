import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupMobius
import Mathlib.Tactic.Module
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

/-- The convex shadow statement of NetworkCodingAlmostEntropicCoRE in
intersection form, using only the normed-space imports and module tactic. -/
theorem shadow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hc : Convex ℝ K) {u y : E} {ρ s : ℝ}
    (hb : Metric.ball u ρ ⊆ K) (hy : y ∉ K) (hs : 0 < s) :
    Metric.ball (y + s • (y - u)) (s * ρ) ∩ K = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro z ⟨hz,hk⟩
  let w := z - (y + s • (y - u))
  have hw : ‖w‖ < s * ρ := by simpa only [Metric.mem_ball,dist_eq_norm] using hz
  have hp : u - s⁻¹ • w ∈ K := by
    apply hb
    rw [Metric.mem_ball,dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,
      Real.norm_eq_abs,abs_inv,abs_of_pos hs,inv_mul_lt_iff₀ hs]
    exact hw
  apply hy
  have he : (1+s)⁻¹ • z + (s/(1+s)) • (u - s⁻¹ • w) = y := by
    have hn : 1+s ≠ 0 := by positivity
    apply smul_right_injective E hn
    dsimp only
    rw [smul_add,smul_smul,smul_smul,mul_inv_cancel₀ hn,one_smul,
      show (1+s)*(s/(1+s)) = s by field_simp,smul_sub,smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
    unfold w
    module
  exact he ▸ hc hk hp (show 0 ≤ (1+s)⁻¹ by positivity)
    (show 0 ≤ s/(1+s) by positivity) (by field_simp)

open Lean in
run_cmd do
  for n in #[``shadow] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
