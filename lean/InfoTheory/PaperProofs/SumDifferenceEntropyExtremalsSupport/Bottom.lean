import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.UniformGain
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Third
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

open Filter
open scoped Topology

def bottom (q : Weight) := sInf (spectrum ℤ q)

theorem three_member {q : Weight} (H : Tiny q) : rho (P₃ q) ∈ spectrum ℤ q :=
  ⟨_,quarter_max q H.quarter (three_finite q) (three_zero q),rfl⟩

theorem bottom_le_three {q : Weight} (H : Tiny q) : bottom q ≤ rho (P₃ q) :=
  csInf_le ⟨_,fun _ hr => lower_uniform q H.pos H.quarter hr⟩ (three_member H)

theorem bottom_bound {ε : ℝ} (he : 0 < ε) : ∀ᶠ q in near,
    (1-bottom q-slope q)*ell q/q.val ≤ log 2 + ε := by
  filter_upwards [eventually_tiny,uniform_ratio he] with q H h
  have hl : 1-slope q-(log 2 + ε)*q.val/ell q ≤ bottom q := by
    apply le_csInf ⟨_,three_member H⟩
    intro r hr
    have ht := (div_le_iff₀ H.pos).mp (h r hr)
    linarith only [(le_div_iff₀ H.lp).mpr ht]
  rw [div_le_iff₀ H.pos]
  apply (le_div_iff₀ H.lp).mp
  linarith only [hl]

theorem bottom_scaled :
    Tendsto (fun q => (1-bottom q-slope q)*ell q/q.val) near (𝓝 (log 2)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hu : Tendsto (fun q => 80/ell q) near (𝓝 0) := tendsto_const_nhds.div_atTop ell_top
    filter_upwards [eventually_tiny,hu.eventually (gt_mem_nhds (sub_pos.mpr hb))] with q H h
    have hp := H.pos
    have hl := H.lp
    have h₁ := (abs_le.mp (three_ratio H)).1
    have h₂ := bottom_le_three H
    rw [lt_div_iff₀ hp]
    apply lt_of_mul_lt_mul_right _ hl.le
    field_simp at h₁ h
    linarith only [h₁,mul_lt_mul_of_pos_right h hp,mul_le_mul_of_nonneg_right h₂
      (sq_nonneg (ell q)),mul_pos hp hl]
  intro b hb
  filter_upwards [bottom_bound (half_pos (sub_pos.mpr hb))] with q h
  linarith only [h,hb]

open Lean in
run_cmd do
  for n in #[``bottom, ``three_member, ``bottom_le_three, ``bottom_bound, ``bottom_scaled] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
