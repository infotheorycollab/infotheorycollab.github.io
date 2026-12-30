import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.PadCodes
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Slack
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.SingleDecoder
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Filter Bridge
namespace Operational
variable {X Z T Y U : Type} [Fintype X] [Fintype Z] [Fintype T]
    [Fintype Y] [Fintype U] [Nonempty Y] [Nonempty U]
    (p : ProbDist X) (W : X → ProbDist Z) (V : X → ProbDist T)
    (d : X → Y → ℝ) (e : X → U → ℝ)

theorem transfer {n : ℕ} (hn : 0 < n) {D F R : ℝ} (hd : 0 ≤ D) (hf : 0 ≤ F)
    (h : R ∈ rates (iidDist p n) (Block.channel n W) (Block.channel n V)
      (Block.total n d) (Block.total n e) (n*D) (n*F)) :
    R/n ∈ rates p W V d e D F := by
  let y := Classical.arbitrary Y
  let u := Classical.arbitrary U
  obtain ⟨A,hA⟩ := (Set.finite_range (fun x => d x y)).bddAbove
  obtain ⟨B,hB⟩ := (Set.finite_range (fun x => e x u)).bddAbove
  let C := max 0 (max A B)
  have hc : 0 ≤ C := le_max_left _ _
  have h₁ (x) : d x y ≤ C := le_trans (hA ⟨x,rfl⟩) (le_max_of_le_right (le_max_left _ _))
  have h₂ (x) : e x u ≤ C := le_trans (hB ⟨x,rfl⟩) (le_max_of_le_right (le_max_right _ _))
  refine ⟨div_nonneg h.1 (Nat.cast_nonneg _),fun a ha => ?_⟩
  have hp : Tendsto (fun N : ℕ => N/n) atTop atTop := (map_div_atTop_eq_nat n hn).le
  have hj : ∀ᶠ k : ℕ in atTop, (n:ℝ)*C/(a/2) ≤ k :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hp.eventually hj,hp.eventually (reduce _ _ _ _ _ h (half_pos ha))]
    with N hk hh
  obtain ⟨m,hm,hm₀,hw⟩ := hh
  have hr := Nat.mod_lt N hn
  have hc' := cap_pack (r := N%n) hn h.1 ha (k := N/n)
  have h' := pad p W V d e y u h₁ h₂ hw (residue hn hr hc hd ha hk)
    (residue hn hr hc hf ha hk)
  have eq : N/n*n + N%n = N := by rw [Nat.mul_comm,Nat.div_add_mod]
  rw [eq] at h' hc'
  exact common_codes p W V d e hm₀ (cap_pos N a) (cap_pos N a) (hm.trans hc') h'

end Operational

open Lean in
run_cmd do
  for n in #[``Operational.transfer] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
