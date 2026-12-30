import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.FloorLoss
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.RegularLimit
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

theorem strict_pair {D F : ℝ} (h : interiorPair p W V d e D F) :
    ∃ δ > 0, 0 ≤ D-δ ∧ 0 ≤ F-δ ∧ floorLoss p d ≤ D-δ ∧ floorLoss p e ≤ F-δ := by
  obtain ⟨δ,hd,hD,hF,R,hR⟩ := h
  obtain ⟨n,hn,m,_,_,f,u,v,hu,hv⟩ := ((eventually_gt_atTop 0).and
    (reduce p W V d e hR (half_pos hd))).exists
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨δ/2,half_pos hd,by linarith,by linarith,?_,?_⟩
  · have ht := (mul_le_mul_iff_right₀ hn').mp ((floor_le p W d n _).trans hu)
    linarith
  · have ht := (mul_le_mul_iff_right₀ hn').mp ((floor_le p V e n _).trans hv)
    linarith

variable [Nonempty X]

theorem full_information (n : ℕ) {D F : ℝ} (hD : 0 ≤ D) (hF : 0 ≤ F)
    (hd : floorLoss p d ≤ D) (he : floorLoss p e ≤ F) :
    (Block.feasible n p W V d e D F).Nonempty := by
  obtain ⟨y,hy⟩ := floor_eq p W d n
  obtain ⟨z,hz⟩ := floor_eq p V e n
  let j := Fintype.equivFin (Word X n)
  let f := fun x => j x
  obtain ⟨s,hs⟩ := Coordinates.exists_coordinates (q := (iidDist p n).pmf)
    ⟨(iidDist p n).nonneg,(iidDist p n).sum_one⟩ (signal f)
  rw [Block.rates_eq]
  refine ⟨_, Broadcast.common_only _ _ s.split
    (rate_bound _ (Block.channel n W) (Block.total n d) f hs Fintype.card_pos)
    (rate_bound _ (Block.channel n V) (Block.total n e) f hs Fintype.card_pos)
    ?_ ?_ (by positivity) (by positivity)⟩
  · apply (loss_bound _ (Block.channel n W) (Block.total n d) f hs
      (fun a _ i => y (j.symm a i))).trans
    simp only [f,Equiv.symm_apply_apply]
    exact hy.le.trans (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))
  · apply (loss_bound _ (Block.channel n V) (Block.total n e) f hs
      (fun a _ i => z (j.symm a i))).trans
    simp only [f,Equiv.symm_apply_apply]
    exact hz.le.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))

end Operational

open Lean in
run_cmd do
  for n in #[``Operational.strict_pair, ``Operational.full_information] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
