import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.NumericLift
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Partner
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.PathGap
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open Set

/-- A row in the finite interval calculation. The matrix is the normalized
factor with row (a,x,f) and column g, padded to eight columns and regrouped
as (x,f,g) versus a. The score equals the four-entropy expression by gap_eq. -/
def Certified (r lo : ℝ) (hr : r ∈ Icc 0 (1/4 : ℝ)) :=
  ∃ M : SourceFactor, Pure M ∧ lo ≤ gap (depol r hr) M

theorem numeric_rate (s : SSW) {p r lo : ℝ} (hp : p ∈ Icc 0 (1/4 : ℝ))
    (hr : r ∈ Icc 0 (1/4 : ℝ)) (hpr : p ≤ r) (hlo : 0 < lo) (h : Certified r lo hr) :
    lo / 2 ≤ (depol p hp).Qss ∧ lo / 512 ≤ ((depol p hp).tensor damping).Q := by
  obtain ⟨M,hM,hm⟩ := h
  have hm' := sideLift_pure hM
  have hs := sideLift_symm M
  have hc := side_depol_mono hp hr hpr _ hm'
  rw [sideLift_gap] at hc
  have hq := universal_rate (depol p hp) _ hm' hs
  norm_num at hq
  have hQ : lo / 512 ≤ ((depol p hp).tensor damping).Q := by linarith
  refine ⟨le_trans (by linarith : lo / 2 ≤ coh (post (depol p hp) (twinSide 16) (sideLift M))) ?_,hQ⟩
  have hb : BddAbove (depol p hp).sideRates := by
    by_contra hn
    have hu := upper s (depol p hp)
    rw [Chan.Qss,Real.sSup_of_not_bddAbove hn] at hu
    linarith
  exact le_csSup hb (show _ ∈ (depol p hp).sideRates from
    ⟨2,16,by decide,by decide,sideLift M,hm',hs,rfl⟩)

open Lean in
run_cmd do
  for n in #[``Certified, ``numeric_rate] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
