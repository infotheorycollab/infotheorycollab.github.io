import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.FiniteRate
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.LengthBudget
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman.Design
open PPT Filter Topology Boundary
variable {C ε p : ℝ} (d : Design C ε)

def approx (p : ℝ) (N : ℕ) :=
  let m := ⌈p*N⌉₊
  ((m*log (2*p) + ((N:ℝ)-m)*log (2*(1-p))
    - (m*(C*log 2)+d.rounding) - (m*ε + log (N+1)))/N)/log 2

theorem approx_limit (hp : 0 < p) :
    Tendsto (d.approx p) atTop (𝓝 (rains p - C*p - ε/log 2*p)) := by
  have h₁ := ceil_limit hp.le
  have h₂ := tendsto_const_div_atTop_nhds_zero_nat d.rounding
  have h₃ := h₁.const_sub 1
  have h := ((((h₁.mul_const (log (2*p))).add (h₃.mul_const (log (2*(1-p))))).sub
    ((h₁.mul_const (C*log 2)).add h₂)).sub ((h₁.mul_const ε).add overhead)).div_const (log 2)
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  unfold rains
  rw [show (p*log (2*p)+(1-p)*log (2*(1-p)))/log 2-C*p-ε/log 2*p =
    (p*log (2*p)+(1-p)*log (2*(1-p))-(p*(C*log 2)+0)-(p*ε+0))/log 2 by field_simp <;> ring]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  unfold approx
  dsimp only
  field_simp
  <;> ring

theorem lower (hp : 0 < p) (hu : p < 1) (hc : p < 1/d.budget) :
    rains p - C*p - ε/log 2*p ≤ D p := by
  apply le_of_tendsto (d.approx_limit hp)
  filter_upwards [d.fits hp hc] with N hh
  obtain ⟨hm,r,hr,hN⟩ := hh
  exact d.finite_rate hp hu hm hr hN (Nat.le_ceil _)

end Carleman.Design

open Lean in
run_cmd do
  for n in #[``Carleman.Design.approx_limit, ``Carleman.Design.lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
