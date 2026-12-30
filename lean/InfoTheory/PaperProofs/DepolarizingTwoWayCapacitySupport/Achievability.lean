import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Pieces
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.StrictPeak
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Repeat
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Margin
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Lower
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Filter Topology

theorem normalized_peak {q L R : ℝ} {b : ℕ} {f : ℝ → ℝ}
    (hq : 0 < q) (hu : q < 1) (hf : Block b L f) (hL : 0 < L)
    (he : f q = 1) (hm : ∀ x ∈ Set.Icc (0:ℝ) 1, f x ≤ 1)
    (hr : 0 ≤ R) (hb : (b:ℝ)*R*log 2 < -log L) : Achievable q R := by
  have hp : q ∈ Set.Icc (0:ℝ) 1 := ⟨hq.le,hu.le⟩
  have hf' : ∃ s, 0 ≤ s ∧ Expansion f q 1 0 (-s) := by
    obtain ⟨c,v,_,_,_,rfl⟩ := hf
    exact peak_form hq hu he hm
  obtain ⟨s,hs,h⟩ := hf'
  refine diagonal hr exponential_limit ?_
  filter_upwards [margin hr hb,eventually_gt_atTop 0] with k hk hk'
  obtain ⟨B,t,hB,ht,ht'⟩ := tune k hs
  obtain ⟨n,hn,hpeak⟩ := ((eventually_ge_atTop B).and
    (strict_peak hp h (fun x hx => ⟨hf.nonneg hx,hm x hx⟩) ht ht')).exists
  have hn' := lt_of_lt_of_le hB hn
  have hw := flattened_block hf hp ht ((k*n)^2) (n^2) (B*n)
  obtain ⟨c,v,hc,hc',hv,hw⟩ := hw
  have hf'' := flat_expansion h t ((k*n)^2) (n^2) (B*n)
  rw [← hw] at hpeak hf''
  have hflat := flat_of_expansion hq hu hf'' hpeak (curvature_budget hq hu ht ht' hn' hn)
  exact eventual_rate hr (by positivity) (block_rate hL hr hn' hn hk)
    (boost hc hc' hv hf''.at_base hflat hk' (by positivity) rfl (by positivity))

/-- Theorem 1. Normalize the peak, flatten it, and apply degree elevation
with a single padding block shared by all copies. -/
theorem max_expectation : MaxExpectation := by
  intro n c v q M hn hp hc hq hu he hm hM hv
  by_contra! h
  obtain ⟨R,hR,hr⟩ := exists_between h
  have hr' := (capacity_nonneg q).trans hR.le
  have hf : Block n M (expect n c) := ⟨c,v,hp,hc,hv,rfl⟩
  have hw := hf.scale (inv_pos.mpr he).le
  have hl : (n:ℝ)*R*log 2 < -log ((expect n c q)⁻¹*M) := by
    rw [Real.log_mul (by positivity) hM.ne',Real.log_inv]
    rw [lt_div_iff₀ (Real.log_pos (by norm_num)),lt_div_iff₀ (by positivity)] at hr
    linarith
  refine hR.not_ge (achieved_le ⟨hq.le,hu.le⟩
    (normalized_peak hq hu hw (by positivity) (inv_mul_cancel₀ he.ne') ?_ hr' hl))
  intro x hx
  rw [inv_mul_eq_div,div_le_one he]
  exact hm x hx

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.normalized_peak, ``PPT.max_expectation] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
