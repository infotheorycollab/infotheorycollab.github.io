import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Mixtures
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Lower
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Rains
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Threshold
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Boundary
variable {p q : ℝ}

theorem monotone_noise : MonotoneNoise := by
  intro p q hp hpq hq
  have h1 := hpq.trans_lt hq
  have h2 := sub_pos.mpr h1
  let r := (q-p)/(1-p)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hpq) h2.le
  have hu : r < 1 := (div_lt_one h2).mpr (by linarith)
  have he : (1-r)*p+r = q := by unfold r; field_simp; ring
  have hh := capacity_replace ⟨hp.le,h1.le⟩ hr hu
  rw [he] at hh
  exact hh.trans (mul_le_of_le_one_left (capacity_nonneg p) (by linarith))

theorem sharp_comparison (hp : 0 < p) (hu : p ≤ 1) (hq : 0 < q) (hl : q ≤ p) :
    D q ≤ (1-(p-q)/p)*D p+(p-q)/p := by
  have hr : 0 ≤ (p-q)/p := div_nonneg (sub_nonneg.mpr hl) hp.le
  have hh := capacity_bell ⟨hp.le,hu⟩ hr ((div_lt_one hp).mpr (by linarith))
  rwa [show (1-(p-q)/p)*p = q by field_simp; ring] at hh

theorem comparison (hp : 0 < p) (hu : p < 1) (hq : 0 < q) (hv : q < 1) :
    D q ≤ D p + max (p-q) 0/p := by
  rcases le_total p q with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),zero_div,add_zero]
    exact monotone_noise hp h hv
  rw [max_eq_left (sub_nonneg.mpr h)]
  refine (sharp_comparison hp hu.le hq h).trans ?_
  exact add_le_add (mul_le_of_le_one_left (capacity_nonneg p)
    (sub_le_self _ (div_nonneg (sub_nonneg.mpr h) hp.le))) le_rfl

theorem lower_from_max (h : MaxExpectation) (hp : 0 < p) (hu : p < 1/2) :
    globalBound p ≤ D p := global_lower h monotone_noise hp hu

theorem threshold_from_max (h : MaxExpectation) {u : ℝ} (hu : 0 < u) (hh : u ≤ 1/54) :
    1/log 2*u^2 ≤ D (1/2-u) ∧ D (1/2-u) ≤ 3/log 2*u^2 :=
  quadratic_law hu hh (lower_from_max h (by linarith) (by linarith))
    (rains_upper (by linarith) (by linarith))

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.monotone_noise, ``PPT.sharp_comparison, ``PPT.comparison, ``PPT.lower_from_max, ``PPT.threshold_from_max] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
