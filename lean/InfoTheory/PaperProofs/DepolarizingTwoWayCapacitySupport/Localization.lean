import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Type
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Set

variable {n j : ℕ} {p : ℝ}

/-- Direct binary Pinsker estimate for each type class, including both endpoint types. -/
theorem type_bound (hj : j ≤ n) (hn : 0 < n) (hp : 0 < p) (hu : p < 1) :
    log (mass n j p) + 2*n*(p-j/n)^2 ≤ 0 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let q := (j:ℝ)/n
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hj)
  have h0 : tilt n j q ≤ 0 := by
    have ht := Real.log_nonpos (mass_self hj hn).le (mass_le_one hj hq hq')
    simpa [tilt,q] using ht
  apply le_trans _ h0
  have hc (x : ℝ) (hx : x=q ∨ x ∈ Ioo (0:ℝ) 1) : ContinuousAt (tilt n j) x := by
    have hm : 0 < mass n j x := by
      rcases hx with rfl|hx
      · exact mass_self hj hn
      exact mass_pos hj hx.1 hx.2
    unfold tilt
    exact ((show ContinuousAt (mass n j) x by unfold mass; fun_prop).log hm.ne').add
      (by fun_prop)
  let f (x : ℝ) := ((j:ℝ)-n*x)*((1-2*x)^2/(x*(1-x)))
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (tilt n j) (f x) x :=
    tilt_derivative hj hn hx.1 hx.2
  rcases lt_trichotomy p q with h|h|h
  · have ht : ContinuousOn (tilt n j) (Icc p q) := by
      intro x hx
      exact (hc x (hx.2.eq_or_lt.imp_right fun he =>
        ⟨hp.trans_le hx.1,he.trans_le hq'⟩)).continuousWithinAt
    obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (tilt n j) f h ht
      (fun x hx => hd x ⟨hp.trans hx.1,hx.2.trans_le hq'⟩)
    have hx' := (lt_div_iff₀ hn').mp hx.2
    have hv : 0 ≤ f x := mul_nonneg (by linarith)
      (div_nonneg (sq_nonneg _) (mul_nonneg (hp.trans hx.1).le (sub_nonneg.mpr (hx.2.le.trans hq'))))
    rw [he,le_div_iff₀ (sub_pos.mpr h),zero_mul] at hv
    exact sub_nonneg.mp hv
  · change tilt n j p ≤ tilt n j q
    rw [h]
  have ht : ContinuousOn (tilt n j) (Icc q p) := by
    intro x hx
    exact (hc x ((eq_or_lt_of_le hx.1).imp Eq.symm fun he =>
      ⟨hq.trans_lt he,hx.2.trans_lt hu⟩)).continuousWithinAt
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (tilt n j) f h ht
    (fun x hx => hd x ⟨hq.trans_lt hx.1,hx.2.trans hu⟩)
  have hx' := (div_lt_iff₀ hn').mp hx.1
  have hv : f x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith)
    (div_nonneg (sq_nonneg _) (mul_nonneg (hq.trans hx.1.le) (sub_nonneg.mpr (hx.2.trans hu).le)))
  rw [he,div_le_iff₀ (sub_pos.mpr h),zero_mul] at hv
  exact sub_nonpos.mp hv

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.type_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
