import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.PrimalData
import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Failure
import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Perturb
import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Sublinear
import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.ConvexDual
import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Facets
import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Construction
import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Cuts

/-! # Hamming-weight FCC: finite redundancy and asymptotic bounds -/

namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy

/-- Theorem 7: the second case uses (N+2)/3 for the natural ceiling of N/3. -/
theorem exact_finite {T t : ℕ} (hT : 0 < T) (ht : T ≤ t) (hu : t < 8*T)
    (hex : T ≠ 1 ∨ t ≠ 6) :
    Limit T t = sepMin T t ∧
    sepMin T t = if t < 4*T then 3*t-T+1 else (10*t+6-7*T)/3 := by
  have ho := (ordered hT t).1
  have hs := sep_upper hT ht hu hex
  unfold target at hs
  have h1 := mantel hT t (k := 1) (by decide)
  have h2 := mantel hT t (k := 2) (by decide)
  split_ifs at * <;> omega

theorem at_four {T : ℕ} (hT : 0 < T) :
    Limit T (4*T) = 11*T+2 ∧ Limit T (4*T) = 3*(4*T)-T+2 := by
  obtain ⟨he,hs⟩ := exact_finite (t := 4*T) hT (by omega) (by omega) (by omega)
  rw [ite_eq_right (lt_irrefl _)] at hs
  omega

theorem at_seven : Limit 1 7 = 23 := by
  obtain ⟨he,hs⟩ := exact_finite (t := 7) Nat.one_pos (by decide) (by decide) (by decide)
  exact he.trans hs

run_cmd do
  for result in #[``Line.sine_unique, ``Line.sine_profile, ``Line.sine_fourier, ``Line.sine_contact, ``Line.sine_double,
      ``Line.triangle_cos, ``Line.triangle_base, ``Line.triangle_period, ``Line.extremal_eval,
      ``Line.bk_space, ``Line.extremal_spectrum, ``Line.spectrum_cap, ``Line.weight_contact,
      ``Line.bk_minor, ``Line.bk_fails, ``Line.Wilson.upper, ``Line.Box.certified_bracket,
      ``Line.adjust_dual, ``Line.adjust_cost, ``Line.parabola_bound, ``Line.weak, ``Line.weak_extrema, ``Line.dual_ne, ``Line.scale_inv,
      ``Line.attainment, ``exact_unit, ``uniform_saving, ``sublinear, ``end_limit, ``end_loss,
       ``Line.sdp_max, ``Line.sdp_upper, ``Line.sandwich, ``Line.extremal,
      ``finite_iff, ``stabilization, ``chain_cond, ``bin_chain_iff, ``ordered,
      ``finite_transfer, ``thermometer_gain, ``Plan.therm, ``odd_cut, ``split_cost, ``mantel,
      ``fifteen_bound, ``exact_finite, ``at_four, ``at_seven,
      ``uniform_sandwich, ``curve_limit, ``curve_eq, ``curve_convex, ``curve_continuous, ``curve_piecewise,
      ``weighted_limit, ``pair_weight, ``line_lower, ``adjacent, ``fifteen_lower, ``fifteen_strict,
      ``Shift.shifted, ``Shift.certificate, ``Wheels.bound, ``seven, ``alpha_star, ``transfer,
      ``General.sep_criterion, ``General.convex_sep, ``General.nonmonotone, ``General.tight,
      ``General.monotone_y, ``General.no_lift] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy
