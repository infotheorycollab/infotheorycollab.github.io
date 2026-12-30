import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar estimates for the deletion–substitution loss coefficient. -/
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss
open Real

/-- The paired Taylor coefficients after the moment integrations in Appendix B. -/
noncomputable def paired (j : ℕ) : ℝ :=
  2 * 3^(2*j+1) * √π / (4^(2*j+2) * (j+1).factorial) -
  3^(2*j+2) * (j+1).factorial / (4^(j+1) * (2*j+3).factorial)

theorem paired_lower : (5 : ℝ)/12 < ∑ j ∈ Finset.range 4, paired j := by
  have h : 1772 / 1000 < √π := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [pi_gt_d4]
  norm_num [Finset.sum_range_succ, paired, Nat.factorial]
  linarith

theorem triangle_width : (207 : ℝ)/250 < √((7/5)^3) / 2 := by
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2), Real.lt_sqrt (by norm_num)]
  norm_num

/-- Quadratic lower envelope for mixtures with clipped mean intensity f. -/
noncomputable def envelope (f : ℝ) : ℝ :=
  3*(207/250)/8 * (1-f)^2 + ((5/12)*f + (5/12)^2*f^2/2)/(7/5)

theorem envelope_exact (f : ℝ) :
    envelope f = 2526575/10513552 + 93871/252000 * (f - 40746/93871)^2 := by
  unfold envelope
  ring

theorem envelope_min : IsLeast (Set.range envelope) (2526575/10513552) := by
  constructor
  · exact ⟨40746/93871, by rw [envelope_exact]; ring⟩
  · rintro _ ⟨f, rfl⟩
    rw [envelope_exact]
    exact le_add_of_nonneg_right (by positivity)

theorem decimal_bounds :
    (0.24 : ℝ) < 2526575/10513552 ∧ 1/3 + 3/(2*π) < 0.811 := by
  refine ⟨by norm_num, ?_⟩
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity : 0 < 2*π)]
  linarith [pi_gt_d4]

theorem neg_log_quadratic {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) :
    z + z^2/2 ≤ -log (1-z) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg hz).trans_lt hz')
  have ht := sum_le_hasSum (Finset.range 2) (fun _ _ => by positivity) hs
  norm_num [Finset.sum_range_succ] at ht
  exact ht

/-- Finite error version of the mixture bound. Neither error depends on the
profile law, so this survives taking the infimum before the limit. -/
theorem mixture_bound {f z a output align ε η : ℝ}
    (hf : 0 ≤ f) (hf' : f ≤ 1) (hz : 0 ≤ z) (hz' : z < 1)
    (ha : 207/250 ≤ a) (hη : 0 ≤ η) (hclip : 5/12*f ≤ z + η)
    (hout : 3*a/8*(1-f)^2 - ε ≤ output)
    (halign : -log (1-z)/(7/5) ≤ align) :
    2526575/10513552 ≤ output + align + ε + 10/7*η := by
  have hmin : 2526575/10513552 ≤ envelope f := envelope_min.2 ⟨f, rfl⟩
  unfold envelope at hmin
  have hsq := mul_le_mul_of_nonneg_right (show 5/12*f-z ≤ η by linarith)
    (show 0 ≤ 5/12*f+z by positivity)
  have herr := mul_le_mul_of_nonneg_left (show 5/12*f+z ≤ 2 by linarith) hη
  have hw := mul_le_mul_of_nonneg_right ha (sq_nonneg (1-f))
  linarith only [hmin, hout, halign, neg_log_quadratic hz hz', hw, hclip, hsq, herr]

run_cmd do
  for result in #[``paired_lower, ``triangle_width, ``envelope_exact, ``envelope_min,
      ``decimal_bounds, ``neg_log_quadratic, ``mixture_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss
