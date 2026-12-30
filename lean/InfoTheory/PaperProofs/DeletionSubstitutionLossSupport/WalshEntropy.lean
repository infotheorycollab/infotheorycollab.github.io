import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.PairLeading
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Walsh
open Real InfoTheory Quadratic
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem log_cubic {x : ℝ} (hx : -1 ≤ x) :
    |(1+x)*log (1+x) - x - x^2/2| ≤ 4*|x|^3 := by
  by_cases h : |x| ≤ 1/2
  · have hl := abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 2
    norm_num [Finset.sum_range_succ] at hl
    have he : |(-x+x^2/2)+log (1+x)| ≤ 2*|x|^3 := by
      apply hl.trans
      rw [div_le_iff₀ (by linarith : 0 < 1-|x|)]
      nlinarith [mul_nonneg (pow_nonneg (abs_nonneg x) 3) (by linarith : 0 ≤ 1-2*|x|)]
    have hh := mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 1+x)
    rw [← abs_of_nonneg (by linarith : 0 ≤ 1+x),← abs_mul,abs_of_nonneg
      (by linarith : 0 ≤ 1+x),abs_le] at hh
    have ha := abs_le.mp (le_of_eq (abs_pow x 3))
    have hb := mul_le_mul_of_nonneg_right (show 1+x ≤ 3/2 by linarith [(abs_le.mp h).2])
      (pow_nonneg (abs_nonneg x) 3)
    rw [abs_le]
    constructor <;> linarith [hh.1,hh.2,ha.1,ha.2,pow_nonneg (abs_nonneg x) 3]
  have he : x ≤ (1+x)*log (1+x) ∧ (1+x)*log (1+x) ≤ x+x^2 := by
    rcases hx.eq_or_lt with hx|hx
    · subst x; norm_num
    have hp : 0 < 1+x := by linarith
    have h1 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hp)) hp.le
    rw [log_inv,mul_sub,mul_inv_cancel₀ hp.ne'] at h1
    exact ⟨by linarith, by nlinarith [log_le_sub_one_of_pos hp]⟩
  have hh := mul_le_mul_of_nonneg_right (le_of_not_ge h) (sq_nonneg |x|)
  have hc : x^2/2 ≤ |x|^3 := by
    rw [pow_succ |x| 2,← sq_abs x]
    linarith
  rw [abs_le]
  constructor <;> linarith [he.1,he.2,sq_nonneg x]

theorem third_bound {f : Fn ι} {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hf : Fourth f (c*d^2)) :
    mean (fun y => |f y|^3) ≤ c*(1+c)*d^3 := by
  have hh : moment (fun y => |f y|) 2 ≤ ((1+c)*d)^2 := by
    simp only [moment,sq_abs]
    apply hf.second.trans
    linarith [mul_nonneg hc (sq_nonneg d),sq_nonneg d,mul_nonneg (sq_nonneg c) (sq_nonneg d)]
  have he := cross_bound (fun y => f y ^ 2) (fun y => |f y|) hf.1 (by positivity : 0 ≤ (1+c)*d) hf.squares hh
  simp only [show ∀ x : ℝ, x^2 * |x| = |x|^3 from fun x => by rw [pow_succ |x| 2,sq_abs]] at he
  exact he.trans (le_of_eq (by ring))

run_cmd do
  for result in #[``log_cubic, ``third_bound] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Walsh
