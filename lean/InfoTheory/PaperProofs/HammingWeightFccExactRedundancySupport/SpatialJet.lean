module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.TaylorBox
/-! # The fourth derivative of the modulated Gaussian -/
@[expose] public section
noncomputable section
open Real Set
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line.Box

def r1 (s w x : ℝ) :=
  -bell s x*(s^2*x*cos (w*x)+w*sin (w*x))
def r2 (s w x : ℝ) :=
  bell s x*((s^4*x^2-s^2-w^2)*cos (w*x)+2*w*s^2*x*sin (w*x))
def r3 (s w x : ℝ) :=
  bell s x*(s^2*x*(3*s^2+3*w^2-s^4*x^2)*cos (w*x) -
    w*(3*s^4*x^2-w^2-3*s^2)*sin (w*x))
def r4 (s w x : ℝ) :=
  bell s x*(((s^2*x)^4-6*(s^2*x)^2*w^2+w^4-6*s^2*((s^2*x)^2-w^2)+3*s^4)*cos (w*x) +
    4*(s^2*x)*w*((s^2*x)^2-w^2-3*s^2)*sin (w*x))

variable (s w : ℝ)

theorem bell_deriv (x : ℝ) : HasDerivAt (bell s) (-s^2*x*bell s x) x := by
  unfold bell
  convert (((((hasDerivAt_id' x).const_mul s).pow 2).neg).div_const (2:ℝ)).exp using 1
  norm_num
  ring

theorem osc1 : Diff (osc s w) (r1 s w) := by
  intro x
  unfold osc r1
  convert (bell_deriv s x).mul ((hasDerivAt_id' x).const_mul w).cos using 1
  ring

theorem osc2 : Diff (r1 s w) (r2 s w) := by
  intro x
  have h := hasDerivAt_id' x
  have k := h.const_mul w
  unfold r1 r2
  convert (bell_deriv s x).neg.mul (((h.const_mul (s^2)).mul k.cos).add
    (k.sin.const_mul w)) using 1
  norm_num
  ring

theorem osc3 : Diff (r2 s w) (r3 s w) := by
  intro x
  have h := hasDerivAt_id' x
  have k := h.const_mul w
  unfold r2 r3
  convert (bell_deriv s x).mul ((((((h.pow 2).const_mul (s^4)).sub_const (s^2)).sub_const
    (w^2)).mul k.cos).add ((h.const_mul (2*w*s^2)).mul k.sin)) using 1
  norm_num
  ring

theorem osc4 : Diff (r3 s w) (r4 s w) := by
  intro x
  have h := hasDerivAt_id' x
  have k := h.const_mul w
  have a := (h.const_mul (s^2)).mul (((h.pow 2).const_mul (s^4)).const_sub (3*s^2+3*w^2))
  have b := ((((h.pow 2).const_mul (3*s^4)).sub_const (w^2)).sub_const (3*s^2)).const_mul w
  unfold r3 r4
  convert (bell_deriv s x).mul ((a.mul k.cos).sub (b.mul k.sin)) using 1
  norm_num
  ring

def estimate (s t : ℝ) := t^4 + 6*s^2*t^2 + 3*s^4

theorem estimate_nn (s t : ℝ) : 0 ≤ estimate s t := by unfold estimate;positivity

theorem estimate_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    estimate s a ≤ estimate s b := by unfold estimate;gcongr

theorem quartic {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (y : ℝ) :
    |(a^4-6*a^2*b^2+b^4-6*s^2*(a^2-b^2)+3*s^4)*cos y+
      4*a*b*(a^2-b^2-3*s^2)*sin y| ≤ estimate s (a+b) := by
  let P := a^4+6*a^2*b^2+b^4+6*s^2*(a^2+b^2)+3*s^4
  let Q := 4*a*b*(a^2+b^2+3*s^2)
  have hp : |a^4-6*a^2*b^2+b^4-6*s^2*(a^2-b^2)+3*s^4| ≤ P := by
    rw [abs_le]
    unfold P
    constructor <;> linarith [show 0 ≤ a^4+b^4+6*s^2*b^2+3*s^4 by positivity,
      show 0 ≤ 6*a^2*b^2+6*s^2*a^2 by positivity]
  have hq : |4*a*b*(a^2-b^2-3*s^2)| ≤ Q := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*a*b)]
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 4*a*b)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg s]
  rw [show estimate s (a+b) = P+Q by unfold estimate P Q;ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans hp)
    ((mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans hq)

theorem bell_antitone {l x : ℝ} (hl : 0 ≤ l) (hx : l ≤ x) : bell s x ≤ bell s l := by
  rw [bell,bell,exp_le_exp,mul_pow,mul_pow]
  have he : l^2 ≤ x^2 := by gcongr
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg s)]

theorem r4_bound {l x u : ℝ} (hw : 0 ≤ w) (hl : 0 ≤ l) (hx : x ∈ Icc l u) :
    |r4 s w x| ≤ bell s l * estimate s (s^2*u+w) := by
  have hp : 0 ≤ s^2*x := mul_nonneg (sq_nonneg _) (hl.trans hx.1)
  rw [r4,abs_mul,abs_of_nonneg (by unfold bell;positivity : 0 ≤ bell s x)]
  exact mul_le_mul (bell_antitone s hl hx.1)
    ((quartic s hp hw _).trans (estimate_mono s (by positivity)
      (add_le_add_left (mul_le_mul_of_nonneg_left hx.2 (sq_nonneg _)) _)))
    (abs_nonneg _) (by unfold bell;positivity)

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line.Box
