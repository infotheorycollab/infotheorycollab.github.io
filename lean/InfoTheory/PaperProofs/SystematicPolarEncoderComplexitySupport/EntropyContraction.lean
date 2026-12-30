import InfoTheory.Core.Entropy
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BhattacharyyaPath
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The square-root entropy-potential inequalities used in Appendix A. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

noncomputable def sqrtEntropyPotential (h : ℝ) : ℝ :=
  Real.sqrt (h * (1 - h))

private theorem average_sqrt_le {a b x k : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hk : 0 ≤ k)
    (hadd : a + b ≤ 2 * x) (hmul : a * b ≤ x ^ 2 * k ^ 2) :
    (Real.sqrt a + Real.sqrt b) / 2 ≤
      Real.sqrt ((1 + k) / 2) * Real.sqrt x := by
  have hgeom := Real.sqrt_le_sqrt hmul
  rw [Real.sqrt_mul ha, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx, Real.sqrt_sq hk] at hgeom
  have hs : 0 ≤ (1 + k) / 2 := by positivity
  have hl : 0 ≤ (Real.sqrt a + Real.sqrt b) / 2 := by positivity
  have hr : 0 ≤ Real.sqrt ((1 + k) / 2) * Real.sqrt x := by positivity
  apply (sq_le_sq₀ hl hr).mp
  rw [mul_pow, Real.sq_sqrt hs, Real.sq_sqrt hx, div_pow,
    show (Real.sqrt a + Real.sqrt b) ^ 2 =
      a+b+2*(Real.sqrt a*Real.sqrt b) by
      nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb]]
  nlinarith only [hadd, hgeom]

/-- A uniform lower bound on the entropy split yields the stated contraction
factor for the square-root entropy potential. -/
theorem sqrtEntropyPotential_step {h d c : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (hd : 0 ≤ d) (hleft : d ≤ h) (hright : d ≤ 1 - h)
    (hc : c ∈ Set.Icc (0 : ℝ) 2) (hΔ : c * (h * (1-h)) ≤ d) :
    (sqrtEntropyPotential (h+d) + sqrtEntropyPotential (h-d)) / 2 ≤
      Real.sqrt ((1 + Real.sqrt (1 - c^2/4)) / 2) * sqrtEntropyPotential h := by
  let x := h * (1-h)
  let a := (h+d) * (1-(h+d))
  let b := (h-d) * (1-(h-d))
  have hx : 0 ≤ x := mul_nonneg hh.1 (sub_nonneg.mpr hh.2)
  have hx' : x ≤ 1/4 := by dsimp [x]; nlinarith [sq_nonneg (h-1/2)]
  have ha : 0 ≤ a := mul_nonneg (add_nonneg hh.1 hd) (by linarith)
  have hb : 0 ≤ b := mul_nonneg (sub_nonneg.mpr hleft) (by linarith [hh.2])
  have hdhalf : d ≤ 1/2 := by linarith
  have hdx : d^2 ≤ x := by
    have h₁ := mul_nonneg hd (show 0 ≤ 1-2*d by linarith)
    have h₂ := mul_nonneg (sub_nonneg.mpr hleft) (sub_nonneg.mpr hright)
    dsimp [x]
    nlinarith only [h₁, h₂]
  have hxlow : 1/4 ≤ 1 - 2*x - d^2 := by linarith
  have hc₂ : 0 ≤ 1 - c^2/4 := by
    have hc' := mul_nonneg hc.1 (sub_nonneg.mpr hc.2)
    nlinarith only [hc', hc.2]
  have hsplit : a*b = x^2 - d^2*(1-2*x-d^2) := by dsimp [a,b,x]; ring
  have hdsq : (c*x)^2 ≤ d^2 := (sq_le_sq₀ (mul_nonneg hc.1 hx) hd).mpr hΔ
  have hab : a*b ≤ x^2 * (Real.sqrt (1-c^2/4))^2 := by
    rw [hsplit, Real.sq_sqrt hc₂]
    have hscale := mul_le_mul_of_nonneg_left hxlow (sq_nonneg d)
    nlinarith only [hdsq, hscale]
  have hadd : a+b ≤ 2*x := by dsimp [a,b,x]; nlinarith [sq_nonneg d]
  exact average_sqrt_le ha hb hx (Real.sqrt_nonneg _) hadd hab

/-- The uniform BEC estimate with the contraction factor printed in Lemma A.2. -/
theorem bec_sqrtEntropyPotential_step {h : ℝ} (hh : h ∈ Set.Icc (0 : ℝ) 1) :
    (sqrtEntropyPotential (2*h - h^2) + sqrtEntropyPotential (h^2)) / 2 ≤
      Real.sqrt (7/8) * sqrtEntropyPotential h := by
  let x := h * (1-h)
  let a := (2*h-h^2) * (1-(2*h-h^2))
  let b := h^2 * (1-h^2)
  have hx : 0 ≤ x := mul_nonneg hh.1 (sub_nonneg.mpr hh.2)
  have hx' : x ≤ 1/4 := by dsimp [x]; nlinarith [sq_nonneg (h-1/2)]
  have ha : 0 ≤ a := by
    apply mul_nonneg
    · nlinarith [mul_nonneg hh.1 (sub_nonneg.mpr hh.2)]
    · nlinarith [sq_nonneg (1-h)]
  have hb : 0 ≤ b := mul_nonneg (sq_nonneg h) (by
    nlinarith [mul_nonneg hh.1 (sub_nonneg.mpr hh.2)])
  have hadd : a+b ≤ 2*x := by dsimp [a,b,x]; nlinarith [sq_nonneg (h*(1-h))]
  have hab : a*b ≤ x^2 * (3/4 : ℝ)^2 := by
    rw [show a*b = x^2 * (x*(2+x)) by dsimp [a,b,x]; ring]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hx')]
  have h := average_sqrt_le ha hb hx (by norm_num : 0 ≤ (3/4 : ℝ)) hadd hab
  simpa only [sqrtEntropyPotential, a, b, x, show (1+(3/4:ℝ))/2 = 7/8 by norm_num] using h

theorem bec_contraction_factor_lt_decimal : Real.sqrt (7/8 : ℝ) < 0.9355 := by
  apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
  rw [Real.sq_sqrt (by norm_num : 0 ≤ (7/8 : ℝ))]
  norm_num

/-- The two polar observations erase on the OR and the AND of independent BEC erasures. -/
theorem becPolarErasureRates (ε : ℝ) :
    let p := fun erased : Bool => if erased then ε else 1 - ε
    (∑ x : Bool × Bool, if x.1 || x.2 then p x.1 * p x.2 else 0) = 2 * ε - ε ^ 2 ∧
      (∑ x : Bool × Bool, if x.1 && x.2 then p x.1 * p x.2 else 0) = ε ^ 2 := by
  constructor <;> rw [Fintype.sum_prod_type] <;> simp <;> ring

/-- If one branch doubles a logarithmic reliability score and the other loses
at most one, every path has the bound used in the second stage of Lemma A.2. -/
theorem endpointGrowth_path {Channel : Type*} (bad good : Channel → Channel) (score : Channel → ℝ)
    (hbad : ∀ U, score U - 1 ≤ score (bad U))
    (hgood : ∀ U, 2 * score U ≤ score (good U)) (U : Channel) (w : List Bool) :
    2 ^ w.count true * (score U - (w.count false : ℝ)) ≤
      score (syntheticPrefix bad good U w) := by
  induction w generalizing U with
  | nil => simp [syntheticPrefix]
  | cons b w ih =>
    have hp : 0 ≤ (2 : ℝ) ^ w.count true := by positivity
    cases b
    · have hstep : score U - ((w.count false + 1 : ℕ) : ℝ) ≤
          score (bad U) - (w.count false : ℝ) := by
        push_cast
        linarith only [hbad U]
      have h := (mul_le_mul_of_nonneg_left hstep hp).trans (ih (bad U))
      simpa [syntheticPrefix] using h
    · have hstep : 2 * (score U - (w.count false : ℝ)) ≤
          score (good U) - (w.count false : ℝ) := by
        linarith only [hgood U, Nat.cast_nonneg (α := ℝ) (w.count false)]
      have h := (mul_le_mul_of_nonneg_left hstep hp).trans (ih (good U))
      simpa [syntheticPrefix, pow_succ, mul_assoc] using h

theorem negativeLogScore_lose_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : y ≤ 2*x) :
    -InfoTheory.log2 x - 1 ≤ -InfoTheory.log2 y := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmono := div_le_div_of_nonneg_right (Real.log_le_log hy h) hlog.le
  change InfoTheory.log2 y ≤ InfoTheory.log2 (2*x) at hmono
  have htwo : InfoTheory.log2 (2*x) = 1 + InfoTheory.log2 x := by
    unfold InfoTheory.log2
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hx.ne', add_div, div_self hlog.ne']
  rw [htwo] at hmono
  linarith

theorem negativeLogScore_double {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : y ≤ x^2) :
    2 * (-InfoTheory.log2 x) ≤ -InfoTheory.log2 y := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmono := div_le_div_of_nonneg_right (Real.log_le_log hy h) hlog.le
  change InfoTheory.log2 y ≤ InfoTheory.log2 (x^2) at hmono
  have hsquare : InfoTheory.log2 (x^2) = 2 * InfoTheory.log2 x := by
    unfold InfoTheory.log2
    rw [pow_two, Real.log_mul hx.ne' hx.ne']
    ring
  rw [hsquare] at hmono
  linarith

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
