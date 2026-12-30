import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.LocalKernels
import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.Puncturing
import InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimesSupport.RationalBounds
import Lean.Util.CollectAxioms

/-! Exact quantitative input for the four-symbol Schur window. -/

open InfoTheory
open InfoTheory.PaperProofs.SymmetricQStabilityOuterRegimes (log_bounds_of_ge_one)

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

def windowFraction : ℝ := 0.03714
def targetRate : ℝ := 0.2879
def ballExponentBound : ℝ := 0.2878875
def spectralMargin : ℝ := 0.0002

theorem log_two_lower : (0.6931471805 : ℝ) ≤ Real.log 2 := by
  have h := (log_bounds_of_ge_one (y := (2 : ℝ)) (by norm_num) 10).1
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

theorem punctureCost_lt : punctureCost < (0.287899 : ℝ) := by
  have h := (log_bounds_of_ge_one (y := (50 : ℝ)/41) (by norm_num) 8).2
  norm_num [Finset.sum_range_succ] at h
  unfold punctureCost log2
  apply (div_lt_iff₀ (Real.log_pos one_lt_two)).mpr
  linarith only [h, log_two_lower]

theorem window_ball_exponent :
    binaryEntropy windowFraction + windowFraction * log2 3 < ballExponentBound := by
  have h₃ := (log_bounds_of_ge_one (y := (3 : ℝ)) (by norm_num) 16).2
  have hx := (log_bounds_of_ge_one (y := (3125 : ℝ)/1857) (by norm_num) 9).2
  have hy := (log_bounds_of_ge_one (y := (50000 : ℝ)/48143) (by norm_num) 6).2
  norm_num [Finset.sum_range_succ] at h₃ hx hy
  have he₁ : Real.log (windowFraction) = -Real.log ((3125 : ℝ)/1857) - 4 * Real.log 2 := by
    have he : windowFraction = (((3125 : ℝ)/1857) * (2:ℝ)^4)⁻¹ := by norm_num [windowFraction]
    rw [he, Real.log_inv, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    ring
  have he₂ : Real.log (1 - windowFraction) = -Real.log ((50000 : ℝ)/48143) := by
    rw [show 1 - windowFraction = ((50000 : ℝ)/48143)⁻¹ by norm_num [windowFraction],
      Real.log_inv]
  unfold binaryEntropy negPLogP log2
  rw [if_neg (by norm_num [windowFraction]), if_neg (by norm_num [windowFraction]), he₁, he₂]
  simp_rw [← mul_div_assoc, ← add_div]
  apply (div_lt_iff₀ (Real.log_pos one_lt_two)).mpr
  norm_num [windowFraction, ballExponentBound]
  linarith only [h₃, hx, hy, log_two_lower]

/-- The second-degree polynomial lies above its chord on a closed row range. -/
private theorem row_polynomial_pos {b c v l u : ℝ}
    (hlu : l < u) (hl : l ≤ v) (hu : v ≤ u)
    (hlpos : 0 < 4*windowFraction*(3*(1-windowFraction)-c*l) -
      (3-8*l-8*targetRate+spectralMargin-b*windowFraction)^2)
    (hupos : 0 < 4*windowFraction*(3*(1-windowFraction)-c*u) -
      (3-8*u-8*targetRate+spectralMargin-b*windowFraction)^2) :
    0 < 4*windowFraction*(3*(1-windowFraction)-c*v) -
      (3-8*v-8*targetRate+spectralMargin-b*windowFraction)^2 := by
  let g := fun t => 4*windowFraction*(3*(1-windowFraction)-c*t) -
    (3-8*t-8*targetRate+spectralMargin-b*windowFraction)^2
  change 0 < g l at hlpos
  change 0 < g u at hupos
  change 0 < g v
  have hchord : (u-l)*g v =
      (u-v)*g l + (v-l)*g u + 64*(u-l)*(v-l)*(u-v) := by dsimp [g]; ring
  have hh : 0 < (u-v)*g l + (v-l)*g u := by
    by_cases hh : v = l
    · subst v
      simpa using mul_pos (sub_pos.mpr hlu) hlpos
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) hlpos.le)
        (mul_pos (sub_pos.mpr (lt_of_le_of_ne hl (fun h => hh h.symm))) hupos)
  apply pos_of_mul_pos_left _ (sub_nonneg.mpr hlu.le)
  rw [mul_comm, hchord]
  exact add_pos_of_pos_of_nonneg hh (by positivity)

private theorem row_margin {b c v l u : ℝ}
    (hlu : l < u) (hl : l ≤ v) (hu : v ≤ u) (hc : 0 ≤ c)
    (hbot : 0 ≤ v) (hA : 1 ≤ 3*(1-windowFraction)-c*u)
    (hlpos : 0 < 4*windowFraction*(3*(1-windowFraction)-c*l) -
      (3-8*l-8*targetRate+spectralMargin-b*windowFraction)^2)
    (hupos : 0 < 4*windowFraction*(3*(1-windowFraction)-c*u) -
      (3-8*u-8*targetRate+spectralMargin-b*windowFraction)^2) :
    let A := 3*(1-windowFraction)-c*v
    1 ≤ A ∧ A ≤ 3 ∧
      3-8*v-8*targetRate+spectralMargin < b*windowFraction+2*Real.sqrt (windowFraction*A) := by
  let A := 3*(1-windowFraction)-c*v
  have hlA : 1 ≤ A := hA.trans (by dsimp [A]; linarith [mul_le_mul_of_nonneg_left hu hc])
  have huA : A ≤ 3 := by
    dsimp [A]
    norm_num [windowFraction]
    linarith [mul_nonneg hc hbot]
  have hpos := row_polynomial_pos hlu hl hu hlpos hupos
  have hx : 0 ≤ windowFraction*A := mul_nonneg (by norm_num [windowFraction]) (by linarith)
  refine ⟨hlA, huA, ?_⟩
  have hs : ((3-8*v-8*targetRate+spectralMargin-b*windowFraction)/2)^2 < windowFraction*A := by
    change 0 < 4*windowFraction*A - _ at hpos
    nlinarith only [hpos]
  have hs' := Real.lt_sqrt_of_sq_lt hs
  linarith only [hs']

/-- Every admissible average variance has a row with a uniformly positive
margin. The constant here deliberately rounds down. -/
theorem schur_row_with_margin {v : ℝ} (h₀ : 0 ≤ v) (h₁ : v ≤ 0.0588) :
    ∃ b c : ℝ, SchurRow b c ∧ 0 ≤ b ∧ b ≤ 2 ∧
      let A := 3*(1-windowFraction)-c*v
      1 ≤ A ∧ A ≤ 3 ∧
      3-8*v-8*targetRate+spectralMargin < b*windowFraction+2*Real.sqrt (windowFraction*A) := by
  by_cases ha : v ≤ 0.004
  · refine ⟨1.14,69.54,Or.inl ⟨rfl,rfl⟩,by norm_num,by norm_num, ?_⟩
    exact row_margin (l := 0) (u := 0.004) (by norm_num) h₀ ha (by norm_num) h₀
      (by norm_num [windowFraction]) (by norm_num [windowFraction,targetRate,spectralMargin])
      (by norm_num [windowFraction,targetRate,spectralMargin])
  by_cases hb : v ≤ 0.007
  · refine ⟨1.1,66.25,Or.inr (Or.inl ⟨rfl,rfl⟩),by norm_num,by norm_num, ?_⟩
    exact row_margin (l := 0.004) (u := 0.007) (by norm_num) (le_of_lt (lt_of_not_ge ha)) hb
      (by norm_num) h₀ (by norm_num [windowFraction])
      (by norm_num [windowFraction,targetRate,spectralMargin])
      (by norm_num [windowFraction,targetRate,spectralMargin])
  by_cases hc : v ≤ 0.02
  · refine ⟨1,59.2,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)),by norm_num,by norm_num, ?_⟩
    exact row_margin (l := 0.007) (u := 0.02) (by norm_num) (le_of_lt (lt_of_not_ge hb)) hc
      (by norm_num) h₀ (by norm_num [windowFraction])
      (by norm_num [windowFraction,targetRate,spectralMargin])
      (by norm_num [windowFraction,targetRate,spectralMargin])
  · refine ⟨0,28,Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)),by norm_num,by norm_num, ?_⟩
    exact row_margin (l := 0.02) (u := 0.0588) (by norm_num) (le_of_lt (lt_of_not_ge hc)) h₁
      (by norm_num) h₀ (by norm_num [windowFraction])
      (by norm_num [windowFraction,targetRate,spectralMargin])
      (by norm_num [windowFraction,targetRate,spectralMargin])

run_cmd do
  for result in #[``punctureCost_lt, ``window_ball_exponent, ``schur_row_with_margin] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
