module
public import Mathlib.Analysis.Real.Pi.Bounds
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Distribution
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
/-! # First violation of the spatial obstacle in Theorem 2(b) -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real Set Bornology
open scoped Topology FourierTransform SchwartzMap
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line

theorem tri_dom (n : ℤ) (x : ℝ) : ‖triCoeff n * cos (n*x)‖ ≤ triCoeff n := by
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (tri_nn _)]
  exact mul_le_of_le_one_right (tri_nn _) (abs_cos_le_one _)

theorem triangle_cont : Continuous triangle := by
  simp_rw [funext triangle_cos]
  exact (continuous_tsum (f := fun k x => triCoeff k * cos (k*x))
    (fun k => by fun_prop) tri_sum tri_dom).div_const _

theorem triangle_cap (x : ℝ) : triangle x ≤ π/4 := by
  have ht : triangle 0 = π/4 := by rw [triangle_base];simp;simp [pi_pos.le]
  rw [← ht,triangle_cos,triangle_cos]
  simp only [mul_zero,cos_zero,mul_one]
  apply div_le_div_of_nonneg_right _ pi_pos.le
  apply Summable.tsum_le_tsum _ _ tri_sum
  · exact fun k => le_trans (le_abs_self _) (tri_dom k x)
  exact Summable.of_norm_bounded tri_sum (fun k => tri_dom k x)

def obstacle (t : ℝ) := π/4-|ang t|/2
def obstacleTest (φ : 𝓢(ℝ,ℂ)) := 2*π*(∫ t, obstacle t*(φ t).re)
def slack (φ : 𝓢(ℝ,ℂ)) (t : ℝ) := (triangle (ang t)-obstacle t)*(φ t).re

variable {φ : 𝓢(ℝ,ℂ)}

theorem slack_int (hc : HasCompactSupport (φ : ℝ → ℂ)) : Integrable (slack φ) := by
  have hh : Continuous (φ : ℝ → ℂ) := φ.continuous
  have hf : Continuous (slack φ) := by
    have := triangle_cont
    unfold slack obstacle ang
    fun_prop
  apply hf.integrable_of_hasCompactSupport
  apply hc.mono
  intro t ht
  contrapose ht
  have he : φ t = 0 := not_ne_iff.mp ht
  simp [slack,he]

theorem obstacle_sub (hc : HasCompactSupport (φ : ℝ → ℂ)) :
    (extremalDist φ).re - obstacleTest φ =
      2*π*(∫ t, slack φ t) + (∑' n : ℤ, (φ (1/2+n)).re) -
      ((∑' n : ℤ, (φ n).re)-(φ 0).re) := by
  have hh : Continuous (φ : ℝ → ℂ) := φ.continuous
  have hi : Integrable (fun t => (triangle (ang t):ℂ)*φ t) := by
    apply Continuous.integrable_of_hasCompactSupport
    · have := triangle_cont
      unfold ang
      fun_prop
    exact HasCompactSupport.mul_left hc
  have hj : Integrable (fun t => obstacle t*(φ t).re) := by
    apply Continuous.integrable_of_hasCompactSupport
    · unfold obstacle ang
      fun_prop
    apply hc.mono
    intro t ht
    contrapose ht
    have he : φ t = 0 := not_ne_iff.mp ht
    simp [he]
  have hk : Integrable (fun t => triangle (ang t)*(φ t).re) := by
    simpa [Complex.mul_re] using hi.re
  have he : (∫ t, (triangle (ang t):ℂ)*φ t).re = ∫ t, triangle (ang t)*(φ t).re := by
    change RCLike.re (∫ t, (triangle (ang t):ℂ)*φ t) = _
    rw [← integral_re hi]
    simp
  rw [extremal_eval,bk_space,Complex.sub_re,Complex.add_re,Complex.sub_re,
    Complex.re_tsum (lattice_sum φ _),Complex.re_tsum (sampled_sum φ),obstacleTest]
  have hl : (∫ t, slack φ t) = (∫ t, triangle (ang t)*(φ t).re) -
      (∫ t, obstacle t*(φ t).re) := by simp_rw [slack,sub_mul,integral_sub hk hj]
  rw [hl,Complex.mul_re,he]
  norm_num [Complex.mul_re,Complex.mul_im]
  ring

theorem bk_minor (hp : ∀ t, 0 ≤ (φ t).re) (hs : ∀ t, 1 ≤ |t| → φ t = 0) :
    obstacleTest φ ≤ (extremalDist φ).re := by
  have hc : HasCompactSupport (φ : ℝ → ℂ) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1))
    intro x hx
    exact abs_le.mp (le_of_not_ge fun h => hx (hs _ h))
  rw [← sub_nonneg,obstacle_sub hc]
  have he (k : ℤ) (hk : k ≠ 0) : (φ k).re = 0 := by
    rw [hs k (by nlinarith [int_sq hk,sq_abs (k:ℝ),abs_nonneg (k:ℝ)])]
    rfl
  rw [tsum_eq_single 0 he,Int.cast_zero,sub_self,sub_zero]
  exact add_nonneg (mul_nonneg (by positivity)
    (integral_nonneg fun t => mul_nonneg (sub_nonneg.mpr (triangle_major _)) (hp t)))
    (tsum_nonneg fun _ => hp _)

theorem slack_small {c : ℝ} (h : |c| = 1) (hc : HasCompactSupport (φ : ℝ → ℂ))
    (hp : ∀ x, (φ x).re ≤ 1) (hs : ∀ x, 1/256 ≤ |x-c| → φ x = 0) :
    (∫ t, slack φ t) ≤ 1/16 := by
  let S := Icc (c-1/256) (c+1/256)
  have hi : Integrable (S.indicator (fun _ => (8:ℝ))) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hu : (∫ t, slack φ t) ≤ ∫ t, S.indicator (fun _ => (8:ℝ)) t := by
    apply integral_mono (slack_int hc) hi
    intro t
    by_cases ht : t ∈ S
    · rw [indicator_of_mem ht,slack]
      apply (mul_le_of_le_one_right (sub_nonneg.mpr (triangle_major _)) (hp t)).trans
      have hd := abs_le.mp h.le
      have he : |t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
      rw [ang,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
      nlinarith [triangle_cap (2*π*t),pi_lt_four,pi_pos]
    have he : 1/256 ≤ |t-c| := by
      by_contra! h'
      have hl := abs_lt.mp h'
      exact ht ⟨by linarith,by linarith⟩
    rw [indicator_of_notMem ht,slack,hs _ he]
    simp
  rw [integral_indicator measurableSet_Icc,setIntegral_const,
    volume_real_Icc_of_le (by linarith : c-1/256 ≤ c+1/256),smul_eq_mul] at hu
  linarith

/-- A nonnegative smooth test in an arbitrarily small neighborhood of either
of the first negative atoms. The radius and coordinate use t=x/(2π). -/
theorem bk_fails {k : ℤ} (hk : k = 1 ∨ k = -1) {r : ℝ} (hr : 0 < r) :
    ∃ φ : 𝓢(ℝ,ℂ), (∀ t, 0 ≤ (φ t).re ∧ (φ t).im = 0) ∧
      (∀ t : ℝ, r ≤ |t-k| → φ t = 0) ∧ (extremalDist φ).re < obstacleTest φ := by
  have h : |(k:ℝ)| = 1 := by rcases hk with rfl|rfl <;> norm_num
  let d := min r (1/256)
  have hd : 0 < d := by unfold d;positivity
  let β : ContDiffBump (k:ℝ) := ⟨d/2,d,by positivity,by linarith⟩
  have hc : HasCompactSupport (fun t => (β t:ℂ)) := by
    apply β.hasCompactSupport.mono
    intro t ht
    change β t ≠ 0
    intro he
    exact ht (by simp [he])
  let ψ := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp β.contDiff)
  have hψ (x : ℝ) : d ≤ |x-k| → ψ x = 0 := by
    intro hx
    have he : β x = 0 := β.zero_of_le_dist (by rw [Real.dist_eq];exact hx)
    change (β x : ℂ) = 0
    rw [he,Complex.ofReal_zero]
  have hs (t : ℝ) (ht : 1/256 ≤ |t-k|) := hψ t ((min_le_right _ _).trans ht)
  have h₁ : ψ k = 1 := by
    have he := β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)
    change (β k:ℂ) = 1
    rw [he,Complex.ofReal_one]
  refine ⟨ψ,fun t => ⟨β.nonneg,rfl⟩,fun t ht => hψ t ((min_le_left _ _).trans ht),?_⟩
  rw [← sub_neg,obstacle_sub hc]
  have ho (n : ℤ) : (ψ (1/2+n)).re = 0 := by
    have he : 1/256 ≤ |1/2+(n:ℝ)-k| := by
      rcases lt_or_ge n k with ht|ht
      · have ht' : (n:ℝ)+1 ≤ k := by exact_mod_cast (show n+1 ≤ k by omega)
        linarith [neg_le_abs (1/2+(n:ℝ)-k)]
      have ht' : (k:ℝ) ≤ n := by exact_mod_cast ht
      linarith [le_abs_self (1/2+(n:ℝ)-k)]
    rw [hs _ he]
    rfl
  have he (n : ℤ) (hn : n ≠ k) : (ψ n).re = 0 := by
    have hh : 1/256 ≤ |(n:ℝ)-k| := by
      have hi := int_sq (sub_ne_zero.mpr hn)
      push_cast at hi
      nlinarith [sq_abs ((n:ℝ)-k),abs_nonneg ((n:ℝ)-k)]
    rw [hs _ hh]
    rfl
  have hu := slack_small (φ := ψ) h hc (fun _ => β.le_one) hs
  have hz : ψ 0 = 0 := hs _ (by rw [zero_sub,abs_neg,h];norm_num)
  simp only [ho,tsum_zero,tsum_eq_single k he,h₁,hz,Complex.one_re,Complex.zero_re]
  nlinarith [pi_pos,pi_lt_four]

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line
