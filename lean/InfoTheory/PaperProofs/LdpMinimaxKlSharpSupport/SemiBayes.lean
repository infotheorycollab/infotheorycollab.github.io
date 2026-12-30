import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SemiDensity
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SemiPointwise

/-!
# Integrated second-difference bound for finite-prior Bayes risks (Lemma 5)
-/

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory Set Filter Topology ProbabilityTheory Matrix WithLp

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

lemma phi_add_le {h m η : ℝ} (hh : 0 ≤ h) (hm : 0 < m) (hη : 0 ≤ η) :
    phi h (m + η) ≤ phi h m + η := by
  rw [phi_expand hh (by linarith), phi_expand hh hm]
  have := Real.log_le_log hm (by linarith : m ≤ m + η)
  nlinarith [mul_le_mul_of_nonneg_left this hh]

lemma curvErr_nonneg {s a y ρ D : ℝ} (ha : 0 < a) : 0 ≤ curvErr s a y ρ D := by
  unfold curvErr; positivity

/-- Unnormalized pointwise inequality for the two-sided perturbation. -/
theorem pointwise_two_sided {J : Type*} [Fintype J] {ω h rp rm : J → ℝ} (hω : ∀ j, 0 ≤ ω j)
    (hP : 0 < ∑ j, ω j) (hh : ∀ j, 0 ≤ h j) (hrp : ∀ j, 0 < rp j) (hrm : ∀ j, 0 < rm j)
    {ρ : ℝ} (hρ1 : ρ ≤ 1) (hρ : ∀ j, ρ ≤ (rp j + rm j) / 2)
    {vp vm s a x η : ℝ} (hvp : 0 < vp) (hvm : 0 < vm) (hs : 0 < s) (ha : 0 < a) (hη : 0 < η) :
    ρ * ∑ j, ω j * phi (h j) ((∑ j, ω j * h j) / (∑ j, ω j) + η) ≤
      ∑ j, ω j * (rp j / 2 * phi (h j) vp + rm j / 2 * phi (h j) vm +
        curvErr s a ((rp j - 1) / s) (rp j) (h j - x) / 2 +
        curvErr s a ((rm j - 1) / s) (rm j) (h j - x) / 2 + η) := by
  set P := ∑ j, ω j
  set m := (∑ j, ω j * h j) / P
  have hS0 : 0 ≤ ∑ j, ω j * h j := Finset.sum_nonneg fun j _ => mul_nonneg (hω j) (hh j)
  have hm0 : 0 ≤ m := div_nonneg hS0 hP.le
  have hce : ∀ r : J → ℝ, ∀ j, 0 ≤ curvErr s a ((r j - 1) / s) (r j) (h j - x) := fun r j =>
    curvErr_nonneg ha
  rcases hm0.eq_or_lt with h0 | hm
  · -- all targets vanish on the support
    have hzero : ∀ j, ω j * h j = 0 := by
      have h1 : ∑ j, ω j * h j = 0 := by
        rcases div_eq_zero_iff.mp h0.symm with h | h
        · exact h
        · exact absurd h hP.ne'
      intro j
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hω j) (hh j)).mp h1 j
        (Finset.mem_univ j)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases (hω j).eq_or_lt with h1 | h1
    · rw [← h1]; simp
    · have h2 : h j = 0 := by
        rcases mul_eq_zero.mp (hzero j) with h | h
        · exact absurd h h1.ne'
        · exact h
      have h3 : phi (h j) (m + η) = η := by rw [h2, ← h0]; simp
      rw [h3]
      have a1 : 0 ≤ rp j / 2 * phi (h j) vp :=
        mul_nonneg (by have := hrp j; positivity) (phi_nonneg (hh j) hvp)
      have a2 : 0 ≤ rm j / 2 * phi (h j) vm :=
        mul_nonneg (by have := hrm j; positivity) (phi_nonneg (hh j) hvm)
      have a3 := hce rp j
      have a4 := hce rm j
      have a5 : ρ * η ≤ η := by nlinarith
      calc ρ * (ω j * η) = ω j * (ρ * η) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h1.le
  · -- normalized weights
    let q : J → ℝ := fun j => ω j / P
    have hq : ∀ j, 0 ≤ q j := fun j => div_nonneg (hω j) hP.le
    have hq1 : ∑ j, q j = 1 := by
      simp only [q]; rw [← Finset.sum_div, div_self hP.ne']
    have hqm : m = ∑ j, q j * h j := by
      simp only [q, m]; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
    have hωq : ∀ j, ω j = P * q j := fun j => by simp only [q]; field_simp
    have h1 := posterior_perturb hq hq1 hrp hh hqm hm hvp hs ha (x := x)
    have h2 := posterior_perturb hq hq1 hrm hh hqm hm hvm hs ha (x := x)
    have h3 : ρ * ∑ j, q j * phi (h j) (m + η) ≤
        (∑ j, q j * rp j * phi (h j) m + ∑ j, q j * rm j * phi (h j) m) / 2 + η := by
      rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
      calc ∑ j, ρ * (q j * phi (h j) (m + η))
          ≤ ∑ j, ((q j * rp j * phi (h j) m + q j * rm j * phi (h j) m) / 2 + q j * η) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have p0 := phi_nonneg (hh j) hm
            have p1 := phi_add_le (hh j) hm hη.le
            have p2 := phi_nonneg (hh j) (by linarith : 0 < m + η)
            have p3 : ρ * phi (h j) (m + η) ≤ (rp j + rm j) / 2 * phi (h j) m + η := by
              rcases le_total 0 ρ with hρ0 | hρ0
              · have a1 := mul_le_mul_of_nonneg_left p1 hρ0
                have a2 := mul_le_mul_of_nonneg_right (hρ j) p0
                nlinarith
              · have a1 : ρ * phi (h j) (m + η) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hρ0 p2
                have a2 : 0 ≤ (rp j + rm j) / 2 * phi (h j) m :=
                  mul_nonneg (by have := hrp j; have := hrm j; positivity) p0
                linarith
            calc ρ * (q j * phi (h j) (m + η)) = q j * (ρ * phi (h j) (m + η)) := by ring
              _ ≤ q j * ((rp j + rm j) / 2 * phi (h j) m + η) := mul_le_mul_of_nonneg_left p3 (hq j)
              _ = _ := by ring
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hq1, one_mul]
    have h4 : ρ * ∑ j, ω j * phi (h j) (m + η) = P * (ρ * ∑ j, q j * phi (h j) (m + η)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hωq j]; ring
    have h5 : ∑ j, ω j * (rp j / 2 * phi (h j) vp + rm j / 2 * phi (h j) vm +
        curvErr s a ((rp j - 1) / s) (rp j) (h j - x) / 2 +
        curvErr s a ((rm j - 1) / s) (rm j) (h j - x) / 2 + η) =
        P * ((∑ j, q j * rp j * phi (h j) vp) / 2 + (∑ j, q j * rm j * phi (h j) vm) / 2 +
          (∑ j, q j * curvErr s a ((rp j - 1) / s) (rp j) (h j - x)) / 2 +
          (∑ j, q j * curvErr s a ((rm j - 1) / s) (rm j) (h j - x)) / 2 + (∑ j, q j) * η) := by
      rw [Finset.sum_div, Finset.sum_div, Finset.sum_div, Finset.sum_div,
        Finset.sum_mul Finset.univ q η,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hωq j]; ring
    rw [h4, h5]
    refine mul_le_mul_of_nonneg_left ?_ hP.le
    rw [hq1]
    linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Mean error level produced by the moment bounds. -/
noncomputable def errLevel (L C s : ℝ) : ℝ :=
  8 / 3 * s ^ 2 * ((1 / (22 * L ^ 2)) / 2 * (1000 * L ^ 4) + 2 / (2 * (1 / (22 * L ^ 2)))) +
    16 * s ^ 4 * (2 + (C + 2 * C) / 3)

lemma lintegral_curvErr {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hS2 : ∀ i, S i i ≤ 2)
    {L C s : ℝ} (hL : 0 < L) (hC : 0 ≤ C) (hs : 0 < s) (θ : ι → ℝ) (i : ι)
    {r : EuclideanSpace ℝ ι → ℝ} (hr : Measurable r) (hr0 : ∀ x, 0 < r x)
    (h4 : ∫⁻ x, ENNReal.ofReal (((r x - 1) / s) ^ 4) ∂(gN θ S) ≤ ENNReal.ofReal (1000 * L ^ 4))
    (h12 : ∫⁻ x, ENNReal.ofReal (((r x - 1) / s) ^ 12) ∂(gN θ S) ≤ ENNReal.ofReal C)
    (h6 : ∫⁻ x, ENNReal.ofReal ((r x)⁻¹ ^ 6) ∂(gN θ S) ≤ ENNReal.ofReal C) :
    ∫⁻ x, ENNReal.ofReal (curvErr s (1 / (22 * L ^ 2)) ((r x - 1) / s) (r x) (θ i - x.ofLp i)) ∂(gN θ S) ≤
      ENNReal.ofReal (errLevel L C s) := by
  set a := 1 / (22 * L ^ 2)
  have ha : 0 < a := by positivity
  let c4 := 8 / 3 * s ^ 2 * (a / 2)
  let c2 := 8 / 3 * s ^ 2 / (2 * a) + 16 * s ^ 4
  let c6 := 16 * s ^ 4 / 3
  let c12 := 32 * s ^ 4 / 3
  have hc4 : 0 ≤ c4 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  have hc6 : 0 ≤ c6 := by positivity
  have hc12 : 0 ≤ c12 := by positivity
  have hD : ∫⁻ x, ENNReal.ofReal ((x.ofLp i - θ i) ^ 2) ∂(gN θ S) ≤ ENNReal.ofReal 2 := by
    rw [lintegral_sq_dev hS]; exact ENNReal.ofReal_le_ofReal (hS2 i)
  have e : ∀ x : EuclideanSpace ℝ ι,
      ENNReal.ofReal (curvErr s a ((r x - 1) / s) (r x) (θ i - x.ofLp i)) =
      ENNReal.ofReal c4 * ENNReal.ofReal (((r x - 1) / s) ^ 4) +
      (ENNReal.ofReal c2 * ENNReal.ofReal ((x.ofLp i - θ i) ^ 2) +
      (ENNReal.ofReal c6 * ENNReal.ofReal ((r x)⁻¹ ^ 6) +
       ENNReal.ofReal c12 * ENNReal.ofReal (((r x - 1) / s) ^ 12))) := by
    intro x
    have p4 : 0 ≤ ((r x - 1) / s) ^ 4 := by positivity
    have p12 : 0 ≤ ((r x - 1) / s) ^ 12 := by positivity
    have p6 : 0 ≤ (r x)⁻¹ ^ 6 := by have := hr0 x; positivity
    have p2 : 0 ≤ (x.ofLp i - θ i) ^ 2 := sq_nonneg _
    rw [← ENNReal.ofReal_mul hc4, ← ENNReal.ofReal_mul hc2, ← ENNReal.ofReal_mul hc6,
      ← ENNReal.ofReal_mul hc12, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    simp only [curvErr, c4, c2, c6, c12]; ring
  have m4 : Measurable fun x => ENNReal.ofReal (((r x - 1) / s) ^ 4) := by fun_prop
  have m12 : Measurable fun x => ENNReal.ofReal (((r x - 1) / s) ^ 12) := by fun_prop
  have m6 : Measurable fun x => ENNReal.ofReal ((r x)⁻¹ ^ 6) := by fun_prop
  have m2 : Measurable fun x : EuclideanSpace ℝ ι => ENNReal.ofReal ((x.ofLp i - θ i) ^ 2) := by fun_prop
  simp_rw [e]
  rw [lintegral_add_left (m4.const_mul _), lintegral_add_left (m2.const_mul _),
    lintegral_add_left (m6.const_mul _), lintegral_const_mul _ m4, lintegral_const_mul _ m2,
    lintegral_const_mul _ m6, lintegral_const_mul _ m12]
  calc _ ≤ ENNReal.ofReal c4 * ENNReal.ofReal (1000 * L ^ 4) + (ENNReal.ofReal c2 * ENNReal.ofReal 2 +
        (ENNReal.ofReal c6 * ENNReal.ofReal C + ENNReal.ofReal c12 * ENNReal.ofReal C)) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul hc4, ← ENNReal.ofReal_mul hc2, ← ENNReal.ofReal_mul hc6,
          ← ENNReal.ofReal_mul hc12, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        simp only [errLevel, c4, c2, c6, c12]; ring

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
