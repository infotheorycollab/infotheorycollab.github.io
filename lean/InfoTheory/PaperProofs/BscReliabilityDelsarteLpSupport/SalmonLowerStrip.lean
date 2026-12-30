import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SalmonUpperStrip
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Lean.Util.CollectAxioms

/-!
# The lower-branch Salmon derivative on the full strip

The substitution `A = √(w² + c²)` yields an odd Stieltjes integral.
Its imaginary cuts start at `±i √(1 - c²)`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Set Filter MeasureTheory ComplexOrder
open scoped Topology

/-- The distance from zero to either cut endpoint in the transformed plane. -/
def salmonLowerRadius (c : ℝ) : ℝ := Real.sqrt (1 - c ^ 2)

/-- The domain in the transformed variable. -/
def salmonLowerDomain (c : ℝ) : Set ℂ :=
  {A | A ^ 2 + (1 - (c : ℂ) ^ 2) ∈ Complex.slitPlane}

/-- The density in the lower-branch integral. -/
def salmonLowerDensity (c t : ℝ) : ℝ :=
  Real.sqrt (t ^ 2 - 1) / Real.sqrt (t ^ 2 - c ^ 2)

/-- The Stieltjes integral above the lower-branch endpoint. -/
def salmonLowerIntegral (c : ℝ) (a : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 1, (salmonLowerDensity c t : ℂ) / ((t : ℂ) ^ 2 + a)

/-- The lower-branch derivative in its original variable. -/
def salmonLowerDerivative (c : ℝ) (w : ℂ) : ℂ :=
  (2 * Complex.sqrt (w ^ 2 + (c : ℂ) ^ 2) / (Real.pi : ℂ)) *
    salmonLowerIntegral c (w ^ 2)

/-- The lower-branch derivative in the square-root variable. -/
def salmonLowerH (c : ℝ) (A : ℂ) : ℂ :=
  (2 * A / (Real.pi : ℂ)) * salmonLowerIntegral c (A ^ 2 - (c : ℂ) ^ 2)

/-- The holomorphic map used for the lower branch. -/
def salmonLowerMap (c : ℝ) (u : ℂ) : ℂ :=
  salmonLowerH c ((salmonLowerRadius c : ℂ) * Complex.sinh (2 * u))

/-- The real reparametrization used in the lower branch. -/
def salmonLowerReparam (c σ : ℝ) : ℝ :=
  (1 / 2) * Real.arsinh
    (Real.sqrt (Real.sinh (2 * σ) ^ 2 + c ^ 2) / salmonLowerRadius c)

private lemma lower_one_sub_sq_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    0 < 1 - c ^ 2 := by
  nlinarith [mul_pos (sub_pos.mpr hc1) (show 0 < 1 + c by linarith)]

private lemma lower_radius_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    0 < salmonLowerRadius c :=
  Real.sqrt_pos.mpr (lower_one_sub_sq_pos hc0 hc1)

private lemma lower_radius_sq {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    salmonLowerRadius c ^ 2 = 1 - c ^ 2 :=
  Real.sq_sqrt (lower_one_sub_sq_pos hc0 hc1).le

private lemma lower_sq_add_re (A : ℂ) (b : ℝ) :
    (A ^ 2 + (b : ℂ)).re = A.re ^ 2 - A.im ^ 2 + b := by
  simp [pow_two, Complex.add_re, Complex.mul_re]

private lemma lower_sq_add_im (A : ℂ) (b : ℝ) :
    (A ^ 2 + (b : ℂ)).im = 2 * A.re * A.im := by
  simp only [pow_two, Complex.add_im, Complex.mul_im, Complex.ofReal_im, add_zero]
  ring

/-- The complement of the cuts includes the open imaginary segment between the endpoints. -/
theorem salmonLowerDomain_iff {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (A : ℂ) :
    A ∈ salmonLowerDomain c ↔ A.re ≠ 0 ∨ |A.im| < salmonLowerRadius c := by
  have hc := lower_one_sub_sq_pos hc0 hc1
  have hcast : (1 - (c : ℂ) ^ 2) = ((1 - c ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  change (A ^ 2 + (1 - (c : ℂ) ^ 2) ∈ Complex.slitPlane) ↔ _
  rw [hcast, Complex.mem_slitPlane_iff, lower_sq_add_re, lower_sq_add_im]
  by_cases hA : A.re = 0
  · have hcmp : |A.im| < salmonLowerRadius c ↔ A.im ^ 2 < 1 - c ^ 2 := by
      rw [← sq_lt_sq₀ (abs_nonneg _) (lower_radius_pos hc0 hc1).le,
        sq_abs, lower_radius_sq hc0 hc1]
    simp only [hA, ne_eq, not_true_eq_false, false_or, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero, zero_mul, zero_sub, or_false, hcmp]
    constructor <;> intro h <;> linarith
  · simp only [hA, ne_eq, not_false_eq_true, true_or, iff_true]
    by_cases hi : A.im = 0
    · left
      nlinarith [sq_nonneg A.re]
    · exact Or.inr (mul_ne_zero (mul_ne_zero (by norm_num) hA) hi)

private lemma lower_density_nonneg (c t : ℝ) : 0 ≤ salmonLowerDensity c t := by
  unfold salmonLowerDensity
  positivity

private lemma lower_density_le_one {c t : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (ht : 1 < t) : salmonLowerDensity c t ≤ 1 := by
  have hc := lower_one_sub_sq_pos hc0 hc1
  have ht2 : 1 < t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
  have hden : 0 < Real.sqrt (t ^ 2 - c ^ 2) := Real.sqrt_pos.mpr (by linarith)
  exact (div_le_one hden).mpr (Real.sqrt_le_sqrt (by linarith))

private lemma lower_density_integrable (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    IntegrableOn (fun t : ℝ => salmonLowerDensity c t / t ^ 2) (Ioi 1) := by
  have hbase : IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num) (by norm_num)).congr_fun
      (fun t ht => ?_) measurableSet_Ioi
    change t ^ (-(2 : ℝ)) = (t ^ (2 : ℕ))⁻¹
    rw [Real.rpow_neg (show 0 ≤ t by linarith [mem_Ioi.mp ht]), Real.rpow_ofNat]
  have hm : Measurable (fun t : ℝ => salmonLowerDensity c t / t ^ 2) := by
    unfold salmonLowerDensity
    fun_prop
  refine Integrable.mono' hbase hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (lower_density_nonneg c t) (sq_nonneg t)),
    ← one_div]
  exact div_le_div_of_nonneg_right (lower_density_le_one hc0 hc1 ht) (sq_nonneg t)

set_option maxHeartbeats 800000 in
/-- The transformed integral is complex differentiable throughout its slit domain. -/
theorem salmonLowerH_differentiableAt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {A : ℂ} (hA : A ∈ salmonLowerDomain c) : DifferentiableAt ℂ (salmonLowerH c) A := by
  have harg : (A ^ 2 - (c : ℂ) ^ 2) + (1 : ℂ) ^ 2 ∈ Complex.slitPlane := by
    change A ^ 2 + (1 - (c : ℂ) ^ 2) ∈ Complex.slitPlane at hA
    rw [show (A ^ 2 - (c : ℂ) ^ 2) + (1 : ℂ) ^ 2 = A ^ 2 + (1 - (c : ℂ) ^ 2) by ring]
    exact hA
  have hmeas : Measurable (salmonLowerDensity c) := by unfold salmonLowerDensity; fun_prop
  have hInt : DifferentiableAt ℂ (salmonLowerIntegral c) (A ^ 2 - (c : ℂ) ^ 2) :=
    weighted_stieltjes_differentiableAt (c := 1) (ρ := salmonLowerDensity c)
      le_rfl harg hmeas (lower_density_nonneg c)
      (lower_density_integrable c hc0 hc1)
  have harg_diff : DifferentiableAt ℂ (fun z : ℂ => z ^ 2 - (c : ℂ) ^ 2) A :=
    (differentiableAt_id.pow 2).sub_const ((c : ℂ) ^ 2)
  have hscale : DifferentiableAt ℂ (fun z : ℂ => 2 * z / (Real.pi : ℂ)) A :=
    (differentiableAt_id.const_mul (2 : ℂ)).div_const (Real.pi : ℂ)
  have hcomp : DifferentiableAt ℂ (fun z : ℂ => salmonLowerIntegral c (z ^ 2 - (c : ℂ) ^ 2)) A :=
    DifferentiableAt.comp A (g := salmonLowerIntegral c)
      (f := fun z : ℂ => z ^ 2 - (c : ℂ) ^ 2) hInt harg_diff
  change DifferentiableAt ℂ (fun z : ℂ =>
    (2 * z / (Real.pi : ℂ)) * salmonLowerIntegral c (z ^ 2 - (c : ℂ) ^ 2)) A
  exact hscale.fun_mul hcomp

/-- The transformed function is holomorphic on the complement of its two cuts. -/
theorem salmonLowerH_analyticOnNhd {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    AnalyticOnNhd ℂ (salmonLowerH c) (salmonLowerDomain c) := by
  have hopen : IsOpen (salmonLowerDomain c) :=
    Complex.isOpen_slitPlane.preimage (by fun_prop : Continuous (fun A : ℂ => A ^ 2 + (1 - (c : ℂ) ^ 2)))
  exact DifferentiableOn.analyticOnNhd
    (fun _ hA => (salmonLowerH_differentiableAt hc0 hc1 hA).differentiableWithinAt) hopen

/-- For the lower branch, the lower integration endpoint in the printed formula is one. -/
theorem salmonLowerDerivative_eq_printed_integral {c : ℝ} (hc : c ≤ 1) (w : ℂ) :
    salmonLowerDerivative c w =
      (2 * Complex.sqrt (w ^ 2 + (c : ℂ) ^ 2) / (Real.pi : ℂ)) *
        ∫ t : ℝ in Ici (max 1 c), (salmonLowerDensity c t : ℂ) / ((t : ℂ) ^ 2 + w ^ 2) := by
  rw [max_eq_left hc, integral_Ici_eq_integral_Ioi]
  rfl

/-- Inclusion of the single endpoint does not change the integral. -/
theorem salmonLowerH_eq_printed_integral (c : ℝ) (A : ℂ) :
    salmonLowerH c A = (2 * A / (Real.pi : ℂ)) * ∫ t : ℝ in Ici 1,
      (salmonLowerDensity c t : ℂ) / ((t : ℂ) ^ 2 - (c : ℂ) ^ 2 + A ^ 2) := by
  unfold salmonLowerH salmonLowerIntegral
  rw [integral_Ici_eq_integral_Ioi]
  have hden (t : ℝ) : (t : ℂ) ^ 2 - (c : ℂ) ^ 2 + A ^ 2 =
      (t : ℂ) ^ 2 + (A ^ 2 - (c : ℂ) ^ 2) := by ring
  simp_rw [hden]

/-- The Stieltjes integral is even in the new variable, and its prefactor is odd. -/
theorem salmonLowerH_odd (c : ℝ) (A : ℂ) :
    salmonLowerH c (-A) = -salmonLowerH c A := by
  simp [salmonLowerH, mul_neg, neg_div, neg_mul]

private lemma lower_sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  simpa only [Complex.sqrt] using Complex.cpow_ofNat_inv_pow z 2

private lemma lower_sqrt_re_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    0 < (Complex.sqrt z).re := by
  rw [Complex.sqrt, Complex.cpow_inv_two_re]
  apply Real.sqrt_pos.mpr
  rcases Complex.mem_slitPlane_iff.mp hz with h | h
  · linarith [norm_nonneg z]
  · have hnorm := Complex.abs_re_lt_norm.mpr h
    linarith [(abs_lt.mp hnorm).1]

/-- The original derivative agrees with the transformed integral under the prescribed root. -/
theorem salmonLowerH_eq_derivative_of_square {c : ℝ} {A w : ℂ}
    (hA : 0 < A.re) (hw : w ^ 2 = A ^ 2 - (c : ℂ) ^ 2) :
    salmonLowerH c A = salmonLowerDerivative c w := by
  have harg : w ^ 2 + (c : ℂ) ^ 2 = A ^ 2 := by rw [hw]; ring
  have hroot : Complex.sqrt (A ^ 2) = A := Complex.sq_cpow_two_inv hA
  unfold salmonLowerDerivative salmonLowerH
  rw [harg, hroot, hw]

private lemma lower_domain_re_pos {A : ℂ} (hA : 0 < A.re) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    A ∈ salmonLowerDomain c :=
  (salmonLowerDomain_iff hc0 hc1 A).mpr (Or.inl hA.ne')

private lemma lower_norm_le_off_axes {c : ℝ}
    (hhalf : ∀ w : ℂ, 0 < w.re → ‖salmonLowerDerivative c w‖ ≤ 1)
    {A : ℂ} (hA : 0 < A.re) (hIm : A.im ≠ 0) :
    ‖salmonLowerH c A‖ ≤ 1 := by
  let w := Complex.sqrt (A ^ 2 - (c : ℂ) ^ 2)
  have hbase : A ^ 2 - (c : ℂ) ^ 2 ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    right
    have h : (A ^ 2 - (c : ℂ) ^ 2).im = 2 * A.re * A.im := by
      rw [sub_eq_add_neg, ← Complex.ofReal_pow, ← Complex.ofReal_neg, lower_sq_add_im]
    rw [h]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hA.ne') hIm
  rw [salmonLowerH_eq_derivative_of_square (w := w) hA (lower_sqrt_sq _)]
  exact hhalf w (lower_sqrt_re_pos hbase)

private lemma lower_norm_le_of_translate {c : ℝ} {A v : ℂ}
    (hA : ContinuousAt (salmonLowerH c) A)
    (h : ∀ x : ℝ, 0 < x → ‖salmonLowerH c (A + (x : ℂ) * v)‖ ≤ 1) :
    ‖salmonLowerH c A‖ ≤ 1 := by
  have htrans : ContinuousAt (fun x : ℝ => A + (x : ℂ) * v) 0 := by fun_prop
  have hcomp : ContinuousAt (fun x : ℝ => ‖salmonLowerH c (A + (x : ℂ) * v)‖) 0 :=
    hA.norm.comp_of_eq htrans (by simp)
  have hlim : Tendsto (fun x : ℝ => ‖salmonLowerH c (A + (x : ℂ) * v)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖salmonLowerH c A‖) := by
    simpa only [ContinuousWithinAt, Complex.ofReal_zero, zero_mul, add_zero] using
      hcomp.continuousWithinAt (s := Ioi (0 : ℝ))
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
  exact h x hx

/-- The right half-plane bound on the original derivative transfers to the slit plane. -/
theorem salmonLowerH_norm_le_one {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hhalf : ∀ w : ℂ, 0 < w.re → ‖salmonLowerDerivative c w‖ ≤ 1)
    {A : ℂ} (hA : A ∈ salmonLowerDomain c) : ‖salmonLowerH c A‖ ≤ 1 := by
  have hcont (B : ℂ) (hB : B ∈ salmonLowerDomain c) : ContinuousAt (salmonLowerH c) B :=
    (salmonLowerH_differentiableAt hc0 hc1 hB).continuousAt
  have hpos (B : ℂ) (hB : 0 < B.re) : ‖salmonLowerH c B‖ ≤ 1 := by
    by_cases hIm : B.im = 0
    · apply lower_norm_le_of_translate (v := Complex.I) (hcont B (lower_domain_re_pos hB hc0 hc1))
      intro x hx
      apply lower_norm_le_off_axes hhalf
      · simpa [Complex.add_re, Complex.mul_re] using hB
      · simpa [Complex.add_im, Complex.mul_im, hIm] using hx.ne'
    · exact lower_norm_le_off_axes hhalf hB hIm
  rcases lt_trichotomy (0 : ℝ) A.re with hRe | hRe | hRe
  · exact hpos A hRe
  · apply lower_norm_le_of_translate (v := 1) (hcont A hA)
    intro x hx
    apply hpos
    simpa [Complex.add_re, ← hRe] using hx
  · have h := hpos (-A) (by simpa [Complex.neg_re] using hRe)
    simpa only [salmonLowerH_odd, norm_neg] using h

/-- The scaled argument of the lower-branch map stays in the transformed slit domain. -/
theorem salmonLowerMap_mem_domain {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {u : ℂ} (hu : u ∈ salmonUpperStrip) :
    (salmonLowerRadius c : ℂ) * Complex.sinh (2 * u) ∈ salmonLowerDomain c := by
  rw [salmonLowerDomain_iff hc0 hc1]
  have hl := lower_radius_pos hc0 hc1
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  by_cases hre : (Complex.sinh (2 * u)).re = 0
  · right
    have him := salmon_sinh_two_abs_im_lt_of_re_zero hu hre
    rw [abs_mul, abs_of_pos hl]
    simpa only [mul_one] using mul_lt_mul_of_pos_left him hl
  · exact Or.inl (mul_ne_zero hl.ne' hre)

/-- The lower-branch map is holomorphic on the full strip. -/
theorem salmonLowerMap_analyticOnNhd {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    AnalyticOnNhd ℂ (salmonLowerMap c) salmonUpperStrip := by
  have hopen : IsOpen salmonUpperStrip :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  refine DifferentiableOn.analyticOnNhd (fun u hu => ?_) hopen
  have hmul : DifferentiableAt ℂ (fun z : ℂ => 2 * z) u := differentiableAt_id.const_mul 2
  have hSinh : DifferentiableAt ℂ (fun z : ℂ => Complex.sinh (2 * z)) u :=
    Complex.differentiableAt_sinh.comp u hmul
  have harg : DifferentiableAt ℂ (fun z : ℂ =>
      (salmonLowerRadius c : ℂ) * Complex.sinh (2 * z)) u :=
    hSinh.const_mul (salmonLowerRadius c : ℂ)
  exact ((salmonLowerH_differentiableAt hc0 hc1 (salmonLowerMap_mem_domain hc0 hc1 hu)).comp u
    harg).differentiableWithinAt

/-- The lower-branch map takes the full strip into the closed unit disk. -/
theorem salmonLowerMap_norm_le_one {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hhalf : ∀ w : ℂ, 0 < w.re → ‖salmonLowerDerivative c w‖ ≤ 1)
    {u : ℂ} (hu : u ∈ salmonUpperStrip) : ‖salmonLowerMap c u‖ ≤ 1 :=
  salmonLowerH_norm_le_one hc0 hc1 hhalf (salmonLowerMap_mem_domain hc0 hc1 hu)

private lemma lower_two_mul_re (z : ℂ) : (2 * z).re = 2 * z.re := by
  rw [two_mul, Complex.add_re, two_mul]

/-- Each point of the open right half-plane has a preimage in the positive half-strip. -/
theorem salmon_sinh_two_exists_positive_half {w : ℂ} (hw : 0 < w.re) :
    ∃ u ∈ salmonUpperStrip, 0 < u.re ∧ Complex.sinh (2 * u) = w := by
  have harg : w ^ 2 + (1 : ℂ) ∈ Complex.slitPlane := by
    change w ^ 2 + ((1 : ℝ) : ℂ) ∈ Complex.slitPlane
    rw [Complex.mem_slitPlane_iff, lower_sq_add_re, lower_sq_add_im]
    by_cases hi : w.im = 0
    · exact Or.inl (by rw [hi]; nlinarith [sq_nonneg w.re])
    · exact Or.inr (mul_ne_zero (mul_ne_zero (by norm_num) hw.ne') hi)
  let s := Complex.sqrt (w ^ 2 + (1 : ℂ))
  let p := w + s
  have hs : s ^ 2 = w ^ 2 + (1 : ℂ) := lower_sqrt_sq _
  have hsre : 0 < s.re := lower_sqrt_re_pos harg
  have hpre : 0 < p.re := by
    change 0 < w.re + s.re
    linarith
  have hpne : p ≠ 0 := by intro h; simp [h] at hpre
  have hprod : p * (s - w) = 1 := by
    calc
      _ = s ^ 2 - w ^ 2 := by dsimp [p]; ring
      _ = _ := by rw [hs]; ring
  have hpinv : p⁻¹ = s - w := by
    have h := congrArg (fun x : ℂ => p⁻¹ * x) hprod
    simpa only [← mul_assoc, inv_mul_cancel₀ hpne, one_mul, mul_one] using h.symm
  have hdiff : p - p⁻¹ = 2 * w := by rw [hpinv]; dsimp [p]; ring
  have hnorm_pos : 0 < Complex.normSq p := Complex.normSq_pos.mpr hpne
  have hdiff_re := congrArg Complex.re hdiff
  rw [Complex.sub_re, Complex.inv_re, lower_two_mul_re] at hdiff_re
  have hnormSq : 1 < Complex.normSq p := by
    by_contra! hle
    have hdiv : p.re ≤ p.re / Complex.normSq p :=
      (le_div_iff₀ hnorm_pos).mpr (by nlinarith)
    linarith
  have hnorm : 1 < ‖p‖ := Complex.one_lt_normSq_iff.mp hnormSq
  let u := Complex.log p / 2
  have hu_re : 0 < u.re := by
    rw [show u.re = Real.log ‖p‖ / 2 by simp [u, Complex.div_ofNat_re, Complex.log_re]]
    exact div_pos (Real.log_pos hnorm) (by norm_num)
  have hu_im : u ∈ salmonUpperStrip := by
    have ha : |p.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpre)
    change |u.im| < Real.pi / 4
    rw [show u.im = p.arg / 2 by simp [u, Complex.div_ofNat_im, Complex.log_im],
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hu : 2 * u = Complex.log p := by dsimp [u]; ring
  refine ⟨u, hu_im, hu_re, ?_⟩
  rw [hu, Complex.sinh, Complex.exp_neg, Complex.exp_log hpne, hdiff]
  ring

/-- The positive half-strip derivative bound implies the lower map bound. -/
theorem salmonLowerMap_norm_le_of_positive_half {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hhalf : ∀ u ∈ salmonUpperStrip, 0 < u.re →
      ‖salmonLowerDerivative c (Complex.sinh (2 * u))‖ ≤ 1)
    {u : ℂ} (hu : u ∈ salmonUpperStrip) : ‖salmonLowerMap c u‖ ≤ 1 := by
  apply salmonLowerMap_norm_le_one hc0 hc1 _ hu
  intro w hw
  obtain ⟨s, hs, hspos, hsw⟩ := salmon_sinh_two_exists_positive_half hw
  exact hsw ▸ hhalf s hs hspos

/-- The transformed integral is real on real arguments. -/
theorem salmonLowerH_ofReal (c A : ℝ) :
    salmonLowerH c (A : ℂ) = (↑((2 * A / Real.pi) *
      ∫ t : ℝ in Ioi 1, salmonLowerDensity c t / (t ^ 2 - c ^ 2 + A ^ 2)) : ℂ) := by
  have hI : salmonLowerIntegral c ((A : ℂ) ^ 2 - (c : ℂ) ^ 2) =
      (↑(∫ t : ℝ in Ioi 1, salmonLowerDensity c t / (t ^ 2 - c ^ 2 + A ^ 2)) : ℂ) := by
    unfold salmonLowerIntegral
    simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_div]
    rw [integral_complex_ofReal]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with t
    congr 1
    ring
  unfold salmonLowerH
  rw [hI]
  push_cast
  ring

private lemma lower_map_argument_real {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (σ : ℝ) :
    (salmonLowerRadius c : ℂ) * Complex.sinh (2 * (salmonLowerReparam c σ : ℂ)) =
      (Real.sqrt (Real.sinh (2 * σ) ^ 2 + c ^ 2) : ℂ) := by
  rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_mul, ← Complex.ofReal_sinh, ← Complex.ofReal_mul]
  congr 1
  have hu : 2 * salmonLowerReparam c σ =
      Real.arsinh (Real.sqrt (Real.sinh (2 * σ) ^ 2 + c ^ 2) / salmonLowerRadius c) := by
    unfold salmonLowerReparam
    ring
  rw [hu, Real.sinh_arsinh, mul_div_cancel₀ _ (lower_radius_pos hc0 hc1).ne']

private lemma lower_real_H_eq_derivative {c : ℝ} (hc0 : 0 < c) (σ : ℝ) :
    salmonLowerH c (Real.sqrt (Real.sinh (2 * σ) ^ 2 + c ^ 2) : ℂ) =
      salmonLowerDerivative c (Complex.sinh (2 * (σ : ℂ))) := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc0
  have hsum : 0 < Real.sinh (2 * σ) ^ 2 + c ^ 2 := by positivity
  apply salmonLowerH_eq_derivative_of_square
  · simpa only [Complex.ofReal_re] using Real.sqrt_pos.mpr hsum
  · rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_mul, ← Complex.ofReal_sinh, ← Complex.ofReal_pow,
      ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Real.sq_sqrt hsum.le]
    congr 1
    ring

/-- On the reparametrized real axis, the strip map agrees with the original derivative. -/
theorem salmonLowerMap_reparam_eq_derivative {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (σ : ℝ) :
    salmonLowerMap c (salmonLowerReparam c σ : ℂ) =
      salmonLowerDerivative c (Complex.sinh (2 * (σ : ℂ))) := by
  unfold salmonLowerMap
  rw [lower_map_argument_real hc0 hc1 σ, lower_real_H_eq_derivative hc0 σ]

/-- In particular, the reparametrized values lie on the real axis. -/
theorem salmonLowerMap_reparam_im_zero {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (σ : ℝ) :
    (salmonLowerMap c (salmonLowerReparam c σ : ℂ)).im = 0 := by
  unfold salmonLowerMap
  rw [lower_map_argument_real hc0 hc1 σ, salmonLowerH_ofReal]
  exact Complex.ofReal_im _

/-- At zero, the continued formula agrees with the right derivative of the potential. -/
theorem salmonLowerMap_zero_eq_right_derivative {c s : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {W : ℝ → ℝ}
    (hzero : HasDerivWithinAt W s (Ici 0) 0)
    (hpos : ∀ (σ : ℝ), 0 < σ → HasDerivAt W
      (salmonLowerDerivative c (Complex.sinh (2 * (σ : ℂ)))).re σ) :
    salmonLowerMap c (salmonLowerReparam c 0 : ℂ) = (s : ℂ) := by
  let A (x : ℝ) : ℂ := (Real.sqrt (Real.sinh (2 * x) ^ 2 + c ^ 2) : ℂ)
  let f (x : ℝ) := (salmonLowerH c (A x)).re
  have hA0 : A 0 = (c : ℂ) := by simp [A, Real.sqrt_sq hc0.le]
  have hA : Continuous A := by unfold A; fun_prop
  have hc : (c : ℂ) ∈ salmonLowerDomain c := lower_domain_re_pos (by simpa using hc0) hc0 hc1
  have hH := (salmonLowerH_differentiableAt hc0 hc1 hc).continuousAt
  have hf : ContinuousAt f 0 :=
    Complex.continuous_re.continuousAt.comp' (hH.comp_of_eq hA.continuousAt hA0)
  have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
    hf.continuousWithinAt
  have hself : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have heq : f =ᶠ[𝓝[>] (0 : ℝ)] fun x => deriv W x :=
    hself.mono fun x hx => by
      change (salmonLowerH c (A x)).re = deriv W x
      rw [lower_real_H_eq_derivative hc0 x, (hpos x hx).deriv]
  have hW_diff : DifferentiableOn ℝ W (Ioi 0) := fun x hx =>
    (hpos x hx).differentiableAt.differentiableWithinAt
  have hW_cont : ContinuousWithinAt W (Ioi 0) 0 :=
    hzero.continuousWithinAt.mono Ioi_subset_Ici_self
  have hnew := hasDerivWithinAt_Ici_of_tendsto_deriv hW_diff hW_cont self_mem_nhdsWithin
    (hlim.congr' heq)
  have hre : f 0 = s := (hnew.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hzero.derivWithin (uniqueDiffWithinAt_Ici 0))
  unfold salmonLowerMap
  rw [lower_map_argument_real hc0 hc1 0]
  apply Complex.ext
  · exact hre
  · change (salmonLowerH c (A 0)).im = _
    rw [hA0, salmonLowerH_ofReal]
    simp

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in [``salmonLowerDomain_iff, ``salmonLowerH_eq_printed_integral,
      ``salmonLowerH_analyticOnNhd, ``salmonLowerH_odd, ``salmonLowerH_eq_derivative_of_square,
      ``salmonLowerH_norm_le_one, ``salmon_sinh_two_exists_positive_half,
      ``salmonLowerMap_analyticOnNhd, ``salmonLowerMap_norm_le_of_positive_half,
      ``salmonLowerDerivative_eq_printed_integral, ``salmonLowerMap_reparam_eq_derivative,
      ``salmonLowerMap_reparam_im_zero,
      ``salmonLowerMap_zero_eq_right_derivative] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
