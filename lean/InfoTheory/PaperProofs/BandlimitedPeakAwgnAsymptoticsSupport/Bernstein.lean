import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.Sampling

/-! # Functions of exponential type: growth off the axis, Lipschitz bounds, closure properties -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open MeasureTheory Filter Set Metric
open scoped Topology

/-- One half-plane of the Phragmén--Lindelöf bound. -/
lemma norm_le_upper {G : ℂ → ℂ} (hG : Differentiable ℂ G) {τ C B : ℝ}
    (hC : ∀ z : ℂ, ‖G z‖ ≤ C * Real.exp (τ * |z.im|)) (hB : ∀ x : ℝ, ‖G x‖ ≤ B) {z : ℂ}
    (hz : 0 ≤ z.im) : ‖G z‖ ≤ B * Real.exp (τ * z.im) := by
  set f : ℂ → ℂ := fun w => Complex.exp (-(τ : ℂ) * w) * G (Complex.I * w) with hf
  have hfd : Differentiable ℂ f :=
    ((differentiable_id.const_mul _).cexp).mul (hG.comp (differentiable_id.const_mul _))
  have hnorm : ∀ w : ℂ, ‖f w‖ = Real.exp (-τ * w.re) * ‖G (Complex.I * w)‖ := fun w => by
    rw [hf]; simp only [norm_mul, Complex.norm_exp]; congr 2; simp
  have hbd : ∀ w : ℂ, 0 ≤ w.re → ‖f w‖ ≤ C := fun w hw => by
    rw [hnorm]
    have h1 := hC (Complex.I * w)
    have h2 : (Complex.I * w).im = w.re := by simp
    rw [h2, abs_of_nonneg hw] at h1
    calc _ ≤ Real.exp (-τ * w.re) * (C * Real.exp (τ * w.re)) := by gcongr
      _ = C * (Real.exp (-τ * w.re) * Real.exp (τ * w.re)) := by ring
      _ = C := by rw [← Real.exp_add]; simp
  have key : ∀ w : ℂ, 0 ≤ w.re → ‖f w‖ ≤ B := fun w hw => by
    refine PhragmenLindelof.right_half_plane_of_bounded_on_real hfd.diffContOnCl
      ⟨1, by norm_num, 0, ?_⟩ ?_ (fun x => ?_) hw
    · refine Asymptotics.IsBigO.of_bound C ?_
      refine eventually_inf_principal.2 (Eventually.of_forall fun w (hw : 0 < w.re) => ?_)
      simpa using hbd w hw.le
    · exact isBoundedUnder_of_eventually_le (a := C) ((eventually_ge_atTop 0).mono fun x hx =>
        hbd x (by simpa using hx))
    · rw [hnorm]
      have h3 : Complex.I * (x * Complex.I) = ((-x : ℝ) : ℂ) := by
        push_cast; linear_combination (x : ℂ) * Complex.I_sq
      rw [h3]; simpa using hB (-x)
  have h4 := key (-Complex.I * z) (by simpa using hz)
  rw [hnorm] at h4
  have h5 : Complex.I * (-Complex.I * z) = z := by linear_combination -z * Complex.I_sq
  have h6 : (-Complex.I * z).re = z.im := by simp
  rw [h5, h6] at h4
  calc ‖G z‖ = Real.exp (τ * z.im) * (Real.exp (-τ * z.im) * ‖G z‖) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (τ * z.im) * B := by gcongr
    _ = _ := mul_comm _ _

/-- A function of exponential type `τ`, bounded by `B` on the axis, is at most `B e^{τ|Im z|}`. -/
lemma norm_le_of_real_bound {G : ℂ → ℂ} (hG : Differentiable ℂ G) {τ C B : ℝ}
    (hC : ∀ z : ℂ, ‖G z‖ ≤ C * Real.exp (τ * |z.im|)) (hB : ∀ x : ℝ, ‖G x‖ ≤ B) (z : ℂ) :
    ‖G z‖ ≤ B * Real.exp (τ * |z.im|) := by
  rcases le_total 0 z.im with h | h
  · rw [abs_of_nonneg h]; exact norm_le_upper hG hC hB h
  · have h1 := norm_le_upper (G := fun w => G (-w)) (hG.comp differentiable_neg)
      (fun w => by simpa using hC (-w)) (fun x => by simpa using hB (-x)) (z := -z)
      (by simpa using h)
    rw [abs_of_nonpos h]; simpa using h1

namespace IsBernstein

variable {τ τ' : ℝ} {g g' : ℝ → ℝ}

/-- A Bernstein function bounded by one on the line is Lipschitz with constant `e^τ`. -/
lemma lipschitz (hg : IsBernstein τ g) (hτ : 0 ≤ τ) (hb : ∀ t, |g t| ≤ 1) (s t : ℝ) :
    |g s - g t| ≤ Real.exp τ * |s - t| := by
  obtain ⟨G, hG, hGg, C, hC⟩ := hg
  have hB := norm_le_of_real_bound hG hC (B := 1) fun x => by
    rw [hGg, Complex.norm_real]; exact hb x
  have hd : ∀ x : ℝ, HasDerivAt g (deriv G x).re x := fun x => by
    have h1 := (hG (x : ℂ)).hasDerivAt.real_of_complex
    have h2 : (fun y : ℝ => (G y).re) = g := funext fun y => by rw [hGg, Complex.ofReal_re]
    rwa [h2] at h1
  have hbound : ∀ x : ℝ, ‖(deriv G x).re‖ ≤ Real.exp τ := fun x => by
    refine (Complex.abs_re_le_norm _).trans ?_
    have h3 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := (x : ℂ)) (C := Real.exp τ)
      one_pos hG.diffContOnCl fun z hz => ?_
    · simpa using h3
    · refine (hB z).trans ?_
      rw [one_mul]
      refine Real.exp_le_exp.2 (mul_le_of_le_one_right hτ ?_)
      have h4 : z.im = (z - x).im := by simp
      rw [h4]
      exact (Complex.abs_im_le_norm _).trans (by rw [← dist_eq_norm]; exact (mem_sphere.1 hz).le)
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => hbound x) (mem_univ t) (mem_univ s)

lemma continuous (hg : IsBernstein τ g) : Continuous g := by
  obtain ⟨G, hG, hGg, -⟩ := hg
  have h : g = fun x : ℝ => (G x).re := funext fun x => by rw [hGg, Complex.ofReal_re]
  rw [h]; exact Complex.continuous_re.comp (hG.continuous.comp Complex.continuous_ofReal)

lemma mono (hg : IsBernstein τ g) (h : τ ≤ τ') : IsBernstein τ' g := by
  obtain ⟨G, hG, hGg, C, hC⟩ := hg
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  exact ⟨G, hG, hGg, C, fun z => (hC z).trans (by gcongr)⟩

lemma const (c : ℝ) : IsBernstein 0 fun _ => c :=
  ⟨fun _ => c, differentiable_const _, fun _ => rfl, |c|, fun z => by simp⟩

lemma add (hg : IsBernstein τ g) (hg' : IsBernstein τ g') :
    IsBernstein τ fun t => g t + g' t := by
  obtain ⟨G, hG, hGg, C, hC⟩ := hg
  obtain ⟨G', hG', hGg', C', hC'⟩ := hg'
  refine ⟨fun z => G z + G' z, hG.add hG', fun x => by simp [hGg, hGg'], C + C',
    fun z => (norm_add_le _ _).trans ?_⟩
  rw [add_mul]; exact add_le_add (hC z) (hC' z)

lemma mul (hg : IsBernstein τ g) (hg' : IsBernstein τ' g') :
    IsBernstein (τ + τ') fun t => g t * g' t := by
  obtain ⟨G, hG, hGg, C, hC⟩ := hg
  obtain ⟨G', hG', hGg', C', hC'⟩ := hg'
  refine ⟨fun z => G z * G' z, hG.mul hG', fun x => by simp [hGg, hGg'], C * C',
    fun z => ?_⟩
  rw [norm_mul, add_mul, Real.exp_add]
  calc _ ≤ (C * Real.exp (τ * |z.im|)) * (C' * Real.exp (τ' * |z.im|)) :=
        mul_le_mul (hC z) (hC' z) (norm_nonneg _) ((norm_nonneg _).trans (hC z))
    _ = _ := by ring

lemma const_mul (hg : IsBernstein τ g) (c : ℝ) : IsBernstein τ fun t => c * g t := by
  simpa using (const c).mul hg

/-- Affine change of variable. -/
lemma comp_affine (hg : IsBernstein τ g) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    IsBernstein (a * τ) fun t => g (a * t + b) := by
  obtain ⟨G, hG, hGg, C, hC⟩ := hg
  refine ⟨fun z => G (a * z + b), hG.comp ((differentiable_id.const_mul _).add_const _),
    fun x => by rw [← hGg]; push_cast; rfl, C, fun z => (hC _).trans (le_of_eq ?_)⟩
  have : ((a : ℂ) * z + b).im = a * z.im := by simp
  rw [this, abs_mul, abs_of_nonneg ha]; congr 2; ring

end IsBernstein

/-- Paley--Wiener functions extend to entire functions of exponential type `π`. -/
lemma IsPaleyWiener.isBernstein {x : ℝ → ℝ} (hx : IsPaleyWiener x) : IsBernstein Real.pi x := by
  obtain ⟨φ, h2, h0, hrep⟩ := hx
  have hφ : Integrable φ := integrable_of_band h2 h0
  set K : ℂ → ℝ → ℂ := fun z ξ => φ ξ * Complex.exp (2 * Real.pi * Complex.I * ξ * z) with hK
  have hexpn : ∀ (z : ℂ) (ξ : ℝ), ξ ∈ Icc (-(1 / 2) : ℝ) (1 / 2) →
      ‖Complex.exp (2 * Real.pi * Complex.I * ξ * z)‖ ≤ Real.exp (Real.pi * |z.im|) :=
    fun z ξ hξ => by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ?_
      have h1 : (2 * Real.pi * Complex.I * ξ * z : ℂ).re = Real.pi * (-(2 * ξ) * z.im) := by
        simp; ring
      rw [h1]
      refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) Real.pi_pos.le
      rw [abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2]
  have hKb : ∀ z ξ, ‖K z ξ‖ ≤ ‖φ ξ‖ * Real.exp (Real.pi * |z.im|) := fun z ξ => by
    by_cases hξ : ξ ∈ Icc (-(1 / 2) : ℝ) (1 / 2)
    · rw [hK]; simp only [norm_mul]; gcongr; exact hexpn z ξ hξ
    · rw [hK]; simp [h0 ξ hξ]
  have hKm : ∀ z, AEStronglyMeasurable (K z) volume := fun z =>
    hφ.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
  have hKi : ∀ z, Integrable (K z) := fun z =>
    (hφ.norm.mul_const _).mono' (hKm z) (Eventually.of_forall (hKb z))
  refine ⟨fun z => ∫ ξ, K z ξ, fun z₀ => ?_, fun t => (hrep t).symm, ∫ ξ, ‖φ ξ‖, fun z => ?_⟩
  · set K' : ℂ → ℝ → ℂ := fun z ξ => K z ξ * (2 * Real.pi * Complex.I * ξ) with hK'
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := K) (F' := K')
      (x₀ := z₀) (bound := fun ξ => ‖φ ξ‖ * Real.exp (Real.pi * (|z₀.im| + 1)) * Real.pi)
      (ball_mem_nhds z₀ one_pos) (Eventually.of_forall hKm) (hKi z₀)
      ((hKm z₀).mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
      ((hφ.norm.mul_const _).mul_const _) ?_
    · exact h.2.differentiableAt
    · refine Eventually.of_forall fun ξ z hz => ?_
      by_cases hξ : ξ ∈ Icc (-(1 / 2) : ℝ) (1 / 2)
      · have h3 : |z.im| ≤ |z₀.im| + 1 := by
          have h4 : |z.im - z₀.im| ≤ 1 := by
            rw [← Complex.sub_im]
            exact (Complex.abs_im_le_norm _).trans (by rw [← dist_eq_norm]; exact (mem_ball.1 hz).le)
          have h5 := abs_sub_abs_le_abs_sub z.im z₀.im
          linarith
        have h6 : ‖(2 * Real.pi * Complex.I * ξ : ℂ)‖ ≤ Real.pi := by
          simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one,
            abs_of_pos Real.pi_pos, Complex.norm_ofNat]
          have h7 : |ξ| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hξ.1], hξ.2⟩
          nlinarith [Real.pi_pos]
        rw [hK', norm_mul]
        refine mul_le_mul ((hKb z ξ).trans ?_) h6 (norm_nonneg _) (by positivity)
        have := Real.pi_pos
        gcongr
      · rw [hK', hK]; simp [h0 ξ hξ]
    · refine Eventually.of_forall fun ξ z _ => ?_
      have h8 : HasDerivAt (fun w : ℂ => 2 * Real.pi * Complex.I * ξ * w)
          (2 * Real.pi * Complex.I * ξ) z := by
        simpa using (hasDerivAt_id z).const_mul (2 * Real.pi * Complex.I * ξ : ℂ)
      have h9 := h8.cexp.const_mul (φ ξ)
      rw [hK', hK]
      convert h9 using 1
      ring
  · refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_mul_const]
    exact integral_mono (hKi z).norm (hφ.norm.mul_const _) (hKb z)

/-- Uniform Lipschitz bound for peak-limited bandlimited signals. -/
lemma IsPaleyWiener.lipschitz {x : ℝ → ℝ} (hx : IsPaleyWiener x) (hb : ∀ t, |x t| ≤ 1) (s t : ℝ) :
    |x s - x t| ≤ Real.exp Real.pi * |s - t| :=
  hx.isBernstein.lipschitz Real.pi_pos.le hb s t

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
