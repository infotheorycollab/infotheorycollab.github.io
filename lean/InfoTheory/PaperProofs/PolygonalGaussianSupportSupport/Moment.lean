import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.EdgeFrame

/-!
# The moment transform, the posterior mean and its Gaussian average

`Lap ν g z = ∫ g x · exp(z · x) dν(x)` is entire as soon as `g` has all exponential moments under
`ν`.  The moment transform `M`, its derivatives, and the averaged posterior mean `G` are all of
this form.
-/

open Filter Topology Metric Set Complex MeasureTheory

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

/-- Two-variable Laplace transform. -/
noncomputable def Lap (ν : Measure (ℝ × ℝ)) (g : ℝ × ℝ → ℂ) (z : ℂ × ℂ) : ℂ :=
  ∫ x, g x * cexp (z.1 * x.1 + z.2 * x.2) ∂ν

/-- All exponential moments. -/
def LapOK (ν : Measure (ℝ × ℝ)) (g : ℝ × ℝ → ℂ) : Prop :=
  AEStronglyMeasurable g ν ∧
    ∀ R : ℝ, Integrable (fun x : ℝ × ℝ => ‖g x‖ * Real.exp (R * (|x.1| + |x.2|))) ν

variable {ν : Measure (ℝ × ℝ)} {g : ℝ × ℝ → ℂ}

lemma norm_lapExp (z : ℂ × ℂ) (x : ℝ × ℝ) :
    ‖cexp (z.1 * x.1 + z.2 * x.2)‖ = Real.exp (z.1.re * x.1 + z.2.re * x.2) := by
  rw [Complex.norm_exp]; simp

lemma lapExp_le {z : ℂ × ℂ} {R : ℝ} (h : ‖z‖ ≤ R) (x : ℝ × ℝ) :
    ‖cexp (z.1 * x.1 + z.2 * x.2)‖ ≤ Real.exp (R * (|x.1| + |x.2|)) := by
  rw [norm_lapExp]
  refine Real.exp_le_exp.mpr ?_
  have h1 : |z.1.re| ≤ R := (abs_re_le_norm _).trans ((norm_fst_le z).trans h)
  have h2 : |z.2.re| ≤ R := (abs_re_le_norm _).trans ((norm_snd_le z).trans h)
  have h3 : z.1.re * x.1 ≤ R * |x.1| := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
  have h4 : z.2.re * x.2 ≤ R * |x.2| := (le_abs_self _).trans (by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
  linarith

lemma continuous_lapExp (z : ℂ × ℂ) :
    Continuous fun x : ℝ × ℝ => cexp (z.1 * x.1 + z.2 * x.2) := by fun_prop

lemma LapOK.integrable (h : LapOK ν g) (z : ℂ × ℂ) :
    Integrable (fun x => g x * cexp (z.1 * x.1 + z.2 * x.2)) ν := by
  refine (h.2 ‖z‖).mono' (h.1.mul (continuous_lapExp z).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (lapExp_le le_rfl x) (norm_nonneg _)

lemma LapOK.fst (h : LapOK ν g) : LapOK ν (fun x => (x.1 : ℂ) * g x) := by
  have hm : AEStronglyMeasurable (fun x : ℝ × ℝ => (x.1 : ℂ) * g x) ν :=
    (by fun_prop : Continuous fun x : ℝ × ℝ => (x.1 : ℂ)).aestronglyMeasurable.mul h.1
  refine ⟨hm, fun R => (h.2 (R + 1)).mono' (hm.norm.mul
    (by fun_prop : Continuous fun x : ℝ × ℝ =>
      Real.exp (R * (|x.1| + |x.2|))).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)⟩
  have h1 : |x.1| ≤ Real.exp (|x.1| + |x.2|) := by
    have := Real.add_one_le_exp (|x.1| + |x.2|)
    linarith [abs_nonneg x.2]
  rw [Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_real, Real.norm_eq_abs, add_mul,
    one_mul, Real.exp_add]
  have := mul_le_mul_of_nonneg_left h1
    (by positivity : 0 ≤ ‖g x‖ * Real.exp (R * (|x.1| + |x.2|)))
  linarith

lemma LapOK.snd (h : LapOK ν g) : LapOK ν (fun x => (x.2 : ℂ) * g x) := by
  have hm : AEStronglyMeasurable (fun x : ℝ × ℝ => (x.2 : ℂ) * g x) ν :=
    (by fun_prop : Continuous fun x : ℝ × ℝ => (x.2 : ℂ)).aestronglyMeasurable.mul h.1
  refine ⟨hm, fun R => (h.2 (R + 1)).mono' (hm.norm.mul
    (by fun_prop : Continuous fun x : ℝ × ℝ =>
      Real.exp (R * (|x.1| + |x.2|))).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)⟩
  have h1 : |x.2| ≤ Real.exp (|x.1| + |x.2|) := by
    have := Real.add_one_le_exp (|x.1| + |x.2|)
    linarith [abs_nonneg x.1]
  rw [Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_real, Real.norm_eq_abs, add_mul,
    one_mul, Real.exp_add]
  have := mul_le_mul_of_nonneg_left h1
    (by positivity : 0 ≤ ‖g x‖ * Real.exp (R * (|x.1| + |x.2|)))
  linarith

/-- The row vector `(a, b)` as a continuous linear form on `ℂ²`. -/
noncomputable def row (a b : ℂ) : ℂ × ℂ →L[ℂ] ℂ :=
  a • ContinuousLinearMap.fst ℂ ℂ ℂ + b • ContinuousLinearMap.snd ℂ ℂ ℂ

@[simp] lemma row_apply (a b : ℂ) (v : ℂ × ℂ) : row a b v = a * v.1 + b * v.2 := by simp [row]

lemma norm_row_le (a b : ℂ) : ‖row a b‖ ≤ ‖a‖ + ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [row_apply]
  have h1 := norm_fst_le v
  have h2 := norm_snd_le v
  calc ‖a * v.1 + b * v.2‖ ≤ ‖a‖ * ‖v.1‖ + ‖b‖ * ‖v.2‖ := by
        simpa [norm_mul] using norm_add_le (a * v.1) (b * v.2)
    _ ≤ ‖a‖ * ‖v‖ + ‖b‖ * ‖v‖ := by gcongr
    _ = _ := by ring

lemma row_add (a b a' b' : ℂ) : row a b + row a' b' = row (a + a') (b + b') := by
  simp only [row]; module

lemma row_smul (c a b : ℂ) : c • row a b = row (c * a) (c * b) := by
  simp only [row]; module

lemma continuous_row : Continuous fun p : ℂ × ℂ => row p.1 p.2 := by unfold row; fun_prop

/-- Pointwise derivative of the integrand. -/
noncomputable def lapD (g : ℝ × ℝ → ℂ) (z : ℂ × ℂ) (x : ℝ × ℝ) : ℂ × ℂ →L[ℂ] ℂ :=
  row ((x.1 : ℂ) * g x * cexp (z.1 * x.1 + z.2 * x.2))
    ((x.2 : ℂ) * g x * cexp (z.1 * x.1 + z.2 * x.2))

lemma lapD_deriv (g : ℝ × ℝ → ℂ) (w : ℂ × ℂ) (x : ℝ × ℝ) :
    HasFDerivAt (fun z : ℂ × ℂ => g x * cexp (z.1 * x.1 + z.2 * x.2)) (lapD g w x) w := by
  have h3 : HasFDerivAt (fun w : ℂ × ℂ => w.1 * (x.1 : ℂ) + w.2 * (x.2 : ℂ))
      (row x.1 x.2) w := by
    have a1 := (hasFDerivAt_fst (𝕜 := ℂ) (p := w)).mul_const (x.1 : ℂ)
    have a2 := (hasFDerivAt_snd (𝕜 := ℂ) (p := w)).mul_const (x.2 : ℂ)
    exact a1.add a2
  have h4 := (h3.cexp).const_mul (g x)
  refine h4.congr_fderiv ?_
  rw [row_smul, row_smul]
  unfold lapD
  congr 1 <;> ring

lemma lapD_bound {g : ℝ × ℝ → ℂ} {w : ℂ × ℂ} {R : ℝ} (hw : ‖w‖ ≤ R) (x : ℝ × ℝ) :
    ‖lapD g w x‖ ≤ ‖(x.1 : ℂ) * g x‖ * Real.exp (R * (|x.1| + |x.2|)) +
      ‖(x.2 : ℂ) * g x‖ * Real.exp (R * (|x.1| + |x.2|)) := by
  refine (norm_row_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (lapExp_le hw x) (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (lapExp_le hw x) (norm_nonneg _)

lemma lapD_integral (h : LapOK ν g) (z : ℂ × ℂ) : ∫ x, lapD g z x ∂ν =
    row (Lap ν (fun x => (x.1 : ℂ) * g x) z) (Lap ν (fun x => (x.2 : ℂ) * g x) z) := by
  unfold lapD row
  rw [integral_add ((h.fst.integrable z).smul_const _) ((h.snd.integrable z).smul_const _),
    integral_smul_const, integral_smul_const]
  rfl

/-- The Laplace transform is entire, with the expected partial derivatives. -/
theorem lap_hasFDerivAt (h : LapOK ν g) (z : ℂ × ℂ) :
    HasFDerivAt (Lap ν g)
      (row (Lap ν (fun x => (x.1 : ℂ) * g x) z) (Lap ν (fun x => (x.2 : ℂ) * g x) z)) z := by
  rw [← lapD_integral h z]
  have hm : AEStronglyMeasurable (lapD g z) ν := by
    have h1 := (h.fst.integrable z).smul_const (ContinuousLinearMap.fst ℂ ℂ ℂ)
    have h2 := (h.snd.integrable z).smul_const (ContinuousLinearMap.snd ℂ ℂ ℂ)
    exact (h1.add h2).1
  have hb : Integrable (fun x : ℝ × ℝ =>
      ‖(x.1 : ℂ) * g x‖ * Real.exp ((‖z‖ + 1) * (|x.1| + |x.2|)) +
      ‖(x.2 : ℂ) * g x‖ * Real.exp ((‖z‖ + 1) * (|x.1| + |x.2|))) ν :=
    (h.fst.2 (‖z‖ + 1)).add (h.snd.2 (‖z‖ + 1))
  have hb' : ∀ᵐ x ∂ν, ∀ w ∈ ball z 1, ‖lapD g w x‖ ≤
      ‖(x.1 : ℂ) * g x‖ * Real.exp ((‖z‖ + 1) * (|x.1| + |x.2|)) +
      ‖(x.2 : ℂ) * g x‖ * Real.exp ((‖z‖ + 1) * (|x.1| + |x.2|)) :=
    Eventually.of_forall fun x w hw => lapD_bound (by
      have := norm_le_norm_add_norm_sub' w z
      rw [mem_ball, dist_eq_norm] at hw; linarith) x
  have hd : ∀ᵐ x ∂ν, ∀ w ∈ ball z 1,
      HasFDerivAt (fun z : ℂ × ℂ => g x * cexp (z.1 * x.1 + z.2 * x.2)) (lapD g w x) w :=
    Eventually.of_forall fun x w _ => lapD_deriv g w x
  have hM : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable
      (fun x : ℝ × ℝ => g x * cexp (w.1 * x.1 + w.2 * x.2)) ν :=
    Eventually.of_forall fun w => (h.integrable w).1
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ) (μ := ν)
    (F := fun (z : ℂ × ℂ) (x : ℝ × ℝ) => g x * cexp (z.1 * x.1 + z.2 * x.2))
    (ball_mem_nhds z one_pos) hM (h.integrable z) hm hb' hb hd

lemma lap_differentiable (h : LapOK ν g) : Differentiable ℂ (Lap ν g) :=
  fun z => (lap_hasFDerivAt h z).differentiableAt

lemma lap_continuous (h : LapOK ν g) : Continuous (Lap ν g) := (lap_differentiable h).continuous

/-- A bounded measurable function against a compactly supported finite measure. -/
lemma lapOK_of_bounded [IsFiniteMeasure ν] {r C : ℝ} (hν : ∀ᵐ x ∂ν, |x.1| + |x.2| ≤ r)
    (hg : AEStronglyMeasurable g ν) (hC : ∀ᵐ x ∂ν, ‖g x‖ ≤ C) : LapOK ν g := by
  refine ⟨hg, fun R => ?_⟩
  refine Integrable.of_bound (hg.norm.mul (by fun_prop : Continuous fun x : ℝ × ℝ =>
      Real.exp (R * (|x.1| + |x.2|))).aestronglyMeasurable) (C * Real.exp (|R| * r)) ?_
  filter_upwards [hν, hC] with x h1 h2
  rw [Real.norm_of_nonneg (by positivity)]
  have h3 : 0 ≤ |x.1| + |x.2| := by positivity
  refine mul_le_mul h2 (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) ((norm_nonneg _).trans h2)
  calc R * (|x.1| + |x.2|) ≤ |R| * (|x.1| + |x.2|) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) h3
    _ ≤ |R| * r := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-! ### The moment transform of a compactly supported law -/

/-- Gaussian weight `e^{-|x|²/2}`. -/
noncomputable def gw (x : ℝ × ℝ) : ℝ := Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / 2)

lemma gw_pos (x : ℝ × ℝ) : 0 < gw x := Real.exp_pos _
lemma gw_le_one (x : ℝ × ℝ) : gw x ≤ 1 := by
  unfold gw; rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg x.1, sq_nonneg x.2]
lemma continuous_gw : Continuous gw := by unfold gw; fun_prop

/-- The law is carried by a bounded set. -/
def Bdd (μ : Measure (ℝ × ℝ)) (r : ℝ) : Prop := ∀ᵐ x ∂μ, |x.1| + |x.2| ≤ r

/-- Weighted moment transform `∫ g(x) e^{z·x - |x|²/2} dμ(x)`. -/
noncomputable def Mg (μ : Measure (ℝ × ℝ)) (g : ℝ × ℝ → ℂ) : ℂ × ℂ → ℂ :=
  Lap μ (fun x => g x * gw x)

/-- The moment transform `M` of (eq:M). -/
noncomputable def MM (μ : Measure (ℝ × ℝ)) : ℂ × ℂ → ℂ := Mg μ fun _ => 1

/-- The posterior mean `m = ∇M / M`, continued to `ℂ²`. -/
noncomputable def mm (μ : Measure (ℝ × ℝ)) (z : ℂ × ℂ) : ℂ × ℂ :=
  (Mg μ (fun x => x.1) z / MM μ z, Mg μ (fun x => x.2) z / MM μ z)

/-- Real points of `ℂ²`. -/
def rc (y : ℝ × ℝ) : ℂ × ℂ := (y.1, y.2)

lemma continuous_rc : Continuous rc := by unfold rc; fun_prop

variable {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {r : ℝ}

lemma mg_ok (hμ : Bdd μ r) {g : ℝ × ℝ → ℂ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖g x‖ ≤ C) : LapOK μ (fun x => g x * gw x) := by
  refine lapOK_of_bounded (r := r) (C := C) hμ
    (hg.mul (Complex.continuous_ofReal.comp continuous_gw)).aestronglyMeasurable ?_
  filter_upwards [hμ] with x hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gw_pos x).le]
  calc ‖g x‖ * gw x ≤ ‖g x‖ * 1 := mul_le_mul_of_nonneg_left (gw_le_one x) (norm_nonneg _)
    _ ≤ C := by rw [mul_one]; exact hC x hx

/-- `M` on real arguments as a real integral. -/
noncomputable def Mr (μ : Measure (ℝ × ℝ)) (y : ℝ × ℝ) : ℝ :=
  ∫ x, gw x * Real.exp (y.1 * x.1 + y.2 * x.2) ∂μ

lemma mr_integrable (hμ : Bdd μ r) (y : ℝ × ℝ) :
    Integrable (fun x : ℝ × ℝ => gw x * Real.exp (y.1 * x.1 + y.2 * x.2)) μ := by
  have h := (mg_ok hμ (g := fun _ => 1) continuous_const (C := 1) (by simp)).integrable (rc y)
  have h1 := h.norm
  refine h1.congr (Eventually.of_forall fun x => ?_)
  show ‖1 * (gw x : ℂ) * cexp ((rc y).1 * x.1 + (rc y).2 * x.2)‖ = _
  rw [norm_mul, one_mul, norm_lapExp, Complex.norm_real, Real.norm_of_nonneg (gw_pos x).le]
  simp only [rc, Complex.ofReal_re]

lemma mr_pos (hμ : Bdd μ r) (y : ℝ × ℝ) : 0 < Mr μ y := by
  refine (integral_pos_iff_support_of_nonneg (fun x => ?_) (mr_integrable hμ y)).mpr ?_
  · exact (mul_pos (gw_pos x) (Real.exp_pos _)).le
  · have : Function.support (fun x : ℝ × ℝ => gw x * Real.exp (y.1 * x.1 + y.2 * x.2)) = univ :=
      eq_univ_of_forall fun x => (mul_pos (gw_pos x) (Real.exp_pos _)).ne'
    rw [this]; simp

/-- Absolute bound: every weighted transform is at most `C · M(Re z)`. -/
lemma norm_mg_le (hμ : Bdd μ r) {g : ℝ × ℝ → ℂ} {C : ℝ}
    (hC : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖g x‖ ≤ C) (z : ℂ × ℂ) :
    ‖Mg μ g z‖ ≤ C * Mr μ (z.1.re, z.2.re) := by
  unfold Mg Lap Mr
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((mr_integrable hμ (z.1.re, z.2.re)).const_mul C) ?_
  filter_upwards [hμ] with x hx
  rw [norm_mul, norm_mul, norm_lapExp, Complex.norm_real, Real.norm_of_nonneg (gw_pos x).le,
    mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC x hx) (mul_pos (gw_pos x) (Real.exp_pos _)).le

lemma mm_rc (y : ℝ × ℝ) : MM μ (rc y) = Mr μ y := by
  unfold MM Mg Lap Mr rc
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  push_cast; ring_nf

/-- Conjugation symmetry for real weights. -/
lemma mg_conj {g : ℝ × ℝ → ℝ} (z : ℂ × ℂ) :
    Mg μ (fun x => (g x : ℂ)) (star z) = star (Mg μ (fun x => (g x : ℂ)) z) := by
  unfold Mg Lap
  simp only [Complex.star_def]
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [← Complex.exp_conj]

end InfoTheory.PaperProofs.PolygonalGaussianSupport
