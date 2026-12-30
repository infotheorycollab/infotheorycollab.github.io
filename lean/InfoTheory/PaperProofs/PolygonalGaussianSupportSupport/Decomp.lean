import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.ShiftField

/-!
# Shifting the plane in the averaged posterior mean
-/

open Filter Topology Metric Set Complex MeasureTheory

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

/-- The complexified Gaussian kernel `e^{-Q(z-s)/2}`. -/
noncomputable def gk2 (s z : ℂ × ℂ) : ℂ := cexp (-((z.1 - s.1) ^ 2 + (z.2 - s.2) ^ 2) / 2)

/-- The real Gaussian bump `e^{-|y|²/2}`. -/
noncomputable def g2 (y : ℝ × ℝ) : ℝ := Real.exp (-(y.1 ^ 2 + y.2 ^ 2) / 2)

/-- Gaussian average `𝒢 q_g` of a weighted posterior mean. -/
noncomputable def avg (μ : Measure (ℝ × ℝ)) (g : ℝ × ℝ → ℂ) (s : ℂ × ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ y : ℝ × ℝ, gk2 s (rc y) * qq μ g (rc y)

/-- The averaged posterior mean `G = 𝒢 m`. -/
noncomputable def GG (μ : Measure (ℝ × ℝ)) (s : ℂ × ℂ) : ℂ × ℂ :=
  (avg μ (fun x => x.1) s, avg μ (fun x => x.2) s)

lemma norm_gk2 (s z : ℂ × ℂ) : ‖gk2 s z‖ =
    Real.exp (-((z.1.re - s.1.re) ^ 2 + (z.2.re - s.2.re) ^ 2) / 2 +
      ((z.1.im - s.1.im) ^ 2 + (z.2.im - s.2.im) ^ 2) / 2) := by
  rw [gk2, Complex.norm_exp]
  congr 1
  simp [sq]; ring

lemma gk2_deriv (s z : ℂ × ℂ) :
    HasFDerivAt (gk2 s) (row (gk2 s z * -(z.1 - s.1)) (gk2 s z * -(z.2 - s.2))) z := by
  have h1 := ((hasFDerivAt_fst (𝕜 := ℂ) (p := z)).sub_const s.1).pow 2
  have h2 := ((hasFDerivAt_snd (𝕜 := ℂ) (p := z)).sub_const s.2).pow 2
  have h3 := (((h1.add h2).neg).mul_const ((2:ℂ)⁻¹)).cexp
  refine (h3.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · refine Eventually.of_forall fun w => ?_
    simp [gk2, div_eq_mul_inv]
  · ext <;> simp [gk2, div_eq_mul_inv] <;> ring

/-! ### Gaussian integrability -/

lemma int_exp1 (a : ℝ) : Integrable fun x : ℝ => Real.exp |x| * Real.exp (-(x - a) ^ 2 / 2) := by
  have h0 : Integrable fun x : ℝ => Real.exp (-(1/2) * x ^ 2) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have h1 := ((h0.comp_sub_right (a + 1)).const_mul (Real.exp (a + 1/2))).add
    ((h0.comp_sub_right (a - 1)).const_mul (Real.exp (-a + 1/2)))
  refine h1.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply, ← Real.exp_add]
  rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · have : x + -(x - a) ^ 2 / 2 = a + 1 / 2 + -(1 / 2) * (x - (a + 1)) ^ 2 := by ring
    rw [this]; linarith [Real.exp_pos (-a + 1 / 2 + -(1 / 2) * (x - (a - 1)) ^ 2)]
  · have : -x + -(x - a) ^ 2 / 2 = -a + 1 / 2 + -(1 / 2) * (x - (a - 1)) ^ 2 := by ring
    rw [this]; linarith [Real.exp_pos (a + 1 / 2 + -(1 / 2) * (x - (a + 1)) ^ 2)]

lemma int_exp2 (a : ℝ × ℝ) : Integrable fun y : ℝ × ℝ => Real.exp (l1 y) * g2 (y - a) := by
  have h := (int_exp1 a.1).mul_prod (int_exp1 a.2)
  rw [← Measure.volume_eq_prod] at h
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only [l1, g2, ← Real.exp_add, Prod.fst_sub, Prod.snd_sub]
  congr 1; ring

lemma continuous_g2 : Continuous g2 := by unfold g2; fun_prop
lemma g2_pos (y : ℝ × ℝ) : 0 < g2 y := Real.exp_pos _

lemma int_g2 (a : ℝ × ℝ) : Integrable fun y : ℝ × ℝ => g2 (y - a) := by
  have hc := continuous_g2
  refine (int_exp2 a).mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (g2_pos _).le]
  exact le_mul_of_one_le_left (g2_pos _).le (Real.one_le_exp (l1_nonneg y))

lemma integral_g2 (a : ℝ × ℝ) : ∫ y : ℝ × ℝ, g2 (y - a) = ∫ y, g2 y :=
  integral_sub_right_eq_self g2 a

/-! ### The shifted integral -/

variable {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {r : ℝ} {V : Finset (ℝ × ℝ)} {L r₀ : ℝ}

lemma re_im_zz (A B : Fld) (l : ℝ) (y : ℝ × ℝ) :
    (zz A B l y).1.re = y.1 ∧ (zz A B l y).2.re = y.2 ∧ (zz A B l y).1.im = l * A.f y ∧
      (zz A B l y).2.im = l * B.f y := by simp [zz]

lemma norm_gk2_zz (A B : Fld) (l : ℝ) (y : ℝ × ℝ) (s : ℂ × ℂ) :
    ‖gk2 s (zz A B l y)‖ = g2 (y - reP s) *
      Real.exp (((l * A.f y - (imP s).1) ^ 2 + (l * B.f y - (imP s).2) ^ 2) / 2) := by
  obtain ⟨e1, e2, e3, e4⟩ := re_im_zz A B l y
  rw [norm_gk2, e1, e2, e3, e4, g2, ← Real.exp_add]; rfl

/-- The shift theorem applies to `e^{-Q(z-s)/2} q_g(z)` for every `s`. -/
lemma shiftData (hμ : Bdd μ r) (T : Tube μ V L r₀) (c : Cut L r₀) (s : ℂ × ℂ) (b : ℝ × ℝ)
    {g : ℝ × ℝ → ℂ} (hg : Continuous g) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖g x‖ ≤ C) :
    ∃ bd, ShiftData (c.A V b) (c.B V b) (fun z => gk2 s z * qq μ g z)
      (fun z => gk2 s z * (-(z.1 - s.1) * qq μ g z +
        (qq μ (fun x => x.1 * g x) z - qq μ g z * qq μ (fun x => x.1) z)))
      (fun z => gk2 s z * (-(z.2 - s.2) * qq μ g z +
        (qq μ (fun x => x.2 * g x) z - qq μ g z * qq μ (fun x => x.2) z)))
      {z | MM μ z ≠ 0} bd := by
  have hr := bdd_nonneg hμ
  set A := c.A V b
  set B := c.B V b
  have hgood := fun l y => homotopy_good ⟨r, hμ⟩ T c b l y
  have cx1 : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖((x.1 : ℝ) : ℂ)‖ ≤ r := fun x hx => by
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith [abs_nonneg x.2]
  have cx2 : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖((x.2 : ℝ) : ℂ)‖ ≤ r := fun x hx => by
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith [abs_nonneg x.1]
  have cg1 : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖(x.1 : ℂ) * g x‖ ≤ r * C := fun x hx => by
    rw [norm_mul]; exact mul_le_mul (cx1 x hx) (hC x hx) (norm_nonneg _) hr
  have cg2 : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖(x.2 : ℂ) * g x‖ ≤ r * C := fun x hx => by
    rw [norm_mul]; exact mul_le_mul (cx2 x hx) (hC x hx) (norm_nonneg _) hr
  have k1 : Continuous fun x : ℝ × ℝ => ((x.1 : ℝ) : ℂ) := by fun_prop
  have k2 : Continuous fun x : ℝ × ℝ => ((x.2 : ℝ) : ℂ) := by fun_prop
  have hgk : Continuous (gk2 s) := by unfold gk2; fun_prop
  -- crude bounds along the homotopy
  set X := A.C + B.C + ‖s.1‖ + ‖s.2‖ with hX
  have hAC := A.C_nonneg
  have hBC := B.C_nonneg
  have hX0 : 0 ≤ X := by positivity
  have hAl : ∀ l ∈ Icc (0:ℝ) 1, ∀ y, |l * A.f y| ≤ A.C := fun l hl y => by
    rw [abs_mul, abs_of_nonneg hl.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hl.2).trans (A.bf y)
  have hBl : ∀ l ∈ Icc (0:ℝ) 1, ∀ y, |l * B.f y| ≤ B.C := fun l hl y => by
    rw [abs_mul, abs_of_nonneg hl.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hl.2).trans (B.bf y)
  have hk : ∀ l ∈ Icc (0:ℝ) 1, ∀ y, ‖gk2 s (zz A B l y)‖ ≤ g2 (y - reP s) * Real.exp (X ^ 2) := by
    intro l hl y
    rw [norm_gk2_zz]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (g2_pos _).le
    have a1 : |l * A.f y - (imP s).1| ≤ X := (abs_sub _ _).trans (by
      have := hAl l hl y; have h2 : |(imP s).1| ≤ ‖s.1‖ := abs_im_le_norm s.1
      linarith [norm_nonneg s.2])
    have a2 : |l * B.f y - (imP s).2| ≤ X := (abs_sub _ _).trans (by
      have := hBl l hl y; have h2 : |(imP s).2| ≤ ‖s.2‖ := abs_im_le_norm s.2
      linarith [norm_nonneg s.1])
    have a3 := sq_le_sq' (by linarith [(abs_le.mp a1).1]) (abs_le.mp a1).2
    have a4 := sq_le_sq' (by linarith [(abs_le.mp a2).1]) (abs_le.mp a2).2
    linarith
  have hz1 : ∀ l ∈ Icc (0:ℝ) 1, ∀ y, ‖(zz A B l y).1 - s.1‖ ≤ l1 y + X := by
    intro l hl y
    refine (norm_sub_le _ _).trans ?_
    have : ‖(zz A B l y).1‖ ≤ |y.1| + A.C := by
      refine (norm_add_le _ _).trans (add_le_add (by rw [Complex.norm_real]; rfl) ?_)
      rw [mul_assoc, norm_mul, norm_I, one_mul, ← Complex.ofReal_mul, Complex.norm_real]
      exact hAl l hl y
    unfold l1; linarith [abs_nonneg y.2, norm_nonneg s.2]
  have hz2 : ∀ l ∈ Icc (0:ℝ) 1, ∀ y, ‖(zz A B l y).2 - s.2‖ ≤ l1 y + X := by
    intro l hl y
    refine (norm_sub_le _ _).trans ?_
    have : ‖(zz A B l y).2‖ ≤ |y.2| + B.C := by
      refine (norm_add_le _ _).trans (add_le_add (by rw [Complex.norm_real]; rfl) ?_)
      rw [mul_assoc, norm_mul, norm_I, one_mul, ← Complex.ofReal_mul, Complex.norm_real]
      exact hBl l hl y
    unfold l1; linarith [abs_nonneg y.1, norm_nonneg s.1]
  set Y := (1 + X) * (2 * C) + (2 * (r * C) + 2 * C * (2 * r)) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hYC : 2 * C ≤ Y := by
    have : 0 ≤ X * (2 * C) := by positivity
    have : 0 ≤ 2 * (r * C) + 2 * C * (2 * r) := by positivity
    rw [hY]; linarith
  have hexp : ∀ y, l1 y + 1 ≤ Real.exp (l1 y) := fun y => Real.add_one_le_exp _
  have h1exp : ∀ y, 1 ≤ Real.exp (l1 y) := fun y => Real.one_le_exp (l1_nonneg y)
  have hpoly : ∀ {u q w : ℂ} {y : ℝ × ℝ}, ‖u‖ ≤ l1 y + X → ‖q‖ ≤ 2 * C →
      ‖w‖ ≤ 2 * (r * C) + 2 * C * (2 * r) → ‖-u * q + w‖ ≤ Y * Real.exp (l1 y) := by
    intro u q w y h1 h2 h3
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_neg]
    have e1 : ‖u‖ * ‖q‖ ≤ (l1 y + X) * (2 * C) :=
      mul_le_mul h1 h2 (norm_nonneg _) (by linarith [l1_nonneg y])
    have e2 : (l1 y + X) * (2 * C) ≤ (1 + X) * (2 * C) * Real.exp (l1 y) := by
      have : l1 y + X ≤ (1 + X) * Real.exp (l1 y) := by nlinarith [hexp y, h1exp y]
      nlinarith
    have e3 : 2 * (r * C) + 2 * C * (2 * r) ≤
        (2 * (r * C) + 2 * C * (2 * r)) * Real.exp (l1 y) :=
      le_mul_of_one_le_right (by positivity) (h1exp y)
    rw [hY, add_mul]; linarith
  have hfin : ∀ l ∈ Icc (0:ℝ) 1, ∀ y (w : ℂ), ‖w‖ ≤ Y * Real.exp (l1 y) →
      ‖gk2 s (zz A B l y) * w‖ ≤
        Real.exp (X ^ 2) * Y * (Real.exp (l1 y) * g2 (y - reP s)) := by
    intro l hl y w hw
    rw [norm_mul]
    refine (mul_le_mul (hk l hl y) hw (norm_nonneg _)
      (mul_nonneg (g2_pos _).le (Real.exp_nonneg _))).trans (le_of_eq (by ring))
  refine ⟨fun y => Real.exp (X ^ 2) * Y * (Real.exp (l1 y) * g2 (y - reP s)), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact fun l _ y => (hgood l y).ne hμ
  · intro z hz
    have h := (gk2_deriv s z).mul (qq_deriv hμ hg hC hz)
    refine h.congr_fderiv ?_
    rw [row_smul, row_smul, row_add]
    congr 1 <;> ring
  · exact hgk.continuousOn.mul (((by fun_prop : Continuous fun z : ℂ × ℂ =>
      -(z.1 - s.1)).continuousOn.mul (qq_contOn hμ hg hC)).add
      ((qq_contOn hμ (k1.mul hg) cg1).sub ((qq_contOn hμ hg hC).mul (qq_contOn hμ k1 cx1))))
  · exact hgk.continuousOn.mul (((by fun_prop : Continuous fun z : ℂ × ℂ =>
      -(z.2 - s.2)).continuousOn.mul (qq_contOn hμ hg hC)).add
      ((qq_contOn hμ (k2.mul hg) cg2).sub ((qq_contOn hμ hg hC).mul (qq_contOn hμ k2 cx2))))
  · exact (int_exp2 _).const_mul _
  · intro l hl y
    refine hfin l hl y _ ((qq_le hμ (hgood l y) hC hC0).trans (hYC.trans ?_))
    exact le_mul_of_one_le_right hY0 (h1exp y)
  · intro l hl y
    have q0 := qq_le hμ (hgood l y) hC hC0
    refine hfin l hl y _ (hpoly (hz1 l hl y) q0 ?_)
    refine (norm_sub_le _ _).trans (add_le_add (qq_le hμ (hgood l y) cg1 (by positivity)) ?_)
    rw [norm_mul]
    exact mul_le_mul q0 (qq_le hμ (hgood l y) cx1 hr) (norm_nonneg _) (by positivity)
  · intro l hl y
    have q0 := qq_le hμ (hgood l y) hC hC0
    refine hfin l hl y _ (hpoly (hz2 l hl y) q0 ?_)
    refine (norm_sub_le _ _).trans (add_le_add (qq_le hμ (hgood l y) cg2 (by positivity)) ?_)
    rw [norm_mul]
    exact mul_le_mul q0 (qq_le hμ (hgood l y) cx2 hr) (norm_nonneg _) (by positivity)

/-- The integrand after the shift. -/
noncomputable def HH (μ : Measure (ℝ × ℝ)) (V : Finset (ℝ × ℝ)) (c : Cut L r₀) (g : ℝ × ℝ → ℂ)
    (s : ℂ × ℂ) (y : ℝ × ℝ) : ℂ :=
  gk2 s (zz (c.A V (imP s)) (c.B V (imP s)) 1 y) *
    qq μ g (zz (c.A V (imP s)) (c.B V (imP s)) 1 y) * jac (c.A V (imP s)) (c.B V (imP s)) 1 y

lemma HH_integrable (hμ : Bdd μ r) (T : Tube μ V L r₀) (c : Cut L r₀) (s : ℂ × ℂ)
    {g : ℝ × ℝ → ℂ} (hg : Continuous g) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖g x‖ ≤ C) : Integrable (HH μ V c g s) := by
  obtain ⟨bd, h⟩ := shiftData hμ T c s (imP s) hg hC0 hC
  exact slice_int h h.c0 h.b0 bc_all.1 (l := 1) ⟨zero_le_one, le_rfl⟩

/-- The averaged posterior mean as an integral over the shifted plane. -/
theorem avg_eq (hμ : Bdd μ r) (T : Tube μ V L r₀) (c : Cut L r₀) (s : ℂ × ℂ)
    {g : ℝ × ℝ → ℂ} (hg : Continuous g) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖g x‖ ≤ C) :
    avg μ g s = (2 * Real.pi : ℂ)⁻¹ * ∫ y, HH μ V c g s y := by
  obtain ⟨bd, h⟩ := shiftData hμ T c s (imP s) hg hC0 hC
  rw [avg, ← contour_shift h]
  rfl

end InfoTheory.PaperProofs.PolygonalGaussianSupport
