import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.Decomp

/-!
# The edge half-strip integrals and the decomposition of `G`
-/

open Filter Topology Metric Set Complex MeasureTheory

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

/-! ### Rotation to edge coordinates -/

/-- `(v, u) ↦ v n + u τ`. -/
def rot (n : ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (n.1 * p.1 + -n.2 * p.2, n.2 * p.1 + n.1 * p.2)

lemma continuous_rot (n : ℝ × ℝ) : Continuous (rot n) := by unfold rot; fun_prop

lemma dot_rot {n : ℝ × ℝ} (hn : IsUnitV n) (p : ℝ × ℝ) :
    dot (rot n p) n = p.1 ∧ dot (rot n p) (tr n) = p.2 := by
  unfold IsUnitV at hn
  simp only [dot, rot, tr]
  constructor
  · linear_combination p.1 * hn
  · linear_combination p.2 * hn

lemma rot_dot {n : ℝ × ℝ} (hn : IsUnitV n) (y : ℝ × ℝ) :
    rot n (dot y n, dot y (tr n)) = y := by
  unfold IsUnitV at hn
  simp only [dot, rot, tr]
  exact Prod.ext (by simp only; linear_combination y.1 * hn)
    (by simp only; linear_combination y.2 * hn)

/-- The rotation as a homeomorphism. -/
def rotH {n : ℝ × ℝ} (hn : IsUnitV n) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := rot n
  invFun y := (dot y n, dot y (tr n))
  left_inv p := Prod.ext (dot_rot hn p).1 (dot_rot hn p).2
  right_inv y := rot_dot hn y
  continuous_toFun := continuous_rot n
  continuous_invFun := by unfold dot; fun_prop

lemma rot_measurePreserving {n : ℝ × ℝ} (hn : IsUnitV n) :
    MeasurePreserving (rot n) (volume : Measure (ℝ × ℝ)) volume := by
  refine ⟨(continuous_rot n).measurable, ?_⟩
  set f : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![n.1, -n.2; n.2, n.1]
    with hf
  have h1 : LinearMap.det f = 1 := by
    rw [hf, LinearMap.det_toLin, Matrix.det_fin_two_of]
    unfold IsUnitV at hn; linarith
  have h2 : (f : ℝ × ℝ → ℝ × ℝ) = rot n := by
    funext p; rw [hf, Matrix.toLin_finTwoProd_apply]; rfl
  have h3 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (ℝ × ℝ))
    (f := f) (by rw [h1]; exact one_ne_zero)
  rw [h1, h2] at h3
  simpa using h3

lemma setIntegral_rot {n : ℝ × ℝ} (hn : IsUnitV n) (f : ℝ × ℝ → ℂ) (S : Set (ℝ × ℝ)) :
    ∫ y in S, f y = ∫ p in rot n ⁻¹' S, f (rot n p) :=
  ((rot_measurePreserving hn).setIntegral_preimage_emb
    (rotH hn).measurableEmbedding f S).symm

/-! ### The half-strips -/

/-- Inner radius of the half-strips. -/
def R2 (L r₀ : ℝ) : ℝ := 8 * (r₀ + 1 + L)

/-- The half-strip of the edge `n`. -/
def Wn (L r₀ : ℝ) (n : ℝ × ℝ) : Set (ℝ × ℝ) := {y | R2 L r₀ < dot y n ∧ |dot y (tr n)| ≤ L}

variable {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {r : ℝ} {V : Finset (ℝ × ℝ)} {L r₀ : ℝ}

/-- The tangential path `γ(u) = u + i χ(u) Im t`. -/
noncomputable def gam (c : Cut L r₀) (t : ℂ) (u : ℝ) : ℂ := u + I * (1 - c.θ.f u) * t.im
/-- Its derivative. -/
noncomputable def gam' (c : Cut L r₀) (t : ℂ) (u : ℝ) : ℂ := 1 - I * c.θ.f' u * t.im

/-- The integrand of the inner integral. -/
noncomputable def kin (μ : Measure (ℝ × ℝ)) (n : ℝ × ℝ) (g : ℝ × ℝ → ℂ) (z t w : ℂ) : ℂ :=
  cexp (-(w - t) ^ 2 / 2) * qq μ g (fr n z w)

/-- The inner (tangential) integral. -/
noncomputable def Jin (μ : Measure (ℝ × ℝ)) (c : Cut L r₀) (n : ℝ × ℝ) (g : ℝ × ℝ → ℂ)
    (z t : ℂ) : ℂ := ∫ u in Icc (-L) L, kin μ n g z t (gam c t u) * gam' c t u

/-- The half-strip integral `I_j` of (eq:strip), one component. -/
noncomputable def JJ (μ : Measure (ℝ × ℝ)) (c : Cut L r₀) (n : ℝ × ℝ) (g : ℝ × ℝ → ℂ)
    (s : ℂ × ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ v in Ioi (R2 L r₀),
    (Real.exp (-(v - (pn n s).re) ^ 2 / 2) : ℂ) *
      Jin μ c n g (v + I * (pn n s).im) (tn n s)

lemma measurable_Wn (n : ℝ × ℝ) : MeasurableSet (Wn L r₀ n) := by
  have h1 : IsOpen {y : ℝ × ℝ | R2 L r₀ < dot y n} := isOpen_lt continuous_const (continuous_dot n)
  have h2 : IsClosed {y : ℝ × ℝ | |dot y (tr n)| ≤ L} :=
    isClosed_le (continuous_dot _).abs continuous_const
  exact h1.measurableSet.inter h2.measurableSet

lemma Wn_far {n y : ℝ × ℝ} (hn : IsUnitV n) (hy : y ∈ Wn L r₀ n) : Cut.Far L r₀ y := by
  obtain ⟨h1, h2⟩ := abs_coord_le_one hn
  have h3 : dot y n ≤ |y.1| + |y.2| := by
    unfold dot
    have a1 : y.1 * n.1 ≤ |y.1| := (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h1)
    have a2 : y.2 * n.2 ≤ |y.2| := (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h2)
    linarith
  have h4 := hy.1
  unfold R2 at h4
  unfold Cut.Far
  by_contra hcon
  push Not at hcon
  linarith [hcon.1, hcon.2]

lemma Tube.wn_off (T : Tube μ V L r₀) {n y : ℝ × ℝ} (hn : n ∈ edges V) (hy : y ∈ Wn L r₀ n) :
    r₀ + 1 < dot y n ∧ ∀ n' ∈ edges V, n' ≠ n → Cut.Off L r₀ n' y := by
  have hL := T.Lpos; have hr := T.rpos
  have h1 := hy.1; have h2 := hy.2
  unfold R2 at h1
  exact ⟨by linarith, T.off hn (by linarith) (by linarith)⟩

/-- In the half-strip the shifted point is `(v + i Im p) n + γ(u) τ`. -/
lemma strip_point (T : Tube μ V L r₀) (c : Cut L r₀) (s : ℂ × ℂ) {n p : ℝ × ℝ}
    (hn : n ∈ edges V) (hp : rot n p ∈ Wn L r₀ n) :
    zz (c.A V (imP s)) (c.B V (imP s)) 1 (rot n p) =
        fr n (p.1 + I * (pn n s).im) (gam c (tn n s) p.2) ∧
      jac (c.A V (imP s)) (c.B V (imP s)) 1 (rot n p) = gam' c (tn n s) p.2 := by
  have hu := (edge_two hn).1
  obtain ⟨h1, h2⟩ := T.wn_off hn hp
  obtain ⟨e1, e2, e3⟩ := c.strip_eval V (imP s) hn (Wn_far hu hp) h1 h2
  obtain ⟨d1, d2⟩ := dot_rot hu p
  rw [d2] at e1 e2 e3
  have hti : dot (imP s) (tr n) = (tn n s).im := by simp [dot, imP, tr, tn]; ring
  have hpi : (pn n s).im = s.1.im * n.1 + s.2.im * n.2 := by simp [pn]
  have hti' : (tn n s).im = s.2.im * n.1 - s.1.im * n.2 := by simp [tn]
  rw [hti] at e1 e2 e3
  refine ⟨?_, by rw [e3]; rfl⟩
  have hu' : (n.1 : ℂ) ^ 2 + (n.2 : ℂ) ^ 2 = 1 := by exact_mod_cast hu
  simp only [zz, e1, e2]
  simp only [fr, gam, rot, tr, hpi, hti', imP]
  refine Prod.ext ?_ ?_
  · push_cast; linear_combination (-(I * s.1.im)) * hu'
  · push_cast; linear_combination (-(I * s.2.im)) * hu'

lemma gk2_fr {n : ℝ × ℝ} (hn : IsUnitV n) (s : ℂ × ℂ) (v : ℝ) (w : ℂ) :
    gk2 s (fr n (v + I * (pn n s).im) w) =
      (Real.exp (-(v - (pn n s).re) ^ 2 / 2) : ℂ) * cexp (-(w - tn n s) ^ 2 / 2) := by
  have h1 : fr n (v + I * (pn n s).im) w - s =
      fr n ((v - (pn n s).re : ℝ) : ℂ) (w - tn n s) := by
    have : (pn n s : ℂ) = (pn n s).re + (pn n s).im * I := (Complex.re_add_im _).symm
    have e1 : pn n s * n.1 - tn n s * n.2 = s.1 := congrArg Prod.fst (fr_pn_tn hn s)
    have e2 : pn n s * n.2 + tn n s * n.1 = s.2 := congrArg Prod.snd (fr_pn_tn hn s)
    refine Prod.ext ?_ ?_ <;> simp only [fr, Prod.fst_sub, Prod.snd_sub] <;> push_cast
    · linear_combination (-(n.1 : ℂ)) * this + e1
    · linear_combination (-(n.2 : ℂ)) * this + e2
  have h2 := Qc_fr hn ((v - (pn n s).re : ℝ) : ℂ) (w - tn n s)
  rw [← h1] at h2
  simp only [Qc, Prod.fst_sub, Prod.snd_sub] at h2
  rw [gk2, h2, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma HH_strip (T : Tube μ V L r₀) (c : Cut L r₀) (s : ℂ × ℂ) (g : ℝ × ℝ → ℂ) {n p : ℝ × ℝ}
    (hn : n ∈ edges V) (hp : rot n p ∈ Wn L r₀ n) :
    HH μ V c g s (rot n p) = (Real.exp (-(p.1 - (pn n s).re) ^ 2 / 2) : ℂ) *
      (kin μ n g (p.1 + I * (pn n s).im) (tn n s) (gam c (tn n s) p.2) *
        gam' c (tn n s) p.2) := by
  obtain ⟨h1, h2⟩ := strip_point T c s hn hp
  rw [HH, h1, h2, gk2_fr (edge_two hn).1, kin]; ring

lemma rot_pre {n : ℝ × ℝ} (hn : IsUnitV n) :
    rot n ⁻¹' Wn L r₀ n = Ioi (R2 L r₀) ×ˢ Icc (-L) L := by
  ext p
  obtain ⟨d1, d2⟩ := dot_rot hn p
  simp only [mem_preimage, Wn, mem_ofPred_eq, d1, d2, mem_prod, mem_Ioi, mem_Icc, abs_le]

/-- The strip part of the shifted integral. -/
lemma JJ_eq (hμ : Bdd μ r) (T : Tube μ V L r₀) (c : Cut L r₀) (s : ℂ × ℂ)
    {g : ℝ × ℝ → ℂ} (hg : Continuous g) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖g x‖ ≤ C) {n : ℝ × ℝ} (hn : n ∈ edges V) :
    JJ μ c n g s = (2 * Real.pi : ℂ)⁻¹ * ∫ y in Wn L r₀ n, HH μ V c g s y := by
  have hu := (edge_two hn).1
  have hi := HH_integrable hμ T c s hg hC0 hC
  rw [JJ, setIntegral_rot hu, rot_pre hu]
  have hi2 : IntegrableOn (fun p => HH μ V c g s (rot n p)) (Ioi (R2 L r₀) ×ˢ Icc (-L) L)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ((rot_measurePreserving hu).integrable_comp_emb
      (rotH hu).measurableEmbedding |>.mpr hi).integrableOn
  rw [Measure.volume_eq_prod, setIntegral_prod _ hi2]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  show _ = ∫ u in Icc (-L) L, HH μ V c g s (rot n (v, u))
  rw [Jin, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu' => ?_
  have hp : rot n (v, u) ∈ Wn L r₀ n := by
    have : (v, u) ∈ rot n ⁻¹' Wn L r₀ n := by rw [rot_pre hu]; exact ⟨hv, hu'⟩
    exact this
  exact (HH_strip T c s g hn hp).symm

/-! ### Bounds -/

lemma HH_far (hμ : Bdd μ r) (T : Tube μ V L r₀) (c : Cut L r₀) (s : ℂ × ℂ)
    {g : ℝ × ℝ → ℂ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖g x‖ ≤ C) {y : ℝ × ℝ} (hf : Cut.Far L r₀ y)
    (ho : ∀ n ∈ edges V, Cut.Off L r₀ n y) : ‖HH μ V c g s y‖ ≤ 2 * C * g2 (y - reP s) := by
  obtain ⟨e1, e2, e3⟩ := c.far_eval V (imP s) hf ho
  have hgood := homotopy_good ⟨r, hμ⟩ T c (imP s) 1 y
  rw [HH, e3, mul_one, norm_mul, norm_gk2_zz, e1, e2]
  have := qq_le hμ hgood hC hC0
  simp only [one_mul, sub_self]
  norm_num
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right this (g2_pos _).le

lemma l1_reP (s : ℂ × ℂ) : l1 (reP s) ≤ 2 * ‖s‖ := by
  have h1 : |s.1.re| ≤ ‖s‖ := (abs_re_le_norm _).trans (norm_fst_le s)
  have h2 : |s.2.re| ≤ ‖s‖ := (abs_re_le_norm _).trans (norm_snd_le s)
  simp only [l1, reP]; linarith
lemma l1_imP (s : ℂ × ℂ) : l1 (imP s) ≤ 2 * ‖s‖ := by
  have h1 : |s.1.im| ≤ ‖s‖ := (abs_im_le_norm _).trans (norm_fst_le s)
  have h2 : |s.2.im| ≤ ‖s‖ := (abs_im_le_norm _).trans (norm_snd_le s)
  simp only [l1, imP]; linarith

lemma jac_le (A B : Fld) (y : ℝ × ℝ) {X : ℝ} (hA : A.C ≤ X) (hB : B.C ≤ X) :
    ‖jac A B 1 y‖ ≤ 2 * (1 + X) ^ 2 := by
  have hX : 0 ≤ X := A.C_nonneg.trans hA
  have h1 : ∀ x : ℝ, |x| ≤ X → ‖1 + I * ((1:ℝ):ℂ) * x‖ ≤ 1 + X := fun x hx => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_I, Complex.norm_real, Complex.norm_real]
    simpa using hx
  have h2 : ∀ x : ℝ, |x| ≤ X → ‖I * ((1:ℝ):ℂ) * x‖ ≤ X := fun x hx => by
    rw [norm_mul, norm_mul, norm_I, Complex.norm_real, Complex.norm_real]
    simpa using hx
  unfold jac
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have a1 := mul_le_mul (h1 _ ((A.bx y).trans hA)) (h1 _ ((B.by' y).trans hB)) (norm_nonneg _)
    (by positivity)
  have a2 := mul_le_mul (h2 _ ((A.by' y).trans hA)) (h2 _ ((B.bx y).trans hB)) (norm_nonneg _) hX
  nlinarith

lemma HH_near (hμ : Bdd μ r) (T : Tube μ V L r₀) (c : Cut L r₀) (R : ℝ) (hR : 0 ≤ R)
    {C : ℝ} (hC0 : 0 ≤ C) : ∃ K ≥ 0, ∀ g : ℝ × ℝ → ℂ,
    (∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖g x‖ ≤ C) → ∀ s : ℂ × ℂ, ∀ y, l1 y ≤ R →
      ‖HH μ V c g s y‖ ≤ K * (1 + ‖s‖) ^ 2 * Real.exp (E0 s + 2 * R * ‖s‖) := by
  obtain ⟨K, hK, hKb⟩ := c.field_bound V
  refine ⟨2 * C * (2 * (1 + 2 * K) ^ 2), by positivity, fun g hC s y hy => ?_⟩
  have hgood := homotopy_good ⟨r, hμ⟩ T c (imP s) 1 y
  have hs := norm_nonneg s
  rw [HH, norm_mul, norm_mul, norm_gk2_zz]
  have a1 : g2 (y - reP s) * Real.exp (((1 * (c.A V (imP s)).f y - (imP s).1) ^ 2 +
      (1 * (c.B V (imP s)).f y - (imP s).2) ^ 2) / 2) ≤ Real.exp (E0 s + 2 * R * ‖s‖) := by
    rw [g2, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 := shift_le T c (imP s) y
    have h2 : E0 s = (-(s.1.re ^ 2 + s.2.re ^ 2) + (s.1.im ^ 2 + s.2.im ^ 2)) / 2 := by
      simp [E0, Qc, sq]; ring
    have h3 : dot y (reP s) ≤ R * (2 * ‖s‖) := (le_abs_self _).trans ((abs_dot_le _ _).trans
      (mul_le_mul hy (l1_reP s) (l1_nonneg _) hR))
    rw [h2]
    simp only [one_mul, dot, reP, imP, Prod.fst_sub, Prod.snd_sub] at *
    nlinarith [sq_nonneg y.1, sq_nonneg y.2]
  have a2 := qq_le hμ hgood hC hC0
  have a3 : ‖jac (c.A V (imP s)) (c.B V (imP s)) 1 y‖ ≤ 2 * ((1 + 2 * K) ^ 2 * (1 + ‖s‖) ^ 2) := by
    have hX : K * l1 (imP s) ≤ K * (2 * ‖s‖) := mul_le_mul_of_nonneg_left (l1_imP s) hK
    refine (jac_le _ _ y ((hKb _).1.trans hX) ((hKb _).2.trans hX)).trans ?_
    rw [← mul_pow]
    have : 1 + K * (2 * ‖s‖) ≤ (1 + 2 * K) * (1 + ‖s‖) := by nlinarith
    have h0 : 0 ≤ 1 + K * (2 * ‖s‖) := by positivity
    gcongr
  calc _ ≤ Real.exp (E0 s + 2 * R * ‖s‖) * (2 * C) * (2 * ((1 + 2 * K) ^ 2 * (1 + ‖s‖) ^ 2)) :=
        mul_le_mul (mul_le_mul a1 a2 (norm_nonneg _) (Real.exp_nonneg _)) a3 (norm_nonneg _)
          (by positivity)
    _ = _ := by ring

lemma measurable_ball1 (R : ℝ) : MeasurableSet {y : ℝ × ℝ | l1 y ≤ R} :=
  (isClosed_le (by unfold l1; fun_prop) continuous_const).measurableSet

lemma vol_ball1 (R : ℝ) : volume {y : ℝ × ℝ | l1 y ≤ R} < ⊤ := by
  refine (measure_mono (t := closedBall (0 : ℝ × ℝ) (|R|)) fun y hy => ?_).trans_lt
    (isCompact_closedBall _ _).measure_lt_top
  have hy' : |y.1| + |y.2| ≤ R := hy
  rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (by linarith [abs_nonneg y.2, le_abs_self R])
    (by linarith [abs_nonneg y.1, le_abs_self R])

/-- **Decomposition (eq:decomp)**, one component. -/
theorem decomp (hμ : Bdd μ r) (T : Tube μ V L r₀) (c : Cut L r₀) {C : ℝ} (hC0 : 0 ≤ C) :
    ∃ K ≥ 0, ∀ g : ℝ × ℝ → ℂ, Continuous g →
      (∀ x : ℝ × ℝ, |x.1| + |x.2| ≤ r → ‖g x‖ ≤ C) → ∀ s : ℂ × ℂ,
      ‖avg μ g s - ∑ n ∈ edges V, JJ μ c n g s‖ ≤
        K + K * (1 + ‖s‖) ^ 2 * Real.exp (E0 s + K * ‖s‖) := by
  have hL := T.Lpos; have hr := T.rpos
  set R := 2 * (R2 L r₀ + L) with hR
  have hR2 : 0 < R2 L r₀ := by unfold R2; positivity
  have hR0 : 0 ≤ R := by positivity
  obtain ⟨K, hK, hKb⟩ := HH_near hμ T c R hR0 hC0 (V := V)
  set vol := (volume : Measure (ℝ × ℝ)).real {y | l1 y ≤ R} with hvol
  have hvol0 : 0 ≤ vol := measureReal_nonneg
  set cG := ∫ y, g2 y with hcG
  have hcG0 : 0 ≤ cG := integral_nonneg fun y => (g2_pos y).le
  set P := ‖(2 * Real.pi : ℂ)⁻¹‖ with hP
  have hP0 : 0 ≤ P := norm_nonneg _
  set K' := P * (vol * K) + P * (2 * C * cG) + 2 * R with hK'
  have k1 : 0 ≤ P * (vol * K) := by positivity
  have k2 : 0 ≤ P * (2 * C * cG) := by positivity
  refine ⟨K', by positivity, fun g hg hC s => ?_⟩
  have hi := HH_integrable hμ T c s hg hC0 hC (V := V)
  set U := ⋃ n ∈ edges V, Wn L r₀ n with hU
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ fun n _ => measurable_Wn n
  have hsum : ∑ n ∈ edges V, JJ μ c n g s = (2 * Real.pi : ℂ)⁻¹ * ∫ y in U, HH μ V c g s y := by
    rw [hU, integral_biUnion_finset _ (fun n _ => measurable_Wn n) ?_
      fun n _ => hi.integrableOn, Finset.mul_sum]
    · exact Finset.sum_congr rfl fun n hn => JJ_eq hμ T c s hg hC0 hC hn
    · intro n hn n' hn' hne
      rw [Function.onFun, Set.disjoint_left]
      intro y hy hy'
      have h1 := hy.1; have h2 := hy.2; have h3 := hy'.1; have h4 := hy'.2
      unfold R2 at h1 h3
      exact T.disj n hn n' hn' hne y (by linarith) (by linarith) (by linarith) (by linarith)
  rw [avg_eq hμ T c s hg hC0 hC (V := V), hsum, ← mul_sub, ← integral_add_compl hUm hi,
    add_sub_cancel_left, norm_mul, ← hP]
  set N := K * (1 + ‖s‖) ^ 2 * Real.exp (E0 s + 2 * R * ‖s‖) with hN
  have hN0 : 0 ≤ N := by positivity
  set bdf : ℝ × ℝ → ℝ := fun y => {y : ℝ × ℝ | l1 y ≤ R}.indicator (fun _ => N) y +
    2 * C * g2 (y - reP s) with hbdf
  have hbi1 : Integrable ({y : ℝ × ℝ | l1 y ≤ R}.indicator fun _ => N) :=
    (integrable_indicator_iff (measurable_ball1 R)).mpr (integrableOn_const (vol_ball1 R).ne)
  have hbi2 : Integrable fun y => 2 * C * g2 (y - reP s) := (int_g2 _).const_mul _
  have hb0 : ∀ y, 0 ≤ bdf y := fun y => add_nonneg
    (Set.indicator_nonneg (fun _ _ => hN0) _) (mul_nonneg (by positivity) (g2_pos _).le)
  have hmain : ‖∫ y in Uᶜ, HH μ V c g s y‖ ≤ vol * N + 2 * C * cG := by
    have h1 : ‖∫ y in Uᶜ, HH μ V c g s y‖ ≤ ∫ y in Uᶜ, bdf y := by
      refine norm_integral_le_of_norm_le (hbi1.add hbi2).integrableOn ?_
      filter_upwards [ae_restrict_mem hUm.compl] with y hy
      by_cases hyR : l1 y ≤ R
      · have h2 := hKb g hC s y hyR
        rw [hbdf]
        simp only
        rw [Set.indicator_of_mem (show y ∈ {y : ℝ × ℝ | l1 y ≤ R} from hyR)]
        have : 0 ≤ 2 * C * g2 (y - reP s) := mul_nonneg (by positivity) (g2_pos _).le
        linarith
      · have ho : ∀ n ∈ edges V, Cut.Off L r₀ n y := by
          intro n hn
          by_contra hcon
          unfold Cut.Off at hcon
          push Not at hcon
          have h3 : y ∉ Wn L r₀ n := fun h => hy (mem_iUnion₂.mpr ⟨n, hn, h⟩)
          have h4 : dot y n ≤ R2 L r₀ := by
            by_contra h5
            exact h3 ⟨not_le.mp h5, by linarith [hcon.2]⟩
          have h6 := l1_frame (edge_two hn).1 y
          rw [abs_of_nonneg (hr.le.trans hcon.1)] at h6
          exact hyR (by rw [hR]; linarith [hcon.2])
        have hf : Cut.Far L r₀ y := by
          unfold Cut.Far
          by_contra hcon
          push Not at hcon
          refine hyR ?_
          unfold l1; rw [hR]; unfold R2; linarith [hcon.1, hcon.2]
        have h2 := HH_far hμ T c s hC0 hC hf ho
        rw [hbdf]
        simp only
        rw [Set.indicator_of_notMem (show y ∉ {y : ℝ × ℝ | l1 y ≤ R} from hyR), zero_add]
        exact h2
    refine h1.trans ((setIntegral_le_integral (hbi1.add hbi2)
      (Eventually.of_forall hb0)).trans (le_of_eq ?_))
    rw [integral_add' hbi1 hbi2, integral_const_mul, integral_g2,
      integral_indicator (measurable_ball1 R), setIntegral_const, smul_eq_mul]
  have hs := norm_nonneg s
  have he : Real.exp (E0 s + 2 * R * ‖s‖) ≤ Real.exp (E0 s + K' * ‖s‖) := by
    refine Real.exp_le_exp.mpr ?_
    have : 2 * R ≤ K' := by rw [hK']; linarith
    nlinarith
  calc P * ‖∫ y in Uᶜ, HH μ V c g s y‖ ≤ P * (vol * N + 2 * C * cG) :=
        mul_le_mul_of_nonneg_left hmain hP0
    _ = P * (2 * C * cG) + P * (vol * K) * (1 + ‖s‖) ^ 2 * Real.exp (E0 s + 2 * R * ‖s‖) := by
        rw [hN]; ring
    _ ≤ K' + K' * (1 + ‖s‖) ^ 2 * Real.exp (E0 s + K' * ‖s‖) := by
        refine add_le_add (by rw [hK']; linarith) ?_
        have : P * (vol * K) ≤ K' := by rw [hK']; linarith
        gcongr

end InfoTheory.PaperProofs.PolygonalGaussianSupport
