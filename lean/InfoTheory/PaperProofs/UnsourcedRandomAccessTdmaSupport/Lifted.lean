import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Square

/-! The gain of the lifted square exceeds its loss, to second order in the height; four optimal points
span three dimensions. -/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
open MeasureTheory ProbabilityTheory Real InnerProductSpace Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-- Total gain across the walls `x = 0`. -/
noncomputable def gain (b h : ℝ) : ℝ≥0∞ := ∫⁻ p, ENNReal.ofReal (gk b h p.1 p.2.1 p.2.2) ∂g₁.prod (g₁.prod g₁)

lemma lintegral_sign {s : ℝ} (hs : s = 1 ∨ s = -1) {f : ℝ → ℝ≥0∞} (hf : Measurable f) : ∫⁻ t, f (s * t) ∂g₁ = ∫⁻ t, f t ∂g₁ := by
  rcases hs with rfl | rfl
  · simp
  · have h : g₁.map (fun x => -x) = g₁ := by rw [g₁, gaussianReal_map_neg, neg_zero]
    conv_rhs => rw [← h, lintegral_map hf measurable_neg]
    simp

lemma lintegral_tilt (h : ℝ) : ∫⁻ t, ENNReal.ofReal (exp (h * t - h ^ 2 / 2)) ∂g₁ = 1 := by
  have h1 := integral_lik (F := ℝ) h
  have h2 := integrable_lik (F := ℝ) h
  rw [std_real] at h1 h2
  have e : lik (F := ℝ) h = fun t => exp (h * t - h ^ 2 / 2) := by
    funext t; simp [lik, mul_comm]
  rw [e] at h1 h2
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun _ => (exp_pos _).le), h1, ENNReal.ofReal_one]

lemma measurable_sg2 : Measurable fun p : ℝ × ℝ => sg2 p.1 p.2 := by
  unfold sg2
  exact (Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_const measurable_const).mul
    (Measurable.ite (measurableSet_le measurable_const measurable_snd) measurable_const measurable_const)

lemma four_Pc (C : Fin 4 → Euc 3) : ENNReal.ofReal (4 * Pc C) =
    ∫⁻ x, ∫⁻ y, ∫⁻ t, ENNReal.ofReal (maxLik C !₂[x, y, t]) ∂g₁ ∂g₁ ∂g₁ := by
  have hm : Measurable fun p : ℝ × ℝ × ℝ => (!₂[p.1, p.2.1, p.2.2] : Euc 3) := by
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hf : Measurable fun z : Euc 3 => ENNReal.ofReal (maxLik C z) := (continuous_maxLik C).measurable.ennreal_ofReal
  have h1 : 4 * Pc C = ∫ z, maxLik C z ∂stdGaussian (Euc 3) := by unfold Pc; push_cast; ring
  rw [h1, ofReal_integral_eq_lintegral_ofReal (integrable_maxLik C) (Eventually.of_forall fun z => (maxLik_pos C z).le),
    ← map_triple, lintegral_map hf hm]
  refine (lintegral_prod _ (hf.comp hm).aemeasurable).trans (lintegral_congr fun x => ?_)
  exact lintegral_prod _ ((hf.comp hm).comp measurable_prodMk_left).aemeasurable

lemma lintegral_main {b : ℝ} (hb : 0 ≤ b) (h : ℝ) :
    ∫⁻ x, ∫⁻ y, ∫⁻ t, ENNReal.ofReal (exp (b * |x| + b * |y| + h * t - (b ^ 2 + h ^ 2 / 2))) ∂g₁ ∂g₁ ∂g₁ =
      ENNReal.ofReal ((2 * Phi b) ^ 2) := by
  have e : ∀ x y t : ℝ, ENNReal.ofReal (exp (b * |x| + b * |y| + h * t - (b ^ 2 + h ^ 2 / 2))) =
      ENNReal.ofReal (exp (b * |x| - b ^ 2 / 2)) * (ENNReal.ofReal (exp (b * |y| - b ^ 2 / 2)) * ENNReal.ofReal (exp (h * t - h ^ 2 / 2))) := fun x y t => by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add]
    congr 2; ring
  simp_rw [e]
  have m1 : Measurable fun y : ℝ => ENNReal.ofReal (exp (b * |y| - b ^ 2 / 2)) := by fun_prop
  have m2 : Measurable fun y : ℝ => ENNReal.ofReal (exp (h * y - h ^ 2 / 2)) := by fun_prop
  simp_rw [lintegral_const_mul _ (m2.const_mul _), lintegral_const_mul _ m2, lintegral_tilt, mul_one,
    lintegral_const_mul _ m1, lintegral_mul_const _ m1, lintegral_fold hb]
  rw [← ENNReal.ofReal_mul (mul_nonneg two_pos.le (Phi_nonneg b)), sq]

lemma triple_meas {f : ℝ × ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) : (∀ x y, Measurable fun t => f (x, y, t)) ∧
    (∀ x, Measurable fun y => ∫⁻ t, f (x, y, t) ∂g₁) ∧ Measurable fun x => ∫⁻ y, ∫⁻ t, f (x, y, t) ∂g₁ ∂g₁ := by
  have a : Measurable fun q : ℝ × ℝ => ∫⁻ t, f (q.1, q.2, t) ∂g₁ :=
    Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × ℝ => f (q.1.1, q.1.2, q.2))
      (hf.comp (show Measurable fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2) by fun_prop))
  exact ⟨fun x y => hf.comp (show Measurable fun t : ℝ => (x, y, t) by fun_prop),
    fun x => a.comp measurable_prodMk_left, Measurable.lintegral_prod_right' a⟩

lemma triple_add {f g : ℝ × ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ∫⁻ y, ∫⁻ t, (f (x, y, t) + g (x, y, t)) ∂g₁ ∂g₁ ∂g₁ =
      ∫⁻ x, ∫⁻ y, ∫⁻ t, f (x, y, t) ∂g₁ ∂g₁ ∂g₁ + ∫⁻ x, ∫⁻ y, ∫⁻ t, g (x, y, t) ∂g₁ ∂g₁ ∂g₁ := by
  obtain ⟨a1, a2, a3⟩ := triple_meas hf
  rw [← lintegral_add_left a3]
  refine lintegral_congr fun x => ?_
  rw [← lintegral_add_left (a2 x)]
  exact lintegral_congr fun y => lintegral_add_left (a1 x y) _

attribute [local irreducible] gk sg2 maxLik lift4

lemma gain_eq (b h : ℝ) : gain b h = ∫⁻ x, ∫⁻ y, ∫⁻ t, ENNReal.ofReal (gk b h x y t) ∂g₁ ∂g₁ ∂g₁ := by
  have hg := (measurable_gk b h).ennreal_ofReal
  rw [gain, lintegral_prod _ hg.aemeasurable]
  exact lintegral_congr fun x => lintegral_prod _ (hg.comp measurable_prodMk_left).aemeasurable

lemma gain_eq' (b h : ℝ) : gain b h = ∫⁻ x, ∫⁻ y, ∫⁻ t, ENNReal.ofReal (gk b h y x t) ∂g₁ ∂g₁ ∂g₁ := by
  have hg := (measurable_gk b h).ennreal_ofReal
  have hm : Measurable fun q : ℝ × ℝ => ∫⁻ t, ENNReal.ofReal (gk b h q.1 q.2 t) ∂g₁ :=
    Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × ℝ => ENNReal.ofReal (gk b h q.1.1 q.1.2 q.2))
      (hg.comp (show Measurable fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2) by fun_prop))
  rw [gain_eq]
  exact lintegral_lintegral_swap hm.aemeasurable

/-- Lower bound for the lifted square. -/
theorem lifted_lower {b : ℝ} (hb : 0 ≤ b) (h : ℝ) :
    ENNReal.ofReal ((2 * Phi b) ^ 2) + 2 * gain b h ≤ ENNReal.ofReal (4 * Pc (lift4 b h)) := by
  have hg : Measurable fun p : ℝ × ℝ × ℝ => ENNReal.ofReal (gk b h p.1 p.2.1 p.2.2) := (measurable_gk b h).ennreal_ofReal
  have hgs : Measurable fun p : ℝ × ℝ × ℝ => ENNReal.ofReal (gk b h p.2.1 p.1 p.2.2) :=
    hg.comp (show Measurable fun p : ℝ × ℝ × ℝ => (p.2.1, p.1, p.2.2) by fun_prop)
  have hE : Measurable fun p : ℝ × ℝ × ℝ => ENNReal.ofReal (exp (b * |p.1| + b * |p.2.1| + h * p.2.2 - (b ^ 2 + h ^ 2 / 2))) := by fun_prop
  have e : ENNReal.ofReal ((2 * Phi b) ^ 2) + 2 * gain b h = ∫⁻ x, ∫⁻ y, ∫⁻ t,
      (ENNReal.ofReal (exp (b * |x| + b * |y| + h * t - (b ^ 2 + h ^ 2 / 2))) +
        (ENNReal.ofReal (gk b h x y t) + ENNReal.ofReal (gk b h y x t))) ∂g₁ ∂g₁ ∂g₁ := by
    rw [triple_add (f := fun p => ENNReal.ofReal (exp (b * |p.1| + b * |p.2.1| + h * p.2.2 - (b ^ 2 + h ^ 2 / 2))))
        (g := fun p => ENNReal.ofReal (gk b h p.1 p.2.1 p.2.2) + ENNReal.ofReal (gk b h p.2.1 p.1 p.2.2)) hE,
      triple_add (f := fun p => ENNReal.ofReal (gk b h p.1 p.2.1 p.2.2)) (g := fun p => ENNReal.ofReal (gk b h p.2.1 p.1 p.2.2)) hg,
      lintegral_main hb h, ← gain_eq, ← gain_eq', two_mul (gain b h)]
  rw [e, four_Pc]
  refine lintegral_mono fun x => lintegral_mono fun y => ?_
  have m := (triple_meas (hE.add (hg.add hgs))).1 x y
  refine (lintegral_sign (sg2_cases x y) m).symm.le.trans (lintegral_mono fun t => ?_)
  simp only [Pi.add_apply]
  rw [← ENNReal.ofReal_add (gk_nonneg _ _ _ _ _) (gk_nonneg _ _ _ _ _), ← ENNReal.ofReal_add (exp_pos _).le
    (add_nonneg (gk_nonneg _ _ _ _ _) (gk_nonneg _ _ _ _ _))]
  exact ENNReal.ofReal_le_ofReal (by rw [← add_assoc]; exact lift_lower b h x y t)

attribute [local semireducible] gk sg2 maxLik lift4

/-- The flat square. -/
lemma Pc_sq4 {r : ℝ} (hr : 0 ≤ r) : Pc (sq4 r) ≤ Phi r ^ 2 := by
  let ι : Euc 2 →ₗᵢ[ℝ] Euc 3 :=
    { toFun := fun v => !₂[v 0, v 1, 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun s v => by ext i; fin_cases i <;> simp
      norm_map' := fun v => by
        have : ‖(!₂[v 0, v 1, 0] : Euc 3)‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]; simp
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this }
  have h1 : Pc (lift4 r 0) = Pc (sq4 r) := by
    rw [← Pc_isometry ι 0 (fun x => inner_zero_left _) (sq4 r)]
    congr 1; funext m; rw [zero_add]
    show _ = !₂[sq4 r m 0, sq4 r m 1, 0]
    ext i; fin_cases i <;> simp [lift4, sq4]
  have h2 : ENNReal.ofReal (4 * Pc (lift4 r 0)) ≤ ENNReal.ofReal ((2 * Phi r) ^ 2) := by
    rw [four_Pc, ← lintegral_main hr 0]
    refine lintegral_mono fun x => lintegral_mono fun y => lintegral_mono fun t => ENNReal.ofReal_le_ofReal (maxLik_le fun m => ?_)
    rw [lik_lift4, exp_le_exp]
    have s1 : sgn₁ m * x ≤ |x| := by fin_cases m <;> simp [sgn₁, le_abs_self, neg_le_abs]
    have s2 : sgn₂ m * y ≤ |y| := by fin_cases m <;> simp [sgn₂, le_abs_self, neg_le_abs]
    nlinarith [mul_le_mul_of_nonneg_left s1 hr, mul_le_mul_of_nonneg_left s2 hr]
  have h3 := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 h2
  rw [h1] at h3; linarith

/-- Area of the tent `(-2r|s| - 2t)⁺`. -/
lemma lintegral_tent {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ENNReal.ofReal (2 * max 0 (-t) ^ 2 / r) ≤ ∫⁻ s : ℝ, ENNReal.ofReal (max 0 (-(2 * r * |s|) - 2 * t)) := by
  rcases le_or_gt 0 t with ht | ht
  · rw [max_eq_left (by linarith)]; simp
  rw [max_eq_right (by linarith)]
  set T := -t / r
  have hT : 0 < T := div_pos (by linarith) hr
  have hTr : T * r = -t := div_mul_cancel₀ _ hr.ne'
  have half : ∀ f : ℝ → ℝ, Continuous f → (∀ s ∈ Set.Ioc 0 T, 0 ≤ f s) → ∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal (f s) = ENNReal.ofReal (∫ s in (0:ℝ)..T, f s) := fun f hf h0 => by
    rw [intervalIntegral.integral_of_le hT.le, ofReal_integral_eq_lintegral_ofReal
      ((hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self) ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall h0))]
  have hi : ∫ s in (0:ℝ)..T, (-(2 * r * s) - 2 * t) = t ^ 2 / r := by
    have : ∀ s : ℝ, -(2 * r * s) - 2 * t = (-(2 * r)) * s + (-(2 * t)) := fun s => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_add ((show Continuous fun s : ℝ => -(2 * r) * s by fun_prop).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
    have e1 : T = -t / r := rfl
    rw [e1]; field_simp; ring
  have hs0 : ∀ s ∈ Set.Ioc 0 T, 0 ≤ -(2 * r * s) - 2 * t := fun s hs => by nlinarith [hs.2]
  have h1 := half (fun s => -(2 * r * s) - 2 * t) (by fun_prop) hs0
  rw [hi] at h1
  let f : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (max 0 (-(2 * r * |s|) - 2 * t))
  have p1 : ENNReal.ofReal (t ^ 2 / r) ≤ ∫⁻ s in Set.Ioi 0, f s := by
    rw [← h1]
    refine (setLIntegral_mono' measurableSet_Ioc fun s hs => ?_).trans (lintegral_mono_set Set.Ioc_subset_Ioi_self)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_of_pos hs.1]; exact le_max_right _ _
  have p2 : ∫⁻ s in Set.Iio 0, f s = ∫⁻ s in Set.Ioi 0, f s := by
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding f (Set.Ioi 0)
    rw [← this]
    have e : (Neg.neg ⁻¹' Set.Ioi (0:ℝ)) = Set.Iio 0 := by ext; simp
    rw [e]; simp only [f, abs_neg]
  calc ENNReal.ofReal (2 * (-t) ^ 2 / r) = ENNReal.ofReal (t ^ 2 / r) + ENNReal.ofReal (t ^ 2 / r) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    _ ≤ (∫⁻ s in Set.Iio 0, f s) + ∫⁻ s in Set.Ioi 0, f s := by rw [p2]; gcongr
    _ = ∫⁻ s in Set.Iio 0 ∪ Set.Ioi 0, f s := (lintegral_union measurableSet_Ioi
        (Set.disjoint_left.2 fun x h h' => lt_asymm (Set.mem_Iio.1 h) h')).symm
    _ ≤ ∫⁻ s, f s := setLIntegral_le_lintegral _ _

lemma lintegral_half_sq {r : ℝ} (hr : 0 < r) : ∫⁻ t, ENNReal.ofReal (2 * max 0 (-t) ^ 2 / r) ∂g₁ = ENNReal.ofReal (1 / r) := by
  set I := ∫⁻ t, ENNReal.ofReal (2 * max 0 (-t) ^ 2 / r) ∂g₁
  have m : Measurable fun t : ℝ => ENNReal.ofReal (2 * max 0 (-t) ^ 2 / r) := by fun_prop
  have h1 : I = ∫⁻ t, ENNReal.ofReal (2 * max 0 t ^ 2 / r) ∂g₁ := by
    rw [← lintegral_sign (.inr rfl) (f := fun t => ENNReal.ofReal (2 * max 0 t ^ 2 / r)) (by fun_prop)]
    simp only [I, neg_mul, one_mul]
  have h2 : I + I = ENNReal.ofReal (2 / r) := by
    nth_rw 2 [h1]
    rw [← lintegral_add_left m]
    have e : ∀ t : ℝ, ENNReal.ofReal (2 * max 0 (-t) ^ 2 / r) + ENNReal.ofReal (2 * max 0 t ^ 2 / r) = ENNReal.ofReal (2 / r * t ^ 2) := fun t => by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1
      rcases le_total 0 t with h | h
      · rw [max_eq_left (by linarith), max_eq_right h]; ring
      · rw [max_eq_right (by linarith), max_eq_left h]; ring
    simp_rw [e]
    have hL : MemLp (id : ℝ → ℝ) 2 g₁ := memLp_id_gaussianReal 2
    have hv : ∫ t, t ^ 2 ∂g₁ = 1 := by
      have := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_sub hL] at this
      simpa using this
    have hi : Integrable (fun t : ℝ => 2 / r * t ^ 2) g₁ := hL.integrable_sq.const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun t => by positivity),
      integral_const_mul, hv, mul_one]
  have h3 : ENNReal.ofReal (1 / r) + ENNReal.ofReal (1 / r) = ENNReal.ofReal (2 / r) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  rw [← h3, ← two_mul, ← two_mul] at h2
  exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 h2

end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
