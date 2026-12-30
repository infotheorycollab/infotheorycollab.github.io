import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.UniformShape

/-!
# Theorem 3, lower bound: small regular polygons

If all signals lie in a disk of radius `r < 1`, the gap is strictly convex, so every contact of the
hull is a vertex.  For the regular `m`-gon the uniform law on the vertices is optimal and all `m`
vertices are contacts.
-/

open Filter Topology Metric Set MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport.Uniform

open Noise

section Convex

variable {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {R r : ℝ}

/-- Midpoint bound for `log M`: its Hessian is at most `r²`. -/
lemma lg_mid (hμ : Bal μ R) (hr : 0 < r) (h2 : ∀ᵐ x ∂μ, dot x x ≤ r ^ 2) (y : ℝ × ℝ) {h : ℝ × ℝ}
    (hh : h ≠ 0) : pl.lg μ (y + h) + pl.lg μ (y - h) ≤ 2 * pl.lg μ y + r ^ 2 * dot h h := by
  have hq : 0 < dot h h := by simpa [pl_ip] using pl.pos h hh
  set B := √(r ^ 2 * dot h h) with hB
  have hB0 : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have hB2 : B ^ 2 = r ^ 2 * dot h h := Real.sq_sqrt (by positivity)
  set t : ℝ × ℝ → ℝ := fun x => dot x h / B with ht
  have htc : Continuous t := by unfold t dot; fun_prop
  have ht1 : ∀ᵐ x ∂μ, |t x| ≤ 1 := by
    filter_upwards [h2] with x hx
    rw [ht]; simp only []
    rw [abs_div, abs_of_pos hB0, div_le_one hB0]
    refine Real.abs_le_sqrt ?_
    have cs : dot x h ^ 2 ≤ dot x x * dot h h := by
      unfold dot; nlinarith [sq_nonneg (x.1 * h.2 - x.2 * h.1)]
    exact cs.trans (mul_le_mul_of_nonneg_right hx hq.le)
  have hi := mn_int (N := pl) hμ y
  have hit : Integrable (fun x => t x * Real.exp (pl.den x y)) μ := by
    refine hi.mono' (htc.mul (cont_exp y)).aestronglyMeasurable ?_
    filter_upwards [ht1] with x hx
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
    exact mul_le_of_le_one_left (Real.exp_nonneg _) hx
  set A := pl.Mn μ y with hA
  set T := ∫ x, t x * Real.exp (pl.den x y) ∂μ with hT
  have key : ∀ e : ℝ, |e| = 1 → pl.Mn μ (y + e • h) ≤ Real.cosh B * A + e * (Real.sinh B * T) := by
    intro e he
    have e1 : Real.cosh B * A + e * (Real.sinh B * T) =
        ∫ x, (Real.cosh B * Real.exp (pl.den x y) +
          e * (Real.sinh B * (t x * Real.exp (pl.den x y)))) ∂μ := by
      rw [integral_add (hi.const_mul _) ((hit.const_mul _).const_mul _), integral_const_mul,
        integral_const_mul, integral_const_mul]; rfl
    rw [e1, Mn]
    refine integral_mono_ae (mn_int hμ _)
      ((hi.const_mul _).add ((hit.const_mul _).const_mul _)) ?_
    filter_upwards [ht1] with x hx
    have h3 : pl.den x (y + e • h) = pl.den x y + (e * t x) * B := by
      have : t x * B = dot x h := div_mul_cancel₀ _ hB0.ne'
      rw [mul_assoc, this]
      simp only [den, pl_ip, dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]; ring
    have h4 := Real.exp_mul_le_cosh_add_mul_sinh (t := e * t x)
      (by rw [abs_mul, he, one_mul]; exact hx) B
    show Real.exp (pl.den x (y + e • h)) ≤ Real.cosh B * Real.exp (pl.den x y) +
          e * (Real.sinh B * (t x * Real.exp (pl.den x y)))
    rw [h3, Real.exp_add]
    have := mul_le_mul_of_nonneg_left h4 (Real.exp_nonneg (pl.den x y))
    linarith
  have k1 := key 1 (by simp)
  have k2 := key (-1) (by simp)
  rw [one_smul] at k1
  rw [neg_one_smul, ← sub_eq_add_neg] at k2
  have p1 := mn_pos (N := pl) hμ (y + h)
  have p2 := mn_pos (N := pl) hμ (y - h)
  have p0 : 0 < A := mn_pos (N := pl) hμ y
  have hprod : pl.Mn μ (y + h) * pl.Mn μ (y - h) ≤ Real.exp (B ^ 2) * A ^ 2 := by
    have hc : Real.cosh B ^ 2 ≤ Real.exp (B ^ 2) := by
      have h5 := Real.cosh_le_exp_half_sq B
      calc Real.cosh B ^ 2 ≤ Real.exp (B ^ 2 / 2) ^ 2 := by
            have := Real.cosh_pos B
            gcongr
        _ = Real.exp (B ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc _ ≤ (Real.cosh B * A + 1 * (Real.sinh B * T)) * (Real.cosh B * A + -1 * (Real.sinh B * T)) :=
          mul_le_mul k1 k2 p2.le (p1.le.trans k1)
      _ ≤ Real.cosh B ^ 2 * A ^ 2 := by nlinarith [sq_nonneg (Real.sinh B * T)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg A)
  have hl := Real.log_le_log (mul_pos p1 p2) hprod
  rw [Real.log_mul p1.ne' p2.ne', Real.log_mul (Real.exp_pos _).ne' (pow_pos p0 2).ne',
    Real.log_exp, Real.log_pow, hB2] at hl
  simp only [Noise.lg]
  push_cast at hl
  linarith

/-- **Strict midpoint convexity of the gap** for signals in a disk of radius less than one. -/
lemma gap_mid (hμ : Bal μ R) (hr : 0 < r) (hr1 : r < 1) (h2 : ∀ᵐ x ∂μ, dot x x ≤ r ^ 2)
    (s : ℝ × ℝ) {h : ℝ × ℝ} (hh : h ≠ 0) :
    2 * pl.gap μ s < pl.gap μ (s + h) + pl.gap μ (s - h) := by
  have hq : 0 < dot h h := by simpa [pl_ip] using pl.pos h hh
  have i1 := lg_shift_int (N := pl) hμ (s + h)
  have i2 := lg_shift_int (N := pl) hμ (s - h)
  have i0 := lg_shift_int (N := pl) hμ s
  have hle : ∫ z, (pl.lg μ (s + h + z) + pl.lg μ (s - h + z)) ∂pl.γ ≤
      ∫ z, (2 * pl.lg μ (s + z) + r ^ 2 * dot h h) ∂pl.γ := by
    refine integral_mono (i1.add i2) ((i0.const_mul 2).add (integrable_const _)) fun z => ?_
    have := lg_mid hμ hr h2 (s + z) hh
    show pl.lg μ (s + h + z) + pl.lg μ (s - h + z) ≤ _
    rwa [show s + h + z = s + z + h by abel, show s - h + z = s + z - h by abel]
  rw [integral_add i1 i2, integral_add (i0.const_mul 2) (integrable_const _),
    integral_const_mul] at hle
  simp only [integral_const, probReal_univ, one_smul] at hle
  have hid : pl.ip (s + h) (s + h) + pl.ip (s - h) (s - h) = 2 * pl.ip s s + 2 * dot h h := by
    simp only [pl_ip, dot, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]; ring
  have hr2 : r ^ 2 * dot h h < 1 * dot h h := by
    refine mul_lt_mul_of_pos_right ?_ hq
    nlinarith
  rw [gap_eq hμ, gap_eq hμ, gap_eq hμ, Dv, Dv, Dv]
  linarith

/-- A maximum of a strictly midpoint convex function over a hull is attained only at generators. -/
lemma max_vertex {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hf : ∀ s h, h ≠ 0 → 2 * f s < f (s + h) + f (s - h)) {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ S)
    (hmax : ∀ y ∈ convexHull ℝ S, f y ≤ f x) : x ∈ S := by
  refine extremePoints_convexHull_subset (mem_extremePoints_iff_left.mpr ⟨hx, ?_⟩)
  intro a ha b hb hab
  by_contra hne
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hab
  have hne' : a - b ≠ 0 := fun h0 => hne (by
    rw [sub_eq_zero.mp h0, ← add_smul, hpq, one_smul])
  set ε := min p q with hε
  have hε0 : 0 < ε := lt_min hp hq
  have hcv := convex_convexHull ℝ S
  have h1 : p • a + q • b + ε • (a - b) ∈ convexHull ℝ S := by
    have := hcv ha hb (a := p + ε) (b := q - ε) (by positivity)
      (sub_nonneg.mpr (min_le_right _ _)) (by linarith)
    convert this using 1; module
  have h2 : p • a + q • b - ε • (a - b) ∈ convexHull ℝ S := by
    have := hcv ha hb (a := p - ε) (b := q + ε) (sub_nonneg.mpr (min_le_left _ _))
      (by positivity) (by linarith)
    convert this using 1; module
  have h3 := hf (p • a + q • b) (ε • (a - b)) (smul_ne_zero hε0.ne' hne')
  linarith [hmax _ h1, hmax _ h2]

end Convex

/-! ### Rotations -/

/-- Rotation by the angle `θ`. -/
noncomputable def rot (θ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * x.1 - Real.sin θ * x.2, Real.sin θ * x.1 + Real.cos θ * x.2)

lemma continuous_rot (θ : ℝ) : Continuous (rot θ) := by unfold rot; fun_prop

lemma rot_add (θ : ℝ) (x y : ℝ × ℝ) : rot θ (x + y) = rot θ x + rot θ y := by
  simp only [rot, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
  refine Prod.ext ?_ ?_ <;> simp only [] <;> ring

lemma rot_dot (θ : ℝ) (x y : ℝ × ℝ) : dot (rot θ x) (rot θ y) = dot x y := by
  simp only [rot, dot]
  linear_combination (x.1 * y.1 + x.2 * y.2) * Real.sin_sq_add_cos_sq θ

lemma rot_map (θ : ℝ) : (volume : Measure (ℝ × ℝ)).map (rot θ) = volume := by
  have hdet := det_fderivPolarCoordSymm (1, θ)
  set L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := (fderivPolarCoordSymm (1, θ)).toLinearMap with hL
  have hd : LinearMap.det L = 1 := hdet
  have e : rot θ = L := by
    funext x
    simp only [hL, fderivPolarCoordSymm, rot]
    simp [Matrix.toLin_finTwoProd_apply, neg_mul, sub_eq_add_neg]
  rw [e, Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by rw [hd]; exact one_ne_zero), hd]
  simp

lemma int_pl (f : ℝ × ℝ → ℝ) : ∫ z, f z ∂pl.γ = ∫ z, (2 * Real.pi)⁻¹ * g2 z * f z := by
  have hm : Measurable fun y : ℝ × ℝ => ENNReal.ofReal ((2 * Real.pi)⁻¹ * g2 y) :=
    (continuous_const.mul continuous_g2).measurable.ennreal_ofReal
  rw [pl_dens, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (g2_pos y).le)]

/-- The noise is isotropic. -/
lemma int_rot {f : ℝ × ℝ → ℝ} (hf : Continuous f) (θ : ℝ) :
    ∫ z, f (rot θ z) ∂pl.γ = ∫ z, f z ∂pl.γ := by
  have hg : Continuous fun z => (2 * Real.pi)⁻¹ * g2 z * f z :=
    (continuous_const.mul continuous_g2).mul hf
  rw [int_pl, int_pl f]
  conv_rhs => rw [← rot_map θ, integral_map (continuous_rot θ).aemeasurable hg.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have h1 : g2 (rot θ z) = g2 z := by
    have := rot_dot θ z z
    unfold g2
    congr 2
    simp only [dot] at this
    linarith
  simp only [h1]

section Inv

variable {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {R : ℝ}

/-- The relative entropies of a rotation invariant law are rotation invariant. -/
lemma dv_rot (hμ : Bal μ R) {θ : ℝ}
    (hinv : ∀ f : ℝ × ℝ → ℝ, Continuous f → ∫ x, f (rot θ x) ∂μ = ∫ x, f x ∂μ) (s : ℝ × ℝ) :
    pl.Dv μ (rot θ s) = pl.Dv μ s := by
  have h1 : ∀ y, pl.lg μ (rot θ y) = pl.lg μ y := fun y => by
    have : pl.Mn μ (rot θ y) = pl.Mn μ y := by
      rw [Mn, Mn, ← hinv _ (cont_exp (rot θ y))]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [den, pl_ip, rot_dot]
    rw [Noise.lg, Noise.lg, this]
  have h2 : ∫ z, pl.lg μ (rot θ s + z) ∂pl.γ = ∫ z, pl.lg μ (s + z) ∂pl.γ := by
    have hc : Continuous fun z => pl.lg μ (rot θ s + z) := (lg_cont hμ).comp (by fun_prop)
    rw [← int_rot hc θ]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show pl.lg μ (rot θ s + rot θ z) = _
    rw [← rot_add, h1]
  rw [Dv, Dv, h2, pl_ip, pl_ip, rot_dot]

end Inv

/-! ### The regular polygon -/

section Polygon

variable (m : ℕ) (r : ℝ)

/-- Vertices of the regular `m`-gon of circumradius `r`. -/
noncomputable def vx (j : ℕ) : ℝ × ℝ :=
  (r * Real.cos (j * (2 * Real.pi / m)), r * Real.sin (j * (2 * Real.pi / m)))

/-- The uniform law on the vertices. -/
noncomputable def vlaw : Measure (ℝ × ℝ) :=
  ∑ j ∈ Finset.range m, (m : ℝ≥0∞)⁻¹ • Measure.dirac (vx m r j)

variable {m r}

lemma vx_succ (j : ℕ) : rot (2 * Real.pi / m) (vx m r j) = vx m r (j + 1) := by
  simp only [rot, vx, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.cos_add, Real.sin_add]
  refine Prod.ext ?_ ?_ <;> simp only [] <;> ring

lemma vx_top (hm : m ≠ 0) : vx m r m = vx m r 0 := by
  have h : (m : ℝ) * (2 * Real.pi / m) = 2 * Real.pi := by field_simp
  simp [vx, h]

lemma vx_dot (j : ℕ) : dot (vx m r j) (vx m r j) = r ^ 2 := by
  simp only [dot, vx]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (j * (2 * Real.pi / m))

lemma vx_inj (hm : m ≠ 0) (hr : 0 < r) : Set.InjOn (vx m r) (Finset.range m) := by
  intro i hi j hj hij
  have hi' : i < m := by simpa using hi
  have hj' : j < m := by simpa using hj
  have hp := Complex.isPrimitiveRoot_exp m hm
  refine hp.pow_inj hi' hj' ?_
  have e : ∀ k : ℕ, Complex.exp (2 * Real.pi * Complex.I / m) ^ k =
      (Real.cos (k * (2 * Real.pi / m)) : ℂ) + (Real.sin (k * (2 * Real.pi / m)) : ℂ) * Complex.I :=
    fun k => by
      rw [← Complex.exp_nat_mul, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
      congr 1; push_cast; ring
  simp only [vx, Prod.mk.injEq] at hij
  rw [e, e, mul_left_cancel₀ hr.ne' hij.1, mul_left_cancel₀ hr.ne' hij.2]

lemma vlaw_prob (hm : m ≠ 0) : IsProbabilityMeasure (vlaw m r) := ⟨by
  rw [vlaw, FunLike.coe_sum, Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hm) (ENNReal.natCast_ne_top m)⟩

lemma vlaw_int (f : ℝ × ℝ → ℝ) :
    ∫ x, f x ∂vlaw m r = ∑ j ∈ Finset.range m, (m : ℝ)⁻¹ * f (vx m r j) := by
  by_cases hm : m = 0
  · subst hm; simp [vlaw]
  have hc : (m : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by exact_mod_cast hm)
  rw [vlaw, integral_finsetSum_measure fun j _ =>
    (integrable_dirac (by simp)).smul_measure hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure, integral_dirac]; simp

lemma vlaw_inv (hm : m ≠ 0) (f : ℝ × ℝ → ℝ) :
    ∫ x, f (rot (2 * Real.pi / m) x) ∂vlaw m r = ∫ x, f x ∂vlaw m r := by
  rw [vlaw_int, vlaw_int]
  simp only [vx_succ]
  have h1 := Finset.sum_range_succ (fun j => (m : ℝ)⁻¹ * f (vx m r j)) m
  have h2 := Finset.sum_range_succ' (fun j => (m : ℝ)⁻¹ * f (vx m r j)) m
  rw [vx_top hm] at h1
  linarith

/-- The set of vertices. -/
noncomputable def vset (m : ℕ) (r : ℝ) : Finset (ℝ × ℝ) := (Finset.range m).image (vx m r)

lemma vlaw_supp : vlaw m r (vset m r : Set (ℝ × ℝ))ᶜ = 0 := by
  have hms : MeasurableSet (vset m r : Set (ℝ × ℝ))ᶜ := (vset m r).measurableSet.compl
  rw [vlaw, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  have : vx m r j ∈ (vset m r : Set (ℝ × ℝ)) := by
    exact_mod_cast Finset.mem_image_of_mem _ hj
  simp [this]

/-- **The regular `m`-gon of circumradius `r < 1`**: the uniform law on the vertices is optimal and
the contacts are exactly the vertices. -/
theorem regular_polygon (hm : m ≠ 0) (hr : 0 < r) (hr1 : r < 1) :
    pl.IsOpt (convexHull ℝ (vset m r : Set (ℝ × ℝ))) (vlaw m r) ∧
      pl.contacts (convexHull ℝ (vset m r : Set (ℝ × ℝ))) (vlaw m r) = vset m r := by
  haveI := vlaw_prob (r := r) hm
  have hKc : IsCompact (convexHull ℝ (vset m r : Set (ℝ × ℝ))) :=
    isCompact_hull (vset m r).finite_toSet.isCompact
  obtain ⟨R, hR⟩ := hKc.isBounded.exists_norm_le
  have hsub := subset_convexHull ℝ (vset m r : Set (ℝ × ℝ))
  have h0 : vlaw m r (convexHull ℝ (vset m r : Set (ℝ × ℝ)))ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hsub) vlaw_supp
  have hμ := bal_of_supp hR h0
  have h2 : ∀ᵐ x ∂vlaw m r, dot x x ≤ r ^ 2 := by
    have : ∀ᵐ x ∂vlaw m r, x ∈ (vset m r : Set (ℝ × ℝ)) := by rw [ae_iff]; exact vlaw_supp
    filter_upwards [this] with x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact (vx_dot j).le
  have hdv : ∀ j, pl.Dv (vlaw m r) (vx m r j) = pl.Dv (vlaw m r) (vx m r 0) := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [← vx_succ, dv_rot hμ (fun f _ => vlaw_inv hm f), ih]
  have hz : ∀ x ∈ (vset m r : Set (ℝ × ℝ)), pl.gap (vlaw m r) x = 0 := fun x hx => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    rw [gap_eq hμ, vlaw_int]
    simp only [hdv, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hm', one_mul, sub_self]
  have hmid : ∀ s h, h ≠ 0 → 2 * pl.gap (vlaw m r) s <
      pl.gap (vlaw m r) (s + h) + pl.gap (vlaw m r) (s - h) := fun s h hh =>
    gap_mid hμ hr hr1 h2 s hh
  have hle : ∀ x ∈ convexHull ℝ (vset m r : Set (ℝ × ℝ)), pl.gap (vlaw m r) x ≤ 0 := by
    have hne : (convexHull ℝ (vset m r : Set (ℝ × ℝ))).Nonempty :=
      ⟨vx m r 0, hsub (by
        exact_mod_cast Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.pos_of_ne_zero hm)))⟩
    obtain ⟨x₀, hx₀, hmax⟩ := hKc.exists_isMaxOn hne (gap_cont (N := pl) hμ).continuousOn
    intro x hx
    rw [← hz x₀ (max_vertex hmid hx₀ fun y hy => hmax hy)]
    exact hmax hx
  refine ⟨opt_of_gap hR h0 hle, Subset.antisymm ?_ fun x hx => ⟨hsub hx, hz x hx⟩⟩
  rintro x ⟨hx, hx0⟩
  exact max_vertex hmid hx fun y hy => by rw [hx0]; exact hle y hy

lemma vset_card (hm : m ≠ 0) (hr : 0 < r) : (vset m r).card = m := by
  rw [vset, Finset.card_image_of_injOn (vx_inj hm hr), Finset.card_range]

lemma polygon_mem {D : ℝ} (hm : m ≠ 0) (hr : 0 < r) (hD : 2 * r ≤ D) :
    PolyHull D m (convexHull ℝ (vset m r : Set (ℝ × ℝ))) := by
  have hc := vset_card hm hr
  refine ⟨vset m r, Finset.card_pos.mp (by rw [hc]; exact Nat.pos_of_ne_zero hm), hc.le, rfl, ?_⟩
  have hball : convexHull ℝ (vset m r : Set (ℝ × ℝ)) ⊆
      (WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ)) ⁻¹' closedBall 0 r := by
    refine convexHull_min ?_ ((convex_closedBall _ _).is_linear_preimage
      ⟨fun a b => rfl, fun c a => rfl⟩)
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    rw [mem_preimage, mem_closedBall, show (0 : WithLp 2 (ℝ × ℝ)) = WithLp.toLp 2 0 from rfl,
      toLp_dist]
    have := vx_dot (m := m) (r := r) j
    simp only [dot] at this
    refine (Real.sqrt_le_sqrt (le_of_eq ?_)).trans (Real.sqrt_sq hr.le).le
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
    linarith
  exact (diam_mono (image_subset_iff.mpr hball) isBounded_closedBall).trans
    ((diam_closedBall hr.le).trans hD)

end Polygon

end InfoTheory.PaperProofs.PolygonalGaussianSupport.Uniform
