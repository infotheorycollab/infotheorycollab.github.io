import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Tame

/-! The single-user problem: continuity, strict monotonicity in energy, optimal constellations. -/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
open MeasureTheory ProbabilityTheory Real InnerProductSpace Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
open DeletionSubstitutionLoss
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {M : ℕ}

instance stdGaussian_openPos : (stdGaussian F).IsOpenPosMeasure := by
  have h1 : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  have hc : Continuous fun x : Fin (Module.finrank ℝ F) → ℝ => ∑ i, x i • stdOrthonormalBasis ℝ F i := by
    fun_prop
  have hs : Function.Surjective
      fun x : Fin (Module.finrank ℝ F) → ℝ => ∑ i, x i • stdOrthonormalBasis ℝ F i := fun y =>
    ⟨fun i => (stdOrthonormalBasis ℝ F).repr y i, (stdOrthonormalBasis ℝ F).sum_repr y⟩
  exact hc.isOpenPosMeasure_map hs

lemma integral_pos_of_pos {f : F → ℝ} (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x)
    (hi : Integrable f (stdGaussian F)) {x : F} (hx : 0 < f x) : 0 < ∫ z, f z ∂stdGaussian F := by
  rw [integral_pos_iff_support_of_nonneg h0 hi]
  exact (isOpen_ne_fun hf continuous_const).measure_pos _ ⟨x, hx.ne'⟩

lemma map_mix {s r : ℝ} (h : s ^ 2 + r ^ 2 = 1) :
    ((stdGaussian F).prod (stdGaussian F)).map (fun p => s • p.1 + r • p.2) = stdGaussian F := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have : ∀ p : F × F, Complex.exp (⟪s • p.1 + r • p.2, t⟫ * Complex.I) =
      Complex.exp (⟪p.1, s • t⟫ * Complex.I) * Complex.exp (⟪p.2, r • t⟫ * Complex.I) := fun p => by
    rw [← Complex.exp_add, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right]
    push_cast; ring_nf
  simp_rw [this]
  rw [integral_prod_mul (fun x => Complex.exp (⟪x, s • t⟫ * Complex.I))
    (fun x => Complex.exp (⟪x, r • t⟫ * Complex.I)), ← charFun_apply, ← charFun_apply,
    charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have e : ∀ q : ℝ, ((‖q • t‖ : ℝ) : ℂ) ^ 2 = (q : ℂ) ^ 2 * (‖t‖ : ℂ) ^ 2 := fun q => by
    rw [← Complex.ofReal_pow, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; push_cast; ring
  rw [e, e]
  have h' : (s : ℂ) ^ 2 + (r : ℂ) ^ 2 = 1 := by exact_mod_cast h
  linear_combination (-(‖t‖ : ℂ) ^ 2 / 2) * h'

lemma integrable_mix {s r : ℝ} (h : s ^ 2 + r ^ 2 = 1) {g : F → ℝ} (hg : Continuous g)
    (hi : Integrable g (stdGaussian F)) :
    Integrable (fun p : F × F => g (s • p.1 + r • p.2)) ((stdGaussian F).prod (stdGaussian F)) := by
  rw [← map_mix h] at hi
  exact (integrable_map_measure hg.aestronglyMeasurable (by fun_prop)).1 hi

/-- Rotation invariance: two independent noises combine to one. -/
theorem integral_mix {s r : ℝ} (h : s ^ 2 + r ^ 2 = 1) {g : F → ℝ} (hg : Continuous g)
    (hi : Integrable g (stdGaussian F)) :
    ∫ z, ∫ z', g (s • z + r • z') ∂stdGaussian F ∂stdGaussian F = ∫ z, g z ∂stdGaussian F := by
  conv_rhs => rw [← map_mix h, integral_map (by fun_prop) hg.aestronglyMeasurable]
  exact (integral_prod _ (integrable_mix h hg hi)).symm

lemma lik_mix (a : F) {s r : ℝ} (h : s ^ 2 + r ^ 2 = 1) (z z' : F) :
    lik a (s • z + r • z') = lik (s • a) z * lik (r • a) z' := by
  simp only [lik, ← exp_add, inner_add_right, real_inner_smul_right, real_inner_smul_left,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  congr 1
  linear_combination (‖a‖ ^ 2 / 2) * h

lemma Pc_nonneg [NeZero M] (C : Fin M → F) : 0 ≤ Pc C :=
  div_nonneg (integral_nonneg fun z => (maxLik_pos C z).le) (Nat.cast_nonneg _)


/-- Shrinking a nonconstant constellation strictly lowers its success probability. -/
theorem Pc_scale_lt [NeZero M] {C : Fin M → F} {a b : Fin M} (hab : C a ≠ C b) {s : ℝ} (h0 : 0 ≤ s)
    (h1 : s < 1) : Pc (fun m => s • C m) < Pc C := by
  set r := √(1 - s ^ 2) with hr
  have hr2 : s ^ 2 + r ^ 2 = 1 := by rw [hr, sq_sqrt (by nlinarith)]; ring
  have hr0 : 0 < r := sqrt_pos.2 (by nlinarith)
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne M))
  unfold Pc
  refine div_lt_div_of_pos_right ?_ hM
  rw [← integral_mix hr2 (continuous_maxLik C) (integrable_maxLik C)]
  have hin : ∀ z, Integrable (fun z' => maxLik C (s • z + r • z')) (stdGaussian F) := by
    intro z
    refine (integrable_finsetSum Finset.univ fun m _ =>
      (integrable_lik (r • C m)).const_mul (lik (s • C m) z)).mono'
      ((continuous_maxLik C).comp (by fun_prop)).aestronglyMeasurable (.of_forall fun z' => ?_)
    rw [Real.norm_of_nonneg (maxLik_pos C _).le]
    refine (maxLik_le_sum C _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => lik_mix _ hr2 _ _))
  have key : ∀ z, maxLik (fun m => s • C m) z < ∫ z', maxLik C (s • z + r • z') ∂stdGaussian F := by
    intro z
    obtain ⟨m, hm⟩ := exists_maxLik (fun m => s • C m) z
    obtain ⟨l, hl⟩ : ∃ l, C m ≠ C l := by
      by_contra h; push Not at h; exact hab ((h a).symm.trans (h b))
    have e : maxLik (fun m => s • C m) z = ∫ z', lik (C m) (s • z + r • z') ∂stdGaussian F := by
      simp_rw [lik_mix _ hr2, integral_const_mul, integral_lik, mul_one]; exact hm.symm
    have il : Integrable (fun z' => lik (C m) (s • z + r • z')) (stdGaussian F) := by
      simp_rw [lik_mix _ hr2]; exact (integrable_lik _).const_mul _
    rw [e, ← sub_pos, ← integral_sub (hin z) il]
    refine integral_pos_of_pos (x := r⁻¹ • (C l - s • z))
      (((continuous_maxLik C).comp (by fun_prop)).sub ((continuous_lik _).comp (by fun_prop)))
      (fun z' => sub_nonneg.2 (le_maxLik C _ m)) ((hin z).sub il) ?_
    have : s • z + r • (r⁻¹ • (C l - s • z)) = C l := by
      rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]; abel
    rw [this, sub_pos]
    refine lt_of_lt_of_le ?_ (le_maxLik C (C l) l)
    have h' : lik (C l) (C l) = exp (‖C l‖ ^ 2 / 2) := by
      rw [lik, real_inner_self_eq_norm_sq]; congr 1; ring
    rw [h', lik, exp_lt_exp]
    have h1 := norm_sub_sq_real (C m) (C l)
    have h2 : 0 < ‖C m - C l‖ ^ 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hl); positivity
    linarith
  have io : Integrable (fun z => ∫ z', maxLik C (s • z + r • z') ∂stdGaussian F) (stdGaussian F) :=
    (integrable_mix hr2 (continuous_maxLik C) (integrable_maxLik C)).integral_prod_left
  rw [← sub_pos, ← integral_sub io (integrable_maxLik _)]
  rw [integral_pos_iff_support_of_nonneg (fun z => sub_nonneg.2 (key z).le) (io.sub (integrable_maxLik _))]
  have : Function.support (fun z => (∫ z', maxLik C (s • z + r • z') ∂stdGaussian F) -
      maxLik (fun m => s • C m) z) = Set.univ :=
    Set.eq_univ_of_forall fun z => (sub_pos.2 (key z)).ne'
  rw [this]; simp

/-- Lipschitz-type bound giving continuity of the success probability. -/
theorem abs_Pc_sub_le [NeZero M] (C D : Fin M → F) :
    |Pc C - Pc D| ≤ ∑ m, √(∫ z, (lik (C m) z - lik (D m) z) ^ 2 ∂stdGaussian F) := by
  have hM : (1 : ℝ) ≤ M := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hsq : ∀ m, Integrable (fun z => (lik (C m) z - lik (D m) z) ^ 2) (stdGaussian F) := fun m => by
    have h := ((integrable_lik_sq (C m)).sub
      ((Shift.likelihood_prod_integrable (C m) (D m)).const_mul 2)).add (integrable_lik_sq (D m))
    refine h.congr (.of_forall fun z => ?_)
    show lik (C m) z ^ 2 - 2 * (lik (C m) z * lik (D m) z) + lik (D m) z ^ 2 = _
    ring
  have hab : ∀ m, Integrable (fun z => |lik (C m) z - lik (D m) z|) (stdGaussian F) := fun m =>
    ((integrable_lik _).sub (integrable_lik _)).abs
  have hcs : ∀ m, ∫ z, |lik (C m) z - lik (D m) z| ∂stdGaussian F ≤
      √(∫ z, (lik (C m) z - lik (D m) z) ^ 2 ∂stdGaussian F) := fun m => by
    apply le_sqrt_of_sq_le
    have := variance_nonneg (fun z => |lik (C m) z - lik (D m) z|) (stdGaussian F)
    rw [variance_eq_sub] at this
    · simp only [Pi.pow_apply, sq_abs] at this; linarith
    · rw [memLp_two_iff_integrable_sq (hab m).aestronglyMeasurable]; simpa using hsq m
  have hpt : ∀ z, |maxLik C z - maxLik D z| ≤ ∑ m, |lik (C m) z - lik (D m) z| := fun z => by
    have hle : ∀ m, |lik (C m) z - lik (D m) z| ≤ ∑ m, |lik (C m) z - lik (D m) z| := fun m =>
      Finset.single_le_sum (f := fun m => |lik (C m) z - lik (D m) z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ m)
    rw [abs_sub_le_iff]
    constructor
    · obtain ⟨m, hm⟩ := exists_maxLik C z
      linarith [le_maxLik D z m, hle m, le_abs_self (lik (C m) z - lik (D m) z)]
    · obtain ⟨m, hm⟩ := exists_maxLik D z
      linarith [le_maxLik C z m, hle m, neg_abs_le (lik (C m) z - lik (D m) z)]
  unfold Pc
  rw [← sub_div, abs_div, ← integral_sub (integrable_maxLik C) (integrable_maxLik D), abs_of_pos (by linarith : (0:ℝ) < M)]
  refine (div_le_self (abs_nonneg _) hM).trans ?_
  calc _ ≤ ∫ z, |maxLik C z - maxLik D z| ∂stdGaussian F := abs_integral_le_integral_abs
    _ ≤ ∫ z, ∑ m, |lik (C m) z - lik (D m) z| ∂stdGaussian F :=
      integral_mono ((integrable_maxLik C).sub (integrable_maxLik D)).abs
        (integrable_finsetSum _ fun m _ => hab m) hpt
    _ = ∑ m, ∫ z, |lik (C m) z - lik (D m) z| ∂stdGaussian F := integral_finsetSum _ fun m _ => hab m
    _ ≤ _ := Finset.sum_le_sum fun m _ => hcs m

lemma integral_lik_sub_sq (a b : F) : ∫ z, (lik a z - lik b z) ^ 2 ∂stdGaussian F =
    exp (‖a‖ ^ 2) - 2 * exp ⟪a, b⟫ + exp (‖b‖ ^ 2) := by
  have i1 := integrable_lik_sq a
  have i2 := (Shift.likelihood_prod_integrable a b).const_mul 2
  have h : ∀ z, (lik a z - lik b z) ^ 2 =
      lik a z ^ 2 - 2 * (Shift.likelihood a z * Shift.likelihood b z) + lik b z ^ 2 := fun z => by
    show _ = lik a z ^ 2 - 2 * (lik a z * lik b z) + lik b z ^ 2; ring
  simp_rw [h]
  rw [integral_add (f := fun z => lik a z ^ 2 - 2 * (Shift.likelihood a z * Shift.likelihood b z)) (i1.sub i2) (integrable_lik_sq b), integral_sub i1 i2, integral_const_mul,
    Shift.likelihood_second, integral_lik_sq, integral_lik_sq]

theorem continuous_Pc [NeZero M] : Continuous (Pc : (Fin M → F) → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro D
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun C => (Real.dist_eq _ _).trans_le (abs_Pc_sub_le C D)) ?_
  have hc : Continuous fun C : Fin M → F => ∑ m, √(exp (‖C m‖ ^ 2) - 2 * exp ⟪C m, D m⟫ + exp (‖D m‖ ^ 2)) := by
    fun_prop
  simp_rw [integral_lik_sub_sq]
  have h := hc.tendsto D
  have h0 : ∑ m, √(exp (‖D m‖ ^ 2) - 2 * exp ⟪D m, D m⟫ + exp (‖D m‖ ^ 2)) = 0 :=
    Finset.sum_eq_zero fun m _ => by
      rw [real_inner_self_eq_norm_sq]; ring_nf; simp
  rwa [h0] at h

/-- An injective constellation scaled up is decoded with probability tending to one. -/
theorem exists_Pc_gt [NeZero M] {C : Fin M → F} (hC : Function.Injective C) {p : ℝ} (hp : p < 1) :
    ∃ t : ℝ, 0 < t ∧ p < Pc (fun m => t • C m) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hlim : Tendsto (fun r : ℕ => (stdGaussian F).real (Metric.ball 0 r)) atTop (𝓝 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := stdGaussian F) (s := fun r : ℕ => Metric.ball (0:F) r)
      (fun a b hab => Metric.ball_subset_ball (by exact_mod_cast hab))
    rw [Metric.iUnion_ball_nat, measure_univ] at h
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  obtain ⟨r, hr⟩ := (hlim.eventually (lt_mem_nhds hp)).exists
  obtain ⟨δ, hδ, hsep⟩ : ∃ δ > 0, ∀ a b, a ≠ b → δ ≤ ‖C a - C b‖ := by
    have hfin : (Set.range fun p : {p : Fin M × Fin M // p.1 ≠ p.2} => ‖C p.1.1 - C p.1.2‖).Finite := Set.finite_range _
    by_cases hne : Nonempty {p : Fin M × Fin M // p.1 ≠ p.2}
    · obtain ⟨p, hp⟩ := Finite.exists_min fun p : {p : Fin M × Fin M // p.1 ≠ p.2} => ‖C p.1.1 - C p.1.2‖
      exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 (hC.ne p.2)), fun a b h => hp ⟨(a, b), h⟩⟩
    · exact ⟨1, one_pos, fun a b h => (hne ⟨⟨(a, b), h⟩⟩).elim⟩
  refine ⟨(2 * r + 1) / δ, by positivity, hr.trans_le ?_⟩
  set t := (2 * (r:ℝ) + 1) / δ
  have ht : 0 < t := by positivity
  set B := fun m => Metric.ball (t • C m) (r : ℝ)
  have hdisj : ∀ a b, a ≠ b → ∀ z, z ∈ B a → z ∉ B b := by
    intro a b hab z ha hb
    simp only [B, Metric.mem_ball, dist_eq_norm] at ha hb
    have h1 : ‖t • C a - t • C b‖ < 2 * r := by
      calc _ = ‖(z - t • C b) - (z - t • C a)‖ := by congr 1; abel
        _ ≤ ‖z - t • C b‖ + ‖z - t • C a‖ := norm_sub_le _ _
        _ < _ := by linarith
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg ht.le] at h1
    have h2 : 2 * (r:ℝ) + 1 ≤ t * ‖C a - C b‖ := by
      calc 2 * (r:ℝ) + 1 = t * δ := by simp only [t]; field_simp
        _ ≤ _ := by gcongr; exact hsep a b hab
    linarith
  have hBm : ∀ m, MeasurableSet (B m) := fun m => measurableSet_ball
  have hint : ∀ m, ∫ z, lik (t • C m) z * (B m).indicator 1 z ∂stdGaussian F = (stdGaussian F).real (Metric.ball 0 r) := by
    intro m
    rw [← integral_shift' (t • C m) (g := (B m).indicator 1) (measurable_one.indicator (hBm m))]
    rw [← integral_indicator_one measurableSet_ball]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [Set.indicator, B, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, Pi.one_apply]
  have hii : ∀ m, Integrable (fun z => lik (t • C m) z * (B m).indicator 1 z) (stdGaussian F) := fun m =>
    integrable_lik_mul _ (measurable_one.indicator (hBm m)) (B := 1) fun y => by
      by_cases h : y ∈ B m <;> simp [h]
  unfold Pc
  rw [le_div_iff₀ hM]
  calc _ = ∑ m, ∫ z, lik (t • C m) z * (B m).indicator 1 z ∂stdGaussian F := by
        simp_rw [hint]; simp [mul_comm]
    _ = ∫ z, ∑ m, lik (t • C m) z * (B m).indicator 1 z ∂stdGaussian F :=
      (integral_finsetSum _ fun m _ => hii m).symm
    _ ≤ _ := by
      refine integral_mono (integrable_finsetSum _ fun m _ => hii m) (integrable_maxLik _) fun z => ?_
      show ∑ m, lik (t • C m) z * (B m).indicator 1 z ≤ maxLik (fun m => t • C m) z
      by_cases hz : ∃ a, z ∈ B a
      · obtain ⟨a, ha⟩ := hz
        rw [Finset.sum_eq_single a]
        · simpa [ha] using le_maxLik (fun m => t • C m) z a
        · intro b _ hb; simp [hdisj a b hb.symm z ha]
        · simp
      · push Not at hz
        simp only [hz, Set.indicator_of_notMem, not_false_eq_true, mul_zero, Finset.sum_const_zero]
        exact (maxLik_pos _ z).le
end
end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
