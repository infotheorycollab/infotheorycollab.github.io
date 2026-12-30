import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Threshold
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Binary payloads: the single-user optimum is `Φ(√A)`. -/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
open MeasureTheory ProbabilityTheory Real InnerProductSpace Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-- Standard normal distribution function. -/
noncomputable def Phi (x : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Iic x)

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

lemma map_inner_std (x : F) : (stdGaussian F).map (fun z => ⟪x, z⟫) = gaussianReal 0 (‖x‖ ^ 2).toNNReal := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_gaussianReal]
  have h := charFun_stdGaussian (E := F) (t • x)
  rw [charFun_apply] at h
  have e : ∀ z : F, ((⟪z, t • x⟫ : ℝ) : ℂ) = ((⟪(⟪x, z⟫ : ℝ), t⟫ : ℝ) : ℂ) := fun z => by
    congr 1
    rw [real_inner_smul_right, real_inner_comm]; simp [mul_comm]
  simp_rw [e] at h
  have e2 : ((‖t • x‖ : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 * (‖x‖ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; push_cast; ring
  rw [h, e2, Real.coe_toNNReal _ (sq_nonneg _)]
  congr 1
  push_cast; ring

lemma measure_inner_le {x : F} (hx : x ≠ 0) (s : ℝ) :
    (stdGaussian F).real {z | ⟪x, z⟫ ≤ s * ‖x‖} = Phi s := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h := map_inner_std ((‖x‖⁻¹) • x)
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx'.ne', one_pow, Real.toNNReal_one] at h
  rw [Phi, ← h, measureReal_def, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 2
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Iic, real_inner_smul_left]
  rw [inv_mul_le_iff₀ hx', mul_comm]

lemma Phi_nonneg (x : ℝ) : 0 ≤ Phi x := measureReal_nonneg
lemma Phi_le_one (x : ℝ) : Phi x ≤ 1 := measureReal_le_one
lemma Phi_mono {x y : ℝ} (h : x ≤ y) : Phi x ≤ Phi y :=
  measureReal_mono (Set.Iic_subset_Iic.2 h)

lemma Phi_sub {x y : ℝ} (h : x ≤ y) : Phi y - Phi x = ∫ t in Set.Ioc x y, gaussianPDFReal 0 1 t := by
  have h1 : (gaussianReal 0 1).real (Set.Ioc x y) = Phi y - Phi x := by
    have : Set.Ioc x y = Set.Iic y \ Set.Iic x := by ext; simp [and_comm]
    rw [this, measureReal_diff (Set.Iic_subset_Iic.2 h) measurableSet_Iic]; rfl
  rw [← h1, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun t _ => gaussianPDFReal_nonneg 0 1 t)]

lemma pdf_le (t : ℝ) : gaussianPDFReal 0 1 t ≤ 1 / 2 := by
  rw [gaussianPDFReal]
  have h1 : exp (-(t - 0) ^ 2 / (2 * ((1:ℝ≥0):ℝ))) ≤ 1 := exp_le_one_iff.2 (by
    simp only [sub_zero, NNReal.coe_one, mul_one]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg t]) two_pos.le)
  have h2 : (√(2 * π * ((1:ℝ≥0):ℝ)))⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    refine inv_anti₀ two_pos (le_sqrt_of_sq_le ?_)
    simp; nlinarith [Real.two_le_pi]
  exact (mul_le_mul h2 h1 (exp_pos _).le (by norm_num)).trans_eq (mul_one _)

lemma Phi_lip {x y : ℝ} (h : x ≤ y) : Phi y - Phi x ≤ (y - x) / 2 := by
  rw [Phi_sub h]
  calc _ ≤ ∫ _t in Set.Ioc x y, (1:ℝ) / 2 := setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
        (integrableOn_const (by simp)) measurableSet_Ioc fun t _ => pdf_le t
    _ = _ := by rw [setIntegral_const, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; simp; ring

lemma Phi_lower {x y H : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ H) :
    gaussianPDFReal 0 1 H * (y - x) ≤ Phi y - Phi x := by
  rw [Phi_sub h]
  calc _ = ∫ _t in Set.Ioc x y, gaussianPDFReal 0 1 H := by
        rw [setIntegral_const, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; simp [mul_comm]
    _ ≤ _ := setIntegral_mono_on (integrableOn_const (by simp)) (integrable_gaussianPDFReal 0 1).integrableOn
        measurableSet_Ioc fun t ht => by
          rw [gaussianPDFReal, gaussianPDFReal]
          gcongr <;> nlinarith [ht.1, ht.2]

lemma pdf_pos (H : ℝ) : 0 < gaussianPDFReal 0 1 H := gaussianPDFReal_pos 0 1 H one_ne_zero

/-- Antipodal pair `(-x, x)`. -/
def anti (x : F) : Fin 2 → F := ![-x, x]

lemma lik_set (a : F) {S : Set F} (hS : MeasurableSet S) :
    ∫ z, S.indicator (fun z => lik a z) z ∂stdGaussian F = (stdGaussian F).real {z | a + z ∈ S} := by
  have h := integral_shift' a (g := S.indicator fun _ => (1:ℝ)) (measurable_const.indicator hS)
  have e : ∀ z, S.indicator (fun z => lik a z) z = lik a z * S.indicator (fun _ => (1:ℝ)) z := fun z => by
    by_cases hz : z ∈ S <;> simp [hz]
  simp_rw [e]; rw [← h]
  have e2 : (fun z => S.indicator (fun _ => (1:ℝ)) (a + z)) = {z | a + z ∈ S}.indicator fun _ => 1 := by
    funext z; simp [Set.indicator]
  rw [e2, integral_indicator_const _ (show MeasurableSet {z | a + z ∈ S} from (measurable_const_add a) hS)]; simp

open Classical in
/-- Success probability of an antipodal pair. -/
theorem Pc_anti (x : F) : Pc (anti x) = if x = 0 then 1 / 2 else Phi ‖x‖ := by
  split_ifs with hx
  · subst hx
    have : anti (0:F) = fun _ => 0 := by funext i; fin_cases i <;> simp [anti]
    rw [this, Pc_zero]; norm_num
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  let S : Set F := {z | 0 ≤ ⟪x, z⟫}
  have hS : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  have hmax : ∀ z, maxLik (anti x) z = S.indicator (fun z => lik x z) z + Sᶜ.indicator (fun z => lik (-x) z) z := by
    intro z
    have hl : lik (-x) z = exp (-⟪x, z⟫ - ‖x‖ ^ 2 / 2) := by rw [lik, inner_neg_left, norm_neg]
    refine le_antisymm (maxLik_le fun i => ?_) ?_
    · by_cases hz : z ∈ S
      · have hz' : 0 ≤ ⟪x, z⟫ := hz
        fin_cases i
        · simp [anti, hz, hl]; rw [lik, exp_le_exp]; linarith
        · simp [anti, hz]
      · have hz' : ⟪x, z⟫ < 0 := not_le.1 hz
        fin_cases i
        · simp [anti, hz]
        · simp [anti, hz, hl]; rw [lik, exp_le_exp]; linarith
    · by_cases hz : z ∈ S
      · simpa [anti, hz] using le_maxLik (anti x) z 1
      · simpa [anti, hz] using le_maxLik (anti x) z 0
  have i1 : Integrable (S.indicator fun z => lik x z) (stdGaussian F) := (integrable_lik x).indicator hS
  have i2 : Integrable (Sᶜ.indicator fun z => lik (-x) z) (stdGaussian F) := (integrable_lik _).indicator hS.compl
  have hs : ∀ a : F, a ≠ 0 → ‖a‖ = ‖x‖ → (stdGaussian F).real {z | ⟪a, z⟫ ≤ ‖x‖ ^ 2} = Phi ‖x‖ := fun a ha h => by
    rw [← h, sq]; exact measure_inner_le ha _
  have m1 : (stdGaussian F).real {z | x + z ∈ S} = Phi ‖x‖ := by
    rw [← hs (-x) (neg_ne_zero.2 hx) (norm_neg x)]
    congr 1; ext z
    simp only [S, Set.mem_setOf_eq, inner_add_right, inner_neg_left, real_inner_self_eq_norm_sq]
    constructor <;> intro h <;> linarith
  have m2 : (stdGaussian F).real {z | -x + z ∈ Sᶜ} = Phi ‖x‖ := by
    have e : {z | -x + z ∈ Sᶜ} = {z : F | ⟪x, z⟫ < ‖x‖ ^ 2} := by
      ext z
      simp only [S, Set.mem_compl_iff, Set.mem_setOf_eq, not_le, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq]
      constructor <;> intro h <;> linarith
    rw [e, ← hs x hx rfl]
    -- the hyperplane has measure zero
    have h0 : (stdGaussian F) {z | ⟪x, z⟫ = ‖x‖ ^ 2} = 0 := by
      have h := map_inner_std x
      have hv : (‖x‖ ^ 2).toNNReal ≠ 0 := by simp [hx]
      have : (stdGaussian F).map (fun z => ⟪x, z⟫) {‖x‖ ^ 2} = 0 := by
        rw [h]; haveI := noAtoms_gaussianReal (μ := 0) hv; exact measure_singleton _
      rwa [Measure.map_apply (by fun_prop) (measurableSet_singleton _)] at this
    rw [measureReal_def, measureReal_def]; congr 1
    refine measure_congr ?_
    have : ∀ᵐ z ∂stdGaussian F, ⟪x, z⟫ ≠ ‖x‖ ^ 2 := by rw [ae_iff]; simpa using h0
    filter_upwards [this] with z hz
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hz⟩
  rw [Pc]
  simp_rw [hmax]
  have e1 : ∫ z, S.indicator (fun z => lik x z) z + Sᶜ.indicator (fun z => lik (-x) z) z ∂stdGaussian F =
      ∫ z, S.indicator (fun z => lik x z) z ∂stdGaussian F + ∫ z, Sᶜ.indicator (fun z => lik (-x) z) z ∂stdGaussian F :=
    integral_add i1 i2
  rw [e1, lik_set x hS, lik_set (-x) hS.compl, m1, m2]; push_cast; ring

lemma Phi_zero : Phi 0 = 1 / 2 := by
  -- continuity of `Pc` along `t • x`
  let e : Euc 1 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hc : Continuous fun t : ℝ => Pc (anti (t • e)) := continuous_Pc.comp (by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp only [anti, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> fun_prop)
  have ht : Tendsto (fun t : ℝ => Pc (anti (t • e))) (𝓝[>] 0) (𝓝 (1/2)) := by
    have := hc.tendsto 0
    simp only [zero_smul] at this
    rw [Pc_anti, if_pos rfl] at this
    exact this.mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun t : ℝ => Pc (anti (t • e))) (𝓝[>] 0) (𝓝 (Phi 0)) := by
    have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, Pc (anti (t • e)) = Phi t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : (0:ℝ) < t := ht
      have : t • e ≠ 0 := by rw [Ne, ← norm_eq_zero, norm_smul, he]; simp [ht0.ne']
      rw [Pc_anti, if_neg this, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos ht0]
    refine Tendsto.congr' (h3.mono fun _ h => h.symm) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h := fun t => Phi 0 + t / 2) ?_ ?_ ?_
    · have : Continuous fun t : ℝ => Phi 0 + t / 2 := by fun_prop
      have := this.tendsto 0
      simp only [zero_div, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using Phi_mono (le_of_lt ht)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have := Phi_lip (le_of_lt (show (0:ℝ) < t from ht)); linarith
  exact tendsto_nhds_unique ht2 ht

theorem Pc_anti' (x : F) : Pc (anti x) = Phi ‖x‖ := by
  rw [Pc_anti]; split_ifs with h
  · rw [h, norm_zero, Phi_zero]
  · rfl

lemma lik_add_left (u a y : F) : lik (u + a) y = lik u y * lik a (y - u) := by
  rw [lik, lik, lik, ← exp_add, inner_add_left, inner_sub_right, norm_add_sq_real, real_inner_comm a u]
  congr 1; ring

/-- Translating a constellation does not change its success probability. -/
theorem Pc_translate {M : ℕ} [NeZero M] (u : F) (C : Fin M → F) : Pc (fun m => u + C m) = Pc C := by
  unfold Pc
  refine congrArg (· / (M:ℝ)) ?_
  have h : ∀ y, maxLik (fun m => u + C m) y = lik u y * maxLik C (y - u) := fun y => by
    unfold maxLik
    simp_rw [lik_add_left]
    exact (Real.mul_iSup_of_nonneg (lik_pos u y).le _).symm
  have hc : Continuous fun y => maxLik C (y - u) := (continuous_maxLik C).comp (continuous_id.sub continuous_const)
  calc _ = ∫ y, lik u y * maxLik C (y - u) ∂stdGaussian F := integral_congr_ae (.of_forall h)
    _ = ∫ z, maxLik C (u + z - u) ∂stdGaussian F := (integral_shift' u hc.measurable).symm
    _ = _ := by simp only [add_sub_cancel_left]

/-- Any pair has the success probability of its centred antipodal version. -/
theorem Pc_two (C : Fin 2 → F) : Pc C = Phi (‖C 1 - C 0‖ / 2) := by
  have h : C = fun m => (2:ℝ)⁻¹ • (C 0 + C 1) + anti ((2:ℝ)⁻¹ • (C 1 - C 0)) m := by
    funext m
    fin_cases m
    · show C 0 = (2:ℝ)⁻¹ • (C 0 + C 1) + -((2:ℝ)⁻¹ • (C 1 - C 0)); module
    · show C 1 = (2:ℝ)⁻¹ • (C 0 + C 1) + ((2:ℝ)⁻¹ • (C 1 - C 0)); module
  rw [h, Pc_translate, Pc_anti', norm_smul]
  rw [← h]; norm_num; congr 1; ring

theorem PcStar_two {A : ℝ} (hA : 0 ≤ A) : PcStar 2 A = Phi (√A) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC, e⟩ := exists_optimal (M := 2) hA
    rw [← e, Pc_two]
    refine Phi_mono ?_
    have h0 := le_sqrt_of_sq_le (hC 0)
    have h1 := le_sqrt_of_sq_le (hC 1)
    have := norm_sub_le (C 1) (C 0)
    linarith
  · let e : Euc (2 - 1) := EuclideanSpace.single (0 : Fin 1) 1
    have he : ‖e‖ = 1 := by simp [e]
    have hn : ‖√A • e‖ = √A := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
    rw [← hn, ← Pc_anti']
    refine Pc_le_PcStar fun m => ?_
    fin_cases m
    · show ‖-(√A • e)‖ ^ 2 ≤ A; rw [norm_neg, hn, sq_sqrt hA]
    · show ‖√A • e‖ ^ 2 ≤ A; rw [hn, sq_sqrt hA]

end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
