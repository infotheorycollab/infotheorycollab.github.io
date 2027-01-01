import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealGaussianDensity
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealConverse
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Matrix Set Filter Function
open scoped ENNReal

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- Real sign represented by the binary label used in the decoding argument. -/
def realSignValue (s : Fin 2) : ℝ := if s = 1 then 1 else -1

theorem realSignValue_cases (s : Fin 2) : realSignValue s = 1 ∨ realSignValue s = -1 := by
  unfold realSignValue
  split <;> simp

theorem realSignValue_mul_abs (v : ℝ) : realSignValue (signBit v) * |v| = v := by
  by_cases h : 0 ≤ v
  · simp [realSignValue, signBit, h, abs_of_nonneg h]
  · simp [realSignValue, signBit, h, abs_of_neg (lt_of_not_ge h)]

theorem abs_mul_realSignValue (s : Fin 2) {v : ℝ} (hv : 0 ≤ v) :
    |realSignValue s * v| = v := by
  rcases realSignValue_cases s with h | h <;> simp [h, abs_of_nonneg hv]

theorem signBit_realSignValue_mul (s : Fin 2) {v : ℝ} (hv : 0 < v) :
    signBit (realSignValue s * v) = s := by
  fin_cases s <;> simp [realSignValue, signBit, hv.le, not_le_of_gt hv]

/-- Cartesian half-normal coordinates with the corresponding sign labels. -/
noncomputable def realMagnitudeSign {d : ℕ} (v : Fin d → ℝ) : (Fin d → ℝ) × (Fin d → Fin 2) :=
  (fun i => |v i|, fun i => signBit (v i))

theorem measurable_realMagnitudeSign {d : ℕ} :
    Measurable (realMagnitudeSign (d := d)) := by
  have hsign : Measurable signBit := by
    unfold signBit
    exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const
  exact (Measurable.of_eval fun i => continuous_abs.measurable.comp (measurable_pi_apply i)).prodMk
    (Measurable.of_eval fun i => hsign.comp (measurable_pi_apply i))

/-- The positive orthant in the magnitude coordinates. -/
def realMagnitudeOrthant (d : ℕ) : Set (Fin d → ℝ) := {a | ∀ i, 0 < a i}

theorem measurableSet_realMagnitudeOrthant (d : ℕ) :
    MeasurableSet (realMagnitudeOrthant d) := by
  have h : realMagnitudeOrthant d = ⋂ i : Fin d, (fun a : Fin d → ℝ => a i) ⁻¹' Ioi 0 := by
    ext a
    simp [realMagnitudeOrthant]
  rw [h]
  exact MeasurableSet.iInter fun i => measurableSet_Ioi.preimage (measurable_pi_apply i)

/-- The density of folded amplitudes and one sign, with respect to Lebesgue times counting measure. -/
noncomputable def realFoldedDensity {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (a : Fin d → ℝ) (s : Fin d → Fin 2) : ℝ :=
  (2 * Real.pi) ^ (-((d : ℝ) / 2)) * |A.det|⁻¹ *
    Real.exp (-(realEnergy (A⁻¹ *ᵥ fun i => realSignValue (s i) * a i) / 2))

theorem measurable_realFoldedDensity {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (fun q : (Fin d → ℝ) × (Fin d → Fin 2) => ENNReal.ofReal (realFoldedDensity A q.1 q.2)) := by
  have h : Measurable realSignValue := measurable_of_finite _
  have ha : Measurable (fun q : (Fin d → ℝ) × (Fin d → Fin 2) =>
      fun i => realSignValue (q.2 i) * q.1 i) :=
    Measurable.of_eval fun i => (h.comp ((measurable_pi_apply i).comp measurable_snd)).mul
      ((measurable_pi_apply i).comp measurable_fst)
  have hlin : Measurable (fun x : Fin d → ℝ => A⁻¹ *ᵥ x) :=
    (Matrix.toLin' A⁻¹).continuous_of_finiteDimensional.measurable
  have he : Continuous (@realEnergy d) := by unfold realEnergy; fun_prop
  exact (measurable_const.mul (((he.measurable.comp (hlin.comp ha)).div_const _).neg.exp)).ennreal_ofReal

/-- The signed image of each measurable set in the orthant has the exact folded density. -/
theorem stdRealGaussianVec_signed_fiber_density {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0)
    (s : Fin d → Fin 2) {S : Set (Fin d → ℝ)} (hS : MeasurableSet S)
    (hpos : S ⊆ realMagnitudeOrthant d) :
    (stdRealGaussianVec d) {x | (realMagnitudeSign (A *ᵥ x)).1 ∈ S ∧
      (realMagnitudeSign (A *ᵥ x)).2 = s} =
      ∫⁻ a in S, ENNReal.ofReal (realFoldedDensity A a s) ∂volume := by
  let σ := fun i => realSignValue (s i)
  let T : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
    { toFun := fun x i => σ i * x i
      invFun := fun x i => σ i * x i
      left_inv := by
        intro x
        funext i
        change σ i * (σ i * x i) = x i
        rcases realSignValue_cases (s i) with h | h <;> simp [σ, h]
      right_inv := by
        intro x
        funext i
        change σ i * (σ i * x i) = x i
        rcases realSignValue_cases (s i) with h | h <;> simp [σ, h]
      measurable_toFun := by
        change Measurable (fun (x : Fin d → ℝ) i => σ i * x i)
        exact Measurable.of_eval fun i => measurable_const.mul (measurable_pi_apply i)
      measurable_invFun := by
        change Measurable (fun (x : Fin d → ℝ) i => σ i * x i)
        exact Measurable.of_eval fun i => measurable_const.mul (measurable_pi_apply i) }
  have hTμ : (volume : Measure (Fin d → ℝ)).map T = volume := by
    have hcoord (i : Fin d) : (volume : Measure ℝ).map (fun x => σ i * x) = volume := by
      rcases realSignValue_cases (s i) with h | h
      · simp [σ, h]
      · change (volume : Measure ℝ).map (fun x => realSignValue (s i) * x) = volume
        rw [h, Real.map_volume_mul_left (by norm_num)]
        norm_num
    change (volume : Measure (Fin d → ℝ)).map (fun a i => σ i * a i) = volume
    simp only [volume_pi]
    exact (measurePreserving_pi _ _ (fun i : Fin d =>
      ⟨measurable_const.mul measurable_id, hcoord i⟩)).map_eq
  have hT : MeasurePreserving T volume volume := ⟨T.measurable, hTμ⟩
  have hI : MeasurableSet (T '' S) := T.measurableEmbedding.measurableSet_image.mpr hS
  have hAmeas : Measurable (fun x => A *ᵥ x) := (Matrix.toLin' A).continuous_of_finiteDimensional.measurable
  have hset : {x | (realMagnitudeSign (A *ᵥ x)).1 ∈ S ∧ (realMagnitudeSign (A *ᵥ x)).2 = s} =
      (fun x => A *ᵥ x) ⁻¹' (T '' S) := by
    ext x
    constructor
    · rintro ⟨hx, hs⟩
      refine ⟨(realMagnitudeSign (A *ᵥ x)).1, hx, ?_⟩
      funext i
      have he : signBit ((A *ᵥ x) i) = s i := congrFun hs i
      change realSignValue (s i) * |(A *ᵥ x) i| = _
      rw [← he, realSignValue_mul_abs]
    · rintro ⟨a, ha, he⟩
      change T a = A *ᵥ x at he
      have hp := hpos ha
      have hmag : (realMagnitudeSign (A *ᵥ x)).1 = a := by
        funext i
        change |(A *ᵥ x) i| = _
        rw [← he]
        exact abs_mul_realSignValue (s i) (hp i).le
      have hs : (realMagnitudeSign (A *ᵥ x)).2 = s := by
        funext i
        change signBit ((A *ᵥ x) i) = _
        rw [← he]
        exact signBit_realSignValue_mul _ (hp i)
      exact ⟨by rwa [hmag], hs⟩
  rw [hset, ← Measure.map_apply hAmeas hI, stdRealGaussianVec_map_invertible_density A hA,
    withDensity_apply _ hI]
  let pdf (y : Fin d → ℝ) := ENNReal.ofReal ((2 * Real.pi) ^ (-((d : ℝ) / 2)) *
    |A.det|⁻¹ * Real.exp (-(realEnergy (A⁻¹ *ᵥ y) / 2)))
  exact (hT.setLIntegral_comp_emb T.measurableEmbedding pdf S).symm

/-- An invertible real Gaussian image has no zero coordinate almost surely. -/
theorem ae_stdRealGaussianVec_image_nonzero {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0) :
    ∀ᵐ x ∂stdRealGaussianVec d, ∀ i, (A *ᵥ x) i ≠ 0 := by
  have hAmeas : Measurable (fun x => A *ᵥ x) := (Matrix.toLin' A).continuous_of_finiteDimensional.measurable
  have hvol (i : Fin d) : (volume : Measure (Fin d → ℝ)) ((fun y => y i) ⁻¹' {0}) = 0 := by
    rw [volume_pi]
    exact Measure.pi_eval_preimage_null (fun _ : Fin d => (volume : Measure ℝ))
      (s := {0}) (by simp)
  have hμ (i : Fin d) : (stdRealGaussianVec d) ((fun x => A *ᵥ x) ⁻¹' ((fun y => y i) ⁻¹' {0})) = 0 := by
    rw [← Measure.map_apply hAmeas ((measurableSet_singleton 0).preimage (measurable_pi_apply i)),
      stdRealGaussianVec_map_invertible_density A hA]
    exact withDensity_absolutelyContinuous _ _ (hvol i)
  rw [ae_all_iff]
  intro i
  apply ae_iff.mpr
  have hzero : {x : Fin d → ℝ | ¬(A *ᵥ x) i ≠ 0} =
      (fun x => A *ᵥ x) ⁻¹' ((fun y => y i) ⁻¹' {0}) := by
    ext x
    simp
  rw [hzero]
  exact hμ i

/-- The joint folded law for an invertible design, with exact density on positive magnitudes. -/
theorem stdRealGaussianVec_map_folded_density {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0) :
    (stdRealGaussianVec d).map (fun x => realMagnitudeSign (A *ᵥ x)) =
      ((volume.restrict (realMagnitudeOrthant d)).prod Measure.count).withDensity
        (fun q => ENNReal.ofReal (realFoldedDensity A q.1 q.2)) := by
  classical
  let O := realMagnitudeOrthant d
  let H := fun x => realMagnitudeSign (A *ᵥ x)
  let f := fun q : (Fin d → ℝ) × (Fin d → Fin 2) => ENNReal.ofReal (realFoldedDensity A q.1 q.2)
  let μ := stdRealGaussianVec d
  have hH : Measurable H := measurable_realMagnitudeSign.comp
    (Matrix.toLin' A).continuous_of_finiteDimensional.measurable
  have hf : Measurable f := measurable_realFoldedDensity A
  have hO : MeasurableSet O := measurableSet_realMagnitudeOrthant d
  ext U hU
  rw [Measure.map_apply hH hU, withDensity_apply _ hU, ← lintegral_indicator hU,
    lintegral_prod_symm' _ (hf.indicator hU), lintegral_count]
  let S (s : Fin d → Fin 2) := (fun a => (a, s)) ⁻¹' U
  let E (s : Fin d → Fin 2) := {x | (H x).1 ∈ S s ∧ (H x).2 = s}
  have hS (s : Fin d → Fin 2) : MeasurableSet (S s) :=
    hU.preimage (measurable_id.prodMk measurable_const)
  have hE (s : Fin d → Fin 2) : MeasurableSet (E s) :=
    ((hS s).preimage (measurable_fst.comp hH)).inter
      ((measurableSet_singleton s).preimage (measurable_snd.comp hH))
  have hUE : H ⁻¹' U = ⋃ s, E s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, E, S, Set.mem_ofPred_eq]
    constructor
    · intro hx
      exact ⟨(H x).2, hx, rfl⟩
    · rintro ⟨s, hs, he⟩
      simpa only [← he] using hs
  have hdis : Pairwise (Disjoint on E) := by
    intro s t hst
    refine Set.disjoint_left.mpr fun x hs ht => hst ?_
    exact hs.2.symm.trans ht.2
  rw [hUE, measure_iUnion hdis hE]
  apply tsum_congr
  intro s
  have he : E s =ᵐ[μ] {x | (H x).1 ∈ S s ∩ O ∧ (H x).2 = s} := by
    filter_upwards [ae_stdRealGaussianVec_image_nonzero A hA] with x hx
    have hp : (H x).1 ∈ O := fun i => abs_pos.mpr (hx i)
    simp [E, hp]
  rw [measure_congr he, stdRealGaussianVec_signed_fiber_density A hA s ((hS s).inter hO) inter_subset_right]
  have hi (a : Fin d → ℝ) : U.indicator f (a,s) = (S s).indicator (fun a => f (a,s)) a := by
    by_cases h : (a,s) ∈ U <;> simp [S,h]
  simp_rw [hi]
  rw [lintegral_indicator (hS s), Measure.restrict_restrict (hS s)]


/-- The half-normal product density at scale `√d`, on the positive orthant. -/
noncomputable def realHalfNormalDensity {d : ℕ} (a : Fin d → ℝ) : ℝ :=
  (2 : ℝ)^d * (2 * Real.pi * (d : ℝ)) ^ (-((d : ℝ) / 2)) *
    Real.exp (-(realEnergy a / (2 * (d : ℝ))))

theorem realHalfNormalDensity_pos {d : ℕ} (hd : 0 < d) (a : Fin d → ℝ) :
    0 < realHalfNormalDensity a := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  unfold realHalfNormalDensity
  positivity

theorem realFoldedDensity_pos {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.det ≠ 0) (a : Fin d → ℝ) (s : Fin d → Fin 2) :
    0 < realFoldedDensity A a s := by
  have hdet : 0 < |A.det| := abs_pos.mpr hA
  unfold realFoldedDensity
  positivity

/-- Log density ratio against the half-normal reference at the actual real measurements. -/
theorem real_folded_log_density_ratio {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0) (x : Fin d → ℝ) :
    let a := (realMagnitudeSign (A *ᵥ x)).1
    let s := (realMagnitudeSign (A *ᵥ x)).2
    Real.log (realFoldedDensity A a s / realHalfNormalDensity a) =
      -(d : ℝ) * Real.log 2 + (d : ℝ) / 2 * Real.log d - Real.log |A.det| -
        realEnergy x / 2 + realEnergy (A *ᵥ x) / (2 * (d : ℝ)) := by
  intro a s
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdet : 0 < |A.det| := abs_pos.mpr hA
  have hπ : 0 < 2 * Real.pi := by positivity
  have hπd : 0 < 2 * Real.pi * (d : ℝ) := mul_pos hπ hdR
  have hvec : (fun i => realSignValue (s i) * a i) = A *ᵥ x :=
    funext fun i => realSignValue_mul_abs _
  have hsolve : A⁻¹ *ᵥ (A *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec]
  have henergy : realEnergy a = realEnergy (A *ᵥ x) := by
    unfold realEnergy
    exact Finset.sum_congr rfl fun i _ => sq_abs ((A *ᵥ x) i)
  rw [Real.log_div (realFoldedDensity_pos A hA a s).ne' (realHalfNormalDensity_pos hd a).ne']
  unfold realFoldedDensity realHalfNormalDensity
  rw [hvec, hsolve, henergy]
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) (inv_ne_zero hdet.ne'),
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hπ, Real.log_rpow hπd, Real.log_inv, Real.log_pow, Real.log_exp, Real.log_exp,
    Real.log_mul hπ.ne' hdR.ne']
  ring

/-- Pointwise density domination on the real converse likelihood event. -/
theorem real_folded_density_domination {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0) (x : Fin d → ℝ) (η : ℝ)
    (hdet : (d : ℝ) / 2 * Real.log d - (d : ℝ) / 2 - η * d / 2 ≤ Real.log |A.det|)
    (henergy : realEnergy (A *ᵥ x) / (2 * (d : ℝ)) - realEnergy x / 2 ≤ η * d / 2) :
    let a := (realMagnitudeSign (A *ᵥ x)).1
    let s := (realMagnitudeSign (A *ᵥ x)).2
    realFoldedDensity A a s ≤ Real.exp (-(d : ℝ) * (Real.log 2 - 1 / 2 - η)) * realHalfNormalDensity a := by
  intro a s
  have hp := realFoldedDensity_pos A hA a s
  have hq := realHalfNormalDensity_pos hd a
  apply (div_le_iff₀ hq).mp
  rw [← Real.exp_log (div_pos hp hq), Real.exp_le_exp]
  have H := real_folded_log_density_ratio hd A hA x
  change Real.log (realFoldedDensity A a s / realHalfNormalDensity a) = _ at H
  rw [H]
  linarith

/-- Entropy of a finite sign label conditional on a continuously distributed observation.
    The functions `p s` are the joint densities with respect to the reference volume. -/
noncomputable def foldedConditionalSignEntropy {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    (ν : Measure Ω) (p : α → Ω → ℝ) : ℝ :=
  ∫ y, ∑ s, p s y * Real.log ((∑ t, p t y) / p s y) ∂ν

/-- The conditional sign entropy is at least the expected negative log density ratio
    against any normalized reference marginal. -/
theorem foldedConditionalSignEntropy_ge_neg_expected_log_ratio
    {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] [Nonempty α]
    (ν : Measure Ω) (p : α → Ω → ℝ) (q : Ω → ℝ)
    (hpm : ∀ s, Measurable (p s)) (hp : ∀ s y, 0 < p s y) (hq : ∀ y, 0 < q y)
    (hmInt : Integrable (fun y => ∑ s, p s y) ν) (hqInt : Integrable q ν)
    (hmass : (∫ y, ∑ s, p s y ∂ν) = ∫ y, q y ∂ν)
    (hL : Integrable (fun y => ∑ s, p s y * Real.log (p s y / q y)) ν) :
    -(∫ y, ∑ s, p s y * Real.log (p s y / q y) ∂ν) ≤ foldedConditionalSignEntropy ν p := by
  let M (y : Ω) := ∑ s, p s y
  let H (y : Ω) := ∑ s, p s y * Real.log (M y / p s y)
  let L (y : Ω) := ∑ s, p s y * Real.log (p s y / q y)
  have hpM (s : α) (y : Ω) : p s y ≤ M y :=
    Finset.single_le_sum (f := fun t => p t y) (fun t _ => (hp t y).le) (Finset.mem_univ s)
  have hM (y : Ω) : 0 < M y := (hp (Classical.choice ‹Nonempty α›) y).trans_le (hpM _ _)
  have hHm : Measurable H := by
    have hMm : Measurable M := Finset.measurable_sum _ fun s _ => hpm s
    exact Finset.measurable_sum _ fun s _ => (hpm s).mul ((hMm.div (hpm s)).log)
  have hH (y : Ω) : 0 ≤ H y := by
    apply Finset.sum_nonneg
    intro s _
    exact mul_nonneg (hp s y).le (Real.log_nonneg ((le_div_iff₀ (hp s y)).2 (by simp [hpM s y])))
  have hHdom (y : Ω) : H y ≤ (Fintype.card α : ℝ) * M y := by
    calc
      _ ≤ ∑ _ : α, M y := by
        apply Finset.sum_le_sum
        intro s _
        have H := Real.log_le_sub_one_of_pos (div_pos (hM y) (hp s y))
        have h := mul_le_mul_of_nonneg_left H (hp s y).le
        have hc : p s y * (M y / p s y - 1) = M y - p s y := by
          field_simp [(hp s y).ne']
        rw [hc] at h
        linarith [hp s y]
      _ = _ := by simp [nsmul_eq_mul]
  have hHInt : Integrable H ν := (hmInt.const_mul _).mono' hHm.aestronglyMeasurable <|
    ae_of_all _ fun y => by simpa only [Real.norm_of_nonneg (hH y)] using hHdom y
  have hident (y : Ω) : H y + L y = M y * Real.log (M y / q y) := by
    dsimp only [H, L]
    rw [← Finset.sum_add_distrib]
    rw [show M y * Real.log (M y / q y) = ∑ s, p s y * Real.log (M y / q y) from
      Finset.sum_mul _ _ _]
    apply Finset.sum_congr rfl
    intro s _
    rw [← mul_add, ← Real.log_mul (div_pos (hM y) (hp s y)).ne' (div_pos (hp s y) (hq y)).ne']
    congr 2
    field_simp [(hp s y).ne']
  have hmajor (y : Ω) : M y - q y ≤ H y + L y := by
    rw [hident]
    have h := Real.one_sub_inv_le_log_of_pos (div_pos (hM y) (hq y))
    have H := mul_le_mul_of_nonneg_left h (hM y).le
    have hc : M y * (1 - (M y / q y)⁻¹) = M y - q y := by
      rw [inv_div]
      field_simp [(hM y).ne']
    rwa [hc] at H
  have hIntegral := integral_mono (hmInt.sub hqInt) (hHInt.add hL) hmajor
  change (∫ y, M y - q y ∂ν) ≤ (∫ y, H y + L y ∂ν) at hIntegral
  rw [integral_sub hmInt hqInt, integral_add hHInt hL, hmass, sub_self] at hIntegral
  change -(∫ y, L y ∂ν) ≤ ∫ y, H y ∂ν
  linarith



/-- The finite conditional sign entropy given the magnitude readings at an invertible design. -/
noncomputable def realFoldedConditionalSignEntropy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  foldedConditionalSignEntropy (volume.restrict (realMagnitudeOrthant d))
    (fun s a => realFoldedDensity A a s)

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
