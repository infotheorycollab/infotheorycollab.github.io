import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.ScalarGaussian
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.VectorMoments
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Theorem 1(2): the vectorized Herglotz relative-derivative inequality `191 D / u`. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

noncomputable section

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- Jacobian `∇U(z)` of a vector polynomial, as an `ι × d` array. -/
def jacMat (U : ι → MvPolynomial (Fin d) ℝ) (z : Fin d → ℝ) : ι → Fin d → ℝ :=
  fun α b => MvPolynomial.eval z (MvPolynomial.pderiv b (U α))

/-- The value `U(z)`. -/
def valVec (U : ι → MvPolynomial (Fin d) ℝ) (z : Fin d → ℝ) : ι → ℝ :=
  fun α => MvPolynomial.eval z (U α)

/-- Euclidean norm `‖U(z)‖`. -/
def vecNorm (U : ι → MvPolynomial (Fin d) ℝ) (z : Fin d → ℝ) : ℝ := √(∑ α, valVec U z α ^ 2)

/-- Frobenius norm `‖∇U(z)‖_F`. -/
def jacNorm (U : ι → MvPolynomial (Fin d) ℝ) (z : Fin d → ℝ) : ℝ := √(frobSq (jacMat U z))

/-- The scalar polynomial `a^T U`. -/
def mixPoly (U : ι → MvPolynomial (Fin d) ℝ) (a : ι → ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ α, a α • U α

theorem mixPoly_totalDegree {D : ℕ} (U : ι → MvPolynomial (Fin d) ℝ)
    (hdeg : ∀ α, (U α).totalDegree ≤ D) (a : ι → ℝ) : (mixPoly U a).totalDegree ≤ D :=
  (MvPolynomial.totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun α _ => (MvPolynomial.totalDegree_smul_le _ _).trans (hdeg α))

theorem eval_mixPoly (U : ι → MvPolynomial (Fin d) ℝ) (a : ι → ℝ) (z : Fin d → ℝ) :
    MvPolynomial.eval z (mixPoly U a) = dot (valVec U z) a := by
  simp only [mixPoly, map_sum, MvPolynomial.smul_eval, dot, valVec]
  exact Finset.sum_congr rfl fun α _ => mul_comm _ _

theorem dirDeriv_mixPoly (U : ι → MvPolynomial (Fin d) ℝ) (a : ι → ℝ) (z y : Fin d → ℝ) :
    dirDeriv (mixPoly U a) z y = bilW (jacMat U z) (a, y) := by
  simp only [dirDeriv, mixPoly, map_sum, bilW, dot, colVec, jacMat]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun α _ => by
    rw [Derivation.map_smul, MvPolynomial.smul_eval, mul_comm]

theorem continuous_valVec (U : ι → MvPolynomial (Fin d) ℝ) (α : ι) :
    Continuous fun z => valVec U z α := MvPolynomial.continuous_eval _

theorem continuous_jacMat (U : ι → MvPolynomial (Fin d) ℝ) (α : ι) (b : Fin d) :
    Continuous fun z => jacMat U z α b := MvPolynomial.continuous_eval _

theorem continuous_vecNorm (U : ι → MvPolynomial (Fin d) ℝ) : Continuous (vecNorm U) := by
  unfold vecNorm
  exact (continuous_finsetSum _ fun α _ => (continuous_valVec U α).pow 2).sqrt

theorem continuous_jacNorm (U : ι → MvPolynomial (Fin d) ℝ) : Continuous (jacNorm U) := by
  unfold jacNorm frobSq
  exact (continuous_finsetSum _ fun α _ => continuous_finsetSum _ fun b _ =>
    (continuous_jacMat U α b).pow 2).sqrt

/-! ### Numerical constants -/

private theorem exp_bound : rexp (-(27 / 10 : ℝ) ^ 2 / 2) ≤ 27 / 1000 := by
  have he : (2.7182818283 : ℝ) < rexp 1 := Real.exp_one_gt_d9
  have hq := Real.quadratic_le_exp_of_nonneg (x := (0.645 : ℝ)) (by norm_num)
  have hsplit : rexp ((27 / 10 : ℝ) ^ 2 / 2) = rexp 1 * rexp 1 * rexp 1 * rexp 0.645 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
  have hpos : 0 < rexp 1 := Real.exp_pos 1
  have hlow : (1000 / 27 : ℝ) ≤ rexp ((27 / 10 : ℝ) ^ 2 / 2) := by
    rw [hsplit]
    have h3 : (2.7182818283 : ℝ) ^ 3 ≤ rexp 1 * rexp 1 * rexp 1 := by
      have := pow_le_pow_left₀ (by norm_num) he.le 3
      nlinarith [this]
    have h3' : (0 : ℝ) ≤ rexp 1 * rexp 1 * rexp 1 := by positivity
    nlinarith [mul_le_mul h3 hq (by norm_num) h3']
  rw [neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  calc (27 / 1000 : ℝ)⁻¹ = 1000 / 27 := by norm_num
    _ ≤ _ := hlow

private theorem mills_bound :
    2 * ((√(2 * π))⁻¹ * rexp (-(27 / 10 : ℝ) ^ 2 / 2)) / (27 / 10) ≤ 8 / 1000 := by
  have hpi : (3.125 : ℝ) ≤ π := by linarith [Real.pi_gt_d2]
  have hs : (2.5 : ℝ) ≤ √(2 * π) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
  have hinv : (√(2 * π))⁻¹ ≤ 0.4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    calc (0.4 : ℝ)⁻¹ = 2.5 := by norm_num
      _ ≤ _ := hs
  have he := exp_bound
  have h0 : 0 ≤ rexp (-(27 / 10 : ℝ) ^ 2 / 2) := (Real.exp_pos _).le
  have h1 : (√(2 * π))⁻¹ * rexp (-(27 / 10 : ℝ) ^ 2 / 2) ≤ 0.4 * (27 / 1000) :=
    mul_le_mul hinv he h0 (by norm_num)
  rw [div_le_iff₀ (by norm_num)]
  nlinarith

/-- `P(|a·w| > τ ‖w‖) ≤ 0.008` for `τ = 2.7`. -/
theorem gaussOn_dot_tail (w : ι → ℝ) :
    (gaussOn ι).real {a | 27 / 10 * √(∑ α, w α ^ 2) < |dot w a|} ≤ 8 / 1000 := by
  set v := ∑ α, w α ^ 2 with hv
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm : MeasurableSet {x : ℝ | 27 / 10 * √v < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hpre : {a | 27 / 10 * √v < |dot w a|} = (dot w) ⁻¹' {x : ℝ | 27 / 10 * √v < |x|} := rfl
  rw [hpre, ← map_measureReal_apply (measurable_dot w) hm]
  have hmap : (gaussOn ι).map (dot w) = gaussianReal 0 v.toNNReal := gaussOn_map_dot w
  rw [hmap]
  rcases hv0.lt_or_eq with hpos | hzero
  · -- scale to the standard normal
    have hsc : gaussianReal 0 v.toNNReal = (gaussianReal 0 1).map (fun x => √v * x) := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · ring
      · ext; simp [Real.sq_sqrt hv0, hv0]
    rw [hsc, map_measureReal_apply (measurable_const_mul _) hm]
    have hset : (fun x => √v * x) ⁻¹' {x : ℝ | 27 / 10 * √v < |x|} = {x | 27 / 10 < |x|} := by
      ext x
      have hs := Real.sqrt_pos.2 hpos
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_mul, abs_of_pos hs]
      constructor
      · intro h
        by_contra hc
        push_neg at hc
        nlinarith [mul_le_mul_of_nonneg_left hc hs.le]
      · intro h
        nlinarith [mul_lt_mul_of_pos_left h hs]
    rw [hset]
    exact (gaussianReal_abs_gt_le (by norm_num)).trans mills_bound
  · have hset : {x : ℝ | 27 / 10 * √v < |x|} = {x | 0 < |x|} := by
      rw [← hzero]; simp
    rw [hset]
    have : (gaussianReal 0 v.toNNReal) = Measure.dirac 0 := by
      rw [← hzero]; simp
    rw [this]
    simp
    norm_num

/-! ### Assembly -/

/-- **Theorem 1(2).** For a standard Gaussian vector `Z` in `ℝ^d`, every vector polynomial
`U : ℝ^d → ℝ^ι` whose coordinates have total degree at most `D ≥ 1`, and every `u > 0`,
`P(‖∇U(Z)‖_F > u ‖U(Z)‖) ≤ 191 D / u`. -/
theorem herglotz_vector_gaussian {D : ℕ} (U : ι → MvPolynomial (Fin d) ℝ) (hD : 1 ≤ D)
    (hdeg : ∀ α, (U α).totalDegree ≤ D) {u : ℝ} (hu : 0 < u) :
    (gaussVec d).real {z | u * vecNorm U z < jacNorm U z} ≤ 191 * (D : ℝ) / u := by
  set θ : ℝ := 43 / 100
  set τ : ℝ := 27 / 10
  set κu : ℝ := θ / τ * u with hκu
  have hκ : 0 < κu := by positivity
  set p0 : ℝ := (1 - θ ^ 2) ^ 2 / 9 - 8 / 1000 with hp0
  have hp0pos : 0 < p0 := by norm_num [hp0, θ]
  set S := {z : Fin d → ℝ | u * vecNorm U z < jacNorm U z}
  have hS : MeasurableSet S :=
    measurableSet_lt (continuous_const.mul (continuous_vecNorm U)).measurable
      (continuous_jacNorm U).measurable
  -- the joint event on `z × (a × y)`
  set T : Set ((Fin d → ℝ) × ((ι → ℝ) × (Fin d → ℝ))) :=
    {q | κu * |dot (valVec U q.1) q.2.1| < |bilW (jacMat U q.1) q.2|}
  have hT : MeasurableSet T := by
    apply measurableSet_lt
    · apply Continuous.measurable
      refine continuous_const.mul (continuous_abs.comp ?_)
      exact continuous_finsetSum _ fun α _ =>
        ((continuous_valVec U α).comp continuous_fst).mul
          ((continuous_apply α).comp (continuous_fst.comp continuous_snd))
    · apply Continuous.measurable
      refine continuous_abs.comp ?_
      exact continuous_finsetSum _ fun b _ =>
        (continuous_finsetSum _ fun α _ => ((continuous_jacMat U α b).comp continuous_fst).mul
          ((continuous_apply α).comp (continuous_fst.comp continuous_snd))).mul
        ((continuous_apply b).comp (continuous_snd.comp continuous_snd))
  set M := (gaussVec d).prod (jointAY ι d)
  -- Step A: conditional lower bound on `S`
  have hA : ∀ z ∈ S, ENNReal.ofReal p0 ≤ jointAY ι d (Prod.mk z ⁻¹' T) := by
    intro z hz
    set J := jacMat U z
    set w := valVec U z
    have hsJ : 0 < frobSq J := by
      have h1 : 0 ≤ u * vecNorm U z := mul_nonneg hu.le (Real.sqrt_nonneg _)
      have h2 : 0 < jacNorm U z := lt_of_le_of_lt h1 hz
      exact Real.sqrt_pos.1 h2
    set E1 := {p : (ι → ℝ) × (Fin d → ℝ) | θ ^ 2 * frobSq J < bilW J p ^ 2}
    set E2 := {p : (ι → ℝ) × (Fin d → ℝ) | τ * √(∑ α, w α ^ 2) < |dot w p.1|}
    have hE1 : (1 - θ ^ 2) ^ 2 / 9 ≤ (jointAY ι d).real E1 :=
      bilW_anticoncentration J hsJ (by norm_num) (by norm_num)
    have hE2 : (jointAY ι d).real E2 ≤ 8 / 1000 := by
      have : E2 = {a | τ * √(∑ α, w α ^ 2) < |dot w a|} ×ˢ (Set.univ : Set (Fin d → ℝ)) := by
        ext p; simp [E2]
      rw [this, jointAY, measureReal_prod_prod]
      rw [probReal_univ, mul_one]
      exact gaussOn_dot_tail w
    have hsub : E1 \ E2 ⊆ Prod.mk z ⁻¹' T := by
      rintro p ⟨h1, h2⟩
      simp only [E1, E2, Set.mem_ofPred_eq, not_lt] at h1 h2
      simp only [T, Set.mem_preimage, Set.mem_ofPred_eq]
      have hθs : θ * jacNorm U z < |bilW J p| := by
        apply lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _)
        rw [sq_abs, mul_pow, jacNorm, Real.sq_sqrt (frobSq_nonneg J)]
        exact h1
      have hz' : θ * (u * vecNorm U z) ≤ θ * jacNorm U z :=
        mul_le_mul_of_nonneg_left hz.le (by norm_num)
      have hw : κu * |dot w p.1| ≤ θ * (u * vecNorm U z) := by
        rw [hκu, vecNorm]
        have : |dot w p.1| ≤ τ * √(∑ α, w α ^ 2) := h2
        calc θ / τ * u * |dot w p.1| ≤ θ / τ * u * (τ * √(∑ α, w α ^ 2)) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = θ * (u * √(∑ α, valVec U z α ^ 2)) := by
              show θ / τ * u * (τ * √(∑ α, w α ^ 2)) = θ * (u * √(∑ α, w α ^ 2))
              have hτ : τ ≠ 0 := by norm_num [τ]
              field_simp
      exact lt_of_le_of_lt (hw.trans hz') hθs
    have hreal : p0 ≤ (jointAY ι d).real (Prod.mk z ⁻¹' T) := by
      calc p0 ≤ (jointAY ι d).real E1 - (jointAY ι d).real E2 := by rw [hp0]; linarith
        _ ≤ (jointAY ι d).real (E1 \ E2) := le_measureReal_sdiff
        _ ≤ _ := measureReal_mono hsub
    rw [Measure.real] at hreal
    exact ENNReal.ofReal_le_of_le_toReal hreal
  -- Step C: integrate the conditional bound
  haveI : SFinite (jointAY ι d) := by unfold jointAY; infer_instance
  have hC : ENNReal.ofReal p0 * gaussVec d S ≤ M T := by
    rw [Measure.prod_apply hT]
    calc ENNReal.ofReal p0 * gaussVec d S = ∫⁻ z, S.indicator (fun _ => ENNReal.ofReal p0) z
          ∂(gaussVec d) := by rw [lintegral_indicator_const hS]
      _ ≤ ∫⁻ z, jointAY ι d (Prod.mk z ⁻¹' T) ∂(gaussVec d) := by
          apply lintegral_mono
          intro z
          by_cases hz : z ∈ S
          · rw [Set.indicator_of_mem hz]; exact hA z hz
          · rw [Set.indicator_of_notMem hz]; exact zero_le
  -- Step B: rearrange to `a × (z × y)` and use the scalar inequality for each `a`
  set B : ℝ := 2 * (D : ℝ) / (κu + D)
  have hB : M T ≤ ENNReal.ofReal B := by
    set gA := gaussOn ι
    set gZ := gaussVec d
    have e1 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := ι → ℝ) (β := Fin d → ℝ)
        (γ := Fin d → ℝ)) ((gA.prod gZ).prod gZ) (gA.prod (gZ.prod gZ)) :=
      ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
    have e2 : MeasurePreserving (Prod.map Prod.swap id) ((gA.prod gZ).prod gZ)
        ((gZ.prod gA).prod gZ) :=
      (Measure.measurePreserving_swap).prod (MeasurePreserving.id gZ)
    have e3 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := Fin d → ℝ) (β := ι → ℝ)
        (γ := Fin d → ℝ)) ((gZ.prod gA).prod gZ) (gZ.prod (gA.prod gZ)) :=
      ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
    have φ := e3.comp (e2.comp (MeasurePreserving.symm _ e1))
    have hMT : M T = (gA.prod (gZ.prod gZ))
        ((MeasurableEquiv.prodAssoc ∘ Prod.map Prod.swap id ∘ MeasurableEquiv.prodAssoc.symm) ⁻¹'
          T) := (φ.measure_preimage hT.nullMeasurableSet).symm
    rw [hMT, Measure.prod_apply (hT.preimage φ.measurable)]
    have hslice : ∀ a : ι → ℝ, Prod.mk a ⁻¹'
        ((MeasurableEquiv.prodAssoc ∘ Prod.map Prod.swap id ∘ MeasurableEquiv.prodAssoc.symm) ⁻¹'
          T) = scalarTailEvent (mixPoly U a) κu := by
      intro a
      ext ⟨z, y⟩
      change κu * |dot (valVec U z) a| < |bilW (jacMat U z) (a, y)| ↔
        |dirDeriv (mixPoly U a) z y| > κu * |MvPolynomial.eval z (mixPoly U a)|
      rw [eval_mixPoly, dirDeriv_mixPoly, gt_iff_lt]
    simp_rw [hslice]
    calc ∫⁻ a, (gZ.prod gZ) (scalarTailEvent (mixPoly U a) κu) ∂gA
        ≤ ∫⁻ _a, ENNReal.ofReal B ∂gA := by
          apply lintegral_mono
          intro a
          have h := herglotz_scalar_gaussian (mixPoly U a) hD (mixPoly_totalDegree U hdeg a) hκ
          rw [Measure.real] at h
          show (gZ.prod gZ) (scalarTailEvent (mixPoly U a) κu) ≤ ENNReal.ofReal B
          rw [← ENNReal.ofReal_toReal (measure_ne_top (gZ.prod gZ) _)]
          exact ENNReal.ofReal_le_ofReal h
      _ = ENNReal.ofReal B := by simp
  -- combine
  have hfin : ENNReal.ofReal p0 * gaussVec d S ≤ ENNReal.ofReal B := hC.trans hB
  have hreal : p0 * (gaussVec d).real S ≤ B := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0pos.le, ENNReal.toReal_ofReal
      (by positivity)] at this
  have hB2 : B ≤ 2 * τ * D / (θ * u) := by
    have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
    rw [div_le_div_iff₀ (by positivity) (by positivity), hκu]
    have : θ / τ * u * τ = θ * u := by
      have hτ : τ ≠ 0 := by norm_num [τ]
      field_simp
    nlinarith [mul_pos hD0 hD0]
  have hconst : 2 * τ / (θ * p0) ≤ 191 := by norm_num [hp0, θ, τ]
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  rw [le_div_iff₀ hu]
  have h1 : (gaussVec d).real S ≤ 2 * τ * D / (θ * u) / p0 := by
    rw [le_div_iff₀ hp0pos]
    calc (gaussVec d).real S * p0 = p0 * (gaussVec d).real S := mul_comm _ _
      _ ≤ B := hreal
      _ ≤ _ := hB2
  calc (gaussVec d).real S * u ≤ 2 * τ * D / (θ * u) / p0 * u :=
        mul_le_mul_of_nonneg_right h1 hu.le
    _ = 2 * τ / (θ * p0) * D := by field_simp
    _ ≤ 191 * D := mul_le_mul_of_nonneg_right hconst hD0

end

end InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
