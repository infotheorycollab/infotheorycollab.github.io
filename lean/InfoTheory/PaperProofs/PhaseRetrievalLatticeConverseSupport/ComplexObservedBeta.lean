import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.BetaTail
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexMeasurementProjection

open MeasureTheory ProbabilityTheory InnerProductSpace Module Submodule Set
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

private theorem measurable_complex_sensing_apply {m d : ℕ} :
    let E := EuclideanSpace ℂ (Fin d)
    Measurable (fun p : E × (Fin m → E) => complexSensingMap p.2 p.1) := by
  intro E
  let G (p : E × (Fin m → E)) (i : Fin m) := ⟪p.2 i, p.1⟫_ℂ
  have hG : Measurable G := Measurable.of_eval fun i =>
    continuous_inner.measurable2 ((measurable_pi_apply i).comp measurable_snd) measurable_fst
  have hL : Measurable (WithLp.toLp 2 : (Fin m → ℂ) → EuclideanSpace ℂ (Fin m)) := by fun_prop
  change Measurable (fun p => (Real.sqrt 2 : ℂ)⁻¹ • WithLp.toLp 2 (G p))
  have hc : Measurable (fun _ : E × (Fin m → E) => (Real.sqrt 2 : ℂ)⁻¹) := measurable_const
  exact hc.smul (hL.comp hG)

/-- A complex Gaussian sensing vector is almost surely nonzero for every independent
    signal law supported on nonzero inputs. -/
theorem ae_complex_gaussian_sensing_nonzero {m d : ℕ} (hm : 1 ≤ m)
    (μ : Measure (EuclideanSpace ℂ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ≠ 0) :
    let E := EuclideanSpace ℂ (Fin d)
    let ρ : Measure (Fin m → E) := Measure.pi (fun _ => stdGaussian E)
    ∀ᵐ p ∂(μ.prod ρ), complexSensingMap p.2 p.1 ≠ 0 := by
  intro E ρ
  let S := {p : E × (Fin m → E) | complexSensingMap p.2 p.1 = 0}
  have hA : Measurable (fun p : E × (Fin m → E) => complexSensingMap p.2 p.1) :=
    measurable_complex_sensing_apply
  have hS : MeasurableSet S := hA (measurableSet_singleton _)
  rw [ae_iff]
  simp only [not_not]
  change (μ.prod ρ) S = 0
  rw [Measure.prod_apply hS]
  have hcond : ∀ᵐ x ∂μ, ρ (Prod.mk x ⁻¹' S) = 0 := by
    filter_upwards [hμ] with x hx
    let v := (‖x‖ : ℂ)⁻¹ • x
    have hv : ‖v‖ = 1 := by
      dsimp only [v]
      rw [norm_smul, norm_inv, Complex.norm_of_nonneg (norm_nonneg x),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    let j : Fin m := ⟨0, by omega⟩
    let ψ (a : Fin m → E) := ⟪v, a j⟫_ℂ
    have hEval : Measurable (Function.eval j : (Fin m → E) → E) := measurable_pi_apply j
    have hIP : Measurable (fun a : E => ⟪v, a⟫_ℂ) := by fun_prop
    have hψ : Measurable ψ := hIP.comp hEval
    have hscalar : ρ.map ψ = stdGaussian ℂ := by
      change ρ.map ((fun a : E => ⟪v, a⟫_ℂ) ∘ Function.eval j) = _
      dsimp only [ρ]
      rw [← Measure.map_map hIP hEval, Measure.pi_map_eval]
      simpa only [measure_univ, Finset.prod_const_one, one_smul] using
        stdGaussian_map_complex_inner_unit hv
    have hdim : 1 ≤ finrank ℝ ℂ := by simp [Complex.finrank_real_complex]
    have henergy : (stdGaussian ℂ).map (fun z => ‖z‖ ^ 2) =
        gammaMeasure ((finrank ℝ ℂ : ℝ) / 2) (1 / 2) := stdGaussian_map_norm_sq hdim
    have hγzero : gammaMeasure ((finrank ℝ ℂ : ℝ) / 2) (1 / 2) {0} = 0 := by
      rw [gammaMeasure, withDensity_apply _ (measurableSet_singleton _),
        Measure.restrict_eq_zero.mpr (by simp), lintegral_zero_measure]
    have hCzero : stdGaussian ℂ {0} = 0 := by
      rw [← henergy, Measure.map_apply (by fun_prop) (measurableSet_singleton _)] at hγzero
      simpa [Set.preimage, norm_eq_zero] using hγzero
    have hzero : ρ (ψ ⁻¹' {(0 : ℂ)}) = 0 := by
      rw [← Measure.map_apply hψ (measurableSet_singleton _), hscalar, hCzero]
    refine measure_mono_null ?_ hzero
    intro a ha
    have hAx : complexSensingMap a x = 0 := ha
    have hcoord := congrArg (fun z : EuclideanSpace ℂ (Fin m) => z j) hAx
    change (Real.sqrt 2 : ℂ)⁻¹ * ⟪a j, x⟫_ℂ = 0 at hcoord
    have htwo : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hinner := (mul_eq_zero.mp hcoord).resolve_left (inv_ne_zero htwo)
    have hconj : ⟪x, a j⟫_ℂ = 0 := by rw [← inner_conj_symm, hinner]; simp
    change ⟪v, a j⟫_ℂ = 0
    dsimp only [v]
    rw [inner_smul_left, hconj, mul_zero]
  rw [lintegral_congr_ae hcond, lintegral_zero]

/-- Normalization by the square root of the signal dimension preserves
    almost-sure nonvanishing of the Gaussian measurement vector. -/
theorem ae_complex_normalized_sensing_nonzero {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (μ : Measure (EuclideanSpace ℂ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ≠ 0) :
    let E := EuclideanSpace ℂ (Fin d)
    let ρ : Measure (Fin m → E) := Measure.pi (fun _ => stdGaussian E)
    ∀ᵐ p ∂(μ.prod ρ), (Real.sqrt d : ℂ)⁻¹ • complexSensingMap p.2 p.1 ≠ 0 := by
  filter_upwards [ae_complex_gaussian_sensing_nonzero hm μ hμ] with p hp
  exact smul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))) hp

/-- The distance to a line is jointly measurable in its generating vector
    and the query, including the zero generator. -/
theorem measurable_complex_line_distance {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {z w : X → E} (hz : Measurable z) (hw : Measurable w) :
    Measurable (fun a => Metric.infDist (w a) (ℂ ∙ z a : Submodule ℂ E)) := by
  let P (a : X) := (⟪z a, w a⟫_ℂ / ((‖z a‖ ^ 2 : ℝ) : ℂ)) • z a
  have hP : Measurable P :=
    ((continuous_inner.measurable2 hz hw).div (Complex.continuous_ofReal.measurable.comp (hz.norm.pow_const 2))).smul hz
  have heq (a : X) : Metric.infDist (w a) (ℂ ∙ z a : Submodule ℂ E) = ‖w a - P a‖ := by
    rw [← Submodule.dist_starProjection_eq_infDist, dist_eq_norm, Submodule.starProjection_singleton]
    rfl
  simp_rw [heq]
  exact (hw.sub hP).norm

/-- Both printed projection constants for the complex conditional kernel. The input
    dimension is (d+1), and the orthogonal complement has dimension (m-1-d). -/
theorem complex_observed_beta_kernel_tail {m d : ℕ} (hd : 1 ≤ d) (hm : d + 1 < m)
    {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    let k := m - 1 - d
    let B := betaMeasure (k : ℝ) (d : ℝ)
    B (Iic ((t / r) ^ 2)) ≤
      ENNReal.ofReal ((Real.sqrt (Real.exp 1 * ((m : ℝ) - 1) / k) * (t / r)) ^ (2 * k)) ∧
    ENNReal.ofReal ((Real.sqrt (Real.exp 1 * ((m : ℝ) - 1) / k) * (t / r)) ^ (2 * k)) ≤
      ENNReal.ofReal ((Real.sqrt (Real.exp 1 * m / k) * (t / r)) ^ (2 * k)) := by
  intro k B
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hm' : d + 1 + k = m := by dsimp [k]; omega
  have hmR : (((d + 1 : ℕ) : ℝ) + k) = m := by exact_mod_cast hm'
  have H := betaMeasure_lattice_projection_tail (β := 2) (d := d + 1) (k := k)
    (Or.inr rfl) hk (by omega) ht hr
  dsimp only at H
  have h₁ : (2 : ℝ) * (k : ℝ) / 2 = k := by ring
  have h₂ : (2 : ℝ) * (d : ℝ) / 2 = d := by ring
  simpa only [Nat.cast_ofNat, Nat.add_sub_cancel, h₁, h₂, hmR, B] using H

attribute [local irreducible] complexHouseholder complexResidualFraction complexAlignedColumn complexShadow

set_option maxHeartbeats 1300000 in
/-- The complex Gaussian sensing projection has the exact conditional Beta ratio
    on signals and observations for which the observed line and query distance are nonzero. -/
theorem complex_gaussian_observed_residual_beta_on {m d : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin (d + 1)))) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ≠ 0) (e₀ : EuclideanSpace ℂ (Fin m)) (he₀ : ‖e₀‖ = 1)
    (hd : 1 ≤ d) (hm : d + 1 < m)
    (w : EuclideanSpace ℂ (Fin (d + 1)) × EuclideanSpace ℂ (Fin m) → EuclideanSpace ℂ (Fin m))
    (hw : Measurable w) :
    let E := EuclideanSpace ℂ (Fin (d + 1))
    let F := EuclideanSpace ℂ (Fin m)
    let ρ : Measure (Fin m → E) := Measure.pi (fun _ => stdGaussian E)
    let y (p : E × (Fin m → E)) := (p.1, (Real.sqrt (d + 1) : ℂ)⁻¹ • complexSensingMap p.2 p.1)
    let κ := (μ.prod ρ).map y
    let r (q : E × F) := Metric.infDist (w q) (ℂ ∙ q.2 : Submodule ℂ F)
    let K (p : E × (Fin m → E)) := ((complexSensingMap p.2).toLinearMap.range)ᗮ
    ∀ S : Set (E × F), MeasurableSet S → (∀ q ∈ S, q.2 ≠ 0 ∧ 0 < r q) →
    let f := fun p => (y p, ‖(K p).starProjection (w (y p))‖ ^ 2 / r (y p) ^ 2)
    let σ := (μ.prod ρ).restrict (y ⁻¹' S)
    AEMeasurable f σ ∧ σ.map f =
      (κ.restrict S).prod (betaMeasure ((m - 1 - d : ℕ) : ℝ) (d : ℝ)) := by
  classical
  intro E F ρ y κ r K S hS hnonzero
  let e := EuclideanSpace.basisFun (Fin (d + 1)) ℂ 0
  let ν : Measure (Fin d → F) := Measure.pi fun _ => stdGaussian F
  let V := (ℂ ∙ e₀)ᗮ
  let D := EuclideanSpace ℂ (Fin (finrank ℂ V))
  let columns (p : E × (Fin m → E)) (j : Fin d) : F :=
    complexAlignedColumn e p.1 p.2 j.succ
  let C (p : E × (Fin m → E)) := (y p, columns p)
  let B (q : E × F) := complexHouseholder e₀ q.2 (w q)
  let query₀ (q : E × F) := complexShadow V (B q)
  have hmV : finrank ℂ V = m - 1 := by
    have hs : finrank ℂ (ℂ ∙ e₀) = 1 :=
      finrank_span_singleton (fun h => by simp [h] at he₀)
    have hsum : finrank ℂ (ℂ ∙ e₀) + finrank ℂ V = finrank ℂ F :=
      (ℂ ∙ e₀).finrank_add_finrank_orthogonal
    have hspace : finrank ℂ F = m := by simp [F]
    rw [hs, hspace] at hsum
    omega
  have hB : Measurable B := by
    have hp : Measurable (fun q : E × F => (q.2, w q)) := measurable_snd.prodMk hw
    exact (measurable_complex_householder e₀).comp hp
  have hq₀ : Measurable query₀ := (complexShadow V).continuous.measurable.comp hB
  have hdim : finrank ℂ D = finrank ℂ V := by simp [D]
  haveI : Nontrivial D := nontrivial_of_finrank_pos (show 0 < finrank ℂ D by omega)
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : D)
  let query (q : E × F) := if query₀ q = 0 then w₀ else query₀ q
  have hzero : MeasurableSet {q : E × F | query₀ q = 0} := hq₀ (measurableSet_singleton (0 : D))
  have hq : Measurable query := Measurable.ite hzero measurable_const hq₀
  have hqNorm (q : E × F) (hqz : q.2 ≠ 0) : ‖query₀ q‖ = r q := by
    let g := complexHouseholder e₀ q.2
    have hTransport := norm_aligned_column_span_residual q.2 e₀ (fun _ : Fin 0 => (0 : F))
      (w q) g (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hqz))
      (complex_householder_at_signal he₀ hqz)
    rw [show query₀ q = complexShadow V (B q) from rfl, norm_complex_shadow]
    exact hTransport.2
  have hqNZ : ∀ᵐ q ∂κ, query q ≠ 0 := by
    filter_upwards with q
    by_cases h : query₀ q = 0 <;> simp [query, h, hw₀]
  have hqGood (q : E × F) (hqS : q ∈ S) : query q = query₀ q := by
    have h : query₀ q ≠ 0 := by
      intro hz
      have H := hqNorm q (hnonzero q hqS).1
      simp [hz] at H
      exact (hnonzero q hqS).2.ne' H.symm
    simp [query, h]
  have hy : Measurable y := by
    have ha : Measurable (fun p : E × (Fin m → E) => complexSensingMap p.2 p.1) :=
      measurable_complex_sensing_apply
    have hc : Measurable (fun _ : E × (Fin m → E) => (Real.sqrt (d + 1) : ℂ)⁻¹) := measurable_const
    exact measurable_fst.prodMk (hc.smul ha)
  haveI : IsProbabilityMeasure κ := (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).2 inferInstance
  have hcols : Measurable columns := Measurable.of_eval fun j =>
    (measurable_pi_apply j.succ).comp (measurable_complex_aligned_columns (m := m) e)
  have hC : Measurable C := hy.prodMk hcols
  have hCmap : (μ.prod ρ).map C = κ.prod ν :=
    map_complex_gaussian_design_signal_measurement_tail μ hμ
  let G (q : (E × F) × (Fin d → F)) (j : Fin d) :=
    complexShadow V (complexHouseholder e₀ q.1.2 (q.2 j))
  let stat (q : (E × F) × (Fin d → F)) :=
    (q.1, complexResidualFraction (G q) (query q.1))
  have hG : Measurable G := Measurable.of_eval fun j =>
    (complexShadow V).continuous.measurable.comp
      ((measurable_complex_householder e₀).comp ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd)))
  have hpair : Measurable (fun q : (E × F) × (Fin d → F) => (G q, query q.1)) :=
    hG.prodMk (hq.comp measurable_fst)
  have hstat : Measurable stat := measurable_fst.prodMk
    ((measurable_complexResidualFraction (n := d)).comp hpair)
  have hstatlaw : (κ.prod ν).map stat =
      κ.prod (betaMeasure ((finrank ℂ V - d : ℕ) : ℝ) (d : ℝ)) :=
    map_complex_conditional_projected_residual κ e₀ V hd (by omega) Prod.snd measurable_snd query hq hqNZ
  have hax : ∀ᵐ p ∂(μ.prod ρ), p.1 ≠ 0 := by
    have hfst : ∀ᵐ x ∂((μ.prod ρ).map (Prod.fst : E × (Fin m → E) → E)), x ≠ 0 := by
      simpa only [Measure.map_fst_prod, measure_univ, one_smul] using hμ
    exact ae_of_ae_map measurable_fst.aemeasurable hfst
  have hEq : (fun p : E × (Fin m → E) =>
      (y p, ‖(K p).starProjection (w (y p))‖ ^ 2 / r (y p) ^ 2)) =ᵐ[(μ.prod ρ).restrict (y ⁻¹' S)]
        stat ∘ C := by
    filter_upwards [ae_restrict_mem (hy hS), ae_restrict_of_ae hax] with p hp hx
    have hz : (y p).2 ≠ 0 := (hnonzero (y p) hp).1
    let g := complexHouseholder e₀ (y p).2
    have hg := complex_householder_at_signal he₀ hz
    have hN := (norm_aligned_column_span_residual (y p).2 e₀ (columns p) (w (y p)) g
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)) hg).1
    have hspan := complex_measurement_tail_span_eq_range p.2 hx
    have hNum : ‖(span ℂ (Set.range (G (C p))))ᗮ.starProjection (query (y p))‖ =
        ‖(K p).starProjection (w (y p))‖ := by
      rw [hqGood _ hp]
      change ‖(span ℂ (Set.range (complexShadow V ∘ g ∘ columns p)))ᗮ.starProjection
        (complexShadow V (g (w (y p))))‖ = _
      rw [norm_complex_shadow_span_residual V (g ∘ columns p), hN]
      exact congrArg (fun U : Submodule ℂ F => ‖Uᗮ.starProjection (w (y p))‖) hspan
    change (_, _) = (y p, complexResidualFraction (G (C p)) (query (y p)))
    unfold complexResidualFraction
    rw [hNum, hqGood _ hp, hqNorm _ hz]
  have hpre : (stat ∘ C) ⁻¹' (Prod.fst ⁻¹' S) = y ⁻¹' S := rfl
  let β := betaMeasure ((m - 1 - d : ℕ) : ℝ) (d : ℝ)
  haveI : IsProbabilityMeasure β := isProbabilityMeasureBeta
    (by
      change 0 < ((m - 1 - d : ℕ) : ℝ)
      have hh : 0 < m - 1 - d := by omega
      positivity) (by positivity)
  have hSp : (Prod.fst : (E × F) × ℝ → E × F) ⁻¹' S = S ×ˢ Set.univ := by
    ext p
    simp
  have hlaw : (μ.prod ρ).map (stat ∘ C) = κ.prod β := by
    rw [← Measure.map_map hstat hC, hCmap, hstatlaw, hmV]
  constructor
  · exact ((hstat.comp hC).aemeasurable.congr hEq.symm)
  change _ = (κ.restrict S).prod β
  calc
    _ = ((μ.prod ρ).restrict ((stat ∘ C) ⁻¹' (Prod.fst ⁻¹' S))).map (stat ∘ C) := by
      rw [hpre, Measure.map_congr hEq]
    _ = ((μ.prod ρ).map (stat ∘ C)).restrict (Prod.fst ⁻¹' S) :=
      (Measure.restrict_map (hstat.comp hC) (measurable_fst hS)).symm
    _ = (κ.prod β).restrict (S ×ˢ Set.univ) := by rw [hlaw, hSp]
    _ = _ := (Measure.restrict_prod_eq_prod_univ S).symm

set_option maxHeartbeats 1000000 in
/-- The complex conditional projection bound in its integrated form, uniformly over
    measurable signal and measurement events on which the distance is positive. -/
theorem complex_gaussian_observed_projection_tail {m d : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin (d + 1)))) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ≠ 0) (hd : 1 ≤ d) (hm : d + 1 < m)
    (w : EuclideanSpace ℂ (Fin (d + 1)) × EuclideanSpace ℂ (Fin m) → EuclideanSpace ℂ (Fin m))
    (hw : Measurable w) {t : ℝ} (ht : 0 < t) :
    let E := EuclideanSpace ℂ (Fin (d + 1))
    let F := EuclideanSpace ℂ (Fin m)
    let ρ : Measure (Fin m → E) := Measure.pi (fun _ => stdGaussian E)
    let y (p : E × (Fin m → E)) := (p.1, (Real.sqrt (d + 1) : ℂ)⁻¹ • complexSensingMap p.2 p.1)
    let κ := (μ.prod ρ).map y
    let r (q : E × F) := Metric.infDist (w q) (ℂ ∙ q.2 : Submodule ℂ F)
    let K (p : E × (Fin m → E)) := ((complexSensingMap p.2).toLinearMap.range)ᗮ
    let k := m - 1 - d
    ∀ S : Set (E × F), MeasurableSet S → (∀ q ∈ S, q.2 ≠ 0 ∧ 0 < r q) →
    ((μ.prod ρ).restrict (y ⁻¹' S)) {p | ‖(K p).starProjection (w (y p))‖ ≤ t} ≤
      ∫⁻ q in S, ENNReal.ofReal ((Real.sqrt (Real.exp 1 * ((m : ℝ) - 1) / k) * (t / r q)) ^ (2 * k)) ∂κ := by
  intro E F ρ y κ r K k S hS hgood
  let e₀ := EuclideanSpace.basisFun (Fin m) ℂ ⟨0, by omega⟩
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin m) ℂ).orthonormal.norm_eq_one _
  let f (p : E × (Fin m → E)) := (y p, ‖(K p).starProjection (w (y p))‖ ^ 2 / r (y p) ^ 2)
  let σ := (μ.prod ρ).restrict (y ⁻¹' S)
  let β := betaMeasure (k : ℝ) (d : ℝ)
  have hf : AEMeasurable f σ ∧ σ.map f = (κ.restrict S).prod β :=
    complex_gaussian_observed_residual_beta_on μ hμ e₀ he₀ (by omega) hm w hw S hS hgood
  have hy : Measurable y := by
    have ha : Measurable (fun p : E × (Fin m → E) => complexSensingMap p.2 p.1) :=
      measurable_complex_sensing_apply
    have hc : Measurable (fun _ : E × (Fin m → E) => (Real.sqrt (d + 1) : ℂ)⁻¹) := measurable_const
    exact measurable_fst.prodMk (hc.smul ha)
  have hr : Measurable r := measurable_complex_line_distance measurable_snd hw
  let T := {q : (E × F) × ℝ | q.2 ≤ (t / r q.1) ^ 2}
  have hT : MeasurableSet T :=
    measurableSet_le measurable_snd ((measurable_const.div (hr.comp measurable_fst)).pow_const 2)
  have hsub : {p | ‖(K p).starProjection (w (y p))‖ ≤ t} =ᵐ[σ] f ⁻¹' T := by
    filter_upwards [ae_restrict_mem (hy hS)] with p hp
    have hpos : 0 < r (y p) := (hgood (y p) hp).2
    change ‖(K p).starProjection (w (y p))‖ ≤ t ↔
      ‖(K p).starProjection (w (y p))‖ ^ 2 / r (y p) ^ 2 ≤ (t / r (y p)) ^ 2
    rw [div_pow, div_le_div_iff_of_pos_right (pow_pos hpos _)]
    exact (sq_le_sq₀ (norm_nonneg _) ht.le).symm
  have hk : 0 < k := by dsimp [k]; omega
  haveI : IsProbabilityMeasure β := by
    apply isProbabilityMeasureBeta
    · change 0 < (k : ℝ)
      positivity
    · change 0 < (d : ℝ)
      positivity
  change σ {p | ‖(K p).starProjection (w (y p))‖ ≤ t} ≤ _
  rw [measure_congr hsub, ← Measure.map_apply_of_aemeasurable hf.1 hT, hf.2, Measure.prod_apply hT]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hS] with q hq
  change β (Iic ((t / r q) ^ 2)) ≤ _
  exact (complex_observed_beta_kernel_tail hd hm ht (hgood q hq).2).1

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
