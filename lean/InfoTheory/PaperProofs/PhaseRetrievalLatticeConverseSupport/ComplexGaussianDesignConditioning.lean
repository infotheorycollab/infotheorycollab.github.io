import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexRandomProjection
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealGaussianDesignConditioning

open MeasureTheory ProbabilityTheory InnerProductSpace Submodule Set
open scoped InnerProductSpace ComplexConjugate

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- A unitary change of coordinates that sends a nonzero signal's direction to the reference axis. -/
noncomputable def complexHouseholder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (e x : E) : E ≃ₗᵢ[ℂ] E :=
  (complexAlignment e ((‖x‖ : ℂ)⁻¹ • x)).symm

set_option maxHeartbeats 800000 in
theorem measurable_complex_householder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] (e : E) :
    Measurable (fun p : E × E => complexHouseholder e p.1 p.2) := by
  have hnorm : Measurable (fun p : E × E => (‖p.1‖ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp measurable_fst.norm
  let P (p : E × E) : E × E := ((‖p.1‖ : ℂ)⁻¹ • p.1, p.2)
  have h : Measurable P := (hnorm.inv.smul measurable_fst).prodMk measurable_snd
  change Measurable ((fun p : E × E => (complexAlignment e p.1).symm p.2) ∘ P)
  exact (measurable_complex_alignment_symm e).comp h

theorem complex_householder_symm_at_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {e x : E} (he : ‖e‖ = 1) (hx : x ≠ 0) :
    (complexHouseholder e x).symm e = (‖x‖ : ℂ)⁻¹ • x := by
  apply complex_alignment_at_reference
  rw [he, norm_smul, norm_inv, Complex.norm_of_nonneg (norm_nonneg x),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem complex_householder_at_signal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {e x : E} (he : ‖e‖ = 1) (hx : x ≠ 0) :
    complexHouseholder e x x = (‖x‖ : ℂ) • e := by
  let Q := complexHouseholder e x
  have hQ := complex_householder_symm_at_unit he hx
  have hnz : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
  apply smul_right_injective E (inv_ne_zero hnz)
  change (‖x‖ : ℂ)⁻¹ • Q x = (‖x‖ : ℂ)⁻¹ • (‖x‖ : ℂ) • e
  rw [← map_smul, ← hQ, Q.apply_symm_apply, inv_smul_smul₀ hnz]

attribute [local irreducible] complexHouseholder

set_option maxHeartbeats 800000 in
/-- A rowwise Gaussian design remains independent of the given signal after
    right rotation by the measurable Householder map determined by that signal. -/
theorem map_complex_gaussian_design_rotation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m : ℕ} {ι : Type*} [Fintype ι]
    (s : X → EuclideanSpace ℂ ι) (hs : Measurable s) (e : EuclideanSpace ℂ ι) :
    let E := EuclideanSpace ℂ ι
    let ν : Measure (Fin m → E) := Measure.pi (fun _ => stdGaussian E)
    (μ.prod ν).map (fun p => (p.1, fun j => complexHouseholder e (s p.1) (p.2 j))) = μ.prod ν := by
  intro E ν
  let G (p : X × (Fin m → E)) (j : Fin m) := complexHouseholder e (s p.1) (p.2 j)
  have hG : Measurable G := Measurable.of_eval fun j => by
    let P (p : X × (Fin m → E)) : E × E := (s p.1, p.2 j)
    have hP : Measurable P := (hs.comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
    exact (measurable_complex_householder e).comp hP
  have hν (x : X) : ν.map (fun r => G (x, r)) = ν := by
    change (Measure.pi fun _ : Fin m => stdGaussian E).map
      (fun r j => (complexHouseholder e (s x)) (r j)) = _
    rw [Measure.pi_map_pi (fun _ => (complexHouseholder e (s x)).continuous.aemeasurable)]
    let U := complexHouseholder e (s x)
    let U₀ : E ≃ₗᵢ[ℝ] E :=
      { toLinearEquiv := U.toLinearEquiv.restrictScalars ℝ, norm_map' := U.norm_map }
    have h : (stdGaussian E).map (fun a => U a) = stdGaussian E := stdGaussian_map U₀
    simp only [← show U = complexHouseholder e (s x) from rfl, h, ν]
  simpa only [Measure.map_id, id_eq] using map_prod_of_ae_fiber_law μ ν ν measurable_id hG
    (Filter.Eventually.of_forall hν)

/-- Conjugated coordinates of circular Gaussian rows give independent Gaussian columns. -/
theorem map_complex_stdGaussian_rows_columns {m d : ℕ} :
    (Measure.pi (fun _ : Fin m => stdGaussian (EuclideanSpace ℂ (Fin d)))).map
      (fun a j => WithLp.toLp 2 (fun i => conj (a i j))) =
      Measure.pi (fun _ : Fin d => stdGaussian (EuclideanSpace ℂ (Fin m))) := by
  let E := EuclideanSpace ℂ (Fin d)
  let F := EuclideanSpace ℂ (Fin m)
  let μ := Measure.pi (fun _ : Fin m => stdGaussian E)
  let ν := stdGaussian ℂ
  let G (a : Fin m → E) (i : Fin m) := fun j => conj (a i j)
  let T (a : Fin m → Fin d → ℂ) (j : Fin d) (i : Fin m) := a i j
  let H (x : Fin d → Fin m → ℂ) (j : Fin d) : F := WithLp.toLp 2 (x j)
  let C (x : E) (j : Fin d) := conj (x j)
  have hofLp : Measurable (WithLp.ofLp : E → Fin d → ℂ) := by dsimp [E]; fun_prop
  have hC : Measurable C := Measurable.of_eval fun j =>
    Complex.continuous_conj.measurable.comp ((measurable_pi_apply j).comp hofLp)
  have htoLp : Measurable (WithLp.toLp 2 : (Fin m → ℂ) → F) := by fun_prop
  have hG : Measurable G := Measurable.of_eval fun i => hC.comp (measurable_pi_apply i)
  have hT : Measurable T := by fun_prop
  have hH : Measurable H := Measurable.of_eval fun j => htoLp.comp (measurable_pi_apply j)
  have hentry : (stdGaussian E).map C = Measure.pi (fun _ : Fin d => ν) := by
    have h : stdGaussian E = (Measure.pi (fun _ : Fin d => ν)).map (WithLp.toLp 2) :=
      (stdGaussian_piLp (fun _ : Fin d => ℂ)).symm
    rw [h, Measure.map_map hC (by fun_prop)]
    change (Measure.pi fun _ : Fin d => ν).map (fun a j => conj (a j)) = _
    rw [Measure.pi_map_pi (fun _ => Complex.continuous_conj.measurable.aemeasurable)]
    have hc : ν.map (fun z => conj z) = ν := stdGaussian_map Complex.conjLIE
    simp only [hc]
  have hGrow : μ.map G = Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin d => ν)) := by
    rw [Measure.pi_map_pi (fun _ => hC.aemeasurable)]
    exact congrArg Measure.pi (funext fun _ : Fin m => hentry)
  have hcol : (Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin d => ν))).map T =
      Measure.pi (fun _ : Fin d => Measure.pi (fun _ : Fin m => ν)) := map_pi_pi_transpose ν
  have hHcol : (Measure.pi (fun _ : Fin d => Measure.pi (fun _ : Fin m => ν))).map H =
      Measure.pi (fun _ : Fin d => stdGaussian F) := by
    rw [Measure.pi_map_pi (fun _ => htoLp.aemeasurable)]
    exact congrArg Measure.pi (funext fun _ : Fin d => stdGaussian_piLp (fun _ : Fin m => ℂ))
  change μ.map (H ∘ T ∘ G) = _
  rw [← Measure.map_map hH (hT.comp hG), ← Measure.map_map hT hG, hGrow, hcol, hHcol]

/-- The aligned column has raw complex coordinate variance two. Dividing it by
    `√2` gives the column of the circular sensing map in the rotated basis. -/
noncomputable def complexAlignedColumn {m d : ℕ} (e x : EuclideanSpace ℂ (Fin d))
    (a : Fin m → EuclideanSpace ℂ (Fin d)) (j : Fin d) : EuclideanSpace ℂ (Fin m) :=
  WithLp.toLp 2 (fun i => conj (complexHouseholder e x (a i) j))

theorem measurable_complex_aligned_columns {m d : ℕ} (e : EuclideanSpace ℂ (Fin d)) :
    Measurable (fun p : EuclideanSpace ℂ (Fin d) × (Fin m → EuclideanSpace ℂ (Fin d)) =>
      complexAlignedColumn e p.1 p.2) := by
  let E := EuclideanSpace ℂ (Fin d)
  let F := EuclideanSpace ℂ (Fin m)
  have hofLp : Measurable (WithLp.ofLp : E → Fin d → ℂ) := by dsimp [E]; fun_prop
  have hToLp : Measurable (WithLp.toLp 2 : (Fin m → ℂ) → F) := by fun_prop
  have hR (i : Fin m) : Measurable (fun p : E × (Fin m → E) => complexHouseholder e p.1 (p.2 i)) :=
    (measurable_complex_householder e).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  exact Measurable.of_eval fun j => hToLp.comp (Measurable.of_eval fun i =>
    Complex.continuous_conj.measurable.comp
      ((measurable_pi_apply j).comp (hofLp.comp (hR i))))

theorem complex_aligned_column_eq_sensing_basis {m d : ℕ}
    (e x : EuclideanSpace ℂ (Fin d)) (a : Fin m → EuclideanSpace ℂ (Fin d)) (j : Fin d) :
    complexAlignedColumn e x a j = (Real.sqrt 2 : ℂ) •
      complexSensingMap a ((complexHouseholder e x).symm (EuclideanSpace.basisFun (Fin d) ℂ j)) := by
  let Q := complexHouseholder e x
  let b := EuclideanSpace.basisFun (Fin d) ℂ j
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  apply WithLp.ofLp_injective 2
  funext i
  change conj (Q (a i) j) = (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹ * ⟪a i, Q.symm b⟫_ℂ)
  rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul, ← EuclideanSpace.basisFun_inner]
  change conj ⟪b, Q (a i)⟫_ℂ = ⟪a i, Q.symm b⟫_ℂ
  rw [inner_conj_symm, ← Q.inner_map_map (a i), Q.apply_symm_apply]

theorem complex_aligned_first_column {m d : ℕ}
    (a : Fin m → EuclideanSpace ℂ (Fin (d + 1))) {x : EuclideanSpace ℂ (Fin (d + 1))}
    (hx : x ≠ 0) :
    let e := EuclideanSpace.basisFun (Fin (d + 1)) ℂ 0
    complexAlignedColumn e x a 0 = ((Real.sqrt 2 : ℂ) * (‖x‖ : ℂ)⁻¹) • complexSensingMap a x := by
  intro e
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin (d + 1)) ℂ).orthonormal.norm_eq_one _
  rw [complex_aligned_column_eq_sensing_basis,
    complex_householder_symm_at_unit he hx, map_smul, smul_smul]

/-- After rotation determined by the signal, the Gaussian columns are still
    independent of the signal and mutually independent. -/
theorem map_signal_complex_gaussian_rows_rotated_columns {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m d : ℕ}
    (signal : X → EuclideanSpace ℂ (Fin d)) (hs : Measurable signal)
    (e : EuclideanSpace ℂ (Fin d)) :
    let ρ := Measure.pi (fun _ : Fin m => stdGaussian (EuclideanSpace ℂ (Fin d)))
    let ν := Measure.pi (fun _ : Fin d => stdGaussian (EuclideanSpace ℂ (Fin m)))
    (μ.prod ρ).map (fun p => (p.1, complexAlignedColumn e (signal p.1) p.2)) = μ.prod ν := by
  intro ρ ν
  let E := EuclideanSpace ℂ (Fin d)
  let F := EuclideanSpace ℂ (Fin m)
  let R (p : X × (Fin m → E)) := (p.1, fun i => complexHouseholder e (signal p.1) (p.2 i))
  let C (a : Fin m → E) (j : Fin d) : F := WithLp.toLp 2 (fun i => conj (a i j))
  have hR : Measurable R := measurable_fst.prodMk (Measurable.of_eval fun i =>
    (measurable_complex_householder e).comp
      ((hs.comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)))
  have hofLp : Measurable (WithLp.ofLp : E → Fin d → ℂ) := by dsimp [E]; fun_prop
  have htoLp : Measurable (WithLp.toLp 2 : (Fin m → ℂ) → F) := by fun_prop

  have hC : Measurable C := Measurable.of_eval fun j =>
    htoLp.comp (Measurable.of_eval fun i =>
      Complex.continuous_conj.measurable.comp
        ((measurable_pi_apply j).comp (hofLp.comp (measurable_pi_apply i))))
  change (μ.prod ρ).map (Prod.map id C ∘ R) = μ.prod ν
  have hRlaw : (μ.prod ρ).map R = μ.prod ρ :=
    map_complex_gaussian_design_rotation μ signal hs (m := m) e
  have hm : Measurable (Prod.map (id : X → X) C) := measurable_id.prodMap hC
  rw [← Measure.map_map hm hR,
    hRlaw, ← Measure.map_prod_map _ _ measurable_id hC, Measure.map_id]
  exact congrArg (Measure.prod μ) map_complex_stdGaussian_rows_columns

set_option maxHeartbeats 800000 in
/-- For an independent signal and complex Gaussian design, the remaining rotated
    columns are independent of the signal and its normalized measurement vector. -/
theorem map_complex_gaussian_design_signal_measurement_tail {m d : ℕ}
    (μ : Measure (EuclideanSpace ℂ (Fin (d + 1)))) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ≠ 0) :
    let E := EuclideanSpace ℂ (Fin (d + 1))
    let F := EuclideanSpace ℂ (Fin m)
    let e := EuclideanSpace.basisFun (Fin (d + 1)) ℂ 0
    let ρ : Measure (Fin m → E) := Measure.pi (fun _ => stdGaussian E)
    let ν : Measure F := stdGaussian F
    let τ : Measure (Fin d → F) := Measure.pi (fun _ => ν)
    let measurePair (p : E × (Fin m → E)) := (p.1, (Real.sqrt (d + 1) : ℂ)⁻¹ • complexSensingMap p.2 p.1)
    (μ.prod ρ).map (fun p => (measurePair p, fun j =>
      complexAlignedColumn e p.1 p.2 j.succ)) = ((μ.prod ρ).map measurePair).prod τ := by
  intro E F e ρ ν τ measurePair
  let columns (p : E × (Fin m → E)) (j : Fin (d + 1)) : F :=
    complexAlignedColumn e p.1 p.2 j
  let C (p : E × (Fin m → E)) := (p.1, columns p)
  let ψ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => F) 0)
  let φ : (E × F) × (Fin d → F) ≃ᵐ E × (F × (Fin d → F)) := MeasurableEquiv.prodAssoc
  let B (p : E × F) := (p.1, ((‖p.1‖ : ℂ) / ((Real.sqrt 2 : ℂ) * (Real.sqrt (d + 1) : ℂ))) • p.2)
  have hColumns : Measurable columns := measurable_complex_aligned_columns (m := m) e
  have hC : Measurable C := measurable_fst.prodMk hColumns
  have hB : Measurable B := by fun_prop
  have hClaw : (μ.prod ρ).map C = μ.prod (Measure.pi (fun _ : Fin (d + 1) => ν)) :=
    map_signal_complex_gaussian_rows_rotated_columns μ id measurable_id e
  have hψ : (Measure.pi (fun _ : Fin (d + 1) => ν)).map ψ = ν.prod τ := by
    exact (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => ν) (0 : Fin (d + 1))).map_eq
  have hφ : (μ.prod (ν.prod τ)).map φ.symm = (μ.prod ν).prod τ :=
    (measurePreserving_prodAssoc μ ν τ).symm.map_eq
  let L := Prod.map B id ∘ φ.symm ∘ Prod.map id ψ ∘ C
  have hL : (μ.prod ρ).map L = ((μ.prod ν).map B).prod τ := by
    have h₁ : Measurable (Prod.map B (id : (Fin d → F) → (Fin d → F))) := hB.prodMap measurable_id
    have h₂ : Measurable (Prod.map (id : E → E) ψ) := measurable_id.prodMap ψ.measurable
    unfold L
    rw [← Measure.map_map h₁ (φ.symm.measurable.comp (h₂.comp hC)),
      ← Measure.map_map φ.symm.measurable (h₂.comp hC), ← Measure.map_map h₂ hC, hClaw,
      ← Measure.map_prod_map _ _ measurable_id ψ.measurable, Measure.map_id, hψ, hφ,
      ← Measure.map_prod_map _ _ hB measurable_id, Measure.map_id]
  have hpt (p : E × (Fin m → E)) (hx : p.1 ≠ 0) :
      L p = (measurePair p, fun j : Fin d => columns p j.succ) := by
    have H : columns p 0 = ((Real.sqrt 2 : ℂ) * (‖p.1‖ : ℂ)⁻¹) • complexSensingMap p.2 p.1 :=
      complex_aligned_first_column p.2 hx
    have hH : ((‖p.1‖ : ℂ) / ((Real.sqrt 2 : ℂ) * (Real.sqrt (d + 1) : ℂ))) • columns p 0 =
        (Real.sqrt (d + 1) : ℂ)⁻¹ • complexSensingMap p.2 p.1 := by
      rw [H, smul_smul]
      congr 1
      have h₂ : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hd : (Real.sqrt (d + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hx' : (‖p.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)
      field_simp
    change ((p.1, ((‖p.1‖ : ℂ) / ((Real.sqrt 2 : ℂ) * (Real.sqrt (d + 1) : ℂ))) • columns p 0), fun j : Fin d => columns p j.succ) = _
    rw [hH]
  have hnonzero : ∀ᵐ p ∂(μ.prod ρ), p.1 ≠ 0 := by
    have hfst : ∀ᵐ x ∂((μ.prod ρ).map (Prod.fst : E × (Fin m → E) → E)), x ≠ 0 := by
      simpa only [Measure.map_fst_prod, measure_univ, one_smul] using hμ
    exact ae_of_ae_map measurable_fst.aemeasurable hfst
  have heq : L =ᵐ[μ.prod ρ] (fun p => (measurePair p, fun j : Fin d => columns p j.succ)) := by
    filter_upwards [hnonzero] with p hp using hpt p hp
  have hpair : (μ.prod ρ).map measurePair = (μ.prod ν).map B := by
    have hmeasL : Measurable L := by
      unfold L
      exact (hB.prodMap measurable_id).comp
        (φ.symm.measurable.comp ((measurable_id.prodMap ψ.measurable).comp hC))
    have heq' : Prod.fst ∘ L =ᵐ[μ.prod ρ] measurePair :=
      heq.mono (fun _ h => congrArg Prod.fst h)
    rw [← Measure.map_congr heq', ← Measure.map_map measurable_fst hmeasL, hL, Measure.map_fst_prod]
    simp
  change (μ.prod ρ).map (fun p => (measurePair p, fun j : Fin d => columns p j.succ)) = _
  rw [← Measure.map_congr heq, hL, hpair]

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
