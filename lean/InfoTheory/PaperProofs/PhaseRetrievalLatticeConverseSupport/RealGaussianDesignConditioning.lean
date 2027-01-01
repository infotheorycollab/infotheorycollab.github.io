import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealGaussianMatrix
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

open MeasureTheory ProbabilityTheory InnerProductSpace Submodule Set
open scoped RealInnerProductSpace

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Householder reflection sending the unit reference vector toward the signal direction. -/
noncomputable def realHouseholder (e x : E) : E ≃ₗᵢ[ℝ] E :=
  (ℝ ∙ (e - ‖x‖⁻¹ • x))ᗮ.reflection

/-- The rotation sending a fixed unit vector to the normalized signal can be chosen measurably. -/
theorem measurable_real_householder (e : E) :
    Measurable (fun p : E × E => realHouseholder e p.1 p.2) := by
  let u (p : E × E) := e - ‖p.1‖⁻¹ • p.1
  have hu : Measurable u := measurable_const.sub ((measurable_fst.norm.inv).smul measurable_fst)
  have heq (p : E × E) : realHouseholder e p.1 p.2 =
      -(2 • (⟪u p, p.2⟫ / ‖u p‖ ^ 2) • u p - p.2) := by
    rw [realHouseholder, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    rfl
  simp_rw [heq, two_nsmul]
  let M (p : E × E) := (⟪u p, p.2⟫ / ‖u p‖ ^ 2) • u p
  have hM : Measurable M :=
    ((continuous_inner.measurable2 hu measurable_snd).div (hu.norm.pow_const 2)).smul hu
  change Measurable (-(M + M - Prod.snd))
  exact ((hM.add hM).sub measurable_snd).neg

theorem real_householder_at_unit {e x : E} (he : ‖e‖ = 1) (hx : x ≠ 0) :
    realHouseholder e x e = ‖x‖⁻¹ • x := by
  apply Submodule.reflection_sub
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

attribute [local irreducible] realHouseholder

set_option maxHeartbeats 800000 in
/-- A rowwise Gaussian design remains independent of the given signal after
    right rotation by the measurable Householder map determined by that signal. -/
theorem map_real_gaussian_design_rotation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m : ℕ} (s : X → E) (hs : Measurable s) (e : E) :
    let ν : Measure (Fin m → E) := Measure.pi (fun _ => stdGaussian E)
    (μ.prod ν).map (fun p => (p.1, fun j => realHouseholder e (s p.1) (p.2 j))) = μ.prod ν := by
  intro ν
  let G (p : X × (Fin m → E)) (j : Fin m) := realHouseholder e (s p.1) (p.2 j)
  have hG : Measurable G := Measurable.of_eval fun j => by
    let P (p : X × (Fin m → E)) : E × E := (s p.1, p.2 j)
    have hP : Measurable P := (hs.comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd)
    exact (measurable_real_householder e).comp hP
  have hν (x : X) : ν.map (fun r => G (x, r)) = ν := by
    change (Measure.pi fun _ : Fin m => stdGaussian E).map
      (fun r j => (realHouseholder e (s x)) (r j)) = _
    rw [Measure.pi_map_pi (fun _ => (realHouseholder e (s x)).continuous.aemeasurable)]
    simp only [stdGaussian_map, ν]
  simpa only [Measure.map_id, id_eq] using map_prod_of_ae_fiber_law μ ν ν measurable_id hG
    (Filter.Eventually.of_forall hν)

/-- Uncurrying a finite array of independent entries preserves the scalar product law. -/
theorem map_pi_pi_uncurry {ι κ F : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace F]
    (μ : Measure F) [IsProbabilityMeasure μ] :
    (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ).map
      (MeasurableEquiv.curry ι κ F).symm = Measure.pi (fun _ : ι × κ => μ) := by
  let e := MeasurableEquiv.curry ι κ F
  symm
  apply Measure.pi_eq
  intro s hs
  change ((Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ).map e.symm) (Set.univ.pi s) = _
  rw [e.symm.map_apply (Set.univ.pi s)]
  have heq : e.symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i : ι => Set.univ.pi (fun j : κ => s (i,j))) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h i j
      exact h (i,j)
    · rintro h ⟨i,j⟩
      exact h i j
  rw [heq, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  simpa only [Finset.univ_product_univ] using
    (Finset.prod_product (Finset.univ : Finset ι) (Finset.univ : Finset κ) (fun ij => μ (s ij))).symm

/-- Transposition of independent entries preserves their product law for arbitrary rectangles. -/
theorem map_pi_pi_transpose {F : Type*} [MeasurableSpace F] (μ : Measure F) [IsProbabilityMeasure μ]
    {m d : ℕ} :
    (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin d => μ).map
      (fun a : Fin m → Fin d → F => fun j i => a i j) =
      Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin m => μ := by
  let e := MeasurableEquiv.curry (Fin m) (Fin d) F
  let e' := MeasurableEquiv.curry (Fin d) (Fin m) F
  let p := MeasurableEquiv.piCongrLeft (fun _ : Fin d × Fin m => F) (Equiv.prodComm (Fin m) (Fin d))
  have hT : (fun a : Fin m → Fin d → F => fun j i => a i j) = e' ∘ (p ∘ e.symm) := rfl
  have hp : (Measure.pi fun _ : Fin m × Fin d => μ).map p =
      Measure.pi (fun _ : Fin d × Fin m => μ) :=
    Measure.pi_map_piCongrLeft (Equiv.prodComm (Fin m) (Fin d)) (fun _ => μ)
  rw [hT, ← Measure.map_map e'.measurable (p.measurable.comp e.symm.measurable),
    ← Measure.map_map p.measurable e.symm.measurable, map_pi_pi_uncurry,
    hp, ← map_pi_pi_uncurry (ι := Fin d) (κ := Fin m) μ,
    Measure.map_map e'.measurable e'.symm.measurable]
  simp only [e', MeasurableEquiv.self_comp_symm, Measure.map_id]

/-- Independent Gaussian row vectors give independent Gaussian columns. -/
theorem map_stdGaussian_rows_columns {m d : ℕ} :
    (Measure.pi (fun _ : Fin m => stdGaussian (EuclideanSpace ℝ (Fin d)))).map
      (fun a j => WithLp.toLp 2 (fun i => a i j)) =
      Measure.pi (fun _ : Fin d => stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let F := EuclideanSpace ℝ (Fin m)
  let μ := Measure.pi (fun _ : Fin m => stdGaussian E)
  let ν := gaussianReal 0 1
  let G (a : Fin m → E) (i : Fin m) := (a i).ofLp
  let T (a : Fin m → Fin d → ℝ) (j : Fin d) (i : Fin m) := a i j
  let H (x : Fin d → Fin m → ℝ) (j : Fin d) : F := WithLp.toLp 2 (x j)
  have hofLp : Measurable (WithLp.ofLp : E → Fin d → ℝ) := by dsimp [E]; fun_prop
  have htoLp : Measurable (WithLp.toLp 2 : (Fin m → ℝ) → F) := by fun_prop
  have hG : Measurable G := Measurable.of_eval fun i => hofLp.comp (measurable_pi_apply i)
  have hT : Measurable T := by fun_prop
  have hH : Measurable H := Measurable.of_eval fun j => htoLp.comp (measurable_pi_apply j)
  have hentry : (stdGaussian E).map (WithLp.ofLp : E → Fin d → ℝ) =
      Measure.pi (fun _ : Fin d => ν) := by
    have h : stdGaussian E = (Measure.pi (fun _ : Fin d => ν)).map (WithLp.toLp 2) :=
      map_pi_eq_stdGaussian.symm
    rw [h, Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  have hGrow : μ.map G = Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin d => ν)) := by
    rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable (WithLp.ofLp : E → Fin d → ℝ)).aemeasurable)]
    exact congrArg Measure.pi (funext fun _ : Fin m => hentry)
  have hcol : (Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin d => ν))).map T =
      Measure.pi (fun _ : Fin d => Measure.pi (fun _ : Fin m => ν)) := map_pi_pi_transpose ν
  have hHcol : (Measure.pi (fun _ : Fin d => Measure.pi (fun _ : Fin m => ν))).map H =
      Measure.pi (fun _ : Fin d => stdGaussian F) := by
    rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable (WithLp.toLp 2 : (Fin m → ℝ) → F)).aemeasurable)]
    exact congrArg Measure.pi (funext fun _ : Fin d => map_pi_eq_stdGaussian)
  change μ.map (H ∘ T ∘ G) = _
  rw [← Measure.map_map hH (hT.comp hG), ← Measure.map_map hT hG, hGrow, hcol, hHcol]

/-- After rotation determined by the signal, the Gaussian columns are still
    independent of the signal and mutually independent. -/
theorem map_signal_gaussian_rows_rotated_columns {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {m d : ℕ}
    (signal : X → EuclideanSpace ℝ (Fin d)) (hs : Measurable signal)
    (e : EuclideanSpace ℝ (Fin d)) :
    let ρ := Measure.pi (fun _ : Fin m => stdGaussian (EuclideanSpace ℝ (Fin d)))
    let ν := Measure.pi (fun _ : Fin d => stdGaussian (EuclideanSpace ℝ (Fin m)))
    (μ.prod ρ).map (fun p => (p.1, fun j =>
      WithLp.toLp 2 (fun i => realHouseholder e (signal p.1) (p.2 i) j))) = μ.prod ν := by
  intro ρ ν
  let E := EuclideanSpace ℝ (Fin d)
  let F := EuclideanSpace ℝ (Fin m)
  let R (p : X × (Fin m → E)) := (p.1, fun i => realHouseholder e (signal p.1) (p.2 i))
  let C (a : Fin m → E) (j : Fin d) : F := WithLp.toLp 2 (fun i => a i j)
  have hR : Measurable R := measurable_fst.prodMk (Measurable.of_eval fun i =>
    (measurable_real_householder e).comp
      ((hs.comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)))
  have hofLp : Measurable (WithLp.ofLp : E → Fin d → ℝ) := by dsimp [E]; fun_prop
  have htoLp : Measurable (WithLp.toLp 2 : (Fin m → ℝ) → F) := by fun_prop

  have hC : Measurable C := Measurable.of_eval fun j =>
    htoLp.comp (Measurable.of_eval fun i =>
      (measurable_pi_apply j).comp (hofLp.comp (measurable_pi_apply i)))
  change (μ.prod ρ).map (Prod.map id C ∘ R) = μ.prod ν
  have hRlaw : (μ.prod ρ).map R = μ.prod ρ :=
    map_real_gaussian_design_rotation μ signal hs (m := m) e
  have hm : Measurable (Prod.map (id : X → X) C) := measurable_id.prodMap hC
  rw [← Measure.map_map hm hR,
    hRlaw, ← Measure.map_prod_map _ _ measurable_id hC, Measure.map_id]
  exact congrArg (Measure.prod μ) map_stdGaussian_rows_columns

/-- The first signal-aligned column is the measurement vector times a known signal norm. -/
theorem real_householder_first_column {m d : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin (d + 1))) {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : x ≠ 0) :
    let e := EuclideanSpace.basisFun (Fin (d + 1)) ℝ 0
    WithLp.toLp 2 (fun i => realHouseholder e x (a i) 0) = ‖x‖⁻¹ • realSensingMap a x := by
  intro e
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).orthonormal.norm_eq_one _
  let Q := realHouseholder e x
  have hQe : Q e = ‖x‖⁻¹ • x := real_householder_at_unit he hx
  have hQQ (v : EuclideanSpace ℝ (Fin (d + 1))) : Q (Q v) = v := by
    unfold Q realHouseholder
    exact Submodule.reflection_reflection _ v
  apply WithLp.ofLp_injective 2
  funext i
  change Q (a i) 0 = ‖x‖⁻¹ * ⟪a i, x⟫
  rw [← EuclideanSpace.inner_basisFun_real]
  change ⟪Q (a i), e⟫ = _
  calc
    _ = ⟪Q (a i), Q (Q e)⟫ := by rw [hQQ]
    _ = ⟪a i, Q e⟫ := Q.inner_map_map _ _
    _ = _ := by rw [hQe, inner_smul_right]

set_option maxHeartbeats 800000 in
/-- For an independent signal and real Gaussian design, the remaining rotated
    columns are independent of the signal and its normalized measurement vector. -/
theorem map_real_gaussian_design_signal_measurement_tail {m d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin (d + 1)))) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ≠ 0) :
    let E := EuclideanSpace ℝ (Fin (d + 1))
    let F := EuclideanSpace ℝ (Fin m)
    let e := EuclideanSpace.basisFun (Fin (d + 1)) ℝ 0
    let ρ : Measure (Fin m → E) := Measure.pi (fun _ => stdGaussian E)
    let ν : Measure F := stdGaussian F
    let τ : Measure (Fin d → F) := Measure.pi (fun _ => ν)
    let measurePair (p : E × (Fin m → E)) := (p.1, (Real.sqrt (d + 1))⁻¹ • realSensingMap p.2 p.1)
    (μ.prod ρ).map (fun p => (measurePair p, fun j =>
      WithLp.toLp 2 (fun i => realHouseholder e p.1 (p.2 i) j.succ))) = ((μ.prod ρ).map measurePair).prod τ := by
  intro E F e ρ ν τ measurePair
  let columns (p : E × (Fin m → E)) (j : Fin (d + 1)) : F :=
    WithLp.toLp 2 (fun i => realHouseholder e p.1 (p.2 i) j)
  let C (p : E × (Fin m → E)) := (p.1, columns p)
  let ψ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => F) 0)
  let φ : (E × F) × (Fin d → F) ≃ᵐ E × (F × (Fin d → F)) := MeasurableEquiv.prodAssoc
  let B (p : E × F) := (p.1, (‖p.1‖ / Real.sqrt (d + 1)) • p.2)
  have hofLp : Measurable (WithLp.ofLp : E → Fin (d + 1) → ℝ) := by dsimp [E]; fun_prop
  have hMeasRot : Measurable (fun p : E × E => realHouseholder e p.1 p.2) :=
    measurable_real_householder (E := E) e
  have hRot (i : Fin m) : Measurable (fun p : E × (Fin m → E) =>
      realHouseholder e p.1 (p.2 i)) := by
    let pᵢ (p : E × (Fin m → E)) : E × E := (p.1, p.2 i)
    have hp : Measurable pᵢ := measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    change Measurable ((fun p : E × E => realHouseholder e p.1 p.2) ∘ pᵢ)
    exact hMeasRot.comp hp
  have hColumns : Measurable columns := Measurable.of_eval fun j => by
    have hToLp : Measurable (WithLp.toLp 2 : (Fin m → ℝ) → F) := by fun_prop
    exact hToLp.comp (Measurable.of_eval fun i =>
      (measurable_pi_apply j).comp (hofLp.comp (hRot i)))
  have hC : Measurable C := measurable_fst.prodMk hColumns
  have hB : Measurable B := by fun_prop
  have hClaw : (μ.prod ρ).map C = μ.prod (Measure.pi (fun _ : Fin (d + 1) => ν)) :=
    map_signal_gaussian_rows_rotated_columns μ id measurable_id e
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
    have H : columns p 0 = ‖p.1‖⁻¹ • realSensingMap p.2 p.1 :=
      real_householder_first_column p.2 hx
    have hH : (‖p.1‖ / Real.sqrt (d + 1)) • columns p 0 =
        (Real.sqrt (d + 1))⁻¹ • realSensingMap p.2 p.1 := by
      rw [H, smul_smul]
      congr 1
      field_simp [norm_ne_zero_iff.mpr hx]
    change ((p.1, (‖p.1‖ / Real.sqrt (d + 1)) • columns p 0), fun j : Fin d => columns p j.succ) = _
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
