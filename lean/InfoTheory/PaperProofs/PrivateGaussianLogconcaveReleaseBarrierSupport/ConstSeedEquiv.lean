import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Proposition 1: Constant-Seed Equivariance Equivalence

Formalizes Proposition~\ref{prop:const-seed-equiv}: when the public seed `R ≡ r₀` is constant
and the scale law `S_law` has finite positive second moment `σ_S² = E[S²] > 0`, output-law
affine equivariance `Y(AD + a) =^d A Y(D) + a` holds if and only if the mechanism is
parameter affine-equivariant (`p(AD+a) = p(D)`, and when `p(D) > 0`,
`b(AD+a) = Ab(D) + a` and `V(AD+a) = A V(D) Aᵀ`).
-/

open scoped BigOperators NNReal Real Matrix MatrixOrder
open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier

/-- Polar decomposition for two matrices with the same Gram matrix:
if `M₁ * M₁ᵀ = M₂ * M₂ᵀ`, then there exists an orthogonal matrix `U` (`Uᵀ * U = 1`)
such that `M₁ = M₂ * U`. Works for arbitrary (possibly singular) matrices. -/
theorem exists_orthogonal_mul_eq_of_mul_transpose_eq {d : ℕ} (M₁ M₂ : Mat d)
    (hgram : M₁ * M₁ᵀ = M₂ * M₂ᵀ) :
    ∃ U : Mat d, IsOrthogonal U ∧ M₁ = M₂ * U := by
  -- Work on E = EuclideanSpace ℝ (Fin d) with B₁ = M₁ᵀ, B₂ = M₂ᵀ (so B₁ᵀ B₁ = B₂ᵀ B₂).
  let E := EuclideanSpace ℝ (Fin d)
  let e : E ≃ₗ[ℝ] Vec d := EuclideanSpace.equiv (Fin d) ℝ
  let f₁ : E →ₗ[ℝ] E := e.symm.toLinearMap ∘ₗ M₁ᵀ.toLin' ∘ₗ e.toLinearMap
  let f₂ : E →ₗ[ℝ] E := e.symm.toLinearMap ∘ₗ M₂ᵀ.toLin' ∘ₗ e.toLinearMap
  -- ‖f₁ x‖ = ‖f₂ x‖ for all x ∈ E
  have hnorm_eq : ∀ x : E, ‖f₁ x‖ = ‖f₂ x‖ := by
    intro x
    have hsq : ∀ M : Mat d, ‖(e.symm (Mᵀ.mulVec (e x)) : E)‖ ^ 2 =
        dot (e x) ((M * Mᵀ).mulVec (e x)) := by
      intro M
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ i : Fin d, ‖(e.symm (Mᵀ.mulVec (e x)) : E) i‖ ^ 2 =
          dot (Mᵀ.mulVec (e x)) (Mᵀ.mulVec (e x)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        change ‖Mᵀ.mulVec (e x) i‖ ^ 2 = Mᵀ.mulVec (e x) i * Mᵀ.mulVec (e x) i
        rw [Real.norm_eq_abs, sq_abs, sq]
      rw [h1, dot_mulVec_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec]
    have h1 : ‖f₁ x‖ ^ 2 = ‖f₂ x‖ ^ 2 := by
      change ‖(e.symm (M₁ᵀ.mulVec (e x)) : E)‖ ^ 2 = ‖(e.symm (M₂ᵀ.mulVec (e x)) : E)‖ ^ 2
      rw [hsq M₁, hsq M₂, hgram]
    nlinarith [norm_nonneg (f₁ x), norm_nonneg (f₂ x)]
  -- Define linear isometry L : range f₂ →ₗᵢ[ℝ] E sending f₂ x ↦ f₁ x
  let S : Submodule ℝ E := LinearMap.range f₂
  have hwell : ∀ x y : E, f₂ x = f₂ y → f₁ x = f₁ y := by
    intro x y hxy
    have h0 : ‖f₁ (x - y)‖ = 0 := by
      rw [hnorm_eq, map_sub, hxy, sub_self, norm_zero]
    rw [map_sub, norm_eq_zero, sub_eq_zero] at h0
    exact h0
  let L_fun : S → E := fun s => f₁ (Classical.choose s.2)
  have hL_apply : ∀ x : E, L_fun ⟨f₂ x, ⟨x, rfl⟩⟩ = f₁ x := fun x =>
    hwell _ x (Classical.choose_spec (⟨x, rfl⟩ : f₂ x ∈ S))
  let L_lin : S →ₗ[ℝ] E :=
    { toFun := L_fun
      map_add' := by
        rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
        have hsum : (⟨f₂ x, ⟨x, rfl⟩⟩ : S) + ⟨f₂ y, ⟨y, rfl⟩⟩ = ⟨f₂ (x + y), ⟨x + y, rfl⟩⟩ := by
          ext; simp [map_add]
        rw [hsum, hL_apply, hL_apply, hL_apply, map_add]
      map_smul' := by
        rintro c ⟨_, x, rfl⟩
        have hsm : c • (⟨f₂ x, ⟨x, rfl⟩⟩ : S) = ⟨f₂ (c • x), ⟨c • x, rfl⟩⟩ := by
          ext; simp [map_smul]
        rw [hsm, hL_apply, hL_apply, map_smul]; rfl }
  let L : S →ₗᵢ[ℝ] E :=
    { toLinearMap := L_lin
      norm_map' := by
        rintro ⟨_, x, rfl⟩
        change ‖L_fun ⟨f₂ x, ⟨x, rfl⟩⟩‖ = ‖f₂ x‖
        rw [hL_apply, hnorm_eq] }
  -- Extend L to Q : E →ₗᵢ[ℝ] E
  let Q : E →ₗᵢ[ℝ] E := L.extend
  have hQ_f2 : ∀ x : E, Q (f₂ x) = f₁ x := by
    intro x
    have h1 := LinearIsometry.extend_apply L ⟨f₂ x, ⟨x, rfl⟩⟩
    exact h1.trans (hL_apply x)
  -- Convert Q to a matrix Qmat : Mat d
  let Qmat : Mat d := LinearMap.toMatrix' (e.toLinearMap ∘ₗ Q.toLinearMap ∘ₗ e.symm.toLinearMap)
  have hQmat_mulVec : ∀ v : Vec d, Qmat.mulVec v = e (Q (e.symm v)) := by
    intro v
    simp [Qmat, Matrix.toLin'_apply']
  -- Qmat is orthogonal: Qmatᵀ * Qmat = 1
  have hQ_orth : Qmatᵀ * Qmat = 1 := by
    -- ⟨Qmat x, Qmat y⟩ = ⟨x, y⟩ for all x, y
    have hinner : ∀ x y : Vec d, dot (Qmat.mulVec x) (Qmat.mulVec y) = dot x y := by
      intro x y
      rw [hQmat_mulVec, hQmat_mulVec]
      have h1 : ∀ u v : E, dot (e u) (e v) = @inner ℝ E _ u v := by
        intro u v
        rw [dot, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [h1, Q.inner_map_map]
      exact (h1 (e.symm x) (e.symm y)).symm.trans (by simp [e])
    ext i j
    have hij := hinner (stdBasis i) (stdBasis j)
    rw [dot_mulVec_transpose, Matrix.mulVec_mulVec] at hij
    have hlhs : dot (stdBasis i) ((Qmatᵀ * Qmat).mulVec (stdBasis j)) = (Qmatᵀ * Qmat) i j := by
      simp [dot, stdBasis, Matrix.mulVec, dotProduct]
    have hrhs : dot (stdBasis i) (stdBasis j) = (1 : Mat d) i j := by
      simp [dot, stdBasis, Matrix.one_apply, eq_comm]
    linarith
  -- Qmat * M₂ᵀ = M₁ᵀ
  have hQM2 : Qmat * M₂ᵀ = M₁ᵀ := by
    apply Matrix.ext_of_mulVec_single
    intro j
    have h1 := hQmat_mulVec (M₂ᵀ.mulVec (Pi.single j 1))
    have h2 : e (Q (f₂ (e.symm (Pi.single j 1)))) = e (f₁ (e.symm (Pi.single j 1))) :=
      congrArg e (hQ_f2 (e.symm (Pi.single j 1)))
    have hf2 : f₂ (e.symm (Pi.single j 1)) = e.symm (M₂ᵀ.mulVec (Pi.single j 1)) := by
      simp [f₂, Matrix.toLin'_apply']
    have hf1 : e (f₁ (e.symm (Pi.single j 1))) = M₁ᵀ.mulVec (Pi.single j 1) := by
      simp [f₁, Matrix.toLin'_apply']
    rw [← Matrix.mulVec_mulVec, h1, ← hf2, h2, hf1]
  -- Take U = Qmatᵀ; then Uᵀ * U = Qmat * Qmatᵀ = 1 (square orthogonal matrix) and M₁ = M₂ * U
  refine ⟨Qmatᵀ, ?_, ?_⟩
  · -- Qmatᵀᵀ * Qmatᵀ = Qmat * Qmatᵀ = 1
    unfold IsOrthogonal
    rw [Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp hQ_orth
  · have htr := congrArg Matrix.transpose hQM2
    simpa [Matrix.transpose_mul] using htr.symm

/-- Polar decomposition for `A * √V` vs `√(A V Aᵀ)`. -/
theorem exists_orthogonal_polar_psd {d : ℕ} (A V : Mat d) (hV : V.PosSemidef) :
    ∃ U : Mat d, IsOrthogonal U ∧ A * CFC.sqrt V = CFC.sqrt (A * V * Aᵀ) * U := by
  have hAVA : (A * V * Aᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hV.mul_mul_conjTranspose_same A
  have hV_nonneg : (0 : Mat d) ≤ V := Matrix.nonneg_iff_posSemidef.mpr hV
  have hAVA_nonneg : (0 : Mat d) ≤ A * V * Aᵀ := Matrix.nonneg_iff_posSemidef.mpr hAVA
  have hsqrtV_herm : (CFC.sqrt V)ᵀ = CFC.sqrt V :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V)).isHermitian.eq
  have hsqrtAVA_herm : (CFC.sqrt (A * V * Aᵀ))ᵀ = CFC.sqrt (A * V * Aᵀ) :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A * V * Aᵀ))).isHermitian.eq
  have hgram : (A * CFC.sqrt V) * (A * CFC.sqrt V)ᵀ =
      CFC.sqrt (A * V * Aᵀ) * (CFC.sqrt (A * V * Aᵀ))ᵀ := by
    rw [Matrix.transpose_mul, hsqrtV_herm, hsqrtAVA_herm,
        Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt V), CFC.sqrt_mul_sqrt_self V hV_nonneg,
        CFC.sqrt_mul_sqrt_self (A * V * Aᵀ) hAVA_nonneg, Matrix.mul_assoc]
  exact exists_orthogonal_mul_eq_of_mul_transpose_eq (A * CFC.sqrt V) (CFC.sqrt (A * V * Aᵀ)) hgram

/-- **Proposition 1 (Constant-Seed Equivariance Equivalence, `prop:const-seed-equiv`)**:
For constant seed `R ≡ r₀`, with `S_law` a probability measure on `ℝ` having finite positive
second moment `σ_S² = ∫ s², dS_law > 0` and `L_law` an isotropic spherically symmetric
probability measure on `ℝᵈ`, output-law affine equivariance holds if and only if
parameter affine equivariance holds. -/
theorem const_seed_equivariance_iff {n d : ℕ}
    (p : (Fin n → Vec d) → ℝ)
    (b : (Fin n → Vec d) → Vec d)
    (V : (Fin n → Vec d) → Mat d)
    (hp : ∀ D, 0 ≤ p D ∧ p D ≤ 1)
    (hV : ∀ D, (V D).PosSemidef)
    (S_law : Measure ℝ) [IsProbabilityMeasure S_law]
    (hS_int2 : Integrable (fun s : ℝ => s ^ 2) S_law)
    (hS_pos : 0 < ∫ s : ℝ, s ^ 2 ∂S_law)
    (L_law : Measure (Vec d))
    (hL_iso : IsIsotropic L_law)
    (hL_sym : IsSphericallySymmetric L_law) :
    (∀ (D : Fin n → Vec d) (A : Mat d) (a : Vec d), IsUnit A.det →
      releaseMeasure (p (affineDataset A a D)) (b (affineDataset A a D)) (V (affineDataset A a D))
        S_law L_law =
      Measure.map (affineReleaseOut A a) (releaseMeasure (p D) (b D) (V D) S_law L_law)) ↔
    (∀ (D : Fin n → Vec d) (A : Mat d) (a : Vec d), IsUnit A.det →
      p (affineDataset A a D) = p D ∧
      (0 < p D → b (affineDataset A a D) = A.mulVec (b D) + a ∧
                 V (affineDataset A a D) = A * V D * Aᵀ)) := by
  haveI : IsProbabilityMeasure L_law := hL_iso.1
  have hS_int1 : Integrable (fun s : ℝ => s) S_law := by
    refine ((integrable_const (1 : ℝ)).add hS_int2).mono' measurable_id.aestronglyMeasurable
      (ae_of_all _ fun s => ?_)
    change ‖s‖ ≤ (1 : ℝ) + s ^ 2
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs s, sq_nonneg (|s| - 1)]
  constructor
  · -- Necessity: output-law equivariance → parameter equivariance
    intro hout D A a hA
    have heq := hout D A a hA
    set D' := affineDataset A a D
    -- Step 1: evaluate on {Sum.inr ()} to get p(D') = p(D)
    have hbot_meas : MeasurableSet ({Sum.inr ()} : Set (ReleaseOut d)) := by
      have : ({Sum.inr ()} : Set (ReleaseOut d)) =
          (Sum.elim (fun _ : Vec d => false) (fun _ : Unit => true)) ⁻¹' {true} := by
        ext y; cases y <;> simp
      rw [this]
      exact (Measurable.sumElim measurable_const measurable_const) (measurableSet_singleton true)
    have hbot_eval : ∀ (q : ℝ) (c : Vec d) (W : Mat d), 0 ≤ q → q ≤ 1 →
        (releaseMeasure q c W S_law L_law) {Sum.inr ()} = ENNReal.ofReal (1 - q) := by
      intro q c W hq0 hq1
      unfold releaseMeasure
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply' _ hbot_meas]
      have hpre : (fun sx : ℝ × Vec d => Sum.inl (c + sx.1 • ((CFC.sqrt W).mulVec sx.2))) ⁻¹'
          ({Sum.inr ()} : Set (ReleaseOut d)) = ∅ := by
        ext ⟨s, x⟩; simp
      have hmeas_f : Measurable (fun sx : ℝ × Vec d =>
          (Sum.inl (c + sx.1 • ((CFC.sqrt W).mulVec sx.2)) : ReleaseOut d)) := by
        refine measurable_inl.comp (measurable_const.add ?_)
        refine measurable_fst.smul ?_
        exact (measurable_mulVec _).comp measurable_snd
      rw [Measure.map_apply hmeas_f hbot_meas, hpre, measure_empty]
      simp
    have haff_meas : Measurable (affineReleaseOut A a) := by
      refine Measurable.sumElim ?_ measurable_inr
      exact measurable_inl.comp ((measurable_mulVec A).add measurable_const)
    have hbot_rhs : (Measure.map (affineReleaseOut A a) (releaseMeasure (p D) (b D) (V D) S_law L_law))
        {Sum.inr ()} = ENNReal.ofReal (1 - p D) := by
      rw [Measure.map_apply haff_meas hbot_meas]
      have hpre : affineReleaseOut A a ⁻¹' ({Sum.inr ()} : Set (ReleaseOut d)) = {Sum.inr ()} := by
        ext y; cases y <;> simp [affineReleaseOut]
      rw [hpre]
      exact hbot_eval (p D) (b D) (V D) (hp D).1 (hp D).2
    have hbot_lhs : (releaseMeasure (p D') (b D') (V D') S_law L_law) {Sum.inr ()} =
        ENNReal.ofReal (1 - p D') :=
      hbot_eval (p D') (b D') (V D') (hp D').1 (hp D').2
    have hp_eq : p D' = p D := by
      have h1 : ENNReal.ofReal (1 - p D') = ENNReal.ofReal (1 - p D) := by
        rw [← hbot_lhs, ← hbot_rhs, heq]
      have h2 := (ENNReal.ofReal_eq_ofReal_iff (by linarith [(hp D').2]) (by linarith [(hp D).2])).mp h1
      linarith
    refine ⟨hp_eq, fun hp_pos => ?_⟩
    -- Helper: pushforward of releaseMeasure under (Sum.inl v ↦ f v, Sum.inr () ↦ 0)
    have h_int_release : ∀ (q : ℝ) (c : Vec d) (W : Mat d) (f : Vec d → ℝ),
        0 ≤ q → q ≤ 1 →
        Measurable f →
        Integrable (fun sx : ℝ × Vec d => f (c + sx.1 • ((CFC.sqrt W).mulVec sx.2)))
          (S_law.prod L_law) →
        ∫ y, (match y with | Sum.inl v => f v | Sum.inr () => 0)
          ∂(releaseMeasure q c W S_law L_law) =
        q * ∫ sx, f (c + sx.1 • ((CFC.sqrt W).mulVec sx.2)) ∂(S_law.prod L_law) := by
      intro q c W f hq0 hq1 hf_meas hf_int
      unfold releaseMeasure
      let g : ReleaseOut d → ℝ := fun y => match y with | Sum.inl v => f v | Sum.inr () => 0
      have hg_meas : Measurable g := Measurable.sumElim hf_meas measurable_const
      have hmap_meas : Measurable (fun sx : ℝ × Vec d =>
          (Sum.inl (c + sx.1 • ((CFC.sqrt W).mulVec sx.2)) : ReleaseOut d)) :=
        measurable_inl.comp (measurable_const.add
          (measurable_fst.smul ((measurable_mulVec _).comp measurable_snd)))
      have hg_int_dirac : Integrable g (ENNReal.ofReal (1 - q) • Measure.dirac (Sum.inr ())) := by
        refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
        exact ⟨hg_meas.aestronglyMeasurable, by
          simp [HasFiniteIntegral, lintegral_dirac' _ hg_meas.enorm]⟩
      have hg_int_map : Integrable g
          (ENNReal.ofReal q • Measure.map (fun sx : ℝ × Vec d =>
            (Sum.inl (c + sx.1 • ((CFC.sqrt W).mulVec sx.2)) : ReleaseOut d)) (S_law.prod L_law)) := by
        refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
        exact (integrable_map_measure hg_meas.aestronglyMeasurable hmap_meas.aemeasurable).mpr hf_int
      rw [integral_add_measure hg_int_dirac hg_int_map, integral_smul_measure, integral_smul_measure,
          integral_dirac' _ _ hg_meas.stronglyMeasurable,
          integral_map hmap_meas.aemeasurable hg_meas.aestronglyMeasurable]
      simp [g, ENNReal.toReal_ofReal hq0]
    -- Helper: ∫ s * (M.mulVec x) i d(S_law × L_law) = 0
    have hint_lin_zero : ∀ (M : Mat d) (i : Fin d),
        Integrable (fun sx : ℝ × Vec d => sx.1 * (M.mulVec sx.2 i)) (S_law.prod L_law) ∧
        ∫ sx, sx.1 * (M.mulVec sx.2 i) ∂(S_law.prod L_law) = 0 := by
      intro M i
      have hM_int : Integrable (fun x : Vec d => M.mulVec x i) L_law := by
        simp only [Matrix.mulVec, dotProduct]
        exact integrable_finsetSum _ fun k _ => (hL_iso.2.1 k).1.const_mul (M i k)
      have hM_zero : ∫ x, M.mulVec x i ∂L_law = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        rw [integral_finsetSum _ fun k _ => (hL_iso.2.1 k).1.const_mul (M i k)]
        simp [integral_const_mul, (hL_iso.2.1 _).2]
      refine ⟨hS_int1.mul_prod hM_int, ?_⟩
      have hpm := integral_prod_mul (μ := S_law) (ν := L_law)
        (f := fun s : ℝ => s) (g := fun x : Vec d => M.mulVec x i)
      rw [hpm, hM_zero, mul_zero]
    -- Step 2: Equate means to get b(D') = A * b(D) + a
    have hb_eq : b D' = A.mulVec (b D) + a := by
      ext i
      let fi : Vec d → ℝ := fun v => v i
      have hfi_meas : Measurable fi := measurable_pi_apply i
      have h_int_lhs : Integrable (fun sx : ℝ × Vec d =>
          fi (b D' + sx.1 • ((CFC.sqrt (V D')).mulVec sx.2))) (S_law.prod L_law) := by
        simpa [fi, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          (integrable_const (b D' i)).add (hint_lin_zero (CFC.sqrt (V D')) i).1
      have h_int_rhs_f : Integrable (fun sx : ℝ × Vec d =>
          (A.mulVec (b D + sx.1 • ((CFC.sqrt (V D)).mulVec sx.2)) + a) i) (S_law.prod L_law) := by
        have hrew : ∀ sx : ℝ × Vec d,
            (A.mulVec (b D + sx.1 • ((CFC.sqrt (V D)).mulVec sx.2)) + a) i =
            (A.mulVec (b D) + a) i + sx.1 * ((A * CFC.sqrt (V D)).mulVec sx.2 i) := by
          intro sx
          simp [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
          ring
        simp_rw [hrew]
        exact (integrable_const _).add (hint_lin_zero (A * CFC.sqrt (V D)) i).1
      have hlhs : ∫ y, (match y with | Sum.inl v => fi v | Sum.inr () => 0)
          ∂(releaseMeasure (p D') (b D') (V D') S_law L_law) = p D' * b D' i := by
        rw [h_int_release (p D') (b D') (V D') fi (hp D').1 (hp D').2 hfi_meas h_int_lhs]
        congr 1
        simp only [fi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [integral_add (integrable_const _) (hint_lin_zero (CFC.sqrt (V D')) i).1,
            integral_const, (hint_lin_zero (CFC.sqrt (V D')) i).2, add_zero]
        simp
      have hrhs : ∫ y, (match y with | Sum.inl v => fi v | Sum.inr () => 0)
          ∂(Measure.map (affineReleaseOut A a) (releaseMeasure (p D) (b D) (V D) S_law L_law)) =
          p D * (A.mulVec (b D) + a) i := by
        let G : ReleaseOut d → ℝ := fun y => match y with | Sum.inl v => fi v | Sum.inr () => 0
        have hG_meas : Measurable G := Measurable.sumElim hfi_meas measurable_const
        change ∫ y, G y ∂(Measure.map (affineReleaseOut A a) (releaseMeasure (p D) (b D) (V D) S_law L_law)) = _
        rw [integral_map haff_meas.aemeasurable hG_meas.aestronglyMeasurable]
        have hcomp : (fun y : ReleaseOut d =>
            match affineReleaseOut A a y with | Sum.inl v => fi v | Sum.inr () => 0) =
            (fun y : ReleaseOut d =>
            match y with | Sum.inl v => (A.mulVec v + a) i | Sum.inr () => 0) := by
          ext y; cases y <;> rfl
        rw [hcomp]
        have hmeas_aff : Measurable (fun v : Vec d => (A.mulVec v + a) i) :=
          (measurable_pi_apply i).comp
            ((measurable_mulVec A).add measurable_const)
        rw [h_int_release (p D) (b D) (V D) (fun v => (A.mulVec v + a) i) (hp D).1 (hp D).2
              hmeas_aff h_int_rhs_f]
        congr 1
        have hrew : (fun sx : ℝ × Vec d =>
            (A.mulVec (b D + sx.1 • ((CFC.sqrt (V D)).mulVec sx.2)) + a) i) =
            fun sx => (A.mulVec (b D) + a) i + sx.1 * ((A * CFC.sqrt (V D)).mulVec sx.2 i) := by
          ext sx; simp [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec]; ring
        rw [hrew, integral_add (integrable_const _) (hint_lin_zero (A * CFC.sqrt (V D)) i).1,
            integral_const, (hint_lin_zero (A * CFC.sqrt (V D)) i).2, add_zero]
        simp
      have hEq := congrArg (fun μ => ∫ y, (match y with | Sum.inl v => fi v | Sum.inr () => 0) ∂μ) heq
      rw [hlhs, hrhs, hp_eq] at hEq
      exact mul_left_cancel₀ hp_pos.ne' hEq
    -- Step 3: Equate covariances to get V(D') = A * V(D) * Aᵀ
    refine ⟨hb_eq, ?_⟩
    -- Helper: ∫ s² * (M x)_i * (M x)_j d(S_law × L_law) = σ_S² * (M * Mᵀ) i j
    have hint_quad : ∀ (M : Mat d) (i j : Fin d),
        Integrable (fun sx : ℝ × Vec d => sx.1 ^ 2 * (M.mulVec sx.2 i * M.mulVec sx.2 j))
          (S_law.prod L_law) ∧
        ∫ sx, sx.1 ^ 2 * (M.mulVec sx.2 i * M.mulVec sx.2 j) ∂(S_law.prod L_law) =
          (∫ s, s ^ 2 ∂S_law) * (M * Mᵀ) i j := by
      intro M i j
      have hprod_eq : ∀ x : Vec d,
          M.mulVec x i * M.mulVec x j =
          ∑ k : Fin d, ∑ l : Fin d, (M i k * M j l) * (x k * x l) := by
        intro x
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      have hM2_int : Integrable (fun x : Vec d => M.mulVec x i * M.mulVec x j) L_law := by
        simp_rw [hprod_eq]
        exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
          (hL_iso.2.2 k l).1.const_mul _
      have hM2_val : ∫ x, M.mulVec x i * M.mulVec x j ∂L_law = (M * Mᵀ) i j := by
        simp_rw [hprod_eq]
        rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
              (hL_iso.2.2 k l).1.const_mul _]
        simp_rw [integral_finsetSum _ fun l _ => (hL_iso.2.2 _ l).1.const_mul _,
                 integral_const_mul, (hL_iso.2.2 _ _).2]
        simp [Matrix.mul_apply, Matrix.transpose_apply]
      refine ⟨hS_int2.mul_prod hM2_int, ?_⟩
      have hpm := integral_prod_mul (μ := S_law) (ν := L_law)
        (f := fun s : ℝ => s ^ 2) (g := fun x : Vec d => M.mulVec x i * M.mulVec x j)
      rw [hpm, hM2_val]
    ext i j
    let fij : Vec d → ℝ := fun v => (v - b D') i * (v - b D') j
    have hfij_meas : Measurable fij :=
      (((measurable_pi_apply i).sub measurable_const).mul
       ((measurable_pi_apply j).sub measurable_const))
    have hlhs_f : ∀ sx : ℝ × Vec d,
        fij (b D' + sx.1 • ((CFC.sqrt (V D')).mulVec sx.2)) =
        sx.1 ^ 2 * ((CFC.sqrt (V D')).mulVec sx.2 i * (CFC.sqrt (V D')).mulVec sx.2 j) := by
      intro sx; simp [fij]; ring
    have hrhs_f : ∀ sx : ℝ × Vec d,
        fij (A.mulVec (b D + sx.1 • ((CFC.sqrt (V D)).mulVec sx.2)) + a) =
        sx.1 ^ 2 * ((A * CFC.sqrt (V D)).mulVec sx.2 i * (A * CFC.sqrt (V D)).mulVec sx.2 j) := by
      intro sx
      have hsub : A.mulVec (b D + sx.1 • ((CFC.sqrt (V D)).mulVec sx.2)) + a - b D' =
          sx.1 • ((A * CFC.sqrt (V D)).mulVec sx.2) := by
        rw [hb_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        ext k; simp
      dsimp only [fij]
      rw [hsub]
      simp [Pi.smul_apply, smul_eq_mul]; ring
    have hlhs : ∫ y, (match y with | Sum.inl v => fij v | Sum.inr () => 0)
        ∂(releaseMeasure (p D') (b D') (V D') S_law L_law) =
        p D' * ((∫ s, s ^ 2 ∂S_law) * (CFC.sqrt (V D') * (CFC.sqrt (V D'))ᵀ) i j) := by
      rw [h_int_release (p D') (b D') (V D') fij (hp D').1 (hp D').2 hfij_meas
            (by simp_rw [hlhs_f]; exact (hint_quad _ i j).1)]
      simp_rw [hlhs_f]
      rw [(hint_quad _ i j).2]
    have hrhs : ∫ y, (match y with | Sum.inl v => fij v | Sum.inr () => 0)
        ∂(Measure.map (affineReleaseOut A a) (releaseMeasure (p D) (b D) (V D) S_law L_law)) =
        p D * ((∫ s, s ^ 2 ∂S_law) * ((A * CFC.sqrt (V D)) * (A * CFC.sqrt (V D))ᵀ) i j) := by
      let G : ReleaseOut d → ℝ := fun y => match y with | Sum.inl v => fij v | Sum.inr () => 0
      have hG_meas : Measurable G := Measurable.sumElim hfij_meas measurable_const
      change ∫ y, G y ∂(Measure.map (affineReleaseOut A a) (releaseMeasure (p D) (b D) (V D) S_law L_law)) = _
      rw [integral_map haff_meas.aemeasurable hG_meas.aestronglyMeasurable]
      have hcomp : (fun y : ReleaseOut d =>
          match affineReleaseOut A a y with | Sum.inl v => fij v | Sum.inr () => 0) =
          (fun y : ReleaseOut d =>
          match y with | Sum.inl v => fij (A.mulVec v + a) | Sum.inr () => 0) := by
        ext y; cases y <;> rfl
      rw [hcomp]
      have hmeas_aff : Measurable (fun v : Vec d => fij (A.mulVec v + a)) :=
        hfij_meas.comp ((measurable_mulVec A).add measurable_const)
      rw [h_int_release (p D) (b D) (V D) (fun v => fij (A.mulVec v + a)) (hp D).1 (hp D).2
            hmeas_aff (by simp_rw [hrhs_f]; exact (hint_quad _ i j).1)]
      simp_rw [hrhs_f]
      rw [(hint_quad _ i j).2]
    have hEq := congrArg (fun μ => ∫ y, (match y with | Sum.inl v => fij v | Sum.inr () => 0) ∂μ) heq
    rw [hlhs, hrhs, hp_eq] at hEq
    have hmat_eq : (CFC.sqrt (V D') * (CFC.sqrt (V D'))ᵀ) i j =
        ((A * CFC.sqrt (V D)) * (A * CFC.sqrt (V D))ᵀ) i j :=
      mul_left_cancel₀ hS_pos.ne' (mul_left_cancel₀ hp_pos.ne' hEq)
    have hsq1 : CFC.sqrt (V D') * (CFC.sqrt (V D'))ᵀ = V D' := by
      have hnn := Matrix.nonneg_iff_posSemidef.mpr (hV D')
      have hherm : (CFC.sqrt (V D'))ᵀ = CFC.sqrt (V D') :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (V D'))).isHermitian.eq
      rw [hherm, CFC.sqrt_mul_sqrt_self (V D') hnn]
    have hsq2 : (A * CFC.sqrt (V D)) * (A * CFC.sqrt (V D))ᵀ = A * V D * Aᵀ := by
      have hnn := Matrix.nonneg_iff_posSemidef.mpr (hV D)
      have hherm : (CFC.sqrt (V D))ᵀ = CFC.sqrt (V D) :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (V D))).isHermitian.eq
      rw [Matrix.transpose_mul, hherm, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt (V D)),
          CFC.sqrt_mul_sqrt_self (V D) hnn, Matrix.mul_assoc]
    rw [hsq1, hsq2] at hmat_eq
    exact hmat_eq
  · -- Sufficiency: parameter equivariance → output-law equivariance
    intro hparam D A a hA
    obtain ⟨hp_eq, hpos_imp⟩ := hparam D A a hA
    set D' := affineDataset A a D
    have haff_meas : Measurable (affineReleaseOut A a) :=
      Measurable.sumElim
        (measurable_inl.comp ((measurable_mulVec A).add measurable_const))
        measurable_inr
    unfold releaseMeasure
    rw [Measure.map_add _ _ haff_meas, Measure.map_smul, Measure.map_smul,
        Measure.map_dirac' haff_meas]
    all_goals try exact haff_meas.aemeasurable
    simp only [affineReleaseOut, hp_eq]
    by_cases hp0 : p D = 0
    · simp [hp0]
    · have hp_pos : 0 < p D := lt_of_le_of_ne (hp D).1 (Ne.symm hp0)
      obtain ⟨hb_eq, hV_eq⟩ := hpos_imp hp_pos
      rw [hb_eq, hV_eq]
      congr 2
      obtain ⟨U, hU_orth, hpolar⟩ := exists_orthogonal_polar_psd A (V D) (hV D)
      -- Show map (affineReleaseOut A a) (map g (S_law × L_law)) = map g' (S_law × L_law)
      have hg_meas : Measurable (fun sx : ℝ × Vec d =>
          (Sum.inl (b D + sx.1 • ((CFC.sqrt (V D)).mulVec sx.2)) : ReleaseOut d)) :=
        measurable_inl.comp (measurable_const.add
          (measurable_fst.smul ((measurable_mulVec _).comp measurable_snd)))
      rw [Measure.map_map haff_meas hg_meas]
      -- Push S_law.prod L_law forward by (s, x) ↦ (s, U * x) using spherical symmetry of L_law
      have hU_meas : Measurable (fun x : Vec d => U.mulVec x) :=
        measurable_mulVec U
      have hprod_sym : Measure.map (Prod.map id (fun x : Vec d => U.mulVec x)) (S_law.prod L_law) =
          S_law.prod L_law := by
        rw [← Measure.map_prod_map S_law L_law measurable_id hU_meas, Measure.map_id, hL_sym U hU_orth]
      have hg'_meas : Measurable (fun sx : ℝ × Vec d =>
          (Sum.inl (A.mulVec (b D) + a + sx.1 • ((CFC.sqrt (A * V D * Aᵀ)).mulVec sx.2)) : ReleaseOut d)) :=
        measurable_inl.comp (measurable_const.add
          (measurable_fst.smul ((measurable_mulVec _).comp measurable_snd)))
      rw [← hprod_sym, Measure.map_map hg'_meas (measurable_id.prodMap hU_meas)]
      congr 1
      · ext ⟨s, x⟩
        simp only [Function.comp_apply, Prod.map_apply, id_eq, affineReleaseOut]
        congr 1
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hpolar,
            ← Matrix.mulVec_mulVec]
        abel
      · exact hprod_sym.symm

end InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier
