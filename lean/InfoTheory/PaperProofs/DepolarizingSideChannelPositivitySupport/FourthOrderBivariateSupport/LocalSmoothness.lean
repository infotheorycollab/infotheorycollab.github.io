import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FourthOrderBivariateSupport.CompactResolvent
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.FourthOrderLimit
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Local smoothness of the depolarizing fourth-order BKM difference. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open Filter
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped ComplexOrder Kronecker Matrix MatrixOrder Matrix.Norms.L2Operator Topology

private theorem eventually_strictlyPos_of_hermitian_continuity
    {D I : Type*} [TopologicalSpace D] [Fintype I] [DecidableEq I] [Nonempty I]
    {F : D → Matrix I I ℂ} {a : D} (hF : ContinuousAt F a)
    (hHerm : ∀ z, (F z).IsHermitian) (ha : IsStrictlyPos (F a)) :
    ∀ᶠ z in 𝓝 a, IsStrictlyPos (F z) := by
  let M := Matrix I I ℂ
  have hA : _root_.IsStrictlyPositive (F a) :=
    ((ha.isHermitian.posDef_iff_eigenvalues_pos).2 ha.eigenvalues_pos).isStrictlyPositive
  obtain ⟨μ, hμ, hFloor⟩ : ∃ μ : ℝ, 0 < μ ∧ algebraMap ℝ M μ ≤ F a :=
    (CFC.exists_pos_algebraMap_le_iff (F a)).2 fun s hs => hA.spectrum_pos hs
  have hNorm : ContinuousAt (fun z => ‖F a - F z‖) a := (continuousAt_const.sub hF).norm
  have hTendsto := hNorm.tendsto
  rw [sub_self, norm_zero] at hTendsto
  have hNear : ∀ᶠ z in 𝓝 a, ‖F a - F z‖ < μ / 2 :=
    hTendsto (Iio_mem_nhds (half_pos hμ))
  filter_upwards [hNear] with z hz
  have hD : IsSelfAdjoint (F a - F z) := (hHerm a).isSelfAdjoint.sub (hHerm z).isSelfAdjoint
  have hLe : algebraMap ℝ M ‖F a - F z‖ ≤ algebraMap ℝ M (μ / 2) := by
    rw [Matrix.le_iff, ← map_sub, Algebra.algebraMap_eq_smul_one]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hz.le)
  have hLower := sub_le_sub hFloor (hD.le_algebraMap_norm_self.trans hLe)
  rw [← map_sub, show μ - μ / 2 = μ / 2 by ring, sub_sub_cancel] at hLower
  have hL : _root_.IsStrictlyPositive (algebraMap ℝ M (μ / 2)) := by
    refine ⟨?_, (isUnit_iff_ne_zero.mpr (half_pos hμ).ne').map (algebraMap ℝ M)⟩
    rw [Algebra.algebraMap_eq_smul_one, Matrix.nonneg_iff_posSemidef]
    exact Matrix.PosSemidef.one.smul (half_pos hμ).le
  have hPos := Matrix.isStrictlyPositive_iff_posDef.mp (hL.of_le hLower)
  exact ⟨hPos.posSemidef, hPos.eigenvalues_pos⟩

private theorem sigma_family_isHermitian (z : ℝ × ℝ) : (sigmaEps z.1 z.2).IsHermitian := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [sigmaEps, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, pauliI, pauliZ, pauliX] <;>
    ring

private theorem ofReal_family_contDiff {n : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun z => (f z : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

private theorem sigma_family_contDiff {n : ℕ} :
    ContDiff ℝ n (fun z : ℝ × ℝ => sigmaEps z.1 z.2) := by
  have hx : ContDiff ℝ n (fun z : ℝ × ℝ => (z.1 : ℂ) • (pauliZ ⊗ₖ pauliI)) :=
    (ofReal_family_contDiff contDiff_fst).smul contDiff_const
  have hy : ContDiff ℝ n (fun z : ℝ × ℝ => (z.2 : ℂ) • (pauliX ⊗ₖ pauliX)) :=
    (ofReal_family_contDiff contDiff_snd).smul contDiff_const
  have hQuarter : ContDiff ℝ n (fun _ : ℝ × ℝ => ((1 / 4 : ℝ) : ℂ)) := contDiff_const
  unfold sigmaEps
  exact hQuarter.smul ((contDiff_const.add hx).add hy)

private theorem perturbation_family_contDiff {n : ℕ} (β : ℝ) :
    ContDiff ℝ n (fun z : ℝ × ℝ => X_Eps z.1 z.2 β) := by
  have hLinear : ContDiff ℝ n (fun z : ℝ × ℝ => (z.2 : ℂ) • (pauliI ⊗ₖ pauliX)) :=
    (ofReal_family_contDiff contDiff_snd).smul contDiff_const
  have hCross : ContDiff ℝ n (fun z : ℝ × ℝ => β * z.1 * z.2) := by fun_prop
  have hBilinear : ContDiff ℝ n (fun z : ℝ × ℝ =>
      ((β * z.1 * z.2 : ℝ) : ℂ) • (pauliZ ⊗ₖ pauliX)) :=
    (ofReal_family_contDiff hCross).smul contDiff_const
  have hHalf : ContDiff ℝ n (fun _ : ℝ × ℝ => ((1 / 2 : ℝ) : ℂ)) := contDiff_const
  unfold X_Eps
  exact hHalf.smul ((contDiff_const.add hLinear).add hBilinear)

private noncomputable def receiverContinuous (p : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →L[ℂ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := depolRApply p
      map_add' := depolRApply_add p
      map_smul' := fun c x => by simpa using depolRApply_smul p c x }

private noncomputable def environmentContinuous (p : ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →L[ℂ] Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := depolCompRApply p
      map_add' := depolCompRApply_add p
      map_smul' := fun c x => by simpa using depolCompRApply_smul p c x }

/-- Faithfulness of both reference outputs at the origin gives a common neighborhood
where the full two-parameter fourth-order witness is smooth. -/
theorem deltaJ_contDiffOn_near_origin {p : ℝ} (β : ℝ) {n : ℕ}
    (hB : IsStrictlyPos (depolRApply p (sigmaEps 0 0)))
    (hE : IsStrictlyPos (depolCompRApply p (sigmaEps 0 0))) :
    ∃ r > 0,
      (∀ z : ℝ × ℝ, z ∈ Metric.ball 0 r →
        IsStrictlyPos (depolRApply p (sigmaEps z.1 z.2)) ∧
          IsStrictlyPos (depolCompRApply p (sigmaEps z.1 z.2))) ∧
      ContDiffOn ℝ n (fun z : ℝ × ℝ => deltaJ p z.1 z.2 β) (Metric.ball 0 r) := by
  let B := (receiverContinuous p).restrictScalars ℝ
  let E := (environmentContinuous p).restrictScalars ℝ
  let S : ℝ × ℝ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun z => sigmaEps z.1 z.2
  let X : ℝ × ℝ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun z => X_Eps z.1 z.2 β
  have hS : ContDiff ℝ n S := sigma_family_contDiff
  have hX : ContDiff ℝ n X := perturbation_family_contDiff β
  have hBS : ContDiff ℝ n (B ∘ S) := B.contDiff.comp hS
  have hES : ContDiff ℝ n (E ∘ S) := E.contDiff.comp hS
  have hBX : ContDiff ℝ n (B ∘ X) := B.contDiff.comp hX
  have hEX : ContDiff ℝ n (E ∘ X) := E.contDiff.comp hX
  have hBNear : ∀ᶠ z : ℝ × ℝ in 𝓝 0, IsStrictlyPos (B (S z)) :=
    eventually_strictlyPos_of_hermitian_continuity hBS.continuous.continuousAt
      (fun z => depolRApply_isHermitian p (sigma_family_isHermitian z)) hB
  have hENear : ∀ᶠ z : ℝ × ℝ in 𝓝 0, IsStrictlyPos (E (S z)) :=
    eventually_strictlyPos_of_hermitian_continuity hES.continuous.continuousAt
      (fun z => depolCompRApply_isHermitian p (sigma_family_isHermitian z)) hE
  obtain ⟨r, hr, hBall⟩ := Metric.eventually_nhds_iff_ball.mp (hBNear.and hENear)
  refine ⟨r, hr, hBall, ?_⟩
  exact (bkmMetric_contDiffOn Metric.isOpen_ball hBX.contDiffOn hBS.contDiffOn
    (fun z _ => depolRApply_isHermitian p (X_Eps_isHermitian z.1 z.2 β))
    (fun z hz => (hBall z hz).1)).sub
    (bkmMetric_contDiffOn Metric.isOpen_ball hEX.contDiffOn hES.contDiffOn
      (fun z _ => depolCompRApply_isHermitian p (X_Eps_isHermitian z.1 z.2 β))
      (fun z hz => (hBall z hz).2))

run_cmd do
  let axioms ← Lean.collectAxioms ``deltaJ_contDiffOn_near_origin
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "deltaJ_contDiffOn_near_origin depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
