import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaBoxes
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaConverse
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.KrawczykRoot

/-! # Exact optimizer roots from bounds on the concrete correction maps -/

open scoped NNReal

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

/-- The entries of the Jacobian of the actual Krawczyk correction, in the
coordinate basis of the optimizer box. -/
noncomputable def optimizerCorrectionJacobian {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (z : Fin n → ℝ) (i j : Fin n) : ℝ :=
  fderiv ℝ (fun y => y - A (F y)) z (Pi.single j 1) i

private theorem optimizerCorrectionJacobian_apply {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (z v : Fin n → ℝ) : fderiv ℝ (fun y => y - A (F y)) z v =
      fun i => ∑ j, optimizerCorrectionJacobian F A z i j * v j := by
  let D := fderiv ℝ (fun y => y - A (F y)) z
  have hExpand : ∑ j : Fin n, v j • Pi.single j (1 : ℝ) = v := by
    funext i
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  conv_lhs => rw [← hExpand]
  change D (∑ j : Fin n, v j • Pi.single j (1 : ℝ)) = _
  rw [map_sum]
  funext i
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, optimizerCorrectionJacobian, D, mul_comm]

/-- A bound on the center correction and maximum Jacobian row sum, with enough
margin for the single dyadic grid unit, certifies the exact root in the same box. -/
theorem optimizerBox_has_unique_root_of_verified_rows {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (c : Fin n → ℝ) (q : ℝ≥0) (hq : q < 1) (e : ℝ)
    (hDiff : ∀ z ∈ optimizerBox c, DifferentiableAt ℝ F z)
    (hCenter : ‖A (F c)‖ ≤ e)
    (hRows : ∀ z ∈ optimizerBox c, ∀ i, ∑ j, |optimizerCorrectionJacobian F A z i j| ≤ (q : ℝ))
    (hMargin : (q : ℝ) * (optimizerBoxRadius + 1 / optimizerBoxScale) + e ≤ optimizerBoxRadius) :
    ∃! z, z ∈ optimizerBox c ∧ F z = 0 := by
  let G : (Fin n → ℝ) → (Fin n → ℝ) := fun y => y - A (F y)
  let Ac := A.toContinuousLinearMap
  let J := (fderiv ℝ F c).toLinearMap
  have hC : c ∈ optimizerBox c := optimizerBox_center_mem c
  have hClosed : IsClosed (optimizerBox c) := isClosed_Icc
  have hConvex : Convex ℝ (optimizerBox c) := convex_Icc _ _
  have hG (z : Fin n → ℝ) (hz : z ∈ optimizerBox c) :
      HasFDerivAt G (ContinuousLinearMap.id ℝ (Fin n → ℝ) - Ac.comp (fderiv ℝ F z)) z :=
    (hasFDerivAt_id z).sub (Ac.hasFDerivAt.comp z (hDiff z hz).hasFDerivAt)
  have hD (z : Fin n → ℝ) (hz : z ∈ optimizerBox c) : DifferentiableAt ℝ G z := (hG z hz).differentiableAt
  have hBound (z : Fin n → ℝ) (hz : z ∈ optimizerBox c) : ‖fderiv ℝ G z‖₊ ≤ q :=
    krawczyk_operator_norm_le_of_row_sum _ _ q (optimizerCorrectionJacobian_apply F A z) (hRows z hz)
  have hLip : LipschitzOnWith q G (optimizerBox c) :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le hD hBound hConvex
  have hBox : Set.MapsTo G (optimizerBox c) (optimizerBox c) := by
    intro z hz
    apply mem_optimizerBox_of_norm_le
    have he : G c - c = -A (F c) := by dsimp only [G]; abel
    have hDist := hLip.dist_le_mul z hz c hC
    rw [dist_eq_norm, dist_eq_norm] at hDist
    calc ‖G z - c‖ = ‖(G z - G c) + (G c - c)‖ := by congr 1; abel
      _ ≤ ‖G z - G c‖ + ‖G c - c‖ := norm_add_le _ _
      _ ≤ (q : ℝ) * ‖z - c‖ + e := add_le_add hDist (by simpa only [he, norm_neg] using hCenter)
      _ ≤ (q : ℝ) * (optimizerBoxRadius + 1 / optimizerBoxScale) + e :=
        add_le_add (mul_le_mul_of_nonneg_left (optimizerBox_norm_le hz) q.2) le_rfl
      _ ≤ optimizerBoxRadius := hMargin
  have hJac (v : Fin n → ℝ) : ‖v - A (J v)‖ ≤ (q : ℝ) * ‖v‖ := by
    have he : fderiv ℝ G c v = v - A (J v) := by
      rw [(hG c hC).fderiv]
      rfl
    rw [← he, optimizerCorrectionJacobian_apply F A c]
    exact krawczyk_matrix_norm_le_of_row_sum _ q q.2 (hRows c hC) v
  exact bssc_krawczyk_root_of_norm_bounds F A J (optimizerBox c) c hC hClosed hConvex q hq hJac hBox hD hBound

private noncomputable def optimizerContractionCap : ℝ≥0 := 1 / 10 ^ 18
private noncomputable def optimizerCenterCorrectionCap : ℝ := 1 / 10 ^ 24

private theorem optimizerContractionCap_lt_one : optimizerContractionCap < 1 := by
  norm_num [optimizerContractionCap]

private theorem optimizerMargin :
    (optimizerContractionCap : ℝ) * (optimizerBoxRadius + 1 / optimizerBoxScale) + optimizerCenterCorrectionCap ≤
      optimizerBoxRadius := by
  norm_num [optimizerContractionCap, optimizerCenterCorrectionCap, optimizerBoxRadius, optimizerBoxScale]

/-- The single-auxiliary certificate yields an exact root in the actual
four-dimensional box used by the interval program. -/
theorem fjOptimizerBox_has_unique_root_of_verified_rows
    (A : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (hDiff : ∀ z ∈ optimizerBox fjOptimizerCenter, DifferentiableAt ℝ FJStationarity z)
    (hCenter : ‖A (FJStationarity fjOptimizerCenter)‖ ≤ optimizerCenterCorrectionCap)
    (hRows : ∀ z ∈ optimizerBox fjOptimizerCenter, ∀ i,
      ∑ j, |optimizerCorrectionJacobian FJStationarity A z i j| ≤ (optimizerContractionCap : ℝ)) :
    ∃! z, z ∈ optimizerBox fjOptimizerCenter ∧ FJStationarity z = 0 :=
  optimizerBox_has_unique_root_of_verified_rows FJStationarity A _ _ optimizerContractionCap_lt_one _
    hDiff hCenter hRows optimizerMargin

/-- At zero and at the printed positive weight, the corresponding certificate
yields an exact root in the actual six-dimensional optimizer box. -/
theorem fgkOptimizerBox_has_unique_root_of_verified_rows (weighted : Bool)
    (A : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ)) :
    let c := if weighted then fgkWeightedOptimizerCenter else fgkOptimizerCenter
    let F := FGKStationarity (if weighted then certifiedBsscLam else 0)
    (∀ z ∈ optimizerBox c, DifferentiableAt ℝ F z) →
    ‖A (F c)‖ ≤ optimizerCenterCorrectionCap →
    (∀ z ∈ optimizerBox c, ∀ i, ∑ j, |optimizerCorrectionJacobian F A z i j| ≤ (optimizerContractionCap : ℝ)) →
    ∃! z, z ∈ optimizerBox c ∧ F z = 0 := by
  intro c F hDiff hCenter hRows
  exact optimizerBox_has_unique_root_of_verified_rows F A c _ optimizerContractionCap_lt_one _
    hDiff hCenter hRows optimizerMargin

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.optimizerBox_has_unique_root_of_verified_rows,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fjOptimizerBox_has_unique_root_of_verified_rows,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fgkOptimizerBox_has_unique_root_of_verified_rows] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
