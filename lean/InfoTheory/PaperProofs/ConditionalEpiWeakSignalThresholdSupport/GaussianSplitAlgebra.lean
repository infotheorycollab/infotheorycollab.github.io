import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.DeterminantOrder
import Mathlib.Tactic.NoncommRing
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
open Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

theorem rootDet_smul {A : E →ₗ[ℝ] E} (ha : A.IsPositive) {t : ℝ} (ht : 0 ≤ t) :
    rootDet (t • A) = t * rootDet A := by
  have hn : finrank ℝ E ≠ 0 := (finrank_pos (R := ℝ) (M := E)).ne'
  simp only [rootDet, one_div]
  rw [LinearMap.det_smul, Real.mul_rpow (pow_nonneg ht _) (det_nonneg ha),
    Real.pow_rpow_inv_natCast ht hn]

/-- The weights for splitting a standard Gaussian into two half-variance Gaussians. -/
theorem half_variance_weights {J : E →ₗ[ℝ] E} {T : E ≃ₗ[ℝ] E}
    (hJ : J.IsPositive) (hT : T.toLinearMap = J + 2) :
    ∃ A B K : E →ₗ[ℝ] E,
      A.IsSymmetric ∧ B.IsSymmetric ∧ A + B = 1 ∧
      K = A * J * A + (2:ℝ) • (B * B) ∧ K = (2:ℝ) • B ∧
      K.IsPositive ∧ T.toLinearMap * (K + 2) = (4:ℝ) • (J + 1) := by
  let V := T.symm.toLinearMap
  let A : E →ₗ[ℝ] E := (2:ℝ) • V
  let B := J * V
  let K : E →ₗ[ℝ] E := (2:ℝ) • B
  have htwo : (2 : E →ₗ[ℝ] E) = (2:ℝ) • 1 := by
    rw [two_smul, one_add_one_eq_two]
  have htwoP : (2 : E →ₗ[ℝ] E).IsPositive := by
    rw [htwo]
    exact LinearMap.isPositive_one.smul_of_nonneg (by norm_num)
  have hTP : T.toLinearMap.IsPositive := by rw [hT]; exact hJ.add htwoP
  have hV := LinearMap.IsPositive.toLinearMap_symm hTP
  have hleft : V * T.toLinearMap = 1 := left_inv T
  have hright : T.toLinearMap * V = 1 := right_inv T
  have hcommT : T.toLinearMap * J = J * T.toLinearMap := by rw [hT]; noncomm_ring
  have hcomm : V * J = J * V := calc
    V * J = V * (J * T.toLinearMap) * V := by
      rw [mul_assoc, mul_assoc, hright, mul_one]
    _ = J * V := by rw [← hcommT, ← mul_assoc V, hleft, one_mul]
  have hsum : A + B = 1 := by
    unfold A B
    have he : (2 : E →ₗ[ℝ] E) * V = (2:ℝ) • V := by rw [two_mul, two_smul]
    rw [← he, ← add_mul, add_comm (2 : E →ₗ[ℝ] E) J, ← hT, hright]
  have hA := (hV.smul_of_nonneg (c := (2:ℝ)) (by norm_num)).isSymmetric
  have hB : B.IsSymmetric := by
    have he : B = 1 - A := eq_sub_of_add_eq (by simpa [add_comm] using hsum)
    rw [he]
    exact LinearMap.isPositive_one.isSymmetric.sub hA
  have hK : K = A * J * A + (2:ℝ) • (B * B) := by
    have he : A * J = (2:ℝ) • B := by
      unfold A B
      rw [smul_mul_assoc, hcomm]
    rw [he, smul_mul_assoc, ← smul_add, ← mul_add, hsum, mul_one]
  have hKp : K.IsPositive := by
    have hp := hJ.conj_adjoint A
    have hq := LinearMap.isPositive_one.conj_adjoint B
    rw [hA.adjoint_eq] at hp
    rw [hB.adjoint_eq] at hq
    change (B * 1 * B).IsPositive at hq
    rw [mul_one] at hq
    rw [hK]
    exact hp.add (hq.smul_of_nonneg (by norm_num))
  refine ⟨A, B, K, hA, hB, hsum, hK, rfl, hKp, ?_⟩
  have hTB : T.toLinearMap * B = J := by
    unfold B
    rw [← mul_assoc, hcommT, mul_assoc, hright, mul_one]
  calc
    T.toLinearMap * (K + 2) = (2:ℝ) • J + (2:ℝ) • T.toLinearMap := by
      unfold K
      rw [mul_add, mul_smul_comm, hTB, htwo, mul_smul_comm, mul_one]
    _ = (4:ℝ) • (J + 1) := by rw [hT, htwo]; module

/-- If the two half-variance reverse inequalities saturate the full bound, the
intermediate Fisher information must saturate its matrix upper bound. -/
theorem half_variance_saturation {J K L : E →ₗ[ℝ] E} {T U : E ≃ₗ[ℝ] E}
    (hJ : J.IsPositive) (hL : L.IsPositive)
    (hU : U.toLinearMap = K + 2) (hTP : T.toLinearMap.IsPositive)
    (hUP : U.toLinearMap.IsPositive) (horder : (K - L).IsPositive)
    (hprod : T.toLinearMap * U.toLinearMap = (4:ℝ) • (J + 1))
    {p q r : ℝ} (hq : 0 < q)
    (h₁ : q ≤ p * (1/2) * rootDet T.toLinearMap)
    (h₂ : r ≤ q * (1/2) * rootDet (L + 2))
    (hequal : r = p * rootDet (J + 1)) :
    L = K := by
  have htwo : (2 : E →ₗ[ℝ] E).IsPositive := by
    rw [← one_add_one_eq_two]
    exact LinearMap.isPositive_one.add LinearMap.isPositive_one
  have hod : (U.toLinearMap - (L + 2)).IsPositive := by
    rwa [hU, add_sub_add_right_eq_sub]
  obtain ⟨hdet,hrig⟩ := determinant_order hUP (hL.add htwo) hod
  have hroot : rootDet T.toLinearMap * rootDet U.toLinearMap = 4 * rootDet (J + 1) := by
    rw [← root_mul hTP hUP, hprod, rootDet_smul (hJ.add LinearMap.isPositive_one) (by norm_num)]
  have hb : q * (1/2) * rootDet U.toLinearMap ≤ p * rootDet (J + 1) := calc
    _ ≤ p * (1/2) * rootDet T.toLinearMap * (1/2) * rootDet U.toLinearMap :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (by norm_num)) (root_pos hUP).le
    _ = p * rootDet (J + 1) := by
      rw [show p * (1/2) * rootDet T.toLinearMap * (1/2) * rootDet U.toLinearMap =
        (p/4) * (rootDet T.toLinearMap * rootDet U.toLinearMap) by ring, hroot]
      ring
  have hc : rootDet (L + 2) = rootDet U.toLinearMap := by
    refine hdet.antisymm ?_
    by_contra! hh
    have hd := mul_lt_mul_of_pos_left hh (mul_pos hq (by norm_num : 0 < (1/2:ℝ)))
    exact (not_lt_of_ge (hequal.symm.le)) ((h₂.trans_lt hd).trans_le hb)
  have hd := hrig hc
  rw [hU] at hd
  exact add_right_cancel hd

open Lean in
run_cmd do
  for n in #[``rootDet_smul, ``half_variance_weights, ``half_variance_saturation] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold.Reverse
