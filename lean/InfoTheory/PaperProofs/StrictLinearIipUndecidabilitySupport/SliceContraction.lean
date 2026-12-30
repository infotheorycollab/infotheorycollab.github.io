import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.InwardGrid

/-! Contraction of an ambient rational net into the entropy slice. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

open Finset

noncomputable def fixEndpoints {n : ℕ} (x : Vector n) : Vector n :=
  fun S => if S = ∅ then 0 else if S = univ then 1 else x S

noncomputable def contractPoint {n : ℕ} (L : ℕ) (x : Vector n) : Vector n :=
  (((L : ℝ) + 1)⁻¹) • ((L : ℝ) • fixEndpoints x + entropyBarycenter n)

/-- A single inward step suffices for inclusion and for the required approximation.
Its displacement from the witness is the distance of two slice points divided by L+1. -/
theorem contractPoint_spec {n : ℕ} (hn : 0 < n) (k : ℕ) {x h : Vector n}
    (hh : h ∈ slice n) (hdist : dist x h ≤ 1 / (gridDenominator n k : ℝ)) :
    contractPoint (k+1) x ∈ slice n ∧
    dist (contractPoint (k+1) x) h < 1 / ((k+1 : ℕ) : ℝ) := by
  let D := gridDenominator n k
  let L : ℝ := ((k + 1 : ℕ) : ℝ)
  let b := entropyBarycenter n
  let y := fixEndpoints x
  let z := b + L • (y - h)
  have hL : 0 < L := by unfold L; positivity
  have hb : b ∈ slice n := entropyBarycenter_mem_slice hn
  have h₀ : h ∅ = 0 := (Known.almostEntropic_isPolymatroid hh.1).1
  have hb₀ : b ∅ = 0 := (Known.almostEntropic_isPolymatroid hb.1).1
  have hy : ‖y - h‖ ≤ 1 / (D : ℝ) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro S
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have h1 := dist_le_pi_dist x h S
    rw [Real.dist_eq] at h1
    unfold y fixEndpoints
    split_ifs with hs hs
    · subst S; simp [h₀]
    · subst S; simp [hh.2]
    · exact h1.trans hdist
  have hz : z ∈ slice n := by
    have hne : (univ : Finset (Fin n)) ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨⟨0, hn⟩, mem_univ _⟩
    apply entropyBarycenter_closedBall hn z
    · simp [z, y, fixEndpoints, h₀, hb₀]
    · simp [z, y, fixEndpoints, hh.2, hb.2, hne]
    change ‖b + L • (y - h) - b‖ ≤ _
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hL]
    refine (mul_le_mul_of_nonneg_left hy hL.le).trans_eq ?_
    have hD : (D : ℝ) = L * (entropySliceDimension n : ℝ) ^ 2 := by
      simp [D, L, gridDenominator]
    rw [hD, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul, inv_pow]
  have hm : 0 < L + 1 := by positivity
  have hmix : contractPoint (k+1) x = (L / (L+1)) • h + (L+1)⁻¹ • z := by
    change (L+1)⁻¹ • (L • y + b) = _
    ext S
    simp only [z, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hmix]
  refine ⟨convex_slice n hh hz (by positivity) (by positivity) (by field_simp), ?_⟩
  have hdiam : ‖z - h‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro S
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    obtain ⟨hz0, hz1⟩ := slice_coord_bounds hz S
    obtain ⟨hh0, hh1⟩ := slice_coord_bounds hh S
    constructor <;> linarith
  have he : (L / (L+1)) • h + (L+1)⁻¹ • z - h = (L+1)⁻¹ • (z - h) := by
    ext S
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm)]
  refine (mul_le_of_le_one_right (inv_nonneg.mpr hm.le) hdiam).trans_lt ?_
  rw [one_div]
  exact (inv_lt_inv₀ hm hL).mpr (by linarith)

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.contractPoint_spec] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
