import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileGridContinuity
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.ComputeLog

/-! An explicit upper grid resolution that uses only integer arithmetic. -/

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

private def meshScale (N t : ℕ) : ℕ := 2 * (32 + 8 * N) * t

/-- A denominator for the rational simplex mesh, for alphabet sizes `c₁,c₂,cY`. -/
def profileUpperMeshDenom (c₁ c₂ cY t : ℕ) : ℕ :=
  2 * max c₁ c₂ * meshScale (c₁ * c₂ * cY) t ^ 2

theorem profileUpperMeshDenom_pos {c₁ c₂ cY t : ℕ} (h₁ : 0 < c₁) (ht : 0 < t) :
    0 < profileUpperMeshDenom c₁ c₂ cY t := by
  have hmax := h₁.trans_le (le_max_left c₁ c₂)
  unfold profileUpperMeshDenom meshScale
  positivity

/-- Rounding with the explicit denominator fits a radius whose modulus is at most `1/(2*t)`. -/
theorem profileUpperMesh_resolution (X₁ X₂ Y : Type*) [Fintype X₁] [Fintype X₂] [Fintype Y]
    [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {t : ℕ} (ht : 0 < t) :
    let k := profileUpperMeshDenom (Fintype.card X₁) (Fintype.card X₂) (Fintype.card Y) t
    ∃ r : ℝ,
      (Fintype.card X₁ : ℝ) / k ≤ r ∧ (Fintype.card X₂ : ℝ) / k ≤ r ∧
        2 * r ≤ 1 / 2 ∧ profileGridModulus X₁ X₂ Y r ≤ 1 / (2 * (t : ℝ)) := by
  dsimp only
  let N := Fintype.card X₁ * Fintype.card X₂ * Fintype.card Y
  let B : ℝ := 32 + 8 * (N : ℝ)
  let x : ℝ := 1 / (2 * B * t)
  let r := x * x / 2
  let C := max (Fintype.card X₁) (Fintype.card X₂)
  let k := profileUpperMeshDenom (Fintype.card X₁) (Fintype.card X₂) (Fintype.card Y) t
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hN : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos) (Fintype.card_pos (α := Y))
  have hB : 0 < B := by dsimp [B]; positivity
  have hx : 0 < x := by dsimp [x]; positivity
  have hxhalf : x ≤ 1 / 2 := by
    have hB1 : 1 ≤ B := by
      dsimp [B]
      linarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg _]
    dsimp [x]
    apply (div_le_iff₀ (by positivity : 0 < 2 * B * (t : ℝ))).mpr
    nlinarith [mul_le_mul_of_nonneg_left ht1 hB.le]
  have hr₂ : 2 * r = x * x := by dsimp [r]; ring
  have hsq : x * x ≤ x := mul_le_of_le_one_right hx.le (hxhalf.trans (by norm_num))
  have hC : (0 : ℝ) < C := by
    exact_mod_cast (Fintype.card_pos (α := X₁)).trans_le (le_max_left _ _)
  have hk : (k : ℝ) = 2 * (C : ℝ) * (2 * B * (t : ℝ)) ^ 2 := by
    simp [k, C, N, B, profileUpperMeshDenom, meshScale]
  have hmesh : (C : ℝ) / k = r := by
    rw [hk]
    dsimp [r, x]
    field_simp [hC.ne', hB.ne', ht'.ne']
  refine ⟨r, ?_, ?_, by rw [hr₂]; exact hsq.trans hxhalf, ?_⟩
  · rw [← hmesh]
    exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_left (Fintype.card X₁) (Fintype.card X₂)) (by positivity)
  · rw [← hmesh]
    exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_right (Fintype.card X₁) (Fintype.card X₂)) (by positivity)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    linarith
  have hlog : log2 (N : ℝ) ≤ 2 * (N : ℝ) := by
    unfold log2
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N)
    have hmul := mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ 2 * (N : ℝ) by positivity)
    linarith
  have hbin : binaryEntropy (x * x) ≤ 8 * x := by
    have h₁ := Dmbc.entropy_modulus (x := x * x) (y := 0) (t := x)
      ⟨by positivity, by linarith⟩ (by simp) hx (by simp [abs_of_nonneg (by positivity : 0 ≤ x * x)])
    have h₂ := Dmbc.entropy_modulus (x := 1 - x * x) (y := 1) (t := x)
      ⟨by linarith, by nlinarith⟩ (by simp) hx (by
        have he : 1 - x * x - 1 = -(x * x) := by ring
        rw [he, abs_neg, abs_of_nonneg (by positivity)])
    have he₀ : negPLogP 0 = 0 := by simp [negPLogP]
    have he₁ : negPLogP 1 = 0 := by simp [negPLogP, log2]
    rw [he₀, sub_zero, abs_le] at h₁
    rw [he₁, sub_zero, abs_le] at h₂
    unfold binaryEntropy
    linarith [h₁.2, h₂.2]
  unfold profileGridModulus
  rw [hr₂]
  change 4 * (binaryEntropy (x * x) + x * x * log2 (N : ℝ)) ≤ _
  calc
    _ ≤ 4 * (8 * x + x * x * (2 * (N : ℝ))) := by
      gcongr
    _ ≤ 4 * (8 * x + x * (2 * (N : ℝ))) := by
      gcongr
    _ = B * x := by dsimp [B]; ring
    _ = _ := by dsimp [x]; field_simp

end InfoTheory.PaperProofs.PartiallyAsynchronousMac

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``InfoTheory.PaperProofs.PartiallyAsynchronousMac.profileUpperMesh_resolution] do
    for ax in ← Lean.collectAxioms name do
      if ax ∉ allowed then
        throwError "Non-standard axiom {ax} in {name}"
