import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Reset

/-! The finite block bounds in Lemma 2 suffice for all word lengths. -/
noncomputable section
open Matrix
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Reset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def kernel (B : Bool → Matrix ι ι ℝ) (w : List Bool) := (w.map B).prod

def weight (w : List Bool) : ℝ := (1/2 : ℝ)^w.length

structure BlockBounds (B Q : Bool → Matrix ι ι ℝ) (M : ℕ) : Prop where
  positive : 0 < M
  fair : ∀ w : List Bool, 0 < w.length → w.length ≤ M → ∀ i,
    |mass (kernel Q w i) - weight w| ≤ weight w / 32
  close : ∀ w : List Bool, 0 < w.length → w.length ≤ M → ∀ i,
    variation ((kernel B w - kernel Q w) i) ≤ weight w / 32
  reset : ∀ w : List Bool, w.length = M → ∃ c, ∀ i j, j ≠ c → kernel Q w i j = 0

variable {B Q : Bool → Matrix ι ι ℝ} {M : ℕ} {v : ι → ℝ}

theorem short_bound (h : BlockBounds B Q M) (hv : Good v)
    (w : List Bool) (hw : 0 < w.length) (hw' : w.length ≤ M) :
    0 < mass (v ᵥ* kernel B w) ∧ mass (v ᵥ* kernel B w) ≤ 9/8 * (mass v * weight w) ∧
      (w.length = M → Good (v ᵥ* kernel B w)) := by
  have hp : 0 < weight w := by unfold weight; positivity
  obtain ⟨hl,hu,hr⟩ := block_step hv hp (h.fair w hw hw') (h.close w hw hw')
  have ha := lt_of_lt_of_le (mul_pos (by norm_num : (0:ℝ) < 7/8) (mul_pos hv.1 hp)) hl
  exact ⟨ha, hu, fun he => ⟨ha, by linarith [hr (h.reset w he)]⟩⟩

theorem cylinder_positive {v : ι → ℝ} (h : BlockBounds B Q M) (hv : Good v) (w : List Bool) :
    0 < mass (v ᵥ* kernel B w) := by
  by_cases hw : w.length = 0
  · rw [List.length_eq_zero_iff.mp hw]
    simpa [kernel] using hv.1
  by_cases hs : w.length ≤ M
  · exact (short_bound h hv w (by omega) hs).1
  have hm := h.positive
  have he : (w.take M).length = M := by simp [Nat.min_eq_left (by omega : M ≤ w.length)]
  have hgood := (short_bound h hv (w.take M) (by omega) he.le).2.2 he
  have hd := cylinder_positive h hgood (w.drop M)
  rw [vecMul_vecMul] at hd
  have hk : kernel B (w.take M) * kernel B (w.drop M) = kernel B w := by
    rw [kernel, kernel, ← List.prod_append, ← List.map_append, List.take_append_drop]
    rfl
  rwa [hk] at hd
termination_by w.length
decreasing_by simp; omega

open Lean in
run_cmd do
  for nm in #[``short_bound, ``cylinder_positive] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Reset
end
