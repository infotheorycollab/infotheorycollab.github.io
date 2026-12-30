import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BitExpansion

/-! Uniqueness of both coefficients when compared with any independently supplied expansion through second order. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey

variable {n : ℕ}

def SecondOrder (a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x → x ≤ δ →
    |binaryDeletionCapacity x - (1-binaryEntropy x + (a*x + b*x^2))| ≤ ε*x^2

theorem SecondOrder.unique {a b c d : ℝ} (h : SecondOrder a b) (g : SecondOrder c d) :
    a = c ∧ b = d := by
  have hs (ε : ℝ) (he : 0 < ε) : ∃ x : ℝ, 0 < x ∧
      ∀ y : ℝ, 0 < y → y ≤ x → |a-c+(b-d)*y| ≤ 2*ε*y := by
    obtain ⟨δ,hδ,h₁⟩ := h ε he
    obtain ⟨γ,hγ,h₂⟩ := g ε he
    refine ⟨min δ γ,lt_min hδ hγ,?_⟩
    intro y hy hu
    have hx := abs_le.mp (h₁ y hy (le_min_iff.mp hu).1)
    have hz := abs_le.mp (h₂ y hy (le_min_iff.mp hu).2)
    apply (mul_le_mul_iff_of_pos_right hy).mp
    rw [show |a-c+(b-d)*y| * y = |(a-c+(b-d)*y)*y| by rw [abs_mul,abs_of_pos hy],abs_le]
    constructor <;> linarith
  have hb : b = d := by
    by_contra hn
    have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
    obtain ⟨x,hx,ht⟩ := hs (|b-d|/8) (by positivity)
    have h₁ := abs_le.mp (ht x hx le_rfl)
    have h₂ := abs_le.mp (ht (x/2) (by positivity) (by linarith))
    rcases le_total 0 (b-d) with hl|hl
    · rw [abs_of_nonneg hl] at h₁ h₂
      linarith [mul_pos (lt_of_le_of_ne hl (Ne.symm (sub_ne_zero.mpr hn))) hx]
    · rw [abs_of_nonpos hl] at h₁ h₂
      linarith [mul_neg_of_neg_of_pos (lt_of_le_of_ne hl (sub_ne_zero.mpr hn)) hx]
  subst d
  refine ⟨?_,rfl⟩
  by_contra hn
  have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨x,hx,ht⟩ := hs (|a-c|/4) (by positivity)
  have hw := ht (min x 1) (by positivity) (min_le_left _ _)
  rw [sub_self,zero_mul,add_zero] at hw
  linarith [mul_le_mul_of_nonneg_left (min_le_right x 1) hp.le]

theorem ScaleModel.second_order {P : ℕ → ℂ → ℂ} {N : ℕ} {b c B : ℝ}
    (h : ScaleModel P (fun x => excess x) N b c B) :
    SecondOrder (bitCoeff P N 1) (bitCoeff P N 2) := by
  obtain ⟨D,hD,hh⟩ := h.bit_remainder 2
  intro ε he
  refine ⟨min (radius b N) (ε/D),lt_min h.to_pieces.pos (by positivity),?_⟩
  intro x hx hu
  obtain ⟨hr,ht⟩ := le_min_iff.mp hu
  have hh' := hh x hx hr
  simp [sum_range_succ] at hh'
  have hsq := mul_le_mul_of_nonneg_right ((le_div_iff₀ hD).mp ht) (sq_nonneg x)
  exact hh'.trans (by linarith)

open Lean in
run_cmd do
  for nm in #[``SecondOrder.unique,``ScaleModel.second_order] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Gevrey
end
