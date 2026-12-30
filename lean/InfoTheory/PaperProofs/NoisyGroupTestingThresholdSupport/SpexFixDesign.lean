import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexItemAverage

/-! Selection of a deterministic design by averaging over exact-size supports. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
open scoped Classical
variable {A G : Type} [Fintype A] [Fintype G]

theorem assignment_average (P : G → Prop) (f : G → A → ℝ)
    {z y : ℝ} (hy : 0 ≤ y) (h : weight (fun g => ¬P g) ≤ (Fintype.card G:ℝ)*z)
    (hf : ∀ g a, 0 ≤ f g a)
    (hp : ∀ g, P g → (Fintype.card A:ℝ)*(1-y) ≤ ∑ a, f g a) :
    (Fintype.card G:ℝ)*((Fintype.card A:ℝ)*(1-y-z)) ≤ ∑ g, ∑ a, f g a := by
  have hh (g) (_ : g ∈ univ) : (Fintype.card A:ℝ) *
      (1-y-@ite ℝ (¬P g) (Classical.propDecidable _) 1 0) ≤ ∑ a, f g a := by
    by_cases hg : P g
    · simpa [hg] using hp g hg
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (by simp only [hg,not_false_eq_true,ite_true]; linarith))
        (sum_nonneg (fun a _ => hf g a))
  have hm := sum_le_sum hh
  rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at hm
  simp only [weight] at h
  linarith only [hm,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (Fintype.card A))]

theorem fix_design {k n : ℕ} [Nonempty G] [Nonempty A] (hk : k ≤ n)
    (f : G → A → Finset (Fin n) → ℝ) {v : ℝ}
    (h : ∀ S ∈ supports k, (Fintype.card G:ℝ)*((Fintype.card A:ℝ)*v) ≤
      ∑ g, ∑ a, f g a S) :
    ∃ g a, v ≤ (∑ S ∈ supports k, f g a S)/(n.choose k:ℝ) := by
  have hs := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at hs
  have hc : (supports k : Finset (Finset (Fin n))).card = n.choose k := by
    simp [supports]
  rw [hc,sum_comm] at hs
  by_contra! hn
  have hlt (g : G) (_ : g ∈ univ) :
      (∑ S ∈ supports k, ∑ a, f g a S) < ∑ _a : A, v*(n.choose k:ℝ) := by
    rw [sum_comm]
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro a _
    exact (div_lt_iff₀ (show (0:ℝ) < n.choose k by exact_mod_cast Nat.choose_pos hk)).mp (hn g a)
  have hh := sum_lt_sum_of_nonempty univ_nonempty hlt
  simp only [sum_const,card_univ,nsmul_eq_mul] at hh
  linarith only [hs,hh]

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  for result in [``fix_design,``assignment_average] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
