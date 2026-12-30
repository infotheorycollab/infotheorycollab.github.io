import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexLayerLaw

/-! Exact probability that the bucket of an item is clear of a fixed
set of other items in a uniform layer. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
open scoped Classical

variable {n B : ℕ} [Nonempty (Fin B)]

theorem avoid_fixed (W : Finset (Fin n)) (a : Fin B) :
    weight (fun x : Fin n → Fin B => ∀ k ∈ W, x k ≠ a) =
      (Fintype.card (Fin n → Fin B):ℝ) * (1-1/(B:ℝ))^W.card := by
  let P (k : Fin n) (b : Fin B) := k ∈ W → b ≠ a
  have hb : (0:ℝ) < B := by
    exact_mod_cast (by simpa using (Fintype.card_pos (α := Fin B)) : 0 < B)
  have hp (k) : weight (P k) = (B:ℝ)*(if k ∈ W then 1-1/(B:ℝ) else 1) := by
    by_cases h : k ∈ W
    · have he : P k = (fun b => ¬ b = a) := by funext b; simp [P,h]
      have hone : weight (fun b => b = a) = 1 := by
        unfold weight
        rw [sum_eq_single a]
        · simp
        · intro b _ hba
          simp [hba]
        · simp
      rw [he,weight_compl,hone]
      simp [h]
      field_simp
      <;> ring
    · simp [weight,P,h]
  rw [weight_pi P]
  simp_rw [hp]
  rw [prod_mul_distrib, ← prod_filter]
  simp [Fintype.card_fun]

theorem clear_chance (W : Finset (Fin n)) (i : Fin n) (hi : i ∉ W) :
    weight (fun x : Fin n → Fin B => ∀ k ∈ W, x k ≠ x i) =
      (Fintype.card (Fin n → Fin B):ℝ) * (1-1/(B:ℝ))^W.card := by
  let P (x : Fin n → Fin B) := ∀ k ∈ W, x k ≠ x i
  have he (x : Fin n → Fin B) (a : Fin B) :
      P (Function.update x i a) ↔ ∀ k ∈ W, x k ≠ a := by
    apply forall_congr'
    intro k
    apply forall_congr'
    intro hk
    have hki : k ≠ i := by rintro rfl; contradiction
    rw [Function.update_of_ne hki, Function.update_self]
  have hs := resample_sum i P
  conv_lhs at hs =>
    arg 2
    ext x
    unfold weight
    simp only [he]
  rw [sum_comm] at hs
  have hh (a : Fin B) : (∑ x : Fin n → Fin B, if ∀ k ∈ W, x k ≠ a then (1:ℝ) else 0) =
      (Fintype.card (Fin n → Fin B):ℝ) * (1-1/(B:ℝ))^W.card := by
    refine Eq.trans ?_ (avoid_fixed W a)
    unfold weight
    apply sum_congr rfl
    intro x _
    split_ifs <;> rfl
  simp_rw [hh] at hs
  rw [sum_const, card_univ, nsmul_eq_mul] at hs
  exact (mul_left_cancel₀ (by positivity : (Fintype.card (Fin B):ℝ) ≠ 0) hs).symm

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``clear_chance
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
