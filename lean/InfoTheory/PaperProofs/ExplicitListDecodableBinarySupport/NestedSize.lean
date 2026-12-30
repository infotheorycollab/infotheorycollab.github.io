import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.NestedFamily

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators

open InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed


variable {a m J : ℕ}

lemma subspace_card (V : BitSubspace a) : (V : Set (BitVector a)).toFinset.card = 2^rank V := by
  rw [Set.toFinset_card]
  change Fintype.card V = _
  rw [← Nat.card_eq_fintype_card,bitSubspace_card]

lemma inputs_bound (P : Pass a m) (J : ℕ) :
    Fintype.card (inputs P J) ≤ (2^rank P.V)^J := by
  rw [Fintype.card_coe]
  unfold inputs
  apply le_trans (Finset.card_filter_le _ _)
  rw [Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin,subspace_card]

lemma nonzero_bound (a : ℕ) : Fintype.card (Nonzero a) ≤ 2^a := by
  rw [← binary_card a]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

lemma config_size (P : Pass a m) (J : ℕ) :
    Fintype.card (Config P J) =
      Fintype.card (inputs P J) * ∑ y, (targets P y).card^J := by
  simp [Config,Fintype.card_sigma]

lemma config_bound (P : Pass a m) (J : ℕ) (ht : P.t ∈ Icc (0:ℝ) (1/2)) :
    (Fintype.card (Config P J):ℝ) ≤
      ((2:ℝ)^rank P.V)^J * (2^m * exp (m*binEntropy P.t)^J) := by
  rw [config_size,Nat.cast_mul,Nat.cast_sum]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact_mod_cast inputs_bound P J
  calc
    _ ≤ ∑ _y : Fin m → Fin 2, exp (m*binEntropy P.t)^J := by
      apply Finset.sum_le_sum
      intro y _
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) (ball_upper ht y) J
    _ = _ := by simp

lemma config_total (P : Pass a m) (J : ℕ) (ha : a ≤ m) :
    Fintype.card (Config P J) ≤ (2^m)^J * (2^m * (2^m)^J) := by
  rw [config_size]
  apply Nat.mul_le_mul
  · apply (inputs_bound P J).trans
    have hv : rank P.V ≤ a := by simpa [rank] using Submodule.finrank_le P.V
    gcongr
    exact hv.trans ha
  calc
    _ ≤ ∑ _y : Fin m → Fin 2, (2^m)^J := by
      apply Finset.sum_le_sum
      intro y _
      apply Nat.pow_le_pow_left
      simpa using Finset.card_le_univ (targets P y)
    _ = _ := by simp


open Lean in
run_cmd do
  for n in #[``subspace_card, ``inputs_bound, ``nonzero_bound, ``config_size, ``config_bound, ``config_total] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
end
