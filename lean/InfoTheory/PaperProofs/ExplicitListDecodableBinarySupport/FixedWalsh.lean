import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedModel

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


variable {m : ℕ}

lemma dual_tilt {z : ℝ} (hz : 0 < z) (h1 : z ≤ 1) : 0 ≤ cssT z :=
  div_nonneg (sub_nonneg.mpr h1) (by linarith)

/-- The factorization used in the binary MacWilliams identity also applies
before summing over the dual subspace. -/
lemma transform (u : BitVector m) {z : ℝ} (hz : 0 < z) :
    ∑ x : BitVector m, signChar (u ⬝ᵥ x) * z ^ bitWeight x =
      (1+z)^m * cssT z ^ bitWeight u := by
  have hp (x : BitVector m) : signChar (u ⬝ᵥ x) * z ^ bitWeight x =
      ∏ i, signChar (u i * x i) * z ^ bitWt1 (x i) := by
    rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    unfold bitWeight dotProduct
    congr 1
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp [signChar_zero]
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,signChar_add,ih]
  simp_rw [hp]
  rw [sum_bitVec_prod (fun i b => signChar (u i * b)*z ^ bitWt1 b)]
  simp_rw [singleBit_fourier _ hz]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum]
  rfl

lemma transform_shift (u y : BitVector m) {z : ℝ} (hz : 0 < z) :
    ∑ x : BitVector m, signChar (u ⬝ᵥ x) * z ^ bitWeight (x+y) =
      signChar (u ⬝ᵥ (-y)) * ((1+z)^m * cssT z ^ bitWeight u) := by
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (-y))]
  rw [← transform u hz,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change signChar (u ⬝ᵥ (x + -y)) * z ^ bitWeight (x + -y + y) = _
  rw [add_assoc,neg_add_cancel,add_zero,dotProduct_add,signChar_add]
  ring

lemma dual_indicator (A : BitSubspace m) (f : BitVector m → ℝ) :
    (Fintype.card (bitDual A):ℝ) * (∑ x : A, f x) =
      ∑ u : bitDual A, ∑ x : BitVector m, signChar (u.1 ⬝ᵥ x) * f x := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,sum_signChar_dot,bitDual_bitDual,ite_mul,zero_mul]
  rw [← Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_bij (fun x _ => x.1) (fun x _ => by simp [x.2])
    (fun a b _ _ e => Subtype.ext e)
    (fun x h => ⟨⟨x,(Finset.mem_filter.mp h).2⟩,Finset.mem_univ _,rfl⟩) (fun _ _ => rfl)

/-- The zero coset maximizes the Hamming exponential moment. -/
lemma coset_le (A : BitSubspace m) (y : BitVector m) {z : ℝ} (hz : 0 < z) (h1 : z ≤ 1) :
    ∑ x : A, z ^ bitWeight (x.1+y) ≤ binWeightEnum A z := by
  have hc : 0 < (Fintype.card (bitDual A) : ℝ) := by rw [card_space]; positivity
  apply le_of_mul_le_mul_left _ hc
  rw [binWeightEnum,dual_indicator A (fun x => z ^ bitWeight (x+y)),
    dual_indicator A (fun x => z ^ bitWeight x)]
  apply Finset.sum_le_sum
  intro u _
  rw [transform_shift _ _ hz,transform _ hz]
  have ht := dual_tilt hz h1
  apply mul_le_of_le_one_left (by positivity)
  unfold signChar
  split <;> norm_num

lemma dual_formula (A : BitSubspace m) (θ : ℝ) :
    partition A θ = ((1+tilt θ)/2)^m * binWeightEnum (bitDual A) (cssT (tilt θ)) := by
  have h := macwilliams_bin (bitDual A) (tilt_pos θ)
  rw [bitDual_bitDual,bitDual_dim] at h
  have hr : rank A ≤ m := by simpa [rank] using Submodule.finrank_le A
  rw [partition,h,card_space,div_pow,inv_mul_eq_div]
  change ((1+tilt θ)^m / 2^(m-rank A)) * _ / _ = _
  have e : (2:ℝ)^(m-rank A) * 2^rank A = 2^m := by rw [← pow_add,Nat.sub_add_cancel hr]
  rw [← e]
  ring

open Lean in
run_cmd do
  for n in #[``transform, ``transform_shift, ``dual_indicator, ``coset_le, ``dual_formula] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
