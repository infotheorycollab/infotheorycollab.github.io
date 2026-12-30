import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.TypeOrbit
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory InfoTheory.Bridge
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ}

def nats (P : ProbDist α) := shannonEntropy P * log 2

def poly (α : Type) [Fintype α] (n : ℕ) := ((n:ℝ)+1) ^ Fintype.card α

theorem poly_pos (α : Type) [Fintype α] (n : ℕ) : 0 < poly α n := by
  unfold poly
  positivity

theorem bits_to_exp (P : ProbDist α) (n : ℕ) :
    (2:ℝ)^((n:ℝ)*shannonEntropy P) = exp (n*nats P) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold nats
  congr 1
  ring

theorem type_lower (hn : 0 < n) {P : ProbDist α} (h : P ∈ typesSet α hn) :
    exp (n*nats P) / poly α n ≤ (typeClass hn P).card := by
  rw [div_eq_inv_mul,← bits_to_exp]
  exact typeClass_card_ge hn h

theorem type_upper (hn : 0 < n) (P : ProbDist α) :
    ((typeClass hn P).card:ℝ) ≤ exp (n*nats P) := by
  rw [← bits_to_exp]
  exact typeClass_card_le hn P

theorem few_types (hn : 0 < n) (S : Finset (Fin n → α)) {c : ℝ}
    (h : ∀ x ∈ S, nats (empiricalType hn x) ≤ c) :
    (S.card:ℝ) ≤ poly α n * exp (n*c) := by
  let T := (typesSet α hn).filter (fun P => nats P ≤ c)
  have hs : S ⊆ T.biUnion (typeClass hn) := by
    intro x hx
    refine Finset.mem_biUnion.mpr ⟨empiricalType hn x,Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x),h x hx⟩,?_⟩
    simp [typeClass]
  have hc : (T.card:ℝ) ≤ poly α n := by
    unfold poly
    exact_mod_cast (Finset.card_filter_le _ _).trans (card_typesSet_le α hn)
  calc
    _ ≤ ((∑ P ∈ T, (typeClass hn P).card:ℕ):ℝ) :=
      Nat.cast_le.mpr ((Finset.card_le_card hs).trans Finset.card_biUnion_le)
    _ ≤ ∑ _ ∈ T, exp (n*c) := by
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum fun P hp => (type_upper hn P).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hp).2 (by positivity)))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le

open Lean in
run_cmd do
  for n in #[``nats, ``poly, ``poly_pos, ``bits_to_exp, ``type_lower, ``type_upper, ``few_types] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
