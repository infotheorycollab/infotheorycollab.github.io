import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassChannel
import Mathlib.Data.Finset.Powerset

/-! Large total block score forces many distinct atypically large coordinates,
uniformly for list indicators and fractional soft scores. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
open Finset
variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    {W : Channel I A B} {Z : Rule I A B} {ε γ : ℝ} {d : ℕ}

def Sparse (W : Channel I A B) (Z : Rule I A B) (ε γ : ℝ) (d : ℕ) : Prop :=
  ∃ G : Finset I, (∀ i ∉ G, W.mean Z i ≤ ε) ∧
    (G.card:ℝ) + Fintype.card I * γ + d ≤ Z.cut

def Hits (Z : Rule I A B) (x : I → A) (y : I → B) := Z.cut ≤ ∑ i, Z.z i (y i) (x i)

lemma witness (hs : Sparse W Z ε γ d) (hg : 0 ≤ γ) {x : I → A} {y : I → B} (hh : Hits Z x y) :
    ∃ J : Finset I, J.card = d ∧ (∀ i ∈ J, W.mean Z i ≤ ε) ∧
      γ^d ≤ ∏ i ∈ J, Z.z i (y i) (x i) := by
  classical
  obtain ⟨G,hG,hcut⟩ := hs
  let H := univ.filter fun i => i ∉ G ∧ γ ≤ Z.z i (y i) (x i)
  have hsum : (∑ i, Z.z i (y i) (x i)) ≤
      ∑ i : I, ((if i ∈ G then (1:ℝ) else 0) + γ + if i ∈ H then 1 else 0) := by
    refine sum_le_sum fun i _ => ?_
    have h := Z.le_one i (y i) (x i)
    by_cases hi : i ∈ G
    · simp [H,hi];linarith
    by_cases hj : γ ≤ Z.z i (y i) (x i)
    · simp [H,hi,hj];linarith
    · simp [H,hi,hj];linarith
  simp only [sum_add_distrib,Fintype.sum_ite_mem,sum_const,card_univ,nsmul_eq_mul,mul_one] at hsum
  have hd : d ≤ H.card := by
    have hi : (d:ℝ) ≤ H.card := by unfold Hits at hh;linarith only [hcut,hh,hsum]
    exact_mod_cast hi
  obtain ⟨J,hJ,hsize⟩ := exists_subset_card_eq hd
  refine ⟨J,hsize,fun i hi => hG i (mem_filter.mp (hJ hi)).2.1,?_⟩
  rw [← hsize,← prod_const]
  exact prod_le_prod₀ (fun _ _ => hg) fun i hi => (mem_filter.mp (hJ hi)).2.2

open Lean in
run_cmd do
  for n in #[``Sparse, ``Hits, ``witness] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
end
