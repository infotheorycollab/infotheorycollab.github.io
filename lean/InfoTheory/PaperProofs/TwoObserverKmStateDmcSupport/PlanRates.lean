import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Typical
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Cardinal

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

namespace Nested

structure Scheme (G : Type) where
  K : Type
  L : Type
  [fk : Fintype K]
  [fl : Fintype L]
  [nk : Nonempty K]
  [nl : Nonempty L]
  code : Plan G K L

attribute [instance] Scheme.fk Scheme.fl Scheme.nk Scheme.nl

variable {G : Type} [Fintype G] [AddCommGroup G]

def Achieves (ν : ProbDist G) (a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ D : Scheme (Word G n), D.code.success (iidDist ν n) ≥ 1 - ε ∧
      (Fintype.card D.K:ℝ) ≤ 2^((n:ℝ)*(a+ε)) ∧
      (Fintype.card D.L:ℝ) ≤ 2^((n:ℝ)*(b+ε))

theorem nested (F : Type) [Field F] [Fintype F] [Module F G]
    (ν P : ProbDist G) :
    Achieves ν (Frontier.cost ν P) (Frontier.cost ν P - shannonEntropy P) := by
  intro ε he
  let δ := ε / 7
  have hd : 0 < δ := by unfold δ; positivity
  let a := log2 (Fintype.card F)
  let u := shannonEntropy P
  let f := Frontier.cost ν P
  let W := convolution ν P
  obtain ⟨m,hm⟩ := aep_typical_prob_tendsto_one P hd hd
  obtain ⟨j,hj⟩ := aep_typical_prob_tendsto_one W hd hd
  filter_upwards [eventual_small (a:=a) hd hd,eventually_ge_atTop m,eventually_ge_atTop j]
    with n ha hn hn'
  obtain ⟨k,l,hk,hl,hkl,hl'⟩ := dimensions (shannonEntropy_nonneg P)
    (entropy_le_cost ν P) (log_field_pos F) hd ha.1
  let K := Fin k → F
  let L := Fin l → F
  let S := weakTypicalSet P n δ
  let T := weakTypicalSet W n δ
  let R := iidDist P n
  let N := iidDist ν n
  letI : Fintype (Checks F (Word G n) K L) :=
    Fintype.ofInjective (fun φ : Checks F (Word G n) K L => (φ : Word G n → K × L))
      (fun _ _ h => LinearMap.ext fun i => congrFun h i)
  have hp : ∀ i,0 ≤ trim R S i := by
    intro i
    unfold trim
    split
    · exact R.nonneg _
    exact le_rfl
  have hs : ∑ i,trim R S i ≤ 1 := by
    rw [← R.sum_one]
    exact Finset.sum_le_sum fun i _ => by
      unfold trim
      split
      · exact le_rfl
      exact R.nonneg _
  have hf (i : Word G n) : trim R S i * (Fintype.card K-1:ℝ) ≤ δ := by
    refine (flat F (hp i) hk ?_).trans ha.2
    unfold trim
    split
    next hi =>
      simp only [S,weakTypicalSet,Finset.mem_filter,Finset.mem_univ,true_and] at hi
      rw [neg_mul]
      exact hi.2
    positivity
  have ht : (T.card:ℝ)/Fintype.card (K × L) ≤ δ :=
    (pack F hl (weakTypicalSet_card_le W n δ)).trans ha.2
  obtain ⟨C,hC⟩ := construct F _ N T hp hs hd.le hf ht (preserved ν P S T (hm n hn) (hj n hn'))
  refine ⟨⟨K × L,L,C⟩,?_,?_,?_⟩
  · exact (show 1-ε ≤ 1-7*δ by unfold δ;linarith).trans hC
  · change (Fintype.card (K × L):ℝ) ≤ _
    rw [card_check F]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    exact hkl.trans (mul_le_mul_of_nonneg_left (by unfold δ;linarith) (Nat.cast_nonneg _))
  change (Fintype.card L:ℝ) ≤ _
  rw [card_field F]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  exact hl'.trans (mul_le_mul_of_nonneg_left (by unfold δ;linarith) (Nat.cast_nonneg _))

end Nested

open Lean in
run_cmd do
  for n in #[``Nested.nested] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
