import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Coset
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.BookJoin
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Shortening

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

namespace Nested
variable {G : Type} [Fintype G] [AddCommGroup G]

theorem short_book (F : Type) [Field F] [Fintype F] [Module F G]
    (ν P : ProbDist G) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ C : Book (Word G n),
      C.D.code.success (iidDist ν n) ≥ 1-ε ∧
      (Fintype.card C.K:ℝ) ≤ 2^(n*shannonEntropy P) ∧
      (Fintype.card C.L:ℝ) = 2^(n*log2 (Fintype.card G)) ∧
      2^(n*(log2 (Fintype.card G)+shannonEntropy P-Frontier.cost ν P-ε)) ≤
        (Fintype.card C.X:ℝ) := by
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
  obtain ⟨A,hA⟩ := find_checks (F:=F) _ N T hp hs hd.le hf ht
    (preserved ν P S T (hm n hn) (hj n hn'))
  obtain ⟨d,e,he'⟩ := translate A T N _ hp
  refine ⟨coset A T d e,?_,?_,word_size G n,?_⟩
  · exact (show 1-ε ≤ 1-7*δ by unfold δ;linarith).trans (hA.trans he')
  · change (Fintype.card K:ℝ) ≤ _
    rw [card_field F]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    rcases hk with h|h
    · rw [h,Nat.cast_zero,zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (shannonEntropy_nonneg _)
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have hsize : (Fintype.card (Word G n):ℝ) ≤
      Fintype.card (coset A T d e).X * (Fintype.card L:ℝ) := by exact_mod_cast coset_size A T d e
  apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card L:ℝ) by positivity)
  refine le_trans ?_ hsize
  rw [word_size G,card_field F,← Real.rpow_add zero_lt_two]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  unfold δ at hl'
  linarith [mul_nonneg (Nat.cast_nonneg n) he.le]

theorem side_information (F : Type) [Field F] [Fintype F] [Module F G]
    (ν P : ProbDist G) :
    Region ν (shannonEntropy P) (log2 (Fintype.card G))
      (log2 (Fintype.card G)+shannonEntropy P-Frontier.cost ν P) := by
  intro ε he
  filter_upwards [short_book F ν P he] with n hn
  obtain ⟨C,hc,hk,hl,hm⟩ := hn
  refine ⟨C,hc,hk.trans ?_,hl.le.trans ?_,hm⟩ <;>
    exact Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he.le) (Nat.cast_nonneg _))

end Nested

open Lean in
run_cmd do
  for n in #[``Nested.short_book, ``Nested.side_information] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
