import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Bernoulli
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Comparison
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Variance

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

def miss (x y : Word n) (j : Fin n) :=
  (1-bitSign (x j)*bitSign (y j))/2
def errors (x y : Word n) := ∑ j, miss x y j

lemma miss_eq (x y : Word n) (j : Fin n) :
    miss x y j = if x j ≠ y j then 1 else 0 := by
  unfold miss
  cases x j <;> cases y j <;> norm_num

lemma errors_eq (x y : Word n) : errors x y = (hammingDist y x : ℝ) := by
  unfold errors hammingDist
  simp_rw [miss_eq,ne_comm (a := x _)]
  rw [← sum_filter]; simp

lemma mask_le (J : Finset (Fin n)) (x y : Word n) :
    (hammingDist (masked J false y) x : ℝ) ≤ J.card + errors x y := by
  rw [errors_eq,← Nat.cast_add]
  apply Nat.cast_le.mpr
  unfold hammingDist
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro j hj
  by_cases h : j ∈ J
  · exact mem_union.mpr (.inl h)
  · exact mem_union.mpr (.inr (by simpa [masked,h] using hj))

lemma miss_mean (x : Word n) (ν : Fin n → ℝ) (hν : ∀ j, |ν j| ≤ 1) (i : Fin n) :
    (Law.signsOf ν hν).avg (fun y => miss x y i) = (1-bitSign (x i)*ν i)/2 := by
  simp only [miss,Law.div,Law.sub,Law.const,Law.scale,Law.signsOf_mean]

lemma miss_pair (x : Word n) (ν : Fin n → ℝ) (hν : ∀ j, |ν j| ≤ 1) {i j : Fin n}
    (h : i ≠ j) :
    (Law.signsOf ν hν).avg (fun y => miss x y i * miss x y j) =
      (Law.signsOf ν hν).avg (fun y => miss x y i) *
      (Law.signsOf ν hν).avg (fun y => miss x y j) := by
  rw [miss_mean,miss_mean]
  have he (y : Word n) : miss x y i * miss x y j =
      (1-bitSign (x i)*bitSign (y i)-bitSign (x j)*bitSign (y j)+
      bitSign (x i)*bitSign (x j)*(bitSign (y i)*bitSign (y j)))/4 := by
    unfold miss; ring
  simp only [he,Law.div,Law.add,Law.sub,Law.const,Law.scale,Law.signsOf_mean,
    Law.signsOf_pair _ _ h]
  ring

lemma errors_var (x : Word n) (ν : Fin n → ℝ) (hν : ∀ j, |ν j| ≤ 1) :
    (Law.signsOf ν hν).var (errors x) ≤ n := by
  apply Law.var_diagonal _ (miss x)
  · intro i
    rw [Law.var_eq]
    refine (sub_le_self _ (sq_nonneg _)).trans ?_
    apply Law.le
    intro y
    rw [miss_eq]; split <;> norm_num
  · intro i j h; exact miss_pair x ν hν h

open Lean in
run_cmd do
  for nm in #[``miss_eq, ``errors_eq, ``mask_le, ``miss_mean, ``miss_pair, ``errors_var] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
