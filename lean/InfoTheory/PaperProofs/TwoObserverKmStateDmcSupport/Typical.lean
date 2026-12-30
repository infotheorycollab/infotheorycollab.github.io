import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Plan
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Block

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open Finset
namespace Nested
variable {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ}

def convolution (ν P : ProbDist G) := (ν.prod P).map (fun z => z.2 + z.1)

lemma convolution_expectation (ν P : ProbDist G) (f : Word G n → ℝ) :
    (∑ y, (iidDist (convolution ν P) n).pmf y * f y) =
      ∑ e, (iidDist P n).pmf e * ∑ z,(iidDist ν n).pmf z * f (e+z) := by
  let T (w : Word (G × G) n) := fun i => (w i).2 + (w i).1
  have hm (y : Word G n) : (iidDist (convolution ν P) n).pmf y =
      ∑ w, if T w = y then ∏ i, (ν.prod P).pmf (w i) else 0 := by
    change (∏ i, ∑ x : G × G, @ite ℝ (x.2+x.1 = y i) (Classical.propDecidable _)
      ((ν.prod P).pmf x) 0) = _
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun w _ => ?_
    by_cases h : T w = y
    · subst y; simp [T]
    rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  simp_rw [hm,sum_mul]
  rw [sum_comm]
  have hs (w : Word (G × G) n) :
      (∑ y,(if T w = y then ∏ i, (ν.prod P).pmf (w i) else 0) * f y) =
      (∏ i,(ν.prod P).pmf (w i)) * f (T w) := by simp [ite_mul]
  simp_rw [hs]
  let a := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => G) (fun _ => G)
  rw [← a.symm.sum_comp,Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro e _
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  change (∏ i,ν.pmf (z i) * P.pmf (e i)) * f (e+z) = _
  rw [prod_mul_distrib]
  unfold iidDist
  simp only
  ring

def trim (P : ProbDist G) (S : Finset G) (x : G) := if x ∈ S then P.pmf x else 0

theorem preserved (ν P : ProbDist G) (S T : Finset (Word G n)) {δ : ℝ}
    (hs : 1-δ ≤ ∑ x ∈ S,(iidDist P n).pmf x)
    (ht : 1-δ ≤ ∑ y ∈ T,(iidDist (convolution ν P) n).pmf y) :
    1-2*δ ≤ ∑ x, trim (iidDist P n) S x * retained (iidDist ν n) T x := by
  have e : (∑ y ∈ T,(iidDist (convolution ν P) n).pmf y) =
      ∑ x,(iidDist P n).pmf x * retained (iidDist ν n) T x := by
    simpa [retained,mul_ite,← sum_filter] using
      convolution_expectation ν P (fun y => if y ∈ T then (1:ℝ) else 0)
  rw [e] at ht
  let D := iidDist P n
  have h : (∑ x,D.pmf x * retained (iidDist ν n) T x) + ∑ x,trim D S x ≤
      ∑ x,trim D S x * retained (iidDist ν n) T x + 1 := by
    conv_rhs => rhs;rw [← D.sum_one]
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases hi : i ∈ S
    · simp [trim,hi]
    simp [trim,hi]
    exact mul_le_of_le_one_right (D.nonneg i) (retained_mem _ _ _).2
  have h0 : (∑ x,trim D S x) = ∑ x ∈ S,D.pmf x := by simp [trim,Finset.univ_inter]
  unfold D at h h0
  linarith

end Nested

open Lean in
run_cmd do
  for n in #[``Nested.convolution_expectation, ``Nested.preserved] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
