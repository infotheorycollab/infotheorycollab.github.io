import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.PlanRates
import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.Operational

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open InfoTheory.Problems.TwoObserverDmcCapacity
namespace Nested

variable {G C : Type} [Fintype G] [AddCommGroup G] [AddCommGroup C] [Fintype C]
  {M K L n : ℕ}

def failure (ν : ProbDist G) (enc : Fin M → Word G n) (u : Word G n → Fin K)
    (v : Word (G × G) n → Fin L) (dec : Fin K × Fin L → Fin M) (m : Fin M) :=
  ∑ y : Word (G × G × G) n, if dec (u (fun i => (y i).1),v (fun i => (y i).2)) ≠ m
    then ∏ i,(km ν).trans (enc m i) (y i) else 0

lemma average [NeZero M] (ν : ProbDist G) (enc : Fin M → Word G n) (u : Word G n → Fin K)
    (v : Word (G × G) n → Fin L) (dec : Fin K × Fin L → Fin M) {ε : ℝ}
    (h : ∀ m,failure ν enc u v dec m ≤ ε) :
    twoObserverAvgError (km ν) n M K L enc u v dec ≤ ε := by
  rw [twoObserverAvgError,ite_eq_right (NeZero.ne M)]
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun m _ => h m
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  change 1 / (M:ℝ) * (∑ m,failure ν enc u v dec m) ≤ ε
  rw [one_div,inv_mul_eq_div,div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))),mul_comm]
  exact hh

lemma failure_bound (ν : ProbDist G) (enc : Fin M → Word G n) (u : Word G n → Fin K)
    (v : Word (G × G) n → Fin L) (dec : Fin K × Fin L → Fin M)
    (D : Scheme (Word G n)) (m : Fin M)
    (h : ∀ t z : Word G n,
      D.code.read (D.code.first (t+z)) (D.code.aux t) = D.code.shift t + z →
      dec (u (t+z),v (fun i => (t i,enc m i+z i))) = m) :
    failure ν enc u v dec m ≤ 1 - D.code.success (iidDist ν n) := by
  let f := fun y : Word (G × G × G) n =>
    if dec (u (fun i => (y i).1),v (fun i => (y i).2)) ≠ m then (1:ℝ) else 0
  have he := block_expectation ν (enc m) f
  have hx : failure ν enc u v dec m =
      ∑ z,∑ t,(iidDist ν n).pmf z * (ProbDist.uniform : ProbDist (Word G n)).pmf t *
        f (observed (enc m) z t) := by
    rw [← he]
    simp [failure,f,mul_ite]
  rw [hx,Finset.sum_comm]
  let T := (ProbDist.uniform : ProbDist (Word G n))
  let N := iidDist ν n
  have e : ∑ t,∑ z,N.pmf z * T.pmf t = 1 := by
    simp_rw [← Finset.sum_mul,N.sum_one,one_mul,T.sum_one]
  unfold Plan.success
  conv_rhs => lhs; rw [← e]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro t _
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro z _
  have h0 := mul_nonneg (N.nonneg z) (T.nonneg t)
  change N.pmf z * T.pmf t *
    (if dec (u (t+z),v (fun i => (t i,enc m i+z i))) ≠ m then 1 else 0) ≤
      N.pmf z*T.pmf t-T.pmf t*(N.pmf z*D.code.win t z)
  unfold Plan.win
  by_cases hw : D.code.read (D.code.first (t+z)) (D.code.aux t) = D.code.shift t + z
  · simp [hw,h t z hw,mul_comm]
  simp only [ite_eq_right hw,mul_zero,sub_zero]
  exact mul_le_of_le_one_right h0 (by split <;> norm_num)

end Nested

open Lean in
run_cmd do
  for n in #[``Nested.average, ``Nested.failure_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
