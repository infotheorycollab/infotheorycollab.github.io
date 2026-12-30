import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KLBookMean

/-! Finite KL resolvability with an arbitrary positive smoothing slack. The
comparison and ensemble mean are distinct laws, with no support requirement
on the latter. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

variable {A : Type*} [Fintype A] {L : ℕ}

theorem klBook_density (Q N : ProbDist Z) (hN : ∀ z, 0 < N.pmf z) :
    klNats Q N = ∑ z, N.pmf z * ((Q.pmf z / N.pmf z)*log (Q.pmf z / N.pmf z)) := by
  rw [klNats_eq_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_assoc,mul_div_cancel₀ _ (hN z).ne']
  split
  · next h => rw [le_antisymm h (Q.nonneg z),zero_mul]
  · rfl

theorem klBook_expectation (P : ProbDist A) (Q : A → ProbDist Z) (N : ProbDist Z)
    (hN : ∀ z, 0 < N.pmf z) (hL : 0 < L) {η t C : ℝ}
    (hη : 0 < η) (ht : 0 < t) (ht' : t ≤ 1)
    (hC : ∀ a, (∑ z, (Q a).pmf z * exp (t*(log ((Q a).pmf z/N.pmf z)-log L-log η))) ≤ C) :
    letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
    finiteMean (iidDist P L) (fun X => klNats (mixtureDist ProbDist.uniform (Q ∘ X)) N) ≤
      klNats (mixtureDist P Q) N + η + C/t := by
  letI : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  let x := fun z a => (Q a).pmf z/N.pmf z
  let F := mixtureDist P Q
  let R := fun X : Fin L → A => mixtureDist ProbDist.uniform (Q ∘ X)
  let U := iidDist P L
  let f := fun z => F.pmf z / N.pmf z
  let r := fun z X => (R X).pmf z/N.pmf z
  let g := fun z a => exp (t*(log (x z a)-log L-log η))
  have hpoint (z) : finiteMean U (fun X => r z X * log (r z X)) ≤
      f z * log (f z) + η + finiteMean P (fun a => x z a*g z a/t) := by
    have hf : f z = finiteMean P (x z) := by
      simp only [f,F,finiteMean,x,mixtureDist,sum_div,mul_div_assoc]
    have he (X) : r z X = (∑ i, x z (X i))/L := by
      simp only [r,R,mixtureDist,ProbDist.uniform,Fintype.card_fin,Function.comp_apply,x]
      rw [← mul_sum,one_div,inv_mul_eq_div,← sum_div,div_right_comm]
    simp_rw [hf,he]
    exact klBook_mean P (x z) (fun a => div_nonneg ((Q a).nonneg z) (hN z).le) hL hη ht ht'
  have hfirst (z) : N.pmf z * finiteMean P (fun a => x z a*g z a/t) =
      ∑ a, P.pmf a * ((Q a).pmf z*g z a) / t := by
    rw [finiteMean,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    unfold x
    field_simp [(hN z).ne',ht.ne']
  have hlast : (∑ z, N.pmf z * finiteMean P (fun a => x z a*g z a/t)) ≤ C/t := by
    simp_rw [hfirst]
    rw [sum_comm]
    simp_rw [← sum_div,← mul_sum]
    refine div_le_div_of_nonneg_right ?_ ht.le
    calc
      _ ≤ ∑ a, P.pmf a * C := sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (hC a) (P.nonneg _)
      _ = C := by rw [← sum_mul,P.sum_one,one_mul]
  have hs := sum_le_sum (s := univ) fun z _ => mul_le_mul_of_nonneg_left (hpoint z) (hN z).le
  simp only [mul_add,sum_add_distrib,← sum_mul,N.sum_one,one_mul] at hs
  have he : finiteMean U (fun X => klNats (R X) N) =
      ∑ z, N.pmf z * finiteMean U (fun X => r z X * log (r z X)) := by
    simp_rw [fun X => klBook_density (R X) N hN,finiteMean,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun X _ => mul_left_comm _ _ _
  change finiteMean U (fun X => klNats (R X) N) ≤ klNats F N + η + C/t
  rw [he,klBook_density F N hN]
  exact hs.trans (add_le_add le_rfl hlast)

end
open Lean in
run_cmd do
  for decl in [``klBook_density,
      ``klBook_expectation] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
