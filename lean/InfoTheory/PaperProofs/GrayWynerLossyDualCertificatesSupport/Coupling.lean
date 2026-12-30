import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Equivalence
import InfoTheory.Bridge.WynerZiv
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Finset Bridge
namespace Signal
variable {X : Type} {n l k : ℕ}

/-- An unrestricted conditional law of all three auxiliary labels given X.
Sampling this channel given X enforces the Markov condition with both side
information variables. -/
abbrev Joint (X : Type) (n l k : ℕ) := X → ProbDist (Fin n × Fin l × Fin k)

def Marginals (Q : Joint X n l k) (a : Signal X n)
    (b : Fin n → Signal X l) (c : Fin n → Signal X k) :=
  (∀ x i, (Q x).fst.pmf i = (a x).pmf i) ∧
  (∀ x i j, (∑ u, (Q x).pmf (i,j,u)) = (a x).pmf i * (b i x).pmf j) ∧
  ∀ x i u, (∑ j, (Q x).pmf (i,j,u)) = (a x).pmf i * (c i x).pmf u

theorem factor_joint (Q : Joint X n l k) :
    ∃ a b c, Marginals Q a b c := by
  let K := fun x => condChannelOfJoint (Q x)
  let D : Fin n → X → ProbDist (Fin l × Fin k) :=
    fun i x => ⟨(K x).trans i,(K x).nonneg i,(K x).sum_one i⟩
  refine ⟨fun x => (Q x).fst,fun i x => (D i x).fst,fun i x => (D i x).snd,
    fun _ _ => rfl,?_,?_⟩
  · intro x i j
    change _ = (Q x).fst.pmf i * ∑ u, (K x).trans i (j,u)
    rw [mul_sum]
    exact sum_congr rfl fun u _ => (condChannelOfJoint_mul _ _ _).symm
  · intro x i u
    change _ = (Q x).fst.pmf i * ∑ j, (K x).trans i (j,u)
    rw [mul_sum]
    exact sum_congr rfl fun j _ => (condChannelOfJoint_mul _ _ _).symm

def independent (a : Signal X n) (b : Fin n → Signal X l) (c : Fin n → Signal X k) :
    Joint X n l k := fun x =>
  { pmf := fun t => (a x).pmf t.1 * ((b t.1 x).prod (c t.1 x)).pmf t.2
    nonneg := fun t => mul_nonneg ((a x).nonneg _) (ProbDist.nonneg _ _)
    sum_one := by
      rw [Fintype.sum_prod_type]
      simp only [← mul_sum,ProbDist.sum_one,mul_one] }

theorem independent_marginals (a : Signal X n) (b : Fin n → Signal X l)
    (c : Fin n → Signal X k) : Marginals (independent a b c) a b c := by
  refine ⟨fun x i => ?_,fun x i j => ?_,fun x i u => ?_⟩
  · simp only [independent,ProbDist.fst,← mul_sum,ProbDist.sum_one,mul_one]
  · simp only [independent,ProbDist.prod,← mul_sum,ProbDist.sum_one,mul_one]
  · simp only [independent,ProbDist.prod,← mul_sum,← sum_mul,ProbDist.sum_one,one_mul]

theorem recouple (Q : Joint X n l k) :
    ∃ a b c, Marginals Q a b c ∧ Marginals (independent a b c) a b c := by
  obtain ⟨a,b,c,h⟩ := factor_joint Q
  exact ⟨a,b,c,h,independent_marginals a b c⟩

end Signal

open Lean in
run_cmd do
  for n in #[``Signal.factor_joint, ``Signal.independent_marginals, ``Signal.recouple] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
