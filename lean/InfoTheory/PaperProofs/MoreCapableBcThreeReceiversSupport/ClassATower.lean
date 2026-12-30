import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.ClassARefine
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.ClassA
open Set Filter Topology
open scoped Classical
variable {X Y Z T V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype V]

open RateTransfer Split

def deep (l : Tower X) (A : DMC X Y) (B : DMC X Z) :=
  ∑ i, l.weight.pmf i * (after (l.inner i) A).avg B

lemma deep_eq (l : Tower X) (A : DMC X Y) (B : DMC X Z) :
    l.avg (together A B) = l.avg A + deep l A B := by
  simp only [Tower.avg,after_avg,mul_add,Finset.sum_add_distrib,deep]

lemma deep_swap (l : Tower X) (A : DMC X Y) (B : DMC X Z) :
    l.avg A + deep l A B = l.avg B + deep l B A := by
  rw [← deep_eq,← deep_eq]
  exact Finset.sum_congr rfl fun i _ => congrArg (l.weight.pmf i * ·) (avg_swap (l.inner i) A B)

lemma deep_le (l : Tower X) (A : DMC X Y) (B : DMC X Z) :
    deep l A B ≤ l.avg B :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (avg_mid (l.inner i) A B) (l.weight.nonneg i)

/-- Adjoin future strong observations only to the finer layer. -/
def future (l : Tower X) (R : DMC X Y) : Tower X where
  U := l.U
  weight := l.weight
  inner i := after (l.inner i) R

lemma future_outer (l : Tower X) (R : DMC X Y) : (future l R).outer = l.outer := by
  simp [Tower.outer,future,after_mix]
  rfl

lemma future_avg (l : Tower X) (R : DMC X Y) (A : DMC X Z) :
    (future l R).avg A = deep l R A := rfl

/-- Adjoin the virtual past to the outer index and the full middle
observation to the inner index. -/
def past (l : Tower X) (B : DMC X Y) (W : DMC X V) (Q : DMC Y V) : Tower X where
  U := l.U × V
  weight := (after l.outer W).weight
  inner i := refineRow (l.inner i.1) B Q i.2

variable {B : DMC X Y} {W : DMC X V} {Q : DMC Y V}

lemma past_outer (l : Tower X) (h : ∀ x z, W.trans x z = ∑ y, B.trans x y * Q.trans y z) :
    (past l B W Q).outer = after l.outer W := by
  let f := fun i : l.U × V => (refineRow (l.inner i.1) B Q i.2).mix
  have e : f = (after l.outer W).row := funext fun i => refined_mix (l.inner i.1) h i.2
  change ({U := l.U × V, weight := (after l.outer W).weight, row := f} : Layer X) = _
  rw [e]
  rfl

lemma past_avg (l : Tower X) (h : ∀ x z, W.trans x z = ∑ y, B.trans x y * Q.trans y z)
    (S : DMC X T) : (past l B W Q).avg S = deep l B S := by
  change (∑ i : l.U × V, l.weight.pmf i.1 * (W.joint (l.inner i.1).mix).snd.pmf i.2 *
    (refineRow (l.inner i.1) B Q i.2).avg S) = _
  rw [Fintype.sum_prod_type]
  unfold deep
  refine Finset.sum_congr rfl fun i _ => ?_
  change ∑ z, l.weight.pmf i * (W.joint (l.inner i).mix).snd.pmf z *
    (refineRow (l.inner i) B Q z).avg S = _
  simp_rw [mul_assoc,← Finset.mul_sum]
  rw [refined_avg _ _ h]

open Lean in
run_cmd do
  for n in #[``deep, ``deep_eq, ``deep_swap, ``deep_le, ``future, ``future_outer, ``future_avg, ``past, ``past_outer, ``past_avg] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.ClassA
end
