import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RivalSuffix

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport Real
noncomputable section
variable {K m l : ℕ}

def oneBitEncoder (l : ℕ) (x : Fin K → Word m) (g : Rival K m) : FeedbackEncoder K (m+l) :=
  fun t i z => if ht : t.val < m then x i ⟨t.val,ht⟩
    else decide (i < g i (fun a => z ⟨a.val,lt_of_lt_of_le a.isLt (le_of_not_gt ht)⟩))

theorem append_sum (f : Word (m+l) → ℝ) :
    ∑ y, f y = ∑ a : Word m, ∑ b : Word l, f (Fin.append a b) := by
  rw [← Equiv.sum_comp (Fin.appendEquiv m l),Fintype.sum_prod_type]
  rfl

theorem oneBit_initial (x : Fin K → Word m) (g : Rival K m) (i : Fin K)
    (z : Word m) (w : Word l) (t : Fin m) :
    oneBitEncoder l x g (t.castAdd l) i (prefixOf (Fin.append z w) (t.castAdd l)) = x i t := by
  simp [oneBitEncoder,t.isLt]

theorem oneBit_final (x : Fin K → Word m) (g : Rival K m) (i : Fin K)
    (z : Word m) (w : Word l) (t : Fin l) :
    oneBitEncoder l x g (t.natAdd m) i (prefixOf (Fin.append z w) (t.natAdd m)) =
      decide (i < g i z) := by
  unfold oneBitEncoder
  rw [dite_eq_right (by simp)]
  congr 2
  apply congrArg (g i)
  funext a
  exact Fin.append_left z w a

theorem oneBit_output (p q : ℝ) (x : Fin K → Word m) (g : Rival K m) (i : Fin K)
    (y : Word m) (v : Word l) :
    noisyOutputProb p q (oneBitEncoder l x g) i (Fin.append y v) = splitOutput p q x g i y v := by
  unfold noisyOutputProb splitOutput suffixLaw
  rw [append_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro z _
  simp only [Fin.prod_univ_add,oneBit_initial,oneBit_final,Fin.append_left,Fin.append_right,
    Finset.prod_mul_distrib]
  simp only [← Finset.mul_sum,echo_kernel_sum,mul_one]
  unfold wordKernel
  ring

/-- Lemma 1 for the full causal channel. The estimate even permits self-guesses. -/
theorem oneBit_overlap {p q : ℝ} (hp : 0 < p ∧ p < 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (x : Fin K → Word m) (g : Rival K m) {i j : Fin K} (hij : i < j) (l : ℕ) :
    (∑ y, sqrt (noisyOutputProb p q (oneBitEncoder l x g) i y *
      noisyOutputProb p q (oneBitEncoder l x g) j y)) ≤
      exp (-(wordDistance (x i) (x j) : ℝ)*bscB p) *
        (2*exp (-(l:ℝ)*bscB p) + sqrt (rivalError p q x g i j) +
          sqrt (rivalError p q x g j i)) := by
  rw [append_sum]
  simp_rw [oneBit_output]
  exact split_overlap hp hq x g hij l

end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``oneBit_overlap
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "oneBit_overlap depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
