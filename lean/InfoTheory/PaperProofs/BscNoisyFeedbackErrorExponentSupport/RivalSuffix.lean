import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.SuffixMixture

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section
variable {K m l : ℕ}

abbrev Rival (K m : ℕ) := Fin K → Word m → Fin K

def guessError (q : ℝ) (g : Rival K m) (i j : Fin K) (y : Word m) :=
  ∑ z, if g i z = j then 0 else wordKernel q y z

def rivalError (p q : ℝ) (x : Fin K → Word m) (g : Rival K m) (i j : Fin K) :=
  ∑ y, midpointKernel p (x i) (x j) y * guessError q g i j y

def suffixLaw (p q : ℝ) (g : Rival K m) (i : Fin K) (y : Word m) (v : Word l) :=
  ∑ z, wordKernel q y z * wordKernel p (fun _ => decide (i < g i z)) v

def splitOutput (p q : ℝ) (x : Fin K → Word m) (g : Rival K m)
    (i : Fin K) (y : Word m) (v : Word l) :=
  wordKernel p (x i) y * suffixLaw p q g i y v

theorem guess_bounds {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) (g : Rival K m) (i j : Fin K)
    (y : Word m) : 0 ≤ guessError q g i j y ∧ guessError q g i j y ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => by split <;> first | exact le_rfl | exact word_nonneg hq _ _
  · refine le_trans (Finset.sum_le_sum ?_) (word_mass q y).le
    intro z _
    split
    · exact word_nonneg hq _ _
    · exact le_rfl

theorem suffix_domination {p q : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (g : Rival K m) (i j : Fin K) (y : Word m) (v : Word l) :
    suffixLaw p q g i y v ≤ wordKernel p (fun _ => decide (i < j)) v +
      guessError q g i j y * wordKernel p (fun _ => !decide (i < j)) v := by
  let W := fun b : Bool => wordKernel p (fun _ => b) v
  have hW (b : Bool) : 0 ≤ W b := word_nonneg hp _ _
  have hw : wordKernel p (fun _ => decide (i < j)) v =
      ∑ z, wordKernel q y z * W (decide (i < j)) := by rw [← Finset.sum_mul,word_mass,one_mul]
  unfold suffixLaw guessError
  rw [hw,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  have hz := word_nonneg hq y z
  change wordKernel q y z * W (decide (i < g i z)) ≤ _ + _ * W (!decide (i < j))
  split
  · rename_i e
    simp [e]
  · cases h : decide (i < g i z) <;> cases h' : decide (i < j) <;>
      simp only [Bool.not_true,Bool.not_false] <;>
      linarith only [mul_nonneg hz (hW true),mul_nonneg hz (hW false)]

theorem split_overlap {p q : ℝ} (hp : 0 < p ∧ p < 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (x : Fin K → Word m) (g : Rival K m) {i j : Fin K} (hij : i < j) (l : ℕ) :
    (∑ y, ∑ v : Word l, sqrt (splitOutput p q x g i y v * splitOutput p q x g j y v)) ≤
      exp (-(wordDistance (x i) (x j) : ℝ)*bscB p) *
        (2*exp (-(l:ℝ)*bscB p) + sqrt (rivalError p q x g i j) +
          sqrt (rivalError p q x g j i)) := by
  have hp' := And.intro hp.1.le hp.2.le
  let w := midpointKernel p (x i) (x j)
  let D := exp (-(wordDistance (x i) (x j) : ℝ)*bscB p)
  let c := 2*exp (-(l:ℝ)*bscB p)
  have hw : ∀ y, 0 ≤ w y := midpoint_nonneg hp' _ _
  have hm : ∑ y, w y = 1 := midpoint_mass _ _ _
  have hD : 0 ≤ D := (exp_pos _).le
  have h (y : Word m) : (∑ v : Word l,
      sqrt (splitOutput p q x g i y v * splitOutput p q x g j y v)) ≤
      D*(w y*(c + sqrt (guessError q g i j y) + sqrt (guessError q g j i y))) := by
    have h₁ := suffix_domination (l:=l) hp' hq g i j y
    have h₂ := suffix_domination (l:=l) hp' hq g j i y
    simp only [decide_eq_true hij,Bool.not_true] at h₁
    simp only [decide_eq_false (not_lt.mpr hij.le),Bool.not_false] at h₂
    have hs := suffix_overlap hp (guess_bounds hq g i j y) (guess_bounds hq g j i y)
      _ _ (fun v => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (word_nonneg hq _ _) (word_nonneg hp' _ _)) h₁ h₂
    rw [← mul_assoc D]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hs (mul_nonneg hD (hw y)))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    unfold splitOutput
    rw [mul_mul_mul_comm,sqrt_mul (mul_nonneg (word_nonneg hp' _ _) (word_nonneg hp' _ _)),
      word_overlap hp]
    rfl
  refine (Finset.sum_le_sum fun y _ => h y).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hD
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hm,one_mul]
  have hw' : midpointKernel p (x j) (x i) = w := by
    funext y
    unfold w midpointKernel
    refine Finset.prod_congr rfl ?_
    intro t _
    by_cases e : x j t = x i t
    · simp [e]
    · simp [e,Ne.symm e]
  unfold rivalError
  rw [hw']
  exact add_le_add (add_le_add le_rfl (root_average w _ hw
    (fun y => (guess_bounds hq g i j y).1) hm))
    (root_average w _ hw (fun y => (guess_bounds hq g j i y).1) hm)

end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``split_overlap
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "split_overlap depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
