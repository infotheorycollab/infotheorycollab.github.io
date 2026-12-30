import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HiddenPairTest

/-! Bounding all one-reveal predictors at once, including histories
whose probability vanishes. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset
noncomputable section

def OnePrediction {n : ℕ} (P : ProbDist (Words (n+1))) (i : ℕ) (A : ℝ) : Prop :=
  ∀ b : Bool, |av P (fun w => if bitAt i w = b then spin (bitAt n w) else 0)| ≤
    A*av P (fun w => if bitAt i w = b then 1 else 0)

lemma OnePrediction.corr {n i : ℕ} {P : ProbDist (Words (n+1))} {A : ℝ}
    (h : OnePrediction P i A) :
    |av P (fun w => spin (bitAt i w)*spin (bitAt n w))| ≤ A := by
  let g := fun b (w : Words (n+1)) => if bitAt i w = b then spin (bitAt n w) else (0:ℝ)
  let f := fun b (w : Words (n+1)) => if bitAt i w = b then (1:ℝ) else 0
  have he (w : Words (n+1)) : spin (bitAt i w)*spin (bitAt n w) =
      g false w - g true w := by cases hh : bitAt i w <;> cases ht : bitAt n w <;> simp [spin,g,hh,ht]
  have ht (w : Words (n+1)) : f false w+f true w = 1 := by
    cases hh : bitAt i w <;> simp [hh,f]
  simp only [he,av_sub]
  apply (abs_sub _ _).trans
  apply (add_le_add (h false) (h true)).trans
  change A*av P (f false)+A*av P (f true) ≤ A
  rw [← mul_add,← av_add]
  simp only [ht,av_const,mul_one,le_refl]

variable {X : Type} [Fintype X] {H : HiddenBinary X}

lemma split_abs (x y : ℝ) : |x| ≤ |x-y|+|y| := by
  simpa using abs_sub_le x y 0

lemma fair_pair_slice {c : ℝ} (hc : |c| ≤ 1) (b : Bool) :
    av (fairPair c hc) (fun z => if z.1 = b then 1 else 0) = 1/2 ∧
    av (fairPair c hc) (fun z => if z.1 = b then spin z.2 else 0) = spin b*c/2 := by
  cases b <;> simp [av,fairPair,Fintype.sum_prod_type,spin] <;> constructor <;> ring

lemma prediction_rescale {p m c e : ℝ} (hc : |c| ≤ 1) (he : e ≤ 1/8) (hn : 0 ≤ e)
    (hp : 1/2-2*e ≤ p) (hm : |m| ≤ |c|/2+2*e) :
    |m| ≤ (|c|+16*e)*p := by
  have hp' : 1/4 ≤ p := by linarith
  linarith only [hm,mul_le_mul_of_nonneg_left hp (abs_nonneg c),
      mul_le_mul_of_nonneg_left hc hn,mul_le_mul_of_nonneg_left hp' hn]

lemma HiddenBinary.near_reveal (i k : ℕ) (x : X) {c e : ℝ} (hc : |c| ≤ 1)
    (he : e ≤ 1/8) (hn : 0 ≤ e)
    (h : tvDistance (H.evolve i x) H.stat + tvDistance (lagPair H.source k) (fairPair c hc) ≤ e) :
    OnePrediction (H.future (i+k+1) x) i (|c|+16*e) := by
  intro b
  have ht (f : Bool → Bool → ℝ) (hf : ∀ a u, |f a u| ≤ 1) :
      |av (H.future (i+k+1) x) (fun w => f (bitAt i w) (bitAt (i+k) w)) -
        av (fairPair c hc) (fun z => f z.1 z.2)| ≤ 2*e := by
    refine (abs_sub_le _ (av (lagPair H.source k) (fun z => f z.1 z.2)) _).trans ?_
    apply (add_le_add (H.pair_test_close i k x f hf)
      (tv_test_abs (P := lagPair H.source k) (Q := fairPair c hc) (f := fun z => f z.1 z.2) (fun z => hf z.1 z.2))).trans
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have hm := ht (fun a u => if a = b then spin u else 0)
    (fun a u => by cases u <;> split <;> norm_num [spin])
  have hp := ht (fun a _ => if a = b then 1 else 0)
    (fun a u => by split <;> norm_num)
  rw [(fair_pair_slice hc b).2] at hm
  rw [(fair_pair_slice hc b).1] at hp
  refine prediction_rescale hc he hn (by linarith [(abs_le.mp hp).1]) ?_
  apply (split_abs _ (spin b*c/2)).trans
  rw [abs_div,abs_mul,show |spin b| = 1 by cases b <;> norm_num [spin],one_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hm]

lemma HiddenBinary.far_reveal (i k : ℕ) (x : X) {A : ℝ}
    (h : ∀ y, |H.source.bias| + 2*tvDistance (H.evolve k y) H.stat ≤ A) :
    OnePrediction (H.future (i+k+1) x) i A := by
  intro b
  rw [H.pair_test i k x (fun a u => if a = b then spin u else 0),
    H.pair_test i k x (fun a _ => if a = b then 1 else 0)]
  unfold HiddenBinary.act
  rw [← av_scale]
  apply av_abs_bound
  intro y
  by_cases hy : H.emit y = b
  · simp only [hy,↓reduceIte,av_const,mul_one]
    have he := H.mean_close k y
    rw [H.at_lag,HiddenBinary.act] at he
    exact (split_abs _ H.source.bias).trans
      (by linarith only [h y,he])
  simp [hy,av_const]

end
run_cmd do
  for result in #[``OnePrediction.corr, ``split_abs, ``fair_pair_slice, ``prediction_rescale,
      ``HiddenBinary.near_reveal, ``HiddenBinary.far_reveal] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
