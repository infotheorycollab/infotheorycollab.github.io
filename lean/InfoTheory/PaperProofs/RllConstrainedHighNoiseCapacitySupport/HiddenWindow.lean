import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.FirstOrderStationary

/-! Deterministic binary observations of a finite-state Markov chain. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]

def mixLaw (P : ProbDist X) (Q : X → ProbDist Y) : ProbDist Y where
  pmf y := av P fun x => (Q x).pmf y
  nonneg y := sum_nonneg fun x _ => mul_nonneg (P.nonneg x) ((Q x).nonneg y)
  sum_one := by
    unfold av
    rw [sum_comm]
    simp only [← mul_sum,ProbDist.sum_one,mul_one]

lemma av_mixLaw (P : ProbDist X) (Q : X → ProbDist Y) (f : Y → ℝ) :
    av (mixLaw P Q) f = av P fun x => av (Q x) f := by
  unfold av mixLaw
  simp only [av,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

structure HiddenBinary (X : Type) [Fintype X] where
  step : X → ProbDist X
  emit : X → Bool
  stat : ProbDist X
  fixed : ∀ f : X → ℝ, av stat (fun x => av (step x) f) = av stat f

variable (H : HiddenBinary X)

def HiddenBinary.future : (n : ℕ) → X → ProbDist (Words n)
  | 0, _ => ProbDist.uniform
  | n+1, x => (mixLaw (H.step x) (HiddenBinary.future n)).map (fun w => Fin.cons (H.emit x) w)

lemma HiddenBinary.cons (n : ℕ) (x : X) (f : Words (n+1) → ℝ) :
    av (H.future (n+1) x) f =
      av (H.step x) fun y => av (H.future n y) fun w => f (Fin.cons (H.emit x) w) := by
  rw [HiddenBinary.future,← av_mixLaw]
  unfold av
  rw [← sum_pmf_mul_comp]

lemma HiddenBinary.future_front (n : ℕ) (x : X) :
    (H.future (n+1) x).map (front n) = H.future n x := by
  induction n generalizing x with
  | zero => exact unique_empty _ _
  | succ n ih =>
    apply av_ext
    intro f
    rw [show av ((H.future (n+2) x).map (front (n+1))) f =
      av (H.future (n+2) x) (f ∘ front (n+1)) from (sum_pmf_mul_comp _ _ _).symm,
      H.cons,H.cons]
    congr 1
    funext y
    rw [← ih y]
    unfold av
    rw [← sum_pmf_mul_comp]
    apply sum_congr rfl
    intro w _
    have he : front (n+1) (Fin.cons (H.emit x) w) =
        Fin.cons (H.emit x) (front n w) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [front]
      change (Fin.cons (H.emit x) w : Words (n+2)) j.castSucc.succ = _
      simp [front]
    exact congrArg (fun z => (H.future (n+1) y).pmf w * f z) he

def HiddenBinary.law (n : ℕ) := mixLaw H.stat (H.future n)

lemma HiddenBinary.init_law (n : ℕ) :
    (H.law (n+1)).map (front n) = H.law n := by
  apply av_ext
  intro f
  rw [show av ((H.law (n+1)).map (front n)) f =
    av (H.law (n+1)) (f ∘ front n) from (sum_pmf_mul_comp _ _ _).symm]
  unfold HiddenBinary.law
  rw [av_mixLaw,av_mixLaw]
  congr 1
  funext x
  rw [← H.future_front n x]
  unfold av
  rw [← sum_pmf_mul_comp]
  rfl

lemma HiddenBinary.tail_law (n : ℕ) :
    (H.law (n+1)).map (back n) = H.law n := by
  apply av_ext
  intro f
  rw [show av ((H.law (n+1)).map (back n)) f =
    av (H.law (n+1)) (f ∘ back n) from (sum_pmf_mul_comp _ _ _).symm]
  unfold HiddenBinary.law
  rw [av_mixLaw,av_mixLaw]
  have he (x : X) (w : Words n) : back n (Fin.cons (H.emit x) w) = w := by
    funext i
    simp [back]
  simp only [H.cons,Function.comp_apply,he]
  exact H.fixed (fun y => av (H.future n y) f)

def HiddenBinary.source : StationaryInput where
  law := H.law
  window := stationary_sections H.law H.init_law H.tail_law

lemma HiddenBinary.bias : H.source.bias = av H.stat (fun x => spin (H.emit x)) := by
  unfold StationaryInput.bias
  rw [← av_sign]
  change av (mixLaw H.stat (H.future 1)) _ = _
  rw [av_mixLaw]
  have he (b : Bool) (w : Words 0) : bitAt 0 (Fin.cons b w : Words 1) = b := by rfl
  simp only [H.cons,he,av_const]

end
run_cmd do
  for result in #[``av_mixLaw, ``HiddenBinary.cons, ``HiddenBinary.future_front, ``HiddenBinary.init_law,
      ``HiddenBinary.tail_law, ``HiddenBinary.bias] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
