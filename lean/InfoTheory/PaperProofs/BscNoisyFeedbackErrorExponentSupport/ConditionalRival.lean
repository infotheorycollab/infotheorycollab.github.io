import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.GlobalRival

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section
variable {m k K : ℕ}

def shellBound (m k : ℕ) (a d lo hi ρ : ℝ) :=
  (((k:ℝ)+2)*shellFactor m d hi)^ρ *
    exp (-(m:ℝ)*(ccExponent a d ρ -
      max lo hi*|log (ccRow a d (1/2) ρ / ccRow a d a ρ)|))

theorem rival_bounds {p q : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (Y : Fin K → Word m) (g : Rival K m) (i j : Fin K) :
    0 ≤ rivalError p q Y g i j ∧ rivalError p q Y g i j ≤ 1 := by
  exact ⟨Finset.sum_nonneg fun w _ => mul_nonneg (midpoint_nonneg hp _ _ _) (guess_bounds hq g i j w).1,
    (Finset.sum_le_sum fun w _ => mul_le_of_le_one_right (midpoint_nonneg hp _ _ _)
      (guess_bounds hq g i j w).2).trans_eq (midpoint_mass _ _ _)⟩

theorem conditional_rival {p q d lo hi ρ : ℝ} (hp : 0 < p ∧ p < 1/2)
    (hq : 0 ≤ q ∧ q < 1/2) (hd : 0 < d ∧ d < 1/2) (hr : 0 < ρ ∧ ρ ≤ 1)
    {G : RivalRule m (k+2)} (hG : GlobalML (idPlus p q) d lo hi G)
    (i : Fin (k+2)) (j : Fin (k+1)) {x y : Word m} (hu : shell d lo hi (mismatch x y)) :
    (∑ X : Fin k → Word m, listMass m k *
      sqrt (rivalError p q (fixPair i j x y X) (G (fixPair i j x y X)) i (i.succAbove j))) ≤
      sqrt (shellBound m k (idPlus p q) d lo hi ρ) := by
  obtain ⟨g,hg,h⟩ := global_to_shell hu hG i j
  let e := fun X : Fin k → Word m =>
    rivalError p q (fixPair i j x y X) (G (fixPair i j x y X)) i (i.succAbove j)
  have he (X) : 0 ≤ e X := (rival_bounds ⟨hp.1.le,by linarith [hp.2]⟩
    ⟨hq.1,by linarith [hq.2]⟩ _ _ _ _).1
  refine (root_average (fun _ => listMass m k) e (fun _ => by unfold listMass; positivity)
    he (uniform_list_mass _ _)).trans (sqrt_le_sqrt ?_)
  refine le_trans (le_of_eq ?_) (shell_identification hp hq hd hr hu hg)
  unfold shellError
  refine Finset.sum_congr rfl fun X _ => congrArg (fun r => listMass m k * r) ?_
  unfold e rivalError guessError
  rw [fixPair_left,fixPair_right]
  refine Finset.sum_congr rfl fun w _ => congrArg (fun r => midpointKernel p x y w * r) ?_
  apply Finset.sum_congr rfl
  intro z _
  have ht : G (fixPair i j x y X) i z = i.succAbove j ↔ g X (matchEcho x z) = none := by
    rw [← h X z]
    change rivalLabel i j (g X (matchEcho x z)) = rivalLabel i j none ↔ _
    exact (label_injective i j).eq_iff
  simp only [ht,shellMiss,mul_ite,mul_zero,mul_one]

end
open Lean Elab Command in
run_cmd do
  for result in #[``rival_bounds,``conditional_rival] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
