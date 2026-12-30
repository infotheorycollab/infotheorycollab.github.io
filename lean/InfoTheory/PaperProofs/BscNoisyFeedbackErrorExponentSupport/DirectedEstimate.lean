import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ConditionalRival
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.PairEstimate

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section
variable {m k K : ℕ}
open scoped Classical

def prefixAffinity (p : ℝ) (x y : Word m) := exp (-(wordDistance x y:ℝ)*bscB p)

def directedCost (p q : ℝ) (G : RivalRule m K) (i j : Fin K) (Y : Fin K → Word m) :=
  prefixAffinity p (Y i) (Y j) * sqrt (rivalError p q Y (G Y) i j)

def distanceWeight (p : ℝ) (u : Word m) := exp (-wordWeight u*bscB p)

def directedEnvelope (p d lo hi V : ℝ) (u : Word m) :=
  distanceWeight p u * (if shell d lo hi u then sqrt V else 1)

theorem prefix_comm (p : ℝ) (x y : Word m) : prefixAffinity p x y = prefixAffinity p y x := by
  have hd : wordDistance x y = wordDistance y x := by
    refine Finset.sum_congr rfl ?_
    intro t _
    cases x t <;> cases y t <;> decide
  rw [prefixAffinity,prefixAffinity,hd]

theorem directed_estimate {p q d lo hi ρ : ℝ} (hp : 0 < p ∧ p < 1/2)
    (hq : 0 ≤ q ∧ q < 1/2) (hd : 0 < d ∧ d < 1/2) (hr : 0 < ρ ∧ ρ ≤ 1)
    {G : RivalRule m (k+2)} (hG : GlobalML (idPlus p q) d lo hi G)
    {i j : Fin (k+2)} (hne : i ≠ j) :
    iidMean (directedCost p q G i j) ≤
      wordMean (m:=m) (directedEnvelope p d lo hi (shellBound m k (idPlus p q) d lo hi ρ)) := by
  obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq hne.symm
  apply pair_estimate i t
  intro x y
  simp only [directedCost,fixPair_left,fixPair_right,directedEnvelope,distanceWeight,
    mismatch_weight,prefixAffinity]
  rw [iid_mul]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  split
  · exact conditional_rival hp hq hd hr hG i t ‹_›
  · refine le_trans (iid_mono (g:=fun _ => 1) ?_) (iid_const _).le
    intro X
    have h := (rival_bounds ⟨hp.1.le,by linarith [hp.2]⟩ ⟨hq.1,by linarith [hq.2]⟩
      (fixPair i t x y X) (G (fixPair i t x y X)) i (i.succAbove t)).2
    exact sqrt_le_iff.mpr ⟨zero_le_one,by simpa using h⟩

theorem prefix_estimate (p : ℝ) {i j : Fin (k+2)} (hne : i ≠ j) :
    iidMean (fun Y : Fin (k+2) → Word m => prefixAffinity p (Y i) (Y j)) ≤
      wordMean (m:=m) (distanceWeight p) := by
  obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq hne.symm
  apply pair_estimate i t
  intro x y
  simp only [fixPair_left,fixPair_right,iid_const,distanceWeight,mismatch_weight,prefixAffinity,le_refl]

end
open Lean Elab Command in
run_cmd do
  for result in #[``prefix_comm,``directed_estimate,``prefix_estimate] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
