import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FrameCondition
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory Real
noncomputable section

variable {α : Type} [Fintype α] {n h : ℕ} [NeZero h] {q ρ : ℝ}
open Observation (effective effective_pos bitInfo)

abbrev FrameState (h n : ℕ) := Fin h × Word n

def framePrior (hq : q ∈ Interior) (h n : ℕ) [NeZero h] : ProbDist (FrameState h n) :=
  ProbDist.uniform.prod (masks hq n)

def frameLabel (z : FrameState h n) := disp z.1 (count z.2)

def frameInput (j : ℕ) (x : Word n) (z : FrameState h n) : Word (h*j-h) :=
  if he : frameLabel z = j then he ▸ frameWord z.1 (extract z.2 x) else fun _ => false

theorem frameInput_at (x : Word n) (z : FrameState h n) :
    frameInput (frameLabel z) x z = frameWord z.1 (extract z.2 x) := by
  rw [frameInput,dif_pos rfl]

def bridgeGuess (hr : ρ ∈ Interior) (hq : q ∈ Interior) (f : α → Word n) (j : ℕ) :
    Guess α (h*j-h) where
  law x := effective hr (fiberLaw (framePrior hq h n) frameLabel j) (frameInput j (f x))
  pos x := effective_pos hr _ _

theorem avgPenalty_info (hr : ρ ∈ Interior) (hq : q ∈ Interior) (P : ProbDist α)
    (f : α → Word n) :
    avgPenalty hr hq P (bridgeGuess (h:=h) hr hq f) f =
      ∑ i, P.pmf i * ∑ z, (framePrior hq h n).pmf z *
        bitInfo hr (fiberLaw (framePrior hq h n) frameLabel (frameLabel z))
          (frameInput (frameLabel z) (f i)) := by
  classical
  let L := framePrior hq h n
  let F (i : α) (j : ℕ) (z : FrameState h n) :=
    cost (row hr (frameInput j (f i) z)) ((bridgeGuess (h:=h) hr hq f j).law i)
  have he (i : α) : (∑ z, L.pmf z *
      bitInfo hr (fiberLaw L frameLabel (frameLabel z)) (frameInput (frameLabel z) (f i))) =
      ∑ z, L.pmf z * F i (frameLabel z) z :=
    fiber_average L frameLabel (F i)
  change avgPenalty hr hq P (bridgeGuess (h:=h) hr hq f) f =
    ∑ i, P.pmf i * ∑ z, L.pmf z *
      bitInfo hr (fiberLaw L frameLabel (frameLabel z)) (frameInput (frameLabel z) (f i))
  simp_rw [he]
  unfold avgPenalty penaltyAt
  simp_rw [Finset.sum_div, Finset.mul_sum, Finset.sum_div]
  have swap (r : Fin h) :
      (∑ u : Word n, ∑ i, ((masks hq n).pmf u *
        (P.pmf i * cost (row hr (frameWord r (retained u f i)))
          ((bridgeGuess (h:=h) hr hq f (disp r (count u))).law i)))/h) =
      ∑ i, ∑ u : Word n, ((masks hq n).pmf u *
        (P.pmf i * cost (row hr (frameWord r (retained u f i)))
          ((bridgeGuess (h:=h) hr hq f (disp r (count u))).law i)))/h :=
    Finset.sum_comm
  simp_rw [swap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro u _
  change _ = P.pmf i * (((ProbDist.uniform : ProbDist (Fin h)).pmf r *
    (masks hq n).pmf u) * F i (frameLabel (r,u)) (r,u))
  simp only [F,frameInput_at,retained,ProbDist.uniform,Fintype.card_fin]
  simp only [frameLabel]
  rw [div_eq_mul_inv,one_div]
  ac_rfl

end

run_cmd do
  for result in #[``frameInput_at, ``avgPenalty_info] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
