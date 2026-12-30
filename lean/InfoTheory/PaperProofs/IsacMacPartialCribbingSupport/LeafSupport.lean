import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.DialogueMean
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

variable {L : Type} {u : List Bool}
namespace Dialogue

theorem supported_observation {n : ℕ} (p : ProbDist X) (f : X → Fin n) (i : Fin n)
    (h : 0 < (p.map f).pmf i) (x : X) (hx : 0 < (Observe.posterior p f i).pmf x) :
    f x = i ∧ 0 < p.pmf x := by
  have ht := mul_pos h hx
  rw [Observe.mass] at ht
  split at ht
  · exact ⟨by assumption,ht⟩
  · exact (lt_irrefl _ ht).elim

theorem expect_on (c : Dialogue X Y L u) (p : ProbDist X) (q : ProbDist Y)
    (P : L → X → Y → Prop) {F G : ProbDist X → ProbDist Y → L → ℝ}
    (h : ∀ x y, 0 < p.pmf x → 0 < q.pmf y → P (label c x y) x y)
    (b : ∀ (a : ProbDist X) (b : ProbDist Y) l, (∀ x y, 0 < a.pmf x → 0 < b.pmf y → P l x y) → F a b l ≤ G a b l) :
    expect F c p q ≤ expect G c p q := by
  induction c generalizing p q with
  | endAt l => exact b p q l h
  | left f k ih =>
    rw [expect,expect]
    refine sum_le_sum fun i _ => ?_
    rcases ((p.map f).nonneg i).eq_or_lt with hi|hi
    · rw [← hi,zero_mul,zero_mul]
    refine mul_le_mul_of_nonneg_left (ih i _ _ ?_) hi.le
    intro x y hx hy
    obtain ⟨he,hp⟩ := supported_observation p f i hi x hx
    simpa only [label,he] using h x y hp hy
  | right f k ih =>
    rw [expect,expect]
    refine sum_le_sum fun i _ => ?_
    rcases ((q.map f).nonneg i).eq_or_lt with hi|hi
    · rw [← hi,zero_mul,zero_mul]
    refine mul_le_mul_of_nonneg_left (ih i _ _ ?_) hi.le
    intro x y hx hy
    obtain ⟨he,hp⟩ := supported_observation q f i hi y hy
    simpa only [label,he] using h x y hx hp
end Dialogue
open Lean in
run_cmd do
  for n in #[``Dialogue.supported_observation, ``Dialogue.expect_on] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
