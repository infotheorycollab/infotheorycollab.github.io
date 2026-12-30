import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Prepend
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set Finset
namespace Trace
variable {n t : ℕ} {z : Fin n → Point} (w : ProbDist (Fin n)) (R : ∀ i, Trace t (z i))
    {p q : Fin n → ℝ}

theorem first_mean (h : ∀ i, (R i).fromPair (p i) (q i)) :
    ∑ l, (combine w R).w.pmf l * (combine w R).p 0 l = ∑ i, w.pmf i * p i := by
  change ∑ l, (compound w R).pmf l * (R l.1).p 0 l.2 = _
  rw [average]
  apply sum_congr rfl
  intro i _
  simp only [show (R i).p 0 = fun _ => p i from funext fun l => (h i l).1,
    ← sum_mul]
  rw [(R i).w.sum_one,one_mul]

theorem second_mean (h : ∀ i, (R i).fromPair (p i) (q i)) :
    ∑ l, (combine w R).w.pmf l * (combine w R).q 0 l = ∑ i, w.pmf i * q i := by
  change ∑ l, (compound w R).pmf l * (R l.1).q 0 l.2 = _
  rw [average]
  apply sum_congr rfl
  intro i _
  simp only [show (R i).q 0 = fun _ => q i from funext fun l => (h i l).2,
    ← sum_mul]
  rw [(R i).w.sum_one,one_mul]

theorem combine_step (h : ∀ i, (R i).fromPair (p i) (q i)) {a b : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hp : ∑ i, w.pmf i * p i = a) (hq : ∑ i, w.pmf i * q i = b)
    (ho : ∀ i, p i = a ∨ q i = b) :
    ∃ T : Trace (t+1) (mix w z), T.fromPair a b := by
  have H : ∀ l, (combine w R).p 0 l = a ∨ (combine w R).q 0 l = b := by
    rintro ⟨i,l⟩
    change (R i).p 0 l = a ∨ (R i).q 0 l = b
    rw [(h i l).1,(h i l).2]
    exact ho i
  exact ⟨(combine w R).extend ha hb ((first_mean w R h).trans hp)
    ((second_mean w R h).trans hq) H,fun _ => ⟨rfl,rfl⟩⟩

end Trace
open Lean in
run_cmd do
  for n in #[``Trace.first_mean, ``Trace.second_mean, ``Trace.combine_step] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
