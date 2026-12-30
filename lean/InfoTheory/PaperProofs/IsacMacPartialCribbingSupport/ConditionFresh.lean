import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Refresh
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

namespace Record
open Bridge
variable {n : ℕ} {M : Type} [Fintype M] (i : Fin n)

theorem fresh_posterior {p : ProbDist (Record M A n)} {a : ProbDist A} (h : Fresh i p a)
    {k : ℕ} (f : Record M A n → Fin k) (hf : ∀ x t, f (put i x t) = f x) (j : Fin k) :
    Fresh i (Observe.posterior p f j) a := by
  intro F hF
  by_cases he : (p.map f).pmf j = 0
  · simpa only [Observe.posterior,he,ite_true] using h F hF
  have hu := h (fun x b => if f x = j then F x b else 0)
    (fun x t b => by rw [hf,hF])
  apply mul_left_cancel₀ he
  rw [mul_sum,mul_sum]
  simp_rw [← mul_assoc,Observe.mass]
  refine Eq.trans (sum_congr rfl fun x _ => ?_) (hu.trans (sum_congr rfl fun x _ => ?_))
  · split <;> simp
  · by_cases e : f x = j <;> simp [e]

theorem symbol_input {p : ProbDist (Record M A n)} {a : ProbDist A} (h : Fresh i p a)
    (f : Record M A n → X) (hf : ∀ x t, f (put i x t) = f x) (F : X → A → ℝ) :
    ∑ x, p.pmf x * F (f x) (x.1 i) =
      ∑ y, (p.map f).pmf y * ∑ t, a.pmf t * F y t := by
  rw [project_mean]
  exact h (fun x b => F (f x) b) fun x t b => by rw [hf]
end Record
open Lean in
run_cmd do
  for n in #[``Record.fresh_posterior, ``Record.symbol_input] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
