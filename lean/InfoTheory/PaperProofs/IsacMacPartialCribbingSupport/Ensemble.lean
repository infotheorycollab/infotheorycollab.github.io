import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.LinkRisk
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.AverageLaws
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Decode Dialogue Bridge
open scoped Classical
variable {A B D E X Y G H O U V J K M N L R Ω : Type} {m t b n : ℕ}
  [Fintype A] [Fintype B] [Fintype O] [Fintype Ω]

namespace Link

/-- The same error majorant works for every fixed tuple of labels,
even if these labels have a distribution depending on the source. -/
def ensemble (C : Channel A B X Y G H O D E)
    (P : ProbDist Ω) (T : Ω → Link A B X Y G H O U V J K L R m)
    (ε : ℝ) :=
  ∃ f : (Fin m → A) → (Fin m → B) → ℝ,
    average (iidDist C.a m) (iidDist C.b m) f ≤ ε ∧
    ∀ w z l r j k a c,
      ∑ i, P.pmf i * (T i).risk C w z l r j k a c ≤ f a c

theorem swap_mean (P : ProbDist Ω) (p : ProbDist A) (q : ProbDist B)
    (f : Ω → A → B → ℝ) :
    ∑ i, P.pmf i * average p q (f i) =
    average p q (fun x y => ∑ i, P.pmf i * f i x y) := by
  rw [average_sum p q univ (fun i x y => P.pmf i * f i x y)]
  simp_rw [average_scale]

theorem select (P : ProbDist Ω) (f : Ω → ℝ) (ε : ℝ)
    (h : ∑ i, P.pmf i * f i ≤ ε) : ∃ i, f i ≤ ε := by
  by_contra! he
  obtain ⟨i,hi⟩ : ∃ i, 0 < P.pmf i := by
    by_contra! hn
    have hz := sum_nonpos (s:=univ) (fun i _ => hn i)
    rw [P.sum_one] at hz
    norm_num at hz
  apply h.not_gt
  calc
    ε = ∑ i, P.pmf i * ε := by rw [← sum_mul,P.sum_one,one_mul]
    _ < _ := sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (he j).le (P.nonneg j))
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left (he i) hi⟩
end Link
open Lean in
run_cmd do
  for n in #[``Link.ensemble, ``Link.swap_mean, ``Link.select] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
