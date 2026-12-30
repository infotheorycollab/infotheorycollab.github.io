import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Protocol
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
open scoped Classical
variable {A B X Y D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]

theorem project_mean (p : ProbDist X) (f : X → A) (g : A → ℝ) :
    ∑ a, (p.map f).pmf a * g a = ∑ x, p.pmf x * g (f x) := by
  simp only [ProbDist.map,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

def Split.project {p : ProbDist X} (s : Split p) (f : X → A) : Split (p.map f) where
  n := s.n
  w := s.w
  row i := (s.row i).map f
  mean a := by
    simp only [ProbDist.map,mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    split
    · exact s.mean x
    simp

theorem decoder_projection [Fintype D] [Nonempty D] (p : ProbDist X) (q : ProbDist Y)
    (f : X → A) (g : Y → B) (d : A → B → D → ℝ) (r : X → D) :
    ∃ v : A → D, risk (p.map f) (q.map g) d v ≤
      risk p q (fun x y => d (f x) (g y)) r := by
  let c (a : A) (z : D) := ∑ y, q.pmf y * d a (g y) z
  choose v _ hv using fun a => exists_min_image univ (c a) univ_nonempty
  refine ⟨v,?_⟩
  have h : risk (p.map f) (q.map g) d v =
      ∑ a, (p.map f).pmf a * c a (v a) := by
    refine sum_congr rfl fun a _ => ?_
    simp only [mul_assoc,← mul_sum]
    rw [project_mean q g (fun b => d a b (v a))]
  rw [h,project_mean p f (fun a => c a (v a))]
  refine sum_le_sum fun x _ => ?_
  simpa only [c,mul_sum,← mul_assoc] using
    mul_le_mul_of_nonneg_left (hv (f x) (r x) (mem_univ _)) (p.nonneg x)

open Lean in
run_cmd do
  for n in #[``project_mean, ``Split.project, ``decoder_projection] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
