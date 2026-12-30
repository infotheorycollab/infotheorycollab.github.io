import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Trace
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset

theorem total_mix {n : ℕ} (w : ProbDist (Fin n)) (z : Fin n → Point) :
    total (mix w z) = ∑ i, w.pmf i * total (z i) := by
  simp [mix,total,Prod.fst_sum,Prod.snd_sum,mul_add,sum_add_distrib]

theorem distortion_mix {n : ℕ} (w : ProbDist (Fin n)) (z : Fin n → Point) :
    distortion (mix w z) = ∑ i, w.pmf i * distortion (z i) := by
  simp [mix,distortion,Prod.fst_sum,Prod.snd_sum,mul_add,sum_add_distrib]

namespace Trace
variable {n t : ℕ} {z : Fin n → Point} (w : ProbDist (Fin n)) (R : ∀ i, Trace t (z i))

def compound : ProbDist (Σ i, (R i).L) where
  pmf l := w.pmf l.1 * (R l.1).w.pmf l.2
  nonneg l := mul_nonneg (w.nonneg _) ((R l.1).w.nonneg _)
  sum_one := by
    rw [Fintype.sum_sigma]
    simp only [← mul_sum]
    refine Eq.trans (sum_congr rfl ?_) w.sum_one
    intro i _
    exact (congrArg (fun x => w.pmf i*x) (R i).w.sum_one).trans (mul_one _)

theorem average (f : (Σ i, (R i).L) → ℝ) :
    ∑ l, (compound w R).pmf l * f l =
      ∑ i, w.pmf i * ∑ l, (R i).w.pmf l * f ⟨i,l⟩ := by
  simp only [Fintype.sum_sigma,compound,mul_sum,mul_assoc]

def combine : Trace t (mix w z) where
  L := Σ i, (R i).L
  w := compound w R
  p k l := (R l.1).p k l.2
  q k l := (R l.1).q k l.2
  rp k l := (R l.1).rp _ _
  rq k l := (R l.1).rq _ _
  one k hk l := (R l.1).one k hk l.2
  bp := by
    intro k hk f
    rw [average]
    exact sum_eq_zero (fun i _ => by rw [(R i).bp k hk f,mul_zero])
  bq := by
    intro k hk f
    rw [average]
    exact sum_eq_zero (fun i _ => by rw [(R i).bq k hk f,mul_zero])
  rate := by
    rw [average,total_mix]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (R i).rate (w.nonneg i)
  loss := by
    rw [average,distortion_mix]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (R i).loss (w.nonneg i)

end Trace
open Lean in
run_cmd do
  for n in #[``total_mix, ``distortion_mix, ``Trace.average] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
