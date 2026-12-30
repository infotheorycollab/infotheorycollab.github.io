import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.FairRate
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Set
namespace Xor

open Finset
def cap (D : ℝ) := min (1/2) (2*D)
def fano (D : ℝ) := binary (cap D)

theorem cap_range {D : ℝ} (h : 0 ≤ D) : cap D ∈ Icc (0:ℝ) 2⁻¹ :=
  ⟨le_min (by norm_num) (by positivity), (min_le_left _ _).trans (by norm_num)⟩

theorem binary_mono {r s : ℝ} (hl : 0 ≤ r) (h : r ≤ s) (hu : s ≤ 2⁻¹) :
    binary r ≤ binary s :=
  div_le_div_of_nonneg_right (binEntropy_strictMonoOn.monotoneOn
    ⟨hl,h.trans hu⟩ ⟨hl.trans h,hu⟩ h) (log_nonneg (by norm_num))

def bayes (p : ProbDist Bool) := min (prob p) (1-prob p)

theorem bayes_range (p : ProbDist Bool) : bayes p ∈ Icc (0:ℝ) 2⁻¹ := by
  have h := prob_range p
  refine ⟨le_min h.1 (sub_nonneg.mpr h.2),?_⟩
  unfold bayes
  rcases le_total (prob p) (1-prob p) with he|he
  · exact (min_le_left _ _).trans (by linarith)
  exact (min_le_right _ _).trans (by linarith)

theorem bayes_bit (p : ProbDist Bool) : shannonEntropy p = binary (bayes p) := by
  rw [entropy_bit]
  unfold bayes binary
  rw [min_def]
  split <;> simp

theorem bayes_loss (p : ProbDist Bool) (g : Bool → Bool × Bool) :
    bayes p ≤ 2 * risk fair p andLoss g := by
  have h : (1/2:ℝ)*bayes p ≤ risk fair p andLoss g := risk_bit fair p g
  linarith

theorem fano_bound {I : Type} [Fintype I] (w : ProbDist I) (p : I → ProbDist Bool)
    (g : I → Bool → Bool × Bool) {r D : ℝ}
    (hr : r ≤ ∑ i, w.pmf i * shannonEntropy (p i))
    (hd : (∑ i, w.pmf i * risk fair (p i) andLoss (g i)) ≤ D) : r ≤ fano D := by
  let b := fun i => bayes (p i)
  have hl := sum_nonneg (s:=univ) (fun i _ => mul_nonneg (w.nonneg i) (bayes_range (p i)).1)
  have hu : ∑ i, w.pmf i * b i ≤ 2⁻¹ := by
    apply (sum_le_sum (s:=univ) fun i _ =>
      mul_le_mul_of_nonneg_left (bayes_range (p i)).2 (w.nonneg i)).trans
    rw [← sum_mul,w.sum_one,one_mul]
  have hd' : ∑ i, w.pmf i * b i ≤ 2*D := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (bayes_loss _ _) (w.nonneg i)
  have hj := strictConcave_binEntropy.concaveOn.le_map_sum
    (fun i _ => w.nonneg i) w.sum_one (fun i _ =>
      show b i ∈ Icc (0:ℝ) 1 from ⟨(bayes_range _).1,(bayes_range _).2.trans (by norm_num)⟩)
  apply hr.trans
  apply le_trans _ (binary_mono hl (show ∑ i, w.pmf i * b i ≤ cap D from
    le_min (hu.trans (by norm_num)) hd') ((min_le_left _ _).trans (by norm_num)))
  simp only [bayes_bit,binary,← mul_div_assoc,← sum_div]
  exact div_le_div_of_nonneg_right hj (log_nonneg (by norm_num))
end Xor
open Lean in
run_cmd do
  for n in #[``Xor.cap, ``Xor.fano, ``Xor.cap_range, ``Xor.binary_mono, ``Xor.bayes, ``Xor.bayes_range, ``Xor.bayes_bit, ``Xor.bayes_loss, ``Xor.fano_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
