import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Penalty
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Compare
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Refactor
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

def criterion (q : Weight) (k : ℝ) : Prop :=
  2*exp (-rate q)/q.val^2 < k*((F q-q.val^2*log 2)/q.val)

theorem slack (q : Weight) (hq : 0 < q.val) {k : ℝ} (hk : 0 ≤ k)
    (h : criterion q k) :
    0 < k ∧ (1-q.val*k)*(2*exp (-rate q)) < q.val*k*(F q-q.val^2*log 2) := by
  unfold criterion at h
  rw [div_lt_iff₀ (by positivity)] at h
  have he : 0 < 2*exp (-rate q) := by positivity
  refine ⟨lt_of_le_of_ne hk (fun e => ?_),?_⟩
  · rw [← e,zero_mul,zero_mul] at h
    exact h.not_ge he.le
  calc
    _ ≤ 2*exp (-rate q) := mul_le_of_le_one_left he.le
      (sub_le_self _ (mul_nonneg hq.le hk))
    _ < _ := h.trans_eq (by field_simp)

theorem strict_spike (q : Weight) (hq : 0 < q.val) (hhalf : q.val < 1/2)
    {R : GroupPMF G} (hr : R.HasFiniteEntropy) (hz : R.pmf 0 = 0)
    (hc : criterion q (K G)) : rho (spike q R) < 1/(1-q.val*K G) := by
  obtain ⟨hk,he⟩ := slack q hq K_bounds.1 hc
  have hq1 : q.val < 1 := by linarith
  have hu : 0 < 1-q.val*K G :=
    sub_pos.mpr ((mul_le_of_le_one_right hq.le K_bounds.2.le).trans_lt hq1)
  rcases (asym R).property.1.eq_or_lt with hd|hd
  · have hs := symmetric_of_zero hd.symm
    have ha : plus (spike q R) = minus (spike q R) := by
      unfold plus minus
      rw [reflect_spike,hs]
    have hu' : 1 < 1/(1-q.val*K G) :=
      (lt_div_iff₀ hu).mpr (by linarith [mul_pos hq hk])
    unfold rho
    rw [ha]
    by_cases hm : minus (spike q R) = 0
    · rw [hm,div_zero]; linarith
    rwa [div_self hm]
  obtain ⟨B,A,hb,ha,hs,hm⟩ := finite_split hr hd
  have hden := denominator q (asym R) hz hm hb ha
  obtain ⟨C,hf,hs',hc'⟩ := refactor q (asym R) hq1 A hb hs
  have hP := (congrArg (spike q) hm).trans hc'
  have hp := penalty q hq hhalf hr
  rw [hP] at hp
  have hn := numerator (weightMul q (asym R)) hs' hf ha (rate q) hp
  rw [← hP] at hn
  simp only [weightMul] at hn
  apply strict_ratio (P := spike q R) (mix_finite q origin_finite hr) hu
  rw [sub_sub_cancel]
  linarith only [he,compare_gap q (asym R) ha,mul_le_mul_of_nonneg_left hn hu.le,
    mul_le_mul_of_nonneg_left hden (mul_pos hq hk).le]

open Lean in
run_cmd do
  for n in #[``criterion, ``slack, ``strict_spike] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
