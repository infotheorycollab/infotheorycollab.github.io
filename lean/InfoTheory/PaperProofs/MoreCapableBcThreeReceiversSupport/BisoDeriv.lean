import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.BisoLaw

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.Biso
open Real Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

def slopeD (d q : ℝ) := d * ((log (1-out d q) - log (out d q)) / log 2)
def Law.fp (L : Law) (q : ℝ) := ∑ i, L.w.pmf i * slopeD (L.D i) q
def bias (q : ℝ) := (1-2*q)^2
def curv (d q : ℝ) := d^2 / (1-d^2*bias q)
def Law.K (L : Law) (q : ℝ) := ∑ i, L.w.pmf i * curv (L.D i) q
def c0 := 4 / log 2
lemma c0_pos : 0 < c0 := div_pos (by norm_num) (Real.log_pos one_lt_two)

variable {d q : ℝ} {L : Law}
lemma bias_lt (hd : d ∈ Icc (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) : d^2*bias q < 1 := by
  have h : bias q < 1 := by unfold bias; nlinarith [hq.1,hq.2]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hd.1,hd.2])) h

lemma dout (d q : ℝ) : HasDerivAt (out d) d q := by
  unfold out
  convert (((((hasDerivAt_id' q).const_mul 2).const_sub 1).const_mul d).const_sub 1).div_const 2 using 1
  ring

lemma dh {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt binaryEntropy ((log (1-x) - log x) / log 2) x := by
  have h := (Real.differentiableAt_binEntropy hx.1.ne' hx.2.ne).hasDerivAt
  rw [Real.deriv_binEntropy] at h
  refine (h.div_const (log 2)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
  exact binaryEntropy_eq_binEntropy ht.1.le ht.2.le

lemma dSlope (hd : d ∈ Icc (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (slopeD d) (-c0 * curv d q) q := by
  have hx := out_open hd hq
  have hp := sub_pos.mpr hx.2
  have h := ((((dout d q).const_sub 1).log hp.ne').sub ((dout d q).log hx.1.ne')).div_const (log 2)
  unfold slopeD
  convert h.const_mul d using 1
  unfold curv c0
  rw [show 1 - d ^ 2 * bias q = 4 * (1 - out d q) * out d q by unfold out bias; ring]
  have hz := hx.1
  have ht := Real.log_pos one_lt_two
  field_simp
  ring

lemma Law.df (L : Law) (hq : q ∈ Ioo (0:ℝ) 1) : HasDerivAt L.f (L.fp q) q := by
  unfold Law.f Law.fp
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.const_mul
  unfold slopeD
  rw [mul_comm]
  exact ((dh (out_open (L.mem i) hq)).comp q (dout _ _)).sub_const _

lemma Law.df' (L : Law) (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt L.fp (-c0 * L.K q) q := by
  unfold Law.fp Law.K
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  rw [mul_left_comm]
  exact (dSlope (L.mem i) hq).const_mul _

lemma Law.fp_half (L : Law) : L.fp (1/2) = 0 := by
  have hh : ∀ d, out d (1/2) = 1/2 := by intro d; unfold out; ring
  simp only [Law.fp,slopeD,hh,show (1:ℝ)-1/2=1/2 by norm_num,sub_self,zero_div,mul_zero,Finset.sum_const_zero]

lemma Law.fp_pos (h : L.live) (hq : q ∈ Ioo (0:ℝ) (1/2)) : 0 < L.fp q := by
  have p : ∀ i, 0 < L.D i → 0 < slopeD (L.D i) q := by
    intro i hi
    have hx := out_open (L.mem i) (show q ∈ Ioo (0:ℝ) 1 from ⟨hq.1,by linarith [hq.2]⟩)
    exact mul_pos hi (div_pos (sub_pos.mpr (Real.log_lt_log hx.1 (by
      unfold out; nlinarith [hq.2]))) (Real.log_pos one_lt_two))
  apply Finset.sum_pos'
  · intro i _
    apply mul_nonneg (L.w.nonneg _)
    rcases (L.mem i).1.eq_or_lt with hh|hh
    · simp [slopeD, ← hh]
    exact (p i hh).le
  obtain ⟨i,hi,hi'⟩ := h
  exact ⟨i,Finset.mem_univ _,mul_pos hi (p i hi')⟩

lemma Law.strict (h : L.live) : StrictMonoOn L.f Half := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (L.cont.mono half_sub)
  change ∀ x ∈ interior (Icc (0:ℝ) (1/2)), 0 < deriv L.f x
  rw [interior_Icc]
  intro x hx
  rw [(L.df (show x ∈ Ioo (0:ℝ) 1 from ⟨hx.1,by linarith [hx.2]⟩)).deriv]
  exact Law.fp_pos h hx

open Lean in
run_cmd do
  for n in #[``Law.df, ``Law.df', ``Law.strict] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.Biso
end
