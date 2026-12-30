import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.BisoOrder

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
open Set
variable {X Y Z T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]

namespace Numeric
open Biso Filter Topology
variable {A : DMC Bool Y} {B : DMC Bool Z} {L M : Law}

/-- Endpoint derivatives exist for the tagged BSC mixtures with all
reliabilities strictly below one, including zero reliability (erasure). -/
lemma slope_zero (L : Law) (h : ∀ i, L.D i < 1) : HasDerivAt L.f (L.fp 0) 0 := by
  unfold Law.f Law.fp
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.const_mul
  have hu : out (L.D i) 0 ∈ Ioo (0:ℝ) 1 := by
    unfold out
    constructor <;> linarith [(L.mem i).1,h i]
  unfold slopeD
  rw [mul_comm]
  exact ((dh hu).comp 0 (dout _ _)).sub_const _

lemma quot {d : ℝ} (h : HasDerivAt L.f d 0) :
    Tendsto (fun x => L.f x / x) (𝓝[>] 0) (𝓝 d) := by
  have he : (fun x => L.f x / x) = slope L.f 0 := by
    funext x
    simp only [slope_def_field,L.zero,sub_zero]
  rw [he]
  exact
    (hasDerivAt_iff_tendsto_slope_left_right.mp h).2

/-- The endpoint slope ratio is the greatest uniform scaling constant. -/
theorem slope_test (ha : Rep A L) (hb : Rep B M) (h : Compare L M) (hl : L.live)
    {u v : ℝ} (hu : HasDerivAt L.f u 0) (hv : HasDerivAt M.f v 0)
    (hu₀ : 0 < u) (k : ℝ) :
    (∀ P, k*A.mutualInfo P ≤ B.mutualInfo P) ↔ k*u ≤ v := by
  constructor
  · intro H
    apply le_of_tendsto_of_tendsto ((quot hu).const_mul k) (quot hv)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with t ht ht'
    have he := H (ProbDist.bernoulli t (le_of_lt ht) (le_of_lt ht'))
    rw [ha,hb] at he
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right he (le_of_lt ht)
  intro hk P
  obtain ⟨H,hH,he⟩ := h
  obtain ⟨q,hq,e⟩ := ha.value P
  rw [← across ha hb he,e,he _ hq]
  rcases hq.1.eq_or_lt with eq | hp
  · simp [← eq]
  have hm : L.f q * v ≤ u * M.f q := by
    apply le_of_tendsto_of_tendsto ((quot hv).const_mul (L.f q)) ((quot hu).mul_const _)
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds] with x hx hxy
    have hx' : x ∈ Half := ⟨le_of_lt hx,hxy.le.trans hq.2⟩
    have h₀ := he 0 zero_mem
    rw [Law.zero,Law.zero] at h₀
    have h₁ := Law.strict hl zero_mem hx' hx
    rw [Law.zero] at h₁
    have hz := hH.secant_mono_aux1 (show (0:ℝ) ∈ Icc 0 L.cap from
      ⟨le_rfl,(L.range hq).1.trans (L.range hq).2⟩) (L.range hq) h₁
      (Law.strict hl hx' hq hxy)
    rw [h₀,he _ hx',he _ hq, mul_zero,zero_add,sub_zero,sub_zero] at hz
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hz (le_of_lt hx)
  apply le_of_mul_le_mul_left _ hu₀
  linarith only [hm,mul_le_mul_of_nonneg_left hk (L.range hq).1]

end Numeric

open Lean in
run_cmd do
  for n in #[``Numeric.slope_zero, ``Numeric.slope_test] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
end
