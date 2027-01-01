import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.PPTDuality

/-! Equality and inequality constrained correction values. -/
open scoped Matrix ComplexOrder
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Nonempty α] [Nonempty β]

def PPTCorrections (U : Matrix (α × β) (α × β) ℂ) (relaxed : Bool) : Set ℝ :=
  {s | ∃ K : ChoiSpace α β, K.PosSemidef ∧
    (K + partialTransposeB (choiMat U)).PosSemidef ∧ (partialTransposeB K).PosSemidef ∧
    if relaxed then ((s:ℂ) • 1 - partialTraceOutBip K).PosSemidef
      else partialTraceOutBip K = (s:ℂ) • 1}

lemma ppt_correction_value {U : Matrix (α × β) (α × β) ℂ} (hu : IsUnitary U) :
    IsGLB (PPTCorrections U false) (pptValue U) := by
  constructor
  · rintro s ⟨K,hx,hy,hz,he⟩
    have h := primal_test hu (t := 1) zero_le_one hx (by simpa) hz
      (show partialTraceOutBip K = (s:ℂ) • 1 from he)
    simpa using h
  intro δ hδ
  obtain ⟨ρ,A,B,C,h,h1⟩ := ppt_lower_to_dual (U := U) δ (by
    intro s t ht K hx hy hz he
    rcases ht.eq_or_lt with ht|ht
    · have h := primal_test hu (le_of_eq ht) hx hy hz he
      simpa [← ht] using h
    let c := ((t⁻¹:ℝ):ℂ)
    have hc : 0 ≤ c := Complex.zero_le_real.mpr (by positivity)
    have h : s / t ∈ PPTCorrections U false := by
      refine ⟨c • K,hx.smul hc,?_,hz.smul hc,?_⟩
      · have hh := hy.smul hc
        rw [smul_add,smul_smul,show c*(t:ℂ) = 1 by simp [c,ht.ne'],one_smul] at hh
        exact hh
      · change partialTraceOutBip (c • K) = ((s/t:ℝ):ℂ) • 1
        rw [marginal_smul,he,smul_smul]
        simp [c,div_eq_mul_inv,mul_comm]
    exact sub_nonneg.mpr (by rw [mul_comm]; exact (le_div_iff₀ ht).mp (hδ h)))
  exact h1.trans (dual_weak hu h)

lemma ppt_relaxed_eq {U : Matrix (α × β) (α × β) ℂ} (hu : IsUnitary U)
    {ρ : Matrix (α × β) (α × β) ℂ} {A B C : ChoiSpace α β}
    (h : PPTDual ρ A B C) (hp : ρ.PosSemidef) (he : dualValue U B = pptValue U) :
    sInf (PPTCorrections U false) = sInf (PPTCorrections U true) := by
  have h1 := ppt_correction_value hu
  have h2 : IsGLB (PPTCorrections U true) (pptValue U) := by
    constructor
    · rintro s ⟨K,hx,hy,hz,ht⟩
      exact he.symm.le.trans (dual_inequality_bound h hp hx hz hy ht)
    intro x hx
    apply h1.2
    rintro s ⟨K,hx',hy,hz,ht⟩
    apply hx
    refine ⟨K,hx',hy,hz,?_⟩
    change ((s:ℂ) • 1 - partialTraceOutBip K).PosSemidef
    rw [show partialTraceOutBip K = (s:ℂ) • 1 from ht,sub_self]
    exact Matrix.PosSemidef.zero
  rw [h1.csInf_eq,h2.csInf_eq]
  all_goals
    by_contra h0
    first
    | have h3 : pptValue U + 1 ≤ pptValue U := h2.2 (fun _ hx => (h0 ⟨_,hx⟩).elim); linarith
    | have h3 : pptValue U + 1 ≤ pptValue U := h1.2 (fun _ hx => (h0 ⟨_,hx⟩).elim); linarith

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
