import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.PPTPrimal

/-! A dual-feasible triple bounds all signed PPT decompositions and the marginal relaxation. -/
open scoped Matrix ComplexOrder
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {ρ : Matrix (α × β) (α × β) ℂ} {A B C : ChoiSpace α β}

lemma dual_ppt_bound (h : PPTDual ρ A B C)
    {X : ChoiSpace α β} (hx : X.PosSemidef) (ht : (partialTransposeB X).PosSemidef) :
    (B*X).trace.re ≤ (inputLift ρ * X).trace.re := by
  obtain ⟨_,_,ha,_,hc,he⟩ := h
  rw [← he,Matrix.add_mul,Matrix.add_mul,Matrix.trace_add,Matrix.trace_add,
    trace_mul_partialTransposeB,Complex.add_re,Complex.add_re]
  linarith [trace_mul_posSemidef_nonneg ha hx,trace_mul_posSemidef_nonneg hc ht]

lemma dual_inequality_bound (h : PPTDual ρ A B C) (hp : ρ.PosSemidef)
    {U : Matrix (α × β) (α × β) ℂ} {K : ChoiSpace α β} {s : ℝ}
    (hx : K.PosSemidef) (ht : (partialTransposeB K).PosSemidef)
    (hy : (K + partialTransposeB (choiMat U)).PosSemidef)
    (he : ((s:ℂ) • 1 - partialTraceOutBip K).PosSemidef) : dualValue U B ≤ s := by
  have h1 := dual_ppt_bound h hx ht
  rw [lift_pairing] at h1
  have h2 := trace_mul_posSemidef_nonneg hp he
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_sub,Matrix.trace_smul,h.2.1,
    smul_eq_mul,mul_one,Complex.sub_re,Complex.ofReal_re] at h2
  have h3 := trace_mul_posSemidef_nonneg h.2.2.2.1 hy
  rw [Matrix.mul_add,Matrix.trace_add,Complex.add_re] at h3
  unfold dualValue
  linarith

private lemma ppt_witness (h : PPTDual ρ A B C) {M : ChoiSpace α β} (hm : IsSignedPPT M) :
    |(partialTransposeB (inputLift ρ - (2:ℂ) • B) * M).trace.re| ≤ 1 := by
  obtain ⟨m,E,c,hE,ht,hc,rfl⟩ := hm
  have he : (∑ i, (partialTransposeB (inputLift ρ) * E i).trace.re) = 1 := by
    rw [← Complex.re_sum,← Matrix.trace_sum,← Matrix.mul_sum,trace_mul_partialTransposeB,
      lift_pairing,tb_marginal,ht,tb_one,Matrix.mul_one,h.2.1,Complex.one_re]
  rw [← he,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (hc i)).trans
  rw [trace_mul_partialTransposeB,trace_mul_partialTransposeB,Matrix.sub_mul,Matrix.smul_mul,
    Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,Complex.sub_re]
  have h1 := dual_ppt_bound h (hE i).2 (by rw [partialTransposeB_involutive]; exact (hE i).1)
  have h2 := trace_mul_posSemidef_nonneg h.2.2.2.1 (hE i).2
  rw [show (2:ℂ) = ((2:ℝ):ℂ) by simp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable [Nonempty α] [Nonempty β]

lemma ppt_nonempty {U : Matrix (α × β) (α × β) ℂ} (hu : IsUnitary U) :
    ∃ (k : ℕ) (a : Fin k → ℝ) (M : Fin k → ChoiSpace α β),
      (∀ i, IsSignedPPT (M i)) ∧ choiMat U = ∑ i, (a i : ℂ) • M i := by
  by_contra hn
  have h0 : gammaPPT U = 0 := by
    unfold gammaPPT gammaOp
    convert Real.sInf_empty using 2
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨k,a,M,hm,he,_⟩
    exact hn ⟨k,a,M,hm,he⟩
  have h1 := (thm_sep_collapse_single hu).2.1
  unfold L_e at h1
  nlinarith [S_param_ge_one hu]

lemma dual_weak {U : Matrix (α × β) (α × β) ℂ} (hu : IsUnitary U)
    (h : PPTDual ρ A B C) : dualValue U B ≤ pptValue U := by
  have h1 := gammaOp_ge_of_witness _ (fun _ => ppt_witness h) (ppt_nonempty hu)
  rw [trace_mul_partialTransposeB,Matrix.sub_mul,Matrix.smul_mul,Matrix.trace_sub,
    Matrix.trace_smul,lift_pairing,tb_marginal,partialTraceOutBip_choiMat hu,tb_one,
    Matrix.mul_one,h.2.1,smul_eq_mul,Complex.sub_re,Complex.one_re,
    show (2:ℂ) = ((2:ℝ):ℂ) by simp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im] at h1
  unfold dualValue pptValue gammaPPT
  linarith

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
