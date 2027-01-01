import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.CyclicGram

/-! Compact variational witnesses for the input state optimization. -/
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

private lemma compact_contractions :
    IsCompact {W : Matrix α β ℂ | (1 - Wᴴ*W).PosSemidef ∧ (1 - W*Wᴴ).PosSemidef} := by
  have hc := isClosed_posSemidef.preimage (show Continuous (fun W : Matrix α β ℂ => 1-Wᴴ*W)
    by fun_prop)
  have hd := isClosed_posSemidef.preimage (show Continuous (fun W : Matrix α β ℂ => 1-W*Wᴴ)
    by fun_prop)
  apply IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Matrix α β ℂ) 1) (hc.inter hd)
  rintro W ⟨hw,_⟩
  rw [Metric.mem_closedBall,dist_zero_right,Matrix.norm_le_iff zero_le_one]
  intro i j
  have h := (Complex.le_def.mp (hw.diag_nonneg (i := j))).1
  simp only [Matrix.sub_apply,Matrix.one_apply_eq,Matrix.mul_apply,Matrix.conjTranspose_apply,
    complex_star_mul_self,Complex.sub_re,Complex.one_re,Complex.zero_re,Complex.re_sum,
    ← Complex.ofReal_pow,Complex.ofReal_re] at h
  have h0 := Finset.single_le_sum (fun k _ => sq_nonneg ‖W k j‖) (Finset.mem_univ i)
  nlinarith

private lemma compact_filters :
    IsCompact {X : Matrix α α ℂ | X.PosSemidef ∧ (X*X).trace = 1} := by
  apply IsCompact.of_isClosed_subset (compact_contractions (α := α) (β := α))
    (isClosed_posSemidef.inter (isClosed_eq
      (show Continuous (fun X : Matrix α α ℂ => (X*X).trace) by fun_prop) continuous_const))
  rintro X ⟨hx,ht⟩
  have h := trace_slack (Matrix.posSemidef_conjTranspose_mul_self X)
  rw [hx.isHermitian.eq,ht,Complex.one_re,Complex.ofReal_one,one_smul] at h
  change (1-Xᴴ*X).PosSemidef ∧ (1-X*Xᴴ).PosSemidef
  rw [hx.isHermitian.eq]
  exact ⟨h,h⟩

lemma canonical_filter {X : Matrix α α ℂ} (hx : X.PosSemidef) (ht : (X*X).trace = 1) :
    IsDensityMatrix (X*X) := by
  refine ⟨?_,ht⟩
  simpa only [hx.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self X

lemma filter_traceNorm (U : Matrix (α × β) (α × β) ℂ)
    {X : Matrix α α ℂ} {Y : Matrix β β ℂ}
    (hx : X.PosSemidef) (ht : (X*X).trace = 1) (hy : Y.PosSemidef) (hu : (Y*Y).trace = 1) :
    traceNorm (kron X (1 : Matrix α α ℂ) * realign U * kron Y (1 : Matrix β β ℂ)) =
    traceNorm (kron (posSemidefSqrt (canonical_filter hx ht).1) (1 : Matrix α α ℂ) * realign U *
      kron (posSemidefSqrt (canonical_filter hy hu).1) (1 : Matrix β β ℂ)) := by
  let P := posSemidefSqrt (canonical_filter hx ht).1
  let Q := posSemidefSqrt (canonical_filter hy hu).1
  have hp : P.IsHermitian := posSemidefSqrt_isHermitian _
  have hq : Q.IsHermitian := posSemidefSqrt_isHermitian _
  have hp2 : P * P = X*X := posSemidefSqrt_mul_self _
  have hq2 : Q * Q = Y*Y := posSemidefSqrt_mul_self _
  trans traceNorm (kron P (1 : Matrix α α ℂ) * realign U * kron Y (1 : Matrix β β ℂ))
  · apply traceNorm_eq_of_conjTranspose_mul_eq
    simp only [Matrix.conjTranspose_mul,kron_conjTranspose,hx.isHermitian.eq,hp.eq,
      Matrix.conjTranspose_one,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (kron X _), ← Matrix.mul_assoc (kron P _),kron_mul,kron_mul,hp2]
  · rw [← traceNorm_conjTranspose, ← traceNorm_conjTranspose (_ * kron Q _)]
    apply traceNorm_eq_of_conjTranspose_mul_eq
    simp only [Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_mul,
      kron_conjTranspose,hy.isHermitian.eq,hq.eq,Matrix.conjTranspose_one,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (kron Y _),← Matrix.mul_assoc (kron Q _),kron_mul,kron_mul,hq2]

variable [Nonempty α] [Nonempty β]

lemma some_density (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    ∃ X : Matrix α α ℂ, IsDensityMatrix X := by
  let a := Classical.arbitrary α
  exact ⟨_,ketbra_posSemidef (fun i : α => if i=a then 1 else 0),
    by rw [trace_ketbra,Finset.sum_eq_single a] <;> simp⟩

private lemma hroot {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hx : IsDensityMatrix X) :
    posSemidefSqrt hx.1 ∈ {Y : Matrix ι ι ℂ | Y.PosSemidef ∧ (Y*Y).trace = 1} :=
  ⟨posSemidefSqrt_posSemidef _,by rw [posSemidefSqrt_mul_self,hx.2]⟩

private noncomputable def filtFun (U : Matrix (α × β) (α × β) ℂ)
    (p : Matrix α α ℂ × Matrix β β ℂ × Matrix (α × α) (β × β) ℂ) : ℝ :=
  (p.2.2ᴴ * (kron p.1 (1 : Matrix α α ℂ) * realign U *
      kron p.2.1 (1 : Matrix β β ℂ))).trace.re

private lemma kronContinuous {ι : Type*} [DecidableEq ι] :
    Continuous (fun X : Matrix ι ι ℂ => kron X (1 : Matrix ι ι ℂ)) := by
  refine continuous_matrix fun i j => ?_
  simp only [kron,Matrix.of_apply]
  fun_prop

private lemma continuous_filtFun (U : Matrix (α × β) (α × β) ℂ) :
    Continuous (filtFun U) := by
  unfold filtFun
  exact Complex.continuous_re.comp ((continuous_snd.snd.matrix_conjTranspose.matrix_mul
    (((kronContinuous.comp continuous_fst).matrix_mul continuous_const).matrix_mul (kronContinuous.comp continuous_snd.fst))).matrix_trace)

private def filterSet (α β : Type*) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :=
  {X : Matrix α α ℂ | X.PosSemidef ∧ (X*X).trace = 1} ×ˢ
  ({Y : Matrix β β ℂ | Y.PosSemidef ∧ (Y*Y).trace = 1} ×ˢ
    {W : Matrix (α × α) (β × β) ℂ | (1-Wᴴ*W).PosSemidef ∧ (1-W*Wᴴ).PosSemidef})

private lemma filter_maximum (U : Matrix (α × β) (α × β) ℂ) :
    ∃ p ∈ filterSet α β, IsMaxOn (filtFun U) (filterSet α β) p := by
  have hk : IsCompact (filterSet α β) := compact_filters.prod
    (compact_filters.prod compact_contractions)
  apply hk.exists_isMaxOn _ (continuous_filtFun U).continuousOn
  obtain ⟨A,hA⟩ := some_density α
  obtain ⟨B,hB⟩ := some_density β
  obtain ⟨W,hw1,hw2,_⟩ := exists_contraction_trace_eq_traceNorm (realign U)
  exact ⟨(posSemidefSqrt hA.1,posSemidefSqrt hB.1,W),hroot hA,hroot hB,hw1,hw2⟩

private lemma max_dominates (U : Matrix (α × β) (α × β) ℂ) {p}
    (hmax : IsMaxOn (filtFun U) (filterSet α β) p) :
    S_param U ≤ filtFun U p := by
  unfold S_param
  apply csSup_le
  · obtain ⟨A,hA⟩ := some_density α
    obtain ⟨B,hB⟩ := some_density β
    exact ⟨_,A,B,hA,hB,rfl⟩
  rintro _ ⟨P,Q,hp,hq,rfl⟩
  let M := kron (posSemidefSqrt hp.1) (1 : Matrix α α ℂ) * realign U *
      kron (posSemidefSqrt hq.1) (1 : Matrix β β ℂ)
  obtain ⟨D,hd,hd',he⟩ := exists_contraction_trace_eq_traceNorm M
  have h := isMaxOn_iff.mp hmax (posSemidefSqrt hp.1,posSemidefSqrt hq.1,D) ⟨hroot hp,hroot hq,hd,hd'⟩
  change (Dᴴ * M).trace.re ≤ filtFun U p at h
  rw [he,Complex.ofReal_re] at h
  exact h

theorem thm_variational_max (U : Matrix (α × β) (α × β) ℂ) :
    ∃ (A : Matrix α α ℂ) (B : Matrix β β ℂ) (ha : IsDensityMatrix A) (hb : IsDensityMatrix B),
      S_param U = traceNorm (kron (posSemidefSqrt ha.1) (1 : Matrix α α ℂ) * realign U *
        kron (posSemidefSqrt hb.1) (1 : Matrix β β ℂ)) := by
  obtain ⟨p,h,hmax⟩ := filter_maximum U
  have hA := canonical_filter h.1.1 h.1.2
  have hB := canonical_filter h.2.1.1 h.2.1.2
  refine ⟨p.1*p.1,p.2.1*p.2.1,hA,hB,le_antisymm ?_
    (le_csSup (S_param_bddAbove U) ⟨_,_,hA,hB,rfl⟩)⟩
  have ht := trace_mul_le_traceNorm_of_contraction (W := p.2.2)
    (M := kron p.1 (1 : Matrix α α ℂ) * realign U * kron p.2.1 (1 : Matrix β β ℂ)) h.2.2.1
  exact ((max_dominates U hmax).trans ht).trans_eq
    (filter_traceNorm U h.1.1 h.1.2 h.2.1.1 h.2.1.2)

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
