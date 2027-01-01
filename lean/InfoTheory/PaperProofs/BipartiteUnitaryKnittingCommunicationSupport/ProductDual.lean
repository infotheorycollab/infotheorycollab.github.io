import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.PPTFilter
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.VariationalMaximum

/-! Product maximizers of the exact equality-constrained PPT dual. -/
open scoped Matrix ComplexOrder Topology
open Filter
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma trace_rotate {ι : Type*} [Fintype ι] (X Y Z : Matrix ι ι ℂ) :
    (X*Y*X*Z).trace = (Y*(X*Z*X)).trace := by
  rw [Matrix.mul_assoc X Y,Matrix.mul_assoc X,Matrix.trace_mul_comm X]
  simp only [Matrix.mul_assoc]

lemma trace_lift_product {P : Matrix α α ℂ} {Q : Matrix β β ℂ}
    (hp : IsDensityMatrix P) (hq : IsDensityMatrix Q)
    {U : Matrix (α × β) (α × β) ℂ} (hu : IsUnitary U) :
    (inputLift (kron P Q) * ptKet (realign U)).trace = 1 := by
  rw [pt_choi,lift_pairing,tb_marginal,partialTraceOutBip_choiMat hu,tb_one,
    Matrix.mul_one,kron_trace,hp.2,hq.2,one_mul]

lemma filter_product {P : Matrix α α ℂ} {Q : Matrix β β ℂ}
    (hp : IsDensityMatrix P) (hq : IsDensityMatrix Q) :
    let X := kron (posSemidefSqrt hp.1) (1 : Matrix α α ℂ)
    let Y := kron (posSemidefSqrt hq.1) (1 : Matrix β β ℂ)
    let R := kron X Y
    R.IsHermitian ∧ R*R = inputLift (kron P Q) := by
  obtain ⟨hx,h1⟩ := root_filter hp.1
  obtain ⟨hy,h2⟩ := root_filter hq.1
  dsimp only
  rw [Matrix.IsHermitian,kron_conjTranspose,hx.eq,hy.eq,kron_mul,h1,h2,lift_product]
  exact ⟨rfl,rfl⟩

lemma input_density {P : Matrix α α ℂ} {Q : Matrix β β ℂ}
    (hp : IsDensityMatrix P) (hq : IsDensityMatrix Q) : IsDensityMatrix (kron P Q) :=
  ⟨kron_posSemidef hp.1 hq.1,by rw [kron_trace,hp.2,hq.2,one_mul]⟩

variable [Nonempty α] [Nonempty β]

set_option maxHeartbeats 900000 in
theorem product_dual_lower {U : Matrix (α × β) (α × β) ℂ} (hu : IsUnitary U) :
    ∃ P Q A B C, IsDensityMatrix P ∧ IsDensityMatrix Q ∧ PPTDual (kron P Q) A B C ∧
      dualValue U B = S_param U ^ 2 - 1 := by
  obtain ⟨P,Q,hp,hq,he⟩ := thm_variational_max U
  let X := kron (posSemidefSqrt hp.1) (1 : Matrix α α ℂ)
  let Y := kron (posSemidefSqrt hq.1) (1 : Matrix β β ℂ)
  let R := kron X Y
  let M := X * realign U * Y
  obtain ⟨W,_,hw,ht⟩ := exists_contraction_trace_eq_traceNorm M
  let B := R * (1-ptKet W) * Rᴴ
  let D := kron X (entrywiseConj Y)
  let C := D * ketbra (fun p => W p.1 p.2) * Dᴴ
  obtain ⟨hr,hr2⟩ := filter_product hp hq
  change R.IsHermitian at hr
  change R * R = inputLift (kron P Q) at hr2
  obtain ⟨hρ,htr⟩ := input_density hp hq
  refine ⟨P,Q,0,B,C,hp,hq,⟨hρ.isHermitian,htr,Matrix.PosSemidef.zero,
    (contraction_ketbra_partialTransposeB_le_one hw).mul_mul_conjTranspose_same _,
    (ketbra_posSemidef _).mul_mul_conjTranspose_same _,?_⟩,?_⟩
  · have hY : entrywiseConj (entrywiseConj Y) = Y := by ext i j; simp [entrywiseConj]
    unfold B C D R ptKet
    rw [zero_add,tb_local,hY,← Matrix.add_mul,← Matrix.mul_add,sub_add_cancel,
      Matrix.mul_one,hr.eq,hr2]
  · have ht1 : ptKet M = R * ptKet (realign U) * R := by
      have hY : Y.IsHermitian := (root_filter hq.1).1
      have h0 : ptKet (X*realign U*Yᴴ) = R * ptKet (realign U) * Rᴴ := pt_local X Y _
      rw [hY.eq,hr.eq] at h0
      exact h0
    have ht2 : (ptKet W * ptKet M).trace.re = S_param U ^ 2 := by
      rw [pt_trace_pair,ht,Complex.norm_real,Real.norm_of_nonneg (traceNorm_nonneg _),he]
    change -(B * ptKet (realign U)).trace.re = _
    unfold B
    rw [hr.eq,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hr2,Matrix.sub_mul,
      Matrix.trace_sub,trace_lift_product hp hq hu,trace_rotate,← ht1,
      Complex.sub_re,Complex.one_re,ht2]
    ring
private lemma perturbed_density {P : Matrix α α ℂ} (hp : IsDensityMatrix P)
    {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    ∃ X : Matrix α α ℂ, X.PosDef ∧ IsDensityMatrix X ∧
      (X - ((1-t:ℝ):ℂ) • P).PosSemidef := by
  let c := t / (Fintype.card α : ℝ)
  have hc : 0 < c := by unfold c; positivity
  have h1 := (Matrix.PosDef.one : (1 : Matrix α α ℂ).PosDef).smul hc
  rw [← Complex.coe_smul] at h1
  have h2 := h1.add_posSemidef (hp.1.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hu.le)))
  refine ⟨_,h2,⟨h2.posSemidef,?_⟩,by rw [add_sub_cancel_right]; exact h1.posSemidef⟩
  rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_one,hp.2,
    smul_eq_mul,smul_eq_mul,mul_one]
  unfold c
  push_cast; field_simp; ring

private lemma perturb_lift {P X : Matrix α α ℂ} {Q Y : Matrix β β ℂ}
    (hp : P.PosSemidef) (hy : Y.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c)
    (hx : (X-(c:ℂ) • P).PosSemidef) (hq : (Y-(c:ℂ) • Q).PosSemidef) :
    (inputLift (kron X Y) - ((c^2:ℝ):ℂ) • inputLift (kron P Q)).PosSemidef := by
  have h1 := kron_posSemidef (kron_posSemidef hx (Matrix.PosSemidef.one : (1 : Matrix α α ℂ).PosSemidef))
    (kron_posSemidef hy (Matrix.PosSemidef.one : (1 : Matrix β β ℂ).PosSemidef))
  have h2 := kron_posSemidef (kron_posSemidef (hp.smul (Complex.zero_le_real.mpr hc)) (Matrix.PosSemidef.one : (1 : Matrix α α ℂ).PosSemidef))
    (kron_posSemidef hq (Matrix.PosSemidef.one : (1 : Matrix β β ℂ).PosSemidef))
  rw [lift_product,lift_product]
  convert h1.add h2 using 1
  ext i j; simp only [kron,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.sub_apply,Complex.ofReal_pow]; ring

private lemma inverse_filter {P : Matrix α α ℂ} (hp : P.PosDef) :
    ∃ D : Matrix (α × α) (α × α) ℂ, D.IsHermitian ∧
      D * kron (posSemidefSqrt hp.posSemidef) (1 : Matrix α α ℂ) = 1 := by
  refine ⟨kron (posSemidefInvSqrt hp.posSemidef) 1,?_,?_⟩
  · rw [Matrix.IsHermitian,kron_conjTranspose,(posSemidefInvSqrt_isHermitian _).eq,
      Matrix.conjTranspose_one]
  · rw [kron_mul,posSemidefInvSqrt_mul_sqrt hp.posSemidef hp.eigenvalues_pos,Matrix.one_mul,kron_one]

set_option maxHeartbeats 900000 in
private lemma product_upper_full {U : Matrix (α × β) (α × β) ℂ} (hu : IsUnitary U)
    {P : Matrix α α ℂ} {Q : Matrix β β ℂ}
    (hp : IsDensityMatrix P) (hq : IsDensityMatrix Q) (hp' : P.PosDef) (hq' : Q.PosDef)
    {B : ChoiSpace α β} (hb : B.PosSemidef)
    (h : ∀ T : ChoiSpace α β, T.PosSemidef → (partialTransposeB T).PosSemidef →
      (B*T).trace.re ≤ (inputLift (kron P Q) * T).trace.re) :
    dualValue U B ≤ S_param U ^ 2 - 1 := by
  obtain ⟨D,hd,hdx⟩ := inverse_filter hp'
  obtain ⟨E,he,hey⟩ := inverse_filter hq'
  let X := kron (posSemidefSqrt hp.1) (1 : Matrix α α ℂ)
  let Y := kron (posSemidefSqrt hq.1) (1 : Matrix β β ℂ)
  let R := kron X Y
  let F := kron D E
  let H := F*B*F
  let M := X * realign U * Y
  obtain ⟨hr,hr2⟩ := filter_product hp hq
  change R.IsHermitian at hr
  change R * R = inputLift (kron P Q) at hr2
  have hf : F.IsHermitian := by
    rw [Matrix.IsHermitian,kron_conjTranspose,hd.eq,he.eq]
  have hf1 : F*R = 1 := by rw [kron_mul,hdx,hey,kron_one]
  have hf2 : R*F = 1 := mul_eq_one_comm.mp hf1
  have hH : H.PosSemidef := by simpa [H,hf.eq] using hb.mul_mul_conjTranspose_same F
  have ht := pure_dual_bound M hH (by
    intro u v
    let T := kron (ketbra u) (ketbra v)
    have ha : T.PosSemidef := kron_posSemidef (ketbra_posSemidef _) (ketbra_posSemidef _)
    have hc : (partialTransposeB T).PosSemidef := by
      rw [partialTransposeB_kron]
      exact kron_posSemidef (ketbra_posSemidef _) (ketbra_posSemidef _).transpose
    have hd1 : (partialTransposeB (F*T*Fᴴ)).PosSemidef := by
      rw [tb_local]
      exact hc.mul_mul_conjTranspose_same _
    have hx := h _ (ha.mul_mul_conjTranspose_same F) hd1
    rw [hf.eq,← trace_rotate,← trace_rotate,← hr2,← Matrix.mul_assoc F,hf1,Matrix.one_mul,
      hf2,Matrix.one_mul,kron_trace] at hx
    exact hx)
  have ht1 : ptKet M = R * ptKet (realign U) * R := by
    have hY : Y.IsHermitian := (root_filter hq.1).1
    have h0 : ptKet (X*realign U*Yᴴ) = R * ptKet (realign U) * Rᴴ := pt_local X Y _
    rw [hY.eq,hr.eq] at h0
    exact h0
  rw [ht1,show (R * ptKet (realign U) * R).trace = 1 by
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hr2,trace_lift_product hp hq hu],
    Complex.one_re,← trace_rotate,show H = F*B*F from rfl,Matrix.mul_assoc F B F,← Matrix.mul_assoc R F,hf2,
    Matrix.one_mul,Matrix.mul_assoc B F R,hf1,Matrix.mul_one] at ht
  have hm : traceNorm M ≤ S_param U := le_csSup (S_param_bddAbove U) ⟨P,Q,hp,hq,rfl⟩
  unfold dualValue
  rw [pt_choi] at ht
  nlinarith [traceNorm_nonneg M]

theorem product_dual_upper {U : Matrix (α × β) (α × β) ℂ} (hu : IsUnitary U)
    {P : Matrix α α ℂ} {Q : Matrix β β ℂ}
    (hp : IsDensityMatrix P) (hq : IsDensityMatrix Q)
    {A B C : ChoiSpace α β} (h : PPTDual (kron P Q) A B C) :
    dualValue U B ≤ S_param U ^ 2 - 1 := by
  have hlim : Tendsto (fun t : ℝ => (1-t)^2 * dualValue U B) (𝓝[>] 0) (𝓝 (dualValue U B)) := by
    simpa using (show Continuous (fun t : ℝ => (1-t)^2 * dualValue U B) by fun_prop).continuousWithinAt
      (s := Set.Ioi 0) (x := 0) |>.tendsto
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t ht ht'
  obtain ⟨X,hx,h1,hxp⟩ := perturbed_density hp ht ht'
  obtain ⟨Y,hy,h2,hyq⟩ := perturbed_density hq ht ht'
  have hxy := perturb_lift hp.1 h2.1 (sub_nonneg.mpr (le_of_lt ht')) hxp hyq
  have h3 := h.2.2.2.1.smul (Complex.zero_le_real.mpr (sq_nonneg (1-t)))
  have h4 := product_upper_full hu h1 h2 hx hy h3 (by
    intro T ht hppt
    have h5 := trace_mul_posSemidef_nonneg hxy ht
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,
      Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h5
    rw [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    exact (mul_le_mul_of_nonneg_left (dual_ppt_bound h ht hppt) (sq_nonneg _)).trans
      (sub_nonneg.mp h5))
  unfold dualValue at *
  rw [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,← mul_neg] at h4
  exact h4

/-- Theorem 2(b), in the equivalent joint maximum over product states
and dual certificates, with no nonsingularity assumption. -/
theorem thm_ppt_product_iff {U : Matrix (α × β) (α × β) ℂ} (hu : IsUnitary U) :
    gammaPPT U = L_e U ↔
      ∃ P Q A B C, IsDensityMatrix P ∧ IsDensityMatrix Q ∧ PPTDual (kron P Q) A B C ∧
        dualValue U B = pptValue U := by
  constructor
  · intro h
    obtain ⟨P,Q,A,B,C,hp,hq,hd,he⟩ := product_dual_lower hu
    refine ⟨P,Q,A,B,C,hp,hq,hd,?_⟩
    rw [he,pptValue,h,L_e]; ring
  · rintro ⟨P,Q,A,B,C,hp,hq,hd,he⟩
    have h := product_dual_upper hu hp hq hd
    rw [he,pptValue] at h
    refine le_antisymm ?_ (thm_sep_collapse_single hu).2.1
    unfold L_e; linarith

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
