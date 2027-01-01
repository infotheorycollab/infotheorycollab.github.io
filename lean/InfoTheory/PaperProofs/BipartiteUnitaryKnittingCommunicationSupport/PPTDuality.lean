import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.PPTWeak
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.PositiveExtension

/-! PPT dual attainment from homogeneous positive extension, without Slater as an axiom. -/
open scoped Matrix ComplexOrder
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

private def pptGraph (J : ChoiSpace α β) : Submodule ℝ (SlackTuple ((α × α) × (β × β))) where
  carrier := {x | x.2.2.1.IsHermitian ∧ partialTraceOutBip x.2.2.1 = (x.1 : ℂ) • 1 ∧
    x.2.2.2.1 = x.2.2.1 + (x.2.1 : ℂ) • J ∧ x.2.2.2.2 = partialTransposeB x.2.2.1}
  zero_mem' := by
    refine ⟨Matrix.isHermitian_zero,?_,?_,?_⟩
    · ext i j; simp [partialTraceOutBip]
    · simp
    · rfl
  add_mem' := by
    rintro ⟨s,t,X,Y,Z⟩ ⟨u,v,H,I,K⟩ ⟨hx,hm,hy,hz⟩ ⟨hh,hn,hi,hk⟩
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd] at *
    refine ⟨hx.add hh,?_,?_,?_⟩
    all_goals simp only [Prod.fst_add,Prod.snd_add]
    · rw [marginal_add,hm,hn,Complex.ofReal_add,add_smul]
    · rw [hy,hi,Complex.ofReal_add,add_smul]; abel
    · rw [hz,hk]; rfl
  smul_mem' := by
    rintro c ⟨s,t,X,Y,Z⟩ ⟨hx,hm,hy,hz⟩
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd] at *
    refine ⟨?_,?_,?_,?_⟩
    all_goals simp only [Prod.smul_fst,Prod.smul_snd]
    · rw [← Complex.coe_smul,Matrix.IsHermitian,Matrix.conjTranspose_smul,hx.eq]; simp
    · rw [← Complex.coe_smul,marginal_smul,hm,smul_smul,smul_eq_mul,Complex.ofReal_mul]
    · rw [hy,smul_add,smul_eq_mul,Complex.ofReal_mul,← Complex.coe_smul c ((t:ℂ) • J),smul_smul]
    · rw [hz]; rfl

variable [Nonempty α] [Nonempty β]

private lemma trace_im_zero {ι : Type*} [Fintype ι] {X : Matrix ι ι ℂ} (hx : X.IsHermitian) :
    X.trace.im = 0 := by
  have h := congrArg Complex.im (congrArg Matrix.trace hx.eq)
  simp [Matrix.trace_conjTranspose] at h
  linarith

private lemma annihilator {T : ChoiSpace α β} (ht : T.IsHermitian)
    (hf : ∀ (s : ℝ) (X : ChoiSpace α β), X.IsHermitian →
      partialTraceOutBip X = (s:ℂ) • 1 → (T*X).trace.re = s) :
    ∃ ρ, ρ.IsHermitian ∧ ρ.trace = 1 ∧ T = inputLift ρ := by
  let d : ℂ := Fintype.card (α × β)
  have hd : d ≠ 0 := by unfold d; positivity
  let ρ := d⁻¹ • partialTraceOutBip T
  have hρ : ρ.IsHermitian := by
    unfold ρ
    rw [Matrix.IsHermitian,Matrix.conjTranspose_smul,(marginal_herm ht).eq]
    simp [d]
  have htr : T.trace = d := by
    have h := hf (Fintype.card (α × β)) 1 Matrix.isHermitian_one (by
      rw [← lift_one,marginal_lift]; push_cast; rfl)
    rw [Matrix.mul_one] at h
    exact Complex.ext (by simpa [d] using h) (by simp [d,trace_im_zero ht])
  refine ⟨ρ,hρ,?_,?_⟩
  · rw [show ρ = d⁻¹ • partialTraceOutBip T from rfl,Matrix.trace_smul,marginal_trace,htr,
      smul_eq_mul,inv_mul_cancel₀ hd]
  let X := T - inputLift ρ
  have hx : X.IsHermitian := ht.sub (lift_herm hρ)
  have hmx : partialTraceOutBip X = 0 := by
    have he : partialTraceOutBip X = partialTraceOutBip T - partialTraceOutBip (inputLift ρ) := by
      ext i j; simp [X,partialTraceOutBip,Finset.sum_sub_distrib]
    rw [he,marginal_lift]
    change partialTraceOutBip T - d • (d⁻¹ • partialTraceOutBip T) = 0
    rw [smul_smul,mul_inv_cancel₀ hd,one_smul,sub_self]
  have he := hf 0 X hx (by simp [hmx])
  have h0 : (Xᴴ*X).trace = 0 := by
    apply Complex.ext
    · rw [hx.eq,show X*X = T*X-inputLift ρ*X from Matrix.sub_mul _ _ _,
        Matrix.trace_sub,lift_pairing,hmx,Matrix.mul_zero,Matrix.trace_zero,sub_zero]
      exact he
    · exact trace_im_zero (Matrix.posSemidef_conjTranspose_mul_self X).isHermitian
  exact sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0)

lemma ppt_lower_to_dual {U : Matrix (α × β) (α × β) ℂ} (δ : ℝ)
    (htest : ∀ {s t : ℝ}, 0 ≤ t → ∀ {K : ChoiSpace α β}, K.PosSemidef →
      (K + (t:ℂ) • partialTransposeB (choiMat U)).PosSemidef →
      (partialTransposeB K).PosSemidef → partialTraceOutBip K = (s:ℂ) • 1 →
      0 ≤ s - t * δ) :
    ∃ ρ A B C, PPTDual ρ A B C ∧ δ ≤ dualValue U B := by
  let J := partialTransposeB (choiMat U)
  let d : ℝ := Fintype.card (α × β)
  have hj : J.IsHermitian := tb_herm (ketbra_posSemidef _).isHermitian
  have h1 : (d,0,1,1,1) ∈ pptGraph J := by
    refine ⟨Matrix.isHermitian_one,?_,by simp,tb_one.symm⟩
    dsimp only
    rw [← lift_one,marginal_lift]; simp [d]
  have h2 : (0,1,0,J,0) ∈ pptGraph J := by
    refine ⟨Matrix.isHermitian_zero,?_,by simp,rfl⟩
    ext i j; simp [partialTraceOutBip]
  have hh : ∀ s t X Y Z, (s,t,X,Y,Z) ∈ pptGraph J →
      X.IsHermitian ∧ Y.IsHermitian ∧ Z.IsHermitian := by
    rintro s t X Y Z ⟨hx,_,hy,hz⟩
    dsimp only at *
    rw [hy,hz]
    exact ⟨hx,hx.add (by rw [Matrix.IsHermitian,Matrix.conjTranspose_smul,hj.eq]; simp),tb_herm hx⟩
  obtain ⟨A,B,C,u,ha,hb,hc,h0,h⟩ := slack_extension (δ := δ) _ h1 h2 hh (by
    rintro s t X Y Z ⟨_,hm,hy,hz⟩ ht hx hp hq
    dsimp only at *
    rw [hy] at hp
    rw [hz] at hq
    exact htest ht hx hp hq hm)
  let T := A+B+partialTransposeB C
  have ht : T.IsHermitian := (ha.isHermitian.add hb.isHermitian).add (tb_herm hc.isHermitian)
  obtain ⟨ρ,hρ,htr,he⟩ := annihilator ht (by
    intro s X hx hm
    have hh' := h s 0 X X (partialTransposeB X) ⟨hx,hm,by simp,rfl⟩
    rw [show T = A+B+partialTransposeB C from rfl, Matrix.add_mul,Matrix.add_mul,
      Matrix.trace_add,Matrix.trace_add,Complex.add_re,Complex.add_re,trace_mul_partialTransposeB]
    simpa using hh')
  have hd : PPTDual ρ A B C := ⟨hρ,htr,ha,hb,hc,he⟩
  refine ⟨ρ,A,B,C,hd,?_⟩
  have hg := h _ _ _ _ _ h2
  simp [J] at hg
  unfold dualValue
  linarith

/-- Strong duality and dual attainment in the equality-constrained PPT SDP. -/
theorem thm_ppt_dual {U : Matrix (α × β) (α × β) ℂ} (hu : IsUnitary U) :
    ∃ ρ A B C, PPTDual ρ A B C ∧ dualValue U B = pptValue U := by
  obtain ⟨ρ,A,B,C,h,he⟩ := ppt_lower_to_dual (pptValue U) (U := U) (fun ht => primal_test hu ht)
  exact ⟨ρ,A,B,C,h,le_antisymm (dual_weak hu h) he⟩

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
