import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.LocalDual
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.PPTStructure

/-! PPT primal constraints, homogeneous test and adjoints. -/
open scoped Matrix ComplexOrder
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma tb_one : partialTransposeB (1 : Matrix (α × β) (α × β) ℂ) = 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [partialTransposeB,Matrix.one_apply,eq_comm]

lemma tb_herm {X : Matrix (α × β) (α × β) ℂ} (hx : X.IsHermitian) :
    (partialTransposeB X).IsHermitian := by
  change partialTransposeB Xᴴ = partialTransposeB X
  rw [hx.eq]

lemma tb_marginal (X : ChoiSpace α β) :
    partialTraceOutBip (partialTransposeB X) = partialTransposeB (partialTraceOutBip X) := by
  ext ⟨i,j⟩ ⟨k,l⟩; rfl

lemma marginal_add (X Y : ChoiSpace α β) :
    partialTraceOutBip (X+Y) = partialTraceOutBip X + partialTraceOutBip Y := by
  ext i j; simp [partialTraceOutBip,Finset.sum_add_distrib]

lemma marginal_smul (c : ℂ) (X : ChoiSpace α β) :
    partialTraceOutBip (c • X) = c • partialTraceOutBip X := by
  ext i j; simp [partialTraceOutBip,Finset.mul_sum]

lemma marginal_herm {X : ChoiSpace α β} (hx : X.IsHermitian) :
    (partialTraceOutBip X).IsHermitian := by
  rw [Matrix.IsHermitian,show (partialTraceOutBip X)ᴴ = partialTraceOutBip Xᴴ by
    ext i j; simp [Matrix.conjTranspose_apply,partialTraceOutBip],hx.eq]

lemma marginal_trace (X : ChoiSpace α β) : (partialTraceOutBip X).trace = X.trace := by
  simp only [Matrix.trace,Matrix.diag,partialTraceOutBip,Matrix.of_apply,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def inputLift (ρ : Matrix (α × β) (α × β) ℂ) : ChoiSpace α β :=
  Matrix.of fun i j => ρ (i.1.1,i.2.1) (j.1.1,j.2.1) *
    ((1 : Matrix α α ℂ) i.1.2 j.1.2 * (1 : Matrix β β ℂ) i.2.2 j.2.2)

lemma lift_herm {ρ : Matrix (α × β) (α × β) ℂ} (hρ : ρ.IsHermitian) :
    (inputLift ρ).IsHermitian := by
  ext i j
  have h := congr_fun (congr_fun hρ.eq (i.1.1,i.2.1)) (j.1.1,j.2.1)
  simp only [Matrix.conjTranspose_apply] at h
  simp only [Matrix.conjTranspose_apply,inputLift,Matrix.of_apply,star_mul,h]
  simp [Matrix.one_apply,eq_comm]; split_ifs <;> rfl

lemma marginal_lift (ρ : Matrix (α × β) (α × β) ℂ) :
    partialTraceOutBip (inputLift ρ) = (Fintype.card (α × β) : ℂ) • ρ := by
  ext i j
  simp [partialTraceOutBip,inputLift]; ring

lemma lift_one : inputLift (1 : Matrix (α × β) (α × β) ℂ) = 1 := by
  ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨u,v⟩,⟨w,x⟩⟩
  simp [inputLift,Matrix.one_apply,ite_mul,mul_ite]
  <;> split_ifs <;> grind

lemma lift_pairing (ρ : Matrix (α × β) (α × β) ℂ) (X : ChoiSpace α β) :
    (inputLift ρ * X).trace = (ρ * partialTraceOutBip X).trace := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,inputLift,Matrix.of_apply,partialTraceOutBip,
    Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite,mul_one,mul_zero,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

def PPTDual (ρ : Matrix (α × β) (α × β) ℂ) (A B C : ChoiSpace α β) : Prop :=
  ρ.IsHermitian ∧ ρ.trace = 1 ∧ A.PosSemidef ∧ B.PosSemidef ∧ C.PosSemidef ∧
    A+B+partialTransposeB C = inputLift ρ

noncomputable def pptValue (U : Matrix (α × β) (α × β) ℂ) := (gammaPPT U - 1) / 2

def dualValue (U : Matrix (α × β) (α × β) ℂ) (B : ChoiSpace α β) :=
  -(B * partialTransposeB (choiMat U)).trace.re

variable [Nonempty α] [Nonempty β]

lemma primal_test {U : Matrix (α × β) (α × β) ℂ} (hU : IsUnitary U)
    {s t : ℝ} (ht : 0 ≤ t) {K : ChoiSpace α β}
    (hk : K.PosSemidef)
    (hy : (K + (t:ℂ) • partialTransposeB (choiMat U)).PosSemidef)
    (hz : (partialTransposeB K).PosSemidef)
    (he : partialTraceOutBip K = (s:ℂ) • 1) :
    0 ≤ s - t * pptValue U := by
  have hs : 0 ≤ s := by
    have h := trace_posSemidef_nonneg hk
    rw [← marginal_trace,he,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul] at h
    simp at h
    exact nonneg_of_mul_nonneg_left h (by positivity)
  rcases ht.eq_or_lt with h0|ht
  · simp [← h0,hs]
  let N := partialTransposeB K
  let P := N + (t:ℂ) • choiMat U
  have hp : P.PosSemidef := hz.add ((ketbra_posSemidef _).smul (Complex.zero_le_real.mpr ht.le))
  have hp' : (partialTransposeB P).PosSemidef := by
    change (partialTransposeB (partialTransposeB K) + (t:ℂ) • partialTransposeB (choiMat U)).PosSemidef
    rwa [partialTransposeB_involutive]
  have hn' : (partialTransposeB N).PosSemidef := by
    unfold N; rwa [partialTransposeB_involutive]
  have hn : partialTraceOutBip N = (s:ℂ) • 1 := by
    unfold N
    rw [tb_marginal,he]
    change (s:ℂ) • partialTransposeB (1 : Matrix (α × β) (α × β) ℂ) = _
    rw [tb_one]
  have htot : partialTraceOutBip (P+N) = ((t+2*s : ℝ):ℂ) • 1 := by
    unfold P
    rw [marginal_add,marginal_add,hn,marginal_smul,partialTraceOutBip_choiMat hU,← add_smul,
      ← add_smul]
    congr 1; push_cast; ring
  have h := ppt_pair hp hz hp' hn' (by positivity : 0 < t+2*s) ht htot
    (show P-N = (t:ℂ) • choiMat U by unfold P; abel)
  unfold pptValue
  linarith [(le_div_iff₀ ht).mp h]

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
