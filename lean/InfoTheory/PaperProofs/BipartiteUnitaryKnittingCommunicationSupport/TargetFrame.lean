import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.Leakage
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.TensorDiagonal

/-! Target compression and off-diagonal control by trace-preservation tests. -/
open scoped Matrix ComplexOrder
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Nonempty α] [Nonempty β]

noncomputable def frameB (V : α → Matrix β β ℂ) : Matrix (β × β) α ℂ :=
  ((Fintype.card β : ℂ)⁻¹) • Matrix.of fun i j => krausVec (V j) i

def colB (V : α → Matrix β β ℂ) : Matrix (β × β) α ℂ :=
  Matrix.of fun i j => krausVec (V j) i

def orthTargets (V : α → Matrix β β ℂ) : Prop :=
  ∀ i j, ((V i)ᴴ * V j).trace = if i = j then (Fintype.card β : ℂ) else 0

lemma frameB_dual {V : α → Matrix β β ℂ} (ho : orthTargets V) :
    (frameB V)ᴴ * colB V = 1 := by
  have h : (colB V)ᴴ * colB V = (Fintype.card β : ℂ) • (1 : Matrix α α ℂ) := by
    ext i j
    rw [show ((colB V)ᴴ * colB V) i j = ((V i)ᴴ * V j).trace by
      simp only [Matrix.mul_apply,Matrix.trace,Matrix.diag,Matrix.conjTranspose_apply,
        colB,krausVec,Matrix.of_apply,Fintype.sum_prod_type], ho]
    simp [Matrix.one_apply,mul_ite]
  change (((Fintype.card β : ℂ)⁻¹) • colB V)ᴴ * colB V = _
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,h,smul_smul]
  simp [Fintype.card_ne_zero]

lemma frameB_proj {V : α → Matrix β β ℂ} (ho : orthTargets V) :
    let P := (Fintype.card β : ℂ) • (frameB V * (frameB V)ᴴ)
    P.IsHermitian ∧ P * P = P := by
  let F := frameB V
  have he : (Fintype.card β : ℂ) • F = colB V := by
    change (Fintype.card β : ℂ) • (((Fintype.card β : ℂ)⁻¹) • colB V) = _
    rw [smul_smul,mul_inv_cancel₀ (by positivity),one_smul]
  dsimp only
  constructor
  · rw [Matrix.IsHermitian]; simp
  · rw [← Matrix.smul_mul,he,Matrix.mul_assoc,← Matrix.mul_assoc (frameB V)ᴴ,
      frameB_dual ho,Matrix.one_mul]

/-- An observable on the input detects a specified ordered pair of columns.
The norm certificate L controls the constants in the separation estimate. -/
def Selector (V : α → Matrix β β ℂ) (i j : α) (L : ℝ) : Prop :=
  ∃ N : Matrix (β × β) (β × β) ℂ,
    (((L^2:ℝ) : ℂ) • (1 : Matrix (β × β) (β × β) ℂ) - Nᴴ*N).PosSemidef ∧
    (∀ C, partialTraceOut C = 1 → (N*C).trace = 0) ∧
    (frameB V)ᴴ * N * colB V = Matrix.single j i 1

lemma trace_channel {C : Matrix (β × β) (β × β) ℂ} (ht : partialTraceOut C = 1) :
    C.trace = Fintype.card β := by
  rw [show C.trace = (partialTraceOut C).trace from by
    simp only [Matrix.trace,Matrix.diag,Fintype.sum_prod_type,partialTraceOut,Matrix.of_apply],
    ht,Matrix.trace_one]

lemma target_leakage {V : α → Matrix β β ℂ} (ho : orthTargets V) {i j : α}
    {L q : ℝ} (hL : 0 < L) (hq : 0 < q) (hs : Selector V i j L)
    {C : Matrix (β × β) (β × β) ℂ} (hc : C.PosSemidef) (ht : partialTraceOut C = 1) :
    let B := (frameB V)ᴴ * C * frameB V
    ‖B i j‖ ≤ L * (B.trace.re / q + (1+q) * (1 - B.trace.re)) := by
  let F := frameB V
  let B := Fᴴ * C * F
  let d : ℂ := Fintype.card β
  let P := d • (F * Fᴴ)
  obtain ⟨N,hN,hz,hpair⟩ := hs
  obtain ⟨hp,hp2⟩ := frameB_proj ho
  have he : P = colB V * Fᴴ := by
    rw [show colB V = d • F from by
      change colB V = d • (d⁻¹ • colB V)
      rw [smul_smul,mul_inv_cancel₀ (by unfold d; positivity),one_smul],Matrix.smul_mul]
  have htr : (P*C).trace = d * B.trace := by
    unfold P B
    rw [Matrix.smul_mul,Matrix.trace_smul,Matrix.mul_assoc,Matrix.trace_mul_comm F]
    rfl
  have ht2 : (N*(P*C*P)).trace = d * B i j := by
    conv_lhs => arg 1; arg 2; arg 1; arg 1; rw [he]
    change (N*(colB V * Fᴴ * C * (d • (F * Fᴴ)))).trace = _
    rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,
        ← Matrix.mul_assoc _ F Fᴴ,← Matrix.mul_assoc N _ Fᴴ,Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Fᴴ N,← Matrix.mul_assoc (Fᴴ * N),hpair,
      Matrix.trace_single_mul,one_smul]
    simp [B,Matrix.mul_assoc]
  have h := leakage_estimate hc hL hN (hz C ht) hp hp2 hq
  change ‖(N*(P*C*P)).trace‖ ≤ L * ((P*C).trace.re / q + (1+q)*(C.trace.re - (P*C).trace.re)) at h
  rw [ht2,htr,trace_channel ht,norm_mul] at h
  simp only [d,Complex.norm_natCast,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero] at h
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card β : ℝ) by positivity)
  exact h.trans (by dsimp only [B,F]; apply le_of_eq; ring)

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
