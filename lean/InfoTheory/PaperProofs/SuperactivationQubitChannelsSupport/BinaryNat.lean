import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BinaryCQ
import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.BkmOrder
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
variable {A X F B E : Type} [Fintype A] [Fintype X] [Fintype F] [Fintype B] [Fintype E]
  [DecidableEq A] [DecidableEq F] [DecidableEq X] [DecidableEq B] [DecidableEq E]

lemma S_trace_log {ρ : Op A} (h : ρ.PosSemidef) :
    S ρ = -(ρ * matLog ρ).trace.re := by
  have hh := h.isHermitian
  let U : Op A := hh.eigenvectorUnitary
  let d := Matrix.diagonal (fun i => (hh.eigenvalues i : ℂ))
  let e := Matrix.diagonal (fun i =>
    ((if 0 < hh.eigenvalues i then log2 (hh.eigenvalues i) else 0 : ℝ) : ℂ))
  have hu : Uᴴ * U = 1 := eigenvectorUnitary_mul_left hh
  have hr : ρ = U * d * Uᴴ := spectral_decomp_mat hh
  have hl : matLog ρ = U * e * Uᴴ := matLog_eq_of_isHermitian hh
  have he : ρ * matLog ρ = U * (d*e) * Uᴴ := by
    rw [hl,hr,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc U e,← Matrix.mul_assoc Uᴴ U,hu,
      Matrix.one_mul]; simp [Matrix.mul_assoc]
  rw [he,Matrix.trace_mul_comm,← Matrix.mul_assoc,hu,Matrix.one_mul,hr,S_iso _ hu]
  unfold d e
  rw [S_diag,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Complex.re_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : 0 < hh.eigenvalues i
  · simp [negPLogP,hi,hi.not_ge]
  simp [negPLogP,hi,le_of_not_gt hi]

lemma binary_support {ρ : Bit → Op A} (h : ∀ i, IsState (ρ i)) (i : Bit) :
    suppIncluded (ρ i) (binaryAvg ρ) := by
  intro v hv
  apply (h i).1.dotProduct_mulVec_zero_iff.mp
  have he : (∑ j, star v ⬝ᵥ ((ρ j) *ᵥ v)) = 0 := by
    have hz : star v ⬝ᵥ (binaryAvg ρ *ᵥ v) = 0 := by simp [hv]
    simp only [binaryAvg,Matrix.sum_mulVec,Matrix.smul_mulVec,dotProduct_sum,
      dotProduct_smul,smul_eq_mul,← Finset.mul_sum] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    (h j).1.dotProduct_mulVec_nonneg v)).mp he i (Finset.mem_univ _)

lemma binary_holevo {ρ : Bit → Op A} (h : ∀ i, IsState (ρ i)) :
    holevoNat (fun _ : Bit => 1/2) ρ =
      Real.log 2 * (conditional (cq ρ) + 2*negPLogP (1/2)) := by
  have hb : (binaryAvg ρ).PosSemidef := posSemidef_sum _ fun i _ =>
    (h i).1.smul (Complex.zero_le_real.mpr (by norm_num : (0:ℝ) ≤ 1/2))
  have hr (i : Bit) : relEntNat (ρ i) (binaryAvg ρ) =
      Real.log 2 * (-S (ρ i) - (ρ i * matLog (binaryAvg ρ)).trace.re) := by
    rw [relEntNat,qRelEnt_eq_trace_log (h i).1 hb (binary_support h i),Matrix.mul_sub,
      Matrix.trace_sub,Complex.sub_re,S_trace_log (h i).1,neg_neg]
  change (∑ i, 1/2 * relEntNat (ρ i) (binaryAvg ρ)) = _
  rw [cq_cond h, S_trace_log hb]
  simp_rw [hr]
  simp only [binaryAvg,Finset.sum_mul,Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,
    Complex.re_sum,smul_eq_mul,Complex.re_ofReal_mul]
  simp only [Bit,Fin.sum_univ_two]
  ring


open Lean in
run_cmd do
  for n in #[``S_trace_log, ``binary_support, ``binary_holevo] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
