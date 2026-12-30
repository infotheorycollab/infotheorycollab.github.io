import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.FilterPartial
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical

open scoped MatrixOrder

def coeff (X : Joint) : ℂ := (M X).trace / 2
def F (X : Joint) : Single := CFC.sqrt ((coeff X)⁻¹ • M X)
def witness (X : Joint) := loc (F X)⁻¹ 1 (H X)

variable {X : Joint}

lemma coeff_pos (h : X.PosDef) : 0 < coeff X :=
  div_pos (M_pos h).trace_pos (by norm_num)

lemma F_spec (h : X.PosDef) : (F X).PosDef ∧ F X * F X = (coeff X)⁻¹ • M X := by
  have ha := (M_pos h).smul (inv_pos.mpr (coeff_pos h))
  have hp := ha.posSemidef.nonneg
  refine ⟨?_,CFC.sqrt_mul_sqrt_self _ hp⟩
  exact ((CFC.sqrt_nonneg _).posSemidef.posDef_iff_isUnit).mpr
    ((CFC.isUnit_sqrt_iff _ hp).mpr ha.isUnit)

lemma F_trace (h : X.PosDef) : (F X * F X).trace = 2 := by
  rw [(F_spec h).2,trace_smul,smul_eq_mul,coeff]
  have hn := (M_pos h).trace_pos.ne'
  field_simp

lemma M_factor (h : X.PosDef) : M X = coeff X • (F X * F X) := by
  rw [(F_spec h).2,smul_smul,mul_inv_cancel₀ (coeff_pos h).ne',one_smul]

lemma F_inv_square (h : X.PosDef) :
    (F X)⁻¹ * (F X)⁻¹ = coeff X • (M X)⁻¹ := by
  have hm := (isUnit_iff_isUnit_det _).mp (M_pos h).isUnit
  have hf := (isUnit_iff_isUnit_det _).mp (F_spec h).1.isUnit
  have ha : ((F X)⁻¹ * (F X)⁻¹) * M X = coeff X • (1:Single) := by
    rw [M_factor h, Matrix.mul_smul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left (F X) (F X) hf,
      nonsing_inv_mul _ hf]
  have he := congrArg (fun Z : Single => Z * (M X)⁻¹) ha
  simpa only [Matrix.smul_mul,Matrix.one_mul,mul_nonsing_inv_cancel_right _ _ hm] using he

lemma witness_R (h : X.PosDef) : trR (witness X) = coeff X • (1:Single) := by
  have hf := (isUnit_iff_isUnit_det _).mp (F_spec h).1.isUnit
  rw [witness,loc,trR_local _ (show (1:Single)ᴴ * 1 = 1 by simp),sandwich,
    (F_spec h).1.inv.isHermitian.eq]
  change (F X)⁻¹ * M X * (F X)⁻¹ = _
  rw [M_factor h,Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc,
    nonsing_inv_mul _ hf,Matrix.one_mul,mul_nonsing_inv _ hf]

lemma witness_L (h : X.PosDef) : trL (witness X) = coeff X • (1:Single) := by
  have scale (z : ℂ) (Y : Joint) : trL (z • Y) = z • trL Y := by
    ext
    simp [trL,mul_add]
  rw [witness,trL_filter,(F_spec h).1.inv.isHermitian.eq,F_inv_square h,
    smul_kronecker,Matrix.smul_mul,scale,normalization h]

lemma H_star (h : X.PosDef) : (H X)ᴴ = H X := by
  have hl : (trL X)ᴴ = trL X := by
    have he : trL Xᴴ = (trL X)ᴴ := by
      ext
      simp [trL]
    rw [← he,h.isHermitian.eq]
  simp only [H,R,conjTranspose_add,conjTranspose_sub,conjTranspose_kronecker,
    conjTranspose_one,hl,h.isHermitian.eq,conjTranspose_smul,h.inv.isHermitian.eq,
    root,Complex.star_def,Complex.conj_ofReal]

theorem balanced (h : X.PosDef) :
    (witness X)ᴴ = witness X ∧ trR (witness X) = coeff X • (1:Single) ∧
      trL (witness X) = coeff X • (1:Single) := by
  refine ⟨?_,witness_R h,witness_L h⟩
  simp only [witness,loc,sandwich,conjTranspose_mul,conjTranspose_conjTranspose,H_star h,
    Matrix.mul_assoc]

open Lean in
run_cmd do
  for n in #[``coeff_pos, ``F_spec, ``F_trace, ``M_factor, ``F_inv_square, ``witness_R, ``witness_L, ``H_star, ``balanced] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter
end
