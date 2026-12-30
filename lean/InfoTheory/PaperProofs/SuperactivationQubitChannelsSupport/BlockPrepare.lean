import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockRealize
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockBinary
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Real

open Matrix Set
open scoped Matrix Kronecker ComplexOrder ComplexConjugate
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
namespace Block
variable {I : Type} [Fintype I] [DecidableEq I]
variable {d : ℕ}

def mass (a : Fin d → ℝ) := ∑ i : Slot d, level a i

theorem mass_pos {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) : 0 < mass a := by
  apply Finset.sum_pos _ Finset.univ_nonempty
  rintro (_|(_|i)) _
  · exact zero_lt_one
  · exact zero_lt_one
  · exact ha i

theorem curve_trace {W : Op I} (hw : IsState W) (D : Op I) (a c : Fin d → ℝ) (t : ℝ) :
    (curve a c W D t).trace = (mass a:ℂ) := by
  rw [curve,trace_add,trace_smul,trace_kronecker,trace_kronecker,S_trace,
    zero_mul,smul_zero,add_zero,hw.2,mul_one,T,trace_diagonal,mass,Complex.ofReal_sum]

theorem shift_trace (W : Op I) (d : ℕ) : (shift W d).trace = 0 := by
  rw [shift,trace_kronecker,H_trace,zero_mul]

theorem shift_herm {W : Op I} (hw : IsState W) (d : ℕ) : (shift W d).IsHermitian := by
  rw [IsHermitian,shift,conjTranspose_kronecker,(H_herm d).eq,hw.1.isHermitian.eq]

theorem active [Nonempty I] {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (c : Fin d → ℝ)
    {W D : Op I} (hw : IsStrictlyPos W) (hd : D.IsHermitian) :
    ∃ r > 0, Active a c W D r := by
  have ht := (T_pos ha).kronecker (hw.isHermitian.posDef_iff_eigenvalues_pos.mpr hw.eigenvalues_pos)
  have h : IsStrictlyPos (T a ⊗ₖ W) := ⟨ht.posSemidef,ht.eigenvalues_pos⟩
  have hh : (S c ⊗ₖ D).IsHermitian := by
    rw [IsHermitian,conjTranspose_kronecker,(S_herm c).eq,hd.eq]
  obtain ⟨r,hr,hu⟩ := faithful_interval h hh
  refine ⟨r,hr,fun t ht => hu _ ?_⟩
  rw [abs_of_nonneg (mul_nonneg ht.1 hr.le)]
  exact mul_le_of_le_one_left hr.le ht.2

end Block
open Lean in
run_cmd do
  for n in #[``Block.mass_pos, ``Block.curve_trace, ``Block.shift_trace, ``Block.shift_herm, ``Block.active] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
