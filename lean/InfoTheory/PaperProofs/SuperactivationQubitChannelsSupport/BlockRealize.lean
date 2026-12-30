import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockRegular
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockScale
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

def Active (a c : Fin d → ℝ) (W D : Op I) (r : ℝ) :=
  ∀ t ∈ Icc (0:ℝ) 1, IsStrictlyPos (curve a c W D (t*r))

def realize {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    {c : Fin d → ℝ} {W D : Op I} (hw : IsState W)
    {r : ℝ} (h : Active a c W D r) : Response (Slot d × I) (offset a) where
  state t := curve a c W D (t*r)
  direction := shift W d
  residual s := (r:ℂ) • residual a c D s
  full := h
  curve := by
    unfold curve
    fun_prop
  regular := (continuousOn_const (c:=(r:ℂ))).smul (regular ha c D)
  solve := by
    intro t _ s hs
    obtain ⟨hy,ho,hb⟩ := curve_solve ha c hw D (t*r) hs
    refine ⟨Y a s ⊗ₖ (1 : Op I),?_,?_,hb⟩
    · rw [hy,Complex.ofReal_mul,mul_smul]
    · rw [Matrix.mul_smul,trace_smul,ho,smul_zero]

theorem baseline {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    {c : Fin d → ℝ} {W D : Op I} (hw : IsState W) (hp : IsStrictlyPos W)
    {r : ℝ} (h : Active a c W D r) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    (realize ha hw h).value 0 s =
      r^2 * ((weight a c s ^ 2 + weight a c (1-s) ^ 2) * fisher W D s) := by
  change fisher (curve a c W D (0*r)) ((r:ℂ) • residual a c D s) s = _
  rw [square_scale,curve,zero_mul,Complex.ofReal_zero,zero_smul,add_zero,
    residual,edge_value ha _ _ hp D hs]

end Block
open Lean in
run_cmd do
  for n in #[``Block.realize, ``Block.baseline] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
