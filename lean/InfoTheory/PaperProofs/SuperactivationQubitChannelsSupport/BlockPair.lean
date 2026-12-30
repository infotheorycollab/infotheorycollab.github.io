import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockBeta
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

def paired (x y z s : ℝ) :=
  z / ((1-s)*x+s*y) + z / (s*x+(1-s)*y)

theorem pair_bounds {x y z s : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 ≤ z)
    (hs : s ∈ Ioo (0:ℝ) 1) :
    paired x y z (1/2) ≤ paired x y z s ∧
    paired x y z s ≤ paired x y z (1/2) / bump s := by
  have ha := interpolate_pos hx hy (Ioo_subset_Icc_self hs)
  have hb : 0 < s*x+(1-s)*y := add_pos (mul_pos hs.1 hx) (mul_pos (sub_pos.mpr hs.2) hy)
  have hm : 0 < x+y := by positivity
  have hf := bump_pos hs
  have he : paired x y z s = z*(x+y) / (((1-s)*x+s*y)*(s*x+(1-s)*y)) := by
    unfold paired
    field_simp
    ring
  have hm' : paired x y z (1/2) = 4*z/(x+y) := by
    unfold paired
    norm_num
    field_simp
    <;> ring
  rw [he,hm']
  constructor
  · apply (div_le_div_iff₀ hm (mul_pos ha hb)).mpr
    linarith only [mul_nonneg hz (sq_nonneg ((1-2*s)*(x-y)))]
  · rw [← div_mul_eq_div_div]
    apply (div_le_div_iff₀ (mul_pos ha hb) (mul_pos hm hf)).mpr
    unfold bump
    nlinarith only [mul_nonneg hz (mul_nonneg (mul_pos hx hy).le (sq_nonneg (1-2*s)))]

end Block
open Lean in
run_cmd do
  for n in #[``Block.pair_bounds] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
