import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockLog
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

open intervalIntegral

def bump (s : ℝ) := 4*s*(1-s)
def moment (k : ℕ) := ∫ s in (0:ℝ)..1, bump s ^ k

theorem bump_cont : Continuous bump := by unfold bump; fun_prop

theorem bump_pos {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : 0 < bump s :=
  mul_pos (mul_pos (by norm_num) hs.1) (sub_pos.mpr hs.2)

theorem moment_pos (k : ℕ) : 0 < moment k := by
  apply intervalIntegral.integral_pos zero_lt_one (bump_cont.pow k).continuousOn
  · exact fun s hs => pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs.1.le)
      (sub_nonneg.mpr hs.2)) k
  · exact ⟨1/2,by constructor <;> norm_num,pow_pos (bump_pos (by constructor <;> norm_num)) k⟩

theorem moment_ratio {k : ℕ} (hk : 0 < k) :
    (2*(k:ℝ)+1)*moment k = 2*(k:ℝ)*moment (k-1) := by
  have hd (s : ℝ) (_ : s ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun x => (x-1/2)*bump x ^ k)
        ((2*(k:ℝ)+1)*bump s ^ k - 2*(k:ℝ)*bump s ^ (k-1)) s := by
    have hi := hasDerivAt_id' s
    have hb := (hi.const_mul 4).mul (hi.const_sub 1)
    apply ((hi.sub_const (1/2)).mul (hb.pow k)).congr_deriv
    have hp : bump s ^ k = bump s ^ (k-1)*bump s := by
      rw [← pow_succ,Nat.sub_add_cancel hk]
    change 1 * bump s ^ k + _ * (_ * bump s ^ (k-1) * _) = _
    rw [hp]
    unfold bump
    ring
  have hc (k : ℕ) (a : ℝ) : Continuous (fun s => a*bump s ^ k) :=
    continuous_const.mul (bump_cont.pow k)
  have hi := (hc k (2*k+1)).intervalIntegrable (μ:=MeasureTheory.volume) 0 1
  have hj := (hc (k-1) (2*k)).intervalIntegrable (μ:=MeasureTheory.volume) 0 1
  have he := integral_eq_sub_of_hasDerivAt hd (hi.sub hj)
  rw [integral_sub hi hj,integral_const_mul,integral_const_mul] at he
  apply sub_eq_zero.mp
  exact he.trans (by simp [bump,zero_pow hk.ne'])

end Block
open Lean in
run_cmd do
  for n in #[``Block.bump_cont, ``Block.bump_pos, ``Block.moment_pos, ``Block.moment_ratio] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
