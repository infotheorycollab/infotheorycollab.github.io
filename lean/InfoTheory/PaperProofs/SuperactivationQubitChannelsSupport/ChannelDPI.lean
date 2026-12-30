import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.ConditionalSum
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BranchTensor
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockCarry
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
open scoped Kronecker
variable {A B C D X Y E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype X] [Fintype Y] [Fintype E] [Fintype F]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq X] [DecidableEq Y] [DecidableEq E] [DecidableEq F]
variable (N : Chan X B E)

lemma Chan.qrel [Nonempty E] {ρ σ : Op X} (h : ρ.PosSemidef) (k : σ.PosSemidef)
    (hs : suppIncluded ρ σ) :
    qRelEnt (N.out ρ) (N.out σ) ≤ qRelEnt ρ σ := by
  have ht : suppIncluded (N.V * ρ * N.Vᴴ) (N.V * σ * N.Vᴴ) := by
    intro v hv
    have he : σ *ᵥ (N.Vᴴ *ᵥ v) = 0 := by
      have hh := congrArg (Matrix.mulVec N.Vᴴ) hv
      rw [Matrix.mulVec_mulVec,← Matrix.mul_assoc,← Matrix.mul_assoc,N.iso,Matrix.one_mul,
        Matrix.mulVec_zero] at hh
      rwa [Matrix.mulVec_mulVec]
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hs _ he,Matrix.mulVec_zero]
  exact (qRelEnt_partialTraceRight_le (h.mul_mul_conjTranspose_same N.V)
    (k.mul_mul_conjTranspose_same N.V) ht).trans_eq (qRelEnt_isometry_conj N.iso h k hs)

variable {J : Type} [Fintype J]

lemma Chan.holevo [Nonempty E] (p : J → ℝ) (ρ : J → Op X)
    (hp : ∀ i, 0 ≤ p i) (h : ∀ i, (ρ i).PosSemidef) :
    holevoNat p (fun i => N.out (ρ i)) ≤ holevoNat p ρ := by
  let T := fun j => (p j:ℂ) • ρ j
  have ht (j : J) : (T j).PosSemidef := (h j).smul (Complex.zero_le_real.mpr (hp j))
  have hs : (∑ j, T j).PosSemidef := posSemidef_sum _ fun j _ => ht j
  have he : ∑ i, (p i:ℂ) • N.out (ρ i) = N.out (∑ j, T j) := by
    simp only [T,out_sum,Block.out_smul]
  unfold holevoNat
  rw [he]
  apply Finset.sum_le_sum
  intro i _
  rcases (hp i).eq_or_lt with hi|hi
  · simp [← hi]
  have hu : suppIncluded (ρ i) (∑ j, T j) := by
    intro v hv
    have hx := sum_support ht i v hv
    rw [show T i = (p i:ℂ) • ρ i from rfl,Matrix.smul_mulVec] at hx
    exact (smul_eq_zero.mp hx).resolve_left (Complex.ofReal_ne_zero.mpr hi.ne')
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (N.qrel (h i) hs hu)
    (Real.log_pos (by norm_num : (1:ℝ)<2)).le) hi.le

lemma Chan.loss [Nonempty E] (ρ : J → Op X) (h : ∀ i, IsState (ρ i)) :
    S (∑ j, N.out (ρ j)) - ∑ j, S (N.out (ρ j)) ≤ S (∑ j, ρ j) - ∑ j, S (ρ j) := by
  rw [← sum_qrel (ρ:=fun j => N.out (ρ j)) (fun i => (N.out_state (h i)).1),
    ← sum_qrel (ρ:=ρ) (fun i => (h i).1),← out_sum]
  exact Finset.sum_le_sum fun i _ => N.qrel (h i).1 (posSemidef_sum _ (fun j _ => (h j).1))
    (sum_support (ρ:=ρ) (fun j => (h j).1) i)


open Lean in
run_cmd do
  for n in #[``Chan.qrel, ``Chan.holevo, ``Chan.loss] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
