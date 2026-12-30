import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockEnvelope
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockFocus
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockPolynomial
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
variable {J L : Type} [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]
variable [Nonempty I] [Nonempty J] [Nonempty L]

theorem midpoint {m : ℕ} (hm : 0 < m)
    {M : FaithfulChannelMap I J} {Q : FaithfulChannelMap I L}
    {N : FaithfulChannelMap (Slot (2*m) × I) (Slot (2*m) × J)}
    {P : FaithfulChannelMap (Slot (2*m) × I) (Slot (2*m) × L)}
    (hn : Respects M N) (hk : Respects Q P)
    {W D : Op I} (hw : IsState W) (hf : IsStrictlyPos W) (he : D.IsHermitian)
    (hg : (4*m+1:ℝ)*metric Q W D (1/2) < 4*m*metric M W D (1/2)) :
    Advantage N P := by
  apply polynomial (by omega) (focus_degree m) (focus_end hm) hn hk hw hf he
  refine focused hm ((metric_cont M hf D).sub (metric_cont Q hf D)) ?_ hg
  intro s hs
  exact sub_le_sub (envelope (M.map_strictlyPos hf) (M.map_hermitian he) hs).1
    (envelope (Q.map_strictlyPos hf) (Q.map_hermitian he) hs).2

theorem enough_copies {t A B : ℝ} (ht : 0 < t) (ha : 0 < A)
    (h : B ≤ (1-t)*A) :
    let m := ⌈1/(4*t)⌉₊
    0 < m ∧ (4*m+1:ℝ)*B < 4*m*A := by
  intro m
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hn : 1 ≤ 4*t*m := by
    rw [mul_comm (4*t)]
    exact (div_le_iff₀ (by positivity : 0 < 4*t)).mp (Nat.le_ceil _)
  refine ⟨hm,lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by positivity)) ?_⟩
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right (by linarith) ha

theorem finite_gap {A B : ℝ} (h : B < A) :
    ∃ m : ℕ, 0 < m ∧ (4*m+1:ℝ)*B < 4*m*A := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 (B/(4*(A-B))))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hm
  have hv := (div_lt_iff₀ (by linarith : 0 < 4*(A-B))).mp h₂
  exact ⟨m,by exact_mod_cast h₁,by linarith⟩

end Block
open Lean in
run_cmd do
  for n in #[``Block.midpoint, ``Block.enough_copies, ``Block.finite_gap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
