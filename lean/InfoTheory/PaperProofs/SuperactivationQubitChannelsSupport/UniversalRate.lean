import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.TwirlJoint
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Padding
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {X B E : Type} [Fintype X] [Fintype B] [Fintype E]
  [DecidableEq X] [DecidableEq B] [DecidableEq E] {d n : ℕ} [NeZero n]
  (N : Chan X B E) (M : Matrix (X × Twin d) (Fin n) ℂ)

lemma twisted_pure (hp : Pure M) : Pure (twisted M) := by
  have h := (mixed_state n).kron hp.state.left
  rw [Pure, ← trace_jointR,twist_joint]
  exact h.2

lemma twisted_score (hp : Pure M) (hs : Symmetric M) :
    (N.tensor (damping.power (Slots n d))).ic
        (encodeTwo (twisted M) * (encodeTwo (twisted M))ᴴ) =
      (1/2) * coh (post N (twinSide d) M) := by
  have h := decouple N (twisted M) (mixed_state n) hp.state.left (twist_joint M)
  rw [two_branch,h,twist_coh N M hs,mul_zero,add_zero]

theorem universal_rate [Nonempty X] [Nonempty B] [Nonempty E] [NeZero d]
    (hp : Pure M) (hs : Symmetric M) :
    coh (post N (twinSide d) M) / (4*(d:ℝ)*n^2) ≤ (N.tensor damping).Q := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  have hm : 0 < Slots n d := by unfold Slots Width; positivity
  have h := N.padded_ic damping hm (encodeTwo_pure _ (twisted_pure M hp)).state
  rw [twisted_score N M hp hs] at h
  refine le_trans (le_of_eq ?_) h
  unfold Slots Width
  push_cast
  field_simp
  <;> ring


open Lean in
run_cmd do
  for n in #[``twisted_pure, ``twisted_score, ``universal_rate] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
