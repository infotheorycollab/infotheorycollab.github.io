import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.TwinPost
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.ADOrders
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
variable {d n : ℕ} (M : Matrix (X × Twin d) (Fin n) ℂ)

lemma ad_score [NeZero n] [Nonempty E] (ha : N.AD) (hp : Pure M) (hs : Symmetric M) :
    coh (post N (twinSide d) M) ≤ 0 := by
  obtain ⟨m,D,hd⟩ := ha
  have : Nonempty (Fin m) := by
    by_contra! he
    let x := Classical.arbitrary E
    have hx := D.orth x x
    simp at hx
  have hcomp : extend N.compl.refOut (pairedIn M) = jointR (flipBC (pairedV N M)) := by
    rw [← paired_joint,paired_flip N M hs]
  have hstate : IsState (extend N.refEnv (pairedIn M)) := by
    rw [← N.refOut_compl, ← paired_joint]
    exact (paired_pure _ M hp).joint
  have he : extend D.refOut (extend N.refEnv (pairedIn M)) = extend N.refOut (pairedIn M) := by
    have hx (ρ : Op (Fin d × X)) : D.refOut (N.refEnv ρ) = N.refOut ρ := by
      rw [← Block.carry_out]; exact degrade_ref N hd ρ
    ext ⟨i,u⟩ ⟨j,v⟩
    exact congrArg (fun T => T u v) (hx (Matrix.of fun x y => pairedIn M (i,x) (j,y)))
  have hz := amplified_conditional D hstate
  rw [he,← N.refOut_compl,hcomp,← paired_joint] at hz
  have hr : coh (pairedV N M) ≤ coh (flipBC (pairedV N M)) := by
    rw [coh_jointR,coh_jointR]; exact hz
  rw [coh_flip,paired_post,coh_local _ (pair_iso d B) (pair_iso d E)] at hr
  linarith

lemma ad_ss_le [Nonempty E] (ha : N.AD) : N.Qss ≤ 0 := by
  apply Real.sSup_le _ le_rfl
  rintro _ ⟨n,d,hn,_,M,hp,hs,rfl⟩
  have : NeZero n := ⟨hn.ne'⟩
  exact ad_score _ _ ha hp hs

theorem ad_zero [Nonempty X] [Nonempty B] [Nonempty E] (s : SSW) (h : N.AD) :
    N.Qss = 0 ∧ (N.tensor damping).Q = 0 ∧ N.Q = 0 := by
  have hn := ad_ss_le N h
  exact ⟨le_antisymm hn (N.Q_nonneg.trans (s.1 N)),
    le_antisymm ((upper s N).trans hn) (N.tensor damping).Q_nonneg,
    le_antisymm ((s.1 N).trans hn) N.Q_nonneg⟩


open Lean in
run_cmd do
  for n in #[``ad_score, ``ad_ss_le, ``ad_zero] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
