import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Adjoint
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.BlockOrders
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

lemma pullback_ext (G : Op (F × B)) :
    extend (pullback N) G = pullback (Block.carry F N) G := by
  ext ⟨i,x⟩ ⟨j,y⟩
  change pullback N (Matrix.of fun b c => G (i,b) (j,c)) x y = _
  rw [pullback_entry,pullback_entry]
  simp [Block.carry,Matrix.one_apply,Fintype.sum_prod_type,ite_mul,mul_ite,apply_ite star,
    apply_ite (conj : ℂ → ℂ),← Finset.ite_sum_zero]

lemma degrade_ref {m : ℕ} {D : Chan E B (Fin m)} (hd : ∀ ρ, D.out (N.env ρ) = N.out ρ)
    (ρ : Op (F × X)) : (Block.carry F D).out (N.refEnv ρ) = N.refOut ρ := by
  rw [Block.carry_out]
  ext ⟨i,b⟩ ⟨j,c⟩
  have he := hd (Matrix.of fun x y => ρ (i,x) (j,y))
  exact congrArg (fun T => T b c) he

theorem ad_shadow (h : N.AD) : Block.Shadow N := by
  obtain ⟨m,D,hd⟩ := h
  refine ⟨pullback D,fun _ hg => pullback_star D hg,?_⟩
  intro R _ _ _ G ρ hg hr
  rw [pullback_ext,← degrade_ref N hd ρ]
  exact ⟨pullback_star _ hg,pullback_trace _ _ _,pullback_bound _ hg (N.refEnv_state hr)⟩

theorem ad_cln [Nonempty E] (h : N.AD) : Block.CLN N := by
  obtain ⟨m,D,hd⟩ := h
  have : Nonempty (Fin m) := by
    by_contra! he
    let x := Classical.arbitrary E
    have hx := D.orth x x
    simp at hx
  intro R _ _ _ n p ρ hp _ hρ
  have he := (Block.carry R D).holevo p (fun i => N.refEnv (ρ i)) hp
    (fun i => (N.refEnv_state (hρ i)).1)
  simpa only [degrade_ref N hd] using he


open Lean in
run_cmd do
  for n in #[``pullback_ext, ``degrade_ref, ``ad_shadow, ``ad_cln] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
