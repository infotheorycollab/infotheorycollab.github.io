import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Reliable
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.NaiveCode
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.NetworkCodingCapacityWellPosed
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
variable {V K t M b k m : ℕ} {N : MultiSourceDAG V K}

variable {F : Wire 6 2 t M} {S : Finset (Inputs 2 M)}

def payload (F : Wire 6 2 t M) (x : Inputs 2 M) :=
  (F x 0 1,F x 0 2,F x 0 3)

theorem same_source (h : Reliable naive F S) {x y : Inputs 2 M}
    (he : payload F x = payload F y) (v : Fin 6) : F x 0 v = F y 0 v := by
  simp only [payload,Prod.mk.injEq] at he
  by_cases a : (0:Fin 6).val < v.val ∧ naive.adj 0 v = true
  · simp [naive] at a
    rcases a.2 with rfl | rfl | rfl
    · exact he.1
    · exact he.2.1
    · exact he.2.2
  exact Fin.ext ((h.dead x _ _ a).trans (h.dead y _ _ a).symm)

theorem same_wires (h : Reliable naive F S) {x y : Inputs 2 M}
    (he : payload F x = payload F y) (u : Fin 6) : ∀ v, F x u v = F y u v := by
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    by_cases hu : u = 0
    · subst u; exact same_source h he
    refine h.causal x y u (fun w => ?_) (fun i hi => (hu hi.symm).elim)
    by_cases hw : w < u
    · exact ih w hw u
    have hd : ¬(w.val < u.val ∧ naive.adj w u = true) := fun a => hw a.1
    exact Fin.ext ((h.dead x _ _ hd).trans (h.dead y _ _ hd).symm)

theorem naive_cut (h : Reliable naive F S) : S.card ≤ 2^(3*t) := by
  have hi : Set.InjOn (payload F) ↑S := by
    intro x hx y hy he
    have hw := same_wires h he
    funext i
    fin_cases i
    · exact h.recover x hx y hy 4 0 (by decide) (fun w => hw w 4)
        (fun j hj => False.elim ((by decide : (0:Fin 6) ≠ 4) hj))
    exact h.recover x hx y hy 5 1 (by decide) (fun w => hw w 5)
      (fun j hj => False.elim ((by decide : (0:Fin 6) ≠ 5) hj))
  rw [← card_image_iff.mpr hi]
  apply (card_le_univ _).trans_eq
  simp only [Fintype.card_prod,Fintype.card_fin]
  rw [mul_comm 3 t,pow_mul]
  ring

open Lean in
run_cmd do
  for n in #[``payload, ``same_source, ``same_wires, ``naive_cut] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
