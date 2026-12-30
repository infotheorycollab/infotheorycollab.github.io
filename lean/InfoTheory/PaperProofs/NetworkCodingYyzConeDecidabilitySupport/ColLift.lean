import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ColCausal
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupGadgetDeficit
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset
namespace Gadget
variable {n : ℕ} [NeZero n]
namespace Col
variable (w : Label n → ℕ)

open scoped Classical
variable {w} {m t : ℕ}
variable (C : Code n w t m) (f : Fin m ↪ IC.Word t)

def observe (v : Fin (V w)) (x : Messages w m) (u : Fin (V w)) := flow C f x u v

lemma recover (x y : Messages w m) (v : Fin (V w)) (i : Fin (K w))
    (hd : (dag w).dem v i = true) (h : observe C f v x = observe C f v y) : x i = y i := by
  obtain ⟨a,rfl⟩ := (number w).surjective v
  obtain ⟨j,rfl⟩ := (frag w).surjective i
  rw [dem] at hd
  have ha : agree C f x y a := fun u => congrFun h u
  cases hd with
  | source A k =>
    have he := (pack_iff C f x y (src A)).mp (stored C f _ ha)
    exact congrFun (show splitMsg x A = splitMsg y A from he) k
  | sink p k =>
    exact congrFun (C.decode p _ _ (available C f (.inr p) ha)) k

def output [NeZero m] (v : Fin (V w)) (i : Fin (K w))
    (inc : Fin (V w) → IC.Word t) (_ : Messages w m) : Fin m :=
  Function.invFun (observe C f v) inc i

theorem correct [NeZero m] (x : Messages w m) (v : Fin (V w)) (i : Fin (K w))
    (hd : (dag w).dem v i = true) :
    output C f v i (fun u => flow C f x u v) x = x i :=
  recover C f _ x v i hd (Function.invFun_eq ⟨x,rfl⟩)

theorem lift_code (w : Label n → ℕ) : Lifts w (dag w) := by
  intro R h0 h1 h
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨h0,N+1,Nat.succ_pos _,?_⟩
  intro t ht
  obtain ⟨C⟩ := hN t (by omega)
  letI : NeZero (IC.count t R) := ⟨(lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)).ne'⟩
  have hm : bits (Fin (IC.count t R)) ≤ bits (IC.Word t) := by
    rw [IC.bits_word]
    exact (IC.bits_count t h0).trans (mul_le_of_le_one_right (by positivity) h1)
  obtain ⟨f⟩ := IC.bits_embed hm
  exact ⟨flow C f,output (m:=IC.count t R) C f,disabled C f,causal C f,fun _ _ _ _ _ _ => rfl,correct (m:=IC.count t R) C f⟩

end Col
end Gadget

open Lean in
run_cmd do
  for n in #[``Gadget.Col.recover, ``Gadget.Col.correct, ``Gadget.Col.lift_code] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
