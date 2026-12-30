import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.HybridPosterior

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open MultiReceiverWiretapXorEve.Shearer
namespace Hybrid
variable {Ω A W : Type} [Fintype Ω] [Fintype A] [Fintype W]

def flip (s z : Ω → Bool) := fun i => s i ^^ z i

lemma recover_bit (x x' z z' s s' : Bool)
    (h : (s ^^ z,x ^^ z) = (s' ^^ z',x' ^^ z')) :
    (x=x' ↔ s=s') := by
  revert h
  decide +revert

lemma decode_bit (x x' z z' s s' : Bool) :
    (s,(s ^^ z,x ^^ z)) = (s',(s' ^^ z',x' ^^ z')) ↔
      (s,z,x) = (s',z',x') := by decide +revert

lemma at_most_one (P : ProbDist Ω) (x : Ω → Bool) (w : Ω → W) :
    given P x w ≤ 1 := by
  apply (given_le_H P x w).trans
  simpa [H,log2,(Real.log_pos one_lt_two).ne'] using shannonEntropy_le_log2_card (P.map x)

lemma uniform_of (P : ProbDist Ω) (x : Ω → Bool) (w : Ω → W) (a : Ω → A)
    (h : given P x a = 1) (hf : Det w a) : given P x w = 1 :=
  le_antisymm (at_most_one P x w) (h.ge.trans (given_le P x hf))

lemma independent_of (P : ProbDist Ω) (x : Ω → Bool) (w : Ω → W) (a : Ω → A)
    (h : given P x a = H P x) (hf : Det w a) : given P x w = H P x :=
  le_antisymm (given_le_H P x w) (h.ge.trans (given_le P x hf))

lemma noise_after_view (P : ProbDist Ω) (s z x : Ω → Bool) (w : Ω → W) (a : Ω → A)
    (hz : given P z (pair x w) = H P z)
    (hs : given P s (pair z (pair x w)) = 1)
    (hf : cinfo P (pair (flip s z) (flip x z)) a (pair s w) = 0) :
    given P z (pair s (pair a w)) = H P z := by
  have hi : given P z w = H P z := independent_of P z _ _ hz
    fun _ _ e => congrArg Prod.snd e
  have hj : given P s (pair z w) = 1 := uniform_of P s _ _ hs
    (by intro i j; simp [pair]; tauto)
  have hk : given P s w = 1 := uniform_of P s _ _ hj fun _ _ e => congrArg Prod.snd e
  have he : given P z (pair s w) = H P z := by
    have h := given_flip P z s w
    rw [given_chain,given_chain P s,hj,hk,hi] at h
    linarith
  have hv : cinfo P z a (pair s w) = 0 := by
    rw [cinfo_flip] at hf ⊢
    refine le_antisymm ?_ (cinfo_nonnegative _ _ _ _)
    rw [← hf]
    unfold cinfo
    apply sub_le_sub_left
    apply given_le
    intro i j e
    have h₁ : flip s z i = flip s z j := congrArg (Prod.fst ∘ Prod.fst) e
    have h₂ : s i = s j := congrArg (Prod.fst ∘ Prod.snd) e
    unfold flip at h₁
    rw [h₂] at h₁
    exact Prod.ext (by cases h : s j <;> simp [h] at h₁ <;> exact h₁)
      (congrArg (@Prod.snd (Bool × Bool) (Bool × W)) e)
  have hw : given P z (pair s (pair a w)) = given P z (pair a (pair s w)) := by
    apply le_antisymm <;> apply given_le <;> intro i j <;> simp [pair,and_left_comm]
  rw [hw,← sub_eq_zero.mp hv,he]
end Hybrid

open Lean in
run_cmd do
  for n in #[``Hybrid.noise_after_view, ``Hybrid.recover_bit, ``Hybrid.decode_bit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
