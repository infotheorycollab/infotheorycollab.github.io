import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Covariant

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace CQ
variable {G L X Y : Type} {d : ℕ} [Fintype G] [Nonempty G] [Fintype L] [Fintype Y]
variable {N : Channel X Y d} (a : Action N G)

def pairRate {N : Channel X Y d} (p : ProbDist L) (xs : List (Input L X)) : Rate :=
  (S p (block (first N) xs), xs.length * log2 d - S p (block (second N) xs))

def perUse (r : Rate) (n : ℕ) : Rate := (r.1 / n,r.2 / n)

structure MartonCoding (N : Channel X Y d) : Prop where
  coding : ∀ (A : Type) [Fintype A] (p : ProbDist A) (xs : List (Input A X))
    (u v w : Wire A) (r : Rate), 0 < xs.length → Register u → Register v → Register w →
    MartonRate p (block (first N) xs) (block (second N) xs) u v w r →
    perUse r xs.length ∈ capacity N

lemma marton_unit (p : ProbDist L) (h : EntropyLaws p) (x : Input L X)
    (u v w : Wire L) (r : Rate)
    (hr : MartonRate p (block (first N) [x]) (block (second N) [x]) u v w r) :
    MartonRate p (first N x) (second N x) u v w r := by
  have he (q a : Wire L) : cond p (a.pair (empty L)) q = cond p a q := by
    rw [cond,cond,h.assoc,h.right]
  simpa only [MartonRate,block,info,cmi,h.right,he] using hr

structure Achieve (a : Action N G) : Prop where
  entropy : ∀ (A : Type) [Fintype A] (p : ProbDist A), EntropyLaws p
  regs : ∀ (A : Type) [Fintype A] (p : ProbDist A), ProductRegisters p
  action : ∀ (A : Type) [Fintype A] (p : ProbDist A) (xs : List (Input A X)),
    OrbitEntropy p xs a
  marton : MartonCoding N

theorem achieve (h : Achieve a) (p : ProbDist L) (xs : List (Input L X)) (hx : 0 < xs.length) :
    perUse (pairRate (N:=N) p xs) xs.length ∈ capacity N ∧
    (xs.length = 1 → pairRate (N:=N) p xs ∈ marton N) := by
  let jointLaw := p.prod (ProbDist.uniform (α:=Choices G xs))
  let ys := shifted a xs
  let u := block (first N) ys
  let b := block (second N) ys
  let v : Wire (L × Choices G xs) := label Prod.snd
  have hu := register_first (N:=N) ys
  have hi : info jointLaw u v = 0 := by
    unfold u ys
    rw [shifted_first]
    exact (h.regs _ p).independent _ _
  have he : S jointLaw u = S p (block (first N) xs) := by
    unfold u ys
    rw [shifted_first]
    exact (h.regs _ p).left _ _
  have hv : info jointLaw v b = xs.length * log2 d - S p (block (second N) xs) :=
    congrArg₂ (· - ·) ((h.action _ p xs).total (sum_word a))
      ((h.action _ p xs).conditional (word_conjugate a) (word_unitary a))
  have hm := trivial_common jointLaw (h.entropy _ jointLaw) (h.regs _ jointLaw) u v b hu hi
  rw [he,hv] at hm
  have hs : ys.length = xs.length := shifted_length a xs
  constructor
  · have ht := h.marton.coding _ jointLaw ys u v (empty _) (pairRate (N:=N) p xs)
      (by rw [hs]; exact hx) hu (.basic _) (.basic _) hm
    rwa [hs] at ht
  intro hn
  have hn' := hs.trans hn
  obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp hn'
  have hm' : MartonRate jointLaw (block (first N) ys) (block (second N) ys) u v (empty _)
      (pairRate (N:=N) p xs) := hm
  rw [hz] at hm'
  exact subset_closure ⟨_,_,jointLaw,z,u,v,empty _,hu,.basic _,.basic _,
    marton_unit jointLaw (h.entropy _ jointLaw) z u v _ _ hm'⟩

end CQ

open Lean in
run_cmd do
  for n in #[``CQ.achieve] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
