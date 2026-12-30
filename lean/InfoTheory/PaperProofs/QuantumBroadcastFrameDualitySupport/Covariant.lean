import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.ActionUnitary

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace CQ
open scoped Matrix
variable {G L X Y : Type} {d : ℕ} [Fintype G] [Nonempty G] [Fintype L] [Fintype Y]
variable {N : Channel X Y d} (a : Action N G)

abbrev Choices (G : Type) (xs : List (Input L X)) := Fin xs.length → G

def shifted (xs : List (Input L X)) : List (Input (L × Choices G xs) X) :=
  List.ofFn fun i lg => a.shift (lg.2 i) (xs.get i lg.1)

lemma shifted_length (xs : List (Input L X)) : (shifted a xs).length = xs.length := by
  simp [shifted]

lemma shifted_first (xs : List (Input L X)) :
    block (first N) (shifted a xs) = (block (first N) xs).pull Prod.fst := by
  have hp {K : Type} (f : K → L) (ys : List (Input L X)) :
      block (first N) (ys.map fun y => y ∘ f) = (block (first N) ys).pull f := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons,block,ih]
      rfl
  have h (ks js : List (Input (L × Choices G xs) X))
      (he : ks.map (first N) = js.map (first N)) : block (first N) ks = block (first N) js := by
    induction ks generalizing js with
    | nil => cases js <;> simp_all [block]
    | cons x ks ih =>
      cases js with
      | nil => simp at he
      | cons z js =>
        simp only [List.map_cons,List.cons.injEq] at he
        rw [block,block,he.1,ih js he.2]
  rw [← hp]
  apply h
  unfold shifted
  rw [List.map_ofFn,List.map_map,← List.ofFn_getElem_eq_map]
  congr 1
  funext i
  unfold first
  apply congrArg label
  funext l
  exact a.fixed _ _

lemma register_first (xs : List (Input L X)) : Register (block (first N) xs) := by
  induction xs with
  | nil => exact .basic _
  | cons x xs ih => exact .pair (.basic _) ih

/-- The conditional receiver formula uses unitary invariance in each flag.
The output formula uses the maximally mixed state after averaging. -/
structure OrbitEntropy (p : ProbDist L) (xs : List (Input L X)) (a : Action N G) : Prop where
  conditional :
    (∀ (g : Choices G xs) (x : Fin xs.length → X),
      word (N:=N) (act a g x) = wordOp a g * word (N:=N) x * (wordOp a g)ᴴ) →
    (∀ g : Choices G xs, (wordOp a g)ᴴ * wordOp a g = 1) →
    cond (p.prod ProbDist.uniform) (block (second N) (shifted a xs)) (label Prod.snd) =
      S p (block (second N) xs)
  total :
    (∀ x : Fin xs.length → X, ∑ g : Choices G xs, word (N:=N) (act a g x) =
      ((Fintype.card G : ℂ)/d)^xs.length • (1 : Matrix (Fin xs.length → Fin d) (Fin xs.length → Fin d) ℂ)) →
    S (p.prod ProbDist.uniform) (block (second N) (shifted a xs)) = xs.length * log2 d

structure ProductRegisters (p : ProbDist L) : Prop where
  nonneg : ∀ a : Wire L, 0 ≤ S p a
  fixed : ∀ a : Wire L, Register a → cond p a a = 0
  drop : ∀ a b : Wire L, cond p a ((empty L).pair b) = cond p a b
  left : ∀ (I : Type) [Fintype I] [Nonempty I] (a : Wire L),
    S (p.prod (ProbDist.uniform (α:=I))) (a.pull Prod.fst) = S p a
  independent : ∀ (I : Type) [Fintype I] [Nonempty I] (a : Wire L),
    info (p.prod (ProbDist.uniform (α:=I))) (a.pull Prod.fst) (label Prod.snd) = 0

lemma trivial_common (p : ProbDist L) (h : EntropyLaws p) (k : ProductRegisters p)
    (u v b : Wire L) (hu : Register u) (hi : info p u v = 0) :
    MartonRate p u b u v (empty L) (S p u,info p v b) := by
  have hv : 0 ≤ info p v b := by
    unfold info cond
    linarith only [h.subadd v b]
  have h₀ (c : Wire L) : cond p c (empty L) = S p c := by
    simp [cond,h.unit,h.empty_zero]
  have h₁ (c : Wire L) : info p (empty L) c = 0 := by simp [info,h₀]
  refine ⟨k.nonneg _,hv,?_,?_,?_⟩
  · simp [info,k.drop,k.fixed u hu]
  · simp [info,k.drop]
  simp only [h₁,min_self,cmi,h₀,k.drop,k.fixed u hu]
  unfold info at hi ⊢
  linarith

end CQ

open Lean in
run_cmd do
  for n in #[``CQ.shifted_first, ``CQ.trivial_common] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
