import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Dependence
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Identity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
namespace Chain
variable {n : ℕ} {h : Finset (Fin n) → ℝ} {A B C D : Finset (Fin n)}

open InfoTheory.Known.Certificates.IndexCodingSingleLetter
variable {m t : ℕ} {G : IndexCodingInstance n} {H : IndexCodingInstance m}

theorem agree (hd : Derive G A B) {I : Finset (TupleOf n t)}
    (hs : Stable G I) {x y : TupleOf n t} (hx : x ∈ I) (hy : y ∈ I)
    (he : ∀ i ∈ A, x i = y i) : ∀ j ∈ B, x j = y j := by
  induction hd with
  | subset h => exact fun i hi => he i (h hi)
  | localEdge h => exact fun i hi => hs i x hx y hy fun j hj => he j (h i hi j hj)
  | trans _ _ h1 h2 => exact h2 (h1 he)
  | pair _ _ h1 h2 =>
    intro j hj
    exact (mem_union.mp hj).elim (h1 he j) (h2 he j)

/-- Forgetting relays preserves the size of any stable set when the
retained fragments determine every other fragment. -/
theorem project_stable (f : Fin m → Fin n)
    (hall : Derive G (univ.image f) univ)
    (hseen : ∀ i, Derive G ((univ.filter (H.sideInfo i)).image f) {f i}) (t : ℕ) :
    alpha G t ≤ alpha H t := by
  let I := maximumSet G (Word t)
  let p : TupleOf n t → TupleOf m t := fun x => x ∘ f
  have hs := maximum_stable G (Word t)
  have hi : Set.InjOn p (↑I) := by
    intro x hx y hy he
    have he' : ∀ i ∈ univ.image f, x i = y i := by
      intro i h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact congrFun he j
    exact funext fun i => agree hall hs hx hy he' i (mem_univ _)
  have hp : Stable H (I.image p) := by
    intro i x hx y hy h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    refine agree (hseen i) hs ha hb ?_ (f i) (mem_singleton_self _)
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact h k (mem_filter.mp hk).2
  have hh := hp.bound
  rw [card_image_iff.mpr hi] at hh
  exact hh

end Chain

open Lean in
run_cmd do
  for n in #[``Chain.agree, ``Chain.project_stable] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
