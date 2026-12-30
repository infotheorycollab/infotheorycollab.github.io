import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiTestingConverse

/-! Theorem 1, eventual testing upper bound for arbitrary positive sizes. -/

open InfoTheory InfoTheory.Bridge Real Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped InnerProductSpace Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

universe u v
variable {Y : Type u} [Fintype Y] {I : Type*} {Z : Type v} [Fintype I] [DecidableEq I]
  [Fintype Z] [DecidableEq Z]

theorem multiTesting_upper [Nonempty I] (P : Option I → ProbDist Y) (Q : Option I → ProbDist Z)
    (hP : ∀ y, 0 < (P none).pmf y)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) {C : ℝ} (hc : 0 < C)
    (hBE : PetrovIndependentRows.{u} C)
    {Cz : ℝ} (hZ : 0 < Cz) (hBEZ : PetrovIndependentRows.{v} Cz) (t : ℝ)
    (H : Submodule ℝ (EuclideanSpace ℝ Z))
    (hG : ∀ z, multiWardenEval (Q none) z ∈ H) (u : I → H)
    (hu : ∀ i, multiWardenU (Q none) (Q (some i)) = (u i : EuclideanSpace ℝ Z))
    (hI : ∀ t g : H, multiWardenCov (Q none) (multiWardenEval (Q none)) t g = ⟪t,g⟫_ℝ)
    (g : H) (hg : ‖g‖ = 1)
    {c L : ℝ} (hpos : 0 < c) (hL : 0 < L) {B η : ℝ} (hη : 0 < η)
    (hgeom : ProjectionGeometry u (fun i => klNats (P (some i)) (P none)))
    (hsup : ∀ b : I → ℝ, (∀ i, 0 ≤ b i) →
      c * objective (fun i => trueRowMean (P none) (P (some i))) b ≤ ⟪g,mix u b⟫_ℝ)
    (hB : ∀ b ∈ compositionFace u (fun i => trueRowMean (P none) (P (some i))) c g (c*L),
      gaussQinv (1-ε) * √(objective (fun i => trueRowVar (P none) (P (some i))) b) ≤ B)
    : ∀ᶠ n : ℕ in atTop, ∀ (M K : ℕ)
      (enc : Fin (K+1) → Fin (M+1) → Fin n → Option I)
      (dec : Fin (K+1) → (Fin n → Y) → Fin (M+1)),
      (∀ k m, (∑ y, if dec k y ≠ m then
        (trueWordLaw (P ∘ enc k m)).pmf y else 0) ≤ ε) →
      multiTestingCover (iidDist (Q none) n) (multiWardenMixture Q (Function.uncurry enc)) t (c*L) →
      log ((M+1:ℕ):ℝ) < L * √(n:ℝ) + (B+η) * (n:ℝ)^(1/4:ℝ) := by
  classical
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose n hn M K enc dec herr hcover hM using h
  have ht : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  exact multiTesting_no_sequence P Q hP he he' hc hBE hZ hBEZ t H hG u hu hI g hg hpos hL hη
    hgeom hsup hB ht (M := fun j => M j + 1) (K := fun j => K j + 1) enc dec
    (Eventually.of_forall herr) (Eventually.of_forall hM) (Eventually.of_forall hcover)

end

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``multiTesting_upper).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "multiTesting_upper depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
