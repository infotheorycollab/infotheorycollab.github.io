import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiWardenKLConverse

/-! Theorem 1, eventual KL upper bound for arbitrary positive sizes. -/

open InfoTheory InfoTheory.Bridge Real Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped InnerProductSpace Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

universe u
variable {Y : Type u} [Fintype Y] {I Z : Type*} [Fintype I] [DecidableEq I]
  [Fintype Z] [DecidableEq Z]

theorem multiWarden_kl_upper [Nonempty I] (P : Option I → ProbDist Y) (Q : Option I → ProbDist Z)
    (hP : ∀ y, 0 < (P none).pmf y) (hQ : ∀ z, 0 < (Q none).pmf z)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) {C : ℝ} (hc : 0 < C)
    (hBE : PetrovIndependentRows.{u} C)
    (H : Submodule ℝ (EuclideanSpace ℝ Z)) (u : I → H)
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
      klNats (multiWardenMixture Q (Function.uncurry enc)) (iidDist (Q none) n) ≤ (c*L)^2/2 →
      log ((M+1:ℕ):ℝ) < L * √(n:ℝ) + (B+η) * (n:ℝ)^(1/4:ℝ) := by
  classical
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose n hn M K enc dec herr hkl hM using h
  have ht : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  exact multiWarden_kl_no_sequence P Q hP hQ he he' hc hBE H u hu hI g hg hpos hL hη
    hgeom hsup hB ht (M := fun j => M j + 1) (K := fun j => K j + 1) enc dec
    (Eventually.of_forall herr) (Eventually.of_forall hM) (Eventually.of_forall hkl)

end

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``multiWarden_kl_upper).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "multiWarden_kl_upper depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
