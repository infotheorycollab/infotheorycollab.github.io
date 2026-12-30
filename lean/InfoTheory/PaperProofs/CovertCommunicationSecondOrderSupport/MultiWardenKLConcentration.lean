import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellProjectionTail
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiWardenKLBudget

/-! Theorem 1, Step 3, Case A. Combining the projection lower tail with
the tilted product identity cancels the unknown longitudinal mean. -/

open InfoTheory InfoTheory.Bridge Finset Real Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped InnerProductSpace Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

universe u
variable {Y : Type u} [Fintype Y] {I Z : Type*} [Fintype I] [DecidableEq I]
  [Fintype Z] [DecidableEq Z]

/-- Simultaneous quantitative L¹ concentration of the longitudinal
projection and vanishing KL divergence to the tilted product law. -/
theorem multiWarden_kl_concentration (P : Option I → ProbDist Y) (Q : Option I → ProbDist Z)
    (hP : ∀ y, 0 < (P none).pmf y) (hQ : ∀ z, 0 < (Q none).pmf z)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) {C : ℝ} (hc : 0 < C)
    (hBE : PetrovIndependentRows.{u} C)
    (H : Submodule ℝ (EuclideanSpace ℝ Z)) (u : I → H)
    (hu : ∀ i, multiWardenU (Q none) (Q (some i)) = (u i : EuclideanSpace ℝ Z))
    (g : H) (hg : multiWardenCov (Q none) (multiWardenEval (Q none)) g g = 1)
    {c L : ℝ} (hpos : 0 < c) (hL : 0 < L) (D : ℝ)
    (hsup : ∀ b : I → ℝ, (∀ i, 0 ≤ b i) →
      c * objective (fun i => trueRowMean (P none) (P (some i))) b ≤ ⟪g,mix u b⟫_ℝ) :
    let s := c*L
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (M K : ℕ) [NeZero M] [NeZero K] (enc : Fin K → Fin M → Fin n → Option I)
        (dec : Fin K → (Fin n → Y) → Fin M),
        (∀ k j, (∑ y, if dec k y ≠ j then (trueWordLaw (P ∘ enc k j)).pmf y else 0) ≤ ε) →
        L * √(n:ℝ) + D * (n:ℝ)^(1/4:ℝ) ≤ log M →
        let X := Function.uncurry enc
        let W : ProbDist (Fin K × Fin M) := ProbDist.uniform
        let R := multiWardenMixture Q X
        let T := iidDist (multiWardenTilt (Q none) (multiWardenTiltScore (Q none) g s n)) n
        let a := fun p => ⟪g,multiWardenShift u (X p)⟫_ℝ
        klNats R (iidDist (Q none) n) ≤ s^2/2 →
        0 ≤ klNats R T ∧ s * finiteMean W (fun p => |a p - s|) + klNats R T ≤
          A / (n:ℝ)^(1/4:ℝ) + 2*s^2 / ((n:ℝ)+1)^2 + B/√(n:ℝ) := by
  intro s
  have hs : 0 < s := mul_pos hpos hL
  obtain ⟨A,hA,ha⟩ := multiProjection_tail P hP he he' hc hBE u g hpos hL.le D hsup
  obtain ⟨B,hB,hb⟩ := multiWarden_kl_budget Q hQ H u hu g hg hs
  refine ⟨2*s*A,B,by positivity,hB,?_⟩
  filter_upwards [ha,hb] with n hn hn'
  intro M K _ _ enc dec herr hM X W R T a hkl
  have h₁ : finiteMean W (fun p => |a p - s|) ≤
      finiteMean W a - s + 2*(A / (n:ℝ)^(1/4:ℝ)) + 2*s / ((n:ℝ)+1)^2 :=
    (hn M K enc dec herr hM).2
  have h₂ : 0 ≤ klNats R T ∧ klNats R T ≤ s*(s-finiteMean W a) + B/√(n:ℝ) :=
    (hn' (Fin K × Fin M) X hkl).2
  refine ⟨h₂.1,(add_le_add (mul_le_mul_of_nonneg_left h₁ hs.le) h₂.2).trans_eq ?_⟩
  ring

end

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``multiWarden_kl_concentration).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "multiWarden_kl_concentration depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
