import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedLower
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedSlope

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


def bit (z : ZMod 2) : ℝ := bitWt1 z

lemma bit_Z (θ : ℝ) : Z bit θ = 1 + tilt θ := by
  have hu : (Finset.univ : Finset (ZMod 2)) = {0,1} := by
    symm
    exact Finset.eq_univ_of_card _ (by simp [ZMod.card])
  simp [Z,hu,bit,bitWt1,tilt]

lemma binary_support {x : ℝ} (hx : x ∈ Ioc (0:ℝ) (1/2)) (θ : ℝ) (ht : 0 ≤ θ) :
    log 2 * h x ≤ log (Z bit θ) + θ*x := by
  have hh := tangent_le hx (logistic_mem ht)
  rw [tangent,threshold,log_logistic,odds_logistic,c] at hh
  rw [bit_Z]
  have := ln2
  field_simp at hh
  linarith

lemma binary_volume {x δ : ℝ} (hx : x ∈ Ioc (0:ℝ) (1/2)) (hd : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (I : Type) [Fintype I], B ≤ (Fintype.card I : ℝ) →
      ∀ t : ℝ, (Fintype.card I : ℝ)*x ≤ t →
      exp ((Fintype.card I : ℝ)*(log 2*h x-δ))/2 ≤ ((ball I bit t).card : ℝ) :=
  tilted_lower bit (fun _ => Nat.cast_nonneg _) ⟨0,by simp [bit,bitWt1]⟩ hx.1 hd
    (binary_support hx)


open Lean in
run_cmd do
  for n in #[``bit_Z, ``binary_support, ``binary_volume] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
