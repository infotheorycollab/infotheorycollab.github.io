import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ThresholdReduction
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability
namespace Threshold

variable {M W : Type} [Primcodable M] [Primcodable W]
variable {accept : M → Prop} {trivial : W → Prop} {family : W → List M}

/-- The two promise problems on a uniformly indexed family of DAGs.
The pair encodes the strictly positive rational (p+1)/(q+1). -/
def Hard (a : M → ℝ) : Prop :=
  (¬ REPred fun m => 1 ≤ a m) ∧
  (¬ ComputablePred fun m => 1 ≤ a m) ∧
  ¬ ∃ b : M → ℕ × ℕ, Computable b ∧
    ∀ m, a m < 1 → ((b m).1+1:ℝ)/((b m).2+1:ℝ) ≤ 1-a m

lemma hard_of_family (hre : REPred trivial) (hu : ¬ ComputablePred trivial)
    (hc : Computable family) (hr : ∀ w, ¬ trivial w ↔ ∃ m ∈ family w, accept m)
    {a : M → ℝ} (ha : ∀ m, a m ≤ 1) (he : ∀ m, a m = 1 ↔ accept m)
    (hl : REPred fun x : M × ℕ => (x.2:ℝ)/(x.2+1:ℝ) < a x.1) : Hard a := by
  obtain ⟨h₁,h₂⟩ := threshold hre hu hc hr ha he
  exact ⟨h₁,h₂,no_rational_gap h₁ hl⟩

/-- A computable change of input description preserves both obstructions. -/
lemma hard_image {N : Type} [Primcodable N] {a : M → ℝ} {v : N → ℝ}
    (h : Hard a) {f : M → N} (hf : Computable f) (he : ∀ m, v (f m) = a m) :
    Hard v := by
  have hn : ¬ REPred fun n => 1 ≤ v n := by
    intro hr
    apply h.1
    exact (re_preimage hr hf).of_eq fun m => by rw [he]
  refine ⟨hn,fun h' => hn h'.to_re,?_⟩
  rintro ⟨b,hb,hg⟩
  apply h.2.2
  refine ⟨b ∘ f,hb.comp hf,fun m hm => ?_⟩
  simpa only [Function.comp_apply,he] using hg (f m) (by rwa [he])

/-- Uniform upper semicomputability suffices for the converse direction
of the computability equivalence. -/
lemma core_of_upper {a : M → ℝ} (ha : ∀ m, a m ≤ 1)
    (he : ∀ m, a m = 1 ↔ accept m) (hu : REPred fun m => a m < 1) :
    CoREPred accept := by
  apply hu.of_eq
  intro m
  rw [← he,lt_iff_le_and_ne]
  exact and_iff_right (ha m)

end Threshold

open Lean in
run_cmd do
  for n in #[``Threshold.hard_of_family, ``Threshold.hard_image, ``Threshold.core_of_upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
