import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.GeneralMac
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Exhaustion
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Filter Topology Decode Strategy
open scoped Classical

namespace GeneralChannel

/-- Input word realized by a causal strategy tree given an echo word. -/
def execInput {Z X : Type} {n : ℕ} (k : Strat Z X n) (z : Fin n → Z) : Fin n → X :=
  fun i => k i (fun j => z ⟨j.1, j.2.trans i.2⟩)

/-- Operational blocklength-n code for a general two-user ISAC MAC with receiver CSI
(Section II-A): uniform independent messages, strictly causal deterministic encoders,
receiver decoder with CSI (Y^n, S^n), and post-block state estimators depending on
(M_j, X_j^n, Z_j^n). -/
def realizes (C : GeneralChannel) (n : ℕ) (r s δ ε e : ℝ) : Prop :=
  0 ≤ e ∧
  ∃ (f₁ : Mail r n → Strat C.Z₁ C.X₁ n)
    (f₂ : Mail s n → Strat C.Z₂ C.X₂ n)
    (ψ : (Fin n → C.Y) × (Fin n → C.S) → Mail r n × Mail s n)
    (h₁ : Mail r n → (Fin n → C.X₁) → (Fin n → C.Z₁) → (Fin n → C.S₁))
    (h₂ : Mail s n → (Fin n → C.X₂) → (Fin n → C.Z₂) → (Fin n → C.S₂)),
    mistake ProbDist.uniform ProbDist.uniform f₁ f₂
      (fun p => (C.trajDist p.1 p.2).map (fun t => (t.2.1, t.1))) ψ = e ∧
    (∑ m₁ : Mail r n, (ProbDist.uniform : ProbDist (Mail r n)).pmf m₁ *
      ∑ m₂ : Mail s n, (ProbDist.uniform : ProbDist (Mail s n)).pmf m₂ *
        ∑ t : Traj C n, (C.trajDist (f₁ m₁) (f₂ m₂)).pmf t *
          ((∑ i : Fin n, C.d₁ (t.1 i) (h₁ m₁ (execInput (f₁ m₁) t.2.2.1) t.2.2.1 i)) / (n : ℝ))) ≤ δ ∧
    (∑ m₂ : Mail s n, (ProbDist.uniform : ProbDist (Mail s n)).pmf m₂ *
      ∑ m₁ : Mail r n, (ProbDist.uniform : ProbDist (Mail r n)).pmf m₁ *
        ∑ t : Traj C n, (C.trajDist (f₁ m₁) (f₂ m₂)).pmf t *
          ((∑ i : Fin n, C.d₂ (t.1 i) (h₂ m₂ (execInput (f₂ m₂) t.2.2.2) t.2.2.2 i)) / (n : ℝ))) ≤ ε

/-- Achievable rate-distortion tuple for a general two-user ISAC MAC. -/
def achievable (C : GeneralChannel) (x : Point) : Prop :=
  0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2 ∧
  ∃ δ ε e : ℕ → ℝ,
    Tendsto δ atTop (𝓝 x.2.2.1) ∧
    Tendsto ε atTop (𝓝 x.2.2.2) ∧
    Tendsto e atTop (𝓝 0) ∧
    ∀ i : ℕ, C.realizes (i + 1) x.1 x.2.1 (δ i) (ε i) (e i)

/-- Capacity-distortion region C_ISAC of a general two-user ISAC MAC. -/
def capacity (C : GeneralChannel) : Set Point := closure {x | C.achievable x}

theorem realizes_iff_experiment (C : GeneralChannel) (n : ℕ) (r s δ ε e : ℝ) :
    C.realizes n r s δ ε e ↔ (C.experiment n).realizes n r s δ ε e := by
  constructor
  · rintro ⟨he0, f₁, f₂, ψ, h₁, h₂, herr, hd₁, hd₂⟩
    refine ⟨he0, f₁, f₂, ψ,
      fun m₁ z₁ => h₁ m₁ (execInput (f₁ m₁) z₁) z₁,
      fun m₂ z₂ => h₂ m₂ (execInput (f₂ m₂) z₂) z₂,
      herr, ?_, ?_⟩
    · simpa [risk, experiment, mul_sum, mul_assoc] using hd₁
    · simpa [risk, experiment, mul_sum, mul_assoc] using hd₂
  · rintro ⟨he0, u, v, d, a, b, herr, hd₁, hd₂⟩
    refine ⟨he0, u, v, d, fun m₁ _ z₁ => a m₁ z₁, fun m₂ _ z₂ => b m₂ z₂, herr, ?_, ?_⟩
    · simpa [risk, experiment, mul_sum, mul_assoc] using hd₁
    · simpa [risk, experiment, mul_sum, mul_assoc] using hd₂

theorem capacity_eq_operational (C : GeneralChannel) :
    C.capacity = Strategy.operational C.experiment := by
  unfold capacity achievable Strategy.operational
  simp only [realizes_iff_experiment]

end GeneralChannel

open Lean in
run_cmd do
  for n in #[``GeneralChannel.realizes, ``GeneralChannel.achievable,
      ``GeneralChannel.capacity, ``GeneralChannel.realizes_iff_experiment,
      ``GeneralChannel.capacity_eq_operational] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
