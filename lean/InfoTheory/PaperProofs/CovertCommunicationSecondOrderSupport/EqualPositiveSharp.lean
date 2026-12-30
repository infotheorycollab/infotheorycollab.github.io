import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ModerateTestingConverse

/-! Theorem 3(1). Positive warden variance at equal divergence, exact operating constraints and one-sided rate classes. Both the lower bound and its attaining sequence are unconditional. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem equalPositive_sharp (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (he : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hv : 0 < binaryVariance W) {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    {g : FixedKeyMetric} (hg : g.valid δ) :
    let A := g.shift δ / √(chiSqDivergence (dmcRow W true) (dmcRow W false))
    let D := klNats (dmcRow B true) (dmcRow B false)
    let V := binaryVariance B
    let ok := fun n M K => fixedKeyMeasure B W ε n (g.allowed δ (iidDist (dmcRow W false) n)) M K
    let s := fun n : ℕ => (n:ℝ)^(1/4:ℝ) * √(log n)
    ∀ a ∈ Set.Icc (0:ℝ) (1/4),
      let C := √(g.exponent a)*√(A*binaryVariance W)
      (∀ M K : ℕ → ℕ, (∀ᶠ n in atTop, ok n (M n) (K n)) → fixedKeyOptimal A D V ε a M →
        (C : EReal) ≤ liminf (fun n => ((log (K n)/s n : ℝ) : EReal)) atTop) ∧
      ∃ M K : ℕ → ℕ, (∀ᶠ n in atTop, ok n (M n) (K n)) ∧ fixedKeyOptimal A D V ε a M ∧
        Tendsto (fun n => log (K n)/s n) atTop (𝓝 C) := by
  intro A D V ok s a ha C
  refine ⟨?_,equalPositive_achievable B W hb hw hne hD he hv hε hε' hg a ha⟩
  cases g with
  | kl => exact equalPositive_kl_converse B W hb hw hne hD he hv hε hε' hg a ha
  | test m => exact equalPositive_testing_converse B W hb hw hne hD he hv hε hε' (m := m) hg a ha

end
open Lean in
run_cmd do
  for decl in [``equalPositive_sharp] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
