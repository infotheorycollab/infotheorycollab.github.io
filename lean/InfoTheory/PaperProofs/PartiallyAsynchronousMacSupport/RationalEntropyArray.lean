import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RationalEntropyCode
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.RationalInformation

/-! The coded list evaluator agrees with rational evaluation of finite mass arrays. -/

open InfoTheory

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

open InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant (decodeBudgetRational)

theorem decode_codedEntropyApprox_ofFn {m n : ℕ} (hn : 0 < n) (p : Fin m → ℕ × ℕ)
    (hp : ∀ i, 0 < (p i).2 ∧ (p i).1 ≤ (p i).2) :
    decodeBudgetRational (codedEntropyApprox n (List.ofFn p)) =
      rationalEntropyApprox n (fun i => ((p i).1 : ℚ) / (p i).2) := by
  have hList : ∀ ab ∈ List.ofFn p, 0 < ab.2 ∧ ab.1 ≤ ab.2 := by
    intro ab hab
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hab
    exact hp i
  rw [decode_codedEntropyApprox n hn _ hList, List.map_ofFn, List.sum_ofFn]
  simp [rationalEntropyApprox]

theorem codedEntropyApprox_ofFn_error {m n : ℕ} (hn : 0 < n) (p : Fin m → ℕ × ℕ)
    (hp : ∀ i, 0 < (p i).2 ∧ (p i).1 ≤ (p i).2) (P : ProbDist (Fin m))
    (hcast : ∀ i, ((((p i).1 : ℚ) / (p i).2 : ℚ) : ℝ) = P.pmf i) :
    |(decodeBudgetRational (codedEntropyApprox n (List.ofFn p)) : ℝ) - shannonEntropy P| ≤
      1 / (n : ℝ) := by
  rw [decode_codedEntropyApprox_ofFn hn p hp]
  exact rationalEntropyApprox_error P hcast hn

run_cmd do
  for decl in #[``decode_codedEntropyApprox_ofFn, ``codedEntropyApprox_ofFn_error] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
