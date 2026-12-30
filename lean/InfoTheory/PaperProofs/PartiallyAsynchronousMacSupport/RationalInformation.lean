import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.ComputeLog

/-! Executable rational evaluation of finite-alphabet entropy and mutual information. -/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

open InfoTheory.PaperProofs.Dmbc (approxTerm approxTerm_error)

/-- The rational entropy approximation has one bit of error per `n` units of precision. -/
def rationalEntropyApprox (n : ℕ) {A : Type*} [Fintype A] (p : A → ℚ) : ℚ :=
  ∑ a, approxTerm ((Fintype.card A + 1) * n) (p a)

theorem rationalEntropyApprox_error {A : Type*} [Fintype A] {p : A → ℚ}
    (P : ProbDist A) (hp : ∀ a, (p a : ℝ) = P.pmf a) {n : ℕ} (hn : 0 < n) :
    |(rationalEntropyApprox n p : ℝ) - shannonEntropy P| ≤ 1 / (n : ℝ) := by
  classical
  let budget := (Fintype.card A + 1) * n
  have hbudget : 0 < budget := Nat.mul_pos (Nat.succ_pos _) hn
  have hterm (a : A) :
      |(approxTerm budget (p a) : ℝ) - negPLogP (P.pmf a)| ≤ 1 / (budget : ℝ) := by
    have hupper : P.pmf a ≤ 1 := by
      rw [← P.sum_one]
      exact Finset.single_le_sum (fun i _ => P.nonneg i) (Finset.mem_univ a)
    have hp0 : 0 ≤ p a := by
      exact_mod_cast (show 0 ≤ (p a : ℝ) by rw [hp a]; exact P.nonneg a)
    have hp1 : p a ≤ 1 := by
      exact_mod_cast (show (p a : ℝ) ≤ 1 by rw [hp a]; exact hupper)
    rw [← hp a]
    exact approxTerm_error hp0 hp1 hbudget
  simp only [rationalEntropyApprox, Rat.cast_sum, shannonEntropy, ← Finset.sum_sub_distrib]
  change |∑ a, ((approxTerm budget (p a) : ℝ) - negPLogP (P.pmf a))| ≤ 1 / (n : ℝ)
  calc
    _ ≤ ∑ a, |(approxTerm budget (p a) : ℝ) - negPLogP (P.pmf a)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ (Fintype.card A : ℝ) * (1 / (budget : ℝ)) := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun a _ => hterm a)
    _ ≤ _ := by
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have hc : (0 : ℝ) < (Fintype.card A : ℝ) + 1 := by positivity
      dsimp [budget]
      push_cast
      rw [mul_one_div]
      exact (div_le_div_iff₀ (mul_pos hc hnR) hnR).2 (by nlinarith)

/-- Push a rational mass table forward without passing through real arithmetic. -/
def rationalMarginal {A B : Type*} [Fintype A] [DecidableEq B]
    (p : A → ℚ) (f : A → B) (b : B) : ℚ :=
  ∑ a, if f a = b then p a else 0

theorem rationalMarginal_cast {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    {p : A → ℚ} (P : ProbDist A) (hp : ∀ a, (p a : ℝ) = P.pmf a) (f : A → B) (b : B) :
    (rationalMarginal p f b : ℝ) = (P.map f).pmf b := by
  unfold rationalMarginal ProbDist.map
  simp only [Rat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : f a = b <;> simp [h, hp a]

/-- Rational evaluation of joint mutual information, with three entropy calls. -/
def rationalMutualInfoApprox (n : ℕ) {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℚ) : ℚ :=
  rationalEntropyApprox n (fun a => ∑ b, p (a, b)) +
    rationalEntropyApprox n (fun b => ∑ a, p (a, b)) - rationalEntropyApprox n p

theorem rationalMutualInfoApprox_error {A B : Type*} [Fintype A] [Fintype B]
    {p : A × B → ℚ} (P : ProbDist (A × B))
    (hp : ∀ a, (p a : ℝ) = P.pmf a) {n : ℕ} (hn : 0 < n) :
    |(rationalMutualInfoApprox n p : ℝ) - mutualInfo P| ≤ 3 * (1 / (n : ℝ)) := by
  have hfst (a : A) : ((∑ b, p (a, b) : ℚ) : ℝ) = P.fst.pmf a := by
    simp [Rat.cast_sum, ProbDist.fst, hp]
  have hsnd (b : B) : ((∑ a, p (a, b) : ℚ) : ℝ) = P.snd.pmf b := by
    simp [Rat.cast_sum, ProbDist.snd, hp]
  have h₁ := abs_le.mp (rationalEntropyApprox_error P.fst hfst hn)
  have h₂ := abs_le.mp (rationalEntropyApprox_error P.snd hsnd hn)
  have h₃ := abs_le.mp (rationalEntropyApprox_error P hp hn)
  simp only [rationalMutualInfoApprox, Rat.cast_sub, Rat.cast_add, mutualInfo, abs_le]
  exact ⟨by linarith only [h₁.1, h₂.1, h₃.2], by linarith only [h₁.2, h₂.2, h₃.1]⟩

/-- Rational evaluation of conditional mutual information from a triple mass table. -/
def rationalCondMutualInfoApprox (n : ℕ) {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (p : A × B × C → ℚ) : ℚ :=
  rationalEntropyApprox n (rationalMarginal p (fun a => (a.1, a.2.2))) +
    rationalEntropyApprox n (rationalMarginal p (fun a => (a.2.1, a.2.2))) -
    rationalEntropyApprox n p - rationalEntropyApprox n (rationalMarginal p (fun a => a.2.2))

theorem rationalCondMutualInfoApprox_error {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {p : A × B × C → ℚ} (P : ProbDist (A × B × C))
    (hp : ∀ a, (p a : ℝ) = P.pmf a) {n : ℕ} (hn : 0 < n) :
    |(rationalCondMutualInfoApprox n p : ℝ) - condMutualInfo P| ≤ 4 * (1 / (n : ℝ)) := by
  have h₁ := abs_le.mp (rationalEntropyApprox_error (P.map fun a => (a.1, a.2.2))
    (rationalMarginal_cast P hp _) hn)
  have h₂ := abs_le.mp (rationalEntropyApprox_error (P.map fun a => (a.2.1, a.2.2))
    (rationalMarginal_cast P hp _) hn)
  have h₃ := abs_le.mp (rationalEntropyApprox_error P hp hn)
  have h₄ := abs_le.mp (rationalEntropyApprox_error (P.map fun a => a.2.2)
    (rationalMarginal_cast P hp _) hn)
  simp only [rationalCondMutualInfoApprox, Rat.cast_sub, Rat.cast_add, condMutualInfo, abs_le]
  exact ⟨by linarith only [h₁.1, h₂.1, h₃.2, h₄.2], by linarith only [h₁.2, h₂.2, h₃.1, h₄.1]⟩

run_cmd do
  for decl in #[``rationalEntropyApprox_error, ``rationalMarginal_cast,
      ``rationalMutualInfoApprox_error, ``rationalCondMutualInfoApprox_error] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
