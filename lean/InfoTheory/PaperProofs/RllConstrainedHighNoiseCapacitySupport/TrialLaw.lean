import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CountCompare

/-! Exact formulas for a binomial mass and parity tested on the
finite comparison law. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter
noncomputable section

lemma trial_none (q : ℝ) (n : ℕ) : trialTest q n (fun _ => False) = 0 := by
  induction n with
  | zero => simp [trialTest]
  | succ n ih => simp [trialTest,Function.comp_def,ih]

lemma trial_zero (q : ℝ) (n : ℕ) : trialTest q n (fun k => k = 0) = (1-q)^n := by
  induction n with
  | zero => simp [trialTest]
  | succ n ih =>
    rw [trialTest,ih,pow_succ]
    simp [Function.comp_def,trial_none,mul_comm]

lemma trial_atom {q : ℝ} (hq : q < 1) (n j : ℕ) :
    trialTest q n (fun k => k = j) = (1-q)^n*((n.choose j:ℝ)*(q/(1-q))^j) := by
  have hp := sub_pos.mpr hq
  induction n generalizing j with
  | zero => cases j <;> simp [trialTest]
  | succ n ih =>
    cases j with
    | zero => simp [trial_zero]
    | succ j =>
      rw [trialTest,ih]
      have he : (fun k => k = j+1) ∘ Nat.succ = (fun k => k = j) := by
        ext; simp
      rw [he,ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ,pow_succ]
      field_simp
      ring

lemma trial_parity (q : ℝ) (n : ℕ) :
    trialTest q n (fun j => Even j)-trialTest q n (fun j => Odd j) = (1-2*q)^n := by
  induction n with
  | zero => simp [trialTest]
  | succ n ih =>
    have he : Even ∘ Nat.succ = Odd := by ext; simp [Nat.even_add_one]
    have ho : Odd ∘ Nat.succ = Even := by ext; simp [Nat.odd_add_one]
    rw [trialTest,trialTest,he,ho,pow_succ,← ih]
    ring

end
run_cmd do
  for result in #[``trial_none, ``trial_zero, ``trial_atom, ``trial_parity] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
