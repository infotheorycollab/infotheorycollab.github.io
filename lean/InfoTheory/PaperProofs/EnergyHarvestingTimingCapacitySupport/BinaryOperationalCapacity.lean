import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CausalTimingCapacity

/-! Operational coding model for the noiseless unit-battery binary
energy-harvesting channel in Tutuncuoglu et al. (2017), Eq. (1) and Definition 1. -/

noncomputable section

open scoped BigOperators
open Classical

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- Battery state before a slot whose index starts at zero. The input drains
the battery before the arrival at that slot. -/
def batteryBefore {n : ℕ} (arrivals sends : Fin n → Bool) : ℕ → Bool
  | 0 => false
  | t + 1 =>
      if ht : t < n then
        arrivals ⟨t, ht⟩ || (batteryBefore arrivals sends t && !(sends ⟨t, ht⟩))
      else batteryBefore arrivals sends t

/-- A length-`n` code for `M` messages when the sender observes only past
energy arrivals and the receiver observes the noiseless transmitted word. -/
structure BinaryEnergyHarvestingCode (n M : ℕ) where
  encode : Fin M → (Fin n → Bool) → Fin n → Bool
  decode : (Fin n → Bool) → Fin M
  causal : ∀ w arrivals arrivals' (t : Fin n),
    (∀ s : Fin n, s < t → arrivals s = arrivals' s) →
      encode w arrivals t = encode w arrivals' t
  feasible : ∀ w arrivals (t : Fin n),
    encode w arrivals t = true → batteryBefore arrivals (encode w arrivals) t = true

/-- Bernoulli-product probability of the arrival word. -/
def arrivalWordProb {n : ℕ} (q : ℝ) (arrivals : Fin n → Bool) : ℝ :=
  ∏ t, if arrivals t then q else 1 - q

/-- Average decoding error for a uniform message and independent Bernoulli
energy arrivals. -/
def BinaryEnergyHarvestingCode.errorProbability {n M : ℕ}
    (code : BinaryEnergyHarvestingCode n M) (q : ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ w : Fin M, ∑ arrivals : Fin n → Bool,
    if code.decode (code.encode w arrivals) = w then 0 else arrivalWordProb q arrivals

/-- Operational achievability in bits per slot with arbitrarily long codes
and vanishing average error. -/
def binaryEnergyHarvestingAchievable (q R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ (n M : ℕ) (code : BinaryEnergyHarvestingCode n M),
      N ≤ n ∧ 0 < n ∧ 0 < M ∧ code.errorProbability q ≤ ε ∧
        R - ε ≤ Real.log (M : ℝ) / ((n : ℝ) * Real.log 2)

/-- Operational Shannon capacity of the binary channel in bits per slot. -/
def binaryEnergyHarvestingCapacityBits (q : ℝ) : ℝ :=
  sSup {R : ℝ | binaryEnergyHarvestingAchievable q R}

/-- Tutuncuoglu, Ozel, Yener, and Ulukus (2017), Lemma 1 and Theorem 1
(Eq. (9), with the geometric availability indexed on positive integers).
This published coding theorem is used as a cited input. -/
def Tutuncuoglu2017TimingEquivalence : Prop :=
  ∀ {q : ℝ}, 0 < q → q < 1 →
    binaryEnergyHarvestingCapacityBits q = causalTimingCapacity q / Real.log 2

/-- Geometric availability and the causal timing reduction identify the
capacity of the binary channel with the schedule-law and flow capacities. -/
theorem binaryEnergyHarvestingCapacityBits_eq_capBits (citation : Tutuncuoglu2017TimingEquivalence)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    binaryEnergyHarvestingCapacityBits q = capBits q := by
  simpa only [capBits, causalTimingCapacity_eq_capNats hq0 hq1] using citation hq0 hq1

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``binaryEnergyHarvestingCapacityBits_eq_capBits
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "binaryEnergyHarvestingCapacityBits_eq_capBits depends on disallowed axioms: {extra}"
