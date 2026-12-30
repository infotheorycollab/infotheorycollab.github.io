import Mathlib.Tactic
import InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport.Defs

/-! Scalar facts for passive binary-symmetric feedback. -/
namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

def bscCascade (q δ : ℝ) : ℝ := q * (1-δ) + (1-q) * δ

noncomputable def echoDegradation (q q' : ℝ) : ℝ := (q'-q)/(1-2*q)

/-- Exact crossover and admissible parameter range for feedback degradation. -/
theorem echo_degradation {q q' : ℝ} (_hq : 0 ≤ q) (hqq : q ≤ q') (hq' : q' ≤ 1/2)
    (hqhalf : q < 1/2) :
    let δ := echoDegradation q q'
    0 ≤ δ ∧ δ ≤ 1/2 ∧ bscCascade q δ = q' := by
  dsimp only
  have hd : 0 < 1-2*q := by linarith
  constructor
  · exact div_nonneg (sub_nonneg.mpr hqq) hd.le
  constructor
  · unfold echoDegradation
    apply (div_le_iff₀ hd).2
    linarith
  · unfold bscCascade echoDegradation
    have h : q * (1 - (q' - q) / (1 - 2*q)) + (1-q) * ((q' - q) / (1 - 2*q)) =
        q + (1-2*q) * ((q' - q) / (1-2*q)) := by ring
    rw [h, mul_comm (1-2*q), div_mul_cancel₀ _ (ne_of_gt hd)]
    ring

/-- Independent binary draws disagree with probability at most one half. -/
theorem independent_binary_disagreement {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    0 ≤ 2*θ*(1-θ) ∧ 2*θ*(1-θ) ≤ 1/2 := by
  constructor
  · positivity
  · nlinarith [sq_nonneg (θ - 1/2)]

/-- Conditioning on distinct messages yields the arbitrary-prior disagreement bound. -/
theorem distinct_message_disagreement_bound {s a b : ℝ} (hs : 0 ≤ s) (hs' : s < 1)
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : (1-s)*a + s*b ≤ 1/2) :
    a ≤ 1/(2*(1-s)) := by
  have hd : 0 < 2*(1-s) := by linarith
  apply (le_div_iff₀ hd).2
  have hp : 0 ≤ s*b := mul_nonneg hs hb
  nlinarith

open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport

/-- The joint path law with strictly causal encoder and independent per-use
forward and feedback noises, after summing over the echo history. -/
noncomputable def noisyOutputProb {m n : ℕ} (p q : ℝ) (enc : FeedbackEncoder m n)
    (i : Fin m) (y : Fin n → Bool) : ℝ :=
  ∑ z : Fin n → Bool,
    (∏ t : Fin n, (if y t = enc t i (prefixOf z t) then 1-p else p) *
      (if z t = y t then 1-q else q))

/-- At zero echo noise this is exactly the existing noiseless path law. -/
theorem noisyOutputProb_zero {m n : ℕ} (p : ℝ) (enc : FeedbackEncoder m n)
    (i : Fin m) (y : Fin n → Bool) : noisyOutputProb p 0 enc i y = bscProb p enc i y := by
  classical
  unfold noisyOutputProb bscProb
  rw [Finset.sum_eq_single y]
  · simp
  · intro z _ hzy
    have h : ∃ t, z t ≠ y t := by
      by_contra! hz
      exact hzy (funext hz)
    obtain ⟨t,ht⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ t)
    simp [ht]
  · simp

/-- Uniform-message average error for the noisy feedback path law. -/
noncomputable def noisyAvgError {m n : ℕ} (p q : ℝ) (enc : FeedbackEncoder m n)
    (dec : Decoder m n) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, ∑ y : Fin n → Bool,
    if dec y ≠ i then noisyOutputProb p q enc i y else 0

/-- The minimum over deterministic causal codes in the noisy model. -/
noncomputable def noisyMinError (p q : ℝ) (n m : ℕ) : ℝ :=
  sInf { e : ℝ | ∃ (enc : FeedbackEncoder m n) (dec : Decoder m n),
    e = noisyAvgError p q enc dec }

/-- The finite-blocklength noisy model reduces exactly to noiseless average error. -/
theorem noisyAvgError_zero {m n : ℕ} (p : ℝ) (enc : FeedbackEncoder m n)
    (dec : Decoder m n) : noisyAvgError p 0 enc dec = avgErrorProb p enc dec := by
  simp [noisyAvgError, avgErrorProb, noisyOutputProb_zero]

theorem noisyMinError_zero (p : ℝ) (n m : ℕ) :
    noisyMinError p 0 n m = minAvgErrorProb p n m := by
  simp [noisyMinError, minAvgErrorProb, noisyAvgError_zero]

/-- One innovation with crossover `p`, represented by a Boolean flip. -/
def flipWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

/-- Two causal uses: the second input copies the first echo. -/
def firstEcho (n₁ v₁ : Bool) : Bool := xor n₁ v₁
def secondOutput (n₁ n₂ v₁ : Bool) : Bool := xor (firstEcho n₁ v₁) n₂

/-- A concrete adaptive code: at forward crossover 1/4 and feedback crossover
1/2 the first echo and second output are not independent. -/
theorem adaptive_echo_not_independent :
    (∑ n₁ : Bool, ∑ n₂ : Bool, ∑ v₁ : Bool,
      if firstEcho n₁ v₁ = false ∧ secondOutput n₁ n₂ v₁ = false then
        flipWeight (1/4) n₁ * flipWeight (1/4) n₂ * flipWeight (1/2) v₁ else 0) = (3/8 : ℝ) ∧
    (∑ n₁ : Bool, ∑ n₂ : Bool, ∑ v₁ : Bool,
      if firstEcho n₁ v₁ = false then
        flipWeight (1/4) n₁ * flipWeight (1/4) n₂ * flipWeight (1/2) v₁ else 0) = (1/2 : ℝ) ∧
    (∑ n₁ : Bool, ∑ n₂ : Bool, ∑ v₁ : Bool,
      if secondOutput n₁ n₂ v₁ = false then
        flipWeight (1/4) n₁ * flipWeight (1/4) n₂ * flipWeight (1/2) v₁ else 0) = (1/2 : ℝ) := by
  norm_num [Fintype.sum_bool, firstEcho, secondOutput, flipWeight, Bool.xor]

/-- Past feedback noise is also correlated with future outputs at positive
feedback noise; all exogenous innovations remain mutually independent. -/
theorem adaptive_noise_not_independent :
    (∑ n₁ : Bool, ∑ n₂ : Bool, ∑ v₁ : Bool,
      if v₁ = false ∧ secondOutput n₁ n₂ v₁ = false then
        flipWeight (1/4) n₁ * flipWeight (1/4) n₂ * flipWeight (1/4) v₁ else 0) = (15/32 : ℝ) ∧
    (∑ n₁ : Bool, ∑ n₂ : Bool, ∑ v₁ : Bool,
      if v₁ = false then
        flipWeight (1/4) n₁ * flipWeight (1/4) n₂ * flipWeight (1/4) v₁ else 0) = (3/4 : ℝ) ∧
    (∑ n₁ : Bool, ∑ n₂ : Bool, ∑ v₁ : Bool,
      if secondOutput n₁ n₂ v₁ = false then
        flipWeight (1/4) n₁ * flipWeight (1/4) n₂ * flipWeight (1/4) v₁ else 0) = (9/16 : ℝ) := by
  norm_num [Fintype.sum_bool, firstEcho, secondOutput, flipWeight, Bool.xor]

open Lean Elab Command in
run_cmd do
  for result in #[``echo_degradation, ``independent_binary_disagreement,
      ``distinct_message_disagreement_bound, ``noisyOutputProb_zero, ``noisyAvgError_zero, ``noisyMinError_zero, ``adaptive_echo_not_independent, ``adaptive_noise_not_independent] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
