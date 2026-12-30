import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.UnlayeredConverses

/-!
# Complements to Theorems 4 and 5

* The gap-closure percentage of Theorem 4.
* The threshold statement of Theorem 5(3) for circuit families with sublinearly many exceptional
  gates.
-/

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

open InfoTheory InfoTheory.Problems.VonNeumannNoisyCircuitThreshold Filter

lemma sqrt_mem_of_sq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ^ 2 ≤ c) (h2 : c ≤ b ^ 2) :
    a ≤ Real.sqrt c ∧ Real.sqrt c ≤ b :=
  ⟨Real.le_sqrt_of_sq_le h1, Real.sqrt_le_iff.mpr ⟨hb, h2⟩⟩

lemma one_div_two_sqrt_two : 1 / (2 * Real.sqrt 2) = Real.sqrt 2 / 4 := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  nlinarith

/-- The bound `3473/25000` closes `13.00%` (to the printed precision) of the gap between the
Evans--Schulman value `1/2 - 1/(2√2)` and the formula threshold `(3 - √7)/4`. -/
theorem k2_gap_closure :
    |((1 / 2 - 1 / (2 * Real.sqrt 2)) - 3473 / 25000) /
      ((1 / 2 - 1 / (2 * Real.sqrt 2)) - (3 - Real.sqrt 7) / 4) - 0.13| ≤ 0.00005 := by
  obtain ⟨a1, a2⟩ := sqrt_mem_of_sq (a := 1.41421356) (b := 1.41421357) (c := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b1, b2⟩ := sqrt_mem_of_sq (a := 2.6457513) (b := 2.6457514) (c := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [one_div_two_sqrt_two]
  have hpos : 0 < 1 / 2 - Real.sqrt 2 / 4 - (3 - Real.sqrt 7) / 4 := by linarith
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ hpos]; linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hpos]; linarith

/-- A circuit that computes parity with margin `ε₀` has squared sensitivity at least `4 n ε₀²`. -/
lemma parity_squaredSensitivity {n K G : ℕ} (C : BoolCircuit n K G) {δ ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hpar : ∀ x : Fin n → Bool,
      |circuitOutputProb C δ x - (if parityFn x then (1 : ℝ) else 0)| ≤ 1 / 2 - ε₀)
    (x₀ : Fin n → Bool) : (n : ℝ) * (4 * ε₀ ^ 2) ≤ squaredSensitivity C δ x₀ := by
  have hlow : ∀ i : Fin n,
      4 * ε₀ ^ 2 ≤ (circuitOutputProb C δ x₀ - circuitOutputProb C δ (flipInput x₀ i)) ^ 2 := by
    intro i
    have h0 := hpar x₀
    have h1 := hpar (flipInput x₀ i)
    rw [parityFn_flipInput] at h1
    rw [abs_le] at h0 h1
    cases hp : parityFn x₀
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h0 h1
      have hdiff : 2 * ε₀ ≤ circuitOutputProb C δ (flipInput x₀ i) - circuitOutputProb C δ x₀ := by
        linarith [h0.2, h1.1]
      nlinarith
    · simp only [hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at h0 h1
      have hdiff : 2 * ε₀ ≤ circuitOutputProb C δ x₀ - circuitOutputProb C δ (flipInput x₀ i) := by
        linarith [h0.1, h1.2]
      nlinarith
  calc (n : ℝ) * (4 * ε₀ ^ 2) = ∑ _ : Fin n, (4 * ε₀ ^ 2) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hlow i)

lemma ancW_flip {n K G : ℕ} (C : BoolCircuit n K G) (e : Fin G → Bool) (g : Fin G)
    (w : Fin (n + G)) : AncW (flipGates C e) g w ↔ AncW C g w := by
  have hanc : ∀ a b : Fin G, ProperAnc (flipGates C e) a b ↔ ProperAnc C a b := fun a b => Iff.rfl
  exact Iff.rfl

lemma exceptional_flip {n G : ℕ} (C : BoolCircuit n 3 G) (e : Fin G → Bool) (v : Fin G) :
    Exceptional (flipGates C e) v ↔ Exceptional C v := by
  unfold Exceptional
  refine exists_congr fun j => ?_
  rw [flipGates_gateFn, isWeakSlot_xor]
  simp_rw [slotHeight_flip]
  exact Iff.rfl

lemma exceptionalCount_flip {n G : ℕ} (C : BoolCircuit n 3 G) (e : Fin G → Bool) :
    exceptionalCount (flipGates C e) = exceptionalCount C := by
  classical
  unfold exceptionalCount
  apply congrArg Finset.card
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [exceptional_flip, ancW_flip]
  exact Iff.rfl

lemma k3_delta0_lt_es : (16429 / 78125 : ℝ) < 1 / 2 - 1 / (2 * Real.sqrt 3) := by
  have h3 : (1.732 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h4 : 1 / (2 * Real.sqrt 3) ≤ 1 / (2 * 1.732) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine lt_of_lt_of_le ?_ (sub_le_sub_left h4 _)
  norm_num

/-- The bound of part (3) at `δ₀` holds for all `δ ∈ [δ₀, 1/2)`. -/
lemma k3_sparse_all {n G : ℕ} (C : BoolCircuit n 3 G) {δ : ℝ} (h0 : 16429 / 78125 ≤ δ)
    (h1 : δ < 1 / 2) (x : Fin n → Bool) :
    squaredSensitivity C δ x ≤ 4 * Real.log 2 *
      (1 + (3 * (1 - 2 * (16429 / 78125 : ℝ)) ^ 2 - 1) / (6241 / 15625) * (exceptionalCount C : ℝ)) := by
  let cls : CircuitClass 3 := fun n' G' C' => exceptionalCount C' = exceptionalCount C
  have hinv : InvariantUnderGateFlip cls := fun n' G' C' hC' e => by
    change exceptionalCount (flipGates C' e) = _
    rw [exceptionalCount_flip]; exact hC'
  exact output_flip_jensen_monotonicity hinv (by norm_num) (by norm_num)
    (fun n' G' C' hC' x' => by
      have h := k3_sparse_converse C' le_rfl k3_delta0_lt_es.le x'
      rw [show exceptionalCount C' = exceptionalCount C from hC'] at h
      exact h) h0 h1 C rfl x

/-- Circuits on `n` inputs with at most `β n` exceptional gates. -/
def sparseExceptionalCircuits (β : ℕ → ℝ) : CircuitClass 3 :=
  fun n _ C => (exceptionalCount C : ℝ) ≤ β n

/-- **Three-input circuits, part (3), threshold.** A circuit family in which the number of
exceptional gates is `o(n)` has noise threshold at most `16429/78125`. -/
theorem k3_sparse_threshold (β : ℕ → ℝ) (hβ : Tendsto (fun n : ℕ => β n / n) atTop (nhds 0)) :
    (∀ δ : ℝ, 16429 / 78125 ≤ δ → ¬ IsReliablyComputableIn 3 (sparseExceptionalCircuits β) δ) ∧
    noisyCircuitThresholdIn 3 (sparseExceptionalCircuits β) ≤ 16429 / 78125 := by
  have hno : ∀ δ : ℝ, 16429 / 78125 ≤ δ →
      ¬ IsReliablyComputableIn 3 (sparseExceptionalCircuits β) δ := by
    rintro δ h0 ⟨_, h1, ε₀, hε₀, hrel⟩
    set c : ℝ := (3 * (1 - 2 * (16429 / 78125 : ℝ)) ^ 2 - 1) / (6241 / 15625) with hc
    have hc0 : 0 < c := by rw [hc]; norm_num
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hev1 : ∀ᶠ n : ℕ in atTop, β n / n < ε₀ ^ 2 / (4 * c) :=
      hβ.eventually_lt_const (by positivity)
    have hev2 : ∀ᶠ n : ℕ in atTop, 4 / ε₀ ^ 2 < (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_gt_atTop _
    obtain ⟨n, h2, h3, hn⟩ := (hev1.and (hev2.and (eventually_ge_atTop 1))).exists
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨G, C, hC, hpar⟩ := hrel n hn parityFn
    have hlow := parity_squaredSensitivity C hε₀ hpar (fun _ => false)
    have hup := k3_sparse_all C h0 h1 (fun _ => false)
    rw [← hc] at hup
    have hC' : (exceptionalCount C : ℝ) ≤ β n := hC
    rw [div_lt_iff₀ hn0] at h2
    have h4 : 4 < ε₀ ^ 2 * n := by
      rw [div_lt_iff₀ (by positivity)] at h3; linarith
    have h5 : c * (exceptionalCount C : ℝ) ≤ ε₀ ^ 2 * n / 4 := by
      have h6 : c * β n ≤ c * (ε₀ ^ 2 / (4 * c) * n) := mul_le_mul_of_nonneg_left h2.le hc0.le
      have h7 : c * (ε₀ ^ 2 / (4 * c) * n) = ε₀ ^ 2 * n / 4 := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left hC' hc0.le]
    have h8 : 4 * Real.log 2 * (1 + c * (exceptionalCount C : ℝ)) ≤ 4 * 1 * (1 + ε₀ ^ 2 * n / 4) := by
      apply mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    have h9 : (n : ℝ) * (4 * ε₀ ^ 2) ≤ 4 * 1 * (1 + ε₀ ^ 2 * n / 4) := (hlow.trans hup).trans h8
    have h10 : (n : ℝ) * (4 * ε₀ ^ 2) = 4 * (ε₀ ^ 2 * n) := by ring
    rw [h10] at h9
    linarith
  refine ⟨hno, ?_⟩
  unfold noisyCircuitThresholdIn
  by_cases hne : { δ : ℝ | IsReliablyComputableIn 3 (sparseExceptionalCircuits β) δ }.Nonempty
  · apply csSup_le hne
    intro δ hδ
    by_contra hgt
    push Not at hgt
    exact hno δ hgt.le hδ
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    norm_num

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
