import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.Defs

/-!
# Subpolynomial Gate Sharing and Three-Input Quadrilateral Garbling (Lemma 3 & Theorem 8)

Formalizes **Lemma 3** (`lem:quad-garble`) and **Theorem 8** (`thm:subpoly-sharing`) of the
manuscript:
1. **Lemma 3 (`inQuad_iff_isGarblingOfBsc`, `quadrilateral_garbling_step`):**
   A binary channel `(p₀, p₁)` is a postprocessing (garbling) of `BSC(a)` (`a ∈ [0, 1/2]`) iff it
   lies in the quadrilateral `Q(a)`. Moreover, for `δ ∈ [1/6, 1/2)` and conditionally independent
   inputs in `Q(a)`, every 3-input Boolean gate `φ` with `BSC(δ)` output noise produces a channel
   in `Q(a')`, where `b = 1 - 2a`, `b' = (1 - 2δ) * (3b - b^3) / 2 = 1 - 2a'`.
2. **Counting bounds for Theorem 8 (`subpoly_sharing_at_sixth`, `subpoly_sharing_gt_sixth`):**
   contrast-sequence decay, ternary-tree leaf-depth averaging, and the resulting lower bounds on the number of
   shared gates from a transcript bound. `SharingThreshold` derives the transcript bound for every circuit.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-! ## Lemma 3: Three-Input Quadrilateral Garbling -/

/-- The quadrilateral `Q(a)` of binary channels `(p₀, p₁)` that are garblings of `BSC(a)`. -/
def InQuad (a p₀ p₁ : ℝ) : Prop :=
  0 ≤ p₀ ∧ p₀ ≤ 1 ∧ 0 ≤ p₁ ∧ p₁ ≤ 1 ∧
  a * p₁ ≤ (1 - a) * p₀ ∧
  a * p₀ ≤ (1 - a) * p₁ ∧
  a * (1 - p₁) ≤ (1 - a) * (1 - p₀) ∧
  a * (1 - p₀) ≤ (1 - a) * (1 - p₁)

/-- A binary channel `(p₀, p₁)` is a stochastic postprocessing (garbling) of `BSC(a)`. -/
def IsGarblingOfBsc (a p₀ p₁ : ℝ) : Prop :=
  ∃ q₀ q₁ : ℝ, 0 ≤ q₀ ∧ q₀ ≤ 1 ∧ 0 ≤ q₁ ∧ q₁ ≤ 1 ∧
    p₀ = (1 - a) * q₀ + a * q₁ ∧
    p₁ = a * q₀ + (1 - a) * q₁

/-- **Lemma 3 (Part 1: Quadrilateral characterization of `BSC(a)` garblings).** -/
theorem inQuad_iff_isGarblingOfBsc {a p₀ p₁ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) :
    InQuad a p₀ p₁ ↔ IsGarblingOfBsc a p₀ p₁ := by
  constructor
  · rintro ⟨hp00, hp01, hp10, hp11, h1, h2, h3, h4⟩
    by_cases ha_half : a = 1 / 2
    · subst ha_half
      have heq : p₀ = p₁ := by linarith
      refine ⟨p₀, p₀, hp00, hp01, hp00, hp01, by ring, by rw [heq]; ring⟩
    · have hden : 0 < 1 - 2 * a := by
        have : a < 1 / 2 := lt_of_le_of_ne ha1 ha_half
        linarith
      let q₀ := ((1 - a) * p₀ - a * p₁) / (1 - 2 * a)
      let q₁ := ((1 - a) * p₁ - a * p₀) / (1 - 2 * a)
      refine ⟨q₀, q₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact div_nonneg (by linarith) hden.le
      · rw [div_le_one hden]; linarith
      · exact div_nonneg (by linarith) hden.le
      · rw [div_le_one hden]; linarith
      · dsimp [q₀, q₁]; rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, eq_div_iff hden.ne']; ring
      · dsimp [q₀, q₁]; rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, eq_div_iff hden.ne']; ring
  · rintro ⟨q₀, q₁, hq00, hq01, hq10, hq11, hp0, hp1⟩
    rw [hp0, hp1]
    have h1a : 0 ≤ 1 - a := by linarith
    have h12a : 0 ≤ 1 - 2 * a := by linarith
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_, ?_, ?_, ?_⟩
    · have : (1 - a) * ((1 - a) * q₀ + a * q₁) - a * (a * q₀ + (1 - a) * q₁) = (1 - 2 * a) * q₀ := by ring
      nlinarith
    · have : (1 - a) * (a * q₀ + (1 - a) * q₁) - a * ((1 - a) * q₀ + a * q₁) = (1 - 2 * a) * q₁ := by ring
      nlinarith
    · have : (1 - a) * (1 - ((1 - a) * q₀ + a * q₁)) - a * (1 - (a * q₀ + (1 - a) * q₁)) =
          (1 - 2 * a) * (1 - q₀) := by ring
      nlinarith
    · have : (1 - a) * (1 - (a * q₀ + (1 - a) * q₁)) - a * (1 - ((1 - a) * q₀ + a * q₁)) =
          (1 - 2 * a) * (1 - q₁) := by ring
      nlinarith

/-- Convexity of `InQuad a` under finite convex combinations. -/
lemma inQuad_convex {ι : Type*} [Fintype ι] {a : ℝ} (w : ι → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (p₀ p₁ : ι → ℝ) (hQ : ∀ i, InQuad a (p₀ i) (p₁ i)) :
    InQuad a (∑ i, w i * p₀ i) (∑ i, w i * p₁ i) := by
  have h1m : ∀ f : ι → ℝ, 1 - ∑ i, w i * f i = ∑ i, w i * (1 - f i) := fun f => by
    have : ∑ i, w i * (1 - f i) = (∑ i, w i) - ∑ i, w i * f i := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; ring
    rw [this, hw_sum]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw_nn i) (hQ i).1)
  · calc ∑ i, w i * p₀ i ≤ ∑ i, w i * 1 :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hQ i).2.1 (hw_nn i))
      _ = 1 := by simp [hw_sum]
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw_nn i) (hQ i).2.2.1)
  · calc ∑ i, w i * p₁ i ≤ ∑ i, w i * 1 :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hQ i).2.2.2.1 (hw_nn i))
      _ = 1 := by simp [hw_sum]
  · rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by
      have := mul_le_mul_of_nonneg_left (hQ i).2.2.2.2.1 (hw_nn i); linarith)
  · rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by
      have := mul_le_mul_of_nonneg_left (hQ i).2.2.2.2.2.1 (hw_nn i); linarith)
  · rw [h1m, h1m, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by
      have := mul_le_mul_of_nonneg_left (hQ i).2.2.2.2.2.2.1 (hw_nn i); linarith)
  · rw [h1m, h1m, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by
      have := mul_le_mul_of_nonneg_left (hQ i).2.2.2.2.2.2.2 (hw_nn i); linarith)

/-- Output probability of `φ(Y_0, Y_1, Y_2) ⊕ Bern(δ)` given independent Bernoulli probabilities
`p : Fin 3 → ℝ`. -/
def noisyGateProb3 (φ : (Fin 3 → Bool) → Bool) (δ : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  δ + (1 - 2 * δ) * ∑ z : Fin 3 → Bool,
    (if φ z then (1 : ℝ) else 0) * ∏ j : Fin 3, if z j then p j else 1 - p j

private lemma sum_prod_bernoulli3 (p : Fin 3 → ℝ) :
    ∑ z : Fin 3 → Bool, (∏ j : Fin 3, if z j then p j else 1 - p j) = 1 := by
  let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun z => (z 0, z 1, z 2)
      invFun := fun t j => match j with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2
      left_inv := fun z => by ext j; fin_cases j <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.prod_univ_three, e, Equiv.coe_fn_symm_mk,
    ↓reduceIte, Bool.false_eq_true]
  ring

private lemma noisyGateProb3_bounds (φ : (Fin 3 → Bool) → Bool) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    {p : Fin 3 → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) :
    0 ≤ noisyGateProb3 φ δ p ∧ noisyGateProb3 φ δ p ≤ 1 := by
  have hprod_nn : ∀ z : Fin 3 → Bool, 0 ≤ ∏ j : Fin 3, if z j then p j else 1 - p j := fun z =>
    Finset.prod_nonneg (fun j _ => by split_ifs; exact hp0 j; linarith [hp1 j])
  have hsum_nn : 0 ≤ ∑ z : Fin 3 → Bool,
      (if φ z then (1 : ℝ) else 0) * ∏ j : Fin 3, if z j then p j else 1 - p j :=
    Finset.sum_nonneg (fun z _ => mul_nonneg (by split_ifs <;> norm_num) (hprod_nn z))
  have hsum_le1 : (∑ z : Fin 3 → Bool,
      (if φ z then (1 : ℝ) else 0) * ∏ j : Fin 3, if z j then p j else 1 - p j) ≤ 1 := by
    calc _ ≤ ∑ z : Fin 3 → Bool, (1 : ℝ) * ∏ j : Fin 3, if z j then p j else 1 - p j := by
          apply Finset.sum_le_sum; intro z _
          exact mul_le_mul_of_nonneg_right (by split_ifs <;> norm_num) (hprod_nn z)
      _ = 1 := by simp [sum_prod_bernoulli3]
  unfold noisyGateProb3
  constructor <;> nlinarith

/-- Core inequality for deterministic `φ` on three independent `BSC(a)` bits:
`(1 - a') p'_0 - a' p'_1 ≥ 0`. -/
private lemma quad_step_bsc_one_ineq (φ : (Fin 3 → Bool) → Bool)
    {δ a : ℝ} (hδ_ge : 1 / 6 ≤ δ) (hδ_lt : δ < 1 / 2) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) :
    let b := 1 - 2 * a
    let b' := (1 - 2 * δ) * (3 * b - b ^ 3) / 2
    let a' := (1 - b') / 2
    a' * noisyGateProb3 φ δ (fun _ => 1 - a) ≤ (1 - a') * noisyGateProb3 φ δ (fun _ => a) := by
  intro b b' a'
  have hρ_pos : 0 < 1 - 2 * δ := by linarith
  have hρ_le : 1 - 2 * δ ≤ 2 / 3 := by linarith
  have hb0 : 0 ≤ b := by dsimp [b]; linarith
  have hb1 : b ≤ 1 := by dsimp [b]; linarith
  have hb3_le : b ^ 3 ≤ b := by
    have : b ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h3b_nn : 0 ≤ 3 * b - b ^ 3 := by linarith
  have hb'_le_b : b' ≤ b := by
    dsimp [b']
    have h1 : (1 - 2 * δ) * (3 * b - b ^ 3) / 2 ≤ (2 / 3) * (3 * b - b ^ 3) / 2 := by nlinarith
    have h2 : (2 / 3) * (3 * b - b ^ 3) / 2 = b - b ^ 3 / 3 := by ring
    have : 0 ≤ b ^ 3 / 3 := by positivity
    linarith
  have hb'_nn : 0 ≤ b' := by dsimp [b']; nlinarith
  have hmaj_zero :
      (1 - a') * noisyGateProb3 maj3Fn δ (fun _ => a) -
        a' * noisyGateProb3 maj3Fn δ (fun _ => 1 - a) = 0 := by
    unfold noisyGateProb3
    let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
      { toFun := fun z => (z 0, z 1, z 2)
        invFun := fun t j => match j with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2
        left_inv := fun z => by ext j; fin_cases j <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.prod_univ_three, maj3Fn, e,
      Equiv.coe_fn_symm_mk, ↓reduceIte, Bool.false_eq_true]
    dsimp [a', b', b]; ring
  -- Compare `φ` to `maj3Fn` term by term!
  have hdiff : (1 - a') * noisyGateProb3 φ δ (fun _ => a) -
      a' * noisyGateProb3 φ δ (fun _ => 1 - a) =
      ((1 - a') * noisyGateProb3 maj3Fn δ (fun _ => a) -
        a' * noisyGateProb3 maj3Fn δ (fun _ => 1 - a)) +
      (1 - 2 * δ) * ∑ z : Fin 3 → Bool,
        ((if φ z then (1 : ℝ) else 0) - (if maj3Fn z then 1 else 0)) *
        ((1 - a') * (∏ j : Fin 3, if z j then a else 1 - a) -
         a' * (∏ j : Fin 3, if z j then 1 - a else a)) := by
    unfold noisyGateProb3
    have hL : (1 - a') * (δ + (1 - 2 * δ) * ∑ z, (if φ z then (1 : ℝ) else 0) * ∏ j : Fin 3, if z j then a else 1 - a) -
        a' * (δ + (1 - 2 * δ) * ∑ z, (if φ z then (1 : ℝ) else 0) * ∏ j : Fin 3, if z j then 1 - a else a) -
        ((1 - a') * (δ + (1 - 2 * δ) * ∑ z, (if maj3Fn z then (1 : ℝ) else 0) * ∏ j : Fin 3, if z j then a else 1 - a) -
        a' * (δ + (1 - 2 * δ) * ∑ z, (if maj3Fn z then (1 : ℝ) else 0) * ∏ j : Fin 3, if z j then 1 - a else a)) =
        (1 - 2 * δ) * ∑ z,
          ((if φ z then (1 : ℝ) else 0) - (if maj3Fn z then 1 else 0)) *
          ((1 - a') * (∏ j : Fin 3, if z j then a else 1 - a) -
           a' * (∏ j : Fin 3, if z j then 1 - a else a)) := by
      have hsub1 : ∀ x y u v : ℝ, (1 - a') * (δ + x) - a' * (δ + y) - ((1 - a') * (δ + u) - a' * (δ + v)) =
          (1 - a') * (x - u) - a' * (y - v) := fun _ _ _ _ => by ring
      rw [hsub1]
      simp_rw [← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro z _; ring
    simp only [sub_sub_cancel]
    linarith
  rw [hmaj_zero, zero_add] at hdiff
  have hsum_nn : 0 ≤ ∑ z : Fin 3 → Bool,
      ((if φ z then (1 : ℝ) else 0) - (if maj3Fn z then 1 else 0)) *
      ((1 - a') * (∏ j : Fin 3, if z j then a else 1 - a) -
       a' * (∏ j : Fin 3, if z j then 1 - a else a)) := by
    apply Finset.sum_nonneg; intro z _
    have ha'_le : a' ≤ 1 / 2 := by dsimp [a']; linarith
    have ha_le_a' : a ≤ a' := by dsimp [a', b]; linarith
    -- Check the 8 values of `z : Fin 3 → Bool`.
    have hz_sign :
        if maj3Fn z then
          (1 - a') * (∏ j : Fin 3, if z j then a else 1 - a) -
            a' * (∏ j : Fin 3, if z j then 1 - a else a) ≤ 0
        else
          0 ≤ (1 - a') * (∏ j : Fin 3, if z j then a else 1 - a) -
            a' * (∏ j : Fin 3, if z j then 1 - a else a) := by
      rw [Fin.prod_univ_three, Fin.prod_univ_three]
      unfold maj3Fn
      cases h0 : z 0 <;> cases h1 : z 1 <;> cases h2 : z 2 <;> simp [h0, h1, h2]
      · -- (0,0,0): `(1-a')(1-a)^3 - a' a^3 ≥ 0`
        have h1 : a ≤ 1 - a := by linarith
        have h2 : a' ≤ 1 - a' := by linarith
        have h3 : a ^ 3 ≤ (1 - a) ^ 3 := pow_le_pow_left₀ ha0 h1 3
        nlinarith [pow_nonneg ha0 3]
      · -- (0,0,1): `(1-a') a (1-a)^2 - a' (1-a) a^2 = a(1-a)((1-a')(1-a) - a' a) ≥ 0`
        have hfac : (1 - a') * ((1 - a) * (1 - a) * a) - a' * (a * a * (1 - a)) =
            a * (1 - a) * ((1 - a') * (1 - a) - a' * a) := by ring
        have hnn : 0 ≤ a * (1 - a) * ((1 - a') * (1 - a) - a' * a) :=
          mul_nonneg (mul_nonneg ha0 (by linarith)) (by nlinarith)
        linarith
      · -- (0,1,0)
        have hfac : (1 - a') * ((1 - a) * a * (1 - a)) - a' * (a * (1 - a) * a) =
            a * (1 - a) * ((1 - a') * (1 - a) - a' * a) := by ring
        have hnn : 0 ≤ a * (1 - a) * ((1 - a') * (1 - a) - a' * a) :=
          mul_nonneg (mul_nonneg ha0 (by linarith)) (by nlinarith)
        linarith
      · -- (0,1,1): maj3 = true; `(1-a') a^2 (1-a) - a' (1-a)^2 a = a(1-a)(a - a') ≤ 0`
        have hfac : (1 - a') * ((1 - a) * a * a) - a' * (a * (1 - a) * (1 - a)) =
            a * (1 - a) * (a - a') := by ring
        have hnp : a * (1 - a) * (a - a') ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha0 (by linarith)) (by linarith)
        linarith
      · -- (1,0,0)
        have hfac : (1 - a') * (a * (1 - a) * (1 - a)) - a' * ((1 - a) * a * a) =
            a * (1 - a) * ((1 - a') * (1 - a) - a' * a) := by ring
        have hnn : 0 ≤ a * (1 - a) * ((1 - a') * (1 - a) - a' * a) :=
          mul_nonneg (mul_nonneg ha0 (by linarith)) (by nlinarith)
        linarith
      · -- (1,0,1): maj3 = true
        have hfac : (1 - a') * (a * (1 - a) * a) - a' * ((1 - a) * a * (1 - a)) =
            a * (1 - a) * (a - a') := by ring
        have hnp : a * (1 - a) * (a - a') ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha0 (by linarith)) (by linarith)
        linarith
      · -- (1,1,0): maj3 = true
        have hfac : (1 - a') * (a * a * (1 - a)) - a' * ((1 - a) * (1 - a) * a) =
            a * (1 - a) * (a - a') := by ring
        have hnp : a * (1 - a) * (a - a') ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha0 (by linarith)) (by linarith)
        linarith
      · -- (1,1,1): maj3 = true; `(1-a') a^3 - a' (1-a)^3 ≤ 0`
        have h1 : a ≤ 1 - a := by linarith
        have h2 : a ^ 2 ≤ (1 - a) ^ 2 := by nlinarith
        have h3 : (1 - a') * a ≤ a' * (1 - a) := by nlinarith
        have h4 : ((1 - a') * a) * a ^ 2 ≤ (a' * (1 - a)) * (1 - a) ^ 2 :=
          mul_le_mul h3 h2 (sq_nonneg a) (by nlinarith)
        linarith
    by_cases hm : maj3Fn z
    · simp only [hm, ↓reduceIte] at hz_sign ⊢
      cases hφ : φ z <;> simp [hφ] <;> linarith
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hz_sign ⊢
      cases hφ : φ z <;> simp [hφ] <;> linarith
  have : 0 ≤ (1 - 2 * δ) * ∑ z : Fin 3 → Bool,
      ((if φ z then (1 : ℝ) else 0) - (if maj3Fn z then 1 else 0)) *
      ((1 - a') * (∏ j : Fin 3, if z j then a else 1 - a) -
       a' * (∏ j : Fin 3, if z j then 1 - a else a)) :=
    mul_nonneg hρ_pos.le hsum_nn
  linarith

set_option maxHeartbeats 400000 in
/-- Deterministic `φ` on three independent `BSC(a)` bits lies in `InQuad a'`. -/
private lemma quad_step_bsc (φ : (Fin 3 → Bool) → Bool)
    {δ a : ℝ} (hδ_ge : 1 / 6 ≤ δ) (hδ_lt : δ < 1 / 2) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) :
    let b := 1 - 2 * a
    let b' := (1 - 2 * δ) * (3 * b - b ^ 3) / 2
    let a' := (1 - b') / 2
    InQuad a' (noisyGateProb3 φ δ (fun _ => a)) (noisyGateProb3 φ δ (fun _ => 1 - a)) := by
  intro b b' a'
  have hδ0 : 0 ≤ δ := by linarith
  have hδ1 : δ ≤ 1 / 2 := hδ_lt.le
  have hbnd0 := noisyGateProb3_bounds φ hδ0 hδ1 (p := fun _ => a) (fun _ => ha0) (fun _ => by linarith)
  have hbnd1 := noisyGateProb3_bounds φ hδ0 hδ1 (p := fun _ => 1 - a) (fun _ => by linarith) (fun _ => by linarith)
  have hneg : ∀ (ψ : (Fin 3 → Bool) → Bool) (p : Fin 3 → ℝ),
      noisyGateProb3 (fun z => !ψ z) δ p = 1 - noisyGateProb3 ψ δ p := by
    intro ψ p; unfold noisyGateProb3
    have hsum : (∑ z : Fin 3 → Bool, (if !ψ z then (1 : ℝ) else 0) * ∏ j : Fin 3, if z j then p j else 1 - p j) +
        (∑ z : Fin 3 → Bool, (if ψ z then (1 : ℝ) else 0) * ∏ j : Fin 3, if z j then p j else 1 - p j) = 1 := by
      rw [← Finset.sum_add_distrib]
      calc _ = ∑ z : Fin 3 → Bool, ∏ j : Fin 3, if z j then p j else 1 - p j := by
            apply Finset.sum_congr rfl; intro z _; cases ψ z <;> simp
        _ = 1 := sum_prod_bernoulli3 p
    have hmul := congrArg (fun t => (1 - 2 * δ) * t) hsum
    linarith
  have hflip : ∀ (ψ : (Fin 3 → Bool) → Bool) (p : Fin 3 → ℝ),
      noisyGateProb3 (fun z => ψ (fun j => !z j)) δ p = noisyGateProb3 ψ δ (fun j => 1 - p j) := by
    intro ψ p; unfold noisyGateProb3; congr 2
    let e : (Fin 3 → Bool) ≃ (Fin 3 → Bool) :=
      { toFun := fun z j => !z j
        invFun := fun z j => !z j
        left_inv := fun z => by ext j; simp
        right_inv := fun z => by ext j; simp }
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl; intro z _
    congr 1
    · simp [e]
    · apply Finset.prod_congr rfl; intro j _
      dsimp [e]; rcases Bool.eq_false_or_eq_true (z j) with hzj | hzj <;> simp [hzj]
  refine ⟨hbnd0.1, hbnd0.2, hbnd1.1, hbnd1.2, ?_, ?_, ?_, ?_⟩
  · exact quad_step_bsc_one_ineq φ hδ_ge hδ_lt ha0 ha1
  · have h := quad_step_bsc_one_ineq (fun z => φ (fun j => !z j)) hδ_ge hδ_lt ha0 ha1
    rw [hflip, hflip] at h
    simpa only [sub_sub_cancel] using h
  · have h := quad_step_bsc_one_ineq (fun z => !φ z) hδ_ge hδ_lt ha0 ha1
    rw [hneg, hneg] at h
    exact h
  · have h := quad_step_bsc_one_ineq (fun z => !φ (fun j => !z j)) hδ_ge hδ_lt ha0 ha1
    rw [hneg, hneg, hflip, hflip] at h
    simpa only [sub_sub_cancel] using h

/-- **Lemma 3 (Part 2: Three-Input Quadrilateral Garbling Step).**
If `δ ∈ [1/6, 1/2)`, `a ∈ [0, 1/2]`, `b = 1 - 2a`, `b' = (1 - 2δ)(3b - b^3)/2 = 1 - 2a'`, and
three conditionally independent binary inputs have channel laws `(p₀ j, p₁ j) ∈ Q(a)`, then for
every `3`-input Boolean gate `φ`, the `δ`-noisy output channel `(noisyGateProb3 φ δ p₀,
noisyGateProb3 φ δ p₁)` lies in `Q(a')`. -/
theorem quadrilateral_garbling_step (φ : (Fin 3 → Bool) → Bool)
    {δ a : ℝ} (hδ_ge : 1 / 6 ≤ δ) (hδ_lt : δ < 1 / 2) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (p₀ p₁ : Fin 3 → ℝ) (hQ : ∀ j : Fin 3, InQuad a (p₀ j) (p₁ j)) :
    let b := 1 - 2 * a
    let b' := (1 - 2 * δ) * (3 * b - b ^ 3) / 2
    let a' := (1 - b') / 2
    InQuad a' (noisyGateProb3 φ δ p₀) (noisyGateProb3 φ δ p₁) := by
  intro b b' a'
  -- Express each coordinate `j` as a convex mixture of the 4 deterministic 1-bit functions on `BSC(a)`.
  have hgarb : ∀ j : Fin 3, IsGarblingOfBsc a (p₀ j) (p₁ j) :=
    fun j => (inQuad_iff_isGarblingOfBsc ha0 ha1).mp (hQ j)
  choose q₀ q₁ hq00 hq01 hq10 hq11 hp0_eq hp1_eq using hgarb
  -- 4 deterministic 1-bit functions indexed by `Fin 4`: 0=const false, 1=const true, 2=id, 3=not.
  let detFn : Fin 4 → Bool → Bool := fun k x =>
    match k with | 0 => false | 1 => true | 2 => x | 3 => !x
  let wt1 : Fin 3 → Fin 4 → ℝ := fun j k =>
    match k with
    | 0 => (1 - q₀ j) * (1 - q₁ j)
    | 1 => q₀ j * q₁ j
    | 2 => (1 - q₀ j) * q₁ j
    | 3 => q₀ j * (1 - q₁ j)
  have hwt1_nn : ∀ j k, 0 ≤ wt1 j k := fun j k => by
    fin_cases k <;> dsimp [wt1] <;> nlinarith [hq00 j, hq01 j, hq10 j, hq11 j]
  have hwt1_sum : ∀ j, ∑ k : Fin 4, wt1 j k = 1 := fun j => by
    rw [Fin.sum_univ_four]; dsimp [wt1]; ring
  let wt : (Fin 3 → Fin 4) → ℝ := fun c => ∏ j : Fin 3, wt1 j (c j)
  have hwt_nn : ∀ c, 0 ≤ wt c := fun c => Finset.prod_nonneg (fun j _ => hwt1_nn j (c j))
  have hwt_sum : ∑ c : Fin 3 → Fin 4, wt c = 1 := by
    dsimp [wt]
    rw [← Fintype.prod_sum (fun j k => wt1 j k)]
    simp [hwt1_sum]
  let φc : (Fin 3 → Fin 4) → (Fin 3 → Bool) → Bool := fun c z => φ (fun j => detFn (c j) (z j))
  -- Key multilinear identity: `noisyGateProb3 φ δ p₀ = ∑ c, wt c * noisyGateProb3 (φc c) δ (fun _ => a)`
  have hmix : ∀ (x : Bool),
      noisyGateProb3 φ δ (if x then p₁ else p₀) =
        ∑ c : Fin 3 → Fin 4, wt c * noisyGateProb3 (φc c) δ (fun _ => if x then 1 - a else a) := by
    intro x
    let px : Fin 3 → ℝ := if x then p₁ else p₀
    let ax : ℝ := if x then 1 - a else a
    have hcoord : ∀ (j : Fin 3) (bj : Bool),
        (if bj then px j else 1 - px j) =
          ∑ k : Fin 4, wt1 j k *
            ∑ u : Bool, (if detFn k u = bj then (1 : ℝ) else 0) * (if u then ax else 1 - ax) := by
      intro j bj
      rw [Fin.sum_univ_four]
      simp only [Fintype.sum_bool, detFn, wt1, px, ax]
      cases x <;> cases bj <;> simp [hp0_eq j, hp1_eq j] <;> ring
    unfold noisyGateProb3
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hwt_sum, one_mul]
    congr 1
    simp_rw [← mul_assoc, mul_comm (wt _) (1 - 2 * δ), mul_assoc, ← Finset.mul_sum]
    congr 1
    -- Expand LHS using `hcoord` and `Fintype.prod_sum`
    have hLHS : ∑ z : Fin 3 → Bool, (if φ z then (1 : ℝ) else 0) * ∏ j : Fin 3, (if z j then px j else 1 - px j) =
        ∑ c : Fin 3 → Fin 4, wt c *
          ∑ u : Fin 3 → Bool, (if φc c u then (1 : ℝ) else 0) * ∏ j : Fin 3, (if u j then ax else 1 - ax) := by
      -- For each `z`, expand `∏_j (if z j then px j else 1 - px j)` over `(c, u)`.
      have hprod_z : ∀ z : Fin 3 → Bool,
          (∏ j : Fin 3, if z j then px j else 1 - px j) =
            ∑ c : Fin 3 → Fin 4, wt c *
              ∑ u : Fin 3 → Bool, (if (fun j => detFn (c j) (u j)) = z then (1 : ℝ) else 0) *
                ∏ j : Fin 3, if u j then ax else 1 - ax := by
        intro z
        have h1 : ∀ j, (if z j then px j else 1 - px j) =
            ∑ k : Fin 4, wt1 j k * ∑ u : Bool, (if detFn k u = z j then (1 : ℝ) else 0) * (if u then ax else 1 - ax) :=
          fun j => hcoord j (z j)
        simp_rw [h1, Fintype.prod_sum]
        apply Finset.sum_congr rfl; intro c _
        rw [Finset.prod_mul_distrib, Fintype.prod_sum]
        congr 1
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.prod_mul_distrib]
        congr 1
        by_cases heq : (fun j => detFn (c j) (u j)) = z
        · rw [if_pos heq]
          apply Finset.prod_eq_one; intro j _
          rw [if_pos (congrFun heq j)]
        · rw [if_neg heq]
          have hex : ∃ j, detFn (c j) (u j) ≠ z j := by
            by_contra hall; push Not at hall; exact heq (funext hall)
          obtain ⟨j, hj⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
      simp_rw [hprod_z, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _
      simp_rw [← mul_assoc, mul_comm (if φ _ then (1 : ℝ) else 0) (wt c), mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_eq_single (fun j => detFn (c j) (u j))]
      · simp [φc]
      · intro z _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hLHS
  have h0 := hmix false; simp only [Bool.false_eq_true, ↓reduceIte] at h0
  have h1 := hmix true; simp only [↓reduceIte] at h1
  rw [h0, h1]
  exact inQuad_convex wt hwt_nn hwt_sum
    (fun c => noisyGateProb3 (φc c) δ (fun _ => a))
    (fun c => noisyGateProb3 (φc c) δ (fun _ => 1 - a))
    (fun c => quad_step_bsc (φc c) hδ_ge hδ_lt ha0 ha1)

/-! ## Theorem 8: Contrast Sequence, Bhattacharyya/TV Bound, and Subpolynomial Sharing -/

/-- Contrast sequence `b_0 = 1`, `b_{ℓ+1} = (1 - 2δ) (3 b_ℓ - b_ℓ^3) / 2`. -/
noncomputable def contrastSeq (δ : ℝ) : ℕ → ℝ
  | 0 => 1
  | ℓ + 1 => (1 - 2 * δ) * (3 * contrastSeq δ ℓ - (contrastSeq δ ℓ) ^ 3) / 2

lemma contrastSeq_bounds {δ : ℝ} (hδ_ge : 1 / 6 ≤ δ) (hδ_lt : δ < 1 / 2) :
    ∀ ℓ, 0 < contrastSeq δ ℓ ∧ contrastSeq δ ℓ ≤ 1 := by
  intro ℓ
  have hρ_pos : 0 < 1 - 2 * δ := by linarith
  have hρ_le : 1 - 2 * δ ≤ 2 / 3 := by linarith
  induction ℓ with
  | zero => simp [contrastSeq]
  | succ ℓ ih =>
    obtain ⟨h0, h1⟩ := ih
    have hcube_le : (contrastSeq δ ℓ) ^ 3 ≤ contrastSeq δ ℓ := by
      have : (contrastSeq δ ℓ) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    simp only [contrastSeq]
    constructor
    · have : 0 < 3 * contrastSeq δ ℓ - (contrastSeq δ ℓ) ^ 3 := by linarith
      positivity
    · have : (1 - 2 * δ) * (3 * contrastSeq δ ℓ - (contrastSeq δ ℓ) ^ 3) / 2 ≤ contrastSeq δ ℓ := by
        have h3 : 0 ≤ 3 * contrastSeq δ ℓ - (contrastSeq δ ℓ) ^ 3 := by linarith
        have h4 : (1 - 2 * δ) * (3 * contrastSeq δ ℓ - (contrastSeq δ ℓ) ^ 3) / 2 ≤
            (2 / 3) * (3 * contrastSeq δ ℓ - (contrastSeq δ ℓ) ^ 3) / 2 := by nlinarith
        have h5 : (2 / 3) * (3 * contrastSeq δ ℓ - (contrastSeq δ ℓ) ^ 3) / 2 =
            contrastSeq δ ℓ - (contrastSeq δ ℓ) ^ 3 / 3 := by ring
        nlinarith [pow_nonneg h0.le 3]
      linarith

lemma contrastSeq_antitone {δ : ℝ} (hδ_ge : 1 / 6 ≤ δ) (hδ_lt : δ < 1 / 2) :
    Antitone (contrastSeq δ) := by
  apply antitone_nat_of_succ_le
  intro ℓ
  have ⟨h0, h1⟩ := contrastSeq_bounds hδ_ge hδ_lt ℓ
  have hcube_le : (contrastSeq δ ℓ) ^ 3 ≤ contrastSeq δ ℓ := by
    have : (contrastSeq δ ℓ) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hρ_le : 1 - 2 * δ ≤ 2 / 3 := by linarith
  simp only [contrastSeq]
  have h3 : 0 ≤ 3 * contrastSeq δ ℓ - (contrastSeq δ ℓ) ^ 3 := by linarith
  have h4 : (1 - 2 * δ) * (3 * contrastSeq δ ℓ - (contrastSeq δ ℓ) ^ 3) / 2 ≤
      (2 / 3) * (3 * contrastSeq δ ℓ - (contrastSeq δ ℓ) ^ 3) / 2 := by nlinarith
  have h5 : (2 / 3) * (3 * contrastSeq δ ℓ - (contrastSeq δ ℓ) ^ 3) / 2 =
      contrastSeq δ ℓ - (contrastSeq δ ℓ) ^ 3 / 3 := by ring
  nlinarith [pow_nonneg h0.le 3]

/-- At `δ = 1/6`: `b_1^2 = 4/9` and `b_ℓ^2 ≤ 3 / (3 + 2 ℓ)` for all `ℓ`. -/
lemma contrastSeq_at_sixth_bound :
    (contrastSeq (1 / 6) 1) ^ 2 = 4 / 9 ∧
    ∀ ℓ : ℕ, (contrastSeq (1 / 6) ℓ) ^ 2 ≤ 3 / (3 + 2 * (ℓ : ℝ)) := by
  constructor
  · simp [contrastSeq]; norm_num
  · intro ℓ
    have hinv : ∀ m : ℕ, 1 + (2 / 3 : ℝ) * m ≤ 1 / (contrastSeq (1 / 6) m) ^ 2 := by
      intro m
      induction m with
      | zero => simp [contrastSeq]
      | succ m ih =>
        have ⟨hpos, hle1⟩ := contrastSeq_bounds (le_refl (1 / 6)) (by norm_num) m
        have hstep : contrastSeq (1 / 6) (m + 1) =
            contrastSeq (1 / 6) m * (1 - (contrastSeq (1 / 6) m) ^ 2 / 3) := by
          simp [contrastSeq]; ring
        have ht_pos : 0 < 1 - (contrastSeq (1 / 6) m) ^ 2 / 3 := by nlinarith
        have hsq_pos : 0 < (contrastSeq (1 / 6) m) ^ 2 := sq_pos_of_pos hpos
        have hstep_pos : 0 < (contrastSeq (1 / 6) (m + 1)) ^ 2 := by
          rw [hstep]; positivity
        rw [le_div_iff₀ hstep_pos, hstep, mul_pow]
        have h1 : (1 + (2 / 3 : ℝ) * m) * (contrastSeq (1 / 6) m) ^ 2 ≤ 1 := by
          rwa [le_div_iff₀ hsq_pos] at ih
        have ht_le : (contrastSeq (1 / 6) m) ^ 2 / 3 ≤ 1 / 3 := by nlinarith
        have hprod : (1 + 2 * ((contrastSeq (1 / 6) m) ^ 2 / 3)) *
            (1 - (contrastSeq (1 / 6) m) ^ 2 / 3) ^ 2 ≤ 1 := by
          have : 1 - (1 + 2 * ((contrastSeq (1 / 6) m) ^ 2 / 3)) *
              (1 - (contrastSeq (1 / 6) m) ^ 2 / 3) ^ 2 =
              ((contrastSeq (1 / 6) m) ^ 2 / 3) ^ 2 * (3 - 2 * ((contrastSeq (1 / 6) m) ^ 2 / 3)) := by
            ring
          nlinarith [sq_nonneg ((contrastSeq (1 / 6) m) ^ 2 / 3)]
        push_cast
        have hmul : (1 + (2 / 3 : ℝ) * (m + 1)) * (contrastSeq (1 / 6) m) ^ 2 ≤
            1 + 2 * ((contrastSeq (1 / 6) m) ^ 2 / 3) := by nlinarith
        calc
          (1 + (2 / 3 : ℝ) * (↑m + 1)) *
              ((contrastSeq (1 / 6) m) ^ 2 * (1 - (contrastSeq (1 / 6) m) ^ 2 / 3) ^ 2)
              = ((1 + (2 / 3 : ℝ) * (↑m + 1)) * (contrastSeq (1 / 6) m) ^ 2) *
                  (1 - (contrastSeq (1 / 6) m) ^ 2 / 3) ^ 2 := by ring
          _ ≤ (1 + 2 * ((contrastSeq (1 / 6) m) ^ 2 / 3)) *
                (1 - (contrastSeq (1 / 6) m) ^ 2 / 3) ^ 2 :=
              mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
          _ ≤ 1 := hprod
    have hpos := (contrastSeq_bounds (le_refl (1 / 6)) (by norm_num) ℓ).1
    have hsq_pos : 0 < (contrastSeq (1 / 6) ℓ) ^ 2 := sq_pos_of_pos hpos
    have hden_pos : 0 < 3 + 2 * (ℓ : ℝ) := by positivity
    have h1 := hinv ℓ
    rw [le_div_iff₀ hsq_pos] at h1
    rw [le_div_iff₀ hden_pos]
    linarith

/-- For `δ ∈ (1/6, 1/2)`: `b_ℓ ≤ ((3/2)(1 - 2δ))^ℓ`, and setting
`α := -Real.log ((3/2)(1 - 2δ)) / Real.log 3`, we have `b_ℓ^2 ≤ ((3 : ℝ)^ℓ)^(-2α)`. -/
lemma contrastSeq_gt_sixth_bound {δ : ℝ} (hδ_gt : 1 / 6 < δ) (hδ_lt : δ < 1 / 2) :
    ∀ ℓ : ℕ, contrastSeq δ ℓ ≤ ((3 / 2) * (1 - 2 * δ)) ^ ℓ := by
  intro ℓ
  have hρ_pos : 0 < 1 - 2 * δ := by linarith
  induction ℓ with
  | zero => simp [contrastSeq]
  | succ ℓ ih =>
    have ⟨hpos, _⟩ := contrastSeq_bounds hδ_gt.le hδ_lt ℓ
    simp only [contrastSeq, pow_succ]
    have hcube : 0 ≤ (contrastSeq δ ℓ) ^ 3 := pow_nonneg hpos.le 3
    have h1 : (1 - 2 * δ) * (3 * contrastSeq δ ℓ - (contrastSeq δ ℓ) ^ 3) / 2 ≤
        ((3 / 2) * (1 - 2 * δ)) * contrastSeq δ ℓ := by nlinarith
    have h2 : ((3 / 2) * (1 - 2 * δ)) * contrastSeq δ ℓ ≤
        ((3 / 2) * (1 - 2 * δ)) * ((3 / 2) * (1 - 2 * δ)) ^ ℓ :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    linarith

/-- **Bhattacharyya–TV inequality:** `(tvDistance P Q)^2 ≤ 1 - (∑ z, √(P(z) Q(z)))^2`. -/
lemma bhattacharyya_tv_sq_le {α : Type*} [Fintype α] (P Q : ProbDist α) :
    (tvDistance P Q) ^ 2 ≤ 1 - (∑ z : α, Real.sqrt (P.pmf z * Q.pmf z)) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun z => |Real.sqrt (P.pmf z) - Real.sqrt (Q.pmf z)|)
    (fun z => Real.sqrt (P.pmf z) + Real.sqrt (Q.pmf z))
  have hL : ∑ z : α, |Real.sqrt (P.pmf z) - Real.sqrt (Q.pmf z)| *
      (Real.sqrt (P.pmf z) + Real.sqrt (Q.pmf z)) = ∑ z : α, |P.pmf z - Q.pmf z| := by
    apply Finset.sum_congr rfl; intro z _
    have hsum_nn : 0 ≤ Real.sqrt (P.pmf z) + Real.sqrt (Q.pmf z) := by positivity
    rw [← abs_of_nonneg hsum_nn, ← abs_mul]
    congr 1
    calc (Real.sqrt (P.pmf z) - Real.sqrt (Q.pmf z)) * (Real.sqrt (P.pmf z) + Real.sqrt (Q.pmf z))
        = (Real.sqrt (P.pmf z)) ^ 2 - (Real.sqrt (Q.pmf z)) ^ 2 := by ring
      _ = P.pmf z - Q.pmf z := by rw [Real.sq_sqrt (P.nonneg z), Real.sq_sqrt (Q.nonneg z)]
  have hR1 : ∑ z : α, |Real.sqrt (P.pmf z) - Real.sqrt (Q.pmf z)| ^ 2 =
      2 - 2 * ∑ z : α, Real.sqrt (P.pmf z * Q.pmf z) := by
    have hterm : ∀ z : α, |Real.sqrt (P.pmf z) - Real.sqrt (Q.pmf z)| ^ 2 =
        P.pmf z + Q.pmf z - 2 * Real.sqrt (P.pmf z * Q.pmf z) := fun z => by
      rw [sq_abs]
      calc (Real.sqrt (P.pmf z) - Real.sqrt (Q.pmf z)) ^ 2
          = (Real.sqrt (P.pmf z)) ^ 2 + (Real.sqrt (Q.pmf z)) ^ 2 -
              2 * (Real.sqrt (P.pmf z) * Real.sqrt (Q.pmf z)) := by ring
        _ = P.pmf z + Q.pmf z - 2 * Real.sqrt (P.pmf z * Q.pmf z) := by
            rw [Real.sq_sqrt (P.nonneg z), Real.sq_sqrt (Q.nonneg z), ← Real.sqrt_mul (P.nonneg z)]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      P.sum_one, Q.sum_one]
    ring
  have hR2 : ∑ z : α, (Real.sqrt (P.pmf z) + Real.sqrt (Q.pmf z)) ^ 2 =
      2 + 2 * ∑ z : α, Real.sqrt (P.pmf z * Q.pmf z) := by
    have hterm : ∀ z : α, (Real.sqrt (P.pmf z) + Real.sqrt (Q.pmf z)) ^ 2 =
        P.pmf z + Q.pmf z + 2 * Real.sqrt (P.pmf z * Q.pmf z) := fun z => by
      calc (Real.sqrt (P.pmf z) + Real.sqrt (Q.pmf z)) ^ 2
          = (Real.sqrt (P.pmf z)) ^ 2 + (Real.sqrt (Q.pmf z)) ^ 2 +
              2 * (Real.sqrt (P.pmf z) * Real.sqrt (Q.pmf z)) := by ring
        _ = P.pmf z + Q.pmf z + 2 * Real.sqrt (P.pmf z * Q.pmf z) := by
            rw [Real.sq_sqrt (P.nonneg z), Real.sq_sqrt (Q.nonneg z), ← Real.sqrt_mul (P.nonneg z)]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, P.sum_one, Q.sum_one]
    ring
  rw [hL, hR1, hR2] at hcs
  have htv : tvDistance P Q = (1 / 2) * ∑ z : α, |P.pmf z - Q.pmf z| := rfl
  rw [htv]
  nlinarith

/-- Helper: `1 - ∏_{v ∈ S} (1 - t_v) ≤ ∑_{v ∈ S} t_v` for `t_v ∈ [0, 1]`. -/
lemma one_sub_prod_le_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (t : ι → ℝ)
    (ht0 : ∀ v ∈ S, 0 ≤ t v) (ht1 : ∀ v ∈ S, t v ≤ 1) :
    1 - ∏ v ∈ S, (1 - t v) ≤ ∑ v ∈ S, t v := by
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ t a := ht0 a (Finset.mem_insert_self a S)
    have ha1 : t a ≤ 1 := ht1 a (Finset.mem_insert_self a S)
    have hih := ih (fun v hv => ht0 v (Finset.mem_insert_of_mem hv))
      (fun v hv => ht1 v (Finset.mem_insert_of_mem hv))
    have hprod_le : ∏ v ∈ S, (1 - t v) ≤ 1 := by
      have hgen : ∀ (T : Finset ι), (∀ v ∈ T, 0 ≤ t v) → (∀ v ∈ T, t v ≤ 1) →
          0 ≤ ∏ v ∈ T, (1 - t v) ∧ ∏ v ∈ T, (1 - t v) ≤ 1 := by
        intro T; induction T using Finset.induction with
        | empty => intros; simp
        | insert x T hx ihT =>
          intro h0 h1
          have hx0 := h0 x (Finset.mem_insert_self x T)
          have hx1 := h1 x (Finset.mem_insert_self x T)
          have ⟨hT0, hT1⟩ := ihT (fun v hv => h0 v (Finset.mem_insert_of_mem hv))
            (fun v hv => h1 v (Finset.mem_insert_of_mem hv))
          rw [Finset.prod_insert hx]
          exact ⟨by nlinarith, by nlinarith⟩
      exact (hgen S (fun v hv => ht0 v (Finset.mem_insert_of_mem hv))
        (fun v hv => ht1 v (Finset.mem_insert_of_mem hv))).2
    have hprod_nn : 0 ≤ ∏ v ∈ S, (1 - t v) :=
      Finset.prod_nonneg (fun v hv => by linarith [ht1 v (Finset.mem_insert_of_mem hv)])
    nlinarith

/-- Data processing for binary total variation distance: any stochastic postprocessing `K` of a
channel does not increase TV distance (in particular, if `p_C(δ, x)` and `p_C(δ, x^{(i)})` are the
outputs of a binary postprocessing of `P_0, P_1`, then `|p_0 - p_1| ≤ tvDistance P_0 P_1`). -/
lemma abs_sub_le_tvDistance_postproc {α : Type*} [Fintype α] (P Q : ProbDist α)
    (g : α → ℝ) (hg0 : ∀ z, 0 ≤ g z) (hg1 : ∀ z, g z ≤ 1) :
    |(∑ z, P.pmf z * g z) - (∑ z, Q.pmf z * g z)| ≤ tvDistance P Q := by
  have hsum : (∑ z, P.pmf z * g z) - (∑ z, Q.pmf z * g z) =
      ∑ z, (P.pmf z - Q.pmf z) * (g z - 1 / 2) := by
    have hzero : ∑ z, (P.pmf z - Q.pmf z) * (1 / 2 : ℝ) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, P.sum_one, Q.sum_one]; ring
    have : ∑ z, (P.pmf z - Q.pmf z) * (g z - 1 / 2) =
        ((∑ z, P.pmf z * g z) - (∑ z, Q.pmf z * g z)) - ∑ z, (P.pmf z - Q.pmf z) * (1 / 2 : ℝ) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro z _; ring
    linarith
  rw [hsum]
  calc |∑ z, (P.pmf z - Q.pmf z) * (g z - 1 / 2)|
      ≤ ∑ z, |(P.pmf z - Q.pmf z) * (g z - 1 / 2)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z, |P.pmf z - Q.pmf z| * |g z - 1 / 2| := by
        apply Finset.sum_congr rfl; intro z _; exact abs_mul _ _
    _ ≤ ∑ z, |P.pmf z - Q.pmf z| * (1 / 2) := by
        apply Finset.sum_le_sum; intro z _
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        rw [abs_le]; constructor <;> linarith [hg0 z, hg1 z]
    _ = tvDistance P Q := by rw [← Finset.sum_mul, mul_comm]; rfl

/-- Ternary-tree leaf-depth averaging bound at `δ = 1/6`:
if `d : Fin n → ℕ` (`n ≥ 2`) satisfies `∀ i, 1 ≤ d i` and
`∀ ℓ, (univ.filter (fun i => d i ≤ ℓ)).card ≤ 3 ^ ℓ`, then
`(1 / n) * ∑ i, (contrastSeq (1/6) (d i))^2 < 4 / (1 + Real.log n)`. -/
theorem ternary_avg_bound_at_sixth {n : ℕ} (hn : 2 ≤ n) (d : Fin n → ℕ)
    (hd1 : ∀ i, 1 ≤ d i)
    (htree : ∀ ℓ : ℕ, (Finset.univ.filter (fun i : Fin n => d i ≤ ℓ)).card ≤ 3 ^ ℓ) :
    (1 / (n : ℝ)) * ∑ i : Fin n, (contrastSeq (1 / 6) (d i)) ^ 2 < 4 / (1 + Real.log n) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have h1log_pos : 0 < 1 + Real.log n := by linarith
  -- Choose `ℓ₀` = largest integer with `3 ^ ℓ₀ ≤ Nat.sqrt n`, i.e., `3^(ℓ₀ + 1) > √n`.
  -- Take `ℓ₀ = Nat.log 3 (Nat.sqrt n)`, so that `3 ^ ℓ₀ ≤ √n < 3 ^ (ℓ₀ + 1)`.
  let ℓ₀ : ℕ := Nat.log 3 (Nat.sqrt n)
  have hsqrt_pos : 1 ≤ Nat.sqrt n := Nat.sqrt_pos.mpr (by omega)
  have h3_le : (3 ^ ℓ₀ : ℝ) ≤ Real.sqrt n := by
    have h1 : 3 ^ ℓ₀ ≤ Nat.sqrt n := Nat.pow_log_le_self 3 (by omega)
    have h2 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) hn_pos.le, sq]
      exact_mod_cast Nat.sqrt_le n
    exact le_trans (by exact_mod_cast h1) h2
  have h3_gt : Real.sqrt n < (3 ^ (ℓ₀ + 1) : ℝ) := by
    have h1 : Nat.sqrt n < 3 ^ (ℓ₀ + 1) := Nat.lt_pow_succ_log_self (by omega) (Nat.sqrt n)
    have h2 : Real.sqrt n < (Nat.sqrt n + 1 : ℕ) := by
      rw [Real.sqrt_lt' (by positivity), sq]
      exact_mod_cast Nat.lt_succ_sqrt n
    have h3 : ((Nat.sqrt n + 1 : ℕ) : ℝ) ≤ (3 ^ (ℓ₀ + 1) : ℝ) := by
      exact_mod_cast h1
    linarith
  -- Split `Fin n` into `S_le := {i | d i ≤ ℓ₀}` (size `≤ 3^ℓ₀ ≤ √n`) and `S_gt := {i | ℓ₀ + 1 ≤ d i}`.
  let S_le := Finset.univ.filter (fun i : Fin n => d i ≤ ℓ₀)
  let S_gt := Finset.univ.filter (fun i : Fin n => ¬ d i ≤ ℓ₀)
  have hsplit : ∑ i : Fin n, (contrastSeq (1 / 6) (d i)) ^ 2 =
      (∑ i ∈ S_le, (contrastSeq (1 / 6) (d i)) ^ 2) +
      (∑ i ∈ S_gt, (contrastSeq (1 / 6) (d i)) ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => d i ≤ ℓ₀) _).symm
  have hS_le_bound : ∑ i ∈ S_le, (contrastSeq (1 / 6) (d i)) ^ 2 ≤ (4 / 9 : ℝ) * Real.sqrt n := by
    calc ∑ i ∈ S_le, (contrastSeq (1 / 6) (d i)) ^ 2
        ≤ ∑ _i ∈ S_le, (4 / 9 : ℝ) := by
          apply Finset.sum_le_sum; intro i _
          have hanti := contrastSeq_antitone (le_refl (1 / 6)) (by norm_num) (hd1 i)
          have hpos := (contrastSeq_bounds (le_refl (1 / 6)) (by norm_num) (d i)).1
          have hsq : (contrastSeq (1 / 6) (d i)) ^ 2 ≤ (contrastSeq (1 / 6) 1) ^ 2 :=
            sq_le_sq' (by linarith) hanti
          linarith [contrastSeq_at_sixth_bound.1]
      _ = (S_le.card : ℝ) * (4 / 9 : ℝ) := by simp
      _ ≤ (3 ^ ℓ₀ : ℝ) * (4 / 9 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          exact_mod_cast htree ℓ₀
      _ ≤ Real.sqrt n * (4 / 9 : ℝ) := mul_le_mul_of_nonneg_right h3_le (by norm_num)
      _ = (4 / 9 : ℝ) * Real.sqrt n := by ring
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hℓ_lb : Real.log n / (2 * Real.log 3) < (ℓ₀ + 1 : ℝ) := by
    have hlog_lt := Real.log_lt_log (Real.sqrt_pos.mpr hn_pos) h3_gt
    rw [Real.log_sqrt hn_pos.le, Real.log_pow] at hlog_lt
    push_cast at hlog_lt
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hS_gt_bound : ∑ i ∈ S_gt, (contrastSeq (1 / 6) (d i)) ^ 2 ≤
      (n : ℝ) * (3 / (3 + Real.log n / Real.log 3)) := by
    have hden_pos : 0 < 3 + Real.log n / Real.log 3 := by positivity
    calc ∑ i ∈ S_gt, (contrastSeq (1 / 6) (d i)) ^ 2
        ≤ ∑ _i ∈ S_gt, (3 / (3 + Real.log n / Real.log 3)) := by
          apply Finset.sum_le_sum; intro i hi
          rw [Finset.mem_filter] at hi
          have hdi : ℓ₀ + 1 ≤ d i := by omega
          have h1 := contrastSeq_at_sixth_bound.2 (d i)
          have h2 : 3 + Real.log n / Real.log 3 ≤ 3 + 2 * (d i : ℝ) := by
            have h3 : (ℓ₀ + 1 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hdi
            have h4 : Real.log n / Real.log 3 < 2 * (ℓ₀ + 1 : ℝ) := by
              rw [div_lt_iff₀ hlog3_pos]
              have := (div_lt_iff₀ (show 0 < 2 * Real.log 3 by positivity)).mp hℓ_lb
              linarith
            linarith
          exact h1.trans (div_le_div_of_nonneg_left (by norm_num) hden_pos h2)
      _ = (S_gt.card : ℝ) * (3 / (3 + Real.log n / Real.log 3)) := by simp
      _ ≤ (n : ℝ) * (3 / (3 + Real.log n / Real.log 3)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : S_gt.card ≤ n := by simpa using Finset.card_le_univ S_gt
          exact_mod_cast this
  -- Combine both terms using `1 + ln n ≤ (2 / √e) √n`, `ln 3 < 11/10` and `exp (1/2) ≥ 79/48`.
  have hlog3_lt : Real.log 3 < 11 / 10 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (x := (11 / 10 : ℝ)) (by norm_num) 6
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hexp_half : (79 / 48 : ℝ) ≤ Real.exp (1 / 2) := by
    have h := Real.sum_le_exp_of_nonneg (x := (1 / 2 : ℝ)) (by norm_num) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h1log_le : 1 + Real.log n ≤ (96 / 79 : ℝ) * Real.sqrt n := by
    have hpos_arg : 0 < Real.sqrt n / Real.exp (1 / 2) := by positivity
    have hlog_le := Real.log_le_sub_one_of_pos hpos_arg
    rw [Real.log_div (Real.sqrt_pos.mpr hn_pos).ne' (Real.exp_pos _).ne',
      Real.log_sqrt hn_pos.le, Real.log_exp] at hlog_le
    -- `hlog_le : Real.log n / 2 - 1 / 2 ≤ Real.sqrt n / Real.exp (1 / 2) - 1`, i.e., `1 + Real.log n ≤ 2 * Real.sqrt n / Real.exp (1 / 2)`.
    have h2 : 2 * Real.sqrt n / Real.exp (1 / 2) ≤ (96 / 79 : ℝ) * Real.sqrt n := by
      rw [div_le_iff₀ (Real.exp_pos _)]
      have : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
      nlinarith
    have hlog_le' : 1 + Real.log n ≤ 2 * (Real.sqrt n / Real.exp (1 / 2)) := by linarith
    have heq : 2 * (Real.sqrt n / Real.exp (1 / 2)) = 2 * Real.sqrt n / Real.exp (1 / 2) := by ring
    linarith
  have hterm1 : (4 / 9 : ℝ) * Real.sqrt n / n ≤ (128 / 237 : ℝ) / (1 + Real.log n) := by
    have hsqrt_pos' : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
    rw [div_le_div_iff₀ hn_pos h1log_pos]
    calc (4 / 9 : ℝ) * Real.sqrt n * (1 + Real.log n)
        ≤ (4 / 9 : ℝ) * Real.sqrt n * ((96 / 79 : ℝ) * Real.sqrt n) :=
          mul_le_mul_of_nonneg_left h1log_le (by positivity)
      _ = (128 / 237 : ℝ) * (Real.sqrt n * Real.sqrt n) := by ring
      _ = (128 / 237 : ℝ) * n := by rw [hsq]
  have hterm2 : 3 / (3 + Real.log n / Real.log 3) < (33 / 10 : ℝ) / (1 + Real.log n) := by
    have hden1 : 0 < 3 + Real.log n / Real.log 3 := by positivity
    rw [div_lt_div_iff₀ hden1 h1log_pos]
    have h1 : 3 * Real.log 3 < 33 / 10 := by linarith
    have h2 : 3 * (1 + Real.log n) = 3 + 3 * Real.log n := by ring
    have h3 : (33 / 10 : ℝ) * (3 + Real.log n / Real.log 3) =
        99 / 10 + (33 / 10 / Real.log 3) * Real.log n := by ring
    have h4 : 3 < 33 / 10 / Real.log 3 := by
      rw [lt_div_iff₀ hlog3_pos]; linarith
    have h5 : 3 * Real.log n ≤ (33 / 10 / Real.log 3) * Real.log n :=
      mul_le_mul_of_nonneg_right h4.le hlog_nn
    linarith
  calc
    (1 / (n : ℝ)) * ∑ i : Fin n, (contrastSeq (1 / 6) (d i)) ^ 2
        = (1 / (n : ℝ)) * ((∑ i ∈ S_le, (contrastSeq (1 / 6) (d i)) ^ 2) +
            (∑ i ∈ S_gt, (contrastSeq (1 / 6) (d i)) ^ 2)) := by rw [hsplit]
    _ ≤ (1 / (n : ℝ)) * ((4 / 9 : ℝ) * Real.sqrt n +
            (n : ℝ) * (3 / (3 + Real.log n / Real.log 3))) := by
        apply mul_le_mul_of_nonneg_left (add_le_add hS_le_bound hS_gt_bound) (by positivity)
    _ = (4 / 9 : ℝ) * Real.sqrt n / n + 3 / (3 + Real.log n / Real.log 3) := by
        field_simp [hn_pos.ne']
    _ < (128 / 237 : ℝ) / (1 + Real.log n) + (33 / 10 : ℝ) / (1 + Real.log n) :=
        add_lt_add_of_le_of_lt hterm1 hterm2
    _ ≤ 4 / (1 + Real.log n) := by
        rw [← add_div, div_le_div_iff_of_pos_right h1log_pos]; norm_num

/-- **Theorem 8 (Part 1: Exact `1/6` lower bound on shared noisy gates).**
If a `3`-input circuit `C` has root set `R` of size `s + 1` whose root transcript is a
postprocessing of `|R|` independent `BSC((1 - b_{d_{v,i}})/2)` observations (where for each
`v ∈ R`, the leaf-depth profile `d_{v,·}` satisfies the ternary tree bound `#{i : d_{v,i} ≤ ℓ} ≤ 3^ℓ`
and `d_{v,i} ≥ 1`), and `C` computes `n`-bit parity (`n ≥ 2`) with margin `ε > 0` at `δ = 1/6`,
then `s + 1 ≥ ε^2 (1 + ln n)`. -/
theorem subpoly_sharing_at_sixth {n s : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (d : Fin (s + 1) → Fin n → ℕ)
    (hd1 : ∀ v i, 1 ≤ d v i)
    (htree : ∀ v ℓ, (Finset.univ.filter (fun i : Fin n => d v i ≤ ℓ)).card ≤ 3 ^ ℓ)
    (hmargin : ∀ i : Fin n, 4 * ε ^ 2 ≤ ∑ v : Fin (s + 1), (contrastSeq (1 / 6) (d v i)) ^ 2) :
    ε ^ 2 * (1 + Real.log n) ≤ (s + 1 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have h1log_pos : 0 < 1 + Real.log n := by linarith
  have havg : 4 * ε ^ 2 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ∑ v : Fin (s + 1), (contrastSeq (1 / 6) (d v i)) ^ 2 := by
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hmargin i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have h1 := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 1 / n by positivity)
    have h2 : (1 / (n : ℝ)) * ((n : ℝ) * (4 * ε ^ 2)) = 4 * ε ^ 2 := by field_simp [hn_pos.ne']
    linarith
  rw [Finset.sum_comm, Finset.mul_sum] at havg
  have hupper : ∑ v : Fin (s + 1), (1 / (n : ℝ)) * ∑ i : Fin n, (contrastSeq (1 / 6) (d v i)) ^ 2 ≤
      (s + 1 : ℝ) * (4 / (1 + Real.log n)) := by
    calc _ ≤ ∑ _v : Fin (s + 1), (4 / (1 + Real.log n)) :=
          Finset.sum_le_sum (fun v _ => (ternary_avg_bound_at_sixth hn (d v) (hd1 v) (htree v)).le)
      _ = (s + 1 : ℝ) * (4 / (1 + Real.log n)) := by simp
  have hcomb : 4 * ε ^ 2 ≤ (s + 1 : ℝ) * (4 / (1 + Real.log n)) := havg.trans hupper
  have hmul := mul_le_mul_of_nonneg_right hcomb h1log_pos.le
  have hR : (s + 1 : ℝ) * (4 / (1 + Real.log n)) * (1 + Real.log n) = 4 * (s + 1 : ℝ) := by
    field_simp [h1log_pos.ne']
  linarith

/-- **Theorem 8 (Part 2: Polynomial sharing lower bound for `δ ∈ (1/6, δ_ES(3))`).**
For `δ ∈ (1/6, 1/2)` with `α := -Real.log ((3/2)(1 - 2δ)) / Real.log 3 ∈ (0, 1/2)`, under the same
ternary-tree leaf-depth profile `d_{v,i}`, parity computation with margin `ε > 0` forces
`s + 1 ≥ 4 (1 - 2α) ε^2 n^{2α}`. -/
theorem subpoly_sharing_gt_sixth {n s : ℕ} (hn : 2 ≤ n) {δ ε : ℝ}
    (hδ_gt : 1 / 6 < δ) (hδ_lt : δ < 1 / 2)
    (hα_lt : -(Real.log ((3 / 2) * (1 - 2 * δ))) / Real.log 3 < 1 / 2)
    (d : Fin (s + 1) → Fin n → ℕ)
    (hd1 : ∀ v i, 1 ≤ d v i)
    (htree : ∀ v ℓ, (Finset.univ.filter (fun i : Fin n => d v i ≤ ℓ)).card ≤ 3 ^ ℓ)
    (hmargin : ∀ i : Fin n, 4 * ε ^ 2 ≤ ∑ v : Fin (s + 1), (contrastSeq δ (d v i)) ^ 2) :
    let α := -(Real.log ((3 / 2) * (1 - 2 * δ))) / Real.log 3
    4 * (1 - 2 * α) * ε ^ 2 * (n : ℝ) ^ (2 * α) ≤ (s + 1 : ℝ) := by
  intro α
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hr_pos : 0 < (3 / 2 : ℝ) * (1 - 2 * δ) := by linarith
  have hr_lt1 : (3 / 2 : ℝ) * (1 - 2 * δ) < 1 := by linarith
  have hα_pos : 0 < α := by
    dsimp [α]; exact div_pos (neg_pos.mpr (Real.log_neg hr_pos hr_lt1)) hlog3_pos
  have h1m2α : 0 < 1 - 2 * α := by linarith
  have hr_eq : (3 / 2 : ℝ) * (1 - 2 * δ) = (3 : ℝ) ^ (-α) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    have : Real.log 3 * (-α) = Real.log ((3 / 2 : ℝ) * (1 - 2 * δ)) := by
      dsimp [α]; field_simp [hlog3_pos.ne']
    rw [this, Real.exp_log hr_pos]
  -- Sort the depths `d v i`: the `(j + 1)`-st smallest satisfies `3 ^ d ≥ j + 1` by the ternary-tree count, so its
  -- squared contrast is at most `(j + 1) ^ (-2α)`; then sum over `j`.
  have hsingle : ∀ v : Fin (s + 1),
      ∑ i : Fin n, (contrastSeq δ (d v i)) ^ 2 ≤ (n : ℝ) ^ (1 - 2 * α) / (1 - 2 * α) := by
    intro v
    let σ : Equiv.Perm (Fin n) := Tuple.sort (d v)
    have hmono : Monotone (d v ∘ σ) := Tuple.monotone_sort (d v)
    have hreidx : ∑ i : Fin n, (contrastSeq δ (d v i)) ^ 2 =
        ∑ j : Fin n, (contrastSeq δ (d v (σ j))) ^ 2 := (Equiv.sum_comp σ _).symm
    rw [hreidx]
    have h3_ge : ∀ j : Fin n, j.1 + 1 ≤ 3 ^ (d v (σ j)) := by
      intro j
      have hsub : (Finset.univ.filter (fun k : Fin n => k ≤ j)).image σ ⊆
          Finset.univ.filter (fun i : Fin n => d v i ≤ d v (σ j)) := by
        intro i hi
        rw [Finset.mem_image] at hi
        obtain ⟨k, hk, rfl⟩ := hi
        rw [Finset.mem_filter] at hk ⊢
        exact ⟨Finset.mem_univ _, hmono hk.2⟩
      have hcard1 : ((Finset.univ.filter (fun k : Fin n => k ≤ j)).image σ).card = j.1 + 1 := by
        rw [Finset.card_image_of_injective _ σ.injective]
        have heq : Finset.univ.filter (fun k : Fin n => k ≤ j) = Finset.Iic j := by
          ext k; simp
        rw [heq, Fin.card_Iic]
      calc j.1 + 1
          = ((Finset.univ.filter (fun k : Fin n => k ≤ j)).image σ).card := hcard1.symm
        _ ≤ (Finset.univ.filter (fun i : Fin n => d v i ≤ d v (σ j))).card := Finset.card_le_card hsub
        _ ≤ 3 ^ (d v (σ j)) := htree v (d v (σ j))
    have hterm : ∀ j : Fin n, (contrastSeq δ (d v (σ j))) ^ 2 ≤ ((j.1 + 1 : ℝ)) ^ (-2 * α) := by
      intro j
      have hpos := (contrastSeq_bounds hδ_gt.le hδ_lt (d v (σ j))).1
      have h1 := contrastSeq_gt_sixth_bound hδ_gt hδ_lt (d v (σ j))
      have hsq : (contrastSeq δ (d v (σ j))) ^ 2 ≤ (((3 / 2) * (1 - 2 * δ)) ^ (d v (σ j))) ^ 2 :=
        sq_le_sq' (by linarith) h1
      have hpow_eq : (((3 / 2) * (1 - 2 * δ)) ^ (d v (σ j))) ^ 2 =
          ((3 ^ (d v (σ j)) : ℕ) : ℝ) ^ (-2 * α) := by
        rw [hr_eq, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        congr 1; ring
      rw [hpow_eq] at hsq
      have h3_ge_r : (j.1 + 1 : ℝ) ≤ ((3 ^ (d v (σ j)) : ℕ) : ℝ) := by exact_mod_cast h3_ge j
      have hrpow_le : ((3 ^ (d v (σ j)) : ℕ) : ℝ) ^ (-2 * α) ≤ (j.1 + 1 : ℝ) ^ (-2 * α) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h3_ge_r (by linarith)
      exact hsq.trans hrpow_le
    -- Elementary telescoping bound: `∑_{j=0}^{n-1} (j + 1)^(-2α) ≤ n^(1 - 2α) / (1 - 2α)`.
    have htele : ∀ m : ℕ, 1 ≤ m →
        ∑ k ∈ Finset.range m, ((k + 1 : ℝ)) ^ (-2 * α) ≤ (m : ℝ) ^ (1 - 2 * α) / (1 - 2 * α) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp; exact one_le_inv₀ h1m2α |>.mpr (by linarith)
        · have hm1 : 1 ≤ m := by omega
          rw [Finset.sum_range_succ]
          have hih := ih hm1
          have hstep : ((m + 1 : ℝ)) ^ (-2 * α) ≤
              (((m + 1 : ℕ) : ℝ) ^ (1 - 2 * α) - (m : ℝ) ^ (1 - 2 * α)) / (1 - 2 * α) := by
            have hm_pos : (0 : ℝ) < m := by positivity
            have hm1_pos : (0 : ℝ) < m + 1 := by positivity
            have hgm : ((m : ℝ) / (m + 1 : ℝ)) ^ (1 - 2 * α) * (1 : ℝ) ^ (2 * α) ≤
                (1 - 2 * α) * ((m : ℝ) / (m + 1 : ℝ)) + (2 * α) * 1 :=
              Real.geom_mean_le_arith_mean2_weighted (by linarith) (by linarith) (by positivity)
                (by norm_num) (by ring)
            rw [Real.one_rpow, mul_one, mul_one] at hgm
            -- `((m / (m+1))^(1 - 2α)) ≤ (1 - 2α) * (m / (m+1)) + 2α = 1 - (1 - 2α) / (m + 1)`.
            rw [Real.div_rpow hm_pos.le hm1_pos.le] at hgm
            have hmul := mul_le_mul_of_nonneg_right hgm (Real.rpow_nonneg hm1_pos.le (1 - 2 * α))
            rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hm1_pos _).ne'] at hmul
            have hsplit_pow : (m + 1 : ℝ) ^ (1 - 2 * α) = (m + 1 : ℝ) * (m + 1 : ℝ) ^ (-2 * α) := by
              rw [← Real.rpow_one_add' hm1_pos.le (by linarith)]; congr 1; ring
            rw [le_div_iff₀ h1m2α]
            push_cast
            have hsimp : ((1 - 2 * α) * ((m : ℝ) / (m + 1 : ℝ)) + 2 * α) * (m + 1 : ℝ) ^ (1 - 2 * α) =
                (m + 1 : ℝ) ^ (1 - 2 * α) - (1 - 2 * α) * (m + 1 : ℝ) ^ (-2 * α) := by
              rw [hsplit_pow]; field_simp [hm1_pos.ne']; ring
            linarith
          have hadd := add_le_add hih hstep
          have hcancel : (m : ℝ) ^ (1 - 2 * α) / (1 - 2 * α) +
              (((m + 1 : ℕ) : ℝ) ^ (1 - 2 * α) - (m : ℝ) ^ (1 - 2 * α)) / (1 - 2 * α) =
              ((m + 1 : ℕ) : ℝ) ^ (1 - 2 * α) / (1 - 2 * α) := by ring
          linarith
    calc ∑ j : Fin n, (contrastSeq δ (d v (σ j))) ^ 2
        ≤ ∑ j : Fin n, ((j.1 + 1 : ℝ)) ^ (-2 * α) := Finset.sum_le_sum (fun j _ => hterm j)
      _ = ∑ k ∈ Finset.range n, ((k + 1 : ℝ)) ^ (-2 * α) :=
          Fin.sum_univ_eq_sum_range (fun k => ((k + 1 : ℝ)) ^ (-2 * α)) n
      _ ≤ (n : ℝ) ^ (1 - 2 * α) / (1 - 2 * α) := htele n (by omega)
  have hsum_all : (n : ℝ) * (4 * ε ^ 2) ≤ (s + 1 : ℝ) * ((n : ℝ) ^ (1 - 2 * α) / (1 - 2 * α)) := by
    calc (n : ℝ) * (4 * ε ^ 2)
        = ∑ _i : Fin n, (4 * ε ^ 2) := by simp
      _ ≤ ∑ i : Fin n, ∑ v : Fin (s + 1), (contrastSeq δ (d v i)) ^ 2 :=
          Finset.sum_le_sum (fun i _ => hmargin i)
      _ = ∑ v : Fin (s + 1), ∑ i : Fin n, (contrastSeq δ (d v i)) ^ 2 := Finset.sum_comm
      _ ≤ ∑ _v : Fin (s + 1), ((n : ℝ) ^ (1 - 2 * α) / (1 - 2 * α)) :=
          Finset.sum_le_sum (fun v _ => hsingle v)
      _ = (s + 1 : ℝ) * ((n : ℝ) ^ (1 - 2 * α) / (1 - 2 * α)) := by simp
  have hpow_mul : (n : ℝ) ^ (1 - 2 * α) * (n : ℝ) ^ (2 * α) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; simp
  have hmul := mul_le_mul_of_nonneg_right hsum_all (show (0 : ℝ) ≤ (1 - 2 * α) * (n : ℝ) ^ (2 * α) by positivity)
  have hL : (n : ℝ) * (4 * ε ^ 2) * ((1 - 2 * α) * (n : ℝ) ^ (2 * α)) =
      (n : ℝ) * (4 * (1 - 2 * α) * ε ^ 2 * (n : ℝ) ^ (2 * α)) := by ring
  have hR : (s + 1 : ℝ) * ((n : ℝ) ^ (1 - 2 * α) / (1 - 2 * α)) * ((1 - 2 * α) * (n : ℝ) ^ (2 * α)) =
      (n : ℝ) * (s + 1 : ℝ) := by
    have : ((n : ℝ) ^ (1 - 2 * α) / (1 - 2 * α)) * ((1 - 2 * α) * (n : ℝ) ^ (2 * α)) =
        (n : ℝ) ^ (1 - 2 * α) * (n : ℝ) ^ (2 * α) := by field_simp [h1m2α.ne']
    rw [mul_assoc, this, hpow_mul, mul_comm]
  rw [hL, hR] at hmul
  exact le_of_mul_le_mul_left hmul hn_pos

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
