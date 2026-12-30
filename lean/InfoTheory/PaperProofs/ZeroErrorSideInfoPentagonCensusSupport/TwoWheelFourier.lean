import InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensusSupport.WeightedDuality
import InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensusSupport.PentagonCubeBarrier

/-!
# Two-Wheel-Map Fourier-Stability Criterion and Strict Separation (Theorem 3 & Corollary 1)

This module proves **Theorem 3** and **Corollary 1**:
- Discrete Fourier transform and inversion on `ZMod 5` (in pure real arithmetic).
- Convolution identity `|d̂(1)| = |û(1)| · |û(2)|` and harmonic-removal projection to the
  two one-parameter families `u'(t)` (`m' = 1, 2`) within `3600 δ` in `ℓ¹`.
- Interval confinement `t ∈ [0, T]` and exact rational degree-3 Bernstein certificates
  for the two 10-word independent sets `I₁, I₂ ⊂ (ZMod 5)³` from Table III.
- `two_wheel_map_bound`: any graph `G` with an induced `C₅` and homomorphisms `f, h : G →g W₅`
  satisfying hypotheses (i) and (ii) obeys
  `χ_∞(G) ≤ ((1 + √5)⁻¹ + 10⁻⁷)⁻¹ < 3.2360670 < 1 + √5`.
- Instantiations for `Q9, Q10, Q12, Q14` via the explicit Table IV homomorphisms.
- `corollary_q9_strict` (**Corollary 1**): for every `P ∈ Δ(C₅)`,
  `H(P) + P(0) + P(2) - C(C₅, P) ≤ log₂(((1 + √5)⁻¹ + 10⁻⁷)⁻¹) < log₂(1 + √5)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Known
open InfoTheory.Known.Certificates.ZeroErrorSourceCodingSideInfo

namespace InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus

/-! ## Constants and rational brackets -/

private noncomputable def cConst : ℝ := 1 / Real.sqrt 5
private noncomputable def rConst : ℝ := 1 / (1 + Real.sqrt 5)
private noncomputable def phiConst : ℝ := (1 + Real.sqrt 5) / 2
private noncomputable def deltaConst : ℝ := 1 / 10000000

private theorem sqrt5_bracket : (2.2360679774 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.2360679776 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

private theorem cConst_bracket : (0.4472135954 : ℝ) < cConst ∧ cConst < 0.4472135956 := by
  have h := sqrt5_bracket
  have hpos : 0 < Real.sqrt 5 := by linarith
  unfold cConst
  constructor
  · rw [lt_div_iff₀ hpos]; linarith
  · rw [div_lt_iff₀ hpos]; linarith

private theorem phiConst_bracket : (1.6180339887 : ℝ) < phiConst ∧ phiConst < 1.6180339889 := by
  have h := sqrt5_bracket
  unfold phiConst
  constructor <;> linarith

private theorem rConst_eq_c_div : rConst = cConst / (1 + cConst) := by
  unfold rConst cConst
  have hpos : 0 < Real.sqrt 5 := by positivity
  have h1 : 0 < 1 + 1 / Real.sqrt 5 := by positivity
  field_simp [hpos.ne', h1.ne']
  ring

private theorem rConst_rel : rConst = cConst * (1 - rConst) := by
  unfold rConst cConst
  have hpos : 0 < Real.sqrt 5 := by positivity
  field_simp [hpos.ne']
  ring

private theorem two_wheel_numeric_ceiling :
    1 / (rConst + deltaConst) < (3.2360670 : ℝ) ∧ (3.2360670 : ℝ) < 1 + Real.sqrt 5 := by
  have h := sqrt5_bracket
  have hrpos : 0 < rConst + deltaConst := by
    unfold rConst deltaConst; positivity
  constructor
  · rw [div_lt_iff₀ hrpos]
    unfold rConst deltaConst
    have h1 : (0 : ℝ) < 1 + Real.sqrt 5 := by linarith
    have h2 : (1 / (1 + Real.sqrt 5) + 1 / 10000000) * (1 + Real.sqrt 5) =
        1 + (1 + Real.sqrt 5) / 10000000 := by field_simp [h1.ne']
    nlinarith
  · linarith

/-! ## Exact trigonometric values and real Fourier transform on `ZMod 5` -/

private theorem cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (phiConst - 1) / 2 := by
  have h := Real.cos_pi_div_five
  have h2 : Real.cos (2 * Real.pi / 5) = 2 * Real.cos (Real.pi / 5) ^ 2 - 1 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul]
  rw [h2, h]
  unfold phiConst
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private theorem cos_four_pi_div_five : Real.cos (4 * Real.pi / 5) = -phiConst / 2 := by
  rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub, Real.cos_pi_div_five]
  unfold phiConst; ring

private noncomputable def ang5 (k : ℕ) (j : ZMod 5) : ℝ :=
  2 * Real.pi * (k : ℝ) * (j.val : ℝ) / 5

private noncomputable def fCos (v : ZMod 5 → ℝ) (k : ℕ) : ℝ :=
  ∑ j : ZMod 5, v j * Real.cos (ang5 k j)

private noncomputable def fSin (v : ZMod 5 → ℝ) (k : ℕ) : ℝ :=
  ∑ j : ZMod 5, v j * Real.sin (ang5 k j)

private noncomputable def fNorm (v : ZMod 5 → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt ((fCos v k) ^ 2 + (fSin v k) ^ 2)

private lemma fin2_eq (m' : Fin 2) : m' = 0 ∨ m' = 1 := by revert m'; decide
private lemma zmod5_eq (j : ZMod 5) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by revert j; decide

private theorem sum_zmod5 (f : ZMod 5 → ℝ) :
    ∑ j : ZMod 5, f j = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [show (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} by decide]
  have hnd : (0 : ZMod 5) ∉ ({1, 2, 3, 4} : Finset (ZMod 5)) ∧
      (1 : ZMod 5) ∉ ({2, 3, 4} : Finset (ZMod 5)) ∧
      (2 : ZMod 5) ∉ ({3, 4} : Finset (ZMod 5)) ∧
      (3 : ZMod 5) ∉ ({4} : Finset (ZMod 5)) := by decide
  simp [hnd, add_assoc]

private theorem ang5_sub_cos (k : ℕ) (i j : ZMod 5) :
    Real.cos (ang5 k i - ang5 k j) = Real.cos (ang5 k (i - j)) := by
  -- Both angles differ by a multiple of `2 * π`
  have hmod : ((i.val : ℤ) - (j.val : ℤ)) % 5 = ((i - j).val : ℤ) := by
    revert i j; decide
  set q : ℤ := ((i.val : ℤ) - (j.val : ℤ)) / 5
  have hdiv : (i.val : ℤ) - (j.val : ℤ) = 5 * q + ((i - j).val : ℤ) := by omega
  have hang : ang5 k i - ang5 k j = ang5 k (i - j) + (q * k : ℤ) * (2 * Real.pi) := by
    unfold ang5
    have hR : (i.val : ℝ) - (j.val : ℝ) = 5 * (q : ℝ) + ((i - j).val : ℝ) := by exact_mod_cast hdiv
    push_cast
    linear_combination (2 * Real.pi * (k : ℝ) / 5) * hR
  rw [hang, Real.cos_add_int_mul_two_pi]

private theorem ang5_add_cos (k : ℕ) (i j : ZMod 5) :
    Real.cos (ang5 k i + ang5 k j) = Real.cos (ang5 k (i + j)) := by
  have hmod : ((i.val : ℤ) + (j.val : ℤ)) % 5 = ((i + j).val : ℤ) := by
    revert i j; decide
  set q : ℤ := ((i.val : ℤ) + (j.val : ℤ)) / 5
  have hdiv : (i.val : ℤ) + (j.val : ℤ) = 5 * q + ((i + j).val : ℤ) := by omega
  have hang : ang5 k i + ang5 k j = ang5 k (i + j) + (q * k : ℤ) * (2 * Real.pi) := by
    unfold ang5
    have hR : (i.val : ℝ) + (j.val : ℝ) = 5 * (q : ℝ) + ((i + j).val : ℝ) := by exact_mod_cast hdiv
    push_cast
    linear_combination (2 * Real.pi * (k : ℝ) / 5) * hR
  rw [hang, Real.cos_add_int_mul_two_pi]

private theorem ang5_sub_sin (k : ℕ) (i j : ZMod 5) :
    Real.sin (ang5 k i - ang5 k j) = Real.sin (ang5 k (i - j)) := by
  have hmod : ((i.val : ℤ) - (j.val : ℤ)) % 5 = ((i - j).val : ℤ) := by
    revert i j; decide
  set q : ℤ := ((i.val : ℤ) - (j.val : ℤ)) / 5
  have hdiv : (i.val : ℤ) - (j.val : ℤ) = 5 * q + ((i - j).val : ℤ) := by omega
  have hang : ang5 k i - ang5 k j = ang5 k (i - j) + (q * k : ℤ) * (2 * Real.pi) := by
    unfold ang5
    have hR : (i.val : ℝ) - (j.val : ℝ) = 5 * (q : ℝ) + ((i - j).val : ℝ) := by exact_mod_cast hdiv
    push_cast
    linear_combination (2 * Real.pi * (k : ℝ) / 5) * hR
  rw [hang, Real.sin_add_int_mul_two_pi]

private theorem sum_cos_ang5_zero {k : ℕ} (hk : k = 1 ∨ k = 2) :
    ∑ j : ZMod 5, Real.cos (ang5 k j) = 0 := by
  rw [sum_zmod5]
  rcases hk with rfl | rfl <;> unfold ang5 <;> simp only [Nat.cast_one, Nat.cast_ofNat,
    ZMod.val_zero, show (1 : ZMod 5).val = 1 from rfl, show (2 : ZMod 5).val = 2 from rfl,
    show (3 : ZMod 5).val = 3 from rfl, show (4 : ZMod 5).val = 4 from rfl,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  · have h3 : Real.cos (2 * Real.pi * 1 * 3 / 5) = Real.cos (4 * Real.pi / 5) := by
      rw [show 2 * Real.pi * 1 * 3 / 5 = -(4 * Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg]
    have h4 : Real.cos (2 * Real.pi * 1 * 4 / 5) = Real.cos (2 * Real.pi / 5) := by
      rw [show 2 * Real.pi * 1 * 4 / 5 = -(2 * Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg]
    rw [show 2 * Real.pi * 1 * 0 / 5 = 0 by ring, Real.cos_zero,
      show 2 * Real.pi * 1 * 1 / 5 = 2 * Real.pi / 5 by ring,
      show 2 * Real.pi * 1 * 2 / 5 = 4 * Real.pi / 5 by ring, h3, h4,
      cos_two_pi_div_five, cos_four_pi_div_five]
    ring
  · have h2 : Real.cos (2 * Real.pi * 2 * 2 / 5) = Real.cos (2 * Real.pi / 5) := by
      rw [show 2 * Real.pi * 2 * 2 / 5 = -(2 * Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg]
    have h3 : Real.cos (2 * Real.pi * 2 * 3 / 5) = Real.cos (2 * Real.pi / 5) := by
      rw [show 2 * Real.pi * 2 * 3 / 5 = 2 * Real.pi / 5 + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi]
    have h4 : Real.cos (2 * Real.pi * 2 * 4 / 5) = Real.cos (4 * Real.pi / 5) := by
      rw [show 2 * Real.pi * 2 * 4 / 5 = -(4 * Real.pi / 5) + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg]
    rw [show 2 * Real.pi * 2 * 0 / 5 = 0 by ring, Real.cos_zero,
      show 2 * Real.pi * 2 * 1 / 5 = 4 * Real.pi / 5 by ring, h2, h3, h4,
      cos_two_pi_div_five, cos_four_pi_div_five]
    ring

private theorem sum_sin_ang5_zero {k : ℕ} (hk : k = 1 ∨ k = 2) :
    ∑ j : ZMod 5, Real.sin (ang5 k j) = 0 := by
  rw [sum_zmod5]
  rcases hk with rfl | rfl <;> unfold ang5 <;> simp only [Nat.cast_one, Nat.cast_ofNat,
    ZMod.val_zero, show (1 : ZMod 5).val = 1 from rfl, show (2 : ZMod 5).val = 2 from rfl,
    show (3 : ZMod 5).val = 3 from rfl, show (4 : ZMod 5).val = 4 from rfl,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  · have h3 : Real.sin (2 * Real.pi * 1 * 3 / 5) = -Real.sin (4 * Real.pi / 5) := by
      rw [show 2 * Real.pi * 1 * 3 / 5 = -(4 * Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg]
    have h4 : Real.sin (2 * Real.pi * 1 * 4 / 5) = -Real.sin (2 * Real.pi / 5) := by
      rw [show 2 * Real.pi * 1 * 4 / 5 = -(2 * Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg]
    rw [show 2 * Real.pi * 1 * 0 / 5 = 0 by ring, Real.sin_zero,
      show 2 * Real.pi * 1 * 1 / 5 = 2 * Real.pi / 5 by ring,
      show 2 * Real.pi * 1 * 2 / 5 = 4 * Real.pi / 5 by ring, h3, h4]
    ring
  · have h2 : Real.sin (2 * Real.pi * 2 * 2 / 5) = -Real.sin (2 * Real.pi / 5) := by
      rw [show 2 * Real.pi * 2 * 2 / 5 = -(2 * Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg]
    have h3 : Real.sin (2 * Real.pi * 2 * 3 / 5) = Real.sin (2 * Real.pi / 5) := by
      rw [show 2 * Real.pi * 2 * 3 / 5 = 2 * Real.pi / 5 + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi]
    have h4 : Real.sin (2 * Real.pi * 2 * 4 / 5) = -Real.sin (4 * Real.pi / 5) := by
      rw [show 2 * Real.pi * 2 * 4 / 5 = -(4 * Real.pi / 5) + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg]
    rw [show 2 * Real.pi * 2 * 0 / 5 = 0 by ring, Real.sin_zero,
      show 2 * Real.pi * 2 * 1 / 5 = 4 * Real.pi / 5 by ring, h2, h3, h4]
    ring

/-- **Fourier inversion on `ZMod 5`:** for any `v : ZMod 5 → ℝ` with `∑ j, v j = 1`,
`v j = 1/5 + (2/5) Re(v̂(1) e^{-2πij/5}) + (2/5) Re(v̂(2) e^{-4πij/5})`. -/
private theorem fourier_inversion_zmod5 (v : ZMod 5 → ℝ) (hsum : ∑ j : ZMod 5, v j = 1) (j : ZMod 5) :
    v j = 1 / 5 + (2 / 5) * (fCos v 1 * Real.cos (ang5 1 j) + fSin v 1 * Real.sin (ang5 1 j)) +
                  (2 / 5) * (fCos v 2 * Real.cos (ang5 2 j) + fSin v 2 * Real.sin (ang5 2 j)) := by
  -- Kernel identity: `1/5 + (2/5) cos(2π d / 5) + (2/5) cos(4π d / 5) = if d = 0 then 1 else 0`
  have hker : ∀ d : ZMod 5, 1 / 5 + (2 / 5) * Real.cos (ang5 1 d) + (2 / 5) * Real.cos (ang5 2 d) =
      if d = 0 then 1 else 0 := by
    intro d
    fin_cases d
    · change 1 / 5 + 2 / 5 * Real.cos (ang5 1 0) + 2 / 5 * Real.cos (ang5 2 0) = if (0 : ZMod 5) = 0 then 1 else 0
      simp only [ite_true, ang5, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero]
      norm_num
    · have hne : (1 : ZMod 5) ≠ 0 := by decide
      change 1 / 5 + 2 / 5 * Real.cos (ang5 1 1) + 2 / 5 * Real.cos (ang5 2 1) = if (1 : ZMod 5) = 0 then 1 else 0
      simp only [hne, ite_false, ang5, show (1 : ZMod 5).val = 1 from rfl, Nat.cast_one, Nat.cast_ofNat]
      rw [show 2 * Real.pi * 1 * 1 / 5 = 2 * Real.pi / 5 by ring,
        show 2 * Real.pi * 2 * 1 / 5 = 4 * Real.pi / 5 by ring,
        cos_two_pi_div_five, cos_four_pi_div_five]; ring
    · have hne : (2 : ZMod 5) ≠ 0 := by decide
      change 1 / 5 + 2 / 5 * Real.cos (ang5 1 2) + 2 / 5 * Real.cos (ang5 2 2) = if (2 : ZMod 5) = 0 then 1 else 0
      simp only [hne, ite_false, ang5, show (2 : ZMod 5).val = 2 from rfl, Nat.cast_one, Nat.cast_ofNat]
      have h22 : Real.cos (2 * Real.pi * 2 * 2 / 5) = Real.cos (2 * Real.pi / 5) := by
        rw [show 2 * Real.pi * 2 * 2 / 5 = -(2 * Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
          Real.cos_add_int_mul_two_pi, Real.cos_neg]
      rw [show 2 * Real.pi * 1 * 2 / 5 = 4 * Real.pi / 5 by ring, h22,
        cos_two_pi_div_five, cos_four_pi_div_five]; ring
    · have hne : (3 : ZMod 5) ≠ 0 := by decide
      change 1 / 5 + 2 / 5 * Real.cos (ang5 1 3) + 2 / 5 * Real.cos (ang5 2 3) = if (3 : ZMod 5) = 0 then 1 else 0
      simp only [hne, ite_false, ang5, show (3 : ZMod 5).val = 3 from rfl, Nat.cast_one, Nat.cast_ofNat]
      have h13 : Real.cos (2 * Real.pi * 1 * 3 / 5) = Real.cos (4 * Real.pi / 5) := by
        rw [show 2 * Real.pi * 1 * 3 / 5 = -(4 * Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
          Real.cos_add_int_mul_two_pi, Real.cos_neg]
      have h23 : Real.cos (2 * Real.pi * 2 * 3 / 5) = Real.cos (2 * Real.pi / 5) := by
        rw [show 2 * Real.pi * 2 * 3 / 5 = 2 * Real.pi / 5 + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
          Real.cos_add_int_mul_two_pi]
      rw [h13, h23, cos_two_pi_div_five, cos_four_pi_div_five]; ring
    · have hne : (4 : ZMod 5) ≠ 0 := by decide
      change 1 / 5 + 2 / 5 * Real.cos (ang5 1 4) + 2 / 5 * Real.cos (ang5 2 4) = if (4 : ZMod 5) = 0 then 1 else 0
      simp only [hne, ite_false, ang5, show (4 : ZMod 5).val = 4 from rfl, Nat.cast_one, Nat.cast_ofNat]
      have h14 : Real.cos (2 * Real.pi * 1 * 4 / 5) = Real.cos (2 * Real.pi / 5) := by
        rw [show 2 * Real.pi * 1 * 4 / 5 = -(2 * Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
          Real.cos_add_int_mul_two_pi, Real.cos_neg]
      have h24 : Real.cos (2 * Real.pi * 2 * 4 / 5) = Real.cos (4 * Real.pi / 5) := by
        rw [show 2 * Real.pi * 2 * 4 / 5 = -(4 * Real.pi / 5) + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
          Real.cos_add_int_mul_two_pi, Real.cos_neg]
      rw [h14, h24, cos_two_pi_div_five, cos_four_pi_div_five]; ring
  have hterm : ∀ k : ℕ, fCos v k * Real.cos (ang5 k j) + fSin v k * Real.sin (ang5 k j) =
      ∑ i : ZMod 5, v i * Real.cos (ang5 k (i - j)) := by
    intro k
    unfold fCos fSin
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ang5_sub_cos k i j, Real.cos_sub]
    ring
  rw [hterm 1, hterm 2,
    show (1 / 5 : ℝ) = ∑ i : ZMod 5, v i * (1 / 5) by rw [← Finset.sum_mul, hsum, one_mul]]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hrew : ∑ i : ZMod 5, (v i * (1 / 5) + 2 / 5 * (v i * Real.cos (ang5 1 (i - j))) +
      2 / 5 * (v i * Real.cos (ang5 2 (i - j)))) =
      ∑ i : ZMod 5, v i * (if i - j = 0 then 1 else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hker (i - j)]; ring
  rw [hrew]
  symm
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have : i - j ≠ 0 := sub_ne_zero.mpr hij
    simp [this]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Convolution identity for `d_z = ∑_i u_i u_{2i + z}`: `|d̂(1)| = |û(1)| · |û(2)|`. -/
private theorem fourier_conv_norm (u : ZMod 5 → ℝ) :
    fNorm (fun z => ∑ i : ZMod 5, u i * u (2 * i + z)) 1 = fNorm u 1 * fNorm u 2 := by
  let d : ZMod 5 → ℝ := fun z => ∑ i : ZMod 5, u i * u (2 * i + z)
  -- `ang5 1 (j - 2*i) = ang5 1 j - ang5 2 i` mod `2π`
  have hcos_eq : ∀ i j : ZMod 5, Real.cos (ang5 1 (j - 2 * i)) = Real.cos (ang5 1 j - ang5 2 i) := by
    intro i j
    have hmod : ((j.val : ℤ) - 2 * (i.val : ℤ)) % 5 = ((j - 2 * i).val : ℤ) := by revert i j; decide
    set q : ℤ := ((j.val : ℤ) - 2 * (i.val : ℤ)) / 5
    have hdiv : (j.val : ℤ) - 2 * (i.val : ℤ) = 5 * q + ((j - 2 * i).val : ℤ) := by omega
    have hang : ang5 1 j - ang5 2 i = ang5 1 (j - 2 * i) + q * (2 * Real.pi) := by
      unfold ang5
      have hR : (j.val : ℝ) - 2 * (i.val : ℝ) = 5 * (q : ℝ) + ((j - 2 * i).val : ℝ) := by exact_mod_cast hdiv
      push_cast; linear_combination (2 * Real.pi / 5) * hR
    rw [hang, Real.cos_add_int_mul_two_pi]
  have hsin_eq : ∀ i j : ZMod 5, Real.sin (ang5 1 (j - 2 * i)) = Real.sin (ang5 1 j - ang5 2 i) := by
    intro i j
    have hmod : ((j.val : ℤ) - 2 * (i.val : ℤ)) % 5 = ((j - 2 * i).val : ℤ) := by revert i j; decide
    set q : ℤ := ((j.val : ℤ) - 2 * (i.val : ℤ)) / 5
    have hdiv : (j.val : ℤ) - 2 * (i.val : ℤ) = 5 * q + ((j - 2 * i).val : ℤ) := by omega
    have hang : ang5 1 j - ang5 2 i = ang5 1 (j - 2 * i) + q * (2 * Real.pi) := by
      unfold ang5
      have hR : (j.val : ℝ) - 2 * (i.val : ℝ) = 5 * (q : ℝ) + ((j - 2 * i).val : ℝ) := by exact_mod_cast hdiv
      push_cast; linear_combination (2 * Real.pi / 5) * hR
    rw [hang, Real.sin_add_int_mul_two_pi]
  have hC : fCos d 1 = fCos u 1 * fCos u 2 + fSin u 1 * fSin u 2 := by
    unfold fCos fSin d
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hshift : ∀ i : ZMod 5, ∑ z : ZMod 5, u i * u (2 * i + z) * Real.cos (ang5 1 z) =
        ∑ j : ZMod 5, u i * u j * Real.cos (ang5 1 (j - 2 * i)) := by
      intro i
      refine Equiv.sum_comp (Equiv.subRight (2 * i)) (fun z => u i * u (2 * i + z) * Real.cos (ang5 1 z)) |>.symm.trans ?_
      refine Finset.sum_congr rfl fun j _ => by simp [add_sub_cancel]
    simp only [hshift, hcos_eq, Real.cos_sub]
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hS : fSin d 1 = fSin u 1 * fCos u 2 - fCos u 1 * fSin u 2 := by
    unfold fCos fSin d
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hshift : ∀ i : ZMod 5, ∑ z : ZMod 5, u i * u (2 * i + z) * Real.sin (ang5 1 z) =
        ∑ j : ZMod 5, u i * u j * Real.sin (ang5 1 (j - 2 * i)) := by
      intro i
      refine Equiv.sum_comp (Equiv.subRight (2 * i)) (fun z => u i * u (2 * i + z) * Real.sin (ang5 1 z)) |>.symm.trans ?_
      refine Finset.sum_congr rfl fun j _ => by simp [add_sub_cancel]
    simp only [hshift, hsin_eq, Real.sin_sub]
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  unfold fNorm
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  rw [hC, hS]; ring

/-- Bound `fNorm d 1 ≤ ∑ e_z` when `e_z = M - d_z ≥ 0`. -/
private theorem fNorm_le_sum_residual (d : ZMod 5 → ℝ) (M : ℝ) (he : ∀ z, 0 ≤ M - d z) :
    fNorm d 1 ≤ ∑ z : ZMod 5, (M - d z) := by
  let e : ZMod 5 → ℝ := fun z => M - d z
  have hC : fCos d 1 = -fCos e 1 := by
    unfold fCos e
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_cos_ang5_zero (Or.inl rfl),
      mul_zero, zero_sub, neg_neg]
  have hS : fSin d 1 = -fSin e 1 := by
    unfold fSin e
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sin_ang5_zero (Or.inl rfl),
      mul_zero, zero_sub, neg_neg]
  have hsq : (fCos d 1) ^ 2 + (fSin d 1) ^ 2 ≤ (∑ z : ZMod 5, e z) ^ 2 := by
    rw [hC, hS, neg_sq, neg_sq]
    unfold fCos fSin
    rw [sq, sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have hcos : Real.cos (ang5 1 z) * Real.cos (ang5 1 w) +
        Real.sin (ang5 1 z) * Real.sin (ang5 1 w) = Real.cos (ang5 1 z - ang5 1 w) :=
      (Real.cos_sub _ _).symm
    have hrew : e z * Real.cos (ang5 1 z) * (e w * Real.cos (ang5 1 w)) +
        e z * Real.sin (ang5 1 z) * (e w * Real.sin (ang5 1 w)) =
        e z * e w * Real.cos (ang5 1 z - ang5 1 w) := by rw [← hcos]; ring
    rw [hrew]
    have hprod : 0 ≤ e z * e w := mul_nonneg (he z) (he w)
    nlinarith [Real.cos_le_one (ang5 1 z - ang5 1 w)]
  have hsum_nn : 0 ≤ ∑ z : ZMod 5, e z := Finset.sum_nonneg fun z _ => he z
  unfold fNorm
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hsum_nn)

/-- One-parameter family `u'(t)` for `m' = 1` (`m = 2`) and `m' = 2` (`m = 1`), Table III. -/
private noncomputable def familyU (m' : Fin 2) (t : ℝ) (j : ZMod 5) : ℝ :=
  match m' with
  | 0 =>
    -- `m' = 1`: `b0 = (3c - 1)/2`, `d0 = (3 - 5c)/4`, `ℓ = φ`
    if j = 0 then cConst / 2 + t
    else if j = 1 then (3 * cConst - 1) / 2
    else if j = 2 then cConst / 2 - t
    else if j = 3 then (3 - 5 * cConst) / 4 + phiConst * t
    else (3 - 5 * cConst) / 4 - phiConst * t
  | 1 =>
    -- `m' = 2`: `b0 = (1 - c)/2`, `d0 = (1 - c)/4`, `ℓ = 1 - φ`
    if j = 0 then cConst / 2 + t
    else if j = 1 then (1 - cConst) / 2
    else if j = 2 then cConst / 2 - t
    else if j = 3 then (1 - cConst) / 4 + (1 - phiConst) * t
    else (1 - cConst) / 4 - (1 - phiConst) * t

/-- Exact formula for a single-harmonic vector `z` on `ZMod 5` in terms of `s₀ = z 0 + z 2`
and `t = (z 0 - z 2) / 2`. -/
private theorem single_harmonic_param (m' : Fin 2) (A B : ℝ) :
    let m : ℕ := if m' = 0 then 2 else 1
    let z : ZMod 5 → ℝ := fun j => 1 / 5 + (2 / 5) * (A * Real.cos (ang5 m j) + B * Real.sin (ang5 m j))
    let s0 : ℝ := z 0 + z 2
    let t : ℝ := (z 0 - z 2) / 2
    let cosθ : ℝ := if m' = 0 then -phiConst / 2 else (phiConst - 1) / 2
    let b_s0 : ℝ := 1 / 5 + (s0 - 2 / 5) / (2 * cosθ)
    let d_s0 : ℝ := (1 - s0 - b_s0) / 2
    z 0 = s0 / 2 + t ∧
    z 1 = b_s0 ∧
    z 2 = s0 / 2 - t ∧
    z 3 = d_s0 - 2 * t * cosθ ∧
    z 4 = d_s0 + 2 * t * cosθ := by
  have hphi2 : phiConst ^ 2 = phiConst + 1 := by
    unfold phiConst; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hphi3 : phiConst ^ 3 = 2 * phiConst + 1 := by
    linear_combination (phiConst + 1) * hphi2
  have hphi_pos : 0 < phiConst := by linarith [phiConst_bracket.1]
  have hphim1_pos : 0 < phiConst - 1 := by linarith [phiConst_bracket.1]
  -- Useful trig identities for `sin(4π/5) = sin(2π/5) * (φ - 1)`? Wait: `sin(4π/5) = sin(π/5)` and
  -- `sin(2π/5) = 2 sin(π/5) cos(π/5) = φ * sin(π/5) = φ * sin(4π/5)`!
  have hsin_ratio : Real.sin (2 * Real.pi / 5) = phiConst * Real.sin (4 * Real.pi / 5) := by
    have h1 : Real.sin (4 * Real.pi / 5) = Real.sin (Real.pi / 5) := by
      rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.sin_pi_sub]
    rw [h1, show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.sin_two_mul, Real.cos_pi_div_five]
    unfold phiConst; ring
  -- Evaluate `cos` and `sin` at `ang5 m j` for `m = 2` (`m' = 0`) and `m = 1` (`m' = 1`)
  rcases fin2_eq m' with rfl | rfl
  · -- `m' = 0`, `m = 2`, `cosθ = -φ / 2`
    simp only [ite_true]
    have hc0 : Real.cos (ang5 2 0) = 1 := by unfold ang5; simp
    have hs0 : Real.sin (ang5 2 0) = 0 := by unfold ang5; simp
    have hc1 : Real.cos (ang5 2 1) = -phiConst / 2 := by
      unfold ang5; simp only [show (1 : ZMod 5).val = 1 from rfl, Nat.cast_one, Nat.cast_ofNat]
      rw [show 2 * Real.pi * 2 * 1 / 5 = 4 * Real.pi / 5 by ring, cos_four_pi_div_five]
    have hs1 : Real.sin (ang5 2 1) = Real.sin (4 * Real.pi / 5) := by
      unfold ang5; simp only [show (1 : ZMod 5).val = 1 from rfl, Nat.cast_one, Nat.cast_ofNat]
      rw [show 2 * Real.pi * 2 * 1 / 5 = 4 * Real.pi / 5 by ring]
    have hc2 : Real.cos (ang5 2 2) = (phiConst - 1) / 2 := by
      unfold ang5; simp only [show (2 : ZMod 5).val = 2 from rfl, Nat.cast_ofNat]
      rw [show 2 * Real.pi * 2 * 2 / 5 = -(2 * Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg, cos_two_pi_div_five]
    have hs2 : Real.sin (ang5 2 2) = -Real.sin (2 * Real.pi / 5) := by
      unfold ang5; simp only [show (2 : ZMod 5).val = 2 from rfl, Nat.cast_ofNat]
      rw [show 2 * Real.pi * 2 * 2 / 5 = -(2 * Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg]
    have hc3 : Real.cos (ang5 2 3) = (phiConst - 1) / 2 := by
      unfold ang5; simp only [show (3 : ZMod 5).val = 3 from rfl, Nat.cast_ofNat]
      rw [show 2 * Real.pi * 2 * 3 / 5 = 2 * Real.pi / 5 + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, cos_two_pi_div_five]
    have hs3 : Real.sin (ang5 2 3) = Real.sin (2 * Real.pi / 5) := by
      unfold ang5; simp only [show (3 : ZMod 5).val = 3 from rfl, Nat.cast_ofNat]
      rw [show 2 * Real.pi * 2 * 3 / 5 = 2 * Real.pi / 5 + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi]
    have hc4 : Real.cos (ang5 2 4) = -phiConst / 2 := by
      unfold ang5; simp only [show (4 : ZMod 5).val = 4 from rfl, Nat.cast_ofNat]
      rw [show 2 * Real.pi * 2 * 4 / 5 = -(4 * Real.pi / 5) + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg, cos_four_pi_div_five]
    have hs4 : Real.sin (ang5 2 4) = -Real.sin (4 * Real.pi / 5) := by
      unfold ang5; simp only [show (4 : ZMod 5).val = 4 from rfl, Nat.cast_ofNat]
      rw [show 2 * Real.pi * 2 * 4 / 5 = -(4 * Real.pi / 5) + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg]
    refine ⟨by ring, ?_, by ring, ?_, ?_⟩ <;>
      (simp only [hc0, hs0, hc1, hs1, hc2, hs2, hc3, hs3, hc4, hs4, hsin_ratio];
       field_simp [hphi_pos.ne']; ring_nf; simp only [hphi3, hphi2]; ring)
  · -- `m' = 1`, `m = 1`, `cosθ = (φ - 1) / 2`
    simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false]
    have hc0 : Real.cos (ang5 1 0) = 1 := by unfold ang5; simp
    have hs0 : Real.sin (ang5 1 0) = 0 := by unfold ang5; simp
    have hc1 : Real.cos (ang5 1 1) = (phiConst - 1) / 2 := by
      unfold ang5; simp only [show (1 : ZMod 5).val = 1 from rfl, Nat.cast_one]
      rw [show 2 * Real.pi * 1 * 1 / 5 = 2 * Real.pi / 5 by ring, cos_two_pi_div_five]
    have hs1 : Real.sin (ang5 1 1) = Real.sin (2 * Real.pi / 5) := by
      unfold ang5; simp only [show (1 : ZMod 5).val = 1 from rfl, Nat.cast_one]
      rw [show 2 * Real.pi * 1 * 1 / 5 = 2 * Real.pi / 5 by ring]
    have hc2 : Real.cos (ang5 1 2) = -phiConst / 2 := by
      unfold ang5; simp only [show (2 : ZMod 5).val = 2 from rfl, Nat.cast_one, Nat.cast_ofNat]
      rw [show 2 * Real.pi * 1 * 2 / 5 = 4 * Real.pi / 5 by ring, cos_four_pi_div_five]
    have hs2 : Real.sin (ang5 1 2) = Real.sin (4 * Real.pi / 5) := by
      unfold ang5; simp only [show (2 : ZMod 5).val = 2 from rfl, Nat.cast_one, Nat.cast_ofNat]
      rw [show 2 * Real.pi * 1 * 2 / 5 = 4 * Real.pi / 5 by ring]
    have hc3 : Real.cos (ang5 1 3) = -phiConst / 2 := by
      unfold ang5; simp only [show (3 : ZMod 5).val = 3 from rfl, Nat.cast_one, Nat.cast_ofNat]
      rw [show 2 * Real.pi * 1 * 3 / 5 = -(4 * Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg, cos_four_pi_div_five]
    have hs3 : Real.sin (ang5 1 3) = -Real.sin (4 * Real.pi / 5) := by
      unfold ang5; simp only [show (3 : ZMod 5).val = 3 from rfl, Nat.cast_one, Nat.cast_ofNat]
      rw [show 2 * Real.pi * 1 * 3 / 5 = -(4 * Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg]
    have hc4 : Real.cos (ang5 1 4) = (phiConst - 1) / 2 := by
      unfold ang5; simp only [show (4 : ZMod 5).val = 4 from rfl, Nat.cast_one, Nat.cast_ofNat]
      rw [show 2 * Real.pi * 1 * 4 / 5 = -(2 * Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_neg, cos_two_pi_div_five]
    have hs4 : Real.sin (ang5 1 4) = -Real.sin (2 * Real.pi / 5) := by
      unfold ang5; simp only [show (4 : ZMod 5).val = 4 from rfl, Nat.cast_one, Nat.cast_ofNat]
      rw [show 2 * Real.pi * 1 * 4 / 5 = -(2 * Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg]
    refine ⟨by ring, ?_, by ring, ?_, ?_⟩ <;>
      (simp only [hc0, hs0, hc1, hs1, hc2, hs2, hc3, hs3, hc4, hs4, hsin_ratio];
       field_simp [hphim1_pos.ne']; ring_nf; simp only [hphi3, hphi2]; ring)

/-! ## Explicit 10-word independent sets `I₁, I₂` and degree-3 Bernstein certification -/

/-- Explicit 10-word independent set `I₂` in `C₅^{⊠ 3}` from Table III (`I₁` is `c5CubeI1`). -/
def c5CubeI2 : Finset (Fin 3 → ZMod 5) :=
  {![0, 1, 0], ![0, 2, 2], ![1, 0, 2], ![1, 4, 0], ![2, 1, 4],
   ![2, 2, 1], ![2, 3, 3], ![3, 0, 1], ![4, 0, 3], ![4, 3, 0]}

theorem c5CubeI2_indep : IsIndepSet (strongPower (cycleGraph 5) 3) c5CubeI2 := by decide

private theorem sum_c5CubeI1 (f : (Fin 3 → ZMod 5) → ℝ) :
    ∑ w ∈ c5CubeI1, f w =
      f ![0, 0, 0] + f ![0, 0, 2] + f ![0, 2, 0] + f ![1, 2, 2] + f ![2, 0, 0] +
      f ![2, 2, 4] + f ![2, 4, 3] + f ![3, 1, 2] + f ![3, 3, 1] + f ![4, 3, 3] := by
  unfold c5CubeI1
  have hnd :
      (![0, 0, 0] : Fin 3 → ZMod 5) ∉ ({![0, 0, 2], ![0, 2, 0], ![1, 2, 2], ![2, 0, 0], ![2, 2, 4], ![2, 4, 3], ![3, 1, 2], ![3, 3, 1], ![4, 3, 3]} : Finset _) ∧
      (![0, 0, 2] : Fin 3 → ZMod 5) ∉ ({![0, 2, 0], ![1, 2, 2], ![2, 0, 0], ![2, 2, 4], ![2, 4, 3], ![3, 1, 2], ![3, 3, 1], ![4, 3, 3]} : Finset _) ∧
      (![0, 2, 0] : Fin 3 → ZMod 5) ∉ ({![1, 2, 2], ![2, 0, 0], ![2, 2, 4], ![2, 4, 3], ![3, 1, 2], ![3, 3, 1], ![4, 3, 3]} : Finset _) ∧
      (![1, 2, 2] : Fin 3 → ZMod 5) ∉ ({![2, 0, 0], ![2, 2, 4], ![2, 4, 3], ![3, 1, 2], ![3, 3, 1], ![4, 3, 3]} : Finset _) ∧
      (![2, 0, 0] : Fin 3 → ZMod 5) ∉ ({![2, 2, 4], ![2, 4, 3], ![3, 1, 2], ![3, 3, 1], ![4, 3, 3]} : Finset _) ∧
      (![2, 2, 4] : Fin 3 → ZMod 5) ∉ ({![2, 4, 3], ![3, 1, 2], ![3, 3, 1], ![4, 3, 3]} : Finset _) ∧
      (![2, 4, 3] : Fin 3 → ZMod 5) ∉ ({![3, 1, 2], ![3, 3, 1], ![4, 3, 3]} : Finset _) ∧
      (![3, 1, 2] : Fin 3 → ZMod 5) ∉ ({![3, 3, 1], ![4, 3, 3]} : Finset _) ∧
      (![3, 3, 1] : Fin 3 → ZMod 5) ∉ ({![4, 3, 3]} : Finset _) := by decide
  simp [hnd, add_assoc]

private theorem sum_c5CubeI2 (f : (Fin 3 → ZMod 5) → ℝ) :
    ∑ w ∈ c5CubeI2, f w =
      f ![0, 1, 0] + f ![0, 2, 2] + f ![1, 0, 2] + f ![1, 4, 0] + f ![2, 1, 4] +
      f ![2, 2, 1] + f ![2, 3, 3] + f ![3, 0, 1] + f ![4, 0, 3] + f ![4, 3, 0] := by
  unfold c5CubeI2
  have hnd :
      (![0, 1, 0] : Fin 3 → ZMod 5) ∉ ({![0, 2, 2], ![1, 0, 2], ![1, 4, 0], ![2, 1, 4], ![2, 2, 1], ![2, 3, 3], ![3, 0, 1], ![4, 0, 3], ![4, 3, 0]} : Finset _) ∧
      (![0, 2, 2] : Fin 3 → ZMod 5) ∉ ({![1, 0, 2], ![1, 4, 0], ![2, 1, 4], ![2, 2, 1], ![2, 3, 3], ![3, 0, 1], ![4, 0, 3], ![4, 3, 0]} : Finset _) ∧
      (![1, 0, 2] : Fin 3 → ZMod 5) ∉ ({![1, 4, 0], ![2, 1, 4], ![2, 2, 1], ![2, 3, 3], ![3, 0, 1], ![4, 0, 3], ![4, 3, 0]} : Finset _) ∧
      (![1, 4, 0] : Fin 3 → ZMod 5) ∉ ({![2, 1, 4], ![2, 2, 1], ![2, 3, 3], ![3, 0, 1], ![4, 0, 3], ![4, 3, 0]} : Finset _) ∧
      (![2, 1, 4] : Fin 3 → ZMod 5) ∉ ({![2, 2, 1], ![2, 3, 3], ![3, 0, 1], ![4, 0, 3], ![4, 3, 0]} : Finset _) ∧
      (![2, 2, 1] : Fin 3 → ZMod 5) ∉ ({![2, 3, 3], ![3, 0, 1], ![4, 0, 3], ![4, 3, 0]} : Finset _) ∧
      (![2, 3, 3] : Fin 3 → ZMod 5) ∉ ({![3, 0, 1], ![4, 0, 3], ![4, 3, 0]} : Finset _) ∧
      (![3, 0, 1] : Fin 3 → ZMod 5) ∉ ({![4, 0, 3], ![4, 3, 0]} : Finset _) ∧
      (![4, 0, 3] : Fin 3 → ZMod 5) ∉ ({![4, 3, 0]} : Finset _) := by decide
  simp [hnd, add_assoc]

private def familySet (m' : Fin 2) : Finset (Fin 3 → ZMod 5) :=
  match m' with
  | 0 => c5CubeI1
  | 1 => c5CubeI2

private noncomputable def familyT (m' : Fin 2) : ℝ :=
  match m' with
  | 0 => 13 / 1000
  | 1 => 55 / 1000

/-- Degree-3 Bernstein expansion of `∏_{k=0}^2 ((1 - x) a_k + x b_k)` for `x ∈ [0, 1]`. -/
private theorem bernstein_cube_word (a b : Fin 3 → ℝ) (x : ℝ) :
    (∏ k : Fin 3, ((1 - x) * a k + x * b k)) =
      (a 0 * a 1 * a 2) * (1 - x) ^ 3 +
      (b 0 * a 1 * a 2 + a 0 * b 1 * a 2 + a 0 * a 1 * b 2) * x * (1 - x) ^ 2 +
      (b 0 * b 1 * a 2 + b 0 * a 1 * b 2 + a 0 * b 1 * b 2) * x ^ 2 * (1 - x) +
      (b 0 * b 1 * b 2) * x ^ 3 := by
  rw [Fin.prod_univ_three]; ring

/-- Lower bound on `(familyU m' t)^{⊗ 3}(I_{m'}) > c^3 + 10^{-3}` for all `t ∈ [0, T]`,
certified by exact rational degree-3 Bernstein coefficients. -/
private theorem bernstein_cube_lower (m' : Fin 2) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ familyT m') :
    cConst ^ 3 + 1 / 1000 <
      ∑ w ∈ familySet m', ∏ k : Fin 3, familyU m' t (w k) := by
  have hc := cConst_bracket
  have hphi := phiConst_bracket
  set T := familyT m'
  have hTpos : 0 < T := by fin_cases m' <;> dsimp [T, familyT] <;> norm_num
  set x := t / T
  have hx0 : 0 ≤ x := div_nonneg ht0 hTpos.le
  have hx1 : x ≤ 1 := (div_le_one hTpos).mpr htT
  have h1mx : 0 ≤ 1 - x := by linarith
  -- Linear interpolation: `familyU m' t j = (1 - x) * familyU m' 0 j + x * familyU m' T j`
  have hlin : ∀ j : ZMod 5, familyU m' t j = (1 - x) * familyU m' 0 j + x * familyU m' T j := by
    intro j
    have htx : t = T * x := by dsimp [x]; field_simp [hTpos.ne']
    rcases fin2_eq m' with rfl | rfl <;>
      rcases zmod5_eq j with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [familyU, ite_true, ite_false,
        show (1 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 1 by decide,
        show (3 : ZMod 5) ≠ 0 by decide, show (3 : ZMod 5) ≠ 1 by decide, show (3 : ZMod 5) ≠ 2 by decide,
        show (4 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 1 by decide, show (4 : ZMod 5) ≠ 2 by decide,
        show (4 : ZMod 5) ≠ 3 by decide]; (try rw [htx]); ring)
  -- Rational lower bounds on `familyU m' 0 j` and `familyU m' T j`
  have hbern : ∀ (aLo bLo : ZMod 5 → ℝ),
      (∀ j, 0 ≤ aLo j ∧ aLo j ≤ familyU m' 0 j) →
      (∀ j, 0 ≤ bLo j ∧ bLo j ≤ familyU m' T j) →
      cConst ^ 3 + 1 / 1000 < (∑ w ∈ familySet m', aLo (w 0) * aLo (w 1) * aLo (w 2)) →
      cConst ^ 3 + 1 / 1000 < ((∑ w ∈ familySet m', (bLo (w 0) * aLo (w 1) * aLo (w 2) +
          aLo (w 0) * bLo (w 1) * aLo (w 2) + aLo (w 0) * aLo (w 1) * bLo (w 2))) / 3) →
      cConst ^ 3 + 1 / 1000 < ((∑ w ∈ familySet m', (bLo (w 0) * bLo (w 1) * aLo (w 2) +
          bLo (w 0) * aLo (w 1) * bLo (w 2) + aLo (w 0) * bLo (w 1) * bLo (w 2))) / 3) →
      cConst ^ 3 + 1 / 1000 < (∑ w ∈ familySet m', bLo (w 0) * bLo (w 1) * bLo (w 2)) →
      cConst ^ 3 + 1 / 1000 < ∑ w ∈ familySet m', ∏ k : Fin 3, familyU m' t (w k) := by
    intro aLo bLo ha hb h0 h1 h2 h3
    set B0 := ∑ w ∈ familySet m', aLo (w 0) * aLo (w 1) * aLo (w 2)
    set B1 := (∑ w ∈ familySet m', (bLo (w 0) * aLo (w 1) * aLo (w 2) +
        aLo (w 0) * bLo (w 1) * aLo (w 2) + aLo (w 0) * aLo (w 1) * bLo (w 2))) / 3
    set B2 := (∑ w ∈ familySet m', (bLo (w 0) * bLo (w 1) * aLo (w 2) +
        bLo (w 0) * aLo (w 1) * bLo (w 2) + aLo (w 0) * bLo (w 1) * bLo (w 2))) / 3
    set B3 := ∑ w ∈ familySet m', bLo (w 0) * bLo (w 1) * bLo (w 2)
    have hmono : ∑ w ∈ familySet m', ∏ k : Fin 3, ((1 - x) * aLo (w k) + x * bLo (w k)) ≤
        ∑ w ∈ familySet m', ∏ k : Fin 3, familyU m' t (w k) := by
      refine Finset.sum_le_sum fun w _ => ?_
      rw [Fin.prod_univ_three, Fin.prod_univ_three]
      have hle : ∀ k : Fin 3, (1 - x) * aLo (w k) + x * bLo (w k) ≤ familyU m' t (w k) := fun k => by
        rw [hlin (w k)]
        exact add_le_add (mul_le_mul_of_nonneg_left (ha (w k)).2 h1mx)
          (mul_le_mul_of_nonneg_left (hb (w k)).2 hx0)
      have hnn : ∀ k : Fin 3, 0 ≤ (1 - x) * aLo (w k) + x * bLo (w k) := fun k =>
        add_nonneg (mul_nonneg h1mx (ha (w k)).1) (mul_nonneg hx0 (hb (w k)).1)
      have h01 : ((1 - x) * aLo (w 0) + x * bLo (w 0)) * ((1 - x) * aLo (w 1) + x * bLo (w 1)) ≤
          familyU m' t (w 0) * familyU m' t (w 1) :=
        mul_le_mul (hle 0) (hle 1) (hnn 1) ((hnn 0).trans (hle 0))
      exact mul_le_mul h01 (hle 2) (hnn 2)
        (mul_nonneg ((hnn 0).trans (hle 0)) ((hnn 1).trans (hle 1)))
    have hexp : ∑ w ∈ familySet m', ∏ k : Fin 3, ((1 - x) * aLo (w k) + x * bLo (w k)) =
        B0 * (1 - x) ^ 3 + B1 * (3 * x * (1 - x) ^ 2) +
        B2 * (3 * x ^ 2 * (1 - x)) + B3 * x ^ 3 := by
      have hcongr : ∑ w ∈ familySet m', ∏ k : Fin 3, ((1 - x) * aLo (w k) + x * bLo (w k)) =
          ∑ w ∈ familySet m', ((aLo (w 0) * aLo (w 1) * aLo (w 2)) * (1 - x) ^ 3 +
            (bLo (w 0) * aLo (w 1) * aLo (w 2) + aLo (w 0) * bLo (w 1) * aLo (w 2) +
              aLo (w 0) * aLo (w 1) * bLo (w 2)) * (x * (1 - x) ^ 2) +
            (bLo (w 0) * bLo (w 1) * aLo (w 2) + bLo (w 0) * aLo (w 1) * bLo (w 2) +
              aLo (w 0) * bLo (w 1) * bLo (w 2)) * (x ^ 2 * (1 - x)) +
            (bLo (w 0) * bLo (w 1) * bLo (w 2)) * x ^ 3) :=
        Finset.sum_congr rfl fun w _ => by
          rw [bernstein_cube_word (fun k => aLo (w k)) (fun k => bLo (w k)) x]; ring
      rw [hcongr]
      simp only [B0, B1, B2, B3, Finset.sum_add_distrib, ← Finset.sum_mul]; ring
    have hpart : (1 - x) ^ 3 + 3 * x * (1 - x) ^ 2 + 3 * x ^ 2 * (1 - x) + x ^ 3 = 1 := by ring
    set M := cConst ^ 3 + 1 / 1000
    have hstrict : M < B0 * (1 - x) ^ 3 + B1 * (3 * x * (1 - x) ^ 2) +
        B2 * (3 * x ^ 2 * (1 - x)) + B3 * x ^ 3 := by
      have hdiff : (B0 * (1 - x) ^ 3 + B1 * (3 * x * (1 - x) ^ 2) +
          B2 * (3 * x ^ 2 * (1 - x)) + B3 * x ^ 3) - M =
          (B0 - M) * (1 - x) ^ 3 + (B1 - M) * (3 * x * (1 - x) ^ 2) +
          (B2 - M) * (3 * x ^ 2 * (1 - x)) + (B3 - M) * x ^ 3 := by
        linear_combination -M * hpart
      have hm := min (min (B0 - M) (B1 - M)) (min (B2 - M) (B3 - M))
      have hm_pos : 0 < min (min (B0 - M) (B1 - M)) (min (B2 - M) (B3 - M)) := by
        apply lt_min <;> apply lt_min <;> linarith
      have hge : min (min (B0 - M) (B1 - M)) (min (B2 - M) (B3 - M)) *
          ((1 - x) ^ 3 + 3 * x * (1 - x) ^ 2 + 3 * x ^ 2 * (1 - x) + x ^ 3) ≤
          (B0 - M) * (1 - x) ^ 3 + (B1 - M) * (3 * x * (1 - x) ^ 2) +
          (B2 - M) * (3 * x ^ 2 * (1 - x)) + (B3 - M) * x ^ 3 := by
        have hb0 : min (min (B0 - M) (B1 - M)) (min (B2 - M) (B3 - M)) ≤ B0 - M :=
          (min_le_left _ _).trans (min_le_left _ _)
        have hb1 : min (min (B0 - M) (B1 - M)) (min (B2 - M) (B3 - M)) ≤ B1 - M :=
          (min_le_left _ _).trans (min_le_right _ _)
        have hb2 : min (min (B0 - M) (B1 - M)) (min (B2 - M) (B3 - M)) ≤ B2 - M :=
          (min_le_right _ _).trans (min_le_left _ _)
        have hb3 : min (min (B0 - M) (B1 - M)) (min (B2 - M) (B3 - M)) ≤ B3 - M :=
          (min_le_right _ _).trans (min_le_right _ _)
        nlinarith [pow_nonneg h1mx 3, mul_nonneg hx0 (sq_nonneg (1 - x)),
          mul_nonneg (sq_nonneg x) h1mx, pow_nonneg hx0 3]
      rw [hpart, mul_one] at hge
      linarith
    linarith
  have hc3_lt : cConst ^ 3 + 1 / 1000 < (0.09044272 : ℝ) := by
    have hc2 : cConst ^ 2 < 0.4472135956 ^ 2 := by nlinarith [hc.1, hc.2]
    nlinarith [hc.1, hc.2]
  rcases fin2_eq m' with rfl | rfl
  · -- Case `m' = 0` (`m' = 1` in paper): `T = 13/1000`
    let aLo : ZMod 5 → ℝ := fun j =>
      if j = 0 then 0.22360679 else if j = 1 then 0.17082039
      else if j = 2 then 0.22360679 else if j = 3 then 0.19098300 else 0.19098300
    let bLo : ZMod 5 → ℝ := fun j =>
      if j = 0 then 0.23660679 else if j = 1 then 0.17082039
      else if j = 2 then 0.21060679 else if j = 3 then 0.21201744 else 0.16994855
    refine hbern aLo bLo (fun j => by
      rcases zmod5_eq j with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [aLo, familyU, ite_true, ite_false,
          show (1 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 1 by decide,
          show (3 : ZMod 5) ≠ 0 by decide, show (3 : ZMod 5) ≠ 1 by decide, show (3 : ZMod 5) ≠ 2 by decide,
          show (4 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 1 by decide, show (4 : ZMod 5) ≠ 2 by decide,
          show (4 : ZMod 5) ≠ 3 by decide]; constructor <;> linarith [hc.1, hc.2, hphi.1, hphi.2]))
      (fun j => by
      rcases zmod5_eq j with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [bLo, familyU, T, familyT, ite_true, ite_false,
          show (1 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 1 by decide,
          show (3 : ZMod 5) ≠ 0 by decide, show (3 : ZMod 5) ≠ 1 by decide, show (3 : ZMod 5) ≠ 2 by decide,
          show (4 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 1 by decide, show (4 : ZMod 5) ≠ 2 by decide,
          show (4 : ZMod 5) ≠ 3 by decide]; constructor <;> linarith [hc.1, hc.2, hphi.1, hphi.2])) ?_ ?_ ?_ ?_
    all_goals (
      refine hc3_lt.trans_le ?_
      dsimp only [familySet]
      rw [sum_c5CubeI1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, aLo, bLo, ite_true, ite_false,
        show (1 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 1 by decide,
        show (3 : ZMod 5) ≠ 0 by decide, show (3 : ZMod 5) ≠ 1 by decide, show (3 : ZMod 5) ≠ 2 by decide,
        show (4 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 1 by decide, show (4 : ZMod 5) ≠ 2 by decide,
        show (4 : ZMod 5) ≠ 3 by decide]
      norm_num)
  · -- Case `m' = 1` (`m' = 2` in paper): `T = 55/1000`
    let aLo : ZMod 5 → ℝ := fun j =>
      if j = 0 then 0.22360679 else if j = 1 then 0.27639320
      else if j = 2 then 0.22360679 else if j = 3 then 0.13819660 else 0.13819660
    let bLo : ZMod 5 → ℝ := fun j =>
      if j = 0 then 0.27860679 else if j = 1 then 0.27639320
      else if j = 2 then 0.16860679 else if j = 3 then 0.10420473 else 0.17218846
    refine hbern aLo bLo (fun j => by
      rcases zmod5_eq j with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [aLo, familyU, ite_true, ite_false,
          show (1 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 1 by decide,
          show (3 : ZMod 5) ≠ 0 by decide, show (3 : ZMod 5) ≠ 1 by decide, show (3 : ZMod 5) ≠ 2 by decide,
          show (4 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 1 by decide, show (4 : ZMod 5) ≠ 2 by decide,
          show (4 : ZMod 5) ≠ 3 by decide]; constructor <;> linarith [hc.1, hc.2, hphi.1, hphi.2]))
      (fun j => by
      rcases zmod5_eq j with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [bLo, familyU, T, familyT, ite_true, ite_false,
          show (1 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 1 by decide,
          show (3 : ZMod 5) ≠ 0 by decide, show (3 : ZMod 5) ≠ 1 by decide, show (3 : ZMod 5) ≠ 2 by decide,
          show (4 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 1 by decide, show (4 : ZMod 5) ≠ 2 by decide,
          show (4 : ZMod 5) ≠ 3 by decide]; constructor <;> linarith [hc.1, hc.2, hphi.1, hphi.2]))
      ?_ ?_ ?_ ?_
    all_goals (
      refine hc3_lt.trans_le ?_
      dsimp only [familySet]
      rw [sum_c5CubeI2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, aLo, bLo, ite_true, ite_false,
        show (1 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 1 by decide,
        show (3 : ZMod 5) ≠ 0 by decide, show (3 : ZMod 5) ≠ 1 by decide, show (3 : ZMod 5) ≠ 2 by decide,
        show (4 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 1 by decide, show (4 : ZMod 5) ≠ 2 by decide,
        show (4 : ZMod 5) ≠ 3 by decide]
      norm_num)

/-- TV telescoping on `C₅^{⊠ 3}`: for any two distributions `u, v` on `ZMod 5` and any
`I ⊆ (Fin 3 → ZMod 5)`, `v^{⊗ 3}(I) - u^{⊗ 3}(I) ≤ (3 / 2) * ∑ j, |u j - v j|`. -/
private theorem tv_telescope_cube (u v : ZMod 5 → ℝ)
    (hu_nn : ∀ j, 0 ≤ u j) (hu_sum : ∑ j, u j = 1)
    (hv_nn : ∀ j, 0 ≤ v j) (hv_sum : ∑ j, v j = 1)
    (I : Finset (Fin 3 → ZMod 5)) :
    (∑ w ∈ I, ∏ k : Fin 3, v (w k)) - (∑ w ∈ I, ∏ k : Fin 3, u (w k)) ≤
      (3 / 2 : ℝ) * ∑ j : ZMod 5, |u j - v j| := by
  have hL1 : ∑ w : Fin 3 → ZMod 5, |∏ k : Fin 3, v (w k) - ∏ k : Fin 3, u (w k)| ≤
      3 * ∑ j : ZMod 5, |u j - v j| := by
    have hpt : ∀ w : Fin 3 → ZMod 5,
        |∏ k : Fin 3, v (w k) - ∏ k : Fin 3, u (w k)| ≤
        |v (w 0) - u (w 0)| * v (w 1) * v (w 2) +
        u (w 0) * |v (w 1) - u (w 1)| * v (w 2) +
        u (w 0) * u (w 1) * |v (w 2) - u (w 2)| := by
      intro w
      rw [Fin.prod_univ_three, Fin.prod_univ_three]
      have htel : v (w 0) * v (w 1) * v (w 2) - u (w 0) * u (w 1) * u (w 2) =
          (v (w 0) - u (w 0)) * v (w 1) * v (w 2) +
          u (w 0) * (v (w 1) - u (w 1)) * v (w 2) +
          u (w 0) * u (w 1) * (v (w 2) - u (w 2)) := by ring
      rw [htel]
      calc |(v (w 0) - u (w 0)) * v (w 1) * v (w 2) +
            u (w 0) * (v (w 1) - u (w 1)) * v (w 2) +
            u (w 0) * u (w 1) * (v (w 2) - u (w 2))|
          ≤ |(v (w 0) - u (w 0)) * v (w 1) * v (w 2) +
             u (w 0) * (v (w 1) - u (w 1)) * v (w 2)| +
            |u (w 0) * u (w 1) * (v (w 2) - u (w 2))| := abs_add_le _ _
        _ ≤ |(v (w 0) - u (w 0)) * v (w 1) * v (w 2)| +
            |u (w 0) * (v (w 1) - u (w 1)) * v (w 2)| +
            |u (w 0) * u (w 1) * (v (w 2) - u (w 2))| := by
            linarith [abs_add_le ((v (w 0) - u (w 0)) * v (w 1) * v (w 2))
              (u (w 0) * (v (w 1) - u (w 1)) * v (w 2))]
        _ = _ := by
            simp only [abs_mul, abs_of_nonneg (hv_nn _), abs_of_nonneg (hu_nn _)]
    have hsum_le := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hpt w
    have hfact : ∀ (f0 f1 f2 : ZMod 5 → ℝ),
        ∑ w : Fin 3 → ZMod 5, f0 (w 0) * f1 (w 1) * f2 (w 2) =
        (∑ a, f0 a) * (∑ b, f1 b) * (∑ c, f2 c) := by
      intro f0 f1 f2
      have h1 : ∀ w : Fin 3 → ZMod 5, f0 (w 0) * f1 (w 1) * f2 (w 2) =
          ∏ k : Fin 3, (![f0, f1, f2] k) (w k) := by
        intro w; rw [Fin.prod_univ_three]; rfl
      simp only [h1]
      rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (f := fun (k : Fin 3) (a : ZMod 5) => (![f0, f1, f2] k) a),
        Fin.prod_univ_three]
      rfl
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      hfact (fun j => |v j - u j|) v v, hfact u (fun j => |v j - u j|) v,
      hfact u u (fun j => |v j - u j|), hv_sum, hu_sum] at hsum_le
    have habs : ∀ j, |v j - u j| = |u j - v j| := fun j => abs_sub_comm _ _
    simp only [habs, mul_one, one_mul] at hsum_le
    linarith
  -- Since `∑_w (v^{⊗ 3}(w) - u^{⊗ 3}(w)) = 0`, `2 * ∑_{w ∈ I} (v^{⊗ 3}(w) - u^{⊗ 3}(w)) ≤ ∑_w |...|`
  have hzero : ∑ w : Fin 3 → ZMod 5, (∏ k : Fin 3, v (w k) - ∏ k : Fin 3, u (w k)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hprod : ∀ f : ZMod 5 → ℝ, (∑ j, f j = 1) →
        ∑ w : Fin 3 → ZMod 5, ∏ k : Fin 3, f (w k) = 1 := by
      intro f hf
      rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (f := fun (_ : Fin 3) (a : ZMod 5) => f a)]
      simp [hf]
    rw [hprod v hv_sum, hprod u hu_sum, sub_self]
  have hcompl : (∑ w ∈ I, (∏ k : Fin 3, v (w k) - ∏ k : Fin 3, u (w k))) +
      (∑ w ∈ Iᶜ, (∏ k : Fin 3, v (w k) - ∏ k : Fin 3, u (w k))) = 0 := by
    rw [Finset.sum_add_sum_compl, hzero]
  have h1 : ∑ w ∈ I, (∏ k : Fin 3, v (w k) - ∏ k : Fin 3, u (w k)) ≤
      ∑ w ∈ I, |∏ k : Fin 3, v (w k) - ∏ k : Fin 3, u (w k)| :=
    Finset.sum_le_sum fun w _ => le_abs_self _
  have h2 : -(∑ w ∈ Iᶜ, (∏ k : Fin 3, v (w k) - ∏ k : Fin 3, u (w k))) ≤
      ∑ w ∈ Iᶜ, |∏ k : Fin 3, v (w k) - ∏ k : Fin 3, u (w k)| := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun w _ => neg_le_abs _
  have htot : (∑ w ∈ I, |∏ k : Fin 3, v (w k) - ∏ k : Fin 3, u (w k)|) +
      (∑ w ∈ Iᶜ, |∏ k : Fin 3, v (w k) - ∏ k : Fin 3, u (w k)|) =
      ∑ w : Fin 3 → ZMod 5, |∏ k : Fin 3, v (w k) - ∏ k : Fin 3, u (w k)| :=
    Finset.sum_add_sum_compl _ _
  rw [← Finset.sum_sub_distrib]
  linarith

/-! ## Core contradiction on `C₅` for a rim distribution `u` -/

/-- `ℓ¹` distance from a single-harmonic vector `z` to `familyU m' t0` is at most `6 |s0 - c|`. -/
private theorem z_to_familyU_l1 (m' : Fin 2) (A B : ℝ) :
    let m : ℕ := if m' = 0 then 2 else 1
    let z : ZMod 5 → ℝ := fun j => 1 / 5 + (2 / 5) * (A * Real.cos (ang5 m j) + B * Real.sin (ang5 m j))
    let s0 : ℝ := z 0 + z 2
    let t0 : ℝ := (z 0 - z 2) / 2
    ∑ j : ZMod 5, |z j - familyU m' t0 j| ≤ 6 * |s0 - cConst| := by
  dsimp only
  have hc := cConst_bracket
  have hphi := phiConst_bracket
  have hphi2 : phiConst ^ 2 = phiConst + 1 := by
    unfold phiConst; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hphi3 : phiConst ^ 3 = 2 * phiConst + 1 := by
    linear_combination (phiConst + 1) * hphi2
  have hphi_pos : 0 < phiConst := by linarith [hphi.1]
  have hphim1_pos : 0 < phiConst - 1 := by linarith [hphi.1]
  have h5c : 5 * cConst = 2 * phiConst - 1 := by
    unfold cConst phiConst
    have hpos : 0 < Real.sqrt 5 := by positivity
    field_simp [hpos.ne']
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  rw [sum_zmod5]
  rcases fin2_eq m' with rfl | rfl
  · have hparam := single_harmonic_param 0 A B
    simp only [ite_true] at hparam ⊢
    set z : ZMod 5 → ℝ := fun j => 1 / 5 + (2 / 5) * (A * Real.cos (ang5 2 j) + B * Real.sin (ang5 2 j))
    set s0 := z 0 + z 2
    set t0 := (z 0 - z 2) / 2
    have h0 : z 0 - familyU 0 t0 0 = (s0 - cConst) / 2 := by
      simp only [familyU, ite_true]; dsimp only [s0, t0]; ring
    have h2 : z 2 - familyU 0 t0 2 = (s0 - cConst) / 2 := by
      simp only [familyU, show (2 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 1 by decide,
        ite_false, ite_true]; dsimp only [s0, t0]; ring
    have hc_eq : cConst = (2 * phiConst - 1) / 5 := by linarith [h5c]
    have h1 : z 1 - familyU 0 t0 1 = -(phiConst - 1) * (s0 - cConst) := by
      have hp1 : z 1 = 1 / 5 + (s0 - 2 / 5) / (2 * (-phiConst / 2)) := hparam.2.1
      rw [hp1]; simp only [familyU, show (1 : ZMod 5) ≠ 0 by decide, ite_false, ite_true]
      rw [hc_eq]; field_simp [hphi_pos.ne']; ring_nf; simp only [hphi3, hphi2]; ring
    have h3 : z 3 - familyU 0 t0 3 = ((phiConst - 2) / 2) * (s0 - cConst) := by
      have hp3 : z 3 = (1 - s0 - (1 / 5 + (s0 - 2 / 5) / (2 * (-phiConst / 2)))) / 2 - 2 * t0 * (-phiConst / 2) :=
        hparam.2.2.2.1
      rw [hp3]; simp only [familyU, show (3 : ZMod 5) ≠ 0 by decide,
        show (3 : ZMod 5) ≠ 1 by decide, show (3 : ZMod 5) ≠ 2 by decide, ite_false, ite_true]
      rw [hc_eq]; field_simp [hphi_pos.ne']; ring_nf; simp only [hphi3, hphi2]; ring
    have h4 : z 4 - familyU 0 t0 4 = ((phiConst - 2) / 2) * (s0 - cConst) := by
      have hp4 : z 4 = (1 - s0 - (1 / 5 + (s0 - 2 / 5) / (2 * (-phiConst / 2)))) / 2 + 2 * t0 * (-phiConst / 2) :=
        hparam.2.2.2.2
      rw [hp4]; simp only [familyU, show (4 : ZMod 5) ≠ 0 by decide,
        show (4 : ZMod 5) ≠ 1 by decide, show (4 : ZMod 5) ≠ 2 by decide,
        show (4 : ZMod 5) ≠ 3 by decide, ite_false]
      rw [hc_eq]; field_simp [hphi_pos.ne']; ring_nf; simp only [hphi3, hphi2]; ring
    change |z 0 - familyU 0 t0 0| + |z 1 - familyU 0 t0 1| + |z 2 - familyU 0 t0 2| +
      |z 3 - familyU 0 t0 3| + |z 4 - familyU 0 t0 4| ≤ 6 * |s0 - cConst|
    rw [h0, h1, h2, h3, h4]
    simp only [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hphim1_pos, abs_of_neg (by linarith [hphi.2] : phiConst - 2 < 0)]
    have hnn : 0 ≤ |s0 - cConst| := abs_nonneg _
    have hcoeff : 1 / 2 + (phiConst - 1) + 1 / 2 + -(phiConst - 2) / 2 + -(phiConst - 2) / 2 ≤ 6 := by
      linarith [hphi.1, hphi.2]
    have hmul := mul_le_mul_of_nonneg_right hcoeff hnn
    linarith
  · have hparam := single_harmonic_param 1 A B
    simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false] at hparam ⊢
    set z : ZMod 5 → ℝ := fun j => 1 / 5 + (2 / 5) * (A * Real.cos (ang5 1 j) + B * Real.sin (ang5 1 j))
    set s0 := z 0 + z 2
    set t0 := (z 0 - z 2) / 2
    have h0 : z 0 - familyU 1 t0 0 = (s0 - cConst) / 2 := by
      simp only [familyU, ite_true]; dsimp only [s0, t0]; ring
    have h2 : z 2 - familyU 1 t0 2 = (s0 - cConst) / 2 := by
      simp only [familyU, show (2 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 1 by decide,
        ite_false, ite_true]; dsimp only [s0, t0]; ring
    have hc_eq : cConst = (2 * phiConst - 1) / 5 := by linarith [h5c]
    have h1 : z 1 - familyU 1 t0 1 = phiConst * (s0 - cConst) := by
      have hp1 : z 1 = 1 / 5 + (s0 - 2 / 5) / (2 * ((phiConst - 1) / 2)) := hparam.2.1
      rw [hp1]; simp only [familyU, show (1 : ZMod 5) ≠ 0 by decide, ite_false, ite_true]
      rw [hc_eq]; field_simp [hphim1_pos.ne']; ring_nf; simp only [hphi3, hphi2]; ring
    have h3 : z 3 - familyU 1 t0 3 = (-(1 + phiConst) / 2) * (s0 - cConst) := by
      have hp3 : z 3 = (1 - s0 - (1 / 5 + (s0 - 2 / 5) / (2 * ((phiConst - 1) / 2)))) / 2 - 2 * t0 * ((phiConst - 1) / 2) :=
        hparam.2.2.2.1
      rw [hp3]; simp only [familyU, show (3 : ZMod 5) ≠ 0 by decide,
        show (3 : ZMod 5) ≠ 1 by decide, show (3 : ZMod 5) ≠ 2 by decide, ite_false, ite_true]
      rw [hc_eq]; field_simp [hphim1_pos.ne']; ring_nf; simp only [hphi3, hphi2]; ring
    have h4 : z 4 - familyU 1 t0 4 = (-(1 + phiConst) / 2) * (s0 - cConst) := by
      have hp4 : z 4 = (1 - s0 - (1 / 5 + (s0 - 2 / 5) / (2 * ((phiConst - 1) / 2)))) / 2 + 2 * t0 * ((phiConst - 1) / 2) :=
        hparam.2.2.2.2
      rw [hp4]; simp only [familyU, show (4 : ZMod 5) ≠ 0 by decide,
        show (4 : ZMod 5) ≠ 1 by decide, show (4 : ZMod 5) ≠ 2 by decide,
        show (4 : ZMod 5) ≠ 3 by decide, ite_false]
      rw [hc_eq]; field_simp [hphim1_pos.ne']; ring_nf; simp only [hphi3, hphi2]; ring
    change |z 0 - familyU 1 t0 0| + |z 1 - familyU 1 t0 1| + |z 2 - familyU 1 t0 2| +
      |z 3 - familyU 1 t0 3| + |z 4 - familyU 1 t0 4| ≤ 6 * |s0 - cConst|
    rw [h0, h1, h2, h3, h4]
    simp only [abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hphi_pos, abs_of_pos (by linarith [hphi.1] : 0 < 1 + phiConst)]
    have hnn : 0 ≤ |s0 - cConst| := abs_nonneg _
    have hcoeff : 1 / 2 + phiConst + 1 / 2 + (1 + phiConst) / 2 + (1 + phiConst) / 2 ≤ 6 := by
      linarith [hphi.1, hphi.2]
    have hmul := mul_le_mul_of_nonneg_right hcoeff hnn
    linarith

/-- Step 4 of the pentagon Fourier-stability contradiction: given `t ≥ 0` and
`‖v - familyU m' t‖₁ < 3600 δ` together with `A₁(C₅, v) ≤ ν`, `A₃(C₅, v) ≤ ν³`, `ν < c + 3δ`,
derive `False` via interval confinement `t ≤ T` and degree-3 Bernstein certification. -/
private theorem c5_cube_bernstein_contradiction (m' : Fin 2) (v : ProbDist (ZMod 5))
    {ν t : ℝ} (hν_pos : 0 < ν) (hν_lt : ν < cConst + 3 * deltaConst) (ht0 : 0 ≤ t)
    (hvA1 : weightedIndepNumber (cycleGraph 5) 1 v ≤ ν)
    (hvA3 : weightedIndepNumber (cycleGraph 5) 3 v ≤ ν ^ 3)
    (hvl1 : ∑ j : ZMod 5, |v.pmf j - familyU m' t j| < 3600 * deltaConst) : False := by
  have hc := cConst_bracket
  have hphi := phiConst_bracket
  -- Step 4a: Confinement `t ≤ familyT m'` via independent pair `{0, 3}` (m'=0) or `{1, 4}` (m'=1)
  have htT : t ≤ familyT m' := by
    by_contra hgt; push Not at hgt
    rcases fin2_eq m' with rfl | rfl
    · -- Pair `{0, 3}` is independent in `C₅`, so `v 0 + v 3 ≤ ν < c + 3δ`
      have hv03 : v.pmf 0 + v.pmf 3 ≤ ν := by
        let S : Finset (Fin 1 → ZMod 5) := {fun _ => 0, fun _ => 3}
        have hS : IsIndepSet (strongPower (cycleGraph 5) 1) S := by decide
        have hle := (sum_le_weightedIndepNumber (cycleGraph 5) 1 v hS).trans hvA1
        have hne : (fun _ : Fin 1 => (0 : ZMod 5)) ≠ (fun _ : Fin 1 => (3 : ZMod 5)) := by decide
        simpa [S, hne, iidProbWeight] using hle
      have hdiff : |v.pmf 0 - familyU 0 t 0| + |v.pmf 3 - familyU 0 t 3| ≤
          ∑ j : ZMod 5, |v.pmf j - familyU 0 t j| := by
        rw [sum_zmod5]
        linarith [abs_nonneg (v.pmf 1 - familyU 0 t 1), abs_nonneg (v.pmf 2 - familyU 0 t 2),
          abs_nonneg (v.pmf 4 - familyU 0 t 4)]
      have hf03 : familyU 0 t 0 + familyU 0 t 3 = (3 - 3 * cConst) / 4 + (1 + phiConst) * t := by
        simp only [familyU, ite_true, ite_false, show (3 : ZMod 5) ≠ 0 by decide,
          show (3 : ZMod 5) ≠ 1 by decide, show (3 : ZMod 5) ≠ 2 by decide]; ring
      have hT03 : cConst + 3603 * deltaConst < (3 - 3 * cConst) / 4 + (1 + phiConst) * familyT 0 := by
        dsimp [familyT]; unfold deltaConst; nlinarith [hc.1, hc.2, hphi.1]
      have hslope : 0 < 1 + phiConst := by linarith [hphi.1]
      have hmul : (1 + phiConst) * familyT 0 < (1 + phiConst) * t := mul_lt_mul_of_pos_left hgt hslope
      have h1 : familyU 0 t 0 + familyU 0 t 3 ≤ v.pmf 0 + v.pmf 3 +
          (|v.pmf 0 - familyU 0 t 0| + |v.pmf 3 - familyU 0 t 3|) := by
        linarith [neg_le_abs (v.pmf 0 - familyU 0 t 0), neg_le_abs (v.pmf 3 - familyU 0 t 3)]
      linarith
    · -- Pair `{1, 4}` is independent in `C₅`, so `v 1 + v 4 ≤ ν < c + 3δ`
      have hv14 : v.pmf 1 + v.pmf 4 ≤ ν := by
        let S : Finset (Fin 1 → ZMod 5) := {fun _ => 1, fun _ => 4}
        have hS : IsIndepSet (strongPower (cycleGraph 5) 1) S := by decide
        have hle := (sum_le_weightedIndepNumber (cycleGraph 5) 1 v hS).trans hvA1
        have hne : (fun _ : Fin 1 => (1 : ZMod 5)) ≠ (fun _ : Fin 1 => (4 : ZMod 5)) := by decide
        simpa [S, hne, iidProbWeight] using hle
      have hdiff : |v.pmf 1 - familyU 1 t 1| + |v.pmf 4 - familyU 1 t 4| ≤
          ∑ j : ZMod 5, |v.pmf j - familyU 1 t j| := by
        rw [sum_zmod5]
        linarith [abs_nonneg (v.pmf 0 - familyU 1 t 0), abs_nonneg (v.pmf 2 - familyU 1 t 2),
          abs_nonneg (v.pmf 3 - familyU 1 t 3)]
      have hf14 : familyU 1 t 1 + familyU 1 t 4 = (3 - 3 * cConst) / 4 + (phiConst - 1) * t := by
        simp only [familyU, ite_true, ite_false, show (1 : ZMod 5) ≠ 0 by decide,
          show (4 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 1 by decide,
          show (4 : ZMod 5) ≠ 2 by decide, show (4 : ZMod 5) ≠ 3 by decide]; ring
      have hT14 : cConst + 3603 * deltaConst < (3 - 3 * cConst) / 4 + (phiConst - 1) * familyT 1 := by
        dsimp [familyT]; unfold deltaConst; nlinarith [hc.1, hc.2, hphi.1]
      have hslope : 0 < phiConst - 1 := by linarith [hphi.1]
      have hmul : (phiConst - 1) * familyT 1 < (phiConst - 1) * t := mul_lt_mul_of_pos_left hgt hslope
      have h1 : familyU 1 t 1 + familyU 1 t 4 ≤ v.pmf 1 + v.pmf 4 +
          (|v.pmf 1 - familyU 1 t 1| + |v.pmf 4 - familyU 1 t 4|) := by
        linarith [neg_le_abs (v.pmf 1 - familyU 1 t 1), neg_le_abs (v.pmf 4 - familyU 1 t 4)]
      linarith
  -- Step 4b: Verify `familyU m' t` is a probability distribution on `[0, T]`
  have hfam_nn : ∀ j : ZMod 5, 0 ≤ familyU m' t j := by
    intro j
    rcases fin2_eq m' with rfl | rfl <;>
      rcases zmod5_eq j with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [familyU, familyT, ite_true, ite_false,
        show (1 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 1 by decide,
        show (3 : ZMod 5) ≠ 0 by decide, show (3 : ZMod 5) ≠ 1 by decide, show (3 : ZMod 5) ≠ 2 by decide,
        show (4 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 1 by decide, show (4 : ZMod 5) ≠ 2 by decide,
        show (4 : ZMod 5) ≠ 3 by decide] at htT ⊢;
       nlinarith [hc.1, hc.2, hphi.1, hphi.2])
  have hfam_sum : ∑ j : ZMod 5, familyU m' t j = 1 := by
    rw [sum_zmod5]
    rcases fin2_eq m' with rfl | rfl <;>
      (simp only [familyU, ite_true, ite_false,
        show (1 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 1 by decide,
        show (3 : ZMod 5) ≠ 0 by decide, show (3 : ZMod 5) ≠ 1 by decide, show (3 : ZMod 5) ≠ 2 by decide,
        show (4 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 1 by decide, show (4 : ZMod 5) ≠ 2 by decide,
        show (4 : ZMod 5) ≠ 3 by decide]; ring)
  -- Step 4c: Bernstein cube lower bound + TV telescoping contradiction
  have hbern := bernstein_cube_lower m' ht0 htT
  have htv := tv_telescope_cube v.pmf (familyU m' t) v.nonneg v.sum_one hfam_nn hfam_sum (familySet m')
  have hInd : IsIndepSet (strongPower (cycleGraph 5) 3) (familySet m') := by
    fin_cases m'
    · exact c5CubeI1_indep
    · exact c5CubeI2_indep
  have hv3 : ∑ w ∈ familySet m', ∏ k : Fin 3, v.pmf (w k) ≤ ν ^ 3 :=
    (sum_le_weightedIndepNumber (cycleGraph 5) 3 v hInd).trans hvA3
  have hnu3 : ν ^ 3 < cConst ^ 3 + 3 * deltaConst := by
    have h1 : ν ^ 3 < (cConst + 3 * deltaConst) ^ 3 :=
      pow_lt_pow_left₀ hν_lt hν_pos.le (by decide)
    unfold deltaConst at h1 ⊢
    nlinarith [hc.1, hc.2]
  unfold deltaConst at hvl1 htv hbern hnu3
  linarith

/-- Core pentagon Fourier-stability contradiction: no probability distribution `u` on `ZMod 5`
satisfies `|u 0 + u 2 - c| < 5 δ`, `A_j(C₅, u) ≤ ν^j` (`j = 1, 2, 3`), and `ν < c + 3 δ`. -/
private theorem c5_fourier_stability_contradiction (u : ProbDist (ZMod 5))
    {ν : ℝ} (hν_lt : ν < cConst + 3 * deltaConst)
    (hs : |u.pmf 0 + u.pmf 2 - cConst| < 5 * deltaConst)
    (hA1 : weightedIndepNumber (cycleGraph 5) 1 u ≤ ν)
    (hA2 : weightedIndepNumber (cycleGraph 5) 2 u ≤ ν ^ 2)
    (hA3 : weightedIndepNumber (cycleGraph 5) 3 u ≤ ν ^ 3) : False := by
  have hc := cConst_bracket
  have hphi := phiConst_bracket
  have hν_pos : 0 < ν := (weightedIndepNumber_pos (cycleGraph 5) 1 u).trans_le hA1
  -- Step 1: Bound `|d̂(1)| ≤ 15 δ` where `d_z = ∑_i u_i u_{2i + z}`
  let d : ZMod 5 → ℝ := fun z => ∑ i : ZMod 5, u.pmf i * u.pmf (2 * i + z)
  have hd_le : ∀ z : ZMod 5, d z ≤ cConst ^ 2 + 3 * deltaConst := by
    intro z
    let Sz : Finset (Fin 2 → ZMod 5) := Finset.univ.image fun i : ZMod 5 => ![i, 2 * i + z]
    have hSz_indep : IsIndepSet (strongPower (cycleGraph 5) 2) Sz := by
      intro x hx y hy hxy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      have : ∀ (z i j : ZMod 5), ¬ (strongPower (cycleGraph 5) 2).Adj ![i, 2 * i + z] ![j, 2 * j + z] := by
        decide
      exact this z i j hxy
    have hinj : Function.Injective (fun i : ZMod 5 => (![i, 2 * i + z] : Fin 2 → ZMod 5)) :=
      fun i j h => by simpa using congrFun h 0
    have hdz_eq : d z = ∑ x ∈ Sz, iidProbWeight u 2 x := by
      dsimp [d, Sz]
      rw [Finset.sum_image (fun i _ j _ h => hinj h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [iidProbWeight, Fin.prod_univ_two]
    have h1 : d z ≤ ν ^ 2 := by rw [hdz_eq]; exact (sum_le_weightedIndepNumber _ 2 u hSz_indep).trans hA2
    have h2 : ν ^ 2 < cConst ^ 2 + 3 * deltaConst := by
      unfold deltaConst at hν_lt ⊢; nlinarith [hc.1, hc.2]
    linarith
  have hd_sum : ∑ z : ZMod 5, d z = 1 := by
    dsimp [d]
    rw [Finset.sum_comm]
    have h1 : ∀ i : ZMod 5, ∑ z : ZMod 5, u.pmf i * u.pmf (2 * i + z) = u.pmf i := by
      intro i
      rw [← Finset.mul_sum]
      have h2 : ∑ z : ZMod 5, u.pmf (2 * i + z) = ∑ j : ZMod 5, u.pmf j :=
        Equiv.sum_comp (Equiv.addLeft (2 * i)) u.pmf
      rw [h2, u.sum_one, mul_one]
    simp only [h1, u.sum_one]
  have hc2 : cConst ^ 2 = 1 / 5 := by
    unfold cConst; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hnorm_d : fNorm d 1 ≤ 15 * deltaConst := by
    have h1 := fNorm_le_sum_residual d (cConst ^ 2 + 3 * deltaConst) (fun z => by linarith [hd_le z])
    have h2 : ∑ z : ZMod 5, (cConst ^ 2 + 3 * deltaConst - d z) = 15 * deltaConst := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        hd_sum, hc2]
      ring
    rwa [h2] at h1
  have hprod_norm : fNorm u.pmf 1 * fNorm u.pmf 2 ≤ 15 * deltaConst := by
    rw [← fourier_conv_norm u.pmf]; exact hnorm_d
  -- Step 2: Lower bound `max (|û(1)|, |û(2)|) > 0.029` via Fourier inversion at `j = 0, 2`
  have hterm_le : ∀ (k : ℕ) (j : ZMod 5),
      |fCos u.pmf k * Real.cos (ang5 k j) + fSin u.pmf k * Real.sin (ang5 k j)| ≤ fNorm u.pmf k := by
    intro k j
    have hcs : (fCos u.pmf k * Real.cos (ang5 k j) + fSin u.pmf k * Real.sin (ang5 k j)) ^ 2 ≤
        ((fCos u.pmf k) ^ 2 + (fSin u.pmf k) ^ 2) *
          (Real.cos (ang5 k j) ^ 2 + Real.sin (ang5 k j) ^ 2) := by
      nlinarith [sq_nonneg (fCos u.pmf k * Real.sin (ang5 k j) - fSin u.pmf k * Real.cos (ang5 k j))]
    rw [Real.cos_sq_add_sin_sq, mul_one] at hcs
    unfold fNorm
    exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hcs)
  have hinv_le : ∀ j : ZMod 5, |u.pmf j - 1 / 5| ≤ (2 / 5) * (fNorm u.pmf 1 + fNorm u.pmf 2) := by
    intro j
    have h := fourier_inversion_zmod5 u.pmf u.sum_one j
    have hsub : u.pmf j - 1 / 5 =
        (2 / 5) * (fCos u.pmf 1 * Real.cos (ang5 1 j) + fSin u.pmf 1 * Real.sin (ang5 1 j)) +
        (2 / 5) * (fCos u.pmf 2 * Real.cos (ang5 2 j) + fSin u.pmf 2 * Real.sin (ang5 2 j)) := by linarith
    rw [hsub]
    calc |(2 / 5) * (fCos u.pmf 1 * Real.cos (ang5 1 j) + fSin u.pmf 1 * Real.sin (ang5 1 j)) +
          (2 / 5) * (fCos u.pmf 2 * Real.cos (ang5 2 j) + fSin u.pmf 2 * Real.sin (ang5 2 j))|
        ≤ |(2 / 5) * (fCos u.pmf 1 * Real.cos (ang5 1 j) + fSin u.pmf 1 * Real.sin (ang5 1 j))| +
          |(2 / 5) * (fCos u.pmf 2 * Real.cos (ang5 2 j) + fSin u.pmf 2 * Real.sin (ang5 2 j))| :=
          abs_add_le _ _
      _ = (2 / 5) * |fCos u.pmf 1 * Real.cos (ang5 1 j) + fSin u.pmf 1 * Real.sin (ang5 1 j)| +
          (2 / 5) * |fCos u.pmf 2 * Real.cos (ang5 2 j) + fSin u.pmf 2 * Real.sin (ang5 2 j)| := by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
      _ ≤ (2 / 5) * (fNorm u.pmf 1 + fNorm u.pmf 2) := by linarith [hterm_le 1 j, hterm_le 2 j]
  have hmax_gt : (0.029 : ℝ) < max (fNorm u.pmf 1) (fNorm u.pmf 2) := by
    have h0 := hinv_le 0
    have h2 := hinv_le 2
    have hsum_s : |u.pmf 0 + u.pmf 2 - 2 / 5| ≤ (4 / 5) * (fNorm u.pmf 1 + fNorm u.pmf 2) := by
      have : u.pmf 0 + u.pmf 2 - 2 / 5 = (u.pmf 0 - 1 / 5) + (u.pmf 2 - 1 / 5) := by ring
      rw [this]
      exact (abs_add_le _ _).trans (by linarith)
    have h1 : cConst - 2 / 5 - 5 * deltaConst < |u.pmf 0 + u.pmf 2 - 2 / 5| := by
      have habs := abs_lt.mp hs
      have hpos : 0 < u.pmf 0 + u.pmf 2 - 2 / 5 := by unfold deltaConst at habs; linarith [hc.1]
      rw [abs_of_pos hpos]; linarith
    have h2' : fNorm u.pmf 1 + fNorm u.pmf 2 ≤ 2 * max (fNorm u.pmf 1) (fNorm u.pmf 2) := by
      linarith [le_max_left (fNorm u.pmf 1) (fNorm u.pmf 2),
        le_max_right (fNorm u.pmf 1) (fNorm u.pmf 2)]
    unfold deltaConst at h1; linarith [hc.1]
  -- Pick `m' : Fin 2` (`0` means harmonic `1` is small, `1` means harmonic `2` is small)
  have hsmall_exists : ∃ m' : Fin 2, fNorm u.pmf (if m' = 0 then 1 else 2) < 520 * deltaConst := by
    by_cases hle : fNorm u.pmf 1 ≤ fNorm u.pmf 2
    · refine ⟨0, ?_⟩
      simp only [ite_true]
      have hmax : max (fNorm u.pmf 1) (fNorm u.pmf 2) = fNorm u.pmf 2 := max_eq_right hle
      rw [hmax] at hmax_gt
      have hnn : 0 ≤ fNorm u.pmf 1 := Real.sqrt_nonneg _
      unfold deltaConst at hprod_norm ⊢; nlinarith
    · push Not at hle
      refine ⟨1, ?_⟩
      simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false]
      have hmax : max (fNorm u.pmf 1) (fNorm u.pmf 2) = fNorm u.pmf 1 := max_eq_left hle.le
      rw [hmax] at hmax_gt
      have hnn : 0 ≤ fNorm u.pmf 2 := Real.sqrt_nonneg _
      unfold deltaConst at hprod_norm ⊢; nlinarith
  obtain ⟨m', hm'_small⟩ := hsmall_exists
  -- Step 3: Remove harmonic `m'` to get `z`, approximate by `familyU m' t`, reflect if `t < 0`
  let kSmall : ℕ := if m' = 0 then 1 else 2
  let kKeep : ℕ := if m' = 0 then 2 else 1
  let z : ZMod 5 → ℝ := fun j =>
    1 / 5 + (2 / 5) * (fCos u.pmf kKeep * Real.cos (ang5 kKeep j) +
                       fSin u.pmf kKeep * Real.sin (ang5 kKeep j))
  have huz : ∀ j : ZMod 5, |u.pmf j - z j| < 208 * deltaConst := by
    intro j
    have hinv := fourier_inversion_zmod5 u.pmf u.sum_one j
    have hdiff : u.pmf j - z j =
        (2 / 5) * (fCos u.pmf kSmall * Real.cos (ang5 kSmall j) +
                   fSin u.pmf kSmall * Real.sin (ang5 kSmall j)) := by
      fin_cases m' <;> dsimp only [z, kSmall, kKeep] at * <;> simp at * <;> linarith
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
    linarith [hterm_le kSmall j, hm'_small]
  set s0 := z 0 + z 2
  set t0 := (z 0 - z 2) / 2
  have hs0_est : |s0 - cConst| < 421 * deltaConst := by
    have h0 := huz 0
    have h2 := huz 2
    have htri : |s0 - (u.pmf 0 + u.pmf 2)| < 416 * deltaConst := by
      have : s0 - (u.pmf 0 + u.pmf 2) = -(u.pmf 0 - z 0) + -(u.pmf 2 - z 2) := by dsimp [s0]; ring
      rw [this]
      calc |-(u.pmf 0 - z 0) + -(u.pmf 2 - z 2)|
          ≤ |-(u.pmf 0 - z 0)| + |-(u.pmf 2 - z 2)| := abs_add_le _ _
        _ = |u.pmf 0 - z 0| + |u.pmf 2 - z 2| := by rw [abs_neg, abs_neg]
        _ < 416 * deltaConst := by linarith
    have : s0 - cConst = (s0 - (u.pmf 0 + u.pmf 2)) + (u.pmf 0 + u.pmf 2 - cConst) := by ring
    rw [this]
    exact (abs_add_le _ _).trans_lt (by linarith)
  -- Show `∑ j, |z j - familyU m' t0 j| ≤ 6 * |s0 - cConst|`
  have hz_fam : ∑ j : ZMod 5, |z j - familyU m' t0 j| ≤ 6 * |s0 - cConst| :=
    z_to_familyU_l1 m' (fCos u.pmf kKeep) (fSin u.pmf kKeep)
  -- Total `ℓ¹` distance `< 3600 δ`
  have hl1 : ∑ j : ZMod 5, |u.pmf j - familyU m' t0 j| < 3600 * deltaConst := by
    have htri : ∑ j : ZMod 5, |u.pmf j - familyU m' t0 j| ≤
        (∑ j : ZMod 5, |u.pmf j - z j|) + (∑ j : ZMod 5, |z j - familyU m' t0 j|) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => abs_sub_le (u.pmf j) (z j) (familyU m' t0 j)
    have h1 : ∑ j : ZMod 5, |u.pmf j - z j| < 5 * (208 * deltaConst) := by
      have : ∑ j : ZMod 5, |u.pmf j - z j| < ∑ _j : ZMod 5, (208 * deltaConst) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => huz j
      simpa using this
    unfold deltaConst at *
    linarith
  -- Step 4: By reflection symmetry `j ↦ 2 - j` if `t0 < 0`, reduce to `t ≥ 0`!
  by_cases ht0 : 0 ≤ t0
  · exact c5_cube_bernstein_contradiction m' u hν_pos hν_lt ht0 hA1 hA3 hl1
  · push Not at ht0
    -- Reflect `u` across `j ↦ 2 - j` (automorphism of `C₅` mapping `familyU m' t0` to `familyU m' (-t0)`)
    let refl : ZMod 5 ≃ ZMod 5 :=
      ⟨fun j => 2 - j, fun j => 2 - j, fun j => by ring, fun j => by ring⟩
    let uRefl : ProbDist (ZMod 5) :=
      { pmf := fun j => u.pmf (refl j)
        nonneg := fun j => u.nonneg (refl j)
        sum_one := by simpa [refl] using Equiv.sum_comp refl u.pmf |>.trans u.sum_one }
    have hrefl_adj : ∀ a b : ZMod 5, (cycleGraph 5).Adj (refl a) (refl b) ↔ (cycleGraph 5).Adj a b := by
      decide
    have hA_refl : ∀ k : ℕ, weightedIndepNumber (cycleGraph 5) k uRefl ≤
        weightedIndepNumber (cycleGraph 5) k u := by
      intro k
      obtain ⟨I, hI, hIsum⟩ := exists_indepSet_eq_weightedIndepNumber (cycleGraph 5) k uRefl
      rw [← hIsum]
      let Φ : (Fin k → ZMod 5) → (Fin k → ZMod 5) := fun x i => refl (x i)
      have hΦ_inj : Function.Injective Φ := fun x y h => funext fun i => refl.injective (congrFun h i)
      have hI' : IsIndepSet (strongPower (cycleGraph 5) k) (I.image Φ) := by
        intro a ha b hb hab
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        apply hI x hx y hy
        refine ⟨fun h => hab.1 (congrArg Φ h), fun i => ?_⟩
        rcases hab.2 i with heq | hadj
        · exact Or.inl (refl.injective heq)
        · exact Or.inr ((hrefl_adj _ _).mp hadj)
      have hsum_eq : ∑ x ∈ I, iidProbWeight uRefl k x = ∑ y ∈ I.image Φ, iidProbWeight u k y := by
        rw [Finset.sum_image (fun a _ b _ h => hΦ_inj h)]
        rfl
      rw [hsum_eq]
      exact sum_le_weightedIndepNumber (cycleGraph 5) k u hI'
    have hfam_refl : ∀ j : ZMod 5, familyU m' (-t0) j = familyU m' t0 (refl j) := by
      intro j
      rcases fin2_eq m' with rfl | rfl <;>
        rcases zmod5_eq j with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [familyU, refl, Equiv.coe_fn_mk,
          show (2 : ZMod 5) - 0 = 2 by decide, show (2 : ZMod 5) - 1 = 1 by decide,
          show (2 : ZMod 5) - 2 = 0 by decide, show (2 : ZMod 5) - 3 = 4 by decide,
          show (2 : ZMod 5) - 4 = 3 by decide, ite_true, ite_false,
          show (1 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 1 by decide,
          show (3 : ZMod 5) ≠ 0 by decide, show (3 : ZMod 5) ≠ 1 by decide, show (3 : ZMod 5) ≠ 2 by decide,
          show (4 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 1 by decide, show (4 : ZMod 5) ≠ 2 by decide,
          show (4 : ZMod 5) ≠ 3 by decide]; try ring)
    have hl1_refl : ∑ j : ZMod 5, |uRefl.pmf j - familyU m' (-t0) j| < 3600 * deltaConst := by
      have heq : ∑ j : ZMod 5, |uRefl.pmf j - familyU m' (-t0) j| =
          ∑ j : ZMod 5, |u.pmf j - familyU m' t0 j| := by
        simp only [uRefl, hfam_refl]
        exact Equiv.sum_comp refl (fun j => |u.pmf j - familyU m' t0 j|)
      rwa [heq]
    exact c5_cube_bernstein_contradiction m' uRefl hν_pos hν_lt (by linarith)
      ((hA_refl 1).trans hA1) ((hA_refl 3).trans hA3) hl1_refl

/-! ## Theorem 3 (General Two-Wheel-Map Criterion) and Instantiations -/

/-- **Theorem 3 (Two-Wheel-Map Fourier-Stability Criterion):**
Suppose `G` contains an induced `5`-cycle `emb : ZMod 5 → V` and admits two homomorphisms
`f, h : G →g W5` such that:
(i) `f` maps `emb i` to the rim vertex `i` (`< 5`) and every vertex outside `range emb` to apex `5`;
(ii) the apex fiber `h⁻¹(5)` consists of two non-adjacent vertices `{emb i₀, emb j₀}` of the induced `C₅`.
Then `χ_∞(G) ≤ ((1 + √5)⁻¹ + 10⁻⁷)⁻¹ < 3.2360670 < 1 + √5`. -/
theorem two_wheel_map_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (hMS : MartonSimonyiInput V) (G : SimpleGraph V)
    (emb : ZMod 5 → V) (hemb_inj : Function.Injective emb)
    (hemb_adj : ∀ i j : ZMod 5, G.Adj (emb i) (emb j) ↔ (cycleGraph 5).Adj i j)
    (f h : G →g W5)
    (hf_rim : ∀ i : ZMod 5, f (emb i) = ⟨i.val, by have := ZMod.val_lt i; omega⟩)
    (hf_out : ∀ v : V, (∀ i : ZMod 5, v ≠ emb i) → f v = 5)
    (i₀ j₀ : ZMod 5) (hij₀_ne : i₀ ≠ j₀) (hij₀_nadj : ¬ (cycleGraph 5).Adj i₀ j₀)
    (hh_apex : ∀ v : V, h v = 5 ↔ v = emb i₀ ∨ v = emb j₀) :
    chiInf G ≤ 1 / (rConst + deltaConst) ∧
    1 / (rConst + deltaConst) < (3.2360670 : ℝ) ∧
    (3.2360670 : ℝ) < 1 + Real.sqrt 5 := by
  refine ⟨?_, two_wheel_numeric_ceiling.1, two_wheel_numeric_ceiling.2⟩
  set ρ := rConst + deltaConst
  have hρpos : 0 < ρ := by unfold ρ rConst deltaConst; positivity
  refine chiInf_le_inv_of_weighted_cover hMS G (m := 3) hρpos fun p => ?_
  by_contra hno
  push Not at hno
  have hA1 : weightedIndepNumber G 1 p < ρ := by
    simpa using hno 1 (by decide)
  have hA2 : weightedIndepNumber G 2 p < ρ ^ 2 := by
    simpa using hno 2 (by decide)
  have hA3 : weightedIndepNumber G 3 p < ρ ^ 3 := by
    simpa using hno 3 (by decide)
  -- Helper: any homomorphism `φ : G →g W5` has apex fiber mass `a` satisfying `r - δ/c ≤ a ≤ r + δ`
  have hapex_bounds : ∀ φ : G →g W5,
      let a := ∑ v ∈ Finset.univ.filter (fun v => φ v = 5), p.pmf v
      rConst - deltaConst / cConst ≤ a ∧ a ≤ ρ := by
    intro φ a
    -- Upper bound: `φ⁻¹(5)` is an independent set of `G`, so `a ≤ A_1(G, p) < ρ`
    have ha_le : a ≤ ρ := by
      let I : Finset (Fin 1 → V) := (Finset.univ.filter fun v => φ v = 5).image (fun v _ => v)
      have hI : IsIndepSet (strongPower G 1) I := by
        intro x hx y hy hxy
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        have huv : G.Adj u v := by
          rcases hxy.2 0 with heq | hadj
          · exact absurd (funext fun _ => heq) hxy.1
          · exact hadj
        have hW := φ.map_adj huv
        rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2] at hW
        exact W5.loopless.irrefl 5 hW
      have hsum : ∑ x ∈ I, iidProbWeight p 1 x = a := by
        rw [Finset.sum_image (fun u _ v _ heq => congrFun heq 0)]
        refine Finset.sum_congr rfl fun v _ => by simp [iidProbWeight]
      exact hsum ▸ (sum_le_weightedIndepNumber G 1 p hI).trans hA1.le
    -- Lower bound: pull back the 5 shift independent sets of `C₅^{⊠ 2}` along `φ`
    have ha_ge : rConst - deltaConst / cConst ≤ a := by
      let rim : Finset V := Finset.univ.filter fun v => φ v ≠ 5
      have hrim_mass : ∑ v ∈ rim, p.pmf v = 1 - a := by
        have htot : (∑ v ∈ Finset.univ.filter (fun v => φ v = 5), p.pmf v) +
            (∑ v ∈ rim, p.pmf v) = ∑ v : V, p.pmf v := by
          have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (fun v => φ v = 5) p.pmf
          simpa [rim] using this
        linarith [p.sum_one]
      let classOf (x : Fin 2 → V) : ZMod 5 :=
        ((φ (x 1)).val : ZMod 5) - 2 * ((φ (x 0)).val : ZMod 5)
      let rim2 : Finset (Fin 2 → V) := Finset.univ.filter fun x => x 0 ∈ rim ∧ x 1 ∈ rim
      have hrim2_mass : ∑ x ∈ rim2, iidProbWeight p 2 x = (1 - a) ^ 2 := by
        have hbij : ∑ x ∈ rim2, iidProbWeight p 2 x = ∑ q ∈ rim ×ˢ rim, p.pmf q.1 * p.pmf q.2 := by
          refine Finset.sum_bij (fun x _ => (x 0, x 1)) ?_ ?_ ?_ ?_
          · intro x hx; simp [rim2] at hx; simp [hx]
          · intro x _ y _ h; funext i; fin_cases i
            · exact congrArg Prod.fst h
            · exact congrArg Prod.snd h
          · rintro ⟨u, v⟩ huv; simp at huv
            exact ⟨![u, v], by simp [rim2, huv], rfl⟩
          · intro x _; simp [iidProbWeight, Fin.prod_univ_two]
        rw [hbij, Finset.sum_product]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hrim_mass, sq]
      -- Each of the 5 fibers `rim2.filter (classOf · = z)` is independent in `G^{⊠ 2}`
      have hfib_le : ∀ z : ZMod 5, ∑ x ∈ rim2.filter (fun x => classOf x = z), iidProbWeight p 2 x ≤ ρ ^ 2 := by
        intro z
        refine (sum_le_weightedIndepNumber G 2 p ?_).trans hA2.le
        intro x hx y hy hxy
        have hx2 := Finset.mem_filter.mp hx
        have hy2 := Finset.mem_filter.mp hy
        have hx_rim := (Finset.mem_filter.mp hx2.1).2
        have hy_rim := (Finset.mem_filter.mp hy2.1).2
        have hfx0 : (φ (x 0)).val < 5 := by
          have : φ (x 0) ≠ 5 := (Finset.mem_filter.mp hx_rim.1).2
          have := (φ (x 0)).isLt; omega
        have hfx1 : (φ (x 1)).val < 5 := by
          have : φ (x 1) ≠ 5 := (Finset.mem_filter.mp hx_rim.2).2
          have := (φ (x 1)).isLt; omega
        have hfy0 : (φ (y 0)).val < 5 := by
          have : φ (y 0) ≠ 5 := (Finset.mem_filter.mp hy_rim.1).2
          have := (φ (y 0)).isLt; omega
        have hfy1 : (φ (y 1)).val < 5 := by
          have : φ (y 1) ≠ 5 := (Finset.mem_filter.mp hy_rim.2).2
          have := (φ (y 1)).isLt; omega
        have hW : (strongPower W5 2).Adj (strongPowerHom φ 2 x) (strongPowerHom φ 2 y) :=
          (strongPowerHom φ 2).map_adj hxy
        have hcl : classOf x = classOf y := hx2.2.trans hy2.2.symm
        have hcheck : ∀ (a0 a1 b0 b1 : Fin 6),
            a0.val < 5 → a1.val < 5 → b0.val < 5 → b1.val < 5 →
            (a0 ≠ b0 ∨ a1 ≠ b1) →
            (a0 = b0 ∨ W5.Adj a0 b0) → (a1 = b1 ∨ W5.Adj a1 b1) →
            ((a1.val : ZMod 5) - 2 * (a0.val : ZMod 5)) =
            ((b1.val : ZMod 5) - 2 * (b0.val : ZMod 5)) → False := by decide
        have hne01 : φ (x 0) ≠ φ (y 0) ∨ φ (x 1) ≠ φ (y 1) := by
          by_contra h; push Not at h
          apply hW.1
          funext i; fin_cases i
          · exact h.1
          · exact h.2
        exact hcheck (φ (x 0)) (φ (x 1)) (φ (y 0)) (φ (y 1)) hfx0 hfx1 hfy0 hfy1 hne01 (hW.2 0) (hW.2 1) hcl
      have havg : (1 - a) ^ 2 ≤ 5 * ρ ^ 2 := by
        rw [← hrim2_mass, ← Finset.sum_fiberwise_of_maps_to (g := classOf) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        calc ∑ z : ZMod 5, ∑ x ∈ rim2.filter (fun x => classOf x = z), iidProbWeight p 2 x
            ≤ ∑ _z : ZMod 5, ρ ^ 2 := Finset.sum_le_sum fun z _ => hfib_le z
          _ = 5 * ρ ^ 2 := by simp
      have h1ma_nn : 0 ≤ 1 - a := by rw [← hrim_mass]; exact Finset.sum_nonneg fun v _ => p.nonneg v
      have hc2 : cConst ^ 2 = 1 / 5 := by
        unfold cConst; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      have hcpos : 0 < cConst := by linarith [cConst_bracket.1]
      have h1ma_le : 1 - a ≤ ρ / cConst := by
        have hsq : (1 - a) ^ 2 ≤ (ρ / cConst) ^ 2 := by
          rw [div_pow, hc2]; linarith
        nlinarith [div_nonneg hρpos.le hcpos.le]
      have hr_id : 1 - rConst / cConst = rConst := by
        have := rConst_rel; field_simp [hcpos.ne']; linarith
      have : 1 - ρ / cConst = rConst - deltaConst / cConst := by
        dsimp [ρ]; rw [add_div]; linarith
      linarith
    exact ⟨ha_ge, ha_le⟩
  obtain ⟨ha_ge, ha_le⟩ := hapex_bounds f
  obtain ⟨hb_ge, hb_le⟩ := hapex_bounds h
  set a := ∑ v ∈ Finset.univ.filter (fun v => f v = 5), p.pmf v
  set b := ∑ v ∈ Finset.univ.filter (fun v => h v = 5), p.pmf v
  have hc := cConst_bracket
  have h1ma_pos : 0 < 1 - a := by
    have hr_lt : rConst < 0.31 := by
      unfold rConst; rw [div_lt_iff₀ (by linarith [sqrt5_bracket.1])]; linarith [sqrt5_bracket.1]
    have ha_le' : a ≤ rConst + 1 / 10000000 := ha_le
    linarith
  -- Relabel `ZMod 5` by a dihedral automorphism `π : ZMod 5 ≃ ZMod 5` so `π 0 = i₀`, `π 2 = j₀`
  have hdihedral : ∃ π : ZMod 5 ≃ ZMod 5,
      π 0 = i₀ ∧ π 2 = j₀ ∧ ∀ x y : ZMod 5, (cycleGraph 5).Adj (π x) (π y) ↔ (cycleGraph 5).Adj x y := by
    have hex_all : ∀ (u v : ZMod 5), u ≠ v → ¬ (cycleGraph 5).Adj u v →
        ∃ (s : ZMod 5) (sgn : Bool),
          (if sgn then s + 0 else s - 0) = u ∧ (if sgn then s + 2 else s - 2) = v := by decide
    obtain ⟨s, sgn, h0, h2⟩ := hex_all i₀ j₀ hij₀_ne hij₀_nadj
    let π : ZMod 5 ≃ ZMod 5 :=
      if sgn then Equiv.addLeft s
      else ⟨fun x => s - x, fun x => s - x, fun x => by ring, fun x => by ring⟩
    have hadj_pos : ∀ (s x y : ZMod 5), (cycleGraph 5).Adj (s + x) (s + y) ↔ (cycleGraph 5).Adj x y := by decide
    have hadj_neg : ∀ (s x y : ZMod 5), (cycleGraph 5).Adj (s - x) (s - y) ↔ (cycleGraph 5).Adj x y := by decide
    refine ⟨π, ?_, ?_, ?_⟩
    · cases sgn <;> simpa [π] using h0
    · cases sgn <;> simpa [π] using h2
    · intro x y
      cases sgn
      · simpa [π] using hadj_neg s x y
      · simpa [π] using hadj_pos s x y
  obtain ⟨π, hπ0, hπ2, hπ_adj⟩ := hdihedral
  -- Define the normalized rim distribution `u` on `ZMod 5`
  have hrim_sum : ∑ i : ZMod 5, p.pmf (emb (π i)) = 1 - a := by
    have hcomp : ∑ i : ZMod 5, p.pmf (emb (π i)) = ∑ i : ZMod 5, p.pmf (emb i) :=
      Equiv.sum_comp π (fun i => p.pmf (emb i))
    rw [hcomp]
    have hfilt : Finset.univ.filter (fun v : V => f v ≠ 5) = Finset.univ.image emb := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hv
        by_contra hnot; push Not at hnot
        exact hv (hf_out v (fun i => (hnot i).symm))
      · rintro ⟨i, rfl⟩
        rw [hf_rim i]
        intro heq
        have := congrArg Fin.val heq
        dsimp at this
        have := ZMod.val_lt i
        omega
    have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V) (fun v => f v = 5) p.pmf
    rw [p.sum_one] at htot
    have hsum_img : ∑ v ∈ Finset.univ.filter (fun v => f v ≠ 5), p.pmf v = ∑ i : ZMod 5, p.pmf (emb i) := by
      rw [hfilt, Finset.sum_image (fun x _ y _ hxy => hemb_inj hxy)]
    linarith
  let u : ProbDist (ZMod 5) :=
    { pmf := fun i => p.pmf (emb (π i)) / (1 - a)
      nonneg := fun i => div_nonneg (p.nonneg _) h1ma_pos.le
      sum_one := by rw [← Finset.sum_div, hrim_sum, div_self h1ma_pos.ne'] }
  -- `b = p(emb i₀) + p(emb j₀)`, so `u 0 + u 2 = b / (1 - a)`
  have hb_eq : b = p.pmf (emb (π 0)) + p.pmf (emb (π 2)) := by
    rw [hπ0, hπ2]
    have hfilt : Finset.univ.filter (fun v : V => h v = 5) = {emb i₀, emb j₀} := by
      ext v; simp [hh_apex]
    dsimp [b]; rw [hfilt, Finset.sum_pair (hemb_inj.ne hij₀_ne)]
  set ν := ρ / (1 - a)
  -- Induced `C₅` bound: `A_j(C₅, u) ≤ ν^j` for `j = 1, 2, 3`
  have hAu : ∀ j : ℕ, weightedIndepNumber (cycleGraph 5) j u ≤
      weightedIndepNumber G j p / (1 - a) ^ j := by
    intro j
    obtain ⟨I, hI, hIsum⟩ := exists_indepSet_eq_weightedIndepNumber (cycleGraph 5) j u
    rw [← hIsum]
    let Φ : (Fin j → ZMod 5) → (Fin j → V) := fun x k => emb (π (x k))
    have hΦ_inj : Function.Injective Φ :=
      fun x y heq => funext fun k => π.injective (hemb_inj (congrFun heq k))
    have hI' : IsIndepSet (strongPower G j) (I.image Φ) := by
      intro x hx y hy hxy
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hy
      apply hI a' ha' b' hb'
      refine ⟨fun heq => hxy.1 (congrArg Φ heq), fun k => ?_⟩
      rcases hxy.2 k with heq | hadj
      · exact Or.inl (π.injective (hemb_inj heq))
      · exact Or.inr ((hπ_adj _ _).mp ((hemb_adj _ _).mp hadj))
    have hsum_eq : ∑ x ∈ I, iidProbWeight u j x =
        (∑ y ∈ I.image Φ, iidProbWeight p j y) / (1 - a) ^ j := by
      rw [Finset.sum_image (fun x _ y _ heq => hΦ_inj heq), Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [iidProbWeight, u, Φ, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rw [hsum_eq]
    exact div_le_div_of_nonneg_right (sum_le_weightedIndepNumber G j p hI') (pow_nonneg h1ma_pos.le j)
  have hAu1 : weightedIndepNumber (cycleGraph 5) 1 u ≤ ν := by
    have := hAu 1; rw [pow_one] at this
    exact this.trans (div_le_div_of_nonneg_right hA1.le h1ma_pos.le)
  have hAu2 : weightedIndepNumber (cycleGraph 5) 2 u ≤ ν ^ 2 := by
    have := hAu 2; rw [div_pow]
    exact this.trans (div_le_div_of_nonneg_right hA2.le (pow_nonneg h1ma_pos.le 2))
  have hAu3 : weightedIndepNumber (cycleGraph 5) 3 u ≤ ν ^ 3 := by
    have := hAu 3; rw [div_pow]
    exact this.trans (div_le_div_of_nonneg_right hA3.le (pow_nonneg h1ma_pos.le 3))
  -- Verify `|s - c| < 5 δ` and `ν < c + 3 δ`
  have hr_br : (0.30901699 : ℝ) < rConst ∧ rConst < 0.30901700 := by
    unfold rConst; have h := sqrt5_bracket
    constructor
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)]; linarith
  have hs_est : |u.pmf 0 + u.pmf 2 - cConst| < 5 * deltaConst := by
    have hs_eq : u.pmf 0 + u.pmf 2 - cConst = ((b - rConst) + cConst * (a - rConst)) / (1 - a) := by
      dsimp [u]; rw [← add_div, ← hb_eq]
      field_simp [h1ma_pos.ne']
      linarith [rConst_rel]
    rw [hs_eq, abs_div, abs_of_pos h1ma_pos, div_lt_iff₀ h1ma_pos]
    have hba : |b - rConst| ≤ deltaConst / cConst := by
      rw [abs_le]; constructor
      · linarith
      · have : deltaConst ≤ deltaConst / cConst := by
          rw [le_div_iff₀ (by linarith [hc.1])]; unfold deltaConst; linarith [hc.2]
        linarith
    have haa : |a - rConst| ≤ deltaConst / cConst := by
      rw [abs_le]; constructor
      · linarith
      · have : deltaConst ≤ deltaConst / cConst := by
          rw [le_div_iff₀ (by linarith [hc.1])]; unfold deltaConst; linarith [hc.2]
        linarith
    have htri : |(b - rConst) + cConst * (a - rConst)| ≤ deltaConst / cConst + deltaConst := by
      have hcpos : 0 < cConst := by linarith [hc.1]
      calc |(b - rConst) + cConst * (a - rConst)|
          ≤ |b - rConst| + |cConst * (a - rConst)| := abs_add_le _ _
        _ = |b - rConst| + cConst * |a - rConst| := by rw [abs_mul, abs_of_pos hcpos]
        _ ≤ deltaConst / cConst + cConst * (deltaConst / cConst) := by
            linarith [mul_le_mul_of_nonneg_left haa hcpos.le]
        _ = deltaConst / cConst + deltaConst := by field_simp [hcpos.ne']
    have hdiv_lt : deltaConst / cConst < 2.24 * deltaConst := by
      rw [div_lt_iff₀ (by linarith [hc.1])]; unfold deltaConst; linarith [hc.1]
    have h1ma_gt : (0.69 : ℝ) < 1 - a := by
      have ha_le' : a ≤ rConst + 1 / 10000000 := ha_le
      linarith [hr_br.2]
    have hd_pos : 0 < deltaConst := by unfold deltaConst; norm_num
    nlinarith
  have hν_est : ν < cConst + 3 * deltaConst := by
    have hν_eq : ν - cConst = (deltaConst + cConst * (a - rConst)) / (1 - a) := by
      dsimp [ν, ρ]; field_simp [h1ma_pos.ne']; linarith [rConst_rel]
    have hlt : (deltaConst + cConst * (a - rConst)) / (1 - a) < 3 * deltaConst := by
      rw [div_lt_iff₀ h1ma_pos]
      have ha_le' : a ≤ rConst + deltaConst := ha_le
      have h1ma_gt : (0.69 : ℝ) < 1 - a := by
        have : a ≤ rConst + 1 / 10000000 := ha_le
        linarith [hr_br.2]
      have hd_pos : 0 < deltaConst := by unfold deltaConst; norm_num
      nlinarith [hc.2]
    linarith
  exact c5_fourier_stability_contradiction u hν_est hs_est hAu1 hAu2 hAu3

/-! ## Explicit second wheel homomorphisms (Table IV) and instantiation to `Q9, Q10, Q12, Q14` -/

def hQ9 : Q9 →g W5 where
  toFun := ![5, 0, 5, 2, 3, 4, 1]
  map_rel' := by decide

def hQ10 : Q10 →g W5 where
  toFun := ![0, 1, 5, 3, 5, 4, 2]
  map_rel' := by decide

def hQ12 : Q12 →g W5 where
  toFun := ![0, 1, 5, 3, 5, 4, 2]
  map_rel' := by decide

def hQ14 : Q14 →g W5 where
  toFun := ![5, 0, 1, 5, 3, 2, 4]
  map_rel' := by decide

private def embC5InFin7 (i : ZMod 5) : Fin 7 := ⟨i.val, by have := ZMod.val_lt i; omega⟩

/-- **Theorem 3, instantiations to `Q9, Q10, Q12, Q14`:**
All four residual split-apex pentagon cores satisfy
`χ_∞(Q) ≤ ((1 + √5)⁻¹ + 10⁻⁷)⁻¹ < 3.2360670 < 1 + √5`. -/
theorem chiInf_Q9_Q10_Q12_Q14_strict_sep (hMS : MartonSimonyiInput (Fin 7)) :
    (chiInf Q9 ≤ 1 / (rConst + deltaConst) ∧
     chiInf Q10 ≤ 1 / (rConst + deltaConst) ∧
     chiInf Q12 ≤ 1 / (rConst + deltaConst) ∧
     chiInf Q14 ≤ 1 / (rConst + deltaConst)) ∧
    1 / (rConst + deltaConst) < (3.2360670 : ℝ) ∧
    (3.2360670 : ℝ) < 1 + Real.sqrt 5 := by
  have hQ9 := two_wheel_map_bound hMS Q9 embC5InFin7 (by decide) (by decide)
    (homSplitApexToW5 _ _) hQ9 (by decide) (by decide) 0 2 (by decide) (by decide) (by decide)
  have hQ10 := two_wheel_map_bound hMS Q10 embC5InFin7 (by decide) (by decide)
    (homSplitApexToW5 _ _) hQ10 (by decide) (by decide) 2 4 (by decide) (by decide) (by decide)
  have hQ12 := two_wheel_map_bound hMS Q12 embC5InFin7 (by decide) (by decide)
    (homSplitApexToW5 _ _) hQ12 (by decide) (by decide) 2 4 (by decide) (by decide) (by decide)
  have hQ14 := two_wheel_map_bound hMS Q14 embC5InFin7 (by decide) (by decide)
    (homSplitApexToW5 _ _) hQ14 (by decide) (by decide) 0 3 (by decide) (by decide) (by decide)
  exact ⟨⟨hQ9.1, hQ10.1, hQ12.1, hQ14.1⟩, two_wheel_numeric_ceiling.1, two_wheel_numeric_ceiling.2⟩

/-! ## Corollary 1: Strict upper bound on non-uniform pentagon tilt -/

/-- **Corollary 1 (Strict Upper Bound on Non-Uniform Pentagon Tilt):**
For every probability distribution `P ∈ Δ(C₅)`,
`H(P) + P(0) + P(2) - C(C₅, P) ≤ log₂(((1 + √5)⁻¹ + 10⁻⁷)⁻¹) < log₂(1 + √5)`. -/
theorem corollary_q9_strict (hMS7 : MartonSimonyiInput (Fin 7))
    (hMS5 : MartonSimonyiInput (ZMod 5)) (P : ProbDist (ZMod 5)) :
    shannonEntropy P + P.pmf 0 + P.pmf 2 - hMS5.probCap (cycleGraph 5) P ≤
      log2 (1 / (rConst + deltaConst)) ∧
    log2 (1 / (rConst + deltaConst)) < log2 (1 + Real.sqrt 5) := by
  -- Define the twin-split lift `P̃ : ProbDist (Fin 7)` on `Q9`
  let Ptilde : ProbDist (Fin 7) :=
    { pmf := fun v => match v with
        | 0 => P.pmf 0 / 2
        | 1 => P.pmf 1
        | 2 => P.pmf 2 / 2
        | 3 => P.pmf 3
        | 4 => P.pmf 4
        | 5 => P.pmf 0 / 2
        | 6 => P.pmf 2 / 2
      nonneg := fun v => by fin_cases v <;> dsimp <;> linarith [P.nonneg 0, P.nonneg 1, P.nonneg 2, P.nonneg 3, P.nonneg 4]
      sum_one := by
        rw [Fin.sum_univ_seven]
        have hPsum : P.pmf 0 + P.pmf 1 + P.pmf 2 + P.pmf 3 + P.pmf 4 = 1 := by
          rw [← sum_zmod5 P.pmf]; exact P.sum_one
        dsimp; linarith }
  -- Step 1: `H(P̃) = H(P) + P(0) + P(2)`
  have hsplit_ent : ∀ x : ℝ, 0 ≤ x → 2 * negPLogP (x / 2) = negPLogP x + x := by
    intro x hx
    unfold negPLogP
    by_cases hx0 : 0 < x
    · have hx2 : 0 < x / 2 := by linarith
      simp only [not_le.mpr hx0, not_le.mpr hx2, ite_false]
      unfold log2
      rw [Real.log_div hx0.ne' (by norm_num : (2 : ℝ) ≠ 0)]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      field_simp [hlog2]; ring
    · have hxeq : x = 0 := le_antisymm (not_lt.mp hx0) hx
      simp [hxeq]
  have hH_eq : shannonEntropy Ptilde = shannonEntropy P + P.pmf 0 + P.pmf 2 := by
    unfold shannonEntropy
    rw [Fin.sum_univ_seven, sum_zmod5]
    dsimp [Ptilde]
    linarith [hsplit_ent (P.pmf 0) (P.nonneg 0), hsplit_ent (P.pmf 2) (P.nonneg 2)]
  -- Step 2: `C(Q9, P̃) ≤ C(C5, P)` via the twin projection `cohomQ9_C5` and continuity on rational types
  have hC_le : hMS7.probCap Q9 Ptilde ≤ hMS5.probCap (cycleGraph 5) P := by
    -- Suffices to show `C(Q9, P̃) ≤ C(C5, P) + ε` for every `ε > 0`
    suffices h : ∀ ε > 0, hMS7.probCap Q9 Ptilde ≤ hMS5.probCap (cycleGraph 5) P + ε by
      by_contra hgt; push Not at hgt
      linarith [h ((hMS7.probCap Q9 Ptilde - hMS5.probCap (cycleGraph 5) P) / 2) (by linarith)]
    intro ε hε
    obtain ⟨δ7, hδ7, hcont7⟩ := hMS7.continuous Q9 Ptilde (ε / 3) (by linarith)
    obtain ⟨δ5, hδ5, hcont5⟩ := hMS5.continuous (cycleGraph 5) P (ε / 3) (by linarith)
    set δ := min δ7 (δ5 / 2)
    have hδ : 0 < δ := lt_min hδ7 (by linarith)
    -- Approximate `P̃` by a rational distribution `Q̃` with denominator `d` so `|Q̃_v - P̃_v| < δ`
    let d : ℕ := Nat.ceil ((7 : ℝ) / δ) + 1
    have hdpos : 0 < d := by omega
    have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
    have h7d : (7 : ℝ) / (d : ℝ) < δ := by
      rw [div_lt_iff₀ hdR]
      have h1 : (7 : ℝ) / δ < (d : ℝ) := by dsimp [d]; push_cast; linarith [Nat.le_ceil ((7 : ℝ) / δ)]
      have h2 := (div_lt_iff₀ hδ).mp h1; linarith
    let base (v : Fin 7) : ℕ := Nat.floor ((d : ℝ) * Ptilde.pmf v)
    have hbase_le : ∑ v : Fin 7, base v ≤ d := by
      have h1 : (∑ v : Fin 7, (base v : ℝ)) ≤ (d : ℝ) := by
        calc ∑ v : Fin 7, (base v : ℝ) ≤ ∑ v : Fin 7, (d : ℝ) * Ptilde.pmf v :=
              Finset.sum_le_sum fun v _ => Nat.floor_le (mul_nonneg hdR.le (Ptilde.nonneg v))
          _ = (d : ℝ) := by rw [← Finset.mul_sum, Ptilde.sum_one, mul_one]
      exact_mod_cast h1
    let rem : ℕ := d - ∑ v : Fin 7, base v
    have hrem_le : (rem : ℝ) ≤ 7 := by
      have h1 : (d : ℝ) - 7 ≤ ∑ v : Fin 7, (base v : ℝ) := by
        calc (d : ℝ) - 7 = ∑ v : Fin 7, ((d : ℝ) * Ptilde.pmf v - 1) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Ptilde.sum_one]; norm_num
          _ ≤ ∑ v : Fin 7, (base v : ℝ) :=
              Finset.sum_le_sum fun v _ => by linarith [Nat.lt_floor_add_one ((d : ℝ) * Ptilde.pmf v)]
      have h2 : (rem : ℝ) = (d : ℝ) - ∑ v : Fin 7, (base v : ℝ) := by
        dsimp [rem]; rw [Nat.cast_sub hbase_le, Nat.cast_sum]
      linarith
    let cnt (v : Fin 7) : ℕ := base v + if v = 0 then rem else 0
    have hcnt_sum : ∑ v : Fin 7, cnt v = d := by
      simp only [cnt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; omega
    let Qtilde : ProbDist (Fin 7) :=
      { pmf := fun v => (cnt v : ℝ) / (d : ℝ)
        nonneg := fun v => by positivity
        sum_one := by rw [← Finset.sum_div, ← Nat.cast_sum, hcnt_sum, div_self hdR.ne'] }
    -- Marginal `Q` of `Qtilde` under `cohomQ9_C5`
    let Q : ProbDist (ZMod 5) :=
      { pmf := fun i => ∑ v ∈ Finset.univ.filter (fun v : Fin 7 => cohomQ9_C5 v = i), Qtilde.pmf v
        nonneg := fun i => Finset.sum_nonneg fun v _ => Qtilde.nonneg v
        sum_one := by
          rw [Finset.sum_fiberwise_of_maps_to (g := cohomQ9_C5) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
          exact Qtilde.sum_one }
    have hQtilde_diff : ∀ v : Fin 7, |Qtilde.pmf v - Ptilde.pmf v| < δ := by
      intro v
      have hfl1 : (base v : ℝ) ≤ (d : ℝ) * Ptilde.pmf v :=
        Nat.floor_le (mul_nonneg hdR.le (Ptilde.nonneg v))
      have hfl2 : (d : ℝ) * Ptilde.pmf v - 1 < (base v : ℝ) := by
        linarith [Nat.lt_floor_add_one ((d : ℝ) * Ptilde.pmf v)]
      have habs : |(cnt v : ℝ) - (d : ℝ) * Ptilde.pmf v| ≤ 7 := by
        have hrem_nn : (0 : ℝ) ≤ rem := Nat.cast_nonneg rem
        dsimp only [cnt]
        split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
      have hdiv : |Qtilde.pmf v - Ptilde.pmf v| = |(cnt v : ℝ) - (d : ℝ) * Ptilde.pmf v| / (d : ℝ) := by
        dsimp [Qtilde]
        rw [show (cnt v : ℝ) / (d : ℝ) - Ptilde.pmf v = ((cnt v : ℝ) - (d : ℝ) * Ptilde.pmf v) / (d : ℝ) by
          field_simp [hdR.ne'], abs_div, abs_of_pos hdR]
      rw [hdiv]
      exact (div_le_div_of_nonneg_right habs hdR.le).trans_lt h7d
    have hQ_diff : ∀ i : ZMod 5, |Q.pmf i - P.pmf i| < δ5 := by
      intro i
      have hPi : P.pmf i = ∑ v ∈ Finset.univ.filter (fun v : Fin 7 => cohomQ9_C5 v = i), Ptilde.pmf v := by
        fin_cases i
        · change P.pmf 0 = ∑ v ∈ Finset.univ.filter (fun v : Fin 7 => cohomQ9_C5 v = 0), Ptilde.pmf v
          have hset : Finset.univ.filter (fun v : Fin 7 => cohomQ9_C5 v = 0) = {0, 5} := by decide
          rw [hset, Finset.sum_pair (by decide)]; dsimp [Ptilde]; ring
        · change P.pmf 1 = ∑ v ∈ Finset.univ.filter (fun v : Fin 7 => cohomQ9_C5 v = 1), Ptilde.pmf v
          have hset : Finset.univ.filter (fun v : Fin 7 => cohomQ9_C5 v = 1) = {1} := by decide
          rw [hset, Finset.sum_singleton]
        · change P.pmf 2 = ∑ v ∈ Finset.univ.filter (fun v : Fin 7 => cohomQ9_C5 v = 2), Ptilde.pmf v
          have hset : Finset.univ.filter (fun v : Fin 7 => cohomQ9_C5 v = 2) = {2, 6} := by decide
          rw [hset, Finset.sum_pair (by decide)]; dsimp [Ptilde]; ring
        · change P.pmf 3 = ∑ v ∈ Finset.univ.filter (fun v : Fin 7 => cohomQ9_C5 v = 3), Ptilde.pmf v
          have hset : Finset.univ.filter (fun v : Fin 7 => cohomQ9_C5 v = 3) = {3} := by decide
          rw [hset, Finset.sum_singleton]
        · change P.pmf 4 = ∑ v ∈ Finset.univ.filter (fun v : Fin 7 => cohomQ9_C5 v = 4), Ptilde.pmf v
          have hset : Finset.univ.filter (fun v : Fin 7 => cohomQ9_C5 v = 4) = {4} := by decide
          rw [hset, Finset.sum_singleton]
      have hcard_fib : (Finset.univ.filter (fun v : Fin 7 => cohomQ9_C5 v = i)).card ≤ 2 := by
        have hall : ∀ j : ZMod 5, (Finset.univ.filter (fun v : Fin 7 => cohomQ9_C5 v = j)).card ≤ 2 := by decide
        exact hall i
      have hrew : Q.pmf i - P.pmf i =
          ∑ v ∈ Finset.univ.filter (fun v : Fin 7 => cohomQ9_C5 v = i), (Qtilde.pmf v - Ptilde.pmf v) := by
        dsimp [Q]; rw [hPi, Finset.sum_sub_distrib]
      rw [hrew]
      have hne : (Finset.univ.filter (fun v : Fin 7 => cohomQ9_C5 v = i)).Nonempty := by
        have hall : ∀ j : ZMod 5, 0 < (Finset.univ.filter (fun v : Fin 7 => cohomQ9_C5 v = j)).card := by decide
        exact Finset.card_pos.mp (hall i)
      calc |∑ v ∈ Finset.univ.filter (fun v : Fin 7 => cohomQ9_C5 v = i), (Qtilde.pmf v - Ptilde.pmf v)|
          ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin 7 => cohomQ9_C5 v = i), |Qtilde.pmf v - Ptilde.pmf v| :=
            Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _v ∈ Finset.univ.filter (fun v : Fin 7 => cohomQ9_C5 v = i), δ :=
            Finset.sum_lt_sum_of_nonempty hne fun v _ => hQtilde_diff v
        _ = ((Finset.univ.filter (fun v : Fin 7 => cohomQ9_C5 v = i)).card : ℝ) * δ := by simp
        _ ≤ 2 * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_fib) hδ.le
        _ ≤ δ5 := by linarith [min_le_right δ7 (δ5 / 2)]
    -- `(typeClass d Qtilde).Nonempty`
    have hTne : (typeClass d Qtilde).Nonempty := by
      have hcard : Fintype.card (Σ v : Fin 7, Fin (cnt v)) = d := by
        simp [Fintype.card_sigma, hcnt_sum]
      let e : (Σ v : Fin 7, Fin (cnt v)) ≃ Fin d := Fintype.equivFinOfCardEq hcard
      refine ⟨fun i => (e.symm i).1, ?_⟩
      simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
      intro v
      have hfib : (Finset.univ.filter fun i : Fin d => (e.symm i).1 = v).card = cnt v := by
        let f : Fin (cnt v) → Fin d := fun j => e ⟨v, j⟩
        have hf : Function.Injective f := fun a b hab => eq_of_heq (Sigma.mk.inj (e.injective hab)).2
        have himg : Finset.univ.image f = Finset.univ.filter (fun i : Fin d => (e.symm i).1 = v) := by
          ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f]
          constructor
          · rintro ⟨j, rfl⟩; simp
          · intro hi; cases h : e.symm i with
            | mk w j => simp only [h] at hi; subst hi; exact ⟨j, by rw [← h, Equiv.apply_symm_apply]⟩
        rw [← himg, Finset.card_image_of_injective _ hf, Finset.card_fin]
      rw [hfib]; dsimp [Qtilde]; field_simp [hdR.ne']
    obtain ⟨k, hkpos, hkbound⟩ := hMS7.type_lower Q9 d Qtilde hdpos hTne (ε / 3) (by linarith)
    -- Push `typeClassIndepNumber Q9 (k * d) Qtilde ≤ typeClassIndepNumber (cycleGraph 5) (k * d) Q`
    have hproj_type : ∀ x ∈ typeClass (k * d) Qtilde, (fun t => cohomQ9_C5 (x t)) ∈ typeClass (k * d) Q := by
      intro x hx
      simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro i
      have hfib : (Finset.univ.filter fun t : Fin (k * d) => cohomQ9_C5 (x t) = i).card =
          ∑ v ∈ Finset.univ.filter (fun v : Fin 7 => cohomQ9_C5 v = i),
            (Finset.univ.filter fun t : Fin (k * d) => x t = v).card := by
        have h1 := Finset.card_eq_sum_card_fiberwise
          (f := x) (s := Finset.univ.filter fun t : Fin (k * d) => cohomQ9_C5 (x t) = i)
          (t := Finset.univ.filter fun v : Fin 7 => cohomQ9_C5 v = i)
          (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)
        rw [h1]
        refine Finset.sum_congr rfl fun v hv => ?_
        congr 1; ext t
        have hvi : cohomQ9_C5 v = i := (Finset.mem_filter.mp hv).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨by rw [h, hvi], h⟩⟩
      rw [hfib, Nat.cast_sum]
      simp_rw [hx]; rw [← Finset.mul_sum]
    have hTkd_ne : (typeClass (k * d) Qtilde).Nonempty := by
      obtain ⟨x, hx⟩ := hTne
      let y : Fin (k * d) → Fin 7 := fun i => x ⟨i.val % d, Nat.mod_lt _ hdpos⟩
      refine ⟨y, ?_⟩
      simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro v
      have hcard_eq : (Finset.univ.filter fun i : Fin (k * d) => y i = v).card =
          k * (Finset.univ.filter fun j : Fin d => x j = v).card := by
        have h1 : (Finset.univ.filter fun i : Fin (k * d) => y i = v).card =
            (Finset.univ.filter fun p : Fin k × Fin d => x p.2 = v).card := by
          refine Finset.card_bij (fun i _ => (⟨i.val / d, Nat.div_lt_of_lt_mul (mul_comm k d ▸ i.isLt)⟩,
              ⟨i.val % d, Nat.mod_lt _ hdpos⟩)) ?_ ?_ ?_
          · intro i hi; simp [y] at hi ⊢; exact hi
          · intro a _ b _ hab
            have h1 := congrArg (fun p : Fin k × Fin d => p.1.val) hab
            have h2 := congrArg (fun p : Fin k × Fin d => p.2.val) hab
            dsimp at h1 h2
            exact Fin.ext (by
              have ha := Nat.div_add_mod a.val d
              have hb := Nat.div_add_mod b.val d
              rw [h1, h2] at ha; omega)
          · rintro ⟨a, b⟩ hab; simp at hab
            refine ⟨⟨a.val * d + b.val, by have := a.isLt; have := b.isLt; nlinarith⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, y]
              have hmod : (a.val * d + b.val) % d = b.val := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
              have hfin : (⟨(a.val * d + b.val) % d, Nat.mod_lt _ hdpos⟩ : Fin d) = b := Fin.ext hmod
              rwa [hfin]
            · ext
              · dsimp; rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hdpos,
                  Nat.div_eq_of_lt b.isLt, zero_add]
              · dsimp; rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
        rw [h1]
        have hprod : Finset.univ.filter (fun p : Fin k × Fin d => x p.2 = v) =
            (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ.filter fun j : Fin d => x j = v) := by
          ext ⟨a, b⟩; simp
        rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      rw [hcard_eq, Nat.cast_mul, hx v, Nat.cast_mul]; ring
    have hT5ne : (typeClass (k * d) Q).Nonempty := by
      obtain ⟨y, hy⟩ := hTkd_ne
      exact ⟨fun t => cohomQ9_C5 (y t), hproj_type y hy⟩
    have hα_le : typeClassIndepNumber Q9 (k * d) Qtilde ≤ typeClassIndepNumber (cycleGraph 5) (k * d) Q := by
      have hmem : typeClassIndepNumber Q9 (k * d) Qtilde ∈
          { m : ℕ | ∃ S : Finset (Fin (k * d) → Fin 7),
            S ⊆ typeClass (k * d) Qtilde ∧ IsIndepSet (strongPower Q9 (k * d)) S ∧ S.card = m } := by
        apply Nat.sSup_mem
        · exact ⟨0, ∅, Finset.empty_subset _, fun _ h => by simp at h, rfl⟩
        · exact ⟨Fintype.card (Fin (k * d) → Fin 7), by rintro m ⟨S, -, -, rfl⟩; exact Finset.card_le_univ S⟩
      obtain ⟨S, hSsub, hSind, hScard⟩ := hmem
      let Φ : (Fin (k * d) → Fin 7) → (Fin (k * d) → ZMod 5) := fun x t => cohomQ9_C5 (x t)
      have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ t, (cycleGraph 5)ᶜ.Adj (cohomQ9_C5 (x t)) (cohomQ9_C5 (y t)) := by
        intro x hx y hy hxy
        have hnot := hSind x hx y hy
        have hex : ∃ t, x t ≠ y t ∧ ¬ Q9.Adj (x t) (y t) := by
          by_contra hall; push Not at hall
          exact hnot ⟨hxy, fun t => by by_cases ht : x t = y t; exact Or.inl ht; exact Or.inr (hall t ht)⟩
        obtain ⟨t, hne, hnadj⟩ := hex
        exact ⟨t, cohomQ9_C5.map_adj ⟨hne, hnadj⟩⟩
      have hinj : Set.InjOn Φ S := fun x hx y hy heq => by
        by_contra hne; obtain ⟨t, ht⟩ := hsep x hx y hy hne; exact ht.1 (congrFun heq t)
      rw [← hScard, ← Finset.card_image_of_injOn hinj]
      refine le_csSup ⟨Fintype.card (Fin (k * d) → ZMod 5), by
          rintro m ⟨T, -, -, rfl⟩; exact Finset.card_le_univ T⟩
        ⟨S.image Φ, ?_, ?_, rfl⟩
      · intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hproj_type x (hSsub hx)
      · intro a ha b hb hab
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨t, ht⟩ := hsep x hx y hy (fun h => hab.1 (congrArg Φ h))
        rcases hab.2 t with heq | hadj
        · exact ht.1 heq
        · exact ht.2 hadj
    have hα_pos : 0 < typeClassIndepNumber Q9 (k * d) Qtilde := by
      obtain ⟨y, hy⟩ := hTkd_ne
      have h1 : 1 ≤ typeClassIndepNumber Q9 (k * d) Qtilde :=
        le_csSup ⟨Fintype.card (Fin (k * d) → Fin 7), by rintro m ⟨S, -, -, rfl⟩; exact Finset.card_le_univ S⟩
          ⟨{y}, Finset.singleton_subset_iff.mpr hy, fun a ha b hb => by
            simp only [Finset.mem_singleton] at ha hb; subst ha hb; exact (strongPower Q9 (k * d)).irrefl, rfl⟩
      omega
    have h5up := hMS5.type_upper (cycleGraph 5) (k * d) Q (Nat.mul_pos hkpos hdpos) hT5ne
    have hlog_le : log2 (typeClassIndepNumber Q9 (k * d) Qtilde : ℝ) / ((k * d : ℕ) : ℝ) ≤
        log2 (typeClassIndepNumber (cycleGraph 5) (k * d) Q : ℝ) / ((k * d : ℕ) : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      unfold log2
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (by exact_mod_cast hα_pos) (by exact_mod_cast hα_le))
        (Real.log_pos one_lt_two).le
    have hC7 := abs_lt.mp (hcont7 Qtilde fun v => (hQtilde_diff v).trans_le (min_le_left _ _))
    have hC5 := abs_lt.mp (hcont5 Q hQ_diff)
    linarith
  -- Step 3: Combine with Simonyi's upper bound and Theorem 3 on `Q9`
  have hR0_Q9 : witsenhausenRate Q9 ≤ log2 (1 / (rConst + deltaConst)) := by
    have hpos : 0 < 1 / (rConst + deltaConst) := by unfold rConst deltaConst; positivity
    exact (chiInf_le_iff Q9 hpos).mp (chiInf_Q9_Q10_Q12_Q14_strict_sep hMS7).1.1
  have hsim := hMS7.simonyi_upper Q9 Ptilde
  have h1 : shannonEntropy P + P.pmf 0 + P.pmf 2 - hMS5.probCap (cycleGraph 5) P ≤
      log2 (1 / (rConst + deltaConst)) := by linarith
  have h2 : log2 (1 / (rConst + deltaConst)) < log2 (1 + Real.sqrt 5) := by
    unfold log2
    refine div_lt_div_of_pos_right (Real.log_lt_log (by unfold rConst deltaConst; positivity)
      (two_wheel_numeric_ceiling.1.trans two_wheel_numeric_ceiling.2)) (Real.log_pos one_lt_two)
  exact ⟨h1, h2⟩

end InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus
