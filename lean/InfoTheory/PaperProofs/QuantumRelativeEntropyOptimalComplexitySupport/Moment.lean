module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Weighted second moment, Theorem 1(a). We work directly in the
eigenvalue representation to avoid divisions by zero overlaps. -/
@[expose] public section
noncomputable section
open Real
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity

def tangentSlope (x : ℝ) := 2 * log x / x

lemma tangentSlope_anti {x y : ℝ} (hx : exp 1 ≤ x) (hy : x ≤ y) :
    tangentSlope y ≤ tangentSlope x := by
  have hxp := (exp_pos 1).trans_le hx
  have hyp := hxp.trans_le hy
  have hl : 1 ≤ log x := by simpa using log_le_log (exp_pos 1) hx
  have hh := log_le_sub_one_of_pos (div_pos hyp hxp)
  rw [log_div hyp.ne' hxp.ne'] at hh
  rw [tangentSlope, tangentSlope, div_le_div_iff₀ hyp hxp]
  have ht := (le_div_iff₀ hxp).mp (le_sub_iff_add_le.mp hh)
  nlinarith only [ht, mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hl)]

lemma log_sq_mvt {a b : ℝ} (ha : exp 1 ≤ a) (hb : a < b) :
    ∃ c ∈ Set.Ioo a b, tangentSlope c * (b - a) = log b ^ 2 - log a ^ 2 := by
  have hd (x : ℝ) (hx : a ≤ x) : HasDerivAt (fun z => log z ^ 2) (tangentSlope x) x := by
    have hx' := ((exp_pos 1).trans_le ha).trans_le hx
    convert (Real.hasDerivAt_log hx'.ne').pow 2 using 1
    simp [tangentSlope, div_eq_mul_inv]
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun z => log z ^ 2) tangentSlope hb
    (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt) (fun x hx => hd x hx.1.le)
  exact ⟨c,hc,(eq_div_iff (sub_pos.mpr hb).ne').mp he⟩

lemma log_sq_tangent {u k : ℝ} (hu : 0 ≤ u) (hk : 0 ≤ k) :
    log (exp 1 + u) ^ 2 ≤ log (exp 1 + k) ^ 2 + tangentSlope (exp 1 + k) * (u-k) := by
  rcases lt_trichotomy u k with h|h|h
  · obtain ⟨c,hc,he⟩ := log_sq_mvt (le_add_of_nonneg_right hu) (add_lt_add_right h (exp 1))
    have hs := tangentSlope_anti ((le_add_of_nonneg_right hu).trans hc.1.le) hc.2.le
    nlinarith only [he, mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h.le)]
  · simp [h]
  · obtain ⟨c,hc,he⟩ := log_sq_mvt (le_add_of_nonneg_right hk) (add_lt_add_right h (exp 1))
    have hs := tangentSlope_anti (le_add_of_nonneg_right hk) hc.1.le
    nlinarith only [he, mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h.le)]

lemma small_log_square {u : ℝ} (hu : 0 < u) (h : u ≤ 1) :
    u * log u ^ 2 ≤ 4 / exp 1 ^ 2 := by
  let t := -log u / 2
  have ht : 0 ≤ t := by unfold t; linarith [Real.log_nonpos hu.le h]
  have he : t ≤ exp (t-1) := by linarith [Real.add_one_le_exp (t-1)]
  have hs := pow_le_pow_left₀ ht he 2
  have hid : u * exp (t - 1) ^ 2 = 1 / exp 1 ^ 2 := by
    rw [exp_sub, div_pow, ← Real.exp_nat_mul, show (↑(2:ℕ) : ℝ) * t = -log u by unfold t; norm_num; ring,
      Real.exp_neg, Real.exp_log hu]
    field_simp
  rw [show log u = -2*t by unfold t; ring]
  rw [show 4 / exp 1 ^ 2 = 4 * (1 / exp 1 ^ 2) by ring, ← hid]
  nlinarith only [mul_le_mul_of_nonneg_left hs hu.le]

lemma moment_point {x y k : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hk : 0 ≤ k) :
    x * (log x - log y)^2 ≤
      y * (4 / exp 1 ^ 2) + x * (log (exp 1 + k)^2 + tangentSlope (exp 1 + k) * (x/y-k)) := by
  have hu := div_nonneg hx hy.le
  have ht := log_sq_tangent hu hk
  by_cases hz : x = 0
  · rw [hz, zero_mul, zero_mul, add_zero]; positivity
  rw [← log_div hz hy.ne']
  rcases le_total (x/y) 1 with h|h
  · have hm := small_log_square (div_pos (lt_of_le_of_ne hx (Ne.symm hz)) hy) h
    have he := mul_le_mul_of_nonneg_left hm hy.le
    rw [← mul_assoc, mul_div_cancel₀ _ hy.ne'] at he
    exact he.trans (le_add_of_nonneg_right (mul_nonneg hx ((sq_nonneg _).trans ht)))
  · have hl := log_le_log (lt_of_lt_of_le zero_lt_one h)
      (le_add_of_nonneg_left (exp_pos 1).le)
    exact (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (log_nonneg h) hl 2).trans ht) hx).trans
      (le_add_of_nonneg_left (by positivity))

theorem moment_estimate {ι : Type} [Fintype ι] (w x y : ι → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxy : ∀ i, y i = 0 → w i * x i = 0)
    (hp : ∑ i, w i * x i = 1) (hq : ∑ i, w i * y i = 1)
    (hc : ∑ i, w i * x i * (x i / y i) ≤ κ) :
    ∑ i, w i * x i * (log (x i) - log (y i)) ^ 2 ≤
      4 / exp 1 ^ 2 + log (exp 1 + κ) ^ 2 := by
  let c := tangentSlope (exp 1 + κ)
  have hcn : 0 ≤ c := by
    have hl : 1 ≤ log (exp 1 + κ) := by
      simpa using log_le_log (exp_pos 1) (le_add_of_nonneg_right hκ)
    unfold c tangentSlope
    have := zero_le_one.trans hl
    positivity
  calc
    _ ≤ ∑ i, (w i * y i * (4 / exp 1 ^ 2) + w i * x i * log (exp 1 + κ) ^ 2 +
        c * (w i * x i * (x i / y i) - w i * x i * κ)) := by
      apply Finset.sum_le_sum
      intro i _
      rcases (hy i).eq_or_lt with hz|hz
      · simp [hxy i hz.symm, ← hz]
      have hm := mul_le_mul_of_nonneg_left (moment_point (hx i) hz hκ) (hw i)
      unfold c
      linarith only [hm]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, hq, one_mul,
        one_mul, one_mul]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hcn (sub_nonpos.mpr hc))


section Spectral
variable {d : ℕ} (x y : Fin d → ℝ) (U : Fin d → Fin d → ℂ) (κ : ℝ)

/-- In the σ-eigenbasis, U has columns equal to the eigenvectors of ρ.
This is the Löwner inequality tested on every complex vector. -/
def spectralDominance : Prop :=
  ∀ z : Fin d → ℂ, ∑ j, x j * Complex.normSq (∑ i, star (U i j) * z i) ≤
    κ * ∑ i, y i * Complex.normSq (z i)

/-- The spectral form of Tr ρ (log ρ − log σ)², with the weighted
contribution at a vanishing eigenvalue interpreted as zero. -/
def secondMoment :=
  ∑ i, ∑ j, Complex.normSq (U i j) * x j * (log (x j) - log (y i))^2

lemma single_spectral (hx : ∀ i, 0 ≤ x i) (h : spectralDominance x y U κ)
    (j : Fin d) (z : Fin d → ℂ) :
    x j * Complex.normSq (∑ i, star (U i j) * z i) ≤ κ * ∑ i, y i * Complex.normSq (z i) :=
  le_trans (Finset.single_le_sum (fun i _ => mul_nonneg (hx i) (Complex.normSq_nonneg (∑ t, star (U t i) * z t)))
    (Finset.mem_univ j)) (h z)

lemma spectral_support (hx : ∀ i, 0 ≤ x i) (h : spectralDominance x y U κ)
    (i j : Fin d) (hz : y i = 0) : Complex.normSq (U i j) * x j = 0 := by
  have he := single_spectral x y U κ hx h j (fun t => if t = i then 1 else 0)
  simp [mul_ite, Complex.star_def, hz] at he
  exact mul_comm _ _ |>.trans (le_antisymm he (mul_nonneg (hx _) (Complex.normSq_nonneg _)))

/-- A rank-one test against the pseudoinverse applied to column j suffices.
Terms whose denominator is zero vanish in this test. -/
lemma spectral_column_bound (hκ : 0 ≤ κ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (h : spectralDominance x y U κ) (j : Fin d) :
    (∑ i, Complex.normSq (U i j) * x j * (x j / y i)) ≤ κ * x j := by
  let z := fun i => U i j * ((y i)⁻¹ : ℝ)
  let r := ∑ i, Complex.normSq (U i j) * (y i)⁻¹
  have hr : 0 ≤ r := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Complex.normSq_nonneg _) (inv_nonneg.mpr (hy i))
  have he : (∑ i, star (U i j) * z i) = (r : ℂ) := by
    simp only [r, z, Complex.ofReal_sum, Complex.ofReal_mul, Complex.star_def, ← mul_assoc,
      Complex.normSq_eq_conj_mul_self]
  have hw : (∑ i, y i * Complex.normSq (z i)) = r := by
    apply Finset.sum_congr rfl
    intro i _
    rw [show z i = U i j * ((y i)⁻¹ : ℝ) from rfl, Complex.normSq_mul, Complex.normSq_ofReal]
    by_cases h0 : y i = 0
    · simp [h0]
    · field_simp
  have hu := single_spectral x y U κ hx h j z
  rw [he, hw, Complex.normSq_ofReal, ← mul_assoc] at hu
  have hs : x j * r ≤ κ := by
    rcases hr.eq_or_lt with h0|hp
    · simpa [← h0] using hκ
    · exact le_of_mul_le_mul_right hu hp
  apply le_trans _ (mul_le_mul_of_nonneg_right hs (hx j))
  apply le_of_eq
  unfold r
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv]; ring

theorem spectral_second_moment (hκ : 0 ≤ κ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hX : ∑ i, x i = 1) (hY : ∑ i, y i = 1)
    (hrow : ∀ i, ∑ j, Complex.normSq (U i j) = 1)
    (hcol : ∀ j, ∑ i, Complex.normSq (U i j) = 1)
    (h : spectralDominance x y U κ) :
    secondMoment x y U ≤ 4 / exp 1 ^ 2 + log (exp 1 + κ)^2 := by
  have hm := moment_estimate (ι := Fin d × Fin d) (fun p => Complex.normSq (U p.1 p.2))
    (fun p => x p.2) (fun p => y p.1) hκ (fun _ => Complex.normSq_nonneg _)
    (fun _ => hx _) (fun _ => hy _) (fun p => spectral_support x y U κ hx h p.1 p.2)
  simp only [Fintype.sum_prod_type] at hm
  apply hm
  · rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hcol, one_mul]
    exact hX
  · simp_rw [← Finset.sum_mul, hrow, one_mul]
    exact hY
  · rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun j _ => spectral_column_bound x y U κ hκ hx hy h j).trans ?_
    rw [← Finset.mul_sum, hX, mul_one]

end Spectral

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
end
