import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.FiniteKL
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Explicit

/-!
# Lemma 1(c) and the upper bound of Lemma 1(d)

* `one_sub_h_ge`: `1 - h(1/2 + τ) ≥ (2/ln 2) τ²`.
* `one_sub_h_le`: `1 - h(1/2 - u) ≤ 2u²/(ln 2 (1 - 2u))` for `0 ≤ u < 1/2`.
* `mi_upper`: for a law of two bits with marginals in `(0,1)`, covariance `c` and
  `|c| ≤ τ Π(y₁,y₂)` for every cell of the product law `Π`, with `τ < 1`,
  `ln 2 · I(Y₁;Y₂) ≤ c²/(2V(1-τ))`, `V = m₁(1-m₁)m₂(1-m₂)` (the left side is `MI`, in nats).
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real Finset

/-- The Bernoulli law on `Bool` with `P(true) = p`. -/
def bern (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

lemma bern_isLaw {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsLaw (bern p) :=
  ⟨fun b => by cases b <;> simp [bern] <;> linarith, by simp [bern, Fintype.sum_bool]⟩

lemma Hn_bern {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    Hn (bern p) = Real.log 2 * InfoTheory.binaryEntropy p := by
  rw [InfoTheory.Known.binaryEntropy_eq_binEntropy h0 h1,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have : Real.log 2 ≠ 0 := by positivity
  field_simp
  simp [Hn, bern, Fintype.sum_bool]

lemma klN_bern_unif {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    klN (bern p) (fun _ => 1 / 2) = Real.log 2 * (1 - InfoTheory.binaryEntropy p) := by
  have hH := Hn_bern h0 h1
  have key : ∀ x : ℝ, 0 ≤ x → x * Real.log (x / (1 / 2)) = -Real.negMulLog x + x * Real.log 2 := by
    intro x hx
    rcases hx.lt_or_eq with hx | hx
    · rw [show x / (1 / 2) = x * 2 by ring, Real.log_mul hx.ne' (by norm_num), Real.negMulLog]
      ring
    · subst hx; simp
  unfold klN
  rw [Fintype.sum_bool]
  simp only [bern, if_true, Bool.false_eq_true, if_false]
  rw [key p h0, key (1 - p) (by linarith)]
  unfold Hn at hH
  rw [Fintype.sum_bool] at hH
  simp only [bern, if_true, Bool.false_eq_true, if_false] at hH
  linarith

/-- **Lemma 1(c), first claim.** `1 - h(1/2 + τ) ≥ (2/ln 2) τ²` for `|τ| ≤ 1/2`. -/
theorem one_sub_h_ge (τ : ℝ) (h0 : -(1 / 2) ≤ τ) (h1 : τ ≤ 1 / 2) :
    2 / Real.log 2 * τ ^ 2 ≤ 1 - InfoTheory.binaryEntropy (1 / 2 + τ) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp := binary_pinsker (bern (1 / 2 + τ)) (bern_isLaw (by linarith) (by linarith))
  rw [klN_bern_unif (by linarith) (by linarith)] at hp
  simp only [bern, if_true, Bool.false_eq_true, if_false] at hp
  rw [div_mul_eq_mul_div, div_le_iff₀ hl]
  nlinarith

/-- **Lemma 1(c), second claim.** `1 - h(1/2 - u) ≤ 2u²/(ln 2 (1 - 2u))` for `0 ≤ u < 1/2`. -/
theorem one_sub_h_le (u : ℝ) (h0 : 0 ≤ u) (h1 : u < 1 / 2) :
    1 - InfoTheory.binaryEntropy (1 / 2 - u) ≤ 2 * u ^ 2 / (Real.log 2 * (1 - 2 * u)) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk := klN_bern_unif (p := 1 / 2 - u) (by linarith) (by linarith)
  set v : Bool → ℝ := fun b => if b then -2 else 2 with hv
  have hb : bern (1 / 2 - u) = fun b => (fun _ => (1 / 2 : ℝ)) b * (1 + u * v b) := by
    funext b; cases b <;> simp [bern, hv] <;> (try ring)
  have hpos : ∀ b, 0 < 1 + u * v b := fun b => by cases b <;> simp [hv] <;> linarith
  have hpert := klN_perturb (fun _ => (1 / 2 : ℝ)) v u hpos
  rw [← hb] at hpert
  have hsum : ∑ b, (1 / 2 : ℝ) * v b = 0 := by simp [hv, Fintype.sum_bool]; (try ring)
  rw [hsum, mul_zero, add_zero] at hpert
  have hphi : ∀ b, phi (u * v b) ≤ 4 * u ^ 2 / (2 * (1 - 2 * u)) := by
    intro b
    have habs : |u * v b| = 2 * u := by
      cases b <;> simp [hv, abs_mul, abs_of_nonneg h0] <;> ring
    have hsq : (u * v b) ^ 2 = 4 * u ^ 2 := by cases b <;> simp [hv] <;> ring
    have := phi_upper (u * v b) (by cases b <;> simp [hv] <;> linarith)
      (by cases b <;> simp [hv] <;> linarith)
    rwa [habs, hsq] at this
  have hS : ∑ b, (1 / 2 : ℝ) * phi (u * v b) ≤ 4 * u ^ 2 / (2 * (1 - 2 * u)) := by
    rw [Fintype.sum_bool]
    have := hphi true; have := hphi false
    linarith
  rw [hk] at hpert
  have hden : 0 < Real.log 2 * (1 - 2 * u) := mul_pos hl (by linarith)
  rw [le_div_iff₀ hden]
  have h2 : 4 * u ^ 2 / (2 * (1 - 2 * u)) * (1 - 2 * u) = 2 * u ^ 2 := by
    have hne : 2 * (1 - 2 * u) ≠ 0 := (mul_pos two_pos (by linarith : (0 : ℝ) < 1 - 2 * u)).ne'
    rw [div_mul_eq_mul_div, div_eq_iff hne]; ring
  have h3 : Real.log 2 * (1 - InfoTheory.binaryEntropy (1 / 2 - u)) * (1 - 2 * u)
      ≤ 4 * u ^ 2 / (2 * (1 - 2 * u)) * (1 - 2 * u) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith

/-- **Lemma 1(d), upper bound** (nats): `ln 2 · I(Y₁;Y₂) ≤ c²/(2V(1-τ))`. -/
theorem mi_upper (r : Bool × Bool → ℝ) (hr : IsLaw r) (τ : ℝ) (hτ1 : τ < 1)
    (hm1 : 0 < mA r true) (hm1' : 0 < mA r false) (hm2 : 0 < mB r true) (hm2' : 0 < mB r false)
    (hτ : ∀ x : Bool × Bool, |r (true, true) - mA r true * mB r true| ≤ τ * (mA r x.1 * mB r x.2)) :
    MI r ≤ (r (true, true) - mA r true * mB r true) ^ 2 /
      (2 * (mA r true * mA r false * mB r true * mB r false) * (1 - τ)) := by
  set c := r (true, true) - mA r true * mB r true with hc
  set Pi : Bool × Bool → ℝ := fun x => mA r x.1 * mB r x.2 with hPi
  have hPpos : ∀ x, 0 < Pi x := by
    rintro ⟨a, b⟩; cases a <;> cases b <;> simp only [hPi] <;> positivity
  have hsum := hr.2
  rw [sum_bb] at hsum
  have eA : ∀ a, mA r a = r (a, true) + r (a, false) := fun a => by
    simp [mA, Fintype.sum_bool]
  have eB : ∀ b, mB r b = r (true, b) + r (false, b) := fun b => by
    simp [mB, Fintype.sum_bool]
  have s1 : mA r true + mA r false = 1 := by rw [eA, eA]; linarith
  have s2 : mB r true + mB r false = 1 := by rw [eB, eB]; linarith
  have hff : r (false, false) = 1 - r (true, true) - r (true, false) - r (false, true) := by
    linarith
  have hdiff : ∀ x, (r x - Pi x) ^ 2 = c ^ 2 := by
    rintro ⟨a, b⟩
    cases a <;> cases b <;> simp only [hPi, hc, eA, eB, hff] <;> ring
  have hv : ∀ x, |(r x - Pi x) / Pi x| ≤ τ := by
    intro x
    rw [abs_div, abs_of_pos (hPpos x), div_le_iff₀ (hPpos x)]
    have := hτ x
    have e : |r x - Pi x| = |c| := by
      rw [← Real.sqrt_sq_eq_abs, hdiff x, Real.sqrt_sq_eq_abs]
    rw [e]; exact this
  have hτ0 : 0 ≤ τ := le_trans (abs_nonneg _) (hv (true, true))
  have hpos : ∀ x, 0 < 1 + 1 * ((r x - Pi x) / Pi x) := by
    intro x; have := (abs_le.mp (hv x)).1; linarith
  have hrr : r = fun x => Pi x * (1 + 1 * ((r x - Pi x) / Pi x)) := by
    funext x; have := (hPpos x).ne'; field_simp; ring
  have hMI : MI r = klN r Pi := MI_eq_klN r hr.1
  have hpert := klN_perturb Pi (fun x => (r x - Pi x) / Pi x) 1 hpos
  rw [← hrr] at hpert
  have hzero : ∑ x, Pi x * ((r x - Pi x) / Pi x) = 0 := by
    have : ∀ x, Pi x * ((r x - Pi x) / Pi x) = r x - Pi x := fun x => by
      have := (hPpos x).ne'; field_simp
    simp only [this]
    rw [Finset.sum_sub_distrib, hr.2]
    simp only [hPi]
    rw [sum_bb]
    have : mA r true * mB r true + mA r true * mB r false + mA r false * mB r true
        + mA r false * mB r false = (mA r true + mA r false) * (mB r true + mB r false) := by ring
    rw [this, s1, s2]; ring
  rw [hzero, mul_zero, add_zero] at hpert
  have hterm : ∀ x, Pi x * phi (1 * ((r x - Pi x) / Pi x)) ≤ c ^ 2 / (2 * (1 - τ)) * (1 / Pi x) := by
    intro x
    rw [one_mul]
    have hvx := hv x
    have h1 := phi_upper ((r x - Pi x) / Pi x) (by linarith [(abs_le.mp hvx).1])
      (by linarith [(abs_le.mp hvx).2])
    have hsq : ((r x - Pi x) / Pi x) ^ 2 = c ^ 2 / Pi x ^ 2 := by rw [div_pow, hdiff]
    rw [hsq] at h1
    have h2 : c ^ 2 / Pi x ^ 2 / (2 * (1 - |(r x - Pi x) / Pi x|)) ≤ c ^ 2 / Pi x ^ 2 / (2 * (1 - τ)) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (hPpos x).le
    have e : Pi x * (c ^ 2 / Pi x ^ 2 / (2 * (1 - τ))) = c ^ 2 / (2 * (1 - τ)) * (1 / Pi x) := by
      have := (hPpos x).ne'; field_simp
    linarith
  have hS := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hterm x
  rw [← Finset.mul_sum] at hS
  have hinv : ∑ x, 1 / Pi x = 1 / (mA r true * mA r false * mB r true * mB r false) := by
    rw [sum_bb]; simp only [hPi]
    field_simp
    linear_combination (mB r true + mB r false) * s1 + s2
  rw [hinv] at hS
  rw [hMI, hpert]
  calc _ ≤ c ^ 2 / (2 * (1 - τ)) * (1 / (mA r true * mA r false * mB r true * mB r false)) := hS
    _ = _ := by field_simp

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
