import Mathlib

/-!
# Scalar inequalities behind Lemma 1(3) and Lemma 2
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Real

theorem le_of_sq_le_sq_nonneg {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hc; push Not at hc; nlinarith

/-- Monotonicity step of Lemma 1(3): with `λ + s = 1`, `p ≤ 2λ²` and `λω ≤ p`,
`√ω√λ + √(2-ω)√s ≤ √p + √(s(2 - p/λ))`. -/
theorem first_weight_scalar {p l s w : ℝ} (hls : l + s = 1) (hs : 0 ≤ s) (hl : 0 < l)
    (hp : 0 < p) (hpl : p ≤ 2 * l ^ 2) (hw0 : 0 ≤ w) (hwp : l * w ≤ p) :
    √w * √l + √(2 - w) * √s ≤ √p + √(s * (2 - p / l)) := by
  have hl1 : l ≤ 1 := by linarith
  have hpl' : p / l ≤ 2 * l := by rw [div_le_iff₀ hl]; nlinarith
  have hwl : w ≤ p / l := by rw [le_div_iff₀ hl]; linarith
  have h2w : 0 ≤ 2 - w := by nlinarith
  have h2p : 0 ≤ 2 - p / l := by nlinarith
  set A1 := √w * √l
  set A2 := √p
  set B1 := √(2 - w) * √s
  set B2 := √(s * (2 - p / l))
  have hA1 : A1 ^ 2 = l * w := by
    simp only [A1]; rw [mul_pow, sq_sqrt hw0, sq_sqrt hl.le]; ring
  have hA2 : A2 ^ 2 = p := sq_sqrt hp.le
  have hB1 : B1 ^ 2 = s * (2 - w) := by
    simp only [B1]; rw [mul_pow, sq_sqrt h2w, sq_sqrt hs]; ring
  have hB2 : B2 ^ 2 = s * (2 - p / l) := sq_sqrt (mul_nonneg hs h2p)
  have hA1n : 0 ≤ A1 := by positivity
  have hA2n : 0 ≤ A2 := sqrt_nonneg _
  have hB1n : 0 ≤ B1 := by positivity
  have hB2n : 0 ≤ B2 := sqrt_nonneg _
  have hA12 : A1 ≤ A2 := le_of_sq_le_sq_nonneg hA2n (by rw [hA1, hA2]; exact hwp)
  have hlB2 : l ^ 2 * B2 ^ 2 = s * (2 * l ^ 2 - l * p) := by
    rw [hB2]; field_simp
  have k1 : s * A2 ≤ l * B2 := by
    refine le_of_sq_le_sq_nonneg (mul_nonneg hl.le hB2n) ?_
    rw [show (s * A2) ^ 2 = s ^ 2 * A2 ^ 2 by ring, show (l * B2) ^ 2 = l ^ 2 * B2 ^ 2 by ring,
      hA2, hlB2]
    have : s * p ≤ 2 * l ^ 2 - l * p := by nlinarith
    nlinarith
  have k2 : s * A1 ≤ l * B1 := by
    refine le_of_sq_le_sq_nonneg (mul_nonneg hl.le hB1n) ?_
    rw [show (s * A1) ^ 2 = s ^ 2 * A1 ^ 2 by ring, show (l * B1) ^ 2 = l ^ 2 * B1 ^ 2 by ring,
      hA1, hB1]
    have h' : s * w ≤ l * (2 - w) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h' (mul_nonneg hs hl.le)]
  have e : l * (B1 ^ 2 - B2 ^ 2) = s * (A2 ^ 2 - A1 ^ 2) := by
    rw [hB1, hB2, hA2, hA1]; field_simp; ring
  by_contra hc
  push Not at hc
  have hgap : 0 < (B1 - B2) - (A2 - A1) := by linarith
  have hB12 : 0 < B1 + B2 := by linarith
  have key : l * (B1 + B2) * ((B1 - B2) - (A2 - A1)) ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add k1 k2) (sub_nonneg.2 hA12)]
  have : 0 < l * (B1 + B2) * ((B1 - B2) - (A2 - A1)) := by positivity
  linarith

/-- The weight function `φ(x) = x/(b + c x)` of the weighted Cauchy step. -/
def phiW (b c x : ℝ) : ℝ := x / (b + c * x)

theorem phiW_mono {b c x y : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (hx : 0 ≤ x) (hxy : x ≤ y) :
    phiW b c x ≤ phiW b c y := by
  unfold phiW
  rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  nlinarith

theorem phiW_nonneg {b c x : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (hx : 0 ≤ x) : 0 ≤ phiW b c x := by
  unfold phiW; positivity

/-- Case analysis of Lemma 2(1): `∑ φ(αⱼ) wⱼ ≤ p φ(t) + (λ - p) φ(1 - t)`. -/
theorem weighted_phi_sum {J : Type*} [Fintype J] [DecidableEq J] (α w : J → ℝ) (j₁ : J)
    {b c p l : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (hα0 : ∀ j, 0 ≤ α j) (hα1 : ∑ j, α j = 1)
    (hmax : ∀ j, α j ≤ α j₁) (hw0 : ∀ j, 0 ≤ w j) (hwp : ∀ j, w j ≤ p) (hwl : ∑ j, w j = l)
    (hpl : p ≤ l) :
    ∑ j, phiW b c (α j) * w j ≤ p * phiW b c (α j₁) + (l - p) * phiW b c (1 - α j₁) := by
  set t := α j₁
  have hrest : ∑ j ∈ Finset.univ.erase j₁, α j = 1 - t := by
    rw [← hα1, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]; ring
  have hle : ∀ j, j ≠ j₁ → α j ≤ 1 - t := by
    intro j hj
    rw [← hrest]
    exact Finset.single_le_sum (fun i _ => hα0 i) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
  have ht1 : t ≤ 1 := by
    have := hle; have h0 := hα0 j₁
    have : 0 ≤ 1 - t := by rw [← hrest]; exact Finset.sum_nonneg fun i _ => hα0 i
    linarith
  by_cases hbig : 1 / 2 ≤ t
  · have hw1 : ∑ j ∈ Finset.univ.erase j₁, w j = l - w j₁ := by
      rw [← hwl, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]; ring
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
    have hsum : ∑ j ∈ Finset.univ.erase j₁, phiW b c (α j) * w j ≤
        ∑ j ∈ Finset.univ.erase j₁, phiW b c (1 - t) * w j :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
        (phiW_mono hb hc (hα0 j) (hle j (Finset.ne_of_mem_erase hj))) (hw0 j)
    rw [← Finset.mul_sum, hw1] at hsum
    have hmono : phiW b c (1 - t) ≤ phiW b c t := phiW_mono hb hc (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left hmono (sub_nonneg.2 (hwp j₁))
    nlinarith
  · push Not at hbig
    have hsum : ∑ j, phiW b c (α j) * w j ≤ ∑ j, phiW b c t * w j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        (phiW_mono hb hc (hα0 j) (hmax j)) (hw0 j)
    rw [← Finset.mul_sum, hwl] at hsum
    have hmono : phiW b c t ≤ phiW b c (1 - t) := phiW_mono hb hc (hα0 j₁) (by linarith)
    have := mul_le_mul_of_nonneg_left hmono (sub_nonneg.2 hpl)
    nlinarith

theorem phiW_tangent {a b c t : ℝ} (hb : 0 < b) (hc : 0 < c) (habc : b + c = a) (ht : 0 ≤ t) :
    phiW b c t ≤ (a + b * (t - 1)) / a ^ 2 := by
  unfold phiW
  have ha : 0 < a := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  subst habc
  nlinarith [mul_nonneg (mul_nonneg hb.le hc.le) (sq_nonneg (1 - t))]

theorem phiW_le_div {b c x : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (hx : 0 ≤ x) :
    phiW b c x ≤ x / b :=
  div_le_div_of_nonneg_left hx hb (by nlinarith)

/-- `G(t) ≤ G(1)` in Lemma 2(3), dual-6 form. -/
theorem G_bound {a b c p l V t : ℝ} (hb : 0 < b) (hc : 0 < c) (habc : b + c = a)
    (hp : a ^ 2 = p) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hV : 0 ≤ V) (hlp : 0 ≤ l - p)
    (hcond : l - p ≤ b * (b + V - c)) :
    p / 2 * phiW b c t + (l - p) / 2 * phiW b c (1 - t) + V * √t - c * t / 2 ≤
      a / 2 + V - c / 2 := by
  have ha : 0 < a := by linarith
  have h1 : p / 2 * phiW b c t ≤ (a + b * (t - 1)) / 2 := by
    have := mul_le_mul_of_nonneg_left (phiW_tangent hb hc habc ht0) (by rw [← hp]; positivity : 0 ≤ p / 2)
    refine this.trans (le_of_eq ?_)
    rw [← hp]; field_simp
  have h3 : (l - p) / b ≤ b + V - c := by rw [div_le_iff₀ hb]; linarith
  have h2 : (l - p) / 2 * phiW b c (1 - t) ≤ (b + V - c) * (1 - t) / 2 := by
    have e1 := mul_le_mul_of_nonneg_left (phiW_le_div hb hc.le (by linarith : 0 ≤ 1 - t))
      (by linarith : 0 ≤ (l - p) / 2)
    refine e1.trans ?_
    have e2 := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ (1 - t) / 2)
    calc (l - p) / 2 * ((1 - t) / b) = (l - p) / b * ((1 - t) / 2) := by ring
      _ ≤ (b + V - c) * ((1 - t) / 2) := e2
      _ = _ := by ring
  have h4 : V * √t ≤ V * ((1 + t) / 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hV
    nlinarith [sq_nonneg (√t - 1), sq_sqrt ht0]
  nlinarith

/-- Dual-7 form: `G̃(t) ≤ a/2` when `b² ≥ λ - p`. -/
theorem G7_bound {a b c p l t : ℝ} (hb : 0 < b) (hc : 0 < c) (habc : b + c = a)
    (hp : a ^ 2 = p) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hlp : 0 ≤ l - p) (hcond : l - p ≤ b ^ 2) :
    p / 2 * phiW b c t + (l - p) / 2 * phiW b c (1 - t) ≤ a / 2 := by
  have ha : 0 < a := by linarith
  have h1 : p / 2 * phiW b c t ≤ (a + b * (t - 1)) / 2 := by
    have := mul_le_mul_of_nonneg_left (phiW_tangent hb hc habc ht0) (by rw [← hp]; positivity : 0 ≤ p / 2)
    refine this.trans (le_of_eq ?_)
    rw [← hp]; field_simp
  have h3 : (l - p) / b ≤ b := by rw [div_le_iff₀ hb]; nlinarith
  have h2 : (l - p) / 2 * phiW b c (1 - t) ≤ b * (1 - t) / 2 := by
    have e1 := mul_le_mul_of_nonneg_left (phiW_le_div hb hc.le (by linarith : 0 ≤ 1 - t))
      (by linarith : 0 ≤ (l - p) / 2)
    refine e1.trans ?_
    have e2 := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ (1 - t) / 2)
    calc (l - p) / 2 * ((1 - t) / b) = (l - p) / b * ((1 - t) / 2) := by ring
      _ ≤ b * ((1 - t) / 2) := e2
      _ = _ := by ring
  nlinarith

theorem amgm_c {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 < c) :
    √x * √y ≤ x / (2 * c) + c * y / 2 := by
  have h := sq_nonneg (√x - c * √y)
  have e : (√x - c * √y) ^ 2 = √x ^ 2 - 2 * c * (√x * √y) + c ^ 2 * √y ^ 2 := by ring
  rw [sq_sqrt hx, sq_sqrt hy] at e
  rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
  nlinarith

/-- Remainder bound of Lemma 2(2) in the reserved-second-value form (requires `c√t ≤ V`). -/
theorem remainder6 {ι : Type*} [DecidableEq ι] (T : Finset ι) {i₂ : ι} (hi₂ : i₂ ∈ T)
    (l β : ι → ℝ) {c t : ℝ} (hl0 : ∀ i ∈ T, 0 ≤ l i) (hβ0 : ∀ i ∈ T, 0 ≤ β i)
    (hβt : ∀ i ∈ T, β i ≤ t) (hc : 0 < c) (hct : c * √t ≤ √(l i₂)) :
    ∑ i ∈ T, √(l i) * √(β i) ≤
      √(l i₂) * √t + (∑ i ∈ T, l i - l i₂) / (2 * c) + c / 2 * (∑ i ∈ T, β i - t) := by
  rw [← Finset.add_sum_erase _ _ hi₂, ← Finset.add_sum_erase _ l hi₂,
    ← Finset.add_sum_erase _ β hi₂]
  have hrest : ∑ i ∈ T.erase i₂, √(l i) * √(β i) ≤
      ∑ i ∈ T.erase i₂, (l i / (2 * c) + c * β i / 2) :=
    Finset.sum_le_sum fun i hi => amgm_c (hl0 i (Finset.mem_of_mem_erase hi))
      (hβ0 i (Finset.mem_of_mem_erase hi)) hc
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum] at hrest
  have ht0 : 0 ≤ t := (hβ0 i₂ hi₂).trans (hβt i₂ hi₂)
  have hsb : √(β i₂) ≤ √t := sqrt_le_sqrt (hβt i₂ hi₂)
  have hV : 0 ≤ √(l i₂) := sqrt_nonneg _
  have key : √(l i₂) * √(β i₂) ≤ √(l i₂) * √t - c * (t - β i₂) / 2 := by
    have h1 : 0 ≤ (√t - √(β i₂)) * (√(l i₂) - c * (√t + √(β i₂)) / 2) := by
      apply mul_nonneg (by linarith)
      nlinarith [sqrt_nonneg (β i₂), sqrt_nonneg t]
    have := sq_sqrt ht0
    have := sq_sqrt (hβ0 i₂ hi₂)
    nlinarith
  have e2 : l i₂ + ∑ i ∈ T.erase i₂, l i - l i₂ = ∑ i ∈ T.erase i₂, l i := by ring
  rw [e2]
  linarith

/-- Dual-7 remainder bound: every singular value charged by AM–GM. -/
theorem remainder7 {ι : Type*} (T : Finset ι) (l β : ι → ℝ) {c : ℝ}
    (hl0 : ∀ i ∈ T, 0 ≤ l i) (hβ0 : ∀ i ∈ T, 0 ≤ β i) (hc : 0 < c) :
    ∑ i ∈ T, √(l i) * √(β i) ≤ (∑ i ∈ T, l i) / (2 * c) + c / 2 * ∑ i ∈ T, β i := by
  calc ∑ i ∈ T, √(l i) * √(β i) ≤ ∑ i ∈ T, (l i / (2 * c) + c * β i / 2) :=
        Finset.sum_le_sum fun i hi => amgm_c (hl0 i hi) (hβ0 i hi) hc
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => by ring

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
