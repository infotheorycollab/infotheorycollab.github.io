import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.Numerics
import InfoTheory.Bridge.Quantum

/-!
# Entropy part of the near-Bell bound (Theorem 4)

* `entropy_excess` : if `∑ᵢ (λᵢ - 1/n)₊ ≤ τ < 1/n` then
  `H(λ) ≥ H(1/n + τ, 1/n, …, 1/n, 1/n - τ)` (no majorization theory: a three-piece concave chord
  minorant of `-x log x` with nodes `0, 1/n - τ, 1/n, 1/n + τ`).
* `Hw_lower` : `H(1/n + τ, 1/n, …, 1/n - τ) ≥ log₂ n - nτ²/((1 - n²τ²) ln 2)` for `nτ ≤ 1/2`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Real

theorem chord_lower {lo hi x : ℝ} (hlo : 0 ≤ lo) (hlh : lo < hi) (hx1 : lo ≤ x) (hx2 : x ≤ hi) :
    negPLogP lo + (x - lo) * ((negPLogP hi - negPLogP lo) / (hi - lo)) ≤ negPLogP x := by
  have hd : 0 < hi - lo := by linarith
  set b := (x - lo) / (hi - lo)
  have hb0 : 0 ≤ b := div_nonneg (by linarith) hd.le
  have hb1 : b ≤ 1 := (div_le_one hd).2 (by linarith)
  have hc := InfoTheory.Bridge.concaveOn_negPLogP.2 (Set.mem_Ici.2 hlo)
    (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ hi)) (sub_nonneg.2 hb1) hb0 (by ring)
  simp only [smul_eq_mul] at hc
  have hx : (1 - b) * lo + b * hi = x := by simp only [b]; field_simp; ring
  rw [hx] at hc
  have e : negPLogP lo + (x - lo) * ((negPLogP hi - negPLogP lo) / (hi - lo)) =
      (1 - b) * negPLogP lo + b * negPLogP hi := by simp only [b]; field_simp; ring
  linarith

theorem negPLogP_zero' : negPLogP 0 = 0 := by simp [negPLogP]

theorem sum_max_sub_le {ι : Type} [Fintype ι] (lam : ι → ℝ) (h1 : ∑ i, lam i = 1)
    (h0 : ∀ i, 0 ≤ lam i) {n : ℕ} {τ a : ℝ} (ha0 : 0 ≤ a) (hna : (n : ℝ) * a = 1 - n * τ)
    (hex : ∑ i, max (lam i - (a + τ)) 0 ≤ τ) (hτ : 0 ≤ τ) :
    ∑ i, max (lam i - a) 0 ≤ n * τ := by
  classical
  set J := Finset.univ.filter fun i => a < lam i
  have hJ : ∑ i, max (lam i - a) 0 = ∑ i ∈ J, (lam i - a) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by linarith)
  rw [hJ]
  by_cases hc : J.card + 1 ≤ n
  · have h2 : ∑ i ∈ J, (lam i - a) = ∑ i ∈ J, (lam i - (a + τ)) + J.card * τ := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul]
      ring
    have h3 : ∑ i ∈ J, (lam i - (a + τ)) ≤ ∑ i, max (lam i - (a + τ)) 0 :=
      (Finset.sum_le_sum fun i _ => le_max_left _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun i _ _ => le_max_right _ _)
    have h4 : (J.card : ℝ) + 1 ≤ n := by exact_mod_cast hc
    nlinarith
  · push Not at hc
    have h4 : (n : ℝ) ≤ J.card := by exact_mod_cast Nat.lt_succ_iff.1 hc
    have h5 : ∑ i ∈ J, lam i ≤ 1 := by
      rw [← h1]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun i _ _ => h0 i
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    nlinarith

/-- **Majorization-free entropy bound** behind the first inequality of Theorem 4. -/
theorem entropy_excess {ι : Type} [Fintype ι] (lam : ι → ℝ) (h0 : ∀ i, 0 ≤ lam i)
    (h1 : ∑ i, lam i = 1) {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : n * τ < 1)
    (hex : ∑ i, max (lam i - 1 / n) 0 ≤ τ) :
    negPLogP (1 / n + τ) + (n - 2) * negPLogP (1 / n) + negPLogP (1 / n - τ) ≤
      ∑ i, negPLogP (lam i) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set m : ℝ := 1 / n
  set a := m - τ
  set b := m + τ
  have hm : (n : ℝ) * m = 1 := by simp only [m]; field_simp
  have ha0 : 0 < a := by
    simp only [a, m]; rw [sub_pos, lt_div_iff₀ hn0]; linarith
  have hna : (n : ℝ) * a = 1 - n * τ := by simp only [a]; rw [mul_sub, hm]
  set f := negPLogP
  -- the case `τ = 0`
  rcases hτ0.eq_or_lt with hτz | hτp
  · subst hτz
    have hbm : b = m := by simp only [b, add_zero]
    have ham : a = m := by simp only [a, sub_zero]
    rw [hbm, ham]
    have hle : ∀ i, lam i ≤ m := by
      intro i
      have := (le_max_left (lam i - m) 0).trans
        (Finset.single_le_sum (f := fun j => max (lam j - m) 0) (fun j _ => le_max_right _ _)
          (Finset.mem_univ i))
      linarith
    have hm0 : 0 < m := by simp only [m]; positivity
    have hch : ∀ i, lam i * (f m / m) ≤ f (lam i) := by
      intro i
      have := chord_lower (le_refl 0) hm0 (h0 i) (hle i)
      simp only [f, negPLogP_zero', zero_add, sub_zero] at this
      simpa [f, mul_div_assoc] using this
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hch i
    rw [← Finset.sum_mul, h1, one_mul] at hs
    have : f m + (n - 2) * f m + f m = f m / m := by
      field_simp; simp only [m]; field_simp; ring
    rw [this]; exact hs
  -- the case `τ > 0`
  have hab : a < m := by simp only [a]; linarith
  have hmb : m < b := by simp only [b]; linarith
  set α := f a / a
  set β₁ := (f m - f a) / τ
  set β₂ := (f b - f m) / τ
  have hma : m - a = τ := by simp only [a]; ring
  have hbm : b - m = τ := by simp only [b]; ring
  have hba : b - a = 2 * τ := by simp only [a, b]; ring
  -- slope inequalities
  have hαβ : β₁ ≤ α := by
    have hc := chord_lower (le_refl 0) (ha0.trans hab) ha0.le hab.le
    simp only [f, negPLogP_zero', zero_add, sub_zero] at hc
    -- `f a ≥ a f(m)/m`, i.e. `f(m) ≤ f(a) m / a`
    have hm0 : 0 < m := ha0.trans hab
    have key : f m * a ≤ f a * m := by
      have h' := mul_le_mul_of_nonneg_right hc hm0.le
      rwa [show a * (negPLogP m / m) * m = negPLogP m * a by
        rw [mul_assoc, div_mul_cancel₀ _ hm0.ne']; ring] at h'
    simp only [α, β₁]
    rw [div_le_div_iff₀ hτp ha0]
    have e : f a * m = f a * a + f a * τ := by rw [← hma]; ring
    nlinarith [key, e]
  have hββ : β₂ ≤ β₁ := by
    have hc := chord_lower ha0.le (hab.trans hmb) hab.le hmb.le
    rw [hma, hba] at hc
    simp only [β₁, β₂]
    rw [div_le_div_iff_of_pos_right hτp]
    have : τ * ((f b - f a) / (2 * τ)) = (f b - f a) / 2 := by field_simp
    linarith
  -- the minorant
  set L : ℝ → ℝ := fun x => α * x - (α - β₁) * max (x - a) 0 - (β₁ - β₂) * max (x - m) 0
  have hLf : ∀ x, 0 ≤ x → x ≤ b → L x ≤ f x := by
    intro x hx0 hxb
    simp only [L]
    rcases le_total x a with hxa | hxa
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      have := chord_lower (le_refl 0) ha0 hx0 hxa
      simp only [f, negPLogP_zero', zero_add, sub_zero] at this
      simp only [α, f]; linarith [show x * (negPLogP a / a) = negPLogP a / a * x by ring]
    rcases le_total x m with hxm | hxm
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      have := chord_lower ha0.le hab hxa hxm
      rw [hma] at this
      have e : α * a = f a := by simp only [α]; field_simp
      simp only [β₁] at *; nlinarith
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      have := chord_lower (ha0.trans hab).le hmb hxm hxb
      rw [hbm] at this
      have e : α * a = f a := by simp only [α]; field_simp
      have e1 : β₁ * τ = f m - f a := by simp only [β₁]; field_simp
      simp only [β₂] at *
      have : α * x - (α - β₁) * (x - a) - (β₁ - (f b - f m) / τ) * (x - m) =
          f m + (x - m) * ((f b - f m) / τ) := by
        have hxa' : x - a = (x - m) + τ := by simp only [a]; ring
        rw [hxa']; linear_combination e + e1
      linarith
  have hle : ∀ i, lam i ≤ b := by
    intro i
    have := (le_max_left (lam i - m) 0).trans
      (Finset.single_le_sum (f := fun j => max (lam j - m) 0) (fun j _ => le_max_right _ _)
        (Finset.mem_univ i))
    simp only [b]; linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hLf (lam i) (h0 i) (hle i)
  have hex' : ∑ i, max (lam i - (a + τ)) 0 ≤ τ := by
    have : a + τ = m := by simp only [a]; ring
    rw [this]; exact hex
  have hexa := sum_max_sub_le lam h1 h0 ha0.le hna hex' hτp.le
  have hLsum : ∑ i, L (lam i) = α - (α - β₁) * ∑ i, max (lam i - a) 0 -
      (β₁ - β₂) * ∑ i, max (lam i - m) 0 := by
    simp only [L, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, mul_one]
  rw [hLsum] at hsum
  have h3 : α - (α - β₁) * (n * τ) - (β₁ - β₂) * τ ≤
      α - (α - β₁) * ∑ i, max (lam i - a) 0 - (β₁ - β₂) * ∑ i, max (lam i - m) 0 := by
    have := mul_le_mul_of_nonneg_left hexa (sub_nonneg.2 hαβ)
    have := mul_le_mul_of_nonneg_left hex (sub_nonneg.2 hββ)
    linarith
  have hαa : α * a = f a := by simp only [α]; field_simp
  have hβ1 : β₁ * τ = f m - f a := by simp only [β₁]; field_simp
  have hβ2 : β₂ * τ = f b - f m := by simp only [β₂]; field_simp
  have hid : α - (α - β₁) * (n * τ) - (β₁ - β₂) * τ = f b + (n - 2) * f m + f a := by
    linear_combination (-α) * hna + (n : ℝ) * hαa + ((n : ℝ) - 1) * hβ1 + hβ2
  simp only [b, a] at hid
  linarith

/-- `(1+u) ln(1+u) + (1-u) ln(1-u) ≤ u²/(1-u²)` for `0 ≤ u ≤ 1/2`. -/
theorem phi_bound {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    (1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u) ≤ u ^ 2 / (1 - u ^ 2) := by
  have hD : 0 < 1 - u ^ 2 := by nlinarith
  have hp : 0 < 1 + u := by linarith
  have hm : 0 < 1 - u := by linarith
  have hL := (log_scaled_bounds hu0 (by linarith) 2).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hL
  norm_num at hL
  rw [Real.log_div hp.ne' hm.ne'] at hL
  -- `ln(1 - u²) ≤ -u² - u⁴/2`
  set x := u ^ 2
  have hx0 : 0 ≤ x := sq_nonneg u
  have hx1 : x ≤ 1 / 4 := by simp only [x]; nlinarith
  set y := x / (2 - x)
  have hy0 : 0 ≤ y := div_nonneg hx0 (by linarith)
  have hy1 : y < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hly := (log_scaled_bounds hy0 hy1 1).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hly
  norm_num at hly
  have hyy : (1 + y) / (1 - y) = 1 / (1 - x) := by
    rw [div_eq_div_iff (sub_pos.mpr hy1).ne' (by linarith : (0 : ℝ) < 1 - x).ne']
    have h2x : (2 : ℝ) - x ≠ 0 := (by linarith : (0 : ℝ) < 2 - x).ne'
    simp only [y]; field_simp; ring
  rw [hyy, one_div, Real.log_inv] at hly
  have h2y : x + x ^ 2 / 2 ≤ 2 * y := by
    simp only [y]
    rw [show 2 * (x / (2 - x)) = 2 * x / (2 - x) by ring, le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg hx0 3]
  have hlx : Real.log (1 - x) ≤ -x - x ^ 2 / 2 := by linarith
  have hprod : Real.log (1 - x) = Real.log (1 + u) + Real.log (1 - u) := by
    rw [← Real.log_mul hp.ne' hm.ne']; congr 1; simp only [x]; ring
  -- combine
  set r := u ^ 5 / (1 - u ^ 2)
  have hr : r * (1 - u ^ 2) = u ^ 5 := by simp only [r]; exact div_mul_cancel₀ _ hD.ne'
  have hφ : (1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u) ≤
      -x - x ^ 2 / 2 + u * (2 * (u + u ^ 3 / 3) + 2 * r) := by
    have := mul_le_mul_of_nonneg_left hL hu0
    have e : (1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u) =
        Real.log (1 - x) + u * (Real.log (1 + u) - Real.log (1 - u)) := by rw [hprod]; ring
    rw [e]
    have e2 : 2 * (u + u ^ 3 / 3) + 2 * r = 2 * u + 2 * u ^ 3 / 3 + 2 * r := by ring
    nlinarith
  rw [le_div_iff₀ hD]
  have := mul_le_mul_of_nonneg_right hφ hD.le
  have h5 : 0 ≤ u ^ 4 * (5 - 11 * u ^ 2) := mul_nonneg (by positivity) (by nlinarith)
  simp only [x] at this
  nlinarith

/-- **Second inequality of Theorem 4**, in bits. -/
theorem Hw_lower {n : ℕ} (hn : 2 ≤ n) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : n * τ ≤ 1 / 2) :
    log2 n - n * τ ^ 2 / ((1 - n ^ 2 * τ ^ 2) * Real.log 2) ≤
      negPLogP (1 / n + τ) + (n - 2) * negPLogP (1 / n) + negPLogP (1 / n - τ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl := log_two_pos'
  set u := (n : ℝ) * τ
  have hu0 : 0 ≤ u := mul_nonneg hn0.le hτ0
  have hp : 0 < 1 + u := by linarith
  have hm : 0 < 1 - u := by linarith
  have hφ := phi_bound hu0 hτ
  have e1 : (1 : ℝ) / n + τ = (1 + u) / n := by simp only [u]; field_simp
  have e2 : (1 : ℝ) / n - τ = (1 - u) / n := by simp only [u]; field_simp
  have hf : ∀ c : ℝ, 0 < c → negPLogP (c / n) = c / n * (Real.log n - Real.log c) / Real.log 2 := by
    intro c hc
    rw [negPLogP, if_neg (not_le.mpr (by positivity)), log2, Real.log_div hc.ne' hn0.ne']
    ring
  have hf1 : negPLogP (1 / n) = 1 / n * (Real.log n - Real.log 1) / Real.log 2 := hf 1 one_pos
  rw [e1, e2, hf _ hp, hf _ hm, hf1, Real.log_one, log2]
  have hD : 0 < 1 - u ^ 2 := by nlinarith
  have key : (n : ℝ) * τ ^ 2 / ((1 - n ^ 2 * τ ^ 2) * Real.log 2) =
      u ^ 2 / (1 - u ^ 2) / n / Real.log 2 := by
    first | (simp only [u]; field_simp; done) | (simp only [u]; field_simp; ring)
  rw [key]
  have hφ' : ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) / n / Real.log 2 ≤
      u ^ 2 / (1 - u ^ 2) / n / Real.log 2 := by
    apply div_le_div_of_nonneg_right _ hl.le
    exact div_le_div_of_nonneg_right hφ hn0.le
  have e3 : (1 + u) / n * (Real.log n - Real.log (1 + u)) / Real.log 2 +
      (n - 2) * (1 / n * (Real.log n - 0) / Real.log 2) +
      (1 - u) / n * (Real.log n - Real.log (1 - u)) / Real.log 2 =
      Real.log n / Real.log 2 -
        ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) / n / Real.log 2 := by
    field_simp; ring
  rw [e3]; linarith

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
