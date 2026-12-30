import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.Walsh

/-!
# Krawtchouk values and the Cauchy (roots-of-unity) coefficient bound (for Lemma 3)

`kraw j y = ∑_{|S| = j} χ_S(y)` is the binary Krawtchouk polynomial `K_j(|y|)`; it is the
coefficient of `X^j` in `∏_t (1 + ε_t X)`, `ε_t = ±1`.  Extracting the coefficient with the
`(n+1)`-st roots of unity on the circle `|X| = r` and bounding the modulus there gives
`|K_j(i)| r^j ≤ (1 - r)^i (1 + r)^{n-i}` whenever `i (1 + r)² ≤ (n - i)(1 - r)²`
(the maximum of the modulus is attained at `X = r`).
-/

open scoped BigOperators ComplexConjugate
open Complex

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

variable {n : ℕ}

/-- `K_j(|y|) = ∑_{|S| = j} χ_S(y)`. -/
noncomputable def kraw (j : ℕ) (y : Fin n → Bool) : ℝ :=
  ∑ S : Finset (Fin n), if S.card = j then chi S y else 0

lemma filter_card_eq (j : ℕ) :
    (Finset.univ.filter fun S : Finset (Fin n) => S.card = j) = Finset.powersetCard j Finset.univ := by
  ext S; simp [Finset.mem_powersetCard]

lemma card_filter_card_eq (j : ℕ) :
    (Finset.univ.filter fun S : Finset (Fin n) => S.card = j).card = n.choose j := by
  rw [filter_card_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma kraw_zero (j : ℕ) : kraw j (fun _ : Fin n => false) = n.choose j := by
  unfold kraw
  have : ∀ S : Finset (Fin n), chi S (fun _ => false) = 1 := fun S => by simp [chi]
  simp only [this]
  rw [← Finset.sum_filter, Finset.sum_const, card_filter_card_eq, nsmul_eq_mul, mul_one]

/-- Radial Walsh functions in the Krawtchouk basis. -/
lemma wal_rad (γ : ℕ → ℝ) (y : Fin n → Bool) :
    wal (rad γ) y = ∑ j ∈ Finset.range (n + 1), γ j * kraw j y := by
  unfold wal rad kraw
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
    (g := fun S : Finset (Fin n) => S.card)
    (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (S.card_le_univ.trans_eq
      (Fintype.card_fin n))))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs with h
  · rw [h]
  · simp

/-- The sign `ε_t(y) = ±1`. -/
noncomputable def sgn (y : Fin n → Bool) (t : Fin n) : ℝ := if y t = true then -1 else 1

/-- Generating function: `∏_t (1 + ε_t c) = ∑_j K_j c^j`. -/
lemma gen_fun (y : Fin n → Bool) (c : ℂ) :
    ∏ t, (1 + (sgn y t : ℂ) * c) = ∑ j ∈ Finset.range (n + 1), (kraw j y : ℂ) * c ^ j := by
  have h1 : ∏ t, (1 + (sgn y t : ℂ) * c) = ∑ S : Finset (Fin n), (chi S y : ℂ) * c ^ S.card := by
    have := Finset.prod_add (fun t => (sgn y t : ℂ) * c) (fun _ => (1 : ℂ)) Finset.univ
    simp only [Finset.prod_const_one, mul_one, Finset.powerset_univ] at this
    rw [show (∏ t, (1 + (sgn y t : ℂ) * c)) = ∏ t, ((sgn y t : ℂ) * c + 1) from
      Finset.prod_congr rfl fun t _ => add_comm _ _, this]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, chi_eq_prod]
    push_cast
    rfl
  rw [h1]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
    (g := fun S : Finset (Fin n) => S.card)
    (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (S.card_le_univ.trans_eq
      (Fintype.card_fin n))))]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold kraw
  rw [Finset.sum_filter, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs with h
  · rw [h]
  · simp

/-! ## The maximum-modulus estimate on the circle -/

/-- For `v ∈ [-r, r]` and `i (1+r)² ≤ (n-i)(1-r)²`:
`(1+r²-2v)^i (1+r²+2v)^{n-i} ≤ ((1-r)²)^i ((1+r)²)^{n-i}`. -/
lemma max_mod {r v : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hv1 : -r ≤ v) (hv2 : v ≤ r) {i m : ℕ}
    (hi : (i : ℝ) * (1 + r) ^ 2 ≤ m * (1 - r) ^ 2) :
    (1 + r ^ 2 - 2 * v) ^ i * (1 + r ^ 2 + 2 * v) ^ m ≤ ((1 - r) ^ 2) ^ i * ((1 + r) ^ 2) ^ m := by
  set a := 1 + r ^ 2 - 2 * v
  set b := 1 + r ^ 2 + 2 * v
  set a0 := (1 - r) ^ 2
  set b0 := (1 + r) ^ 2
  have ha0 : 0 < a0 := by positivity
  have hb0 : 0 < b0 := by positivity
  have ha : a0 ≤ a := by simp only [a, a0]; nlinarith
  have hb : 0 < b := by simp only [b]; nlinarith
  have hapos : 0 < a := lt_of_lt_of_le ha0 ha
  have hla : Real.log a ≤ Real.log a0 + (a - a0) / a0 := by
    have := Real.log_le_sub_one_of_pos (div_pos hapos ha0)
    rw [Real.log_div hapos.ne' ha0.ne'] at this
    have : (a / a0 - 1) = (a - a0) / a0 := by field_simp
    linarith
  have hlb : Real.log b ≤ Real.log b0 + (b - b0) / b0 := by
    have := Real.log_le_sub_one_of_pos (div_pos hb hb0)
    rw [Real.log_div hb.ne' hb0.ne'] at this
    have : (b / b0 - 1) = (b - b0) / b0 := by field_simp
    linarith
  have hdiff : (i : ℝ) * ((a - a0) / a0) + m * ((b - b0) / b0) ≤ 0 := by
    have e1 : a - a0 = 2 * (r - v) := by simp only [a, a0]; ring
    have e2 : b - b0 = -(2 * (r - v)) := by simp only [b, b0]; ring
    rw [e1, e2]
    have hrv : 0 ≤ r - v := by linarith
    have : (i : ℝ) / a0 ≤ m / b0 := by
      rw [div_le_div_iff₀ ha0 hb0]; simp only [a0, b0]; linarith
    have h3 : (i : ℝ) * (2 * (r - v) / a0) + m * (-(2 * (r - v)) / b0) =
        2 * (r - v) * ((i : ℝ) / a0 - m / b0) := by ring
    rw [h3]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hlog : Real.log (a ^ i * b ^ m) ≤ Real.log (a0 ^ i * b0 ^ m) := by
    have e1 : Real.log (a ^ i * b ^ m) = i * Real.log a + m * Real.log b := by
      rw [Real.log_mul (pow_pos hapos _).ne' (pow_pos hb _).ne', Real.log_pow a i,
        Real.log_pow b m]
    have e2 : Real.log (a0 ^ i * b0 ^ m) = i * Real.log a0 + m * Real.log b0 := by
      rw [Real.log_mul (pow_pos ha0 _).ne' (pow_pos hb0 _).ne', Real.log_pow a0 i,
        Real.log_pow b0 m]
    rw [e1, e2]
    have h1 := mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg (α := ℝ) i)
    have h2 := mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg (α := ℝ) m)
    linarith
  exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog

/-- `‖1 + c‖² = 1 + 2 Re c + ‖c‖²`. -/
lemma norm_one_add_sq (c : ℂ) : ‖1 + c‖ ^ 2 = 1 + 2 * c.re + ‖c‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp; ring

lemma norm_one_sub_sq (c : ℂ) : ‖1 - c‖ ^ 2 = 1 - 2 * c.re + ‖c‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp; ring

/-- Modulus of the generating function on the circle `|c| = r`. -/
lemma gen_norm_le (y : Fin n → Bool) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {c : ℂ} (hc : ‖c‖ = r)
    (hi : (hwt y : ℝ) * (1 + r) ^ 2 ≤ ((n - hwt y : ℕ) : ℝ) * (1 - r) ^ 2) :
    ‖∏ t, (1 + (sgn y t : ℂ) * c)‖ ≤ (1 - r) ^ hwt y * (1 + r) ^ (n - hwt y) := by
  rw [norm_prod]
  have hsplit : ∏ t, ‖1 + (sgn y t : ℂ) * c‖ =
      ‖1 - c‖ ^ hwt y * ‖1 + c‖ ^ (n - hwt y) := by
    have : ∀ t, ‖1 + (sgn y t : ℂ) * c‖ = if y t = true then ‖1 - c‖ else ‖1 + c‖ := by
      intro t; unfold sgn; split_ifs <;> simp [sub_eq_add_neg]
    simp only [this]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    have hc' := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun t : Fin n => y t = true)
    rw [Finset.card_univ, Fintype.card_fin] at hc'
    unfold hwt; omega
  rw [hsplit]
  have hre1 : -r ≤ c.re := by
    have := Complex.abs_re_le_norm c; rw [hc] at this; linarith [neg_abs_le c.re]
  have hre2 : c.re ≤ r := by
    have := Complex.re_le_norm c; rw [hc] at this; exact this
  have hmm := max_mod hr0 hr1 hre1 hre2 hi
  have e1 : ‖1 - c‖ ^ 2 = 1 + r ^ 2 - 2 * c.re := by rw [norm_one_sub_sq, hc]; ring
  have e2 : ‖1 + c‖ ^ 2 = 1 + r ^ 2 + 2 * c.re := by rw [norm_one_add_sq, hc]; ring
  rw [← e1, ← e2, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 2 (hwt y),
    mul_comm 2 (n - hwt y), pow_mul, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow] at hmm
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hmm

/-! ## Roots-of-unity coefficient extraction -/

lemma geom_root_sum {N : ℕ} (hN : 0 < N) {ω : ℂ} (hω : IsPrimitiveRoot ω N) (e : ℕ) :
    ∑ m ∈ Finset.range N, (ω ^ e) ^ m = if N ∣ e then (N : ℂ) else 0 := by
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [pow_mul, hω.pow_eq_one, one_pow]; simp
  · have hne : ω ^ e ≠ 1 := fun h1 => h ((hω.pow_eq_one_iff_dvd e).mp h1)
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, sub_self,
      zero_div]

/-- **Cauchy coefficient bound**: `|K_j(i)| r^j ≤ (1-r)^i (1+r)^{n-i}` when
`i (1+r)² ≤ (n-i)(1-r)²`. -/
theorem kraw_bound (y : Fin n → Bool) {j : ℕ} (hj : j ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hi : (hwt y : ℝ) * (1 + r) ^ 2 ≤ ((n - hwt y : ℕ) : ℝ) * (1 - r) ^ 2) :
    |kraw j y| * r ^ j ≤ (1 - r) ^ hwt y * (1 + r) ^ (n - hwt y) := by
  set N := n + 1
  have hN : 0 < N := Nat.succ_pos n
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hω : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N hN.ne'
  have hω1 : ‖ω‖ = 1 := hω.norm'_eq_one hN.ne'
  set B := (1 - r) ^ hwt y * (1 + r) ^ (n - hwt y)
  set a : ℕ → ℂ := fun k => (kraw k y : ℂ)
  -- the filter identity
  have hfilt : ∑ m ∈ Finset.range N, (∏ t, (1 + (sgn y t : ℂ) * ((r : ℂ) * ω ^ m))) *
      (ω ^ m) ^ (N - j) = (N : ℂ) * (a j * (r : ℂ) ^ j) := by
    simp only [gen_fun]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.range N, a k * ((r : ℂ) * ω ^ m) ^ k *
        (ω ^ m) ^ (N - j) = a k * (r : ℂ) ^ k * (if N ∣ (k + (N - j)) then (N : ℂ) else 0) := by
      intro k _
      rw [← geom_root_sum hN hω, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring
    rw [Finset.sum_congr rfl this]
    have hdvd : ∀ k ∈ Finset.range (n + 1), (N ∣ (k + (N - j)) ↔ k = j) := by
      intro k hk
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      constructor
      · intro h
        obtain ⟨q, hq⟩ := h
        have h1 : k + (N - j) < 2 * N := by omega
        have h2 : 0 < k + (N - j) := by omega
        have : q = 1 := by
          rcases Nat.lt_or_ge q 2 with hq2 | hq2
          · interval_cases q <;> simp_all
          · nlinarith
        subst this; omega
      · rintro rfl; exact ⟨1, by omega⟩
    rw [Finset.sum_eq_single j]
    · rw [if_pos ((hdvd j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).mpr rfl)]; ring
    · intro k hk hkj
      rw [if_neg (fun h => hkj ((hdvd k hk).mp h))]; simp
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) h
  -- norm estimate
  have hnorm : ‖(N : ℂ) * (a j * (r : ℂ) ^ j)‖ ≤ N * B := by
    rw [← hfilt]
    calc ‖∑ m ∈ Finset.range N, (∏ t, (1 + (sgn y t : ℂ) * ((r : ℂ) * ω ^ m))) *
          (ω ^ m) ^ (N - j)‖
        ≤ ∑ m ∈ Finset.range N, ‖(∏ t, (1 + (sgn y t : ℂ) * ((r : ℂ) * ω ^ m))) *
          (ω ^ m) ^ (N - j)‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.range N, B := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [norm_mul, norm_pow, norm_pow, hω1, one_pow, one_pow, mul_one]
          refine gen_norm_le y hr0 hr1 ?_ hi
          rw [norm_mul, norm_pow, hω1, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hr0]
      _ = N * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real r, Real.norm_eq_abs r,
    abs_of_pos hr0] at hnorm
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have : ‖a j‖ = |kraw j y| := by simp [a, Complex.norm_real]
  rw [this] at hnorm
  exact le_of_mul_le_mul_left hnorm hN'

end InfoTheory.PaperProofs.CqChannelLowRateReliability
