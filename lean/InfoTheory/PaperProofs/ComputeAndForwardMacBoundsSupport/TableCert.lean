import InfoTheory.PaperProofs.ComputeAndForwardMacBoundsSupport.TransportAsymp

/-!
# Certified Rational Log Bounds & Proposition 1 (Table I) Witnesses

Proves:
- `log_artanh_bounds`: exact rational enclosure of `ln((1 + z)/(1 - z))` via the `M`-term
  `2 artanh(z)` Taylor polynomial with explicit geometric remainder bound (proved by MVT).
- `log_two_bounds`: `69314718 / 100000000 < ln 2 < 69314719 / 100000000`.
- `BEPI_one_three_eighths_lt_bits`: `BEPI(1, 3/8) / ln 2 < 0.497715` (Theorem 2(b)).
- `transport_P1_closed_lt_bits`: `(C(1) - γ(1, 1/6, 1)) / ln 2 < 0.485607` (Theorem 3(d)).
- `table1_witnesses_adm`: exact admissibility of all 12 rational witnesses in Proposition 1 / Table I
  (the full 6-digit outward-rounded Table I is also certified to `< 10⁻⁵⁰` by `code/certify_bounds.py`).
-/

open Real
open scoped BigOperators

namespace InfoTheory.PaperProofs.ComputeAndForwardMacBounds

/-! ### Exact Rational `artanh` Enclosure for `Real.log` -/

/-- Partial sum `2 ∑_{k=0}^{M-1} z^(2k+1) / (2k+1)`. -/
noncomputable def artanhSum (M : ℕ) (z : ℝ) : ℝ :=
  2 * ∑ k ∈ Finset.range M, z ^ (2 * k + 1) / (2 * k + 1 : ℝ)

lemma hasDerivAt_artanhSum (M : ℕ) (z : ℝ) :
    HasDerivAt (artanhSum M) (2 * ∑ k ∈ Finset.range M, z ^ (2 * k)) z := by
  unfold artanhSum
  have hterm : ∀ k ∈ Finset.range M,
      HasDerivAt (fun t : ℝ => t ^ (2 * k + 1) / (2 * k + 1 : ℝ)) (z ^ (2 * k)) z := fun k _ => by
    have h1 : HasDerivAt (fun t : ℝ => t ^ (2 * k + 1)) (((2 * k + 1 : ℕ) : ℝ) * z ^ (2 * k)) z := by
      simpa using hasDerivAt_pow (2 * k + 1) z
    have h2 := h1.div_const (2 * k + 1 : ℝ)
    refine h2.congr_deriv ?_
    have hne : (2 * k + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  exact (HasDerivAt.fun_sum hterm).const_mul 2

/-- **Exact `artanh` Taylor enclosure**: for `0 ≤ z < 1` and any `M : ℕ`,
`artanhSum M z ≤ ln((1 + z)/(1 - z)) ≤ artanhSum M z + 2 z^(2M+1) / ((2M+1)(1 - z²))`. -/
theorem log_artanh_bounds (M : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    artanhSum M z ≤ Real.log ((1 + z) / (1 - z)) ∧
      Real.log ((1 + z) / (1 - z)) ≤
        artanhSum M z + 2 * z ^ (2 * M + 1) / ((2 * M + 1 : ℝ) * (1 - z ^ 2)) := by
  have hderiv_log : ∀ u ∈ Set.Icc (0 : ℝ) z,
      HasDerivAt (fun t => Real.log ((1 + t) / (1 - t))) (2 / (1 - u ^ 2)) u := fun u hu => by
    have h1p : 0 < 1 + u := by linarith [hu.1]
    have h1m : 0 < 1 - u := by linarith [hu.2]
    have hdiv : HasDerivAt (fun t => (1 + t) / (1 - t)) (2 / (1 - u) ^ 2) u := by
      have ha : HasDerivAt (fun t => 1 + t) 1 u := by simpa using (hasDerivAt_id u).const_add 1
      have hb : HasDerivAt (fun t => 1 - t) (-1) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
      have hq := ha.div hb h1m.ne'
      refine hq.congr_deriv ?_
      field_simp [h1m.ne']; ring
    have hlog := hdiv.log (div_pos h1p h1m).ne'
    refine hlog.congr_deriv ?_
    have hsq : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
    rw [hsq]
    field_simp [h1p.ne', h1m.ne']
  have hgeom : ∀ u : ℝ, u ≠ 1 → u ≠ -1 →
      2 / (1 - u ^ 2) - 2 * ∑ k ∈ Finset.range M, u ^ (2 * k) =
        2 * u ^ (2 * M) / (1 - u ^ 2) := fun u hu1 hum1 => by
    have hne : 1 - u ^ 2 ≠ 0 := by
      intro h; have : (1 - u) * (1 + u) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2 <;> [exact hu1 (by linarith); exact hum1 (by linarith)]
    have hsum : (∑ k ∈ Finset.range M, u ^ (2 * k)) * (1 - u ^ 2) = 1 - u ^ (2 * M) := by
      have hpow : ∀ k, u ^ (2 * k) = (u ^ 2) ^ k := fun k => by rw [pow_mul]
      simp_rw [hpow]
      have hgs := geom_sum_mul (u ^ 2) M
      have h1 : (∑ k ∈ Finset.range M, (u ^ 2) ^ k) * (1 - u ^ 2) =
          -((∑ k ∈ Finset.range M, (u ^ 2) ^ k) * (u ^ 2 - 1)) := by ring
      rw [h1, hgs, ← pow_mul]
      ring
    field_simp [hne]
    linarith
  constructor
  · -- Lower bound: f(u) = log((1+u)/(1-u)) - artanhSum M u has f(0) = 0 and f'(u) ≥ 0
    let f : ℝ → ℝ := fun u => Real.log ((1 + u) / (1 - u)) - artanhSum M u
    have hfd : ∀ u ∈ Set.Icc (0 : ℝ) z, HasDerivAt f (2 * u ^ (2 * M) / (1 - u ^ 2)) u :=
      fun u hu => by
        have hu1 : u ≠ 1 := by linarith [hu.2]
        have hum1 : u ≠ -1 := by linarith [hu.1]
        refine ((hderiv_log u hu).sub (hasDerivAt_artanhSum M u)).congr_deriv ?_
        exact hgeom u hu1 hum1
    have hmono : MonotoneOn f (Set.Icc 0 z) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
        (fun u hu => (hfd u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hfd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          have hu' := interior_subset hu
          rw [(hfd u hu').deriv]
          have : 0 < 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2]
          have : 0 ≤ u := hu'.1
          positivity)
    have h0z := hmono ⟨le_rfl, hz0⟩ ⟨hz0, le_rfl⟩ hz0
    have hf0 : f 0 = 0 := by
      dsimp only [f, artanhSum]
      have hzero : ∑ k ∈ Finset.range M, (0 : ℝ) ^ (2 * k + 1) / (2 * ↑k + 1 : ℝ) = 0 :=
        Finset.sum_eq_zero (fun k _ => by simp)
      rw [hzero]; norm_num
    rw [hf0] at h0z
    dsimp only [f] at h0z
    linarith
  · -- Upper bound: g(u) = artanhSum M u + 2 u^(2M+1)/((2M+1)(1-z²)) - log((1+u)/(1-u))
    let g : ℝ → ℝ := fun u =>
      artanhSum M u + 2 * u ^ (2 * M + 1) / ((2 * M + 1 : ℝ) * (1 - z ^ 2)) -
        Real.log ((1 + u) / (1 - u))
    have h1mz2 : 0 < 1 - z ^ 2 := by nlinarith
    have hgd : ∀ u ∈ Set.Icc (0 : ℝ) z,
        HasDerivAt g (2 * u ^ (2 * M) / (1 - z ^ 2) - 2 * u ^ (2 * M) / (1 - u ^ 2)) u :=
      fun u hu => by
        have hu1 : u ≠ 1 := by linarith [hu.2]
        have hum1 : u ≠ -1 := by linarith [hu.1]
        have hrem : HasDerivAt (fun t => 2 * t ^ (2 * M + 1) / ((2 * M + 1 : ℝ) * (1 - z ^ 2)))
            (2 * u ^ (2 * M) / (1 - z ^ 2)) u := by
          have h1 : HasDerivAt (fun t : ℝ => t ^ (2 * M + 1))
              (((2 * M + 1 : ℕ) : ℝ) * u ^ (2 * M)) u := by
            simpa using hasDerivAt_pow (2 * M + 1) u
          have h2 := (h1.const_mul 2).div_const ((2 * M + 1 : ℝ) * (1 - z ^ 2))
          refine h2.congr_deriv ?_
          have hne : (2 * M + 1 : ℝ) ≠ 0 := by positivity
          push_cast; field_simp [hne, h1mz2.ne']
        refine (((hasDerivAt_artanhSum M u).add hrem).sub (hderiv_log u hu)).congr_deriv ?_
        have hg := hgeom u hu1 hum1
        linarith
    have hmono : MonotoneOn g (Set.Icc 0 z) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
        (fun u hu => (hgd u hu).continuousAt.continuousWithinAt)
        (fun u hu => (hgd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          have hu' := interior_subset hu
          rw [(hgd u hu').deriv]
          have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2]
          have hle : 1 - z ^ 2 ≤ 1 - u ^ 2 := by nlinarith [hu'.1, hu'.2]
          have h0 : 0 ≤ 2 * u ^ (2 * M) := by
            have : 0 ≤ u := hu'.1; positivity
          have := div_le_div_of_nonneg_left h0 h1mz2 hle
          linarith)
    have h0z := hmono ⟨le_rfl, hz0⟩ ⟨hz0, le_rfl⟩ hz0
    have hg0 : g 0 = 0 := by
      dsimp only [g, artanhSum]
      have hzero : ∑ k ∈ Finset.range M, (0 : ℝ) ^ (2 * k + 1) / (2 * ↑k + 1 : ℝ) = 0 :=
        Finset.sum_eq_zero (fun k _ => by simp)
      rw [hzero]; norm_num
    rw [hg0] at h0z
    dsimp only [g] at h0z
    linarith

/-- Certified rational enclosure of `ln 2` via `ln 2 = 2 ln(4/3) + ln(9/8)` (`M = 5`). -/
theorem log_two_bounds :
    (69314718 / 100000000 : ℝ) < Real.log 2 ∧ Real.log 2 < (69314719 / 100000000 : ℝ) := by
  have h1 := log_artanh_bounds 5 (z := 1 / 7) (by norm_num) (by norm_num)
  have h2 := log_artanh_bounds 5 (z := 1 / 17) (by norm_num) (by norm_num)
  have h43 : (1 + (1 / 7 : ℝ)) / (1 - 1 / 7) = 4 / 3 := by norm_num
  have h98 : (1 + (1 / 17 : ℝ)) / (1 - 1 / 17) = 9 / 8 := by norm_num
  rw [h43] at h1; rw [h98] at h2
  have hlog2 : Real.log 2 = 2 * Real.log (4 / 3) + Real.log (9 / 8) := by
    have hmul : (4 / 3 : ℝ) ^ 2 * (9 / 8 : ℝ) = 2 := by norm_num
    rw [← hmul, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  unfold artanhSum at h1 h2
  norm_num [Finset.sum_range_succ] at h1 h2
  rw [hlog2]
  constructor <;> linarith

/-- **Theorem 2(b) numerical bound**: `B_EPI(1, 3/8) / ln 2 < 0.497715` bits. -/
theorem BEPI_one_three_eighths_lt_bits :
    BEPI 1 (3 / 8) / Real.log 2 < (497715 / 1000000 : ℝ) := by
  rw [BEPI_one_three_eighths_eq]
  have hlog2 := log_two_bounds
  -- 513/146 = 4 * (513/584) = 4 * (1 - 71/584), or 513/146 = 4 / (584/513)
  -- Use 584/513 = (1 + z)/(1 - z) with z = 71 / 1097!
  have hz := log_artanh_bounds 4 (z := 71 / 1097) (by norm_num) (by norm_num)
  have hratio : (1 + (71 / 1097 : ℝ)) / (1 - 71 / 1097) = 584 / 513 := by norm_num
  rw [hratio] at hz
  have h513 : Real.log (513 / 146) = 2 * Real.log 2 - Real.log (584 / 513) := by
    have heq : (513 / 146 : ℝ) = 2 ^ 2 / (584 / 513) := by norm_num
    rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  unfold artanhSum at hz
  norm_num [Finset.sum_range_succ] at hz
  rw [h513, div_lt_iff₀ (by linarith [hlog2.1])]
  linarith

/-- **Theorem 3(d) numerical bound**:
`½ - (9 / (58 ln 2)) * (½ ln(220/183) - 1/36) < 0.485607` bits. -/
theorem transport_P1_closed_lt_bits :
    (CapR 1 - gammaFunc 1 (1 / 6) 1) / Real.log 2 < (485607 / 1000000 : ℝ) := by
  have ⟨_, hgam⟩ := transport_P1_closed_eq
  have hlog2 := log_two_bounds
  -- 220/183 = (1 + z)/(1 - z) with z = 37 / 403
  have hz := log_artanh_bounds 4 (z := 37 / 403) (by norm_num) (by norm_num)
  have hratio : (1 + (37 / 403 : ℝ)) / (1 - 37 / 403) = 220 / 183 := by norm_num
  rw [hratio] at hz
  unfold artanhSum at hz
  norm_num [Finset.sum_range_succ] at hz
  rw [hgam, CapR, show (1 : ℝ) + 1 = 2 by norm_num, div_lt_iff₀ (by linarith [hlog2.1])]
  linarith

/-! ### Proposition 1 (Table I): Rational Witness Admissibility -/

/-- The 6 rational witnesses using Theorem 3 in Table I (`(P, t, σ²)`). -/
noncomputable def table1TransportWitnesses : List (ℝ × ℝ × ℝ) :=
  [ (1 / 100, 24876 / 10000000, 1),
    (1 / 10, 4098 / 100000, 10401 / 10000),
    (1 / 2, 1071 / 10000, 10384 / 10000),
    (1, 171573 / 1000000, 10662 / 10000),
    (3 / 2, 225148 / 1000000, 11597 / 10000),
    (2, 2599 / 10000, 13235 / 10000) ]

/-- The 6 rational witnesses using Theorem 1 in Table I (`(P, t)` with `σ² = 2 + 2t²`). -/
noncomputable def table1EpiWitnesses : List (ℝ × ℝ) :=
  [ (3, 2644 / 10000),
    (5, 1854 / 10000),
    (10, 986 / 10000),
    (50, 1 / 50),
    (100, 1 / 100),
    (1000, 1 / 1000) ]

/-- All 6 Theorem 3 witnesses in Table I satisfy the exact admissibility conditions of Theorem 3. -/
theorem table1_transport_witnesses_adm :
    ∀ w ∈ table1TransportWitnesses, TransportAdm w.1 w.2.1 w.2.2 := by
  intro w hw
  simp only [table1TransportWitnesses, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold TransportAdm; norm_num)

/-- All 6 Theorem 1 witnesses in Table I satisfy `P > 0` and `t ∈ [0, 1]`. -/
theorem table1_epi_witnesses_adm :
    ∀ w ∈ table1EpiWitnesses, 0 < w.1 ∧ 0 ≤ w.2 ∧ w.2 ≤ 1 := by
  intro w hw
  simp only [table1EpiWitnesses, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end InfoTheory.PaperProofs.ComputeAndForwardMacBounds
