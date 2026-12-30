import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Vague
import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.Endpoints
import InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrderSupport.PositiveReference

/-! # The cost of the reference, output bounds, and Lemma 4 (local mass bound) -/

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder

/-! ### Cost at most 2 -/

/-- `F_n(ν_n) = ∫ R_n dν_n ≤ 2` for every measure with `W_n ν_n = v_n`. -/
theorem Fn_reference_le {n : ℕ} (hn : 1 ≤ n) {ν : Measure ℝ} (h : IsInput ν)
    (hv : ∀ s ≤ n, out n ν s = vv n s) : Fn n ν ≤ 2 := by
  have h1 : ∑ s ∈ Finset.range (n + 1), Hent (out n ν s) (vv n s) = 0 :=
    Finset.sum_eq_zero fun s hs => by
      have hs' := mem_range_succ'.1 hs
      rw [hv s hs', Hent_self (vv_pos hs')]
  have h2 : ∫ p, RR n p ∂ν ≤ ∫ p, (binW n p n + binW n p 0) ∂ν := by
    refine integral_mono_ae (h.integrable (continuousOn_RR n hn))
      ((integrable_binW h n n).add (integrable_binW h n 0)) ?_
    filter_upwards [h.ae_mem] with p hp
    refine (RR_le n hn hp.1 hp.2).trans (le_of_eq ?_)
    simp [binW]
  rw [integral_add (integrable_binW h n n) (integrable_binW h n 0)] at h2
  have h3 : ∫ p, binW n p n ∂ν = 1 := by
    have := hv n le_rfl; unfold out at this; rw [this, vv_self]
  have h4 : ∫ p, binW n p 0 ∂ν = 1 := by
    have := hv 0 (Nat.zero_le _); unfold out at this; rw [this, vv_zero]
  unfold Fn; rw [h1]; linarith

theorem F_opt_le_two {n : ℕ} (hn : 1 ≤ n) {π : Measure ℝ}
    (h : IsCapAch n π) : Fn n (nuStar n π) ≤ 2 := by
  obtain ⟨ν, hν, hv, _⟩ := reference_measure hn
  rw [Fn_nuStar hn h]
  exact (Fn_ge hn hν).trans (Fn_reference_le hn hν hv)

lemma Fn_refl {n : ℕ} (ν : Measure ℝ) : Fn n (refl ν) = Fn n ν := by
  unfold Fn
  congr 1
  · rw [← Finset.sum_range_reflect (fun s => Hent (out n ν s) (vv n s))]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := mem_range_succ'.1 hs
    rw [out_refl n ν hs', show n + 1 - 1 - s = n - s by omega, vv_symm hs']
  · rw [integral_refl]; simp only [RR_symm]

/-! ### Output bounds from the cost -/

lemma sum_out_le {n : ℕ} {ν : Measure ℝ} (h : IsInput ν) (hF : Fn n ν ≤ 2) {U : Finset ℕ}
    (hU : U ⊆ Finset.range (n + 1)) :
    ∑ s ∈ U, out n ν s ≤ 2 + 2 * ∑ s ∈ U, vv n s := by
  have hle : ∀ s ∈ Finset.range (n + 1), 0 ≤ Hent (out n ν s) (vv n s) := fun s hs =>
    Hent_nonneg (out_nonneg h n s) (vv_pos (mem_range_succ'.1 hs))
  have h1 : ∑ s ∈ U, Hent (out n ν s) (vv n s) ≤ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hU fun s hs _ => hle s hs).trans ?_
    have h2 : 0 ≤ ∫ p, RR n p ∂ν :=
      integral_nonneg_of_ae (h.ae_mem.mono fun p hp => RR_nonneg n hp.1 hp.2)
    unfold Fn at hF; linarith
  have he := Real.exp_one_lt_d9
  calc ∑ s ∈ U, out n ν s ≤ ∑ s ∈ U, (Hent (out n ν s) (vv n s) + 2 * vv n s) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hp := vv_pos (mem_range_succ'.1 (hU hs))
        have := le_Hent_add (out_nonneg h n s) hp
        nlinarith
    _ = ∑ s ∈ U, Hent (out n ν s) (vv n s) + 2 * ∑ s ∈ U, vv n s := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by linarith

/-- Uniform bound on the outputs of a measure of cost at most `2`. -/
lemma out_le {n : ℕ} {ν : Measure ℝ} (h : IsInput ν) (hF : Fn n ν ≤ 2) {s : ℕ} (hs : s ≤ n) :
    out n ν s ≤ 42 := by
  have := sum_out_le h hF (U := {s}) (by simpa [Nat.lt_succ_iff] using hs)
  rw [Finset.sum_singleton, Finset.sum_singleton] at this
  linarith [vv_le_twenty hs]

/-- `C_1`-bound of Lemma 3: `a_{n,s} ≤ 42`. -/
theorem aa_le {n : ℕ} (hn : 1 ≤ n) {π : Measure ℝ}
    (h : IsCapAch n π) {s : ℕ} (hs : s ≤ n) : aa n π s ≤ 42 := by
  rw [aa_eq_out]; exact out_le (nuStar_isInput h.1) (F_opt_le_two hn h) hs

/-! ### Sums of `(s+1)^{-1/2}` -/

lemma inv_sqrt_le_sub (s : ℕ) : 1 / √((s : ℝ) + 1) ≤ 2 * (√((s : ℝ) + 1) - √(s : ℝ)) := by
  have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have a := Real.mul_self_sqrt h0
  have b := Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ s + 1)
  have c : √(s : ℝ) ≤ √((s : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have d : 0 < √((s : ℝ) + 1) := Real.sqrt_pos.2 (by linarith)
  rw [div_le_iff₀ d]
  nlinarith [Real.sqrt_nonneg (s : ℝ)]

lemma sum_inv_sqrt_succ_le (n : ℕ) : ∑ s ∈ Finset.range (n + 1), 1 / √((s : ℝ) + 1) ≤
    2 * √((n : ℝ) + 1) := by
  calc _ ≤ ∑ s ∈ Finset.range (n + 1), 2 * (√((s : ℝ) + 1) - √(s : ℝ)) :=
        Finset.sum_le_sum fun s _ => inv_sqrt_le_sub s
    _ = 2 * ∑ s ∈ Finset.range (n + 1), (√((s + 1 : ℕ) : ℝ) - √(s : ℝ)) := by
        rw [Finset.mul_sum]; push_cast; rfl
    _ = _ := by rw [Finset.sum_range_sub (fun s : ℕ => √(s : ℝ))]; simp

/-- Sum over a window of width `5` in `√s`. -/
lemma sum_window_le (n : ℕ) (j : ℝ) :
    ∑ s ∈ (Finset.range (n + 1)).filter (fun s : ℕ => j - 2 ≤ √(s : ℝ) ∧ √(s : ℝ) ≤ j + 3),
      1 / √((s : ℝ) + 1) ≤ 12 := by
  set φ : ℕ → ℝ := fun s => max (j - 2) (min √(s : ℝ) (j + 4)) with hφ
  have hmono : Monotone φ := by
    intro a b hab
    simp only [hφ]
    gcongr
  have h1 : ∀ s ∈ (Finset.range (n + 1)).filter
      (fun s : ℕ => j - 2 ≤ √(s : ℝ) ∧ √(s : ℝ) ≤ j + 3),
      1 / √((s : ℝ) + 1) ≤ 2 * (φ (s + 1) - φ s) := by
    intro s hs
    obtain ⟨_, h2, h3⟩ := Finset.mem_filter.1 hs
    have h4 : √((s : ℝ) + 1) ≤ √(s : ℝ) + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) s), Real.sqrt_nonneg (s : ℝ)]
    have h5 : √(s : ℝ) ≤ √((s : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have e1 : φ s = √(s : ℝ) := by
      simp only [hφ]; rw [min_eq_left (by linarith), max_eq_right h2]
    have e2 : φ (s + 1) = √((s : ℝ) + 1) := by
      simp only [hφ]; push_cast; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    rw [e1, e2]; exact inv_sqrt_le_sub s
  calc _ ≤ ∑ s ∈ (Finset.range (n + 1)).filter
        (fun s : ℕ => j - 2 ≤ √(s : ℝ) ∧ √(s : ℝ) ≤ j + 3), 2 * (φ (s + 1) - φ s) :=
        Finset.sum_le_sum h1
    _ ≤ ∑ s ∈ Finset.range (n + 1), 2 * (φ (s + 1) - φ s) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => by
          have := hmono (Nat.le_succ s); simp only [Nat.succ_eq_add_one] at this; linarith
    _ = 2 * (φ (n + 1) - φ 0) := by rw [← Finset.mul_sum, Finset.sum_range_sub]
    _ ≤ 12 := by
        have a : φ (n + 1) ≤ j + 4 := max_le (by linarith) (min_le_right _ _)
        have b : j - 2 ≤ φ 0 := le_max_left _ _
        linarith

lemma vv_le_two_sided {n s : ℕ} (hs : s ≤ n) :
    vv n s ≤ 20 * (1 / √((s : ℝ) + 1) + 1 / √(((n - s : ℕ) : ℝ) + 1)) := by
  refine (vv_bounds hs).2.trans ?_
  have a : 0 ≤ 1 / √((s : ℝ) + 1) := by positivity
  have b : 0 ≤ 1 / √(((n - s : ℕ) : ℝ) + 1) := by positivity
  rcases le_total s (n - s) with h | h
  · rw [min_eq_left h, div_eq_mul_one_div]; linarith
  · rw [min_eq_right h, div_eq_mul_one_div]; linarith

lemma ZZ_le (n : ℕ) : ZZ n ≤ 80 * √((n : ℝ) + 1) := by
  unfold ZZ
  calc ∑ s ∈ Finset.range (n + 1), vv n s
      ≤ ∑ s ∈ Finset.range (n + 1),
          20 * (1 / √((s : ℝ) + 1) + 1 / √(((n - s : ℕ) : ℝ) + 1)) :=
        Finset.sum_le_sum fun s hs => vv_le_two_sided (mem_range_succ'.1 hs)
    _ = 20 * (∑ s ∈ Finset.range (n + 1), 1 / √((s : ℝ) + 1) +
          ∑ s ∈ Finset.range (n + 1), 1 / √((s : ℝ) + 1)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        congr 2
        exact Finset.sum_range_reflect (fun s : ℕ => 1 / √((s : ℝ) + 1)) (n + 1)
    _ ≤ _ := by linarith [sum_inv_sqrt_succ_le n]

/-- Total mass of a measure of cost at most `2`. -/
lemma mass_le {n : ℕ} (hn : 1 ≤ n) {ν : Measure ℝ} (h : IsInput ν) (hF : Fn n ν ≤ 2) :
    ν.real univ ≤ 250 * √(n : ℝ) := by
  have h1 := sum_out_le h hF (Finset.Subset.refl _)
  rw [out_sum h] at h1
  have h2 := ZZ_le n
  unfold ZZ at h2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hn1
  have h4 : √((n : ℝ) + 1) ≤ 3 / 2 * √(n : ℝ) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  linarith

/-! ### Concentration of the binomial law -/

lemma binW_variance (n : ℕ) (p : ℝ) :
    ∑ s ∈ Finset.range (n + 1), binW n p s * ((s : ℝ) - n * p) ^ 2 = n * p * (1 - p) := by
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.variance ℝ n)
  rw [Polynomial.eval_finsetSum] at h
  simp only [bernsteinPolynomial, nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_one] at h
  rw [← h]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold binW; ring

/-- The window `U_j`. -/
noncomputable def Uj (n j : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter (fun s : ℕ => (j : ℝ) - 2 ≤ √(s : ℝ) ∧ √(s : ℝ) ≤ j + 3)

/-- Chebyshev in the variable `√s`: `P(S ∈ U_j) ≥ 3/4` if `np ∈ J_j`. -/
lemma window_prob {n j : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hx : (n : ℝ) * p ∈ JJ j) :
    3 / 4 ≤ ∑ s ∈ Uj n j, binW n p s := by
  obtain ⟨hx0, hj1, hj2⟩ := hx
  set x := (n : ℝ) * p with hxd
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1))
    (fun s : ℕ => (j : ℝ) - 2 ≤ √(s : ℝ) ∧ √(s : ℝ) ≤ j + 3) (fun s => binW n p s)
  rw [binW_sum] at hsplit
  have hbad : ∑ s ∈ (Finset.range (n + 1)).filter
      (fun s : ℕ => ¬((j : ℝ) - 2 ≤ √(s : ℝ) ∧ √(s : ℝ) ≤ j + 3)), binW n p s ≤ 1 / 4 := by
    rcases hx0.eq_or_lt with hz | hxpos
    · -- `np = 0`: all mass at `s = 0`
      have : ∀ s ∈ (Finset.range (n + 1)).filter
          (fun s : ℕ => ¬((j : ℝ) - 2 ≤ √(s : ℝ) ∧ √(s : ℝ) ≤ j + 3)), binW n p s = 0 := by
        intro s hs
        obtain ⟨hs1, hs2⟩ := Finset.mem_filter.1 hs
        have hs1 := mem_range_succ'.1 hs1
        rcases Nat.eq_zero_or_pos s with rfl | hs0
        · exfalso; apply hs2
          rw [← hz, Real.sqrt_zero] at hj1
          simp only [CharP.cast_eq_zero, Real.sqrt_zero]
          constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]
        · have hn0 : (n : ℝ) ≠ 0 := by
            have : 0 < n := by omega
            positivity
          have hp : p = 0 := by
            rcases mul_eq_zero.1 hz.symm with h | h
            · exact absurd h hn0
            · exact h
          rw [hp]; simp [binW, hs0.ne']
      rw [Finset.sum_eq_zero this]; norm_num
    · have hv := binW_variance n p
      have h2 : ∀ s ∈ (Finset.range (n + 1)).filter
          (fun s : ℕ => ¬((j : ℝ) - 2 ≤ √(s : ℝ) ∧ √(s : ℝ) ≤ j + 3)),
          4 * x * binW n p s ≤ binW n p s * ((s : ℝ) - x) ^ 2 := by
        intro s hs
        obtain ⟨_, hs2⟩ := Finset.mem_filter.1 hs
        have hb := binW_nonneg (n := n) h0 h1 s
        have a := Real.mul_self_sqrt hx0
        have b := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) s)
        have hsx := Real.sqrt_nonneg x
        have hss := Real.sqrt_nonneg (s : ℝ)
        have h3 : 4 ≤ (√(s : ℝ) - √x) ^ 2 := by
          by_cases h4 : (j : ℝ) - 2 ≤ √(s : ℝ)
          · have h5 : (j : ℝ) + 3 < √(s : ℝ) := not_le.1 fun h => hs2 ⟨h4, h⟩
            nlinarith
          · rw [not_le] at h4; nlinarith
        have h6 : ((s : ℝ) - x) ^ 2 = (√(s : ℝ) - √x) ^ 2 * (√(s : ℝ) + √x) ^ 2 := by
          rw [← mul_pow]; congr 1; nlinarith
        have h7 : x ≤ (√(s : ℝ) + √x) ^ 2 := by nlinarith [mul_nonneg hss hsx]
        have h8 : 4 * x ≤ ((s : ℝ) - x) ^ 2 := by
          rw [h6]; exact mul_le_mul h3 h7 hx0 (by positivity)
        nlinarith
      have h3 := Finset.sum_le_sum h2
      rw [← Finset.mul_sum] at h3
      have h4 : ∑ s ∈ (Finset.range (n + 1)).filter
          (fun s : ℕ => ¬((j : ℝ) - 2 ≤ √(s : ℝ) ∧ √(s : ℝ) ≤ j + 3)),
          binW n p s * ((s : ℝ) - x) ^ 2 ≤ x := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun s _ _ => mul_nonneg (binW_nonneg h0 h1 s) (sq_nonneg _)).trans ?_
        rw [hv, ← hxd]; nlinarith
      have h5 := h3.trans h4
      have h6 : ∀ T : ℝ, 4 * x * T ≤ x → 4 * T ≤ 1 := fun T hT =>
        le_of_mul_le_mul_left (by linarith : x * (4 * T) ≤ x * 1) hxpos
      have h7 := h6 _ h5
      linarith
  unfold Uj
  linarith

/-- On `U_j`, with `J_j` meeting `[0,3n/4]`, `s + 1 ≤ 1008 (n - s + 1)`. -/
lemma window_far {n j s : ℕ} {x : ℝ} (hx : x ∈ JJ j) (hxn : x ≤ 3 * n / 4) (hs : s ∈ Uj n j) :
    s ≤ n ∧ (s : ℝ) + 1 ≤ 1008 * (((n - s : ℕ) : ℝ) + 1) := by
  obtain ⟨hs1, _, hs3⟩ := Finset.mem_filter.1 hs
  have hs1 := mem_range_succ'.1 hs1
  refine ⟨hs1, ?_⟩
  obtain ⟨hx0, hj1, _⟩ := hx
  have hs4 : (s : ℝ) ≤ n := by exact_mod_cast hs1
  rw [Nat.cast_sub hs1]
  have a := Real.mul_self_sqrt hx0
  have b := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) s)
  have h1 : √(s : ℝ) ≤ √x + 3 := by linarith
  have h2 : (s : ℝ) ≤ (√x + 3) ^ 2 := by nlinarith [Real.sqrt_nonneg (s : ℝ), Real.sqrt_nonneg x]
  have h3 : 6 * √x ≤ x / 6 + 54 := by nlinarith [sq_nonneg (√x - 18)]
  have h4 : (s : ℝ) ≤ 7 * n / 8 + 63 := by nlinarith
  linarith

lemma sum_vv_window {n j : ℕ} {x : ℝ} (hx : x ∈ JJ j) (hxn : x ≤ 3 * n / 4) :
    ∑ s ∈ Uj n j, vv n s ≤ 7920 := by
  have h1 : ∀ s ∈ Uj n j, vv n s ≤ 660 * (1 / √((s : ℝ) + 1)) := by
    intro s hs
    obtain ⟨hsn, hf⟩ := window_far hx hxn hs
    have h2 := vv_le_two_sided hsn
    have hp : 0 < √((s : ℝ) + 1) := by positivity
    have hq : 0 < √(((n - s : ℕ) : ℝ) + 1) := by positivity
    have h3 : √((s : ℝ) + 1) ≤ 32 * √(((n - s : ℕ) : ℝ) + 1) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      have : (0 : ℝ) ≤ ((n - s : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have h4 : 1 / √(((n - s : ℕ) : ℝ) + 1) ≤ 32 * (1 / √((s : ℝ) + 1)) := by
      rw [mul_one_div, div_le_div_iff₀ hq hp]; linarith
    linarith
  calc ∑ s ∈ Uj n j, vv n s ≤ ∑ s ∈ Uj n j, 660 * (1 / √((s : ℝ) + 1)) := Finset.sum_le_sum h1
    _ = 660 * ∑ s ∈ Uj n j, 1 / √((s : ℝ) + 1) := by rw [Finset.mul_sum]
    _ ≤ 660 * 12 := by
        have := sum_window_le n (j : ℝ)
        unfold Uj; linarith
    _ = 7920 := by norm_num

/-! ### Lemma 4 -/

lemma measurable_scale (n : ℕ) : Measurable fun p : ℝ => (n : ℝ) * p := by fun_prop

lemma imR_eq (n : ℕ) (ν : Measure ℝ) : imR n ν = imL n (refl ν) := by
  unfold imR imL refl
  rw [Measure.map_map (measurable_scale n) measurable_one_sub]; rfl

/-- **Lemma 4**, first bound, left endpoint. -/
lemma mass_JJ_left {n : ℕ} {ν : Measure ℝ} (h : IsInput ν) (hF : Fn n ν ≤ 2) (j : ℕ) :
    imL n ν (JJ j ∩ Iic (3 * (n : ℝ) / 4)) ≤ ENNReal.ofReal 22000 := by
  have := h.finite
  have hm : MeasurableSet (JJ j ∩ Iic (3 * (n : ℝ) / 4)) :=
    (measurableSet_JJ j).inter measurableSet_Iic
  unfold imL
  rw [Measure.map_apply (measurable_scale n) hm]
  set A := (fun p : ℝ => (n : ℝ) * p) ⁻¹' (JJ j ∩ Iic (3 * (n : ℝ) / 4)) with hA
  have hAm : MeasurableSet A := measurable_scale n hm
  rcases eq_empty_or_nonempty A with he | ⟨p₀, hp₀⟩
  · rw [he]; simp
  have hvsum := sum_vv_window hp₀.1 hp₀.2
  have hsub : Uj n j ⊆ Finset.range (n + 1) := Finset.filter_subset _ _
  have h1 := sum_out_le h hF hsub
  have hint : Integrable (fun p => ∑ s ∈ Uj n j, binW n p s) ν :=
    integrable_finsetSum _ fun s _ => integrable_binW h n s
  have h2 : ∑ s ∈ Uj n j, out n ν s = ∫ p, ∑ s ∈ Uj n j, binW n p s ∂ν := by
    unfold out; rw [integral_finsetSum _ fun s _ => integrable_binW h n s]
  have h3 : 3 / 4 * ν.real A ≤ ∫ p, ∑ s ∈ Uj n j, binW n p s ∂ν := by
    calc 3 / 4 * ν.real A = ∫ p, A.indicator (fun _ => (3 / 4 : ℝ)) p ∂ν := by
          rw [integral_indicator_const _ hAm, smul_eq_mul, mul_comm]
      _ ≤ _ := by
          refine integral_mono_ae ((integrable_const _).indicator hAm) hint ?_
          filter_upwards [h.ae_mem] with p hp
          by_cases hpA : p ∈ A
          · rw [indicator_of_mem hpA]; exact window_prob hp.1 hp.2 hpA.1
          · rw [indicator_of_notMem hpA]
            exact Finset.sum_nonneg fun s _ => binW_nonneg hp.1 hp.2 s
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  rw [← h2] at h3
  linarith

/-- `D_0`: weighted mass bound of the endpoint images. -/
noncomputable def D0 : ℝ≥0∞ := Dw * ENNReal.ofReal 22000 + ENNReal.ofReal 1000

lemma D0_ne_top : D0 ≠ ⊤ :=
  ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top Dw_ne_top ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩

lemma imL_neg {n : ℕ} {ν : Measure ℝ} (h : IsInput ν) : imL n ν (Iio 0) = 0 := by
  unfold imL
  rw [Measure.map_apply (measurable_scale n) measurableSet_Iio]
  refine measure_mono_null ?_ h.supp
  intro p hp hp2
  have : (n : ℝ) * p < 0 := hp
  nlinarith [hp2.1, Nat.cast_nonneg (α := ℝ) n]

lemma imL_far {n : ℕ} {ν : Measure ℝ} (h : IsInput ν) : imL n ν (Ioi (n : ℝ)) = 0 := by
  unfold imL
  rw [Measure.map_apply (measurable_scale n) measurableSet_Ioi]
  refine measure_mono_null ?_ h.supp
  intro p hp hp2
  have : (n : ℝ) < n * p := hp
  nlinarith [hp2.2, Nat.cast_nonneg (α := ℝ) n]

lemma imL_univ (n : ℕ) (ν : Measure ℝ) : imL n ν univ = ν univ := by
  unfold imL; rw [Measure.map_apply (measurable_scale n) MeasurableSet.univ]; rfl

/-- Weighted mass bound of the left endpoint image. -/
theorem WB_imL {n : ℕ} (hn : 1 ≤ n) {ν : Measure ℝ} (h : IsInput ν) (hF : Fn n ν ≤ 2) :
    WB D0 (imL n ν) := by
  have := h.finite
  refine ⟨imL_neg h, ?_⟩
  set μ := imL n ν
  set S := Iic (3 * (n : ℝ) / 4)
  have hS : MeasurableSet S := measurableSet_Iic
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← lintegral_add_compl _ hS]
  refine add_le_add ?_ ?_
  · have h1 : ∀ j, (μ.restrict S) (JJ j) ≤ ENNReal.ofReal 22000 := fun j => by
      rw [Measure.restrict_apply (measurableSet_JJ j)]; exact mass_JJ_left h hF j
    exact (WB_of_JJ (le_antisymm ((Measure.restrict_apply_le _ _).trans (imL_neg h).le) zero_le)
      h1).2
  · have h2 : ∫⁻ x in Sᶜ, ENNReal.ofReal (Real.exp (-(x / 32))) ∂μ ≤
        ENNReal.ofReal (Real.exp (-(3 * (n : ℝ) / 128))) * μ Sᶜ := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' hS.compl fun x hx => ENNReal.ofReal_le_ofReal ?_
      have hx' : 3 * (n : ℝ) / 4 < x := not_le.1 hx
      rw [Real.exp_le_exp]; linarith
    refine h2.trans ?_
    have h3 : μ Sᶜ ≤ ENNReal.ofReal (250 * √(n : ℝ)) := by
      refine (measure_mono (subset_univ _)).trans ?_
      rw [imL_univ, ← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (mass_le hn h hF)
    refine (mul_le_mul_right h3 _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have h4 := Real.add_one_le_exp (3 * (n : ℝ) / 128)
    have h5 := Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ n)
    have h6 : 250 * √(n : ℝ) ≤ 1000 * Real.exp (3 * (n : ℝ) / 128) := by
      nlinarith [sq_nonneg (√(n : ℝ) - 16 / 3)]
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith

/-- **Lemma 4**: an absolute constant bounds `μ(J_j ∩ [0,3n/4])` and `μ([0,x])/(1+√x)` for both
endpoint images of every `ν` with `F_n(ν) ≤ 2`. -/
theorem local_mass_bound : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ n : ℕ, 1 ≤ n → ∀ ν : Measure ℝ, IsInput ν →
    Fn n ν ≤ 2 → ∀ μ : Measure ℝ, (μ = imL n ν ∨ μ = imR n ν) →
      (∀ j : ℕ, μ (JJ j ∩ Icc 0 (3 * (n : ℝ) / 4)) ≤ ENNReal.ofReal C₀) ∧
      (∀ x : ℝ, 0 ≤ x → μ (Icc 0 x) ≤ ENNReal.ofReal (C₀ * (1 + √x))) := by
  refine ⟨22000, by norm_num, fun n hn ν hν hF μ hμ => ?_⟩
  -- reduce to the left endpoint
  have key : ∀ ν : Measure ℝ, IsInput ν → Fn n ν ≤ 2 →
      (∀ j : ℕ, imL n ν (JJ j ∩ Icc 0 (3 * (n : ℝ) / 4)) ≤ ENNReal.ofReal 22000) ∧
      (∀ x : ℝ, 0 ≤ x → imL n ν (Icc 0 x) ≤ ENNReal.ofReal (22000 * (1 + √x))) := by
    intro ν hν hF
    have := hν.finite
    have h1 : ∀ j : ℕ, imL n ν (JJ j ∩ Icc 0 (3 * (n : ℝ) / 4)) ≤ ENNReal.ofReal 22000 := fun j =>
      (measure_mono (inter_subset_inter_right _ Icc_subset_Iic_self)).trans (mass_JJ_left hν hF j)
    refine ⟨h1, fun x hx => ?_⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rcases le_or_gt x (3 * (n : ℝ) / 4) with h | h
    · have hsub : Icc 0 x ⊆ ⋃ j ∈ Finset.range (⌊√x⌋₊ + 1), JJ j ∩ Icc 0 (3 * (n : ℝ) / 4) := by
        intro y hy
        have hy' := mem_JJ_floor hy.1
        refine mem_iUnion₂.2 ⟨⌊√y⌋₊, ?_, hy', hy.1, hy.2.trans h⟩
        rw [Finset.mem_range, Nat.lt_succ_iff]
        exact Nat.floor_le_floor (Real.sqrt_le_sqrt hy.2)
      calc imL n ν (Icc 0 x) ≤ ∑ j ∈ Finset.range (⌊√x⌋₊ + 1),
              imL n ν (JJ j ∩ Icc 0 (3 * (n : ℝ) / 4)) :=
            (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
        _ ≤ ∑ j ∈ Finset.range (⌊√x⌋₊ + 1), ENNReal.ofReal 22000 :=
            Finset.sum_le_sum fun j _ => h1 j
        _ = ENNReal.ofReal (22000 * ((⌊√x⌋₊ : ℝ) + 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm,
              ENNReal.ofReal_mul (by norm_num)]
            congr 1
            rw [show ((⌊√x⌋₊ : ℝ) + 1) = ((⌊√x⌋₊ + 1 : ℕ) : ℝ) by push_cast; ring,
              ENNReal.ofReal_natCast]
        _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            have := Nat.floor_le (Real.sqrt_nonneg x)
            linarith
    · refine (measure_mono (subset_univ _)).trans ?_
      rw [imL_univ, ← ofReal_measureReal]
      apply ENNReal.ofReal_le_ofReal
      have h2 : √(n : ℝ) ≤ 2 * √x := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hx]; linarith
      linarith [mass_le hn hν hF, Real.sqrt_nonneg x]
  rcases hμ with rfl | rfl
  · exact key ν hν hF
  · rw [imR_eq]; exact key _ (isInput_refl hν) (by rw [Fn_refl]; exact hF)

/-- For fixed `j` the bound of Lemma 4 holds on the whole set `J_j` for large `n`. -/
lemma eventually_JJ_le {ν : ℕ → Measure ℝ}
    (h : ∀ᶠ n in atTop, IsInput (ν n) ∧ Fn n (ν n) ≤ 2) (j : ℕ) :
    ∀ᶠ n in atTop, imL n (ν n) (JJ j) ≤ ENNReal.ofReal 22000 := by
  filter_upwards [h, eventually_ge_atTop ⌈4 / 3 * ((j : ℝ) + 1) ^ 2⌉₊] with n hn hnj
  have h1 : 4 / 3 * ((j : ℝ) + 1) ^ 2 ≤ n := Nat.ceil_le.1 hnj
  have h2 : JJ j ⊆ JJ j ∩ Iic (3 * (n : ℝ) / 4) := by
    intro x hx
    refine ⟨hx, ?_⟩
    obtain ⟨h0, _, h3⟩ := hx
    have h4 : x ≤ ((j : ℝ) + 1) ^ 2 := by
      rw [← Real.sq_sqrt h0]; gcongr
    change x ≤ _
    linarith
  exact (measure_mono h2).trans (mass_JJ_left hn.1 hn.2 j)

end InfoTheory.PaperProofs.BinomialChannelCapacitySecondOrder
