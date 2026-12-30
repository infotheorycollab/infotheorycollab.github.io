import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SimLower

/-!
# Gaussian limits of rare Bernoulli counts
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology MeasureTheory Complex WithLp

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]

lemma exp_rem_bound {x : ℝ} (hx : |x| ≤ 1) : ‖cexp (x * I) - 1 - x * I + (x ^ 2 / 2 : ℝ)‖ ≤ |x| ^ 3 := by
  have h1 := Complex.exp_bound (x := x * I) (by simpa using hx) (n := 3) (by norm_num)
  have h2 : ∑ m ∈ Finset.range 3, ((x : ℂ) * I) ^ m / (m.factorial : ℂ) =
      1 + x * I - (x ^ 2 / 2 : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial, mul_pow]; ring
  rw [h2] at h1
  have h3 : cexp (x * I) - 1 - x * I + (x ^ 2 / 2 : ℝ) =
      cexp (x * I) - (1 + x * I - (x ^ 2 / 2 : ℝ)) := by ring
  rw [h3]
  refine h1.trans ?_
  simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have : (0:ℝ) ≤ |x| ^ 3 := by positivity
  norm_num [Nat.factorial]
  nlinarith

/-- **Gaussian limit for triangular arrays with uniformly small increments.** -/
theorem tendsto_pushM_small {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {q : ℕ → α → ℝ}
    (h0 : ∀ j a, 0 ≤ q j a) (h1 : ∀ j, ∑ a, q j a = 1) {c : ℕ → α → EuclideanSpace ℝ κ} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hcδ : ∀ j a i, |(c j a).ofLp i| ≤ δ j) {m : κ → ℝ}
    (hm : ∀ i, Tendsto (fun j => (N j : ℝ) * ∑ a, q j a * (c j a).ofLp i) atTop (𝓝 (m i)))
    {S : Matrix κ κ ℝ} (hS : S.PosSemidef)
    (hc2 : ∀ i i', Tendsto (fun j => (N j : ℝ) * ∑ a, q j a * ((c j a).ofLp i * (c j a).ofLp i')) atTop (𝓝 (S i i'))) :
    Tendsto (fun j => pushP (h0 j) (h1 j) (N j) fun y => ∑ r, c j (y r)) atTop (𝓝 (gNP m S)) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  simp only [coe_pushP, coe_gNP]
  rw [charFun_gN hS]
  let u : ℕ → α → ℝ := fun j a => ∑ i, (c j a).ofLp i * t.ofLp i
  have hin : ∀ j a, inner ℝ (c j a) t = u j a := fun j a => by
    rw [inner_eq_dot]; simp [u, dotProduct]
  let τ : ℝ := ∑ i, |t.ofLp i|
  have hub : ∀ j a, |u j a| ≤ δ j * τ := by
    intro j a
    simp only [u, τ, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hcδ j a i) (abs_nonneg _)
  have hδτ : Tendsto (fun j => δ j * τ) atTop (𝓝 0) := by simpa using hδ.mul_const τ
  have hmu : Tendsto (fun j => (N j : ℝ) * ∑ a, q j a * u j a) atTop (𝓝 (∑ i, m i * t.ofLp i)) := by
    have := tendsto_finsetSum Finset.univ fun i _ => (hm i).mul_const (t.ofLp i)
    refine this.congr fun j => ?_
    simp only [u, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
  have hvar : Tendsto (fun j => (N j : ℝ) * ∑ a, q j a * u j a ^ 2) atTop (𝓝 (t.ofLp ⬝ᵥ S *ᵥ t.ofLp)) := by
    have : Tendsto (fun j => ∑ i, ∑ i', (N j : ℝ) * (∑ a, q j a * ((c j a).ofLp i * (c j a).ofLp i')) *
        (t.ofLp i * t.ofLp i')) atTop (𝓝 (∑ i, ∑ i', S i i' * (t.ofLp i * t.ofLp i'))) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun i' _ => (hc2 i i').mul_const (t.ofLp i * t.ofLp i')
    have e : ∑ i, ∑ i', S i i' * (t.ofLp i * t.ofLp i') = t.ofLp ⬝ᵥ S *ᵥ t.ofLp := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
    rw [e] at this
    refine this.congr fun j => ?_
    have h2 : ∀ a, q j a * u j a ^ 2 = ∑ i, ∑ i', q j a * ((c j a).ofLp i * (c j a).ofLp i') * (t.ofLp i * t.ofLp i') := by
      intro a
      simp only [u]
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i' _ => by ring
    simp only [h2]
    have h3 : ∑ a, ∑ i, ∑ i', q j a * ((c j a).ofLp i * (c j a).ofLp i') * (t.ofLp i * t.ofLp i') =
        ∑ i, ∑ i', ∑ a, q j a * ((c j a).ofLp i * (c j a).ofLp i') * (t.ofLp i * t.ofLp i') := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [h3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [← Finset.sum_mul]; ring
  -- third-order remainder
  have hrem : Tendsto (fun j => (N j : ℂ) * ∑ a, (q j a : ℂ) * (cexp (u j a * I) - 1 - u j a * I + (u j a ^ 2 / 2 : ℝ)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb := hvar.mul hδτ
    rw [mul_zero] at hb
    refine squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _) ?_ hb
    filter_upwards [hδτ.eventually_le_const one_pos] with j hj
    rw [norm_mul, Complex.norm_natCast, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 j a), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((exp_rem_bound ((hub j a).trans hj)).trans ?_) (h0 j a)
    calc |u j a| ^ 3 = u j a ^ 2 * |u j a| := by rw [← sq_abs (u j a)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hub j a) (sq_nonneg _)
  have hmC : Tendsto (fun j => (((N j : ℝ) * ∑ a, q j a * u j a : ℝ) : ℂ) * I) atTop
      (𝓝 ((∑ i, m i * t.ofLp i : ℝ) * I)) :=
    ((Complex.continuous_ofReal.tendsto _).comp hmu).mul_const I
  have hvC : Tendsto (fun j => (((N j : ℝ) * ∑ a, q j a * u j a ^ 2 : ℝ) : ℂ) / 2) atTop
      (𝓝 (((t.ofLp ⬝ᵥ S *ᵥ t.ofLp : ℝ) : ℂ) / 2)) :=
    ((Complex.continuous_ofReal.tendsto _).comp hvar).div_const 2
  have hsum := (hmC.sub hvC).add hrem
  have hexp := tendsto_one_add_pow_exp' hN
    (g := fun j => ∑ a, (q j a : ℂ) * cexp (u j a * I) - 1) (hsum.congr fun j => by
      have h1C : ∑ a, (q j a : ℂ) = 1 := by exact_mod_cast h1 j
      have : ∑ a, (q j a : ℂ) * cexp (u j a * I) - 1 =
          ∑ a, (q j a : ℂ) * (cexp (u j a * I) - 1) := by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_one, h1C]
      rw [this]
      push_cast
      have e1 : ∑ a, (q j a : ℂ) * (cexp (u j a * I) - 1 - u j a * I + (u j a : ℂ) ^ 2 / 2) =
          ∑ a, (q j a : ℂ) * (cexp (u j a * I) - 1) - (∑ a, (q j a : ℂ) * u j a) * I +
            (∑ a, (q j a : ℂ) * (u j a : ℂ) ^ 2) / 2 := by
        rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [e1]; ring)
  convert hexp using 1
  · funext j
    rw [charFun_pushM (h0 j)]
    simp only [hin]
    congr 1; ring
  · congr 2
    rw [dotProduct_comm]; simp [dotProduct]

/-! ### Bernoulli log-likelihood ratios -/

lemma log_quad {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.log (1 + x) - x + x ^ 2 / 2| ≤ 2 * |x| ^ 3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h
  have h1 : |Real.log (1 + x) - x + x ^ 2 / 2| ≤ |x| ^ 3 / (1 - |x|) := by
    refine le_trans (le_of_eq ?_) h
    congr 1; push_cast; ring
  refine h1.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have : 0 ≤ |x| ^ 3 := by positivity
  nlinarith

lemma log_lin {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h
  have h1 : |Real.log (1 + x) - x| ≤ |x| ^ 2 / (1 - |x|) := by
    refine le_trans (le_of_eq ?_) h
    congr 1; push_cast; ring
  refine h1.trans ?_
  rw [div_le_iff₀ (by linarith), sq_abs]
  nlinarith [sq_nonneg x]

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Log-likelihood increments of Bernoulli(`q`) against Bernoulli(`b`). -/
noncomputable def llr (b : ℝ) (q : J → ℝ) (a : Bool) : EuclideanSpace ℝ J :=
  toLp 2 fun l => Real.log (bw (q l) a / bw b a)

section Limits
variable {N : ℕ → ℕ} {b : ℕ → ℝ} {q : ℕ → J → ℝ} {h : J → ℝ}

/-- Basic scaling limits of the likelihood increments. -/
lemma llr_limits (hN : Tendsto N atTop atTop) (hb0 : ∀ j, 0 < b j) (hb1 : ∀ j, b j < 1)
    (hb : Tendsto b atTop (𝓝 0)) (hNb : Tendsto (fun j => (N j : ℝ) * b j) atTop atTop)
    (hq : ∀ l, Tendsto (fun j => (N j : ℝ) * (q j l - b j) / Real.sqrt (N j * b j)) atTop (𝓝 (h l))) (l : J) :
    Tendsto (fun j => Real.sqrt (N j * b j) * (llr (b j) (q j) true).ofLp l) atTop (𝓝 (h l)) ∧
    Tendsto (fun j => Real.sqrt (N j) * (llr (b j) (q j) false).ofLp l) atTop (𝓝 0) ∧
    Tendsto (fun j => (N j : ℝ) * ∑ a, bw (b j) a * (llr (b j) (q j) a).ofLp l) atTop (𝓝 (-(h l ^ 2 / 2))) := by
  let σ : ℕ → ℝ := fun j => Real.sqrt (N j * b j)
  let g : ℕ → ℝ := fun j => (N j : ℝ) * (q j l - b j) / σ j
  let x : ℕ → ℝ := fun j => g j / σ j
  let y : ℕ → ℝ := fun j => x j * b j / (1 - b j)
  have hσ : Tendsto σ atTop atTop := Real.tendsto_sqrt_atTop.comp hNb
  have hg : Tendsto g atTop (𝓝 (h l)) := hq l
  have hσi : Tendsto (fun j => (σ j)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hσ
  have hx : Tendsto x atTop (𝓝 0) := by simpa [x, div_eq_mul_inv] using hg.mul hσi
  have h1b : Tendsto (fun j => (1 - b j)⁻¹) atTop (𝓝 1) := by
    have := (hb.const_sub 1).inv₀ (by simp); simpa using this
  have hy : Tendsto y atTop (𝓝 0) := by
    have := (hx.mul hb).mul h1b
    simpa [y, div_eq_mul_inv] using this
  have hNpos : ∀ᶠ j in atTop, 0 < σ j ∧ (0:ℝ) < N j := by
    filter_upwards [hσ.eventually_gt_atTop 0, hN.eventually_gt_atTop 0] with j h1 h2
    exact ⟨h1, by exact_mod_cast h2⟩
  have hsq : ∀ j, σ j ^ 2 = N j * b j := fun j => Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (hb0 j).le)
  -- closed forms of the increments
  have htrue : ∀ᶠ j in atTop, (llr (b j) (q j) true).ofLp l = Real.log (1 + x j) := by
    filter_upwards [hNpos] with j ⟨h1, h2⟩
    simp only [llr, bw, if_true]
    congr 1
    have h3 : x j = (q j l - b j) / b j := by
      simp only [x, g]
      rw [div_div, ← sq, hsq, mul_div_mul_left _ _ h2.ne']
    rw [h3]; have := (hb0 j).ne'; field_simp; ring
  have hfalse : ∀ᶠ j in atTop, (llr (b j) (q j) false).ofLp l = Real.log (1 + -y j) := by
    filter_upwards [hNpos] with j ⟨h1, h2⟩
    simp only [llr, bw, Bool.false_eq_true, if_false]
    congr 1
    have h3 : x j = (q j l - b j) / b j := by
      simp only [x, g]
      rw [div_div, ← sq, hsq, mul_div_mul_left _ _ h2.ne']
    have h4 : y j = (q j l - b j) / (1 - b j) := by
      simp only [y]; rw [h3, div_mul_cancel₀ _ (hb0 j).ne']
    rw [h4]; have : 1 - b j ≠ 0 := by linarith [hb1 j]
    field_simp; ring
  have hxs : ∀ᶠ j in atTop, |x j| ≤ 1 / 2 := by
    have := hx.abs; rw [abs_zero] at this; exact this.eventually_le_const (by norm_num)
  have hys : ∀ᶠ j in atTop, |y j| ≤ 1 / 2 := by
    have := hy.abs; rw [abs_zero] at this; exact this.eventually_le_const (by norm_num)
  have hσx : ∀ᶠ j in atTop, σ j * x j = g j := by
    filter_upwards [hNpos] with j ⟨h1, _⟩; exact mul_div_cancel₀ _ h1.ne'
  have hNy : Tendsto (fun j => (N j : ℝ) * y j ^ 2) atTop (𝓝 0) := by
    have h1 := ((hg.pow 2).mul hb).mul (h1b.pow 2)
    rw [mul_zero, zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hσx] with j h2
    rw [← h2]
    have h3 : 1 - b j ≠ 0 := by linarith [hb1 j]
    simp only [y]
    rw [mul_pow, hsq]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Tendsto (fun j => σ j * (Real.log (1 + x j) - x j)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun j => 2 * |g j| * |x j|) atTop (𝓝 0) := by
        have := (hg.abs.const_mul 2).mul hx.abs; simpa using this
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [hxs, hσx, hNpos] with j h3 h4 h5
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos h5.1, ← h4, abs_mul, abs_of_pos h5.1]
      have := mul_le_mul_of_nonneg_left (log_lin h3) h5.1.le
      rw [← sq_abs (x j)] at this; linarith
    have h2 := h1.add hg
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [htrue, hσx] with j h3 h4
    show _ = σ j * _
    rw [h3, ← h4]; ring
  · have h1 : Tendsto (fun j => 2 * Real.sqrt ((N j : ℝ) * y j ^ 2)) atTop (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto 0).comp hNy).const_mul 2
      simpa using this
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hfalse, hys] with j h2 h3
    rw [h2, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq_eq_abs]
    have h4 := log_lin (x := -y j) (by rwa [abs_neg])
    have h5 : |Real.log (1 + -y j)| ≤ 2 * |y j| := by
      have h6 := abs_sub_abs_le_abs_sub (Real.log (1 + -y j)) (-y j)
      rw [abs_neg] at h6
      have h7 : (2:ℝ) * (-y j) ^ 2 ≤ |y j| := by rw [neg_sq, ← sq_abs]; nlinarith [abs_nonneg (y j)]
      linarith
    have := mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg (N j : ℝ))
    linarith
  · have h1 : Tendsto (fun j => 2 * g j ^ 2 * |x j| + 2 * ((N j : ℝ) * y j ^ 2)) atTop (𝓝 0) := by
      have := (((hg.pow 2).const_mul 2).mul hx.abs).add (hNy.const_mul 2); simpa using this
    have h2 : Tendsto (fun j => (N j : ℝ) * ∑ a, bw (b j) a * (llr (b j) (q j) a).ofLp l + g j ^ 2 / 2) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [htrue, hfalse, hxs, hys, hσx, hNpos] with j h3 h4 h5 h6 h7 h8
      rw [Fintype.sum_bool, h3, h4]
      simp only [bw, if_true, Bool.false_eq_true, if_false]
      have h9 : 1 - b j ≠ 0 := by linarith [hb1 j]
      have h10 : (1 - b j) * y j = b j * x j := by simp only [y]; field_simp
      have h11 : g j ^ 2 = N j * b j * x j ^ 2 := by rw [← h7, mul_pow, hsq]
      have e : (N j : ℝ) * (b j * Real.log (1 + x j) + (1 - b j) * Real.log (1 + -y j)) + g j ^ 2 / 2 =
          N j * b j * (Real.log (1 + x j) - x j + x j ^ 2 / 2) + N j * (1 - b j) * (Real.log (1 + -y j) - -y j) := by
        rw [h11]
        have : (N j : ℝ) * (1 - b j) * (Real.log (1 + -y j) - -y j) =
          N j * (1 - b j) * Real.log (1 + -y j) + N j * ((1 - b j) * y j) := by ring
        rw [this, h10]; ring
      rw [e, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (mul_pos h8.2 (hb0 j)), h11]
        have := mul_le_mul_of_nonneg_left (log_quad h5) (mul_pos h8.2 (hb0 j)).le
        refine this.trans (le_of_eq ?_)
        rw [← sq_abs (x j)]; ring
      · rw [abs_mul, abs_of_nonneg (mul_nonneg h8.2.le (by linarith [hb1 j]))]
        have h12 := log_lin (x := -y j) (by rwa [abs_neg])
        rw [neg_sq] at h12
        have h13 : (N j : ℝ) * (1 - b j) ≤ N j := by nlinarith [hb0 j, h8.2]
        have := mul_le_mul h13 h12 (abs_nonneg _) h8.2.le
        linarith
    have h3 := h2.sub ((hg.pow 2).div_const 2)
    rw [zero_sub] at h3
    exact h3.congr fun j => by ring

/-- **Gaussian lower limit** for the Bernoulli Bayes functional. -/
theorem gauss_le_liminf_seqG (hN : Tendsto N atTop atTop) (hb0 : ∀ j, 0 < b j) (hb1 : ∀ j, b j < 1)
    (hb : Tendsto b atTop (𝓝 0)) (hNb : Tendsto (fun j => (N j : ℝ) * b j) atTop atTop)
    (hq0 : ∀ j l, 0 < q j l) (hq1 : ∀ j l, q j l < 1) (hh : ∀ l, 0 ≤ h l)
    (hq : ∀ l, Tendsto (fun j => (N j : ℝ) * (q j l - b j) / Real.sqrt (N j * b j)) atTop (𝓝 (h l)))
    (w : J → ℝ≥0) (hw : ∑ l, w l = 1) :
    bayes (fun l => gN (fun _ : Fin 1 => h l) (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun l (_ : Fin 1) => h l) w ≤
      liminf (fun j => ENNReal.ofReal (seqG (N j) (q j) h fun l => w l)) atTop := by
  have hwR : ∑ l, (w l : ℝ) = 1 := by rw [← NNReal.coe_sum, hw]; rfl
  have hw0 : ∀ l, 0 ≤ (w l : ℝ) := fun l => (w l).coe_nonneg
  have hlim := llr_limits hN hb0 hb1 hb hNb hq
  have hbw0 : ∀ j a, 0 ≤ bw (b j) a := fun j a => bw_nonneg (hb0 j).le (hb1 j).le a
  let δ : ℕ → ℝ := fun j => ∑ l, (|(llr (b j) (q j) true).ofLp l| + |(llr (b j) (q j) false).ofLp l|)
  have hσ : Tendsto (fun j => Real.sqrt (N j * b j)) atTop atTop := Real.tendsto_sqrt_atTop.comp hNb
  have hs : Tendsto (fun j => Real.sqrt (N j)) atTop atTop := tendsto_sqrt_natCast hN
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h1 : ∀ l, Tendsto (fun j => |(llr (b j) (q j) true).ofLp l| + |(llr (b j) (q j) false).ofLp l|) atTop (𝓝 0) := by
      intro l
      have e1 : Tendsto (fun j => (llr (b j) (q j) true).ofLp l) atTop (𝓝 0) := by
        have := (tendsto_inv_atTop_zero.comp hσ).mul (hlim l).1
        rw [zero_mul] at this
        refine this.congr' ?_
        filter_upwards [hσ.eventually_gt_atTop 0] with j hj
        simp only [Function.comp]; rw [← mul_assoc, inv_mul_cancel₀ hj.ne', one_mul]
      have e2 : Tendsto (fun j => (llr (b j) (q j) false).ofLp l) atTop (𝓝 0) := by
        have := (tendsto_inv_atTop_zero.comp hs).mul (hlim l).2.1
        rw [zero_mul] at this
        refine this.congr' ?_
        filter_upwards [hs.eventually_gt_atTop 0] with j hj
        simp only [Function.comp]; rw [← mul_assoc, inv_mul_cancel₀ hj.ne', one_mul]
      simpa using e1.abs.add e2.abs
    simpa using tendsto_finsetSum Finset.univ fun l _ => h1 l
  have hcδ : ∀ j a l, |(llr (b j) (q j) a).ofLp l| ≤ δ j := by
    intro j a l
    have h1 := Finset.single_le_sum (f := fun l => |(llr (b j) (q j) true).ofLp l| + |(llr (b j) (q j) false).ofLp l|)
      (fun l _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ l)
    refine le_trans ?_ h1
    cases a
    · exact le_add_of_nonneg_left (abs_nonneg _)
    · exact le_add_of_nonneg_right (abs_nonneg _)
  let B : Matrix J (Fin 1) ℝ := Matrix.of fun l _ => h l
  have hBB : ∀ l l', (B * Bᵀ) l l' = h l * h l' := fun l l' => by simp [B, Matrix.mul_apply]
  have hPSD : (B * Bᵀ).PosSemidef := by
    have := Matrix.posSemidef_self_mul_conjTranspose B
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hc2 : ∀ l l', Tendsto (fun j => (N j : ℝ) * ∑ a, bw (b j) a *
      ((llr (b j) (q j) a).ofLp l * (llr (b j) (q j) a).ofLp l')) atTop (𝓝 ((B * Bᵀ) l l')) := by
    intro l l'
    have h1 := ((hlim l).1.mul (hlim l').1).add ((((hlim l).2.1).mul (hlim l').2.1).mul (hb.const_sub 1))
    rw [zero_mul, zero_mul, add_zero, ← hBB] at h1
    refine h1.congr fun j => ?_
    rw [Fintype.sum_bool]
    simp only [bw, if_true, Bool.false_eq_true, if_false]
    have e1 : Real.sqrt (N j * b j) * Real.sqrt (N j * b j) = N j * b j :=
      Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg _) (hb0 j).le)
    have e2 : Real.sqrt (N j) * Real.sqrt (N j) = (N j : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    set c1 := (llr (b j) (q j) true).ofLp l
    set c2 := (llr (b j) (q j) true).ofLp l'
    set c3 := (llr (b j) (q j) false).ofLp l
    set c4 := (llr (b j) (q j) false).ofLp l'
    calc _ = (Real.sqrt (N j * b j) * Real.sqrt (N j * b j)) * (c1 * c2) +
          (Real.sqrt (N j) * Real.sqrt (N j)) * (c3 * c4) * (1 - b j) := by ring
      _ = _ := by rw [e1, e2]; ring
  have hweak := tendsto_pushM_small hN hbw0 (fun j => bw_sum (b j)) hδ hcδ (fun l => (hlim l).2.2) hPSD hc2
  have hf : Continuous fun x : EuclideanSpace ℝ J => gF (fun l => (w l : ℝ)) (fun l (_ : Fin 1) => h l) x.ofLp :=
    (continuous_gF hw0 hwR).comp (PiLp.continuous_ofLp 2 _)
  have hfatou := lintegral_le_liminf_of_tendsto hweak hf fun x => gF_nonneg hw0 hwR (fun l _ => hh l) _
  rw [coe_gNP] at hfatou
  refine le_trans ?_ (hfatou.trans (le_of_eq ?_))
  · refine (bayes_le_gF (fun l (_ : Fin 1) => h l) (fun l _ => hh l) w hw).trans (le_of_eq ?_)
    have h1 := gN_map (Matrix.PosSemidef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef) B 0 (fun l => -(h l ^ 2 / 2))
    rw [Matrix.mulVec_zero, zero_add, Matrix.mul_one] at h1
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 1) =>
        (toLp 2 (B *ᵥ x.ofLp + fun l => -(h l ^ 2 / 2)) : EuclideanSpace ℝ J) := by fun_prop
    rw [← h1, lintegral_map hf.measurable.ennreal_ofReal hcont.measurable]
    refine lintegral_congr fun z => ?_
    congr 2
    funext l
    simp [B, dotProduct, Matrix.mulVec]; ring
  · refine liminf_congr (Eventually.of_forall fun j => ?_)
    rw [coe_pushP, lintegral_pushM, seqG, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun y _ => ?_
      have hP : 0 ≤ ∏ r, bw (b j) (y r) := Finset.prod_nonneg fun r _ => hbw0 j _
      rw [← ENNReal.ofReal_mul hP, ← gG_eq_gF (ι := Fin 1) (w := fun l => (w l : ℝ)) h,
        ← gG_smul h (fun l => mul_nonneg (hw0 l) (Real.exp_pos _).le) hP]
      congr 2
      funext l
      have hpos : ∀ a, 0 < bw (b j) a := fun a => by
        cases a
        · simpa [bw] using hb1 j
        · simpa [bw] using hb0 j
      have hpos' : ∀ a, 0 < bw (q j l) a := fun a => by
        cases a
        · simpa [bw] using hq1 j l
        · simpa [bw] using hq0 j l
      have h2 : Real.exp ((∑ r, llr (b j) (q j) (y r) : EuclideanSpace ℝ J).ofLp l) =
          ∏ r, (bw (q j l) (y r) / bw (b j) (y r)) := by
        rw [WithLp.ofLp_sum, Finset.sum_apply, Real.exp_sum]
        exact Finset.prod_congr rfl fun r _ => Real.exp_log (div_pos (hpos' _) (hpos _))
      rw [h2, Finset.prod_div_distrib]
      have h3 : (∏ r, bw (b j) (y r)) ≠ 0 := (Finset.prod_pos fun r _ => hpos _).ne'
      field_simp
    · intro y _
      exact gG_nonneg hh fun l => mul_nonneg (hw0 l) (Finset.prod_nonneg fun r _ => bw_nonneg (hq0 j l).le (hq1 j l).le _)

end Limits

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
