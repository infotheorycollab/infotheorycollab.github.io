import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.Model
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Set.Nat

/-! Class sizes of balanced labelings and the elementary limits of sparse Bernoulli products. -/

open Finset BigOperators Filter Topology Asymptotics

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

theorem sum_classSize {n q : ℕ} (σ : Fin n → Fin q) : ∑ r, classSize σ r = n := by
  unfold classSize
  rw [← Finset.card_eq_sum_card_fiberwise (f := σ) (t := univ) (fun _ _ => by simp)]
  simp

/-- Balanced class sizes are within one of `n / q`. -/
theorem balanced_classSize {n q : ℕ} {σ : Fin n → Fin q} (h : Balanced σ) (r : Fin q) :
    |(q : ℝ) * classSize σ r - n| ≤ q := by
  have hs : (n : ℝ) = ∑ t, (classSize σ t : ℝ) := by exact_mod_cast (sum_classSize σ).symm
  have : (q : ℝ) * classSize σ r - n = ∑ t : Fin q, ((classSize σ r : ℝ) - classSize σ t) := by
    rw [Finset.sum_sub_distrib, ← hs]; simp
  rw [this]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _t : Fin q, (1 : ℝ) := Finset.sum_le_sum fun t _ => by
        have h1 : (classSize σ r : ℝ) ≤ classSize σ t + 1 := by exact_mod_cast h r t
        have h2 : (classSize σ t : ℝ) ≤ classSize σ r + 1 := by exact_mod_cast h t r
        rw [abs_le]; constructor <;> linarith
    _ = q := by simp

/-- Sequences of balanced class sizes. -/
def NearBalanced (q : ℕ) (ν : ℕ → ℕ) : Prop := ∀ n, |(q : ℝ) * ν n - n| ≤ q

theorem NearBalanced.div_tendsto {q : ℕ} (hq : 0 < q) {ν : ℕ → ℕ} (h : NearBalanced q ν) :
    Tendsto (fun n => (ν n : ℝ) / n) atTop (𝓝 (1 / q)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : (ν n : ℝ) / n - 1 / q = ((q : ℝ) * ν n - n) / (q * n) := by field_simp
  rw [Real.norm_eq_abs, this, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q * n),
    div_le_div_iff₀ (by positivity) hn']
  have := mul_le_mul_of_nonneg_right (h n) hn'.le
  linarith

theorem tendsto_atTop_of_div {m : ℕ → ℕ} {r : ℝ} (hr : 0 < r)
    (h : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 r)) : Tendsto m atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => (m n : ℝ) / n * n) atTop atTop :=
    h.pos_mul_atTop hr tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n => (m n : ℝ)) atTop atTop := by
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  exact tendsto_natCast_atTop_iff.mp h2

/-- Ratio of binomial coefficients. -/
theorem choose_ratio (k : ℕ) {m l : ℕ → ℕ} {r : ℝ} (hm : Tendsto m atTop atTop)
    (hl : Tendsto l atTop atTop) (h : Tendsto (fun n => (m n : ℝ) / l n) atTop (𝓝 r)) :
    Tendsto (fun n => ((m n).choose k : ℝ) / (l n).choose k) atTop (𝓝 (r ^ k)) := by
  have h1 := ((isEquivalent_choose k).comp_tendsto hm).div
    ((isEquivalent_choose k).comp_tendsto hl)
  refine (h1.symm.tendsto_nhds ?_)
  refine (h.pow k).congr fun n => ?_
  simp only [Function.comp_apply, Pi.div_apply]
  have : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [div_pow]; field_simp

theorem sub_div_tendsto (i j : ℕ) {ν : ℕ → ℕ} {r : ℝ} (hr : 0 < r)
    (h : Tendsto (fun n => (ν n : ℝ) / n) atTop (𝓝 r)) :
    Tendsto (fun n => ((ν n - i : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)) atTop (𝓝 r) := by
  have hν := tendsto_atTop_of_div hr h
  have h1 : Tendsto (fun n : ℕ => (i : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have h2 : Tendsto (fun n : ℕ => (j : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have h3 := (h.sub h1).div (tendsto_const_nhds (x := (1 : ℝ)).sub h2)
    (by norm_num : (1 : ℝ) - 0 ≠ 0)
  simp only [sub_zero, div_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop j, eventually_gt_atTop 0, hν.eventually_ge_atTop i]
    with n hn hn0 hi
  simp only [Pi.div_apply]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  rw [Nat.cast_sub hi, Nat.cast_sub hn.le, ← sub_div,
    show (1 : ℝ) - j / n = (n - j) / n by field_simp, div_div_div_cancel_right₀ hn']

theorem natSub_tendsto (j : ℕ) : Tendsto (fun n : ℕ => n - j) atTop atTop :=
  tendsto_sub_atTop_nat j

theorem slotDegree_tendsto {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun n => slotDegree n d) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (natSub_tendsto (d - 1)))
  filter_upwards [eventually_ge_atTop d] with n hn
  unfold slotDegree
  simp only [Function.comp_apply]
  norm_cast
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + (k + 1) + 1 := ⟨n - (k + 2), by omega⟩
  have h := Nat.choose_symm_add (a := m) (b := k + 1)
  simp only [Nat.add_sub_cancel]
  rw [show m + (k + 1) + 1 - (k + 2 - 1) = m + 1 by omega, show k + 2 - 1 = k + 1 by omega, ← h]
  calc m + 1 = (m + 1).choose m := by simp
    _ ≤ (m + (k + 1)).choose m := Nat.choose_le_choose m (by omega)

/-- The proportion of the slots at a vertex whose other endpoints lie in a balanced class. -/
theorem class_choose_ratio {q d : ℕ} (hq : 0 < q) {ν : ℕ → ℕ}
    (h : NearBalanced q ν) (i : ℕ) :
    Tendsto (fun n => ((ν n - i).choose (d - 1) : ℝ) / slotDegree n d) atTop
      (𝓝 ((1 / (q : ℝ)) ^ (d - 1))) := by
  have hq' : (0 : ℝ) < 1 / q := by positivity
  have hd := h.div_tendsto hq
  have hν := tendsto_atTop_of_div hq' hd
  exact choose_ratio (d - 1) ((natSub_tendsto i).comp hν) (natSub_tendsto 1)
    (sub_div_tendsto i 1 hq' hd)

/-- `(1 - y)^A → exp (-x θ)` when `N y → x`, `A / N → θ` and `N → ∞`. -/
theorem one_sub_pow_tendsto {A : ℕ → ℕ} {N y : ℕ → ℝ} {x θ : ℝ} (hN : Tendsto N atTop atTop)
    (hy : Tendsto (fun n => N n * y n) atTop (𝓝 x))
    (hA : Tendsto (fun n => (A n : ℝ) / N n) atTop (𝓝 θ)) :
    Tendsto (fun n => (1 - y n) ^ A n) atTop (𝓝 (Real.exp (-(x * θ)))) := by
  have hy0 : Tendsto y atTop (𝓝 0) := by
    have := hy.mul hN.inv_tendsto_atTop
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with n hn
    simp only [Pi.inv_apply]; field_simp
  have hlog : Tendsto (fun n => N n * Real.log (1 - y n)) atTop (𝓝 (-x)) := by
    have hl : Tendsto (fun n => -(N n * y n) * (1 - y n)⁻¹) atTop (𝓝 (-x)) := by
      have := hy.neg.mul ((tendsto_const_nhds (x := (1 : ℝ)).sub hy0).inv₀ (by norm_num))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hy.neg ?_ ?_
    · filter_upwards [hN.eventually_gt_atTop 0, hy0.eventually_lt_const (by norm_num : (0 : ℝ) < 1)]
        with n hn hy1
      have h1 : 0 < 1 - y n := by linarith
      have h2 := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h1) hn.le
      refine le_trans (le_of_eq ?_) h2
      field_simp; ring
    · filter_upwards [hN.eventually_gt_atTop 0, hy0.eventually_lt_const (by norm_num : (0 : ℝ) < 1)]
        with n hn hy1
      have h1 : 0 < 1 - y n := by linarith
      have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h1) hn.le
      refine h2.trans (le_of_eq ?_); ring
  have h := (Real.continuous_exp.tendsto _).comp (hA.mul hlog)
  rw [show θ * -x = -(x * θ) by ring] at h
  refine h.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0, hy0.eventually_lt_const (by norm_num : (0 : ℝ) < 1)]
    with n hn hy1
  have h1 : 0 < 1 - y n := by linarith
  simp only [Function.comp_apply]
  rw [show (A n : ℝ) / N n * (N n * Real.log (1 - y n)) = A n * Real.log (1 - y n) by field_simp,
    Real.exp_nat_mul, Real.exp_log h1]

/-- Poisson limit of binomial probabilities, along an arbitrary number of trials. -/
theorem binomial_tendsto {A : ℕ → ℕ} {N y : ℕ → ℝ} {x θ : ℝ} (hN : Tendsto N atTop atTop)
    (hθ : 0 < θ) (hy : Tendsto (fun n => N n * y n) atTop (𝓝 x))
    (hA : Tendsto (fun n => (A n : ℝ) / N n) atTop (𝓝 θ)) (t : ℕ) :
    Tendsto (fun n => ((A n).choose t : ℝ) * y n ^ t * (1 - y n) ^ (A n - t)) atTop
      (𝓝 (Real.exp (-(x * θ)) * (x * θ) ^ t / t.factorial)) := by
  have hAtop : Tendsto A atTop atTop := by
    have h1 := hA.pos_mul_atTop hθ hN
    refine tendsto_natCast_atTop_iff.mp (h1.congr' ?_)
    filter_upwards [hN.eventually_gt_atTop 0] with n hn
    field_simp
  have hy0 : Tendsto y atTop (𝓝 0) := by
    have := hy.mul hN.inv_tendsto_atTop
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with n hn
    simp only [Pi.inv_apply]; field_simp
  have hAy : Tendsto (fun n => (A n : ℝ) * y n) atTop (𝓝 (x * θ)) := by
    rw [mul_comm x θ]
    refine (hA.mul hy).congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with n hn
    field_simp
  have h1 : Tendsto (fun n => ((A n).choose t : ℝ) * y n ^ t) atTop
      (𝓝 ((x * θ) ^ t / t.factorial)) := by
    have he := ((isEquivalent_choose t).comp_tendsto hAtop).mul
      (IsEquivalent.refl (u := fun n => y n ^ t) (l := atTop))
    refine he.symm.tendsto_nhds ?_
    refine ((hAy.pow t).div_const _).congr fun n => ?_
    simp only [Function.comp_apply, Pi.mul_apply]
    rw [mul_pow]; ring
  have h2 : Tendsto (fun n => (1 - y n) ^ (A n - t)) atTop (𝓝 (Real.exp (-(x * θ)))) := by
    have h3 := (one_sub_pow_tendsto hN hy hA).mul
      (((tendsto_const_nhds (x := (1 : ℝ)).sub hy0).pow t).inv₀ (by norm_num))
    simp only [sub_zero, one_pow, inv_one, mul_one] at h3
    refine h3.congr' ?_
    filter_upwards [hAtop.eventually_ge_atTop t,
      hy0.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with n hn hy1
    have : (1 - y n) ≠ 0 := by linarith
    rw [pow_sub₀ _ this hn]
  rw [show Real.exp (-(x * θ)) * (x * θ) ^ t / t.factorial =
    (x * θ) ^ t / t.factorial * Real.exp (-(x * θ)) by ring]
  exact h1.mul h2

/-- A limit along every sequence of balanced class sizes is uniform over them. -/
theorem uniform_of_nearBalanced {q : ℕ} (hq : 0 < q) {f : ℕ → ℕ → ℝ} {L : ℝ}
    (h : ∀ ν, NearBalanced q ν → Tendsto (fun n => f n (ν n)) atTop (𝓝 L)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, |(q : ℝ) * m - n| ≤ q → |f n m - L| < ε := by
  classical
  let bad (n m : ℕ) : Prop := |(q : ℝ) * m - n| ≤ q ∧ ¬ |f n m - L| < ε
  let ν : ℕ → ℕ := fun n => if hb : ∃ m, bad n m then hb.choose else n / q
  have hν : NearBalanced q ν := by
    intro n
    by_cases hb : ∃ m, bad n m
    · simp only [ν, dif_pos hb]; exact hb.choose_spec.1
    · simp only [ν, dif_neg hb]
      have h1 : (q : ℝ) * (n / q : ℕ) + (n % q : ℕ) = n := by exact_mod_cast Nat.div_add_mod n q
      have h2 : ((n % q : ℕ) : ℝ) ≤ q := by exact_mod_cast (Nat.mod_lt n hq).le
      rw [abs_le]; constructor <;> [linarith; linarith [Nat.cast_nonneg (α := ℝ) (n % q)]]
  filter_upwards [(Metric.tendsto_nhds.mp (h ν hν)) ε hε] with n hn m hm
  by_contra hc
  have hb : ∃ m, bad n m := ⟨m, hm, hc⟩
  simp only [ν, dif_pos hb, Real.dist_eq] at hn
  exact hb.choose_spec.2 hn

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
