import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Entropy
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Cheraghchi--Ribeiro function `g_p` and its log-binomial identity

`E[g_p(S) | R = r] = E[log C(S-1,r-1) | R = r]` is proved here from Frullani's integral.
-/

open scoped BigOperators ENNReal
open Finset Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity

variable {p : ℝ}

/-- Numerator of the integrand of `g_p(s)`. -/
noncomputable def Nn (p : ℝ) (s : ℕ) (t : ℝ) : ℝ :=
  1 - ((1 + p * t) ^ s)⁻¹ + (1 - t) ^ (s - 1) * (1 - ((1 - p * t) ^ s)⁻¹)

/-- The function `g_p(s)`. -/
noncomputable def gfun (p : ℝ) (s : ℕ) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, Nn p s t / (-(t * Real.log (1 - t)))

lemma den_ge {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : t ^ 2 ≤ -(t * Real.log (1 - t)) := by
  have := Real.log_le_sub_one_of_pos (sub_pos.2 ht.2)
  nlinarith [ht.1]

lemma den_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < -(t * Real.log (1 - t)) :=
  lt_of_lt_of_le (pow_pos ht.1 2) (den_ge ht)

lemma bern {y : ℝ} (hy0 : 0 ≤ y) (n : ℕ) : 1 - y ^ n ≤ n * (1 - y) := by
  have := one_add_mul_le_pow (a := y - 1) (by linarith) n
  rw [add_sub_cancel] at this; linarith

/-- The numerator increment. -/
lemma Nn_succ (h0 : 0 < p) (h1 : p < 1) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    Nn p (n + 2) t - Nn p (n + 1) t =
      t * (p * ((1 + p * t)⁻¹) ^ (n + 2) +
        (1 - t) ^ n * ((1 - p) * ((1 - p * t)⁻¹) ^ (n + 2) - 1)) := by
  obtain ⟨t0, t1⟩ := ht
  have a : 1 + p * t ≠ 0 := by positivity
  have b : 1 - p * t ≠ 0 := by nlinarith
  unfold Nn
  rw [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega, ← inv_pow, ← inv_pow,
    ← inv_pow, ← inv_pow]
  have hy : (1 + p * t)⁻¹ ^ (n + 1) = (1 + p * t)⁻¹ ^ (n + 2) * (1 + p * t) := by
    rw [pow_succ _ (n + 1), mul_assoc, inv_mul_cancel₀ a, mul_one]
  have hv : (1 - p * t)⁻¹ ^ (n + 1) = (1 - p * t)⁻¹ ^ (n + 2) * (1 - p * t) := by
    rw [pow_succ _ (n + 1), mul_assoc, inv_mul_cancel₀ b, mul_one]
  rw [hy, hv, pow_succ (1 - t) n]
  ring

set_option maxHeartbeats 1600000 in
lemma Nn_bound (h0 : 0 < p) (h1 : p < 1) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (s : ℕ) :
    |Nn p s t| ≤ 5 / (1 - p) * (s : ℝ) ^ 2 * t ^ 2 := by
  have hq : 0 < 1 - p := by linarith
  have ht' := ht
  obtain ⟨t0, t1⟩ := ht
  have hpt : p * t < p := by nlinarith
  have a : 0 < 1 + p * t := by positivity
  have b : 0 < 1 - p * t := by linarith
  have hqb : 1 - p ≤ 1 - p * t := by linarith
  rcases s with _ | s
  · simp [Nn]
  induction s with
  | zero =>
    have e : Nn p (0 + 1) t = -(2 * p ^ 2 * t ^ 2 / ((1 + p * t) * (1 - p * t))) := by
      unfold Nn; simp only [zero_add, pow_one, Nat.sub_self, pow_zero, one_mul]
      field_simp; ring
    rw [e, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have h2 : 1 - p ≤ (1 + p * t) * (1 - p * t) := by nlinarith [mul_pos h0 t0]
    have h3 : 5 / (1 - p) * ((0 + 1 : ℕ) : ℝ) ^ 2 * t ^ 2 * (1 - p) = 5 * t ^ 2 := by
      push_cast; field_simp
    have h4 := mul_le_mul_of_nonneg_left h2
      (by positivity : 0 ≤ 5 / (1 - p) * ((0 + 1 : ℕ) : ℝ) ^ 2 * t ^ 2)
    rw [h3] at h4
    nlinarith [sq_nonneg t, mul_pos t0 t0, mul_nonneg (sq_nonneg t) (by nlinarith : 0 ≤ 1 - p ^ 2)]
  | succ n ih =>
    have hd := Nn_succ h0 h1 ht' n
    set y := (1 + p * t)⁻¹ with hy
    set v := (1 - p * t)⁻¹ with hv
    set u := 1 - t with hu
    have hu0 : 0 < u := by linarith
    have hu1 : u ≤ 1 := by linarith
    have hy0 : 0 < y := by positivity
    have hy1 : y ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [mul_pos h0 t0])
    have hv0 : 0 < v := by positivity
    have hvq : v ≤ (1 - p)⁻¹ := inv_anti₀ hq hqb
    have hv1 : 1 ≤ v := (one_le_inv₀ b).2 (by nlinarith [mul_pos h0 t0])
    have hvm : v * (1 - p * t) = 1 := inv_mul_cancel₀ b.ne'
    set z := u * v with hz
    have hz0 : 0 < z := by positivity
    have hz1 : z ≤ 1 := by
      rw [hz, hv, ← div_eq_mul_inv, div_le_one b]; nlinarith
    have hzu : u ≤ z := by nlinarith
    have e : p * y ^ (n + 2) + u ^ n * ((1 - p) * v ^ (n + 2) - 1) =
        -(p * (1 - y ^ (n + 2))) + (1 - p) * z ^ n * (v ^ 2 - 1) + (1 - p) * (z ^ n - u ^ n) +
          p * (1 - u ^ n) := by
      rw [hz, mul_pow, pow_add v n 2]; ring
    have b1 : 0 ≤ 1 - y ^ (n + 2) := sub_nonneg.2 (pow_le_one₀ hy0.le hy1)
    have b1' : 1 - y ^ (n + 2) ≤ (n + 2) * t := by
      have h2 := bern hy0.le (n + 2)
      have h3 : 1 - y ≤ t := by
        have : y * (1 + p * t) = 1 := inv_mul_cancel₀ a.ne'
        nlinarith [mul_pos h0 t0, mul_le_mul_of_nonneg_right hy1 (mul_pos h0 t0).le]
      push_cast at h2
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have b2 : 0 ≤ v ^ 2 - 1 := by nlinarith
    have b2' : (1 - p) * (v ^ 2 - 1) ≤ 2 * t / (1 - p) := by
      have h2 : v - 1 = v * (p * t) := by linarith
      have h3 : v ^ 2 - 1 = v * (p * t) * (v + 1) := by rw [← h2]; ring
      have h4 : (1 - p) * v ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hvq hq.le
        rwa [mul_inv_cancel₀ hq.ne'] at this
      have h5 : v + 1 ≤ 2 / (1 - p) := by
        have : (1 : ℝ) ≤ (1 - p)⁻¹ := hv1.trans hvq
        rw [div_eq_mul_inv]; linarith
      calc (1 - p) * (v ^ 2 - 1) = ((1 - p) * v) * (p * t) * (v + 1) := by rw [h3]; ring
        _ ≤ 1 * t * (2 / (1 - p)) := by
            apply mul_le_mul _ h5 (by linarith) (by linarith)
            exact mul_le_mul h4 (by nlinarith) (by positivity) zero_le_one
        _ = _ := by ring
    have b3 : 0 ≤ z ^ n - u ^ n := sub_nonneg.2 (pow_le_pow_left₀ hu0.le hzu n)
    have b4 : 0 ≤ 1 - u ^ n := sub_nonneg.2 (pow_le_one₀ hu0.le hu1)
    have b4' : 1 - u ^ n ≤ n * t := by have := bern hu0.le n; rw [hu] at *; linarith
    have b3' : z ^ n - u ^ n ≤ n * t := by linarith [pow_le_one₀ hz0.le hz1 (n := n)]
    have hzn : z ^ n ≤ 1 := pow_le_one₀ hz0.le hz1
    have hzn0 : 0 < z ^ n := by positivity
    have c2 : 0 ≤ (1 - p) * z ^ n * (v ^ 2 - 1) := by positivity
    have c2' : (1 - p) * z ^ n * (v ^ 2 - 1) ≤ 2 * t / (1 - p) := by
      refine le_trans ?_ b2'
      have := mul_le_mul_of_nonneg_right hzn (mul_nonneg hq.le b2)
      linarith
    have hn0 := Nat.cast_nonneg (α := ℝ) n
    have hnt : 0 ≤ (n : ℝ) * t := by positivity
    have hbr : |p * y ^ (n + 2) + u ^ n * ((1 - p) * v ^ (n + 2) - 1)| ≤
        5 / (1 - p) * (n + 2) * t := by
      have big : (n + 2) * t + 2 * t / (1 - p) + n * t + n * t ≤ 5 / (1 - p) * (n + 2) * t := by
        have h5 : (1 : ℝ) ≤ 1 / (1 - p) := by rw [le_div_iff₀ hq]; linarith
        have h6 : 5 / (1 - p) * (n + 2) * t = 1 / (1 - p) * ((3 * n + 2) * t) + 2 * t / (1 - p) +
            1 / (1 - p) * ((2 * n + 6) * t) := by ring
        have h7 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ (3 * (n : ℝ) + 2) * t)
        have h8 : 0 ≤ 1 / (1 - p) * ((2 * (n : ℝ) + 6) * t) := by positivity
        rw [h6]; linarith
      rw [e]
      have k1 := mul_le_mul_of_nonneg_right h1.le b1
      have k3 : (1 - p) * (z ^ n - u ^ n) ≤ n * t := by nlinarith
      have k4 : p * (1 - u ^ n) ≤ n * t := by nlinarith
      have k3' := mul_nonneg hq.le b3
      have k4' := mul_nonneg h0.le b4
      have k1' := mul_nonneg h0.le b1
      have k5 : (0 : ℝ) ≤ (n + 2) * t := by positivity
      rw [abs_le]
      constructor <;> linarith [mul_nonneg hn0 t0.le]
    have e2 : Nn p (n + 1 + 1) t = Nn p (n + 1) t + t *
        (p * y ^ (n + 2) + u ^ n * ((1 - p) * v ^ (n + 2) - 1)) := by linarith
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos t0]
    have := mul_le_mul_of_nonneg_left hbr t0.le
    have h9 : 0 ≤ 5 / (1 - p) * t ^ 2 * ((n : ℝ) + 1) := by positivity
    calc _ ≤ 5 / (1 - p) * ((n + 1 : ℕ) : ℝ) ^ 2 * t ^ 2 + t * (5 / (1 - p) * (n + 2) * t) :=
          add_le_add ih this
      _ ≤ _ := by push_cast; nlinarith

lemma Nn_div_bound (h0 : 0 < p) (h1 : p < 1) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (s : ℕ) :
    ‖Nn p s t / (-(t * Real.log (1 - t)))‖ ≤ 5 / (1 - p) * (s : ℝ) ^ 2 := by
  have hq : 0 < 1 - p := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (den_pos ht), div_le_iff₀ (den_pos ht)]
  exact (Nn_bound h0 h1 ht s).trans (mul_le_mul_of_nonneg_left (den_ge ht) (by positivity))

lemma Nn_meas (p : ℝ) (s : ℕ) : Measurable fun t => Nn p s t / (-(t * Real.log (1 - t))) := by
  unfold Nn; fun_prop

lemma Nn_int (h0 : 0 < p) (h1 : p < 1) (s : ℕ) :
    IntegrableOn (fun t => Nn p s t / (-(t * Real.log (1 - t)))) (Set.Ioo 0 1) :=
  Integrable.of_bound (Nn_meas p s).aestronglyMeasurable (5 / (1 - p) * (s : ℝ) ^ 2)
    ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun _ ht => Nn_div_bound h0 h1 ht s))

/-! ### The log-binomial integral -/

lemma frullani_exp {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun x => x⁻¹ • (Real.exp (-(a * x)) - Real.exp (-(b * x)))) (Set.Ioi 0) ∧
    ∫ x in Set.Ioi (0 : ℝ), x⁻¹ • (Real.exp (-(a * x)) - Real.exp (-(b * x))) =
      Real.log (b / a) := by
  have hb : 0 < b := ha.trans_le hab
  have hi : IntegrableOn (fun x => x⁻¹ • (Real.exp (-(a * x)) - Real.exp (-(b * x)))) (Set.Ioi 0) := by
    have hg : IntegrableOn (fun x => (b - a) * Real.exp (-a * x)) (Set.Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 ha).const_mul (b - a)
    refine Integrable.mono' hg (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2
      (ae_of_all _ fun x hx => ?_))
    have hx : 0 < x := hx
    have h2 := Real.add_one_le_exp (-((b - a) * x))
    have h3 : Real.exp (-(b * x)) = Real.exp (-(a * x)) * Real.exp (-((b - a) * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (-(b * x)) ≤ Real.exp (-(a * x)) := Real.exp_le_exp.2 (by nlinarith)
    rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (by linarith)),
      inv_mul_le_iff₀ hx, neg_mul]
    nlinarith [Real.exp_pos (-(a * x))]
  refine ⟨hi, ?_⟩
  have := Frullani.integral_Ioi_eq (f := fun x => Real.exp (-x)) (L := 1) (R := 0)
    ((by fun_prop : Continuous fun x : ℝ => Real.exp (-x)).locallyIntegrable.locallyIntegrableOn _)
    ha hb (by
      have : Tendsto (fun x : ℝ => Real.exp (-x)) (𝓝 0) (𝓝 (Real.exp (-0))) :=
        (by fun_prop : Continuous fun x : ℝ => Real.exp (-x)).tendsto 0
      simp only [neg_zero, Real.exp_zero] at this
      exact this.mono_left nhdsWithin_le_nhds)
    (Real.tendsto_exp_neg_atTop_nhds_zero) hi
  simpa using this

/-- `∫_0^1 (u^k - u^(k+r)) / (-log u) = log((k+r+1)/(k+1))`, with `u = 1 - t`. -/
lemma frullani_unit (k r : ℕ) :
    IntegrableOn (fun t : ℝ => ((1 - t) ^ k - (1 - t) ^ (k + r)) / (-Real.log (1 - t)))
      (Set.Ioo 0 1) ∧
    ∫ t in Set.Ioo (0 : ℝ) 1, ((1 - t) ^ k - (1 - t) ^ (k + r)) / (-Real.log (1 - t)) =
      Real.log (((k + r + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
  have him : (fun x : ℝ => 1 - Real.exp (-x)) '' Set.Ioi 0 = Set.Ioo 0 1 := by
    ext t; constructor
    · rintro ⟨x, hx, rfl⟩
      have : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (by simpa using hx)
      exact ⟨by simpa using this, by simpa using Real.exp_pos (-x)⟩
    · rintro ⟨h0, h1⟩
      refine ⟨-Real.log (1 - t), ?_, ?_⟩
      · have := Real.log_neg (sub_pos.2 h1) (by linarith); simpa using this
      · simp only [neg_neg]; rw [Real.exp_log (sub_pos.2 h1)]; ring
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => 1 - Real.exp (-x))
      (Real.exp (-x)) (Set.Ioi 0) x := fun x _ => by
    have := ((hasDerivAt_neg x).exp.const_sub 1).hasDerivWithinAt (s := Set.Ioi 0)
    exact this.congr_deriv (by ring)
  have hinj : Set.InjOn (fun x : ℝ => 1 - Real.exp (-x)) (Set.Ioi 0) := fun x _ y _ h => by
    have : Real.exp (-x) = Real.exp (-y) := by simpa using h
    simpa using Real.exp_injective this
  have hcongr : ∀ x ∈ Set.Ioi (0 : ℝ), x⁻¹ • (Real.exp (-(((k + 1 : ℕ) : ℝ) * x)) -
      Real.exp (-(((k + r + 1 : ℕ) : ℝ) * x))) = |Real.exp (-x)| •
      (((1 - (1 - Real.exp (-x))) ^ k - (1 - (1 - Real.exp (-x))) ^ (k + r)) /
        (-Real.log (1 - (1 - Real.exp (-x))))) := by
    intro x hx
    rw [sub_sub_cancel, Real.log_exp, neg_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul,
      smul_eq_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have e1 : Real.exp (-(((k + 1 : ℕ) : ℝ) * x)) = Real.exp (-x) * Real.exp ((k : ℝ) * -x) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have e2 : Real.exp (-(((k + r + 1 : ℕ) : ℝ) * x)) =
        Real.exp (-x) * Real.exp (((k + r : ℕ) : ℝ) * -x) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [e1, e2]; ring
  have hF := frullani_exp (a := ((k + 1 : ℕ) : ℝ)) (b := ((k + r + 1 : ℕ) : ℝ)) (by positivity)
    (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) r])
  rw [← him, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj]
  exact ⟨hF.1.congr_fun hcongr measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi hcongr).symm.trans hF.2⟩

/-- `log C(r+k,k) = ∫_0^1 (1-u^r)(1-u^k)/(t (-log u)) dt`. -/
lemma log_choose_integral (r k : ℕ) :
    IntegrableOn (fun t : ℝ => (1 - (1 - t) ^ r) * (1 - (1 - t) ^ k) / (-(t * Real.log (1 - t))))
      (Set.Ioo 0 1) ∧
    ∫ t in Set.Ioo (0 : ℝ) 1, (1 - (1 - t) ^ r) * (1 - (1 - t) ^ k) / (-(t * Real.log (1 - t))) =
      Real.log ((r + k).choose k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hF := frullani_unit k r
    have hc : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (1 - (1 - t) ^ r) * (1 - (1 - t) ^ k) / (-(t * Real.log (1 - t))) +
          ((1 - t) ^ k - (1 - t) ^ (k + r)) / (-Real.log (1 - t)) =
        (1 - (1 - t) ^ r) * (1 - (1 - t) ^ (k + 1)) / (-(t * Real.log (1 - t))) := by
      intro t ht
      have h1 : Real.log (1 - t) ≠ 0 := (Real.log_neg (by linarith [ht.2]) (by linarith [ht.1])).ne
      have h2 : t ≠ 0 := ht.1.ne'
      field_simp; ring
    refine ⟨(ih.1.add hF.1).congr_fun hc measurableSet_Ioo, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioo hc, integral_add ih.1 hF.1, ih.2, hF.2,
      ← Real.log_mul (by exact_mod_cast (Nat.choose_pos (Nat.le_add_left k r)).ne') (by positivity)]
    congr 1
    have := Nat.add_one_mul_choose_eq (r + k) k
    have h3 : ((r + k + 1 : ℕ) : ℝ) * ((r + k).choose k : ℝ) =
        ((r + k + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast this
    rw [show r + (k + 1) = r + k + 1 by ring, show k + r + 1 = r + k + 1 by ring,
      ← mul_div_assoc, div_eq_iff (by positivity)]
    linarith

/-! ### Fubini -/

/-- Generating function of a row. -/
lemma W_gen (h0 : 0 < p) (r : ℕ) {y : ℝ} (hy : 0 < y) (hpy : p * y < 1) :
    HasSum (fun s => W p r s * y ^ (s + 1)) (((1 - p) * y / (1 - p * y)) ^ (r + 1)) := by
  have hd : 1 - p * y ≠ 0 := by linarith
  have h := (W_hasSum (mul_pos h0 hy) hpy r).mul_right (((1 - p) * y / (1 - p * y)) ^ (r + 1))
  rw [one_mul] at h
  refine h.congr_fun fun s => ?_
  by_cases hs : r ≤ s
  · rw [W_eq hs, W_eq hs, div_pow, mul_pow, mul_pow]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
    rw [Nat.add_sub_cancel_left]
    field_simp
    ring
  · rw [W_zero (by omega), W_zero (by omega)]; simp

lemma point_sums (h0 : 0 < p) (h1 : p < 1) (r : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun s => W p r s * (Nn p (s + 1) t / (-(t * Real.log (1 - t)))))
      ((1 - (1 - t) ^ r) * (1 - ((1 - p) / (1 - p * (1 - t))) ^ (r + 1)) /
        (-(t * Real.log (1 - t)))) ∧
    HasSum (fun s => W p r s * ((1 - (1 - t) ^ r) * (1 - (1 - t) ^ (s - r)) /
      (-(t * Real.log (1 - t)))))
      ((1 - (1 - t) ^ r) * (1 - ((1 - p) / (1 - p * (1 - t))) ^ (r + 1)) /
        (-(t * Real.log (1 - t)))) := by
  obtain ⟨t0, t1⟩ := ht
  have hq : 0 < 1 - p := by linarith
  have hu : 0 < 1 - t := by linarith
  have a : 0 < 1 + p * t := by positivity
  have b : 0 < 1 - p * t := by nlinarith
  have c : 0 < 1 - p * (1 - t) := by nlinarith
  have hW := W_hasSum h0 h1 r
  have gu := W_gen h0 r hu (by linarith : p * (1 - t) < 1)
  have gy := W_gen h0 r (inv_pos.2 a) (by
    rw [← div_eq_mul_inv, div_lt_one a]; nlinarith)
  have gz := W_gen h0 r (div_pos hu b) (by
    rw [← mul_div_assoc, div_lt_one b]; nlinarith)
  set G := (1 - p) / (1 - p * (1 - t)) with hG
  have e1 : (1 - p) * (1 - t) / (1 - p * (1 - t)) = (1 - t) * G := by rw [hG]; ring
  have e2 : (1 - p) * (1 + p * t)⁻¹ / (1 - p * (1 + p * t)⁻¹) = G := by
    have : 1 - p * (1 + p * t)⁻¹ ≠ 0 := by
      have : 1 - p * (1 + p * t)⁻¹ = (1 - p * (1 - t)) / (1 + p * t) := by field_simp; ring
      rw [this]; positivity
    rw [hG, div_eq_div_iff this c.ne']; field_simp; ring
  have e3 : (1 - p) * ((1 - t) / (1 - p * t)) / (1 - p * ((1 - t) / (1 - p * t))) = 1 - t := by
    have h2 : 1 - p * ((1 - t) / (1 - p * t)) = (1 - p) / (1 - p * t) := by field_simp; ring
    rw [h2]; field_simp
  rw [e1] at gu; rw [e2] at gy; rw [e3] at gz
  constructor
  · have h := ((hW.sub gy).add ((gu.sub gz).mul_left (1 - t)⁻¹)).div_const
      (-(t * Real.log (1 - t)))
    have e : (1 - G ^ (r + 1) + (1 - t)⁻¹ * (((1 - t) * G) ^ (r + 1) - (1 - t) ^ (r + 1))) =
        (1 - (1 - t) ^ r) * (1 - G ^ (r + 1)) := by
      rw [mul_pow, pow_succ (1 - t) r]; field_simp; ring
    rw [e] at h
    refine h.congr_fun fun s => ?_
    rw [← mul_div_assoc]
    congr 1
    unfold Nn
    rw [Nat.add_sub_cancel, div_pow, inv_pow, pow_succ (1 - t) s]
    field_simp
  · have h := ((hW.sub (gu.mul_left ((1 - t) ^ (r + 1))⁻¹)).mul_left
      ((1 - (1 - t) ^ r))).div_const (-(t * Real.log (1 - t)))
    have e : 1 - ((1 - t) ^ (r + 1))⁻¹ * ((1 - t) * G) ^ (r + 1) = 1 - G ^ (r + 1) := by
      rw [mul_pow]; field_simp
    rw [e] at h
    refine h.congr_fun fun s => ?_
    rw [← mul_div_assoc]
    congr 1
    by_cases hs : r ≤ s
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
      rw [Nat.add_sub_cancel_left, show r + k + 1 = (r + 1) + k by ring, pow_add (1 - t) (r + 1) k]
      field_simp
    · rw [W_zero (by omega)]; simp

/-- **Cheraghchi--Ribeiro identity**: `E[g_p(S)] = E[log C(S-1,r-1)]` on every row. -/
theorem cr_identity (h0 : 0 < p) (h1 : p < 1) (r : ℕ) :
    ∃ m : ℝ, HasSum (fun s => W p r s * Real.log (s.choose r)) m ∧
      HasSum (fun s => W p r s * gfun p (s + 1)) m := by
  have hq : 0 < 1 - p := by linarith
  set F : ℕ → ℝ → ℝ := fun s t => W p r s * (Nn p (s + 1) t / (-(t * Real.log (1 - t)))) with hF
  set G : ℕ → ℝ → ℝ := fun s t => W p r s * ((1 - (1 - t) ^ r) * (1 - (1 - t) ^ (s - r)) /
      (-(t * Real.log (1 - t)))) with hG
  have hFi : ∀ s, IntegrableOn (F s) (Set.Ioo 0 1) := fun s => (Nn_int h0 h1 (s + 1)).const_mul _
  have hGi : ∀ s, IntegrableOn (G s) (Set.Ioo 0 1) := fun s =>
    (log_choose_integral r (s - r)).1.const_mul _
  have hGe : ∀ s, ∫ t in Set.Ioo (0 : ℝ) 1, G s t = W p r s * Real.log (s.choose r) := by
    intro s
    simp only [hG]
    rw [integral_const_mul]
    by_cases hs : r ≤ s
    · rw [(log_choose_integral r (s - r)).2, Nat.add_sub_cancel' hs, Nat.choose_symm hs]
    · rw [W_zero (by omega)]; simp
  have hFe : ∀ s, ∫ t in Set.Ioo (0 : ℝ) 1, F s t = W p r s * gfun p (s + 1) := fun s => by
    simp only [hF]; rw [integral_const_mul]; rfl
  have hsec := (W_second h0 h1 r).summable
  have hFs : Summable fun s => ∫ t in Set.Ioo (0 : ℝ) 1, ‖F s t‖ := by
    refine Summable.of_nonneg_of_le (fun s => integral_nonneg fun t => norm_nonneg _) (fun s => ?_)
      (hsec.mul_left (5 / (1 - p)))
    have hw := W_nonneg h0 h1 r s
    calc ∫ t in Set.Ioo (0 : ℝ) 1, ‖F s t‖ ≤
          ∫ _t in Set.Ioo (0 : ℝ) 1, W p r s * (5 / (1 - p) * ((s + 1 : ℕ) : ℝ) ^ 2) := by
          refine setIntegral_mono_on (hFi s).norm (integrable_const _) measurableSet_Ioo fun t ht => ?_
          rw [hF, norm_mul, Real.norm_of_nonneg hw]
          exact mul_le_mul_of_nonneg_left (Nn_div_bound h0 h1 ht (s + 1)) hw
      _ = W p r s * (5 / (1 - p) * ((s + 1 : ℕ) : ℝ) ^ 2) := by simp
      _ ≤ _ := by
          have : ((s + 1 : ℕ) : ℝ) ^ 2 ≤ ((s + 1 : ℕ) : ℝ) * ((s + 2 : ℕ) : ℝ) := by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) s]
          have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ W p r s * (5 / (1 - p)))
          linarith
  have hGs : Summable fun s => ∫ t in Set.Ioo (0 : ℝ) 1, ‖G s t‖ := by
    have hn : ∀ s, ∫ t in Set.Ioo (0 : ℝ) 1, ‖G s t‖ = W p r s * Real.log (s.choose r) := by
      intro s
      rw [← hGe s]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have hu : 0 ≤ 1 - t := by linarith [ht.2]
      have hu1 : 1 - t ≤ 1 := by linarith [ht.1]
      exact Real.norm_of_nonneg (mul_nonneg (W_nonneg h0 h1 r s) (div_nonneg
        (mul_nonneg (sub_nonneg.2 (pow_le_one₀ hu hu1)) (sub_nonneg.2 (pow_le_one₀ hu hu1)))
        (den_pos ht).le))
    simp_rw [hn]
    refine Summable.of_nonneg_of_le (fun s => mul_nonneg (W_nonneg h0 h1 r s)
      (Real.log_natCast_nonneg _)) (fun s => ?_) hsec
    apply mul_le_mul_of_nonneg_left _ (W_nonneg h0 h1 r s)
    rcases Nat.eq_zero_or_pos (s.choose r) with hz | hz
    · rw [hz]; simp; positivity
    · have h2 : ((s.choose r : ℕ) : ℝ) ≤ 2 ^ s := by exact_mod_cast Nat.choose_le_two_pow s r
      have h3 := Real.log_le_log (by exact_mod_cast hz) h2
      rw [Real.log_pow] at h3
      have := Real.log_two_lt_d9
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) s, Real.log_pos one_lt_two]
  have H1 := hasSum_integral_of_summable_integral_norm hFi hFs
  have H2 := hasSum_integral_of_summable_integral_norm hGi hGs
  have e : ∫ t in Set.Ioo (0 : ℝ) 1, ∑' s, F s t = ∫ t in Set.Ioo (0 : ℝ) 1, ∑' s, G s t := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have := point_sums h0 h1 r ht
    exact this.1.tsum_eq.trans this.2.tsum_eq.symm
  rw [e] at H1
  simp_rw [hFe] at H1
  simp_rw [hGe] at H2
  exact ⟨_, H2, H1⟩

end InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity
