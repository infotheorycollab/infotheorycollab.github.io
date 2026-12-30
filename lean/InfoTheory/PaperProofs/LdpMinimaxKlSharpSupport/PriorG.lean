import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.StairLimit
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm

/-!
# Scalar posterior-loss functional and count experiments
-/

open scoped BigOperators ENNReal NNReal
open Set Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {J : Type*} [Fintype J]

lemma phi_eq_log {h v : ℝ} (hh : 0 ≤ h) (hv : 0 < v) :
    phi h v = h * Real.log h - h * Real.log v - h + v := by
  rcases hh.eq_or_lt with h0 | h0
  · rw [← h0, phi_zero]; ring
  · rw [phi_of_pos h0, Real.log_div h0.ne' hv.ne']; ring

/-- `min_v Σ_j a_j φ(h_j, v)` in closed form, for nonnegative weights `a`. -/
noncomputable def gG (h a : J → ℝ) : ℝ :=
  ∑ j, a j * (h j * Real.log (h j)) -
    ((∑ j, a j * h j) * Real.log (∑ j, a j * h j) - (∑ j, a j * h j) * Real.log (∑ j, a j))

lemma sum_phi_eq {h a : J → ℝ} (hh : ∀ j, 0 ≤ h j) {v : ℝ} (hv : 0 < v) :
    ∑ j, a j * phi (h j) v = ∑ j, a j * (h j * Real.log (h j)) - (∑ j, a j * h j) * Real.log v -
      (∑ j, a j * h j) + (∑ j, a j) * v := by
  simp only [phi_eq_log (hh _) hv]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma gG_le {h a : J → ℝ} (hh : ∀ j, 0 ≤ h j) (ha : ∀ j, 0 ≤ a j) {v : ℝ} (hv : 0 < v) :
    gG h a ≤ ∑ j, a j * phi (h j) v := by
  rw [sum_phi_eq hh hv, gG]
  set S := ∑ j, a j * h j
  set D := ∑ j, a j
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (hh j)
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => ha j
  rcases hD.eq_or_lt with h0 | h0
  · have hz : ∀ j, a j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ha j).mp h0.symm j (Finset.mem_univ j)
    have hS0 : S = 0 := Finset.sum_eq_zero fun j _ => by rw [hz, zero_mul]
    rw [hS0, ← h0]; simp
  · have h1 := phi_nonneg hS (mul_pos h0 hv)
    rw [phi_eq_log hS (mul_pos h0 hv), Real.log_mul h0.ne' hv.ne'] at h1
    linarith

lemma gG_ge {h a : J → ℝ} (hh : ∀ j, 0 ≤ h j) (ha : ∀ j, 0 ≤ a j) {η : ℝ} (hη : 0 < η) :
    ∑ j, a j * phi (h j) ((∑ j, a j * h j) / (∑ j, a j) + η) ≤ gG h a + (∑ j, a j) * η := by
  have hS : 0 ≤ ∑ j, a j * h j := Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (hh j)
  have hD : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ => ha j
  have hv : 0 < (∑ j, a j * h j) / (∑ j, a j) + η := by positivity
  rw [sum_phi_eq hh hv, gG]
  set S := ∑ j, a j * h j
  set D := ∑ j, a j
  rcases hD.eq_or_lt with h0 | h0
  · have hz : ∀ j, a j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ha j).mp h0.symm j (Finset.mem_univ j)
    have hS0 : S = 0 := Finset.sum_eq_zero fun j _ => by rw [hz, zero_mul]
    rw [hS0, ← h0]; simp
  · have h2 : D * (S / D + η) = S + D * η := by field_simp
    rw [h2]
    rcases hS.eq_or_lt with h1 | h1
    · rw [← h1]; simp
    · have h3 : Real.log (S / D) ≤ Real.log (S / D + η) :=
        Real.log_le_log (div_pos h1 h0) (by linarith)
      rw [Real.log_div h1.ne' h0.ne'] at h3
      have := mul_le_mul_of_nonneg_left h3 hS
      linarith

lemma gG_nonneg {h a : J → ℝ} (hh : ∀ j, 0 ≤ h j) (ha : ∀ j, 0 ≤ a j) : 0 ≤ gG h a := by
  have hS : 0 ≤ ∑ j, a j * h j := Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (hh j)
  have hD : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ => ha j
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hη : 0 < ε / (∑ j, a j + 1) := by positivity
  refine le_trans ?_ ((gG_ge hh ha hη).trans ?_)
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (phi_nonneg (hh j) (by positivity))
  · have : (∑ j, a j) * (ε / (∑ j, a j + 1)) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith
    linarith

lemma gG_zero (h : J → ℝ) : gG h (fun _ => 0) = 0 := by simp [gG]

lemma sum_zero_of_mass {h a : J → ℝ} (ha : ∀ j, 0 ≤ a j) (h0 : ∑ j, a j = 0) : ∀ j, a j = 0 :=
  fun j => (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ha j).mp h0 j (Finset.mem_univ j)

lemma gG_smul (h : J → ℝ) {a : J → ℝ} (ha : ∀ j, 0 ≤ a j) {c : ℝ} (hc : 0 ≤ c) :
    gG h (fun j => c * a j) = c * gG h a := by
  rcases hc.eq_or_lt with h0 | h0
  · subst h0; simp [gG]
  by_cases hD : ∑ j, a j = 0
  · have hz := sum_zero_of_mass (h := h) ha hD
    have e : a = fun _ => 0 := funext hz
    rw [e, gG_zero]; simp [gG_zero]
  · unfold gG
    have e1 : ∑ j, c * a j * h j = c * ∑ j, a j * h j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ j, c * a j = c * ∑ j, a j := by rw [Finset.mul_sum]
    have e3 : ∑ j, c * a j * (h j * Real.log (h j)) = c * ∑ j, a j * (h j * Real.log (h j)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2, e3]
    set S := ∑ j, a j * h j
    by_cases hS : S = 0
    · rw [hS]; simp
    · rw [Real.log_mul h0.ne' hS, Real.log_mul h0.ne' hD]; ring

/-- Lower semicontinuity of the posterior loss in the joint weights. -/
lemma gG_lsc {h : J → ℝ} (hh : ∀ j, 0 ≤ h j) {a : ℕ → J → ℝ} {a₀ : J → ℝ} (ha₀ : ∀ j, 0 ≤ a₀ j)
    (hlim : ∀ j, Tendsto (fun n => a n j) atTop (𝓝 (a₀ j))) :
    ENNReal.ofReal (gG h a₀) ≤ liminf (fun n => ENNReal.ofReal (gG h (a n))) atTop := by
  by_cases hD : ∑ j, a₀ j = 0
  · have e : a₀ = fun _ => 0 := funext (sum_zero_of_mass (h := h) ha₀ hD)
    rw [e, gG_zero, ENNReal.ofReal_zero]; exact bot_le
  · have hS : Tendsto (fun n => ∑ j, a n j * h j) atTop (𝓝 (∑ j, a₀ j * h j)) :=
      tendsto_finsetSum _ fun j _ => (hlim j).mul_const _
    have hDt : Tendsto (fun n => ∑ j, a n j) atTop (𝓝 (∑ j, a₀ j)) := tendsto_finsetSum _ fun j _ => hlim j
    have h1 : Tendsto (fun n => gG h (a n)) atTop (𝓝 (gG h a₀)) := by
      unfold gG
      refine Tendsto.sub (tendsto_finsetSum _ fun j _ => (hlim j).mul_const _) (Tendsto.sub ?_ ?_)
      · exact (Real.continuous_mul_log.tendsto _).comp hS
      · exact hS.mul ((Real.continuousAt_log hD).tendsto.comp hDt)
    exact ((ENNReal.continuous_ofReal.tendsto _).comp h1).liminf_eq.ge

/-- Relation with the exponential-weight functional. -/
lemma gG_eq_gF {ι : Type*} [Unique ι] [Fintype ι] {w : J → ℝ} (h : J → ℝ) (l : J → ℝ) :
    gG h (fun j => w j * Real.exp (l j)) = gF w (fun j (_ : ι) => h j) l := by
  unfold gG gF gS gD
  symm
  exact Fintype.sum_unique (M := ℝ) (ι := ι) _

/-- Total mass of the average posterior loss with the near-optimal rule. -/
lemma sum_w_ofReal {w : J → ℝ≥0} {f : J → ℝ} (hf : ∀ j, 0 ≤ f j) :
    ∑ j, (w j : ℝ≥0∞) * ENNReal.ofReal (f j) = ENNReal.ofReal (∑ j, (w j : ℝ) * f j) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (w j).coe_nonneg (hf j)]
  exact Finset.sum_congr rfl fun j _ => by rw [ENNReal.ofReal_mul (w j).coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-! ### Laws on `ℕ` -/

/-- Bayes risk on a countable experiment is at most the summed posterior loss. -/
theorem bayes_le_tsum_gG {ι : Type*} [Unique ι] [Fintype ι] {P : J → Measure ℕ} {g : J → ℕ → ℝ} (hg : ∀ j m, 0 ≤ g j m)
    (hP : ∀ j m, P j {m} = ENNReal.ofReal (g j m)) (hprob : ∀ j, IsProbabilityMeasure (P j))
    {h : J → ℝ} (hh : ∀ j, 0 ≤ h j) (w : J → ℝ≥0) (hw : ∑ j, w j = 1) :
    bayes P (fun j (_ : ι) => h j) w ≤ ∑' m, ENNReal.ofReal (gG h fun j => w j * g j m) := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hηr : (0:ℝ) < η := hη
  let a : ℕ → J → ℝ := fun m j => w j * g j m
  have ha : ∀ m j, 0 ≤ a m j := fun m j => mul_nonneg (w j).coe_nonneg (hg j m)
  let u : ℕ → ℝ := fun m => (∑ j, a m j * h j) / (∑ j, a m j) + η
  have hu : ∀ m, 0 < u m := fun m => by
    have h1 : 0 ≤ (∑ j, a m j * h j) / (∑ j, a m j) :=
      div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (ha m j) (hh j)) (Finset.sum_nonneg fun j _ => ha m j)
    simp only [u]; linarith
  let v : Rule ℕ ι := ⟨fun m _ => u m, measurable_from_top, fun m _ => hu m⟩
  refine (bayes_le v).trans ?_
  have h1 : ∀ j, mRisk (P j) (fun _ : ι => h j) v.1 = ∑' m, ENNReal.ofReal (phi (h j) (u m) * g j m) := by
    intro j
    rw [mRisk, lintegral_countable']
    refine tsum_congr fun m => ?_
    rw [hP, loss, Fintype.sum_unique, ENNReal.ofReal_mul (phi_nonneg (hh j) (hu m))]
  simp only [h1]
  have hmass : ∀ j, ∑' m, ENNReal.ofReal (g j m) = 1 := fun j => by
    have := (hprob j).measure_univ
    rw [← this, ← lintegral_one, lintegral_countable']
    exact tsum_congr fun m => by rw [hP, one_mul]
  calc ∑ j, (w j : ℝ≥0∞) * ∑' m, ENNReal.ofReal (phi (h j) (u m) * g j m)
      = ∑' m, ENNReal.ofReal (∑ j, a m j * phi (h j) (u m)) := by
        simp only [← ENNReal.tsum_mul_left]
        rw [← Summable.tsum_finsetSum fun j _ => ENNReal.summable]
        refine tsum_congr fun m => ?_
        rw [sum_w_ofReal fun j => mul_nonneg (phi_nonneg (hh j) (hu m)) (hg j m)]
        congr 1; exact Finset.sum_congr rfl fun j _ => by simp only [a]; ring
    _ ≤ ∑' m, (ENNReal.ofReal (gG h (a m)) + ENNReal.ofReal (∑ j, a m j) * η) := by
        refine ENNReal.tsum_le_tsum fun m => ?_
        have h2 := gG_ge hh (ha m) hηr
        refine (ENNReal.ofReal_le_ofReal h2).trans ?_
        rw [ENNReal.ofReal_add (gG_nonneg hh (ha m)) (mul_nonneg (Finset.sum_nonneg fun j _ => ha m j) hηr.le),
          ENNReal.ofReal_mul (Finset.sum_nonneg fun j _ => ha m j), ENNReal.ofReal_coe_nnreal]
    _ = _ := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
        have h3 : ∑' m, ENNReal.ofReal (∑ j, a m j) = 1 := by
          have h4 : ∀ m, ENNReal.ofReal (∑ j, a m j) = ∑ j, (w j : ℝ≥0∞) * ENNReal.ofReal (g j m) := fun m =>
            (sum_w_ofReal fun j => hg j m).symm
          simp only [h4]
          rw [Summable.tsum_finsetSum fun j _ => ENNReal.summable]
          simp only [ENNReal.tsum_mul_left, hmass, mul_one]
          rw [← ENNReal.coe_finsetSum, hw]; rfl
        rw [h3, one_mul]

/-- Fatou's lemma for sums. -/
lemma tsum_liminf_le (f : ℕ → ℕ → ℝ≥0∞) :
    ∑' m, liminf (fun n => f n m) atTop ≤ liminf (fun n => ∑' m, f n m) atTop := by
  have := lintegral_liminf_le (μ := (Measure.count : Measure ℕ)) (u := (atTop : Filter ℕ)) (f := fun n (m : ℕ) => f n m)
    fun n => measurable_from_top
  simpa only [lintegral_count] using this

/-! ### Binomial expectations -/

/-- Binomial point mass. -/
def binP (n : ℕ) (q : ℝ) (m : ℕ) : ℝ := (n.choose m : ℝ) * q ^ m * (1 - q) ^ (n - m)

lemma binP_nonneg {n : ℕ} {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (m : ℕ) : 0 ≤ binP n q m :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _)) (pow_nonneg (sub_nonneg.mpr h1) _)

lemma binP_zero {n m : ℕ} (q : ℝ) (h : n < m) : binP n q m = 0 := by
  unfold binP; rw [Nat.choose_eq_zero_of_lt h]; simp

/-- Binomial expectation. -/
def binE (n : ℕ) (q : ℝ) (f : ℕ → ℝ) : ℝ := ∑ m ∈ Finset.range (n + 1), binP n q m * f m

lemma binE_succ (n : ℕ) (q : ℝ) (f : ℕ → ℝ) :
    binE (n + 1) q f = q * binE n q (fun m => f (m + 1)) + (1 - q) * binE n q f := by
  have h1 : ∀ m ∈ Finset.range (n + 1), binP (n + 1) q (m + 1) * f (m + 1) =
      q * (binP n q m * f (m + 1)) + (1 - q) * (binP n q (m + 1) * f (m + 1)) := by
    intro m hm
    have hm' : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    unfold binP
    rw [Nat.choose_succ_succ, Nat.cast_add, show n + 1 - (m + 1) = n - m by omega]
    rcases Nat.lt_or_ge m n with h | h
    · rw [show n - m = (n - (m + 1)) + 1 by omega]; ring
    · have : m = n := le_antisymm hm' h
      subst this; rw [Nat.choose_succ_self]; simp; ring
  have h2 : (1 - q) * binE n q f = (1 - q) * (binP n q 0 * f 0) +
      ∑ m ∈ Finset.range (n + 1), (1 - q) * (binP n q (m + 1) * f (m + 1)) := by
    unfold binE
    rw [Finset.sum_range_succ' (fun m => binP n q m * f m) n, Finset.sum_range_succ _ n, binP_zero q (Nat.lt_succ_self n),
      zero_mul, mul_zero, add_zero, ← Finset.mul_sum]
    ring
  unfold binE at h2 ⊢
  rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_congr rfl h1, Finset.sum_add_distrib, h2, Finset.mul_sum]
  have h3 : binP (n + 1) q 0 = (1 - q) * binP n q 0 := by unfold binP; simp [pow_succ]; ring
  rw [h3]; ring

/-- The number of occurrences of a letter is binomial. -/
lemma EE_count {α : Type*} [Fintype α] [DecidableEq α] {q : α → ℝ} (hq : ∑ a, q a = 1) (i : α) :
    ∀ (n : ℕ) (f : ℕ → ℝ), EE q n (fun y => f (∑ r, if y r = i then 1 else 0)) = binE n (q i) f
  | 0, f => by simp [EE, binE, binP]
  | n + 1, f => by
    rw [EE_succ, binE_succ, ← EE_count hq i n f, ← EE_count hq i n fun m => f (m + 1)]
    have h1 : ∀ a, EE q n (fun y => f (∑ r, if (Fin.cons a y : Fin (n + 1) → α) r = i then 1 else 0)) =
        if a = i then EE q n (fun y => f ((∑ r, if y r = i then 1 else 0) + 1))
        else EE q n (fun y => f (∑ r, if y r = i then 1 else 0)) := by
      intro a
      split_ifs with h
      · congr 1; funext y; rw [Fin.sum_univ_succ]; simp [h, add_comm]
      · congr 1; funext y; rw [Fin.sum_univ_succ]; simp [h]
    simp only [h1]
    set A := EE q n (fun y => f ((∑ r, if y r = i then 1 else 0) + 1))
    set B := EE q n (fun y => f (∑ r, if y r = i then 1 else 0))
    have h2 : ∀ a, (q a * if a = i then A else B) = q a * B + (if a = i then q a * (A - B) else 0) := by
      intro a; split_ifs <;> ring
    simp only [h2]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hq, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
    ring

/-- Poisson point mass. -/
noncomputable def poiP (r : ℝ) (m : ℕ) : ℝ := Real.exp (-r) * r ^ m / m.factorial

lemma poiP_nonneg {r : ℝ} (hr : 0 ≤ r) (m : ℕ) : 0 ≤ poiP r m := by unfold poiP; positivity

/-- **Poisson limit** along a general sequence of sample sizes. -/
theorem binP_tendsto {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {q : ℕ → ℝ} {r : ℝ}
    (hq : Tendsto (fun j => (N j : ℝ) * q j) atTop (𝓝 r)) (m : ℕ) :
    Tendsto (fun j => binP (N j) (q j) m) atTop (𝓝 (poiP r m)) := by
  have hNr : Tendsto (fun j => (N j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hq0 : Tendsto q atTop (𝓝 0) := by
    have h1 := (tendsto_inv_atTop_zero.comp hNr).mul hq
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hNr.eventually_gt_atTop 0] with j hj
    simp only [Function.comp]; rw [← mul_assoc, inv_mul_cancel₀ hj.ne', one_mul]
  have h1 : Tendsto (fun j => ((N j).choose m : ℝ) * q j ^ m) atTop (𝓝 (r ^ m / m.factorial)) := by
    have he := ((isEquivalent_choose m).comp_tendsto hN).mul (Asymptotics.IsEquivalent.refl (u := fun j => q j ^ m) (l := atTop))
    refine (Asymptotics.IsEquivalent.tendsto_nhds_iff he).mpr ?_
    have := (hq.pow m).div_const (m.factorial : ℝ)
    refine this.congr fun j => ?_
    simp only [Pi.mul_apply, Function.comp, mul_pow]; ring
  have h2 : Tendsto (fun j => (1 - q j) ^ N j) atTop (𝓝 (Real.exp (-r))) := by
    have h3 := tendsto_one_add_pow_exp' hN (g := fun j => ((-q j : ℝ) : ℂ)) (t := ((-r : ℝ) : ℂ)) (by
      have h4 := (Complex.continuous_ofReal.tendsto _).comp hq.neg
      refine h4.congr fun j => ?_
      simp)
    have h5 := (Complex.continuous_re.tendsto _).comp h3
    rw [← Complex.ofReal_exp, Complex.ofReal_re] at h5
    refine h5.congr fun j => ?_
    simp only [Function.comp]
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_pow, Complex.ofReal_re, ← sub_eq_add_neg]
  have h3 : Tendsto (fun j => ((1 - q j) ^ m)⁻¹) atTop (𝓝 1) := by
    have := ((hq0.const_sub 1).pow m).inv₀ (by simp)
    simpa using this
  have h4 := (h1.mul h2).mul h3
  rw [mul_one] at h4
  have h5 : r ^ m / m.factorial * Real.exp (-r) = poiP r m := by unfold poiP; ring
  rw [h5] at h4
  refine h4.congr' ?_
  have hlt : ∀ᶠ j in atTop, q j < 1 := hq0.eventually_lt_const one_pos
  filter_upwards [hN.eventually_ge_atTop m, hlt] with j hj hj1
  unfold binP
  rw [pow_sub₀ _ (by linarith : 1 - q j ≠ 0) hj]; ring

/-- The binomial Bayes functional. -/
noncomputable def binG (n : ℕ) (q : J → ℝ) (h w : J → ℝ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), gG h fun j => w j * binP n (q j) m

/-- Fatou bound: binomial Bayes risks dominate the Poisson one in the limit. -/
theorem poisson_le_liminf_binG {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {q : ℕ → J → ℝ} {r : J → ℝ}
    (hr : ∀ j, 0 ≤ r j) (hq0 : ∀ i j, 0 ≤ q i j) (hq1 : ∀ i j, q i j ≤ 1)
    (hq : ∀ j, Tendsto (fun i => (N i : ℝ) * q i j) atTop (𝓝 (r j))) {h : J → ℝ} (hh : ∀ j, 0 ≤ h j) (w : J → ℝ≥0) :
    ∑' m, ENNReal.ofReal (gG h fun j => w j * poiP (r j) m) ≤
      liminf (fun i => ENNReal.ofReal (binG (N i) (q i) h fun j => w j)) atTop := by
  have h1 : ∀ i, ENNReal.ofReal (binG (N i) (q i) h fun j => w j) =
      ∑' m, ENNReal.ofReal (gG h fun j => w j * binP (N i) (q i j) m) := by
    intro i
    rw [tsum_eq_sum (s := Finset.range (N i + 1)), binG, ENNReal.ofReal_sum_of_nonneg]
    · exact fun m _ => gG_nonneg hh fun j => mul_nonneg (w j).coe_nonneg (binP_nonneg (hq0 i j) (hq1 i j) m)
    · intro m hm
      have hlt : N i < m := by simpa [Nat.lt_succ_iff] using hm
      simp only [binP_zero _ hlt, mul_zero, gG_zero, ENNReal.ofReal_zero]
  simp only [h1]
  refine le_trans (ENNReal.tsum_le_tsum fun m => ?_) (tsum_liminf_le _)
  exact gG_lsc hh (fun j => mul_nonneg (w j).coe_nonneg (poiP_nonneg (hr j) m)) fun j =>
    (binP_tendsto hN (hq j) m).const_mul _

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
