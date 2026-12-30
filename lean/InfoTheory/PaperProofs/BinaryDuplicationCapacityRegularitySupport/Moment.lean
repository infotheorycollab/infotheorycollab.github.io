import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.Topology.Algebra.Polynomial

/-! # Completely monotone sequences and the Hausdorff moment theorem -/

open scoped BigOperators
open Finset Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity

/-- Backward difference `f(s) - f(s+1)`. -/
def nab (f : ℕ → ℝ) (s : ℕ) : ℝ := f s - f (s + 1)

/-- Complete monotonicity. -/
def CM (f : ℕ → ℝ) : Prop := ∀ j s, 0 ≤ nab^[j] f s

/-- Complete monotonicity up to a finite horizon. -/
def HM : ℕ → (ℕ → ℝ) → Prop
  | 0, f => 0 ≤ f 0
  | H + 1, f => (∀ s ≤ H + 1, 0 ≤ f s) ∧ HM H (nab f)

lemma HM.nonneg {H : ℕ} {f : ℕ → ℝ} (h : HM H f) {s : ℕ} (hs : s ≤ H) : 0 ≤ f s := by
  cases H with
  | zero => obtain rfl : s = 0 := by omega
            exact h
  | succ H => exact h.1 s hs

lemma HM.pred {H : ℕ} : ∀ {f : ℕ → ℝ}, HM (H + 1) f → HM H f := by
  induction H with
  | zero => intro f h; exact h.1 0 (by omega)
  | succ H ih => intro f h; exact ⟨fun s hs => h.1 s (by omega), ih h.2⟩

lemma HM.shift {H : ℕ} : ∀ {f : ℕ → ℝ}, HM (H + 1) f → HM H (fun s => f (s + 1)) := by
  induction H with
  | zero => intro f h; exact h.1 1 (by omega)
  | succ H ih =>
    intro f h
    exact ⟨fun s hs => h.1 (s + 1) (by omega), ih (f := nab f) h.2⟩

lemma HM.add {H : ℕ} : ∀ {f g : ℕ → ℝ}, HM H f → HM H g → HM H (fun s => f s + g s) := by
  induction H with
  | zero => intro f g hf hg; exact add_nonneg hf hg
  | succ H ih =>
    intro f g hf hg
    refine ⟨fun s hs => add_nonneg (hf.1 s hs) (hg.1 s hs), ?_⟩
    have : nab (fun s => f s + g s) = fun s => nab f s + nab g s := by
      funext s; unfold nab; ring
    rw [this]; exact ih hf.2 hg.2

lemma HM.mul {H : ℕ} : ∀ {f g : ℕ → ℝ}, HM H f → HM H g → HM H (fun s => f s * g s) := by
  induction H with
  | zero => intro f g hf hg; exact mul_nonneg hf hg
  | succ H ih =>
    intro f g hf hg
    refine ⟨fun s hs => mul_nonneg (hf.1 s hs) (hg.1 s hs), ?_⟩
    have : nab (fun s => f s * g s) = fun s => f s * nab g s + g (s + 1) * nab f s := by
      funext s; unfold nab; ring
    rw [this]; exact (ih hf.pred hg.2).add (ih hg.shift hf.2)

lemma HM.const {c : ℝ} (hc : 0 ≤ c) (H : ℕ) : HM H (fun _ => c) := by
  induction H generalizing c with
  | zero => exact hc
  | succ H ih =>
    refine ⟨fun _ _ => hc, ?_⟩
    have : nab (fun _ => c) = fun _ => (0 : ℝ) := by funext s; simp [nab]
    rw [this]; exact ih le_rfl

lemma HM.pow {H : ℕ} {f : ℕ → ℝ} (hf : HM H f) (n : ℕ) : HM H (fun s => f s ^ n) := by
  induction n with
  | zero => simpa using HM.const zero_le_one H
  | succ n ih => simpa only [pow_succ] using ih.mul hf

lemma HM.lim {H : ℕ} : ∀ {F : ℕ → ℕ → ℝ} {f : ℕ → ℝ}, (∀ᶠ n in atTop, HM H (F n)) →
    (∀ s, Tendsto (fun n => F n s) atTop (𝓝 (f s))) → HM H f := by
  induction H with
  | zero => intro F f h hl; exact ge_of_tendsto (hl 0) h
  | succ H ih =>
    intro F f h hl
    exact ⟨fun s hs => ge_of_tendsto (hl s) (h.mono fun n hn => hn.1 s hs),
      ih (F := fun n => nab (F n)) (h.mono fun n hn => hn.2) fun s => (hl s).sub (hl (s + 1))⟩

lemma CM.nab {f : ℕ → ℝ} (h : CM f) : CM (nab f) := fun j s => h (j + 1) s

lemma CM.hm {f : ℕ → ℝ} (h : CM f) (H : ℕ) : HM H f := by
  induction H generalizing f with
  | zero => exact h 0 0
  | succ H ih => exact ⟨fun s _ => h 0 s, ih h.nab⟩

lemma HM.iter {j : ℕ} : ∀ {H s : ℕ} {f : ℕ → ℝ}, HM H f → j + s ≤ H →
    0 ≤ InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity.nab^[j] f s := by
  induction j with
  | zero => intro H s f h hs; exact h.nonneg (by omega)
  | succ j ih =>
    intro H s f h hs
    obtain ⟨H, rfl⟩ : ∃ K, H = K + 1 := ⟨H - 1, by omega⟩
    exact ih h.2 (by omega)

/-- If the decrement of `b` is completely monotone then so is `e^b`. -/
theorem CM.exp {b : ℕ → ℝ} (h : CM (InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity.nab b)) :
    CM (fun s => Real.exp (b s)) := by
  have key : ∀ H, HM H (fun s => Real.exp (b s)) := by
    intro H
    refine HM.lim (F := fun n s => (1 + b s / n) ^ n) ?_
      fun s => Real.tendsto_one_add_div_pow_exp (b s)
    have hpos : ∀ᶠ n : ℕ in atTop, ∀ s ∈ range (H + 1), 0 ≤ 1 + b s / n := by
      rw [Filter.eventually_all_finset]
      intro s _
      have : Tendsto (fun n : ℕ => 1 + b s / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (b s))
      exact (this.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1 + 0))).mono fun n hn => hn.le
    filter_upwards [hpos] with n hn
    apply HM.pow
    cases H with
    | zero => exact hn 0 (by simp)
    | succ H =>
      refine ⟨fun s hs => hn s (by simp; omega), ?_⟩
      have : InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity.nab
          (fun s => 1 + b s / (n : ℝ)) = fun s => (n : ℝ)⁻¹ *
          InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity.nab b s := by
        funext s
        unfold InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity.nab; ring
      rw [this]
      exact (HM.const (by positivity) H).mul (h.hm H)
  exact fun j s => (key (j + s)).iter le_rfl

/-! ### Hausdorff's theorem -/

open Polynomial in
/-- The moment functional on polynomials. -/
noncomputable def Lm (m : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ := Polynomial.lsum fun k => m k • LinearMap.id

open Polynomial in
lemma Lm_X (m : ℕ → ℝ) (k : ℕ) : Lm m (X ^ k) = m k := by
  rw [Lm, Polynomial.lsum_apply, ← Polynomial.monomial_one_right_eq_X_pow,
    Polynomial.sum_monomial_index] <;> simp

open Polynomial in
lemma Lm_nab (m : ℕ → ℝ) (j k : ℕ) : Lm m (X ^ k * (1 - X) ^ j) = nab^[j] m k := by
  induction j generalizing k m with
  | zero => simp [Lm_X]
  | succ j ih =>
    rw [Function.iterate_succ_apply', nab, ← ih m k, ← ih m (k + 1), ← map_sub]
    congr 1; ring

/-- The rescaled falling-factorial test function. -/
noncomputable def phi (n k : ℕ) (x : ℝ) : ℝ := ∏ i ∈ range k, (n * x - i) / ((n : ℝ) - i)

lemma phi_close {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : 2 * k ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |phi n k x - x ^ k| ≤ 2 * (k : ℝ) ^ 2 / n := by
  obtain ⟨x0, x1⟩ := hx
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  induction k with
  | zero => simp [phi]
  | succ k ih =>
    have hkn : 2 * ((k : ℝ) + 1) ≤ n := by exact_mod_cast hk
    have hk0 := Nat.cast_nonneg (α := ℝ) k
    have hd : 0 < (n : ℝ) - k := by linarith
    have ih := ih (by omega)
    set r := ((n : ℝ) * x - k) / ((n : ℝ) - k) with hr
    have e : phi n (k + 1) x - x ^ (k + 1) = (phi n k x - x ^ k) * r + x ^ k * (r - x) := by
      unfold phi; rw [prod_range_succ]; ring
    have r1 : |r| ≤ 1 := by
      rw [abs_le, hr]; constructor
      · rw [le_div_iff₀ hd]; nlinarith
      · rw [div_le_one hd]; nlinarith
    have r2 : |r - x| ≤ 2 * k / n := by
      have : r - x = -(k * (1 - x) / ((n : ℝ) - k)) := by rw [hr]; field_simp; ring
      rw [this, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg hk0 (by linarith)) hd.le),
        div_le_div_iff₀ hd hn']
      nlinarith [mul_nonneg hk0 x0, mul_nonneg (mul_nonneg hk0 x0) hn'.le]
    rw [e]
    calc _ ≤ |phi n k x - x ^ k| * |r| + |x ^ k| * |r - x| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 2 * (k : ℝ) ^ 2 / n * 1 + 1 * (2 * k / n) := by
          apply add_le_add
          · exact mul_le_mul ih r1 (abs_nonneg _) (by positivity)
          · apply mul_le_mul _ r2 (abs_nonneg _) zero_le_one
            rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ x0 x1
      _ ≤ _ := by
          rw [mul_one, one_mul, ← add_div]; push_cast
          gcongr; nlinarith

/-- Bernstein weights. -/
noncomputable def bw (m : ℕ → ℝ) (n j : ℕ) : ℝ := (n.choose j : ℝ) * nab^[n - j] m j

lemma phi_node {n k j : ℕ} (hkn : k ≤ n) (hjn : j ≤ n) (hn : 0 < n) :
    (n.choose k : ℝ) * phi n k ((j : ℝ) / n) = (j.choose k : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  induction k with
  | zero => simp [phi]
  | succ k ih =>
    have ih := ih (by omega)
    have hd : (n : ℝ) - k ≠ 0 := by
      have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
      linarith
    have e1 : (n.choose (k + 1) : ℝ) * (k + 1) = n.choose k * ((n : ℝ) - k) := by
      have := Nat.choose_succ_right_eq n k
      have h2 : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub (by omega)
      rw [← h2]; exact_mod_cast this
    have e2 : (j.choose (k + 1) : ℝ) * (k + 1) = j.choose k * ((j : ℝ) - k) := by
      have := Nat.choose_succ_right_eq j k
      rcases le_or_gt k j with h | h
      · rw [← Nat.cast_sub h]; exact_mod_cast this
      · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    apply mul_right_cancel₀ hk1
    rw [e2, ← ih]
    have e3 : phi n (k + 1) ((j : ℝ) / n) = phi n k ((j : ℝ) / n) * (((j : ℝ) - k) / ((n : ℝ) - k)) := by
      unfold phi; rw [prod_range_succ]; congr 2; field_simp
    rw [e3]
    calc _ = ((n.choose (k + 1) : ℝ) * (k + 1)) * phi n k ((j : ℝ) / n) *
          (((j : ℝ) - k) / ((n : ℝ) - k)) := by ring
      _ = _ := by rw [e1]; field_simp

open Polynomial in
/-- Exactness of the weights on the falling-factorial tests. -/
lemma bw_sum (m : ℕ → ℝ) {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    ∑ j ∈ range (n + 1), bw m n j * phi n k ((j : ℝ) / n) = m k := by
  have hc : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
  apply mul_left_cancel₀ hc
  have e1 : (n.choose k : ℝ) * ∑ j ∈ range (n + 1), bw m n j * phi n k ((j : ℝ) / n) =
      ∑ j ∈ range (n + 1), ((n.choose j * j.choose k : ℕ) : ℝ) * nab^[n - j] m j := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have := phi_node hkn (by simpa [Nat.lt_succ_iff] using hj : j ≤ n) hn
    push_cast; rw [← this, bw]; ring
  have e2 : ∑ j ∈ range (n + 1), ((n.choose j * j.choose k : ℕ) : ℝ) * nab^[n - j] m j =
      ∑ i ∈ range (n - k + 1), ((n.choose k * (n - k).choose i : ℕ) : ℝ) *
        nab^[n - k - i] m (k + i) := by
    rw [show n + 1 = k + (n - k + 1) by omega, sum_range_add, sum_eq_zero, zero_add]
    · refine sum_congr rfl fun i hi => ?_
      have hi : i ≤ n - k := by simpa [Nat.lt_succ_iff] using hi
      have := Nat.choose_mul (n := n) (k := k + i) (s := k) (by omega)
      rw [this, Nat.add_sub_cancel_left, Nat.sub_sub]
    · intro j hj
      rw [Nat.choose_eq_zero_of_lt (mem_range.1 hj)]; simp
  rw [e1, e2]
  have e3 : ∑ i ∈ range (n - k + 1), ((n.choose k * (n - k).choose i : ℕ) : ℝ) *
      nab^[n - k - i] m (k + i) = (n.choose k : ℝ) * Lm m (X ^ k * (X + (1 - X)) ^ (n - k)) := by
    rw [add_pow, mul_sum, map_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have : (X : ℝ[X]) ^ k * (X ^ i * (1 - X) ^ (n - k - i) * ((n - k).choose i : ℝ[X])) =
        ((n - k).choose i : ℝ) • (X ^ (k + i) * (1 - X) ^ (n - k - i)) := by
      rw [Polynomial.smul_eq_C_mul, Polynomial.C_eq_natCast]; ring
    rw [this, map_smul, Lm_nab, smul_eq_mul]; push_cast; ring
  rw [e3, add_sub_cancel, one_pow, mul_one, Lm_X]

/-- **Hausdorff moment theorem.** -/
theorem hausdorff {m : ℕ → ℝ} (h : CM m) (hm : m 0 = 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ k : ℕ, ∫ x, x ^ k ∂μ = m k := by
  let node : ℕ → ℕ → Set.Icc (0 : ℝ) 1 := fun n j =>
    ⟨min ((j : ℝ) / n) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hnode : ∀ n j, 0 < n → j ≤ n → ((node n j : Set.Icc (0 : ℝ) 1) : ℝ) = (j : ℝ) / n := by
    intro n j hn hj
    exact min_eq_left (by rw [div_le_one (by exact_mod_cast hn)]; exact_mod_cast hj)
  have hbw : ∀ n j, 0 ≤ bw m n j := fun n j => mul_nonneg (by positivity) (h _ _)
  let μn : ℕ → Measure (Set.Icc (0 : ℝ) 1) := fun n =>
    ∑ j ∈ range (n + 1 + 1), ENNReal.ofReal (bw m (n + 1) j) • Measure.dirac (node (n + 1) j)
  have hint : ∀ n (f : C(Set.Icc (0 : ℝ) 1, ℝ)), ∫ x, f x ∂(μn n) =
      ∑ j ∈ range (n + 1 + 1), bw m (n + 1) j * f (node (n + 1) j) := by
    intro n f
    simp only [μn]
    rw [integral_finsetSum_measure fun j _ =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
    refine sum_congr rfl fun j _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hbw _ _), smul_eq_mul]
  have hsum1 : ∀ n, ∑ j ∈ range (n + 1 + 1), bw m (n + 1) j = 1 := fun n => by
    have := bw_sum m (Nat.succ_pos n) (Nat.zero_le (n + 1))
    simpa [phi, hm] using this
  have hprob : ∀ n, IsProbabilityMeasure (μn n) := fun n => ⟨by
    simp only [μn, FunLike.coe_sum, Finset.sum_apply, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hbw _ _, hsum1, ENNReal.ofReal_one]⟩
  let ν : ℕ → ProbabilityMeasure (Set.Icc (0 : ℝ) 1) := fun n => ⟨μn n, hprob n⟩
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ν₀, -, hν⟩ := isCompact_univ.ultrafilter_le_nhds (U.map ν) (by simp)
  have hT : Tendsto ν U (𝓝 ν₀) := hν
  have hmom : ∀ k : ℕ, ∫ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ^ k ∂(ν₀ : Measure (Set.Icc (0 : ℝ) 1)) = m k := by
    intro k
    let f : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun x => (x : ℝ) ^ k, by fun_prop⟩
    have h1 : Tendsto (fun n => ∫ x, f x ∂(μn n)) U
        (𝓝 (∫ x, f x ∂(ν₀ : Measure (Set.Icc (0 : ℝ) 1)))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hT)
        (BoundedContinuousFunction.mkOfCompact f)
    have h2 : Tendsto (fun n => ∫ x, f x ∂(μn n)) atTop (𝓝 (m k)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h3 : Tendsto (fun n : ℕ => 2 * (k : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat (2 * (k : ℝ) ^ 2)).comp (tendsto_add_atTop_nat 1)
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
      filter_upwards [eventually_ge_atTop (2 * k)] with n hn
      rw [hint, ← bw_sum m (Nat.succ_pos n) (by omega : k ≤ n + 1), ← sum_sub_distrib,
        Real.norm_eq_abs]
      calc _ ≤ ∑ j ∈ range (n + 1 + 1), bw m (n + 1) j * (2 * (k : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ)) := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
            have hj : j ≤ n + 1 := by simpa [Nat.lt_succ_iff] using hj
            rw [← mul_sub, abs_mul, abs_of_nonneg (hbw _ _), abs_sub_comm]
            apply mul_le_mul_of_nonneg_left _ (hbw _ _)
            have := phi_close (Nat.succ_pos n) k (by omega) (node (n + 1) j).2
            have e : f (node (n + 1) j) = ((j : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ k := by
              show ((node (n + 1) j : Set.Icc (0 : ℝ) 1) : ℝ) ^ k = _
              rw [hnode _ _ (Nat.succ_pos n) hj]
            rw [hnode _ _ (Nat.succ_pos n) hj] at this
            rw [e]; exact this
        _ = _ := by rw [← sum_mul, hsum1, one_mul]
    exact tendsto_nhds_unique h1 (h2.mono_left hU)
  refine ⟨(ν₀ : Measure (Set.Icc (0 : ℝ) 1)).map Subtype.val,
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance, ?_, fun k => ?_⟩
  · rw [ae_map_iff (p := fun x => x ∈ Set.Icc (0 : ℝ) 1) measurable_subtype_coe.aemeasurable measurableSet_Icc]
    exact ae_of_all _ fun x => x.2
  · rw [integral_map measurable_subtype_coe.aemeasurable (by fun_prop)]
    exact hmom k

end InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity
