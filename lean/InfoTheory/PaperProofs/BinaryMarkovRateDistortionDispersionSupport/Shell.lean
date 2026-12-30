import InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersionSupport.TwoState
import InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersionSupport.Atoms
import InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersionSupport.Quantile
import InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersionSupport.PoissonBinomial

/-!
# The posterior shell bound
-/

open scoped BigOperators Real
open Finset InfoTheory.Known.MarkovSource

namespace InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersion

/-- Posterior mean of the error count given the hidden path and the source word. -/
noncomputable def mpost (p d : ℝ) {n : ℕ} (h : Word (n + 1)) (x : Word n) : ℝ :=
  ∑ i, qe p d (x i) (h i.castSucc) (h i.succ)

/-- Posterior probability `Pr(K = k | X = x)`. -/
noncomputable def postK (p d : ℝ) (n k : ℕ) (x : Word n) : ℝ :=
  (∑ y : Word n, if hammingDist x y = k then ∑ h, jointW p d d h y x else 0) / bsmsPmf p n x

/-- Bad pairs `(h, x)`. -/
def Bad (p d t : ℝ) {n : ℕ} (h : Word (n + 1)) (x : Word n) : Prop :=
  (trans h : ℝ) < p * n / 2 ∨ Real.sqrt (n * t) < |mpost p d h x - n * d|

/-- **The hidden path is the Markov chain with transition matrix `T`**, whatever the crossover. -/
theorem path_law (p d d' : ℝ) {n : ℕ} (h : Word (n + 1)) :
    ∑ x : Word n, hx p d d' h x = bsmsPmf p (n + 1) h := by
  rw [← half_prod_T]
  unfold hx
  rw [← mul_sum, sum_prod_word (fun i b => G p d d' b (h i.castSucc) (h i.succ))]
  congr 1
  exact prod_congr rfl fun i _ => sum_G p d d' _ _

/-- The constant `C₂ = √π e / d₀`. -/
noncomputable def C₂ (d₀ : ℝ) : ℝ := Real.sqrt π * Real.exp 1 / d₀

lemma C₂_pos {d₀ : ℝ} (h : 0 < d₀) : 0 < C₂ d₀ := by unfold C₂; positivity

lemma atom_const {d₀ : ℝ} (n : ℕ) :
    Real.sqrt π / (d₀ * Real.exp (-1) * Real.sqrt n) = C₂ d₀ / Real.sqrt n := by
  rw [C₂, Real.exp_neg, div_div]
  by_cases h : d₀ = 0
  · simp [h]
  by_cases h2 : Real.sqrt n = 0
  · simp [h2]
  · field_simp

section

variable {p d d₀ : ℝ}

/-- Normaliser of the tilt. -/
noncomputable def ZZ (d s : ℝ) : ℝ := 1 - d + d * Real.exp s

lemma ZZ_pos (h0 : 0 < d) (h1 : d ≤ 1 / 2) (s : ℝ) : 0 < ZZ d s := by
  unfold ZZ; have := mul_pos h0 (Real.exp_pos s); linarith

lemma ZZ_le (h0 : 0 < d) (h1 : d ≤ 1 / 2) {s : ℝ} (hs : |s| ≤ 1) :
    ZZ d s ≤ Real.exp (d * s + s ^ 2 / 2) := by
  have h := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hs)).2
  refine le_trans ?_ (Real.add_one_le_exp _)
  unfold ZZ
  nlinarith [mul_le_mul_of_nonneg_left h h0.le, sq_nonneg s]

/-- Balance of the tilted crossover. -/
lemma tilt_balance (h0 : 0 < d₀) (hd0 : d₀ ≤ d) (h1 : d ≤ 1 / 2) {s : ℝ} (hs : |s| ≤ 1) :
    d₀ * Real.exp (-1) ≤ d * Real.exp s / ZZ d s ∧
      d₀ * Real.exp (-1) ≤ 1 - d * Real.exp s / ZZ d s := by
  have hdpos : 0 < d := by linarith
  have hZ := ZZ_pos hdpos h1 s
  obtain ⟨hs1, hs2⟩ := abs_le.1 hs
  have e1 : Real.exp (-1) ≤ Real.exp s := Real.exp_le_exp.2 hs1
  have e2 : Real.exp s ≤ Real.exp 1 := Real.exp_le_exp.2 hs2
  have e3 : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  have e4 : 0 < Real.exp (-1) := Real.exp_pos _
  have e5 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have e6 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have es := Real.exp_pos s
  constructor
  · rw [le_div_iff₀ hZ]
    -- `d₀ e⁻¹ Z ≤ d e^s`
    have hz : Real.exp (-1) * ZZ d s ≤ Real.exp s := by
      unfold ZZ
      by_cases hc : 1 ≤ Real.exp s
      · have : 1 - d + d * Real.exp s ≤ Real.exp s := by nlinarith
        nlinarith
      · push Not at hc
        have : 1 - d + d * Real.exp s ≤ 1 := by nlinarith
        nlinarith
    calc d₀ * Real.exp (-1) * ZZ d s = d₀ * (Real.exp (-1) * ZZ d s) := by ring
      _ ≤ d * Real.exp s := by gcongr
  · have e : 1 - d * Real.exp s / ZZ d s = (1 - d) / ZZ d s := by
      rw [eq_div_iff hZ.ne', sub_mul, div_mul_cancel₀ _ hZ.ne', ZZ]; ring
    rw [e, le_div_iff₀ hZ]
    have hz : Real.exp (-1) * ZZ d s ≤ 1 := by
      have : ZZ d s ≤ Real.exp 1 := by unfold ZZ; nlinarith
      calc Real.exp (-1) * ZZ d s ≤ Real.exp (-1) * Real.exp 1 := by gcongr
        _ = 1 := e5
    calc d₀ * Real.exp (-1) * ZZ d s = d₀ * (Real.exp (-1) * ZZ d s) := by ring
      _ ≤ d₀ * 1 := by gcongr
      _ ≤ 1 - d := by linarith

/-- Pointwise Jensen: the weight tilted by the posterior mean is dominated by the tilted law. -/
lemma tilt_pointwise (hp0 : 0 < p) (hp : p < 1 / 2) (hd0 : 0 < d) (hd : d < 1 / 2)
    (hA : ∀ y a b, 0 ≤ A p d y a b) (s : ℝ) {n : ℕ} (h : Word (n + 1)) (x : Word n) :
    hx p d d h x * Real.exp (s * mpost p d h x) ≤
      ZZ d s ^ n * hx p d (d * Real.exp s / ZZ d s) h x := by
  have hZ := ZZ_pos hd0 hd.le s
  unfold hx mpost
  rw [mul_sum, Real.exp_sum, mul_assoc, ← prod_mul_distrib, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have e : ZZ d s ^ n = ∏ _i : Fin n, ZZ d s := by simp
  rw [e, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => mul_nonneg (G_pos hp0 hp hd _ _ _).le (Real.exp_pos _).le)
    fun i _ => ?_
  set a := h i.castSucc
  set b := h i.succ
  have hG := G_pos hp0 hp hd (x i) a b
  obtain ⟨q0, q1⟩ := qe_mem hp0 hp hd0 hd hA (x i) a b
  have hG1 : G p d d (x i) a b * (1 - qe p d (x i) a b) = (1 - d) * A p d (x i) a b := by
    rw [one_sub_qe hp0 hp hd, mul_div_cancel₀ _ hG.ne']
  have hG2 : G p d d (x i) a b * qe p d (x i) a b = d * A p d (!(x i)) a b := by
    rw [qe, mul_div_cancel₀ _ hG.ne']
  generalize qe p d (x i) a b = q at *
  have hcv : Real.exp (s * q) ≤ 1 - q + q * Real.exp s := by
    have := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ s) (by linarith : 0 ≤ 1 - q)
      q0 (by ring)
    simpa [mul_comm] using this
  have h3 : ZZ d s * (1 - d * Real.exp s / ZZ d s) = 1 - d := by
    rw [mul_sub, mul_div_cancel₀ _ hZ.ne', ZZ]; ring
  have h4 : ZZ d s * (d * Real.exp s / ZZ d s) = d * Real.exp s := mul_div_cancel₀ _ hZ.ne'
  refine (mul_le_mul_of_nonneg_left hcv hG.le).trans (le_of_eq ?_)
  calc _ = G p d d (x i) a b * (1 - q) + G p d d (x i) a b * q * Real.exp s := by ring
    _ = (1 - d) * A p d (x i) a b + d * Real.exp s * A p d (!(x i)) a b := by
        rw [hG1, hG2]; ring
    _ = (ZZ d s * (1 - d * Real.exp s / ZZ d s)) * A p d (x i) a b +
        (ZZ d s * (d * Real.exp s / ZZ d s)) * A p d (!(x i)) a b := by rw [h3, h4]
    _ = _ := by unfold G; ring

/-- Conditional on the hidden path the source bits are independent and balanced, so every fixed
transition count has conditional probability at most `C₂/√n`. -/
lemma count_given_path (hp0 : 0 < p) (hp : p < 1 / 2) (hA : ∀ y a b, 0 ≤ A p d y a b)
    (h0 : 0 < d₀) (h1 : d₀ ≤ 1 / 2) {d' : ℝ} (hb1 : d₀ * Real.exp (-1) ≤ d')
    (hb2 : d₀ * Real.exp (-1) ≤ 1 - d') {n : ℕ} (hn : 3 ≤ n) (φ : Word (n + 1) → ℝ)
    (hφ : ∀ h, 0 ≤ φ h) (f : ℕ) :
    ∑ x : Word n, (if trans x = f then ∑ h, φ h * hx p d d' h x else 0) ≤
      C₂ d₀ / Real.sqrt n * ∑ h, φ h * bsmsPmf p (n + 1) h := by
  have hη0 : 0 < d₀ * Real.exp (-1) := by positivity
  have hη : d₀ * Real.exp (-1) ≤ 1 / 2 := by
    have : Real.exp (-1) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
    exact (mul_le_of_le_one_right h0.le this).trans h1
  have e : ∑ x : Word n, (if trans x = f then ∑ h, φ h * hx p d d' h x else 0) =
      ∑ h, φ h * bsmsPmf p (n + 1) h * ∑ x : Word n, (if trans x = f then
        ∏ i : Fin n, (G p d d' (x i) (h i.castSucc) (h i.succ) / T p (h i.castSucc) (h i.succ))
          else 0) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with hc
    · refine sum_congr rfl fun h _ => ?_
      rw [hx_factor hp0 hp]; ring
    · simp
  rw [e, mul_sum]
  refine sum_le_sum fun h _ => ?_
  have hP : 0 ≤ bsmsPmf p (n + 1) h := bsmsPmf_nonneg hp0.le (by linarith) _ h
  have hbal : Bal (d₀ * Real.exp (-1)) (fun (i : Fin n) (b : Bool) =>
      G p d d' b (h i.castSucc) (h i.succ) / T p (h i.castSucc) (h i.succ)) :=
    ⟨fun i b => (le_min hb1 hb2).trans (G_div_T_ge hp0 hp hA b _ _), fun i => by
      rw [← sum_div, sum_G, div_self (T_pos hp0 hp _ _).ne']⟩
  have := trans_atom_le hη0 hη hn hbal f
  rw [atom_const] at this
  rw [mul_comm (C₂ d₀ / Real.sqrt n)]
  exact mul_le_mul_of_nonneg_left this (mul_nonneg (hφ h) hP)

/-- **Tilted transition-count bound.** -/
lemma tilted_count (hp0 : 0 < p) (hp : p < 1 / 2) (hA : ∀ y a b, 0 ≤ A p d y a b)
    (h0 : 0 < d₀) (hd0 : d₀ ≤ d) (hd : d < 1 / 2) {s : ℝ} (hs : |s| ≤ 1) {n : ℕ} (hn : 3 ≤ n)
    (f : ℕ) :
    ∑ x : Word n, (if trans x = f then
      ∑ h, hx p d d h x * Real.exp (s * mpost p d h x) else 0) ≤
      C₂ d₀ / Real.sqrt n * Real.exp (s * (n * d) + n * s ^ 2 / 2) := by
  have hdpos : 0 < d := by linarith
  have hZ := ZZ_pos hdpos hd.le s
  obtain ⟨b1, b2⟩ := tilt_balance h0 hd0 hd.le hs
  have h := count_given_path hp0 hp hA h0 (by linarith) b1 b2 hn (fun _ => ZZ d s ^ n)
    (fun _ => by positivity) f
  rw [← mul_sum, bsmsPmf_sum, mul_one] at h
  refine le_trans (sum_le_sum fun x _ => ?_) (h.trans ?_)
  · split_ifs
    · exact sum_le_sum fun h _ => tilt_pointwise hp0 hp hdpos hd hA s h x
    · exact le_rfl
  · have hC := C₂_pos h0
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ZZ d s ^ n ≤ Real.exp (d * s + s ^ 2 / 2) ^ n :=
          pow_le_pow_left₀ hZ.le (ZZ_le hdpos hd.le hs) n
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Few hidden flips are exponentially unlikely. -/
lemma few_flips (hp0 : 0 < p) (hp : p < 1 / 2) (n : ℕ) :
    ∑ h : Word (n + 1), (if (trans h : ℝ) < p * n / 2 then (1 : ℝ) else 0) * bsmsPmf p (n + 1) h ≤
      Real.exp (-(p * n / 8)) := by
  have h2 : (0 : ℝ) < Real.exp (Real.log 2 * (p * n / 2)) := Real.exp_pos _
  have hpt : ∀ h : Word (n + 1), (if (trans h : ℝ) < p * n / 2 then (1 : ℝ) else 0) *
      bsmsPmf p (n + 1) h ≤ Real.exp (Real.log 2 * (p * n / 2)) *
        (bsmsPmf p (n + 1) h * (1 / 2) ^ trans h) := by
    intro h
    have hP : 0 ≤ bsmsPmf p (n + 1) h := bsmsPmf_nonneg hp0.le (by linarith) _ h
    split_ifs with hc
    · have e : ((1 : ℝ) / 2) ^ trans h = Real.exp (-(Real.log 2 * trans h)) := by
        rw [show -(Real.log 2 * trans h) = (trans h : ℝ) * (-Real.log 2) by ring,
          Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num), one_div]
      have : 1 ≤ Real.exp (Real.log 2 * (p * n / 2)) * (1 / 2) ^ trans h := by
        rw [e, ← Real.exp_add]
        apply Real.one_le_exp
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        nlinarith
      nlinarith
    · rw [zero_mul]; positivity
  refine (sum_le_sum fun h _ => hpt h).trans ?_
  rw [← mul_sum, sum_trans p (fun k => (1 / 2 : ℝ) ^ k)]
  have e : ∀ e : Word n, (∏ i, if e i then p else 1 - p) *
      (1 / 2 : ℝ) ^ (∑ i, if e i then 1 else 0) =
      ∏ i, (if e i then p * (1 / 2) else 1 - p) := by
    intro e
    rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  simp_rw [e]
  rw [sum_prod_word (fun _ b => if b then p * (1 / 2) else 1 - p)]
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, prod_const, card_univ,
    Fintype.card_fin]
  have hb : (p * (1 / 2) + (1 - p)) ^ n ≤ Real.exp (-(p / 2)) ^ n :=
    pow_le_pow_left₀ (by linarith) (by have := Real.add_one_le_exp (-(p / 2)); linarith) n
  rw [← Real.exp_nat_mul] at hb
  refine (mul_le_mul_of_nonneg_left hb h2.le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have hl := Real.log_two_lt_d9
  have : 0 ≤ p * n := by positivity
  nlinarith

set_option maxHeartbeats 1000000 in
open Classical in
/-- **The bad mass at one transition count.** -/
theorem bad_mass (hp0 : 0 < p) (hp : p < 1 / 2) (hA : ∀ y a b, 0 ≤ A p d y a b)
    (h0 : 0 < d₀) (hd0 : d₀ ≤ d) (hd : d < 1 / 2) {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ n / 4) (ht2 : t ≤ p * n / 4) (f : ℕ) :
    ∑ x : Word n, (if trans x = f then
      ∑ h, (if Bad p d t h x then hx p d d h x else 0) else 0) ≤
      3 * (C₂ d₀ / Real.sqrt n) * Real.exp (-(t / 2)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hC := C₂_pos h0
  have hdpos : 0 < d := by linarith
  have hhx : ∀ (h : Word (n + 1)) x, 0 ≤ hx p d d h x := fun h x =>
    hx_nonneg hdpos.le (by linarith) hA h x
  set s := Real.sqrt (t / n) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = t / n := Real.sq_sqrt (by positivity)
  have hns : n * s ^ 2 = t := by rw [hs2]; field_simp
  have hs1 : s ≤ 1 := by
    have : s ^ 2 ≤ 1 := by rw [hs2, div_le_one hnR]; linarith
    nlinarith
  have hst : s * Real.sqrt (n * t) = t := by
    rw [hs, ← Real.sqrt_mul (by positivity), show t / n * (n * t) = t ^ 2 by field_simp,
      Real.sqrt_sq ht0]
  have hsa : |s| ≤ 1 := by rwa [abs_of_nonneg hs0]
  have hsb : |-s| ≤ 1 := by rwa [abs_neg]
  have hexp1 : Real.exp (-1) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
  have hde : d₀ * Real.exp (-1) ≤ d₀ := mul_le_of_le_one_right h0.le hexp1
  have T1 := count_given_path hp0 hp hA h0 (by linarith) (d' := d) (by linarith) (by linarith) hn
    (fun h => if (trans h : ℝ) < p * n / 2 then (1 : ℝ) else 0)
    (fun h => by split_ifs <;> norm_num) f
  have T1' := T1.trans (mul_le_mul_of_nonneg_left (few_flips hp0 hp n) (by positivity))
  have T2 := tilted_count hp0 hp hA h0 hd0 hd hsa hn f
  have T3 := tilted_count hp0 hp hA h0 hd0 hd hsb hn f
  -- pointwise domination
  have hpt : ∀ x : Word n, (if trans x = f then
      ∑ h, (if Bad p d t h x then hx p d d h x else 0) else 0) ≤
      (if trans x = f then ∑ h, (if (trans h : ℝ) < p * n / 2 then (1 : ℝ) else 0) *
        hx p d d h x else 0) +
      Real.exp (-(s * (n * d)) - t) * (if trans x = f then
        ∑ h, hx p d d h x * Real.exp (s * mpost p d h x) else 0) +
      Real.exp (s * (n * d) - t) * (if trans x = f then
        ∑ h, hx p d d h x * Real.exp (-s * mpost p d h x) else 0) := by
    intro x
    split_ifs with hc
    · rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun h _ => ?_
      have hh := hhx h x
      have a1 : 0 ≤ (if (trans h : ℝ) < p * n / 2 then (1 : ℝ) else 0) * hx p d d h x := by
        split_ifs <;> simp [hh]
      have a2 : 0 ≤ Real.exp (-(s * (n * d)) - t) *
          (hx p d d h x * Real.exp (s * mpost p d h x)) := by positivity
      have a3 : 0 ≤ Real.exp (s * (n * d) - t) *
          (hx p d d h x * Real.exp (-s * mpost p d h x)) := by positivity
      by_cases hB : Bad p d t h x
      · rw [if_pos hB]
        rcases hB with hB | hB
        · rw [if_pos hB, one_mul]; linarith
        · rcases lt_abs.1 hB with hB | hB
          · have : hx p d d h x ≤ Real.exp (-(s * (n * d)) - t) *
                (hx p d d h x * Real.exp (s * mpost p d h x)) := by
              rw [mul_left_comm, ← Real.exp_add]
              refine le_mul_of_one_le_right hh (Real.one_le_exp ?_)
              have := mul_le_mul_of_nonneg_left hB.le hs0
              rw [hst] at this; linarith
            linarith
          · have : hx p d d h x ≤ Real.exp (s * (n * d) - t) *
                (hx p d d h x * Real.exp (-s * mpost p d h x)) := by
              rw [mul_left_comm, ← Real.exp_add]
              refine le_mul_of_one_le_right hh (Real.one_le_exp ?_)
              have := mul_le_mul_of_nonneg_left hB.le hs0
              rw [hst] at this; linarith
            linarith
      · rw [if_neg hB]; linarith
    · simp
  refine (sum_le_sum fun x _ => hpt x).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  have r1 : C₂ d₀ / Real.sqrt n * Real.exp (-(p * n / 8)) ≤
      C₂ d₀ / Real.sqrt n * Real.exp (-(t / 2)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  have r2 : Real.exp (-(s * (n * d)) - t) *
      (C₂ d₀ / Real.sqrt n * Real.exp (s * (n * d) + n * s ^ 2 / 2)) =
      C₂ d₀ / Real.sqrt n * Real.exp (-(t / 2)) := by
    rw [mul_left_comm, ← Real.exp_add, hns]; congr 2; ring
  have r3 : Real.exp (s * (n * d) - t) *
      (C₂ d₀ / Real.sqrt n * Real.exp (-s * (n * d) + n * (-s) ^ 2 / 2)) =
      C₂ d₀ / Real.sqrt n * Real.exp (-(t / 2)) := by
    rw [mul_left_comm, ← Real.exp_add, neg_sq, hns]; congr 2; ring
  have s2 := mul_le_mul_of_nonneg_left T2 (Real.exp_pos (-(s * (n * d)) - t)).le
  have s3 := mul_le_mul_of_nonneg_left T3 (Real.exp_pos (s * (n * d) - t)).le
  rw [r2] at s2
  rw [r3] at s3
  linarith

end

/-- The constant `C₇ = 6/(p d₀ (1-d₀))`. -/
noncomputable def C₇ (p d₀ : ℝ) : ℝ := 6 / (p * d₀ * (1 - d₀))

/-- The constant `δ₀ = min{p d₀/8, (p-D_c)/2}`. -/
noncomputable def δ₀ (p d₀ : ℝ) : ℝ := min (p * d₀ / 8) ((p - criticalDistortion p) / 2)

/-- The constant `τ = min{1/4, (p d₀/8)²}`. -/
noncomputable def τ (p d₀ : ℝ) : ℝ := min (1 / 4) ((p * d₀ / 8) ^ 2)

/-- The constant `c_* = (3/8) c_B e^{-C₇}`. -/
noncomputable def cst (p d₀ : ℝ) : ℝ := 3 / 8 * cB * Real.exp (-C₇ p d₀)

lemma cst_pos (p d₀ : ℝ) : 0 < cst p d₀ := by unfold cst; have := cB_pos; positivity

lemma C₇_pos {p d₀ : ℝ} (hp : 0 < p) (h0 : 0 < d₀) (h1 : d₀ < 1) : 0 < C₇ p d₀ := by
  have : 0 < 1 - d₀ := by linarith
  unfold C₇; positivity

lemma sq_add_three_le (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]

lemma mul_one_sub_mono {x y : ℝ} (h : x ≤ y) (h1 : x + y ≤ 1) : x * (1 - x) ≤ y * (1 - y) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h1)]

set_option maxHeartbeats 1000000 in
/-- **Good pairs have a large conditional atom.** -/
theorem good_atom {p d d₀ t : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (hA : ∀ y a b, 0 ≤ A p d y a b)
    (h0 : 0 < d₀) (hd0 : d₀ ≤ d) (hd : d < 1 / 2) {n : ℕ} (hn : 0 < n)
    (hbig : 12 ≤ p * d₀ * Real.sqrt n) (ht0 : 0 ≤ t) (ht : t ≤ τ p d₀ * n) {k : ℕ}
    (hk : |(k : ℝ) - n * d| ≤ n * (p * d₀ / 8) + 1) {h : Word (n + 1)} {x : Word n}
    (hB : ¬ Bad p d t h x) :
    3 / 4 * (cB / Real.sqrt n * Real.exp (-(C₇ p d₀ * (((k : ℝ) - n * d) ^ 2 / n + t + 1)))) ≤
      (pbPoly univ fun i => qe p d (x i) (h i.castSucc) (h i.succ)).coeff k := by
  classical
  have hdpos : 0 < d := by linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnR
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnR.le
  unfold Bad at hB
  push Not at hB
  obtain ⟨hN, hm⟩ := hB
  let I : Finset (Fin n) := univ.filter fun i : Fin n => h i.castSucc ≠ h i.succ
  have hI : I.card = trans h := rfl
  have hq := fun i : Fin n => qe_mem hp0 hp hdpos hd hA (x i) (h i.castSucc) (h i.succ)
  have hpd : p * d₀ < 1 := by nlinarith
  have hpd0 : 0 < p * d₀ := by positivity
  have hsn1 : 1 ≤ Real.sqrt n := by nlinarith
  have hroom : Real.sqrt n + 2 ≤ p * d₀ * n / 4 := by
    have := mul_le_mul_of_nonneg_right hbig hsn.le
    nlinarith
  have htt : Real.sqrt (n * t) ≤ p * d₀ / 8 * n := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have : t ≤ (p * d₀ / 8) ^ 2 * n :=
      ht.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hnR.le)
    nlinarith [mul_le_mul_of_nonneg_left this hnR.le]
  refine pb_lower hn (fun i => (hq i).1) (fun i => (hq i).2) hdpos (by linarith) I
    (fun i hi => qe_flip hp0 (mem_filter.1 hi).2) k _ fun w hw => ?_
  rw [hI] at hw ⊢
  change |(w : ℝ) - (mpost p d h x - trans h * d)| ≤ _ at hw
  set N : ℝ := (trans h : ℝ) with hNdef
  have hdiff : |(k : ℝ) - w - N * d| ≤ |(k : ℝ) - n * d| + Real.sqrt (n * t) + Real.sqrt n := by
    have e : (k : ℝ) - w - N * d = ((k : ℝ) - n * d) + -(mpost p d h x - n * d) +
        -((w : ℝ) - (mpost p d h x - N * d)) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg, abs_neg]
    linarith
  have hdiff2 : |(k : ℝ) - w - N * d| ≤ p * d₀ * n / 2 - 1 := by linarith
  obtain ⟨l1, l2⟩ := abs_le.1 hdiff2
  have hNd : p * d₀ * n / 2 ≤ N * d := by
    have := mul_le_mul hN hd0 h0.le (by linarith [mul_pos hp0 hnR] : (0 : ℝ) ≤ N)
    nlinarith
  have hNd' : p * d₀ * n / 2 ≤ N * (1 - d) := by
    have h3 : d₀ ≤ 1 - d := by linarith
    have := mul_le_mul hN h3 h0.le (by linarith [mul_pos hp0 hnR] : (0 : ℝ) ≤ N)
    nlinarith
  have w1 : (w : ℝ) + 1 ≤ k := by linarith
  have w2 : (k : ℝ) + 1 ≤ w + N := by linarith
  refine ⟨by exact_mod_cast w1, by rw [hNdef] at w2; exact_mod_cast w2, ?_⟩
  -- the exponent
  have hsqs : ((k : ℝ) - w - N * d) ^ 2 ≤ 3 * (((k : ℝ) - n * d) ^ 2 + n * t + n) := by
    have a : ((k : ℝ) - w - N * d) ^ 2 ≤
        (|(k : ℝ) - n * d| + Real.sqrt (n * t) + Real.sqrt n) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    have b1 := sq_abs ((k : ℝ) - n * d)
    have b2 := Real.sq_sqrt (show 0 ≤ n * t by positivity)
    have b3 := Real.sq_sqrt hnR.le
    have h3 := sq_add_three_le |(k : ℝ) - n * d| (Real.sqrt (n * t)) (Real.sqrt n)
    rw [b1, b2, b3] at h3
    exact a.trans h3
  have h1d0 : 0 < 1 - d₀ := by linarith
  have h1d : 0 < 1 - d := by linarith
  have hdd : d₀ * (1 - d₀) ≤ d * (1 - d) := mul_one_sub_mono hd0 (by linarith)
  have hden : p * n / 2 * (d₀ * (1 - d₀)) ≤ N * d * (1 - d) := by
    have := mul_le_mul hN hdd (by positivity) (by linarith [mul_pos hp0 hnR] : (0 : ℝ) ≤ N)
    nlinarith
  have hden0 : 0 < p * n / 2 * (d₀ * (1 - d₀)) := by positivity
  calc ((k : ℝ) - w - N * d) ^ 2 / (N * d * (1 - d))
      ≤ 3 * (((k : ℝ) - n * d) ^ 2 + n * t + n) / (p * n / 2 * (d₀ * (1 - d₀))) := by
        gcongr
    _ = C₇ p d₀ * (((k : ℝ) - n * d) ^ 2 / n + t + 1) := by
        unfold C₇; field_simp; ring

/-- The joint mass of `{K = k, X = x}` as a mixture of Poisson-binomial atoms. -/
theorem joint_shell {p d : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (hd : d < 1 / 2) {n : ℕ} (k : ℕ)
    (x : Word n) :
    ∑ y : Word n, (if hammingDist x y = k then ∑ h, jointW p d d h y x else 0) =
      ∑ h, hx p d d h x *
        (pbPoly univ fun i => qe p d (x i) (h i.castSucc) (h i.succ)).coeff k := by
  have e : ∀ y : Word n, (if hammingDist x y = k then ∑ h, jointW p d d h y x else 0) =
      ∑ h, (if hammingDist x y = k then jointW p d d h y x else 0) := by
    intro y; split_ifs <;> simp
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [← sum_errors_eq_coeff (fun i => qe p d (x i) (h i.castSucc) (h i.succ)) x k, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  split_ifs
  · exact jointW_factor hp0 hp hd h y x
  · simp

set_option maxHeartbeats 1000000 in
open Classical in
/-- **Posterior shell bound.** -/
theorem posterior_shell {p d₀ : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (h0 : 0 < d₀) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ d, d₀ ≤ d → d ≤ criticalDistortion p →
      ∀ t, 0 ≤ t → t ≤ τ p d₀ * n → ∃ E : Finset (Word n),
        (∀ f : ℕ, ∑ x : Word n, (if trans x = f ∧ x ∈ E then bsmsPmf p n x else 0) ≤
          6 * C₂ d₀ / Real.sqrt n * Real.exp (-(t / 2))) ∧
        ∀ k : ℕ, |(k : ℝ) - n * d| ≤ n * (p * d₀ / 8) + 1 → ∀ x, x ∉ E →
          cst p d₀ / Real.sqrt n * Real.exp (-(C₇ p d₀ * (t + ((k : ℝ) - n * d) ^ 2 / n))) ≤
            postK p d n k x := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((12 / (p * d₀)) ^ 2)
  refine ⟨max N 3, le_max_right _ _, fun n hn d hd0 hdc t ht0 ht => ?_⟩
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd : d < 1 / 2 := lt_of_le_of_lt hdc (criticalDistortion_lt_half hp0 hp)
  have hdpos : 0 < d := by linarith
  have hA := (A_nonneg_iff hp0 hp hd).2 hdc
  have hbig : 12 ≤ p * d₀ * Real.sqrt n := by
    have h1 : (12 / (p * d₀)) ^ 2 ≤ n := hN.trans (by exact_mod_cast (le_max_left _ _).trans hn)
    have h2 := Real.le_sqrt_of_sq_le h1
    rwa [div_le_iff₀ (by positivity), mul_comm] at h2
  have ht1 : t ≤ n / 4 := by
    have := ht.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hnR.le); linarith
  have ht2 : t ≤ p * n / 4 := by
    have h3 := ht.trans (mul_le_mul_of_nonneg_right (min_le_right (1 / 4) _) hnR.le)
    have h4 : (p * d₀ / 8) ^ 2 ≤ p / 4 := by
      have : d₀ ≤ 1 / 2 := by linarith
      have h5 : p * d₀ ≤ p := by nlinarith
      have h6 : p * d₀ ≤ 1 := by nlinarith
      nlinarith [mul_pos hp0 h0]
    nlinarith
  have hhx : ∀ (h : Word (n + 1)) x, 0 ≤ hx p d d h x := fun h x =>
    hx_nonneg hdpos.le (by linarith) hA h x
  have hP : ∀ x : Word n, 0 < bsmsPmf p n x := fun x => bsmsPmf_pos hp0 (by linarith) x
  let bad : Word n → ℝ := fun x => ∑ h, (if Bad p d t h x then hx p d d h x else 0)
  have hbad0 : ∀ x, 0 ≤ bad x := fun x => sum_nonneg fun h _ => by split_ifs <;> simp [hhx]
  refine ⟨univ.filter fun x => bsmsPmf p n x < 2 * bad x, fun f => ?_, fun k hk x hxE => ?_⟩
  · have hm := bad_mass hp0 hp hA h0 hd0 hd hn3 ht0 ht1 ht2 f
    calc ∑ x : Word n, (if trans x = f ∧ x ∈ univ.filter (fun x => bsmsPmf p n x < 2 * bad x)
          then bsmsPmf p n x else 0)
        ≤ ∑ x : Word n, 2 * (if trans x = f then bad x else 0) := by
          refine sum_le_sum fun x _ => ?_
          by_cases h1 : trans x = f
          · by_cases h2 : bsmsPmf p n x < 2 * bad x
            · simp [h1, h2, h2.le]
            · simp [h1, h2, hbad0]
          · simp [h1]
      _ ≤ 2 * (3 * (C₂ d₀ / Real.sqrt n) * Real.exp (-(t / 2))) := by
          rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = _ := by ring
  · have hx2 : 2 * bad x ≤ bsmsPmf p n x := by simpa using hxE
    have htot := sum_hx (d := d) hp hd (by omega : 0 < n) x
    have hgood : bsmsPmf p n x / 2 ≤ ∑ h, (if Bad p d t h x then 0 else hx p d d h x) := by
      have : ∑ h, (if Bad p d t h x then 0 else hx p d d h x) + bad x = bsmsPmf p n x := by
        rw [← htot, ← sum_add_distrib]
        refine sum_congr rfl fun h _ => ?_
        split_ifs <;> simp
      linarith
    rw [postK, joint_shell hp0 hp hd, le_div_iff₀ (hP x)]
    set L := 3 / 4 * (cB / Real.sqrt n *
      Real.exp (-(C₇ p d₀ * (((k : ℝ) - n * d) ^ 2 / n + t + 1)))) with hL
    have hL0 : 0 ≤ L := by have := cB_pos; positivity
    have hsum : L * ∑ h, (if Bad p d t h x then 0 else hx p d d h x) ≤
        ∑ h, hx p d d h x *
          (pbPoly univ fun i => qe p d (x i) (h i.castSucc) (h i.succ)).coeff k := by
      rw [mul_sum]
      refine sum_le_sum fun h _ => ?_
      have hq := fun i : Fin n => qe_mem hp0 hp hdpos hd hA (x i) (h i.castSucc) (h i.succ)
      split_ifs with hB
      · rw [mul_zero]
        exact mul_nonneg (hhx h x) (pb_coeff_nonneg _ (fun i => (hq i).1) (fun i => (hq i).2) k)
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left
          (good_atom hp0 hp hA h0 hd0 hd (by omega) hbig ht0 ht hk hB) (hhx h x)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hgood hL0).trans hsum)
    rw [hL, cst]
    have e : Real.exp (-(C₇ p d₀ * (((k : ℝ) - n * d) ^ 2 / n + t + 1))) =
        Real.exp (-C₇ p d₀) * Real.exp (-(C₇ p d₀ * (t + ((k : ℝ) - n * d) ^ 2 / n))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    exact le_of_eq (by ring)

end InfoTheory.PaperProofs.BinaryMarkovRateDistortionDispersion
