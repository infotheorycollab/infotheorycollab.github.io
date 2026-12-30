import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! The deterministic scales in a directed-demand reduction stage. -/

noncomputable section

open Filter

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- The number of permutations chosen at one stage. -/
def coverStageLength (p d : ℝ) : ℕ :=
  ⌊Real.log d / Real.log (1 / p) / 4⌋₊

/-- The floor in the stage length changes the expected residual degree
by a factor at most two, uniformly in the permitted tournament balance. -/
theorem coverStageLength_bounds {p d : ℝ} (hp : 1 / 2 ≤ p) (hp' : p ≤ 3 / 4)
    (hd : 1 ≤ d) :
    let k := coverStageLength p d
    (k : ℝ) ≤ Real.log d / (4 * Real.log (4 / 3)) ∧
    d ^ (3 / 4 : ℝ) ≤ d * p ^ k ∧
    d * p ^ k ≤ 2 * d ^ (3 / 4 : ℝ) := by
  intro k
  have hp0 : 0 < p := by linarith
  have hp1 : p ≤ 1 := by linarith
  have hd0 : 0 < d := by linarith
  have hlogp : Real.log p < 0 := Real.log_neg hp0 (by linarith)
  have hratio : Real.log (1 / p) = -Real.log p := by rw [one_div, Real.log_inv]
  have hratio0 : 0 < Real.log (1 / p) := by linarith
  have hlower : Real.log (4 / 3 : ℝ) ≤ Real.log (1 / p) := Real.log_le_log (by norm_num)
    (by rw [le_div_iff₀ hp0]; linarith)
  let x := Real.log d / Real.log (1 / p) / 4
  have hx0 : 0 ≤ x := div_nonneg (div_nonneg (Real.log_nonneg hd) hratio0.le) (by norm_num)
  have hFloor : (k : ℝ) ≤ x := Nat.floor_le hx0
  have hFloor' : x - 1 ≤ (k : ℝ) := by
    have h : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith only [h]
  have hpPow : p ^ x = d ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hd0]
    congr 1
    dsimp [x]
    rw [hratio]
    field_simp [hlogp.ne] <;> ring
  have hmul : d * d ^ (-(1 / 4 : ℝ)) = d ^ (3 / 4 : ℝ) := by
    calc
      _ = d ^ (1 : ℝ) * d ^ (-(1 / 4 : ℝ)) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hd0]; norm_num
  refine ⟨hFloor.trans ?_, ?_, ?_⟩
  · dsimp [x]
    rw [div_div]
    apply div_le_div_of_nonneg_left (Real.log_nonneg hd) (by positivity)
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hlower (by norm_num : (0 : ℝ) ≤ 4)
  · rw [← hmul, ← hpPow, ← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp0 hp1 hFloor) hd0.le
  · have hInv : 1 / p ≤ 2 := by
      rw [div_le_iff₀ hp0]
      linarith
    have hPow : p ^ k ≤ d ^ (-(1 / 4 : ℝ)) * 2 := by
      calc
        _ ≤ p ^ (x - 1) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hp0 hp1 hFloor'
        _ = d ^ (-(1 / 4 : ℝ)) * (1 / p) := by
          rw [Real.rpow_sub hp0, Real.rpow_one, hpPow]
          simp only [div_eq_mul_inv, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hInv (Real.rpow_nonneg hd0.le _)
    calc
      d * p ^ k ≤ d * (d ^ (-(1 / 4 : ℝ)) * 2) := mul_le_mul_of_nonneg_left hPow hd0.le
      _ = _ := by rw [← mul_assoc, hmul, mul_comm]

/-- The chosen residual degree threshold contracts by a factor two and
incurs an additive relative error of at most five times d to the minus one eighth. -/
theorem coverStageThreshold_bounds :
    ∀ᶠ d : ℝ in atTop, ∀ p : ℝ, 1 / 2 ≤ p → p ≤ 3 / 4 →
      let k := coverStageLength p d
      let mu := d * p ^ k
      let e := d ^ (-(1 / 8 : ℝ))
      let t := ⌈mu * (1 + 4 * e)⌉₊
      1 ≤ t ∧ (t : ℝ) ≤ mu * (1 + 5 * e) ∧ (t : ℝ) ≤ d / 2 := by
  have hs : Tendsto (fun d : ℝ => d ^ (-(1 / 8 : ℝ))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hs' : Tendsto (fun d : ℝ => d ^ (-(1 / 4 : ℝ))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hs.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 5),
    hs'.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8)] with d hd heBound hquarter p hp hp' k mu e t
  have hd0 : 0 < d := by linarith
  have hmu := coverStageLength_bounds hp hp' hd
  have hmuL : d ^ (3 / 4 : ℝ) ≤ mu := hmu.2.1
  have hmuU : mu ≤ 2 * d ^ (3 / 4 : ℝ) := hmu.2.2
  have he0 : 0 < e := Real.rpow_pos_of_pos hd0 _
  have hmu_e : 1 ≤ mu * e := by
    calc
      1 ≤ d ^ (5 / 8 : ℝ) := Real.one_le_rpow hd (by norm_num)
      _ = d ^ (3 / 4 : ℝ) * e := by dsimp [e]; rw [← Real.rpow_add hd0]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hmuL he0.le
  have hmu1 : 1 ≤ mu := (Real.one_le_rpow hd (by norm_num)).trans hmuL
  have hmu0 : 0 < mu := zero_lt_one.trans_le hmu1
  have heBound' : e ≤ 1 / 5 := heBound
  have hceil : (t : ℝ) ≤ mu * (1 + 5 * e) := by
    have ht := Nat.ceil_lt_add_one (show 0 ≤ mu * (1 + 4 * e) by positivity)
    change (t : ℝ) < _ at ht
    nlinarith only [hmu_e, ht]
  have ht1 : 1 ≤ t := by
    have h : (1 : ℝ) ≤ (t : ℝ) := by
      have ht : mu * (1 + 4 * e) ≤ (t : ℝ) := Nat.le_ceil _
      linarith only [hmu1, ht, mul_nonneg hmu0.le he0.le, show
        mu * (1 + 4 * e) = mu + 4 * (mu * e) by ring]
    exact_mod_cast h
  refine ⟨ht1, hceil, hceil.trans ?_⟩
  calc
    mu * (1 + 5 * e) ≤ (2 * d ^ (3 / 4 : ℝ)) * 2 := by
      exact mul_le_mul hmuU (by linarith only [heBound']) (by positivity) (by positivity)
    _ = 4 * d * d ^ (-(1 / 4 : ℝ)) := by
      have h : d ^ (3 / 4 : ℝ) = d * d ^ (-(1 / 4 : ℝ)) := by
        conv_rhs => arg 1; rw [← Real.rpow_one d]
        rw [← Real.rpow_add hd0]
        norm_num
      rw [h]
      ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hquarter (show 0 ≤ 4 * d by positivity)]

private theorem log_one_add_lower {r : ℝ} (hr : 0 ≤ r) :
    r / (1 + r) ≤ Real.log (1 + r) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (1 + r)⁻¹ by positivity)
  rw [Real.log_inv] at h
  have h' : (1 + r)⁻¹ - 1 = -(r / (1 + r)) := by
    field_simp [show (1 + r : ℝ) ≠ 0 by positivity] <;> ring
  linarith only [h, h']

/-- The numerator and denominator bounds used by the star-exposure estimate,
with one common issue of scale for all orders and permitted balances. -/
theorem coverStage_star_tail_parameters :
    ∀ᶠ d : ℝ in atTop, ∀ p n : ℝ, 1 / 2 ≤ p → p ≤ 3 / 4 → d / 2 ≤ n - 1 →
      let k := coverStageLength p d
      let j := ⌊d ^ (5 / 8 : ℝ)⌋₊
      let mu := d * p ^ k
      let e := d ^ (-(1 / 8 : ℝ))
      let t := ⌈mu * (1 + 4 * e)⌉₊
      let q := p * (n - 1) / (n - (j : ℝ) - 1)
      0 < n - (j : ℝ) - 1 ∧ 0 < e ∧ e ≤ 1 / 3 ∧ 0 < mu ∧
      d ^ (5 / 8 : ℝ) / 2 ≤ (j : ℝ) ∧
      d * q ^ k ≤ mu * (1 + e) ∧
      mu * (1 + 3 * e) ≤ (t : ℝ) - (j : ℝ) + 1 := by
  let C : ℝ := 1 / (4 * Real.log (4 / 3))
  have hC : 0 < C := by dsimp [C]; positivity
  have heSmall : Tendsto (fun d : ℝ => d ^ (-(1 / 8 : ℝ))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hthree : Tendsto (fun d : ℝ => d ^ (-(3 / 8 : ℝ))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hbig : Tendsto (fun d : ℝ => d ^ (5 / 8 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hlogScale : Tendsto (fun d : ℝ => Real.log d / d ^ (1 / 4 : ℝ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    heSmall.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 3),
    hthree.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4),
    hbig.eventually_ge_atTop 2,
    hlogScale.eventually_le_const (show 0 < 1 / (8 * C) by positivity)]
    with d hd heBound hdSmall hdBig hratio p n hp hp' hn k j mu e t q
  have hd0 : 0 < d := by linarith
  have hp0 : 0 < p := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have he0 : 0 < e := Real.rpow_pos_of_pos hd0 _
  have he' : e ≤ 1 / 3 := heBound
  have hpow := coverStageLength_bounds hp hp' hd
  have hK : (k : ℝ) ≤ C * Real.log d := by
    simpa only [C, div_eq_mul_inv, one_mul, mul_comm] using hpow.1
  have hmuL : d ^ (3 / 4 : ℝ) ≤ mu := hpow.2.1
  have hmu0 : 0 < mu := (Real.rpow_pos_of_pos hd0 _).trans_le hmuL
  have hjU : (j : ℝ) ≤ d ^ (5 / 8 : ℝ) := Nat.floor_le (by positivity)
  have hjL : d ^ (5 / 8 : ℝ) / 2 ≤ (j : ℝ) := by
    have h := Nat.lt_floor_add_one (d ^ (5 / 8 : ℝ))
    change d ^ (5 / 8 : ℝ) < (j : ℝ) + 1 at h
    linarith
  let r := (j : ℝ) / (n - 1)
  have hr0 : 0 ≤ r := by positivity
  have hrU : r ≤ 2 * d ^ (-(3 / 8 : ℝ)) := by
    calc
      _ ≤ (d ^ (5 / 8 : ℝ)) / (d / 2) :=
        div_le_div₀ (by positivity) hjU (by positivity) hn
      _ = 2 * d ^ (-(3 / 8 : ℝ)) := by
        have h : d ^ (5 / 8 : ℝ) / d = d ^ (-(3 / 8 : ℝ)) := by
          conv_lhs => arg 2; rw [← Real.rpow_one d]
          rw [← Real.rpow_sub hd0]
          norm_num
        rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, h]
  have hrHalf : r ≤ 1 / 2 := by linarith
  have h1r : 0 < 1 - r := by linarith
  have hden : 0 < n - (j : ℝ) - 1 := by
    have h : (j : ℝ) ≤ (n - 1) / 2 := by
      have h' := (div_le_iff₀ hn1).mp hrHalf
      linarith
    linarith
  have hq : q = p * (1 / (1 - r)) := by
    have hBase : 1 - r = (n - (j : ℝ) - 1) / (n - 1) := by
      dsimp [r]
      apply (eq_div_iff hn1.ne').mpr
      field_simp [hn1.ne'] <;> ring
    change p * (n - 1) / (n - (j : ℝ) - 1) = p * (1 / (1 - r))
    rw [mul_div_assoc, hBase, one_div_div]
  have hlogR : Real.log (1 / (1 - r)) ≤ 2 * r := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 - r) by positivity)
    have h' : 1 / (1 - r) - 1 ≤ 2 * r := by
      rw [sub_le_iff_le_add, div_le_iff₀ h1r]
      nlinarith [mul_nonneg hr0 (show 0 ≤ 1 - 2 * r by linarith)]
    exact h.trans h'
  have hlogRe : (k : ℝ) * Real.log (1 / (1 - r)) ≤ e / 2 := by
    have hproduct : Real.log d * d ^ (-(3 / 8 : ℝ)) =
        (Real.log d / d ^ (1 / 4 : ℝ)) * e := by
      dsimp [e]
      have h : Real.log d / d ^ (1 / 4 : ℝ) =
          Real.log d * d ^ (-(1 / 4 : ℝ)) := by
        rw [Real.rpow_neg hd0.le]
        exact div_eq_mul_inv _ _
      rw [h, mul_assoc, ← Real.rpow_add hd0]
      norm_num
    calc
      _ ≤ (k : ℝ) * (2 * r) := mul_le_mul_of_nonneg_left hlogR (Nat.cast_nonneg _)
      _ ≤ (C * Real.log d) * (4 * d ^ (-(3 / 8 : ℝ))) :=
        mul_le_mul hK (by linarith only [hrU]) (by positivity)
          (mul_nonneg hC.le (Real.log_nonneg hd))
      _ = 4 * C * (Real.log d * d ^ (-(3 / 8 : ℝ))) := by ring
      _ = 4 * C * (Real.log d / d ^ (1 / 4 : ℝ)) * e := by rw [hproduct]; ring
      _ ≤ 4 * C * (1 / (8 * C)) * e :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity)) he0.le
      _ = _ := by field_simp [hC.ne']; ring
  have hexp_le : (1 / (1 - r)) ^ k ≤ 1 + e := by
    have hlog : e / 2 ≤ Real.log (1 + e) := by
      apply le_trans _ (log_one_add_lower he0.le)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [he', he0, mul_nonneg he0.le (show 0 ≤ 1 - e by linarith)]
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity),
      ← Real.exp_log (show 0 < 1 + e by positivity)]
    exact Real.exp_le_exp.mpr (by linarith only [hlogRe, hlog])
  have hjMu : (j : ℝ) ≤ mu * e := by
    refine hjU.trans ?_
    calc
      _ = d ^ (3 / 4 : ℝ) * e := by dsimp [e]; rw [← Real.rpow_add hd0]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hmuL he0.le
  have ht : mu * (1 + 4 * e) ≤ (t : ℝ) := Nat.le_ceil _
  refine ⟨hden, he0, he', hmu0, hjL, ?_, by nlinarith only [ht, hjMu]⟩
  rw [hq, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hexp_le hmu0.le

/-- The sum of the domain and range bounds is eventually within the
permutation local lemma threshold, uniformly over the balance parameter. -/
theorem coverStage_closed_mass :
    ∀ᶠ d : ℝ in atTop, ∀ p : ℝ, 1 / 2 ≤ p → p ≤ 3 / 4 →
      let k := coverStageLength p d
      1 ≤ k ∧ (1 + (k : ℝ)) * (d + 1) ^ 2 * Real.exp (-(Real.sqrt d / 2)) ≤ 1 / 4 := by
  have hQuarter : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
    convert log_one_add_lower (by norm_num : (0 : ℝ) ≤ 1 / 3) using 1 <;> norm_num
  have he0 : Tendsto (fun d : ℝ => 4 * (Real.sqrt d ^ (6 : ℝ) *
      Real.exp (-(Real.sqrt d / 2)))) atTop (nhds 0) := by
    have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 6 (1 / 2) (by norm_num)).comp
      Real.tendsto_sqrt_atTop).const_mul (4 : ℝ)
    simpa only [Function.comp_apply, neg_mul, div_eq_mul_inv, mul_comm, mul_zero, zero_mul,
      one_mul] using ht
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (4 * Real.log 2),
    he0.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)] with d hd hLog hSmall p hp hp' k
  have hp0 : 0 < p := by linarith
  have hl0 : 0 < Real.log (1 / p) := Real.log_pos (by rw [one_lt_div hp0]; linarith)
  have hTwo : Real.log (1 / p) ≤ Real.log 2 :=
    Real.log_le_log (by positivity) (by rw [div_le_iff₀ hp0]; linarith)
  have hk1 : 1 ≤ k := by
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ (by norm_num : (0 : ℝ) < 4),
      one_mul, le_div_iff₀ hl0]
    linarith
  have hK := (coverStageLength_bounds hp hp' hd).1
  change (k : ℝ) ≤ Real.log d / (4 * Real.log (4 / 3)) at hK
  have hK' : (k : ℝ) ≤ Real.log d :=
    hK.trans (div_le_self (Real.log_nonneg hd) (by linarith))
  have hK'' : 1 + (k : ℝ) ≤ d := by
    have h := Real.log_le_sub_one_of_pos (show 0 < d by linarith)
    linarith
  have hs : Real.sqrt d ^ (6 : ℝ) = d ^ 3 := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (by linarith)]
  refine ⟨hk1, ?_⟩
  calc
    _ ≤ (d * (2 * d) ^ 2) * Real.exp (-(Real.sqrt d / 2)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul hK'' (pow_le_pow_left₀ (by linarith) (by linarith) _)
        (by positivity) (by positivity)
    _ = 4 * (Real.sqrt d ^ (6 : ℝ) * Real.exp (-(Real.sqrt d / 2))) := by rw [hs]; ring
    _ ≤ _ := hSmall

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
