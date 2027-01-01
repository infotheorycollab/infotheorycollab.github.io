import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.Probability.Distributions.Gamma

/-! The complex square-design converse's orthogonal-projection, phase-net,
    chi-square lower-tail, and union-base estimates (Theorem 3, Round 8). -/

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

open Finset Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators

/-- The lattice phase, including the prescribed zero phase for a zero entry. -/
noncomputable def latticePhase (z : ℂ) : ℂ := ‖z‖⁻¹ • z

/-- The `(A, a)`-measurable unit direction orthogonal to `u` in Theorem 3 (`\psi_j^{(m')}`). -/
noncomputable def orthDirection (u : ℂ) : ℂ :=
  if u = 0 then 1 else Complex.I * ((‖u‖⁻¹ : ℝ) • u)

theorem norm_orthDirection (u : ℂ) : ‖orthDirection u‖ = 1 := by
  unfold orthDirection
  split_ifs with hu
  · simp
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    rw [norm_mul, Complex.norm_I, one_mul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

theorem re_conj_orthDirection_mul_self (u : ℂ) :
    ((starRingEnd ℂ (orthDirection u)) * u).re = 0 := by
  unfold orthDirection
  split_ifs with hu
  · simp [hu]
  · simp only [map_mul, Complex.conj_I, Complex.real_smul, Complex.conj_ofReal, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.I_re, neg_zero, Complex.neg_im, Complex.I_im,
      zero_mul, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring

/-- Equation `eq:orth-proj`: orthogonal projection inequality `|Re(\bar\psi(u) v)| ≤ ‖v - u‖`. -/
theorem abs_re_conj_orthDirection_mul_le (u v : ℂ) :
    |((starRingEnd ℂ (orthDirection u)) * v).re| ≤ ‖v - u‖ := by
  have hsub : ((starRingEnd ℂ (orthDirection u)) * v).re =
      ((starRingEnd ℂ (orthDirection u)) * (v - u)).re := by
    rw [mul_sub, Complex.sub_re, re_conj_orthDirection_mul_self, sub_zero]
  rw [hsub]
  calc
    |((starRingEnd ℂ (orthDirection u)) * (v - u)).re|
      ≤ ‖(starRingEnd ℂ (orthDirection u)) * (v - u)‖ := Complex.abs_re_le_norm _
    _ = ‖starRingEnd ℂ (orthDirection u)‖ * ‖v - u‖ := norm_mul _ _
    _ = ‖orthDirection u‖ * ‖v - u‖ := by rw [Complex.norm_conj]
    _ = ‖v - u‖ := by rw [norm_orthDirection, one_mul]

noncomputable def complexEnergy {n : ℕ} (x : Fin n → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

theorem complexEnergy_nonneg {n : ℕ} (x : Fin n → ℂ) : 0 ≤ complexEnergy x :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Triangle inequality for the `L²` norm `√(complexEnergy ·)` on `Fin d → ℂ`. -/
theorem sqrt_complexEnergy_add_le {d : ℕ} (u v : Fin d → ℂ) :
    Real.sqrt (complexEnergy (u + v)) ≤
      Real.sqrt (complexEnergy u) + Real.sqrt (complexEnergy v) := by
  have hcs : ∑ i : Fin d, ‖u i‖ * ‖v i‖ ≤
      Real.sqrt (complexEnergy u) * Real.sqrt (complexEnergy v) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin d))
      (fun i => ‖u i‖) (fun i => ‖v i‖)
    have hnonneg : 0 ≤ ∑ i : Fin d, ‖u i‖ * ‖v i‖ :=
      sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc
      ∑ i : Fin d, ‖u i‖ * ‖v i‖
        = Real.sqrt ((∑ i : Fin d, ‖u i‖ * ‖v i‖) ^ 2) := (Real.sqrt_sq hnonneg).symm
      _ ≤ Real.sqrt (complexEnergy u * complexEnergy v) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (complexEnergy u) * Real.sqrt (complexEnergy v) :=
        Real.sqrt_mul (complexEnergy_nonneg u) _
  have hle : complexEnergy (u + v) ≤
      (Real.sqrt (complexEnergy u) + Real.sqrt (complexEnergy v)) ^ 2 := by
    calc
      complexEnergy (u + v)
        = ∑ i : Fin d, ‖u i + v i‖ ^ 2 := rfl
      _ ≤ ∑ i : Fin d, (‖u i‖ + ‖v i‖) ^ 2 :=
        sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ = complexEnergy u + 2 * (∑ i : Fin d, ‖u i‖ * ‖v i‖) + complexEnergy v := by
        simp only [add_sq, complexEnergy, sum_add_distrib, ← mul_sum, mul_assoc]
      _ ≤ complexEnergy u + 2 * (Real.sqrt (complexEnergy u) * Real.sqrt (complexEnergy v)) +
            complexEnergy v := by linarith
      _ = (Real.sqrt (complexEnergy u) + Real.sqrt (complexEnergy v)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (complexEnergy_nonneg u), Real.sq_sqrt (complexEnergy_nonneg v)]
        ring
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hle⟩

/-- Equation `eq:complex-res` + `eq:orth-proj`: global phase-net residual and orthogonal-projection
    squared sum bound with `η = 1/32` and net radius `√c / 64`. -/
theorem complex_orth_projection_energy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (x xhat : Fin d → ℂ) (ω ωstar : ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hOp : ∀ v : Fin d → ℂ, complexEnergy (A *ᵥ v) ≤ 36 * (d : ℝ) * complexEnergy v)
    (hx : complexEnergy x ≤ 4 * (d : ℝ))
    (herr : complexEnergy (xhat - ωstar • x) ≤ c * (d : ℝ))
    (hnet : ‖ωstar - ω‖ ≤ Real.sqrt c / 64) :
    (∑ j : Fin d, ((starRingEnd ℂ (orthDirection ((A *ᵥ xhat) j)) *
        (ω * (A *ᵥ x) j)).re) ^ 2) ≤ 36 * (33 / 32 : ℝ) ^ 2 * c * (d : ℝ) ^ 2 := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hsplit : xhat - ω • x = (xhat - ωstar • x) + (ωstar - ω) • x := by
    ext j; simp [sub_mul]
  have hterm1 : Real.sqrt (complexEnergy (xhat - ωstar • x)) ≤ Real.sqrt (c * d) :=
    Real.sqrt_le_sqrt herr
  have hterm2 : Real.sqrt (complexEnergy ((ωstar - ω) • x)) ≤ (1 / 32 : ℝ) * Real.sqrt (c * d) := by
    have hsmul : complexEnergy ((ωstar - ω) • x) = ‖ωstar - ω‖ ^ 2 * complexEnergy x := by
      unfold complexEnergy
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_sum]
    rw [hsmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    have hxsqrt : Real.sqrt (complexEnergy x) ≤ 2 * Real.sqrt d := by
      calc
        Real.sqrt (complexEnergy x) ≤ Real.sqrt (4 * (d : ℝ)) := Real.sqrt_le_sqrt hx
        _ = 2 * Real.sqrt d := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    calc
      ‖ωstar - ω‖ * Real.sqrt (complexEnergy x)
        ≤ (Real.sqrt c / 64) * (2 * Real.sqrt d) :=
          mul_le_mul hnet hxsqrt (Real.sqrt_nonneg _) (by positivity)
      _ = (1 / 32 : ℝ) * (Real.sqrt c * Real.sqrt d) := by ring
      _ = (1 / 32 : ℝ) * Real.sqrt (c * d) := by rw [Real.sqrt_mul hc]
  have hdiff_sqrt : Real.sqrt (complexEnergy (xhat - ω • x)) ≤ (33 / 32 : ℝ) * Real.sqrt (c * d) := by
    rw [hsplit]
    calc
      Real.sqrt (complexEnergy ((xhat - ωstar • x) + (ωstar - ω) • x))
        ≤ Real.sqrt (complexEnergy (xhat - ωstar • x)) +
            Real.sqrt (complexEnergy ((ωstar - ω) • x)) := sqrt_complexEnergy_add_le _ _
      _ ≤ Real.sqrt (c * d) + (1 / 32 : ℝ) * Real.sqrt (c * d) := add_le_add hterm1 hterm2
      _ = (33 / 32 : ℝ) * Real.sqrt (c * d) := by ring
  have hdiff : complexEnergy (xhat - ω • x) ≤ (33 / 32 : ℝ) ^ 2 * c * d := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiff_sqrt 2
    rw [Real.sq_sqrt (complexEnergy_nonneg _), mul_pow, Real.sq_sqrt (mul_nonneg hc hd)] at hsq
    linarith
  have hres : complexEnergy (A *ᵥ xhat - ω • (A *ᵥ x)) ≤
      36 * (33 / 32 : ℝ) ^ 2 * c * (d : ℝ) ^ 2 := by
    rw [← mulVec_smul, ← mulVec_sub]
    calc
      complexEnergy (A *ᵥ (xhat - ω • x))
        ≤ 36 * (d : ℝ) * complexEnergy (xhat - ω • x) := hOp _
      _ ≤ 36 * (d : ℝ) * ((33 / 32 : ℝ) ^ 2 * c * d) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = 36 * (33 / 32 : ℝ) ^ 2 * c * (d : ℝ) ^ 2 := by ring
  calc
    ∑ j : Fin d, ((starRingEnd ℂ (orthDirection ((A *ᵥ xhat) j)) *
        (ω * (A *ᵥ x) j)).re) ^ 2
      ≤ ∑ j : Fin d, ‖ω * (A *ᵥ x) j - (A *ᵥ xhat) j‖ ^ 2 := by
        refine sum_le_sum fun j _ => ?_
        have habs := abs_re_conj_orthDirection_mul_le ((A *ᵥ xhat) j) (ω * (A *ᵥ x) j)
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = complexEnergy (A *ᵥ xhat - ω • (A *ᵥ x)) := by
        unfold complexEnergy
        refine sum_congr rfl fun j _ => ?_
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, norm_sub_rev]
    _ ≤ 36 * (33 / 32 : ℝ) ^ 2 * c * (d : ℝ) ^ 2 := hres

/-- Chi-square lower-tail Chernoff bound from Theorem 3:
    `Pr(χ²_d ≤ u d) ≤ (e u)^{d/2}` for all `d ≥ 1` and `u > 0`,
    where `χ²_d` is `gammaMeasure (d / 2) (1 / 2)`. -/
theorem chiSq_lower_tail_le {d : ℕ} (hd : 1 ≤ d) {u : ℝ} (hu : 0 < u) :
    gammaMeasure ((d : ℝ) / 2) (1 / 2) (Iic (u * d)) ≤
      ENNReal.ofReal ((Real.exp 1 * u) ^ ((d : ℝ) / 2)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have ha : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hr' : (0 : ℝ) < 1 / 2 + 1 / (2 * u) := by positivity
  have hmgf : ∫⁻ x, ENNReal.ofReal (Real.exp (-(x / (2 * u)))) ∂(gammaMeasure ((d : ℝ) / 2) (1 / 2)) =
      ENNReal.ofReal ((1 + 1 / u) ^ (-((d : ℝ) / 2))) := by
    have hmeas_g : Measurable (gammaPDF ((d : ℝ) / 2) (1 / 2)) :=
      (measurable_gammaPDFReal _ _).ennreal_ofReal
    rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hmeas_g (by fun_prop)]
    simp only [Pi.mul_apply]
    have hrate : (1 / 2 : ℝ) / (1 / 2 + 1 / (2 * u)) = (1 + 1 / u)⁻¹ := by
      field_simp [hu.ne']
    have hconst : ((1 / 2 : ℝ) / (1 / 2 + 1 / (2 * u))) ^ ((d : ℝ) / 2) =
        (1 + 1 / u) ^ (-((d : ℝ) / 2)) := by
      rw [hrate, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    have hpt : ∀ x : ℝ, gammaPDF ((d : ℝ) / 2) (1 / 2) x * ENNReal.ofReal (Real.exp (-(x / (2 * u)))) =
        ENNReal.ofReal ((1 + 1 / u) ^ (-((d : ℝ) / 2))) *
          gammaPDF ((d : ℝ) / 2) (1 / 2 + 1 / (2 * u)) x := by
      intro x
      by_cases hx : 0 ≤ x
      · rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← hconst, div_rpow (by positivity) hr'.le]
        have hexp : Real.exp (-(1 / 2 * x)) * Real.exp (-(x / (2 * u))) =
            Real.exp (-((1 / 2 + 1 / (2 * u)) * x)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          (1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Gamma ((d : ℝ) / 2) * x ^ ((d : ℝ) / 2 - 1) *
              Real.exp (-(1 / 2 * x)) * Real.exp (-(x / (2 * u)))
            = (1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Gamma ((d : ℝ) / 2) * x ^ ((d : ℝ) / 2 - 1) *
                (Real.exp (-(1 / 2 * x)) * Real.exp (-(x / (2 * u)))) := by ring
          _ = (1 / 2 : ℝ) ^ ((d : ℝ) / 2) / Gamma ((d : ℝ) / 2) * x ^ ((d : ℝ) / 2 - 1) *
                Real.exp (-((1 / 2 + 1 / (2 * u)) * x)) := by rw [hexp]
          _ = (1 / 2 : ℝ) ^ ((d : ℝ) / 2) / (1 / 2 + 1 / (2 * u)) ^ ((d : ℝ) / 2) *
                ((1 / 2 + 1 / (2 * u)) ^ ((d : ℝ) / 2) / Gamma ((d : ℝ) / 2) *
                  x ^ ((d : ℝ) / 2 - 1) * Real.exp (-((1 / 2 + 1 / (2 * u)) * x))) := by
                field_simp [(rpow_pos_of_pos hr' _).ne']
      · push Not at hx
        rw [gammaPDF_of_neg hx, gammaPDF_of_neg hx, zero_mul, mul_zero]
    simp_rw [hpt]
    have hmeas_g' : Measurable (gammaPDF ((d : ℝ) / 2) (1 / 2 + 1 / (2 * u))) :=
      (measurable_gammaPDFReal _ _).ennreal_ofReal
    rw [lintegral_const_mul _ hmeas_g', lintegral_gammaPDF_eq_one ha hr', mul_one]
  have hmarkov : ENNReal.ofReal (Real.exp (-((d : ℝ) / 2))) *
      gammaMeasure ((d : ℝ) / 2) (1 / 2) (Iic (u * d)) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (-(x / (2 * u)))) ∂(gammaMeasure ((d : ℝ) / 2) (1 / 2)) := by
    calc
      ENNReal.ofReal (Real.exp (-((d : ℝ) / 2))) *
          gammaMeasure ((d : ℝ) / 2) (1 / 2) (Iic (u * d))
        = ∫⁻ _ in Iic (u * d), ENNReal.ofReal (Real.exp (-((d : ℝ) / 2)))
            ∂(gammaMeasure ((d : ℝ) / 2) (1 / 2)) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Iic (u * d), ENNReal.ofReal (Real.exp (-(x / (2 * u))))
            ∂(gammaMeasure ((d : ℝ) / 2) (1 / 2)) := by
          refine setLIntegral_mono' measurableSet_Iic fun x (hx : x ≤ u * d) => ?_
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          have : x / (2 * u) ≤ (d : ℝ) / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
            linarith
          linarith
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-(x / (2 * u))))
            ∂(gammaMeasure ((d : ℝ) / 2) (1 / 2)) := setLIntegral_le_lintegral _ _
  rw [hmgf] at hmarkov
  have hmul : ENNReal.ofReal (Real.exp ((d : ℝ) / 2)) *
      (ENNReal.ofReal (Real.exp (-((d : ℝ) / 2))) *
        gammaMeasure ((d : ℝ) / 2) (1 / 2) (Iic (u * d))) ≤
      ENNReal.ofReal (Real.exp ((d : ℝ) / 2)) *
        ENNReal.ofReal ((1 + 1 / u) ^ (-((d : ℝ) / 2))) := by
    gcongr
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hmul
  refine hmul.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : Real.exp ((d : ℝ) / 2) = (Real.exp 1) ^ ((d : ℝ) / 2) := by
    rw [← Real.exp_mul, one_mul]
  have h2 : (1 + 1 / u) ^ (-((d : ℝ) / 2)) ≤ u ^ ((d : ℝ) / 2) := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ ha.le
    rw [inv_le_comm₀ (by positivity) hu, one_div]
    linarith
  rw [h1, Real.mul_rpow (Real.exp_pos _).le hu.le]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The Round 8 union-base identity and numerical bound for `c(R) = (e^{-3} / 144) * 4^{-R}`:
    `2^R * e^{17/16} * (33/32) * √(72 * e * c(R)) = e^{1/16} * 33 / (32 √2) < 0.7763 < 1`. -/
theorem complex_converse_union_base (R : ℝ) :
    let c := Real.exp (-3) / 144 * (4 : ℝ) ^ (-R)
    (2 : ℝ) ^ R * Real.exp (17 / 16) * (33 / 32) * Real.sqrt (72 * Real.exp 1 * c) =
      Real.exp (1 / 16) * (33 / (32 * Real.sqrt 2)) ∧
    Real.exp (1 / 16) * (33 / (32 * Real.sqrt 2)) < 0.7763 := by
  intro c
  have hpow : (4 : ℝ) ^ (-R) = ((2 : ℝ) ^ (-R)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; push_cast; ring
  have hinner : 72 * Real.exp 1 * c = (Real.exp (-1) * (2 : ℝ) ^ (-R)) ^ 2 / 2 := by
    dsimp [c]
    rw [hpow, mul_pow, ← Real.exp_nat_mul]
    have hexp : Real.exp 1 * Real.exp (-3) = Real.exp (2 * (-1 : ℝ)) := by
      rw [← Real.exp_add]; congr 1; norm_num
    calc
      72 * Real.exp 1 * (Real.exp (-3) / 144 * ((2 : ℝ) ^ (-R)) ^ 2)
        = (Real.exp 1 * Real.exp (-3)) * ((2 : ℝ) ^ (-R)) ^ 2 / 2 := by ring
      _ = Real.exp ((2 : ℕ) * (-1 : ℝ)) * ((2 : ℝ) ^ (-R)) ^ 2 / 2 := by
          push_cast; rw [hexp]
  constructor
  · rw [hinner, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have h2 : (2 : ℝ) ^ R * (2 : ℝ) ^ (-R) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
    have he : Real.exp (17 / 16) * Real.exp (-1) = Real.exp (1 / 16) := by
      rw [← Real.exp_add]; congr 1; norm_num
    calc
      (2 : ℝ) ^ R * Real.exp (17 / 16) * (33 / 32) * (Real.exp (-1) * (2 : ℝ) ^ (-R) / Real.sqrt 2)
        = ((2 : ℝ) ^ R * (2 : ℝ) ^ (-R)) * (Real.exp (17 / 16) * Real.exp (-1)) *
            (33 / (32 * Real.sqrt 2)) := by ring
      _ = Real.exp (1 / 16) * (33 / (32 * Real.sqrt 2)) := by rw [h2, he, one_mul]
  · have hexp_bound : Real.exp (1 / 16 : ℝ) ≤ 1.06455 := by
      have h := Real.exp_bound (x := (1 / 16 : ℝ)) (by norm_num) (n := 3) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial, pow_zero,
        pow_one, Nat.cast_one, Nat.cast_ofNat, div_one] at h
      have hle := (abs_sub_le_iff.mp h).1
      norm_num at hle ⊢
      linarith
    have hsqrt2 : (1.4142 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have h1 : 33 / (32 * Real.sqrt 2) < 33 / (32 * 1.4142) := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity)
      linarith
    calc
      Real.exp (1 / 16) * (33 / (32 * Real.sqrt 2))
        ≤ 1.06455 * (33 / (32 * Real.sqrt 2)) :=
          mul_le_mul_of_nonneg_right hexp_bound (by positivity)
      _ < 1.06455 * (33 / (32 * 1.4142)) :=
          mul_lt_mul_of_pos_left h1 (by norm_num)
      _ < 0.7763 := by norm_num

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
