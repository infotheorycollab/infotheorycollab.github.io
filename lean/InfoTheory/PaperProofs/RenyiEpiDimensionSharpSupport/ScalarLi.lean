import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.Defs

/-!
# Scalar Inequalities for `renyi-epi-dimension-sharp`

Proves:
- **Lemma 3(1)** (`lem:li-scalar`): symmetry, strict monotonicity on `(0, 1/2]`, zero limit at `0+`,
  and upper bound `D_a(λ) / h(λ) ≤ D_a(1/2) / ln 2 = 1 - 1 / β_L(α)` (equivalently
  `h(λ) / β_L(α) ≤ ln K_α(λ)`).
- **Theorem 5(1) monotonicity**: `t ↦ c_RS(α, t)` is strictly decreasing on `(0, 1]` with unique
  minimum `c_RS(α, 1) = c_*(α)` and `lim_{t → 0+} c_RS(α, t) = 1`.
- **Appendix A radical-hyperplane algebra**: exact algebraic bijection between the interior
  maximizer `u*` of `M²(u)` and the unique Ram–Sason maximizer `λ*(t)`, showing
  `M²(u*)^{-1/(α-1)} / (1 + t) = c_RS(α, t)`.
-/

open Set Filter Topology
open scoped BigOperators

namespace InfoTheory.PaperProofs.RenyiEpiDimensionSharp

/-! ### Basic identities for `γ`, `h`, `D_a`, `K_α`, `c_*`, `β_L` -/

lemma aParam_pos {α : ℝ} (hα : 1 < α) : 0 < 1 - 1 / α := by
  rw [sub_pos, div_lt_one (by linarith)]; exact hα

lemma aParam_lt_one {α : ℝ} (hα : 1 < α) : 1 - 1 / α < 1 := by
  have : 0 < 1 / α := by positivity
  linarith

lemma one_sub_aParam_mul_pos {α u : ℝ} (hα : 1 < α) (hu : u ≤ 1) :
    0 < 1 - (1 - 1 / α) * u := by
  have ha0 : 0 < 1 - 1 / α := aParam_pos hα
  have ha1 : 1 - 1 / α < 1 := aParam_lt_one hα
  nlinarith

lemma gammaAux_zero (α : ℝ) : gammaAux α 0 = 0 := by
  unfold gammaAux; simp

lemma gammaAux_one {α : ℝ} (hα : 1 < α) :
    gammaAux α 1 = (1 / (α - 1)) * Real.log (1 / α) := by
  unfold gammaAux; dsimp only
  have h1 : 1 - (1 - 1 / α) * 1 = 1 / α := by ring
  rw [h1]
  congr 1
  have hα0 : α ≠ 0 := by linarith
  have hα1 : α - 1 ≠ 0 := by linarith
  field_simp

lemma binEnt_symm (u : ℝ) : binEnt (1 - u) = binEnt u := by
  unfold binEnt; ring_nf

lemma binEnt_half : binEnt (1 / 2) = Real.log 2 := by
  unfold binEnt
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, Real.log_div one_ne_zero two_ne_zero, Real.log_one]
  ring

lemma binEnt_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : 0 < binEnt u := by
  unfold binEnt
  have h1 : Real.log u < 0 := Real.log_neg hu0 hu1
  have h2 : Real.log (1 - u) < 0 := Real.log_neg (by linarith) (by linarith)
  nlinarith

lemma defectD_symm (α u : ℝ) : defectD α (1 - u) = defectD α u := by
  unfold defectD; rw [sub_sub_cancel]; ring

lemma kernelK_pos (α u : ℝ) : 0 < kernelK α u := Real.exp_pos _

lemma kernelK_symm (α u : ℝ) : kernelK α (1 - u) = kernelK α u := by
  unfold kernelK; rw [binEnt_symm, defectD_symm]

lemma log_kernelK (α u : ℝ) : Real.log (kernelK α u) = binEnt u - defectD α u :=
  Real.log_exp _

/-- Explicit rational-power formula for `K_α(λ)` (eq. below (7) in the paper). -/
lemma kernelK_eq_formula {α lam : ℝ} (hα : 1 < α) (h0 : 0 < lam) (h1 : lam < 1) :
    kernelK α lam =
      ((1 - (1 - 1 / α) * lam) ^ (α / (α - 1) - lam) *
       (1 - (1 - 1 / α) * (1 - lam)) ^ (α / (α - 1) - 1 + lam)) /
      (lam ^ lam * (1 - lam) ^ (1 - lam) * (1 / α) ^ (α / (α - 1) - 1)) := by
  set a := 1 - 1 / α
  have ha0 : 0 < a := aParam_pos hα
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have h1a : 1 - a = 1 / α := by dsimp only [a]; ring
  have h1al : 0 < 1 - a * lam := one_sub_aParam_mul_pos hα h1.le
  have h1a1l : 0 < 1 - a * (1 - lam) := one_sub_aParam_mul_pos hα (by linarith)
  have hrhs_pos : 0 <
      ((1 - a * lam) ^ (α / (α - 1) - lam) * (1 - a * (1 - lam)) ^ (α / (α - 1) - 1 + lam)) /
      (lam ^ lam * (1 - lam) ^ (1 - lam) * (1 / α) ^ (α / (α - 1) - 1)) := by positivity
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (kernelK_pos α lam)) (Set.mem_Ioi.2 hrhs_pos) ?_
  rw [log_kernelK, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_rpow h1al, Real.log_rpow h1a1l, Real.log_rpow h0,
    Real.log_rpow (show 0 < 1 - lam by linarith), Real.log_rpow (show 0 < 1 / α by positivity)]
  unfold binEnt defectD gammaAux; dsimp only
  rw [show 1 - (1 - 1 / α) * 0 = 1 by ring, Real.log_one, mul_zero, zero_add]
  have h1_eq : (1 - a * 1) / a = α / (α - 1) - 1 := by dsimp only [a]; field_simp
  have h2_eq : (1 - a * lam) / a = α / (α - 1) - lam := by dsimp only [a]; field_simp
  have h3_eq : (1 - a * (1 - lam)) / a = α / (α - 1) - 1 + lam := by dsimp only [a]; field_simp; ring
  have h4_eq : 1 - a * 1 = 1 / α := by dsimp only [a]; ring
  change -lam * Real.log lam - (1 - lam) * Real.log (1 - lam) -
    ((1 - a * 1) / a * Real.log (1 - a * 1) - (1 - a * lam) / a * Real.log (1 - a * lam) -
      (1 - a * (1 - lam)) / a * Real.log (1 - a * (1 - lam))) = _
  rw [h1_eq, h2_eq, h3_eq, h4_eq]; ring

lemma kernelK_half_div_two {α : ℝ} (hα : 1 < α) :
    kernelK α (1 / 2) / 2 = cStar α := by
  have hpos_l : 0 < kernelK α (1 / 2) / 2 := div_pos (kernelK_pos α _) (by norm_num)
  have hpos_r : 0 < cStar α := InfoTheory.Known.Certificates.RenyiEntropyPowerSharp.sharpRenyiConst_pos hα
  refine Real.log_injOn_pos (Set.mem_Ioi.2 hpos_l) (Set.mem_Ioi.2 hpos_r) ?_
  rw [Real.log_div (kernelK_pos α _).ne' two_ne_zero, log_kernelK, binEnt_half]
  unfold cStar
  rw [InfoTheory.Known.Certificates.RenyiEntropyPowerSharp.sharpRenyiConst_eq_ramSason hα,
    Real.log_mul (by positivity) (by positivity), Real.log_rpow (by linarith),
    Real.log_rpow (by positivity)]
  unfold defectD gammaAux; dsimp only
  have h0 : 1 - (1 - 1 / α) * 0 = 1 := by ring
  have h1 : 1 - (1 - 1 / α) * 1 = 1 / α := by ring
  have hhalf : 1 - (1 - 1 / α) * (1 / 2) = (α + 1) / (2 * α) := by field_simp; ring
  have hhalf' : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf', h0, Real.log_one, mul_zero, zero_add, h1, hhalf,
    Real.log_div one_ne_zero (by linarith : α ≠ 0), Real.log_one, zero_sub]
  have hα0 : α ≠ 0 := by linarith
  have hα1 : α - 1 ≠ 0 := by linarith
  have hc1 : (1 / α) / (1 - 1 / α) = 1 / (α - 1) := by field_simp
  have hc2 : ((α + 1) / (2 * α)) / (1 - 1 / α) = (α + 1) / (2 * (α - 1)) := by field_simp
  rw [hc1, hc2]
  field_simp [hα0, hα1]; ring

/-- Derivatives of `γ`, `D_a`, and `h` on `(0, 1)`. -/
lemma hasDerivAt_gammaAux {α u : ℝ} (hα : 1 < α) (hu : u ≤ 1) :
    HasDerivAt (gammaAux α) (-(Real.log (1 - (1 - 1 / α) * u) + 1)) u := by
  set a := 1 - 1 / α
  have ha0 : a ≠ 0 := (aParam_pos hα).ne'
  have hpos : 0 < 1 - a * u := one_sub_aParam_mul_pos hα hu
  have h1 : HasDerivAt (fun x : ℝ => 1 - a * x) (-a) u := by
    have h : HasDerivAt (fun x : ℝ => 1 - a * x) (0 - a * 1) u :=
      (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).const_mul a)
    exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => (1 - a * x) / a) (-1) u :=
    (h1.div_const a).congr_deriv (by field_simp [ha0])
  have h3 : HasDerivAt (fun x : ℝ => Real.log (1 - a * x)) (-a / (1 - a * u)) u :=
    h1.log hpos.ne'
  have h4 : HasDerivAt (fun x : ℝ => (1 - a * x) / a * Real.log (1 - a * x))
      ((-1) * Real.log (1 - a * u) + (1 - a * u) / a * (-a / (1 - a * u))) u := h2.mul h3
  exact h4.congr_deriv (by field_simp [ha0, hpos.ne']; ring)

lemma hasDerivAt_defectD {α u : ℝ} (hα : 1 < α) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    HasDerivAt (defectD α)
      (Real.log (1 - (1 - 1 / α) * u) - Real.log (1 - (1 - 1 / α) * (1 - u))) u := by
  have h1 := hasDerivAt_gammaAux hα hu1
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => gammaAux α (1 - x))
      ((-(Real.log (1 - (1 - 1 / α) * (1 - u)) + 1)) * (-1)) u :=
    (hasDerivAt_gammaAux hα (by linarith)).comp u hsub
  have h3 : HasDerivAt (fun x : ℝ => gammaAux α 0 + gammaAux α 1 - gammaAux α x - gammaAux α (1 - x))
      ((0 - -(Real.log (1 - (1 - 1 / α) * u) + 1)) - -(Real.log (1 - (1 - 1 / α) * (1 - u)) + 1) * -1) u :=
    ((hasDerivAt_const u (gammaAux α 0 + gammaAux α 1)).sub h1).sub h2
  exact h3.congr_deriv (by ring)

lemma hasDerivAt_binEnt {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt binEnt (Real.log (1 - u) - Real.log u) u := by
  have h1 : HasDerivAt (fun x : ℝ => -x * Real.log x) (-(Real.log u + 1)) u := by
    have ha : HasDerivAt (fun x : ℝ => -x * Real.log x)
        ((-1) * Real.log u + (-u) * u⁻¹) u :=
      (hasDerivAt_id u).neg.mul (Real.hasDerivAt_log hu0.ne')
    exact ha.congr_deriv (by field_simp [hu0.ne']; ring)
  have h2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x)) (-(Real.log (1 - u) + 1)) u := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
    have hb : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x))
        ((-1) * Real.log (1 - u) + (1 - u) * (-1 / (1 - u))) u :=
      hsub.mul (hsub.log (by linarith))
    exact hb.congr_deriv (by field_simp [(by linarith : 1 - u ≠ 0)]; ring)
  have h3 : HasDerivAt (fun x : ℝ => -x * Real.log x - (1 - x) * Real.log (1 - x))
      (-(Real.log u + 1) - -(Real.log (1 - u) + 1)) u := h1.sub h2
  exact h3.congr_deriv (by ring)

lemma defectD_pos {α u : ℝ} (hα : 1 < α) (hu0 : 0 < u) (hu1 : u < 1) : 0 < defectD α u := by
  -- `D_a(0) = D_a(1) = 0`, `D_a'(u) > 0` on `(0, 1/2)`, `D_a(u) = D_a(1 - u)`
  have hD0 : defectD α 0 = 0 := by unfold defectD; simp
  suffices hhalf : ∀ x ∈ Ioo (0 : ℝ) (1 / 2 + 1 / 4), x ≤ 1 / 2 → 0 < defectD α x by
    rcases le_total u (1 / 2) with hle | hle
    · exact hhalf u ⟨hu0, by linarith⟩ hle
    · rw [← defectD_symm]; exact hhalf (1 - u) ⟨by linarith, by linarith⟩ (by linarith)
  intro x ⟨hx0, _⟩ hxhalf
  have hcont : ContinuousOn (defectD α) (Icc 0 x) := fun y hy =>
    (hasDerivAt_defectD hα hy.1 (by linarith [hy.2])).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (defectD α) (Ioo 0 x) := fun y hy =>
    (hasDerivAt_defectD hα hy.1.le (by linarith [hy.2])).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hcmvt⟩ := exists_deriv_eq_slope (defectD α) hx0 hcont hdiff
  rw [hD0, sub_zero, sub_zero, (hasDerivAt_defectD hα hc.1.le (by linarith [hc.2])).deriv] at hcmvt
  have ha0 : 0 < 1 - 1 / α := aParam_pos hα
  have hpos : 0 < Real.log (1 - (1 - 1 / α) * c) - Real.log (1 - (1 - 1 / α) * (1 - c)) := by
    rw [sub_pos]
    exact Real.log_lt_log (one_sub_aParam_mul_pos hα (by linarith [hc.1])) (by nlinarith [hc.2])
  have hdiv : 0 < defectD α x / x := hcmvt ▸ hpos
  exact (div_pos_iff_of_pos_right hx0).mp hdiv

lemma cStar_lt_one {α : ℝ} (hα : 1 < α) : cStar α < 1 := by
  rw [← kernelK_half_div_two hα, div_lt_one (by norm_num)]
  unfold kernelK
  rw [binEnt_half]
  calc Real.exp (Real.log 2 - defectD α (1 / 2))
      < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr (by linarith [defectD_pos hα (u := 1 / 2) (by norm_num) (by norm_num)])
    _ = 2 := Real.exp_log (by norm_num)

lemma continuous_binEnt : Continuous binEnt := by
  have heq : binEnt = fun u => -(u * Real.log u) - (1 - u) * Real.log (1 - u) := by
    funext u; unfold binEnt; ring
  rw [heq]
  exact Real.continuous_mul_log.neg.sub (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))

lemma cStar_gt_half {α : ℝ} (hα : 1 < α) : (1 / 2 : ℝ) < cStar α := by
  rw [← kernelK_half_div_two hα]
  have hgt : 1 < kernelK α (1 / 2) := by
    unfold kernelK
    rw [Real.one_lt_exp_iff, binEnt_half]
    -- Show `D_a(1/2) < ln 2`, i.e., `0 < ln 2 - D_a(1/2) = ln(2 c_*(α))`
    -- Directly: `2 c_*(α) = α^{1/(α-1)} * ((α+1)/(2α))^{(α+1)/(α-1)} * 2`
    -- Simpler: `D_a(1/2) = γ(1) - 2 γ(1/2)` and `h'(u) - D_a'(u) = ln(((1-u)(1 - a(1-u))) / (u (1 - a u))) > 0` on `(0, 1/2)`!
    have h0 : binEnt 0 - defectD α 0 = 0 := by unfold binEnt defectD gammaAux; dsimp only; simp
    have hcont : ContinuousOn (fun u => binEnt u - defectD α u) (Icc 0 (1 / 2)) := by
      have hc1 : ContinuousOn binEnt (Icc 0 (1 / 2)) := continuous_binEnt.continuousOn
      have hc2 : ContinuousOn (defectD α) (Icc 0 (1 / 2)) := fun y hy =>
        (hasDerivAt_defectD hα hy.1 (by linarith [hy.2])).continuousAt.continuousWithinAt
      exact hc1.sub hc2
    have hdiff : DifferentiableOn ℝ (fun u => binEnt u - defectD α u) (Ioo 0 (1 / 2)) := fun y hy =>
      ((hasDerivAt_binEnt hy.1 (by linarith [hy.2])).sub
        (hasDerivAt_defectD hα hy.1.le (by linarith [hy.2]))).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hcmvt⟩ := exists_deriv_eq_slope (fun u => binEnt u - defectD α u) (by norm_num : (0 : ℝ) < 1 / 2) hcont hdiff
    have hd : HasDerivAt (fun u => binEnt u - defectD α u)
        ((Real.log (1 - c) - Real.log c) - (Real.log (1 - (1 - 1 / α) * c) - Real.log (1 - (1 - 1 / α) * (1 - c)))) c :=
      (hasDerivAt_binEnt hc.1 (by linarith [hc.2])).sub (hasDerivAt_defectD hα hc.1.le (by linarith [hc.2]))
    rw [h0, sub_zero, sub_zero, hd.deriv] at hcmvt
    set a := 1 - 1 / α
    have ha0 : 0 < a := aParam_pos hα
    have ha1 : a < 1 := aParam_lt_one hα
    have hnum_gt : c * (1 - a * c) < (1 - c) * (1 - a * (1 - c)) := by
      have hdiff_eq : (1 - c) * (1 - a * (1 - c)) - c * (1 - a * c) = (1 - 2 * c) * (1 - a) := by ring
      have : 0 < (1 - 2 * c) * (1 - a) := mul_pos (by linarith [hc.2]) (by linarith)
      linarith
    have hlog_pos : 0 < (Real.log (1 - c) - Real.log c) - (Real.log (1 - a * c) - Real.log (1 - a * (1 - c))) := by
      have hl := Real.log_lt_log (mul_pos hc.1 (one_sub_aParam_mul_pos hα (by linarith [hc.2]))) hnum_gt
      rw [Real.log_mul hc.1.ne' (one_sub_aParam_mul_pos hα (by linarith [hc.2])).ne',
        Real.log_mul (by linarith [hc.2]) (one_sub_aParam_mul_pos hα (by linarith [hc.1])).ne'] at hl
      linarith
    have hdiv : 0 < (binEnt (1 / 2) - defectD α (1 / 2)) / (1 / 2) := hcmvt ▸ hlog_pos
    rw [binEnt_half] at hdiv
    linarith
  linarith

lemma betaL_gt_one {α : ℝ} (hα : 1 < α) : 1 < betaL α := by
  unfold betaL
  have h1 : 1 < 2 * cStar α := by linarith [cStar_gt_half hα]
  have h2 : 2 * cStar α < 2 := by linarith [cStar_lt_one hα]
  rw [one_lt_div (Real.log_pos h1)]
  exact Real.log_lt_log (by linarith) h2

/-- Algebraic identity (eq. (15) in the paper):
`ln P_β(A, B) = λ ln A + (1 - λ) ln B + h(λ) / β` at `λ = A^β / (A^β + B^β)`. -/
lemma log_powerMean_eq {β A B : ℝ} (hβ : 0 < β) (hA : 0 < A) (hB : 0 < B) :
    let lam := A ^ β / (A ^ β + B ^ β)
    Real.log (powerMean β A B) = lam * Real.log A + (1 - lam) * Real.log B + binEnt lam / β := by
  intro lam
  have hS : 0 < A ^ β + B ^ β := add_pos (Real.rpow_pos_of_pos hA β) (Real.rpow_pos_of_pos hB β)
  have h1lam : 1 - lam = B ^ β / (A ^ β + B ^ β) := by
    dsimp only [lam]; field_simp [hS.ne']; ring
  unfold powerMean binEnt
  rw [Real.log_rpow hS, h1lam]
  have hl1 : Real.log (A ^ β / (A ^ β + B ^ β)) = β * Real.log A - Real.log (A ^ β + B ^ β) := by
    rw [Real.log_div (Real.rpow_pos_of_pos hA β).ne' hS.ne', Real.log_rpow hA]
  have hl2 : Real.log (B ^ β / (A ^ β + B ^ β)) = β * Real.log B - Real.log (A ^ β + B ^ β) := by
    rw [Real.log_div (Real.rpow_pos_of_pos hB β).ne' hS.ne', Real.log_rpow hB]
  change 1 / β * Real.log (A ^ β + B ^ β) =
    (A ^ β / (A ^ β + B ^ β)) * Real.log A + (B ^ β / (A ^ β + B ^ β)) * Real.log B +
    (-(A ^ β / (A ^ β + B ^ β)) * Real.log (A ^ β / (A ^ β + B ^ β)) -
      (B ^ β / (A ^ β + B ^ β)) * Real.log (B ^ β / (A ^ β + B ^ β))) / β
  rw [hl1, hl2]
  field_simp [hβ.ne', hS.ne']; ring

/-! ### Lemma 3(1) (`lem:li-scalar`): Strict monotonicity of `D_a / h` -/

/-- Helper: Cauchy MVT monotonicity criterion for ratios of functions vanishing at `0`. -/
private lemma strictMono_div_of_deriv_ratio_strictMono {f g f' g' : ℝ → ℝ} {b : ℝ}
    (hb : 0 < b) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hfc : ContinuousOn f (Icc 0 b)) (hgc : ContinuousOn g (Icc 0 b))
    (hf' : ∀ x ∈ Ioo 0 b, HasDerivAt f (f' x) x)
    (hg' : ∀ x ∈ Ioo 0 b, HasDerivAt g (g' x) x)
    (hg'_pos : ∀ x ∈ Ioo 0 b, 0 < g' x)
    (hratio : StrictMonoOn (fun x => f' x / g' x) (Ioo 0 b)) :
    StrictMonoOn (fun x => f x / g x) (Ioc 0 b) := by
  intro x hx y hy hxy
  have hg_pos : ∀ z ∈ Ioc 0 b, 0 < g z := fun z hz => by
    obtain ⟨c, hc, hcmvt⟩ := exists_deriv_eq_slope g hz.1
      (hgc.mono (Icc_subset_Icc_right hz.2))
      (fun t ht => (hg' t ⟨ht.1, ht.2.trans_le hz.2⟩).differentiableAt.differentiableWithinAt)
    rw [hg0, sub_zero, sub_zero, (hg' c ⟨hc.1, hc.2.trans_le hz.2⟩).deriv] at hcmvt
    have hpos : 0 < g z / z := hcmvt ▸ hg'_pos c ⟨hc.1, hc.2.trans_le hz.2⟩
    exact (div_pos_iff_of_pos_right hz.1).mp hpos
  have hgx : 0 < g x := hg_pos x hx
  have hgy : 0 < g y := hg_pos y hy
  have hgdiff : 0 < g y - g x := by
    obtain ⟨c, hc, hcmvt⟩ := exists_deriv_eq_slope g hxy
      (hgc.mono (Icc_subset_Icc hx.1.le hy.2))
      (fun t ht => (hg' t ⟨hx.1.trans ht.1, ht.2.trans_le hy.2⟩).differentiableAt.differentiableWithinAt)
    rw [(hg' c ⟨hx.1.trans hc.1, hc.2.trans_le hy.2⟩).deriv] at hcmvt
    have hpos : 0 < (g y - g x) / (y - x) := hcmvt ▸ hg'_pos c ⟨hx.1.trans hc.1, hc.2.trans_le hy.2⟩
    exact (div_pos_iff_of_pos_right (by linarith)).mp hpos
  obtain ⟨c1, hc1, h1⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hx.1
    (hfc.mono (Icc_subset_Icc_right hx.2)) (fun t ht => hf' t ⟨ht.1, ht.2.trans_le hx.2⟩)
    g g' (hgc.mono (Icc_subset_Icc_right hx.2)) (fun t ht => hg' t ⟨ht.1, ht.2.trans_le hx.2⟩)
  obtain ⟨c2, hc2, h2⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hxy
    (hfc.mono (Icc_subset_Icc hx.1.le hy.2)) (fun t ht => hf' t ⟨hx.1.trans ht.1, ht.2.trans_le hy.2⟩)
    g g' (hgc.mono (Icc_subset_Icc hx.1.le hy.2)) (fun t ht => hg' t ⟨hx.1.trans ht.1, ht.2.trans_le hy.2⟩)
  rw [hf0, hg0, sub_zero, sub_zero] at h1
  have hlt : f' c1 / g' c1 < f' c2 / g' c2 :=
    hratio ⟨hc1.1, hc1.2.trans_le hx.2⟩ ⟨hx.1.trans hc2.1, hc2.2.trans_le hy.2⟩ (hc1.2.trans hc2.1)
  have h1' : f x / g x = f' c1 / g' c1 := by
    rw [div_eq_div_iff hgx.ne' (hg'_pos c1 ⟨hc1.1, hc1.2.trans_le hx.2⟩).ne']; linarith
  have h2' : (f y - f x) / (g y - g x) = f' c2 / g' c2 := by
    rw [div_eq_div_iff hgdiff.ne' (hg'_pos c2 ⟨hx.1.trans hc2.1, hc2.2.trans_le hy.2⟩).ne']; linarith
  rw [← h1', ← h2'] at hlt
  have hcross : f x * (g y - g x) < (f y - f x) * g x :=
    (div_lt_div_iff₀ hgx hgdiff).mp hlt
  rw [div_lt_div_iff₀ hgx hgy]
  linarith

set_option maxHeartbeats 800000 in
/-- **Lemma 3(1) (`lem:li-scalar`):** `D_a / h` is symmetric, strictly increasing on `(0, 1/2]`,
tends to `0` at `0+`, and satisfies `D_a(λ) / h(λ) ≤ D_a(1/2) / ln 2 = 1 - 1 / β_L(α)`. -/
theorem lem_li_scalar_part1 {α : ℝ} (hα : 1 < α) :
    (∀ lam : ℝ, defectD α (1 - lam) / binEnt (1 - lam) = defectD α lam / binEnt lam) ∧
    StrictMonoOn (fun lam => defectD α lam / binEnt lam) (Ioc (0 : ℝ) (1 / 2)) ∧
    Tendsto (fun lam => defectD α lam / binEnt lam) (𝓝[>] 0) (𝓝 0) ∧
    defectD α (1 / 2) / Real.log 2 = 1 - 1 / betaL α ∧
    (∀ lam ∈ Ioo (0 : ℝ) 1,
      defectD α lam / binEnt lam ≤ 1 - 1 / betaL α ∧
      binEnt lam / betaL α ≤ Real.log (kernelK α lam)) := by
  set a := 1 - 1 / α
  have ha0 : 0 < a := aParam_pos hα
  have ha1 : a < 1 := aParam_lt_one hα
  have hsymm : ∀ lam : ℝ, defectD α (1 - lam) / binEnt (1 - lam) = defectD α lam / binEnt lam :=
    fun lam => by rw [defectD_symm, binEnt_symm]
  -- Step 1: `D_a' / h'` is strictly increasing on `(0, 1/2)`
  let D' : ℝ → ℝ := fun u => Real.log (1 - a * u) - Real.log (1 - a * (1 - u))
  let h' : ℝ → ℝ := fun u => Real.log (1 - u) - Real.log u
  have hD'_half : D' (1 / 2) = 0 := by dsimp only [D']; ring_nf
  have hh'_half : h' (1 / 2) = 0 := by dsimp only [h']; ring_nf
  have hD'_deriv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivAt D' (-(a * (2 - a)) / (1 - a + a ^ 2 * (u * (1 - u)))) u := fun u hu => by
    have hp1 : 0 < 1 - a * u := one_sub_aParam_mul_pos hα hu.2.le
    have hp2 : 0 < 1 - a * (1 - u) := one_sub_aParam_mul_pos hα (by linarith [hu.1])
    have hlin1 : HasDerivAt (fun x : ℝ => 1 - a * x) (-a) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).const_mul a)).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 - a * x)) (-a / (1 - a * u)) u := hlin1.log hp1.ne'
    have hlin2 : HasDerivAt (fun x : ℝ => 1 - a * (1 - x)) a u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).const_mul a)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - a * (1 - x))) (a / (1 - a * (1 - u))) u := hlin2.log hp2.ne'
    have hprod : (1 - a * u) * (1 - a * (1 - u)) = 1 - a + a ^ 2 * (u * (1 - u)) := by ring
    exact (hd1.sub hd2).congr_deriv (by rw [← hprod]; field_simp [hp1.ne', hp2.ne']; ring)
  have hh'_deriv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivAt h' (-(1 / (u * (1 - u)))) u := fun u hu => by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - u)) u := hsub.log (by linarith [hu.2])
    have hd2 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu.1.ne'
    exact (hd1.sub hd2).congr_deriv (by field_simp [hu.1.ne', (by linarith [hu.2] : 1 - u ≠ 0)]; ring)
  have hratio'_mono : StrictMonoOn (fun u => D' u / h' u) (Ioo (0 : ℝ) (1 / 2)) := by
    -- Apply `strictMono_div_of_deriv_ratio_strictMono` after reflecting `v = 1/2 - u ∈ (0, 1/2)`?
    -- Directly via Cauchy MVT on `[x, y]` and `[y, 1/2]`!
    intro x hx y hy hxy
    have hq_mono : StrictMonoOn (fun u => a * (2 - a) * (u * (1 - u)) / (1 - a + a ^ 2 * (u * (1 - u))))
        (Ioo (0 : ℝ) (1 / 2)) := by
      intro u hu v hv huv
      have htu : 0 < u * (1 - u) := mul_pos hu.1 (by linarith [hu.2])
      have htv : 0 < v * (1 - v) := mul_pos hv.1 (by linarith [hv.2])
      have htlt : u * (1 - u) < v * (1 - v) := by nlinarith [hu.2, hv.2]
      have hdu : 0 < 1 - a + a ^ 2 * (u * (1 - u)) := by nlinarith
      have hdv : 0 < 1 - a + a ^ 2 * (v * (1 - v)) := by nlinarith
      rw [div_lt_div_iff₀ hdu hdv]
      have : 0 < a * (2 - a) * (1 - a) * (v * (1 - v) - u * (1 - u)) := by
        have h1 : 0 < a * (2 - a) * (1 - a) := mul_pos (mul_pos ha0 (by linarith)) (by linarith)
        nlinarith
      nlinarith
    have hh'_pos : ∀ u ∈ Ioo (0 : ℝ) (1 / 2), 0 < h' u := fun u hu => by
      dsimp only [h']; rw [sub_pos]; exact Real.log_lt_log hu.1 (by linarith [hu.2])
    have hD'c : ContinuousOn D' (Icc x (1 / 2)) := fun u hu =>
      (hD'_deriv u ⟨hx.1.trans_le hu.1, by linarith [hu.2]⟩).continuousAt.continuousWithinAt
    have hh'c : ContinuousOn h' (Icc x (1 / 2)) := fun u hu =>
      (hh'_deriv u ⟨hx.1.trans_le hu.1, by linarith [hu.2]⟩).continuousAt.continuousWithinAt
    obtain ⟨c1, hc1, h1⟩ := exists_ratio_hasDerivAt_eq_ratio_slope D'
      (fun u => -(a * (2 - a)) / (1 - a + a ^ 2 * (u * (1 - u)))) hxy
      (hD'c.mono (Icc_subset_Icc_right hy.2.le)) (fun t ht => hD'_deriv t ⟨hx.1.trans ht.1, by linarith [ht.2, hy.2]⟩)
      h' (fun u => -(1 / (u * (1 - u))))
      (hh'c.mono (Icc_subset_Icc_right hy.2.le)) (fun t ht => hh'_deriv t ⟨hx.1.trans ht.1, by linarith [ht.2, hy.2]⟩)
    obtain ⟨c2, hc2, h2⟩ := exists_ratio_hasDerivAt_eq_ratio_slope D'
      (fun u => -(a * (2 - a)) / (1 - a + a ^ 2 * (u * (1 - u)))) hy.2
      (hD'c.mono (Icc_subset_Icc_left hxy.le)) (fun t ht => hD'_deriv t ⟨hy.1.trans ht.1, by linarith [ht.2]⟩)
      h' (fun u => -(1 / (u * (1 - u))))
      (hh'c.mono (Icc_subset_Icc_left hxy.le)) (fun t ht => hh'_deriv t ⟨hy.1.trans ht.1, by linarith [ht.2]⟩)
    rw [hD'_half, hh'_half, zero_sub, zero_sub] at h2
    have hq_eq : ∀ u ∈ Ioo (0 : ℝ) (1 / 2),
        (-(a * (2 - a)) / (1 - a + a ^ 2 * (u * (1 - u)))) / (-(1 / (u * (1 - u)))) =
          a * (2 - a) * (u * (1 - u)) / (1 - a + a ^ 2 * (u * (1 - u))) := fun u hu => by
      have ht : u * (1 - u) ≠ 0 := (mul_pos hu.1 (by linarith [hu.2])).ne'
      have hd_pos : 0 < 1 - a + a ^ 2 * (u * (1 - u)) := by
        have htu : 0 < u * (1 - u) := mul_pos hu.1 (by linarith [hu.2])
        have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
        nlinarith
      field_simp [ht, hd_pos.ne']
    have hc1m : c1 ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hx.1.trans hc1.1, hc1.2.trans hy.2⟩
    have hc2m : c2 ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hy.1.trans hc2.1, hc2.2⟩
    have hqlt : (-(a * (2 - a)) / (1 - a + a ^ 2 * (c1 * (1 - c1)))) / (-(1 / (c1 * (1 - c1)))) <
        (-(a * (2 - a)) / (1 - a + a ^ 2 * (c2 * (1 - c2)))) / (-(1 / (c2 * (1 - c2)))) := by
      rw [hq_eq c1 hc1m, hq_eq c2 hc2m]
      exact hq_mono hc1m hc2m (hc1.2.trans hc2.1)
    have hh'x_gt_y : h' y < h' x := by
      dsimp only [h']
      have h1' : Real.log (1 - y) < Real.log (1 - x) := Real.log_lt_log (by linarith [hy.2]) (by linarith)
      have h2' : Real.log x < Real.log y := Real.log_lt_log hx.1 hxy
      linarith
    have h1' : (D' y - D' x) / (h' y - h' x) =
        (-(a * (2 - a)) / (1 - a + a ^ 2 * (c1 * (1 - c1)))) / (-(1 / (c1 * (1 - c1)))) := by
      have hne1 : h' y - h' x ≠ 0 := by linarith
      have hne2 : -(1 / (c1 * (1 - c1))) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero (mul_pos hc1m.1 (by linarith [hc1m.2])).ne')
      rw [div_eq_div_iff hne1 hne2]; linarith
    have h2' : D' y / h' y =
        (-(a * (2 - a)) / (1 - a + a ^ 2 * (c2 * (1 - c2)))) / (-(1 / (c2 * (1 - c2)))) := by
      have hne1 : h' y ≠ 0 := (hh'_pos y hy).ne'
      have hne2 : -(1 / (c2 * (1 - c2))) ≠ 0 := neg_ne_zero.mpr (one_div_ne_zero (mul_pos hc2m.1 (by linarith [hc2m.2])).ne')
      rw [div_eq_div_iff hne1 hne2]; linarith
    rw [← h1', ← h2'] at hqlt
    have h1'' : (D' x - D' y) / (h' x - h' y) < D' y / h' y := by
      have heq : (D' x - D' y) / (h' x - h' y) = (D' y - D' x) / (h' y - h' x) := by
        rw [← neg_sub (D' y), ← neg_sub (h' y), neg_div_neg_eq]
      rwa [heq]
    have hcross := (div_lt_div_iff₀ (show 0 < h' x - h' y by linarith) (hh'_pos y hy)).mp h1''
    rw [div_lt_div_iff₀ (hh'_pos x hx) (hh'_pos y hy)]
    linarith
  -- Step 2: `D_a / h` is strictly increasing on `(0, 1/2]`
  have hmono : StrictMonoOn (fun lam => defectD α lam / binEnt lam) (Ioc (0 : ℝ) (1 / 2)) :=
    strictMono_div_of_deriv_ratio_strictMono (by norm_num : (0 : ℝ) < 1 / 2)
      (by unfold defectD; simp) (by unfold binEnt; simp)
      (fun u hu => (hasDerivAt_defectD hα hu.1 (by linarith [hu.2])).continuousAt.continuousWithinAt)
      continuous_binEnt.continuousOn
      (fun u hu => hasDerivAt_defectD hα hu.1.le (by linarith [hu.2]))
      (fun u hu => hasDerivAt_binEnt hu.1 (by linarith [hu.2]))
      (fun u hu => by rw [sub_pos]; exact Real.log_lt_log hu.1 (by linarith [hu.2]))
      hratio'_mono
  -- Step 3: `lim_{λ ↓ 0} D_a(λ) / h(λ) = 0`
  have hlim0 : Tendsto (fun lam => defectD α lam / binEnt lam) (𝓝[>] 0) (𝓝 0) := by
    have hup : Tendsto (fun lam : ℝ => (-Real.log (1 - a)) / (Real.log (1 / 2) - Real.log lam))
        (𝓝[>] 0) (𝓝 0) := by
      have hlog : Tendsto (fun lam : ℝ => Real.log (1 / 2) - Real.log lam) (𝓝[>] 0) atTop := by
        have h1 := Real.tendsto_log_nhdsGT_zero
        have h2 : Tendsto (fun lam : ℝ => -Real.log lam) (𝓝[>] 0) atTop :=
          Filter.tendsto_neg_atBot_atTop.comp h1
        simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atTop h2
      exact tendsto_const_nhds.div_atTop hlog
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with lam hlam
      exact div_nonneg (defectD_pos hα hlam.1 (by linarith [hlam.2])).le
        (binEnt_pos hlam.1 (by linarith [hlam.2])).le
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with lam hlam
      obtain ⟨c, hc, hcmvt⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (defectD α) D' hlam.1
        (fun u hu => (hasDerivAt_defectD hα hu.1 (by linarith [hu.2, hlam.2])).continuousAt.continuousWithinAt)
        (fun u hu => hasDerivAt_defectD hα hu.1.le (by linarith [hu.2, hlam.2]))
        binEnt h'
        continuous_binEnt.continuousOn
        (fun u hu => hasDerivAt_binEnt hu.1 (by linarith [hu.2, hlam.2]))
      have hD0 : defectD α 0 = 0 := by unfold defectD; simp
      have hh0 : binEnt 0 = 0 := by unfold binEnt; simp
      rw [hD0, hh0, sub_zero, sub_zero] at hcmvt
      have hhc_pos : 0 < h' c := by
        dsimp only [h']; rw [sub_pos]; exact Real.log_lt_log hc.1 (by linarith [hc.2, hlam.2])
      have heq : defectD α lam / binEnt lam = D' c / h' c := by
        rw [div_eq_div_iff (binEnt_pos hlam.1 (by linarith [hlam.2])).ne' hhc_pos.ne']; linarith
      rw [heq]
      have hD'le : D' c ≤ -Real.log (1 - a) := by
        dsimp only [D']
        have h1 : Real.log (1 - a * c) ≤ 0 := Real.log_nonpos (one_sub_aParam_mul_pos hα (by linarith [hc.2, hlam.2])).le (by nlinarith [hc.1])
        have h2 : Real.log (1 - a) ≤ Real.log (1 - a * (1 - c)) :=
          Real.log_le_log (by linarith) (by nlinarith [hc.1])
        linarith
      have hden_pos : 0 < Real.log (1 / 2) - Real.log lam := by
        rw [sub_pos]; exact Real.log_lt_log hlam.1 hlam.2
      have hden_le : Real.log (1 / 2) - Real.log lam ≤ h' c := by
        dsimp only [h']
        have h1 : Real.log (1 / 2) ≤ Real.log (1 - c) := Real.log_le_log (by norm_num) (by linarith [hc.2, hlam.2])
        have h2 : Real.log c ≤ Real.log lam := Real.log_le_log hc.1 hc.2.le
        linarith
      calc D' c / h' c
          ≤ (-Real.log (1 - a)) / h' c := div_le_div_of_nonneg_right hD'le hhc_pos.le
        _ ≤ (-Real.log (1 - a)) / (Real.log (1 / 2) - Real.log lam) :=
            div_le_div_of_nonneg_left (by linarith [Real.log_neg (show 0 < 1 - a by linarith) (by linarith)])
              hden_pos hden_le
  -- Step 4: Value at `1/2` and global bound
  have hval_half : defectD α (1 / 2) / Real.log 2 = 1 - 1 / betaL α := by
    unfold betaL
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have h2c : Real.log (2 * cStar α) = Real.log 2 - defectD α (1 / 2) := by
      rw [← kernelK_half_div_two hα, mul_div_cancel₀ _ two_ne_zero, log_kernelK, binEnt_half]
    rw [h2c, one_div_div]
    field_simp [hlog2]; ring
  refine ⟨hsymm, hmono, hlim0, hval_half, fun lam hlam => ?_⟩
  have hle : defectD α lam / binEnt lam ≤ defectD α (1 / 2) / Real.log 2 := by
    rw [← binEnt_half]
    rcases le_total lam (1 / 2) with h | h
    · rcases eq_or_lt_of_le h with rfl | hlt
      · exact le_rfl
      · exact (hmono ⟨hlam.1, h⟩ ⟨by norm_num, le_rfl⟩ hlt).le
    · rw [← hsymm lam]
      rcases eq_or_lt_of_le (show 1 - lam ≤ 1 / 2 by linarith) with heq | hlt
      · rw [heq]
      · exact (hmono ⟨by linarith [hlam.2], by linarith⟩ ⟨by norm_num, le_rfl⟩ hlt).le
  rw [hval_half] at hle
  refine ⟨hle, ?_⟩
  rw [log_kernelK]
  have hh_pos : 0 < binEnt lam := binEnt_pos hlam.1 hlam.2
  have hmul := mul_le_mul_of_nonneg_right hle hh_pos.le
  rw [div_mul_cancel₀ _ hh_pos.ne'] at hmul
  linarith [show (1 - 1 / betaL α) * binEnt lam = binEnt lam - binEnt lam / betaL α by ring]

/-! ### Appendix A: Exact radical-hyperplane algebraic bijection (`u* ↔ λ*(t)`) -/

/-- The unique interior root `u* ∈ (1 - t, (1 + √t)²)` of
`(α + 1) u² - 2 (1 + t) u - (α - 1) (1 - t)² = 0`. -/
noncomputable def radicalOptU (α t : ℝ) : ℝ :=
  ((1 + t) + Real.sqrt ((1 + t) ^ 2 + (α ^ 2 - 1) * (1 - t) ^ 2)) / (α + 1)

/-- The radical-hyperplane fraction `λ*(t) = (u* + 1 - t) / (2 u*)`. -/
noncomputable def radicalOptLam (α t : ℝ) : ℝ :=
  (radicalOptU α t + 1 - t) / (2 * radicalOptU α t)

lemma radicalOptU_spec {α t : ℝ} (hα : 1 < α) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    let u := radicalOptU α t
    (α + 1) * u ^ 2 - 2 * (1 + t) * u - (α - 1) * (1 - t) ^ 2 = 0 ∧
    1 - t < u ∧ u < (1 + Real.sqrt t) ^ 2 := by
  intro u
  have hdisc_nn : 0 ≤ (1 + t) ^ 2 + (α ^ 2 - 1) * (1 - t) ^ 2 := by nlinarith
  have hsq : Real.sqrt ((1 + t) ^ 2 + (α ^ 2 - 1) * (1 - t) ^ 2) ^ 2 =
      (1 + t) ^ 2 + (α ^ 2 - 1) * (1 - t) ^ 2 := Real.sq_sqrt hdisc_nn
  have hα1 : (0 : ℝ) < α + 1 := by linarith
  have hquad : (α + 1) * u ^ 2 - 2 * (1 + t) * u - (α - 1) * (1 - t) ^ 2 = 0 := by
    dsimp only [u, radicalOptU]
    field_simp [hα1.ne']
    nlinarith [hsq]
  have hlow : 1 - t < u := by
    dsimp only [u, radicalOptU]
    rw [lt_div_iff₀ hα1]
    have hdiff : (α + 1) * (1 - t) - (1 + t) < Real.sqrt ((1 + t) ^ 2 + (α ^ 2 - 1) * (1 - t) ^ 2) := by
      rcases le_or_gt ((α + 1) * (1 - t) - (1 + t)) 0 with hle | hgt
      · exact hle.trans_lt (Real.sqrt_pos.mpr (by nlinarith))
      · rw [← Real.sqrt_sq hgt.le]
        refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
        nlinarith [sq_nonneg (1 - t), hα, ht0, ht1]
    linarith
  have hhigh : u < (1 + Real.sqrt t) ^ 2 := by
    dsimp only [u, radicalOptU]
    rw [div_lt_iff₀ hα1]
    have hrt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
    have hrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hpos_rhs : 0 < (α + 1) * (1 + Real.sqrt t) ^ 2 - (1 + t) := by
      have : (1 + Real.sqrt t) ^ 2 = 1 + t + 2 * Real.sqrt t := by nlinarith [hrt]
      nlinarith
    rw [show (1 + t) + Real.sqrt ((1 + t) ^ 2 + (α ^ 2 - 1) * (1 - t) ^ 2) <
        (1 + Real.sqrt t) ^ 2 * (α + 1) ↔
        Real.sqrt ((1 + t) ^ 2 + (α ^ 2 - 1) * (1 - t) ^ 2) <
        (α + 1) * (1 + Real.sqrt t) ^ 2 - (1 + t) by constructor <;> intro h <;> linarith]
    rw [← Real.sqrt_sq hpos_rhs.le]
    refine Real.sqrt_lt_sqrt hdisc_nn ?_
    have hsq1 : (1 + Real.sqrt t) ^ 2 = 1 + t + 2 * Real.sqrt t := by nlinarith [hrt]
    have h4 : (1 - t) ^ 2 = (1 + t) ^ 2 - 4 * t := by ring
    -- `((α+1)(1+t+2√t) - (1+t))² - ((1+t)² + (α²-1)(1-t)²) > 0`
    -- = `(α(1+t) + 2(α+1)√t)² - ((1+t)² + (α²-1)((1+t)² - 4t))`
    -- = `4 α (α+1)(1+t)√t + 4(α+1)² t + 4(α²-1) t > 0`!
    rw [hsq1]
    have hdiff_eq : ((α + 1) * (1 + t + 2 * Real.sqrt t) - (1 + t)) ^ 2 -
        ((1 + t) ^ 2 + (α ^ 2 - 1) * (1 - t) ^ 2) =
        4 * α * (α + 1) * (1 + t) * Real.sqrt t + 4 * (α + 1) ^ 2 * t + 4 * (α ^ 2 - 1) * t := by
      calc ((α + 1) * (1 + t + 2 * Real.sqrt t) - (1 + t)) ^ 2 -
            ((1 + t) ^ 2 + (α ^ 2 - 1) * (1 - t) ^ 2)
          = 4 * α * (α + 1) * (1 + t) * Real.sqrt t + 4 * (α + 1) ^ 2 * (Real.sqrt t) ^ 2 + 4 * (α ^ 2 - 1) * t := by ring
        _ = 4 * α * (α + 1) * (1 + t) * Real.sqrt t + 4 * (α + 1) ^ 2 * t + 4 * (α ^ 2 - 1) * t := by rw [hrt]
    have hdiff_pos : 0 < 4 * α * (α + 1) * (1 + t) * Real.sqrt t +
        4 * (α + 1) ^ 2 * t + 4 * (α ^ 2 - 1) * t := by
      have h1 : 0 < 4 * α * (α + 1) * (1 + t) * Real.sqrt t :=
        mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) hα1) (by linarith)) hrt_pos
      have h2 : 0 < 4 * (α + 1) ^ 2 * t := mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hα1)) ht0
      have hα2 : 0 < α ^ 2 - 1 := by
        rw [show α ^ 2 - 1 = (α - 1) * (α + 1) by ring]
        exact mul_pos (by linarith) (by linarith)
      have h3 : 0 < 4 * (α ^ 2 - 1) * t := mul_pos (mul_pos (by norm_num) hα2) ht0
      linarith
    linarith [hdiff_eq, hdiff_pos]
  exact ⟨hquad, hlow, hhigh⟩

set_option maxHeartbeats 400000 in
/-- Exact algebraic bijection of Appendix A: `λ = radicalOptLam α t` satisfies the
Ram–Sason Euler–Lagrange equation `(1 - (1-λ)a)(1-λ) / ((1 - λa)λ) = t` and
`M²(u*)^{-1/(α-1)} / (1 + t) = K_α(λ) t^{1-λ} / (1 + t)`. -/
theorem radical_hyperplane_bijection {α t : ℝ} (hα : 1 < α) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    let u := radicalOptU α t
    let lam := radicalOptLam α t
    let a := 1 - 1 / α
    let M2 := (4 * t) ^ (-α) * u ^ (1 - α) * (4 * t * u - (u - (1 - t)) ^ 2) ^ α
    (1 / 2 ≤ lam ∧ lam < 1) ∧
    ((1 - (1 - lam) * a) * (1 - lam)) / ((1 - lam * a) * lam) = t ∧
    M2 ^ (-(1 / (α - 1))) / (1 + t) = kernelK α lam * t ^ (1 - lam) / (1 + t) := by
  intro u lam a M2
  obtain ⟨hquad, hlow, hhigh⟩ := radicalOptU_spec hα ht0 ht1
  have hu_pos : 0 < u := by linarith
  have ha0 : 0 < a := aParam_pos hα
  have ha1 : a < 1 := aParam_lt_one hα
  have h1a : 1 - a = 1 / α := by dsimp only [a]; ring
  have hlam_ge : 1 / 2 ≤ lam := by
    dsimp only [lam, radicalOptLam]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hlam_lt : lam < 1 := by
    dsimp only [lam, radicalOptLam]; rw [div_lt_one (by positivity)]; linarith
  have hlam_pos : 0 < lam := by linarith
  have h1al : 0 < 1 - a * lam := one_sub_aParam_mul_pos hα hlam_lt.le
  have h1a1l : 0 < 1 - a * (1 - lam) := one_sub_aParam_mul_pos hα (by linarith)
  have h1la : 0 < 1 - lam * a := by linarith [show lam * a = a * lam by ring]
  have h11la : 0 < 1 - (1 - lam) * a := by linarith [show (1 - lam) * a = a * (1 - lam) by ring]
  have h1mt : 1 - t = (2 * lam - 1) * u := by
    change 1 - t = (2 * ((u + 1 - t) / (2 * u)) - 1) * u
    field_simp [hu_pos.ne']; ring
  have hu_eq : u = (1 - a) / (lam * (1 - lam * a)) := by
    have hquad' : (α + 1) * u ^ 2 - 2 * (1 + t) * u - (α - 1) * (1 - t) ^ 2 = 0 := hquad
    have h1 : (α + 1) * u ^ 2 - 2 * (2 - (2 * lam - 1) * u) * u - (α - 1) * ((2 * lam - 1) * u) ^ 2 = 0 := by
      have ht_sum : 1 + t = 2 - (2 * lam - 1) * u := by linarith
      rw [← ht_sum, ← h1mt]; exact hquad'
    have h2 : ((α + 1) + 2 * (2 * lam - 1) - (α - 1) * (2 * lam - 1) ^ 2) * u = 4 := by
      have hmul : (((α + 1) + 2 * (2 * lam - 1) - (α - 1) * (2 * lam - 1) ^ 2) * u - 4) * u = 0 := by
        linarith
      rcases mul_eq_zero.mp hmul with h | h
      · linarith
      · exact absurd h hu_pos.ne'
    have hcoef : (α + 1) + 2 * (2 * lam - 1) - (α - 1) * (2 * lam - 1) ^ 2 = 4 * α * lam * (1 - lam * a) := by
      dsimp only [a]; field_simp [(by linarith : α ≠ 0)]; ring
    rw [hcoef] at h2
    have hden_ne : lam * (1 - lam * a) ≠ 0 := (mul_pos hlam_pos h1la).ne'
    rw [h1a]; field_simp [hden_ne, (by linarith : α ≠ 0)]; linarith
  have ht_eq : ((1 - (1 - lam) * a) * (1 - lam)) / ((1 - lam * a) * lam) = t := by
    have hden_ne : (1 - lam * a) * lam ≠ 0 := (mul_pos h1la hlam_pos).ne'
    have ht' : t = 1 - (2 * lam - 1) * u := by linarith
    rw [ht', hu_eq]
    field_simp [hden_ne]; ring
  have hP_pos : 0 < 4 * t * u - (u - (1 - t)) ^ 2 := by
    have hrt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
    have hfac : 4 * t * u - (u - (1 - t)) ^ 2 = ((1 + Real.sqrt t) ^ 2 - u) * (u - (1 - Real.sqrt t) ^ 2) := by
      nlinarith [hrt]
    have h1 : (1 - Real.sqrt t) ^ 2 ≤ 1 - t := by
      have : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
      nlinarith [hrt]
    rw [hfac]; exact mul_pos (by linarith) (by linarith)
  have hP_eq : 4 * t * u - (u - (1 - t)) ^ 2 = 4 * t * u * (lam / (1 - (1 - lam) * a)) := by
    have h1 : 4 * t * u - (u - (1 - t)) ^ 2 = 4 * u * (1 - lam ^ 2 * u) := by
      have ht' : t = 1 - (2 * lam - 1) * u := by linarith
      rw [h1mt, ht']; ring
    have h2 : 1 - lam ^ 2 * u = (1 - lam) / (1 - lam * a) := by
      rw [hu_eq]
      field_simp [h1la.ne', hlam_pos.ne']; ring
    have h3 : (1 - lam) / (1 - lam * a) = t * (lam / (1 - (1 - lam) * a)) := by
      rw [← ht_eq]
      field_simp [h1la.ne', h11la.ne', hlam_pos.ne']
    rw [h1, h2, h3]; ring
  have hM2_eq : M2 = ((1 - a) * lam ^ (α - 1)) / ((1 - lam * a) * (1 - (1 - lam) * a) ^ α) := by
    have h4tu : 0 < 4 * t * u := by positivity
    have hl_div_pos : 0 < lam / (1 - (1 - lam) * a) := div_pos hlam_pos h11la
    dsimp only [M2]
    rw [hP_eq, Real.mul_rpow h4tu.le hl_div_pos.le,
      Real.mul_rpow (by positivity) hu_pos.le,
      Real.div_rpow hlam_pos.le h11la.le]
    have h4t_cancel : (4 * t) ^ (-α) * (4 * t) ^ α = 1 := by
      rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
    have hu_pow : u ^ (1 - α) * u ^ α = u := by
      rw [← Real.rpow_add hu_pos, sub_add_cancel, Real.rpow_one]
    have hrearr : (4 * t) ^ (-α) * u ^ (1 - α) * ((4 * t) ^ α * u ^ α * (lam ^ α / (1 - (1 - lam) * a) ^ α)) =
        ((4 * t) ^ (-α) * (4 * t) ^ α) * (u ^ (1 - α) * u ^ α) * (lam ^ α / (1 - (1 - lam) * a) ^ α) := by ring
    rw [hrearr, h4t_cancel, one_mul, hu_pow, hu_eq]
    have hlam_pow : lam ^ α = lam * lam ^ (α - 1) := by
      rw [mul_comm, ← Real.rpow_add_one hlam_pos.ne', sub_add_cancel]
    rw [hlam_pow]
    have hden2 : (1 - (1 - lam) * a) ^ α ≠ 0 := (Real.rpow_pos_of_pos h11la _).ne'
    field_simp [h1la.ne', hden2, hlam_pos.ne']
  refine ⟨⟨hlam_ge, hlam_lt⟩, ht_eq, ?_⟩
  congr 1
  have hM2_pos : 0 < M2 := by
    rw [hM2_eq]
    exact div_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hlam_pos _))
      (mul_pos h1la (Real.rpow_pos_of_pos h11la _))
  have hrhs_pos : 0 < kernelK α lam * t ^ (1 - lam) :=
    mul_pos (kernelK_pos α lam) (Real.rpow_pos_of_pos ht0 _)
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (Real.rpow_pos_of_pos hM2_pos _)) (Set.mem_Ioi.2 hrhs_pos) ?_
  rw [Real.log_rpow hM2_pos, Real.log_mul (kernelK_pos α lam).ne' (Real.rpow_pos_of_pos ht0 _).ne',
    Real.log_rpow ht0, kernelK_eq_formula hα hlam_pos hlam_lt]
  have hcomm1 : 1 - lam * a = 1 - a * lam := by ring
  have hcomm2 : 1 - (1 - lam) * a = 1 - a * (1 - lam) := by ring
  have hM2_eq' : M2 = ((1 / α) * lam ^ (α - 1)) / ((1 - a * lam) * (1 - a * (1 - lam)) ^ α) := by
    rw [hM2_eq, h1a, hcomm1, hcomm2]
  have ht_eq' : t = ((1 - a * (1 - lam)) * (1 - lam)) / ((1 - a * lam) * lam) := by
    rw [← ht_eq, hcomm1, hcomm2]
  rw [hM2_eq', ht_eq',
    Real.log_div (by positivity) (mul_pos h1al (Real.rpow_pos_of_pos h1a1l _)).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hlam_pos _).ne',
    Real.log_mul h1al.ne' (Real.rpow_pos_of_pos h1a1l _).ne',
    Real.log_rpow hlam_pos, Real.log_rpow h1a1l,
    Real.log_div (mul_pos (Real.rpow_pos_of_pos h1al _) (Real.rpow_pos_of_pos h1a1l _)).ne'
      (mul_pos (mul_pos (Real.rpow_pos_of_pos hlam_pos _) (Real.rpow_pos_of_pos (by linarith) _))
        (Real.rpow_pos_of_pos (by positivity) _)).ne',
    Real.log_mul (Real.rpow_pos_of_pos h1al _).ne' (Real.rpow_pos_of_pos h1a1l _).ne',
    Real.log_mul (mul_pos (Real.rpow_pos_of_pos hlam_pos _) (Real.rpow_pos_of_pos (by linarith) _)).ne'
      (Real.rpow_pos_of_pos (by positivity) _).ne',
    Real.log_mul (Real.rpow_pos_of_pos hlam_pos _).ne' (Real.rpow_pos_of_pos (by linarith) _).ne',
    Real.log_rpow h1al, Real.log_rpow h1a1l, Real.log_rpow hlam_pos,
    Real.log_rpow (show 0 < 1 - lam by linarith), Real.log_rpow (show 0 < 1 / α by positivity),
    Real.log_div (mul_pos h1a1l (by linarith : 0 < 1 - lam)).ne' (mul_pos h1al hlam_pos).ne',
    Real.log_mul h1a1l.ne' (by linarith : 1 - lam ≠ 0), Real.log_mul h1al.ne' hlam_pos.ne']
  have hα1 : α - 1 ≠ 0 := by linarith
  field_simp [hα1]; ring

/-! ### Theorem 5(1) monotonicity: `c_RS(α, t)` strictly decreasing on `(0, 1]` -/

lemma cRS_eq_at_radicalOptLam {α t : ℝ} (hα : 1 < α) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    cRS α t = kernelK α (radicalOptLam α t) * t ^ (1 - radicalOptLam α t) / (1 + t) := by
  set lam0 := radicalOptLam α t
  set a := 1 - 1 / α
  obtain ⟨⟨hlam0_ge, hlam0_lt⟩, hEL, _⟩ := radical_hyperplane_bijection hα ht0 ht1
  have hlam0_pos : 0 < lam0 := by linarith
  -- Show `ψ(λ) = ln(K_α(λ) t^{1-λ})` is maximized at `λ = lam0` on `(0, 1)`
  let ψ : ℝ → ℝ := fun lam => binEnt lam - defectD α lam + (1 - lam) * Real.log t
  have hψ_deriv : ∀ lam ∈ Ioo (0 : ℝ) 1,
      HasDerivAt ψ (Real.log ((1 - a * (1 - lam)) * (1 - lam) / ((1 - a * lam) * lam)) - Real.log t) lam := by
    intro lam hlam
    have h1 := (hasDerivAt_binEnt hlam.1 hlam.2).sub (hasDerivAt_defectD hα hlam.1.le hlam.2.le)
    have h2 : HasDerivAt (fun x => (1 - x) * Real.log t) (-Real.log t) lam := by
      simpa using ((hasDerivAt_const lam (1 : ℝ)).sub (hasDerivAt_id lam)).mul_const (Real.log t)
    convert h1.add h2 using 1
    have hp1 : 0 < 1 - a * lam := one_sub_aParam_mul_pos hα hlam.2.le
    have hp2 : 0 < 1 - a * (1 - lam) := one_sub_aParam_mul_pos hα (by linarith [hlam.1])
    rw [Real.log_div (mul_pos hp2 (by linarith [hlam.2])).ne' (mul_pos hp1 hlam.1).ne',
      Real.log_mul hp2.ne' (by linarith [hlam.2]), Real.log_mul hp1.ne' hlam.1.ne']
    ring
  have hψ'_pos : ∀ lam ∈ Ioo (0 : ℝ) lam0,
      0 < Real.log ((1 - a * (1 - lam)) * (1 - lam) / ((1 - a * lam) * lam)) - Real.log t := fun lam hlam => by
    rw [sub_pos, ← hEL]
    have hp1 : 0 < 1 - a * lam := one_sub_aParam_mul_pos hα (by linarith [hlam.2, hlam0_lt])
    have hp2 : 0 < 1 - a * (1 - lam) := one_sub_aParam_mul_pos hα (by linarith [hlam.1])
    have hp1' : 0 < 1 - a * lam0 := one_sub_aParam_mul_pos hα hlam0_lt.le
    have hp2' : 0 < 1 - a * (1 - lam0) := one_sub_aParam_mul_pos hα (by linarith)
    refine Real.log_lt_log (div_pos (mul_pos (by linarith [hp2', show (1 - lam0) * a = a * (1 - lam0) by ring]) (by linarith))
      (mul_pos (by linarith [hp1', show lam0 * a = a * lam0 by ring]) hlam0_pos)) ?_
    have hcomm1 : (1 - (1 - lam0) * a) * (1 - lam0) = (1 - a * (1 - lam0)) * (1 - lam0) := by ring
    have hcomm2 : (1 - lam0 * a) * lam0 = (1 - a * lam0) * lam0 := by ring
    rw [hcomm1, hcomm2, div_lt_div_iff₀ (mul_pos hp1' hlam0_pos) (mul_pos hp1 hlam.1)]
    have ha0 : 0 < a := aParam_pos hα
    have ha1 : a < 1 := aParam_lt_one hα
    have hfac : (1 - a * (1 - lam)) * (1 - lam) * ((1 - a * lam0) * lam0) -
        (1 - a * (1 - lam0)) * (1 - lam0) * ((1 - a * lam) * lam) =
        (1 - a) * (lam0 - lam) * ((1 - a) + a * (1 - lam) * (1 - lam0) + a * lam * lam0) := by ring
    have hpos_fac : 0 < (1 - a) * (lam0 - lam) * ((1 - a) + a * (1 - lam) * (1 - lam0) + a * lam * lam0) := by
      have h1 : 0 < 1 - a := by linarith
      have h2 : 0 < lam0 - lam := by linarith [hlam.2]
      have h3 : 0 < (1 - a) + a * (1 - lam) * (1 - lam0) + a * lam * lam0 := by
        have ht1 : 0 < a * (1 - lam) * (1 - lam0) := mul_pos (mul_pos ha0 (by linarith [hlam.2, hlam0_lt])) (by linarith)
        have ht2 : 0 < a * lam * lam0 := mul_pos (mul_pos ha0 hlam.1) hlam0_pos
        linarith
      exact mul_pos (mul_pos h1 h2) h3
    linarith
  have hψ'_neg : ∀ lam ∈ Ioo lam0 1,
      Real.log ((1 - a * (1 - lam)) * (1 - lam) / ((1 - a * lam) * lam)) - Real.log t < 0 := fun lam hlam => by
    rw [sub_neg, ← hEL]
    have hp1 : 0 < 1 - a * lam := one_sub_aParam_mul_pos hα hlam.2.le
    have hp2 : 0 < 1 - a * (1 - lam) := one_sub_aParam_mul_pos hα (by linarith [hlam.1])
    have hp1' : 0 < 1 - a * lam0 := one_sub_aParam_mul_pos hα hlam0_lt.le
    have hp2' : 0 < 1 - a * (1 - lam0) := one_sub_aParam_mul_pos hα (by linarith)
    refine Real.log_lt_log (div_pos (mul_pos hp2 (by linarith [hlam.2])) (mul_pos hp1 (by linarith [hlam.1]))) ?_
    have hcomm1 : (1 - (1 - lam0) * a) * (1 - lam0) = (1 - a * (1 - lam0)) * (1 - lam0) := by ring
    have hcomm2 : (1 - lam0 * a) * lam0 = (1 - a * lam0) * lam0 := by ring
    rw [hcomm1, hcomm2, div_lt_div_iff₀ (mul_pos hp1 (by linarith [hlam.1])) (mul_pos hp1' hlam0_pos)]
    have ha0 : 0 < a := aParam_pos hα
    have ha1 : a < 1 := aParam_lt_one hα
    have hfac : (1 - a * (1 - lam0)) * (1 - lam0) * ((1 - a * lam) * lam) -
        (1 - a * (1 - lam)) * (1 - lam) * ((1 - a * lam0) * lam0) =
        (1 - a) * (lam - lam0) * ((1 - a) + a * (1 - lam) * (1 - lam0) + a * lam * lam0) := by ring
    have hpos_fac : 0 < (1 - a) * (lam - lam0) * ((1 - a) + a * (1 - lam) * (1 - lam0) + a * lam * lam0) := by
      have h1 : 0 < 1 - a := by linarith
      have h2 : 0 < lam - lam0 := by linarith [hlam.1]
      have h3 : 0 < (1 - a) + a * (1 - lam) * (1 - lam0) + a * lam * lam0 := by
        have ht1 : 0 < a * (1 - lam) * (1 - lam0) := mul_pos (mul_pos ha0 (by linarith [hlam.2])) (by linarith)
        have ht2 : 0 < a * lam * lam0 := mul_pos (mul_pos ha0 (by linarith [hlam.1])) hlam0_pos
        linarith
      exact mul_pos (mul_pos h1 h2) h3
    linarith
  have hmax : ∀ lam ∈ Ioo (0 : ℝ) 1,
      kernelK α lam * t ^ (1 - lam) / (1 + t) ≤ kernelK α lam0 * t ^ (1 - lam0) / (1 + t) := fun lam hlam => by
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have hle_ψ : ψ lam ≤ ψ lam0 := by
      rcases lt_trichotomy lam lam0 with hlt | rfl | hgt
      · have hcont : ContinuousOn ψ (Icc lam lam0) := fun x hx =>
          (hψ_deriv x ⟨hlam.1.trans_le hx.1, hx.2.trans_lt hlam0_lt⟩).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ ψ (Ioo lam lam0) := fun x hx =>
          (hψ_deriv x ⟨hlam.1.trans hx.1, hx.2.trans hlam0_lt⟩).differentiableAt.differentiableWithinAt
        obtain ⟨c, hc, hcmvt⟩ := exists_deriv_eq_slope ψ hlt hcont hdiff
        rw [(hψ_deriv c ⟨hlam.1.trans hc.1, hc.2.trans hlam0_lt⟩).deriv] at hcmvt
        have hpos : 0 < (ψ lam0 - ψ lam) / (lam0 - lam) :=
          hcmvt ▸ hψ'_pos c ⟨hlam.1.trans hc.1, hc.2⟩
        have := (div_pos_iff_of_pos_right (by linarith)).mp hpos
        linarith
      · exact le_rfl
      · have hcont : ContinuousOn ψ (Icc lam0 lam) := fun x hx =>
          (hψ_deriv x ⟨hlam0_pos.trans_le hx.1, hx.2.trans_lt hlam.2⟩).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ ψ (Ioo lam0 lam) := fun x hx =>
          (hψ_deriv x ⟨hlam0_pos.trans hx.1, hx.2.trans hlam.2⟩).differentiableAt.differentiableWithinAt
        obtain ⟨c, hc, hcmvt⟩ := exists_deriv_eq_slope ψ hgt hcont hdiff
        rw [(hψ_deriv c ⟨hlam0_pos.trans hc.1, hc.2.trans hlam.2⟩).deriv] at hcmvt
        have hneg : (ψ lam - ψ lam0) / (lam - lam0) < 0 :=
          hcmvt ▸ hψ'_neg c ⟨hc.1, hc.2.trans hlam.2⟩
        have := (div_neg_iff.mp hneg).resolve_left (fun h => by linarith [h.2])
        linarith [this.1]
    have hexp_eq : ∀ u : ℝ, kernelK α u * t ^ (1 - u) = Real.exp (ψ u) := fun u => by
      unfold kernelK; dsimp only [ψ]
      rw [Real.exp_add, Real.rpow_def_of_pos ht0, mul_comm (Real.log t)]
    rw [hexp_eq, hexp_eq]
    exact Real.exp_le_exp.mpr hle_ψ
  unfold cRS
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, lam0, ⟨hlam0_pos, hlam0_lt⟩, rfl⟩ ?_
    rintro y ⟨lam, hlam, rfl⟩
    exact hmax lam hlam
  · refine le_csSup ⟨kernelK α lam0 * t ^ (1 - lam0) / (1 + t), ?_⟩ ⟨lam0, ⟨hlam0_pos, hlam0_lt⟩, rfl⟩
    rintro y ⟨lam, hlam, rfl⟩
    exact hmax lam hlam

lemma cRS_one_eq_cStar {α : ℝ} (hα : 1 < α) : cRS α 1 = cStar α := by
  rw [cRS_eq_at_radicalOptLam hα zero_lt_one le_rfl]
  have hu1 : radicalOptU α 1 = 4 / (α + 1) := by
    unfold radicalOptU; norm_num
    have hsq : Real.sqrt (4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]; ring
  have hlam1 : radicalOptLam α 1 = 1 / 2 := by
    unfold radicalOptLam; rw [hu1]; field_simp [(by linarith : α + 1 ≠ 0)]; ring
  rw [hlam1, Real.one_rpow, mul_one, show (1 : ℝ) + 1 = 2 by norm_num, kernelK_half_div_two hα]

set_option maxHeartbeats 600000 in
/-- **Theorem 5(1) monotonicity:** `c_RS(α, t)` is strictly decreasing on `(0, 1]` with
`c_RS(α, 1) = c_*(α)` and `lim_{t → 0+} c_RS(α, t) = 1`. -/
theorem cRS_strictAnti_and_limits {α : ℝ} (hα : 1 < α) :
    StrictAntiOn (cRS α) (Ioc (0 : ℝ) 1) ∧
    cRS α 1 = cStar α ∧
    Tendsto (cRS α) (𝓝[>] 0) (𝓝 1) := by
  -- For `0 < t1 < t2 ≤ 1`, use the envelope inequality:
  -- `cRS α t2 = K_α(lam2) t2^{1 - lam2} / (1 + t2) < K_α(lam2) t1^{1 - lam2} / (1 + t1) ≤ cRS α t1`!
  -- Wait: `t ↦ t^{1 - lam} / (1 + t)` has derivative `t^{-lam} (1 - (1 + t) lam) / (1 + t)² < 0`
  -- whenever `(1 + t) lam > 1`! And at `lam2 = radicalOptLam α t2`:
  -- for `t2 < 1`, `(1 + t2) lam2 > 1` holds! Wait: for `t1 < t2`, `(1 + t) lam2 > 1` might fail at small `t1`!
  -- Instead, compare via `s ↦ t^{1-lam}/(1+t)` directly using the derivative on `[t1, t2]` for `t ↦ cRS α t`!
  -- Even simpler: `t ↦ ln cRS α t = ψ(lam*(t), t) - ln(1+t)` is locally Lipschitz / differentiable with
  -- derivative `(1 - (1 + t) lam*(t)) / (t (1 + t)) < 0` on `(0, 1)`!
  have hlam_gt : ∀ t ∈ Ioo (0 : ℝ) 1, 1 < (1 + t) * radicalOptLam α t := fun t ht => by
    set lam := radicalOptLam α t
    set a := 1 - 1 / α
    obtain ⟨⟨hlam_ge, hlam_lt⟩, hEL, _⟩ := radical_hyperplane_bijection hα ht.1 ht.2.le
    have hlam_gt_half : 1 / 2 < lam := by
      rcases eq_or_lt_of_le hlam_ge with heq | hgt
      · exfalso
        rw [← heq] at hEL
        have hp : 0 < 1 - 1 / 2 * a := by linarith [one_sub_aParam_mul_pos hα (by norm_num : (1 / 2 : ℝ) ≤ 1)]
        have hnum_eq : (1 - (1 - 1 / 2) * a) * (1 - 1 / 2) = (1 - 1 / 2 * a) * (1 / 2) := by ring
        have : ((1 - (1 - 1 / 2) * a) * (1 - 1 / 2)) / ((1 - 1 / 2 * a) * (1 / 2)) = 1 := by
          rw [hnum_eq, div_self (mul_pos hp (by norm_num)).ne']
        linarith [ht.2]
      · exact hgt
    have ha0 : 0 < a := aParam_pos hα
    have h1la : 0 < 1 - lam * a := by linarith [one_sub_aParam_mul_pos hα hlam_lt.le, show lam * a = a * lam by ring]
    have hratio_gt : 1 < (1 - (1 - lam) * a) / (1 - lam * a) := by
      rw [one_lt_div h1la]; nlinarith
    have ht_gt : (1 - lam) / lam < t := by
      rw [← hEL, ← div_mul_div_comm]
      exact lt_mul_of_one_lt_left (div_pos (by linarith) (by linarith)) hratio_gt
    have := (div_lt_iff₀ (by linarith : 0 < lam)).mp ht_gt
    linarith
  have hanti : StrictAntiOn (cRS α) (Ioc (0 : ℝ) 1) := by
    -- By local-to-global strict antitone: for any `t ∈ (0, 1)`, since `(1 + t) * lam*(t) > 1`,
    -- `cRS α s < cRS α t` for `s > t` sufficiently close? Even cleaner: compute `HasDerivAt (fun t => Real.log (cRS α t))`!
    -- Wait: `t ↦ radicalOptU α t` and `t ↦ radicalOptLam α t` are smooth on `(0, 1)`, so chain rule gives
    -- `HasDerivAt (fun t => Real.log (cRS α t)) ((1 - (1 + t) * radicalOptLam α t) / (t * (1 + t))) t` directly!
    have hderiv_log : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun s => Real.log (cRS α s)) ((1 - (1 + t) * radicalOptLam α t) / (t * (1 + t))) t := by
      intro t ht
      have hev : (fun s => Real.log (cRS α s)) =ᶠ[𝓝 t]
          (fun s => binEnt (radicalOptLam α s) - defectD α (radicalOptLam α s) +
            (1 - radicalOptLam α s) * Real.log s - Real.log (1 + s)) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        rw [cRS_eq_at_radicalOptLam hα hs.1 hs.2.le,
          Real.log_div (mul_pos (kernelK_pos α _) (Real.rpow_pos_of_pos hs.1 _)).ne' (by linarith [hs.1]),
          Real.log_mul (kernelK_pos α _).ne' (Real.rpow_pos_of_pos hs.1 _).ne',
          log_kernelK, Real.log_rpow hs.1]
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      -- `radicalOptLam α` is differentiable at `t`
      have hdisc_pos : 0 < (1 + t) ^ 2 + (α ^ 2 - 1) * (1 - t) ^ 2 := by nlinarith [ht.1]
      have hu_diff : DifferentiableAt ℝ (radicalOptU α) t := by
        unfold radicalOptU
        have h1 : DifferentiableAt ℝ (fun s => (1 + s) ^ 2 + (α ^ 2 - 1) * (1 - s) ^ 2) t := by fun_prop
        have h2 : DifferentiableAt ℝ (fun s => Real.sqrt ((1 + s) ^ 2 + (α ^ 2 - 1) * (1 - s) ^ 2)) t :=
          (Real.hasDerivAt_sqrt hdisc_pos.ne').differentiableAt.comp t h1
        exact ((differentiableAt_const (1 : ℝ) |>.add differentiableAt_id).add h2).div_const (α + 1)
      obtain ⟨_, hlow, _⟩ := radicalOptU_spec hα ht.1 ht.2.le
      have hu_pos : 0 < radicalOptU α t := by linarith [ht.2]
      have hlam_diff : DifferentiableAt ℝ (radicalOptLam α) t := by
        unfold radicalOptLam
        exact ((hu_diff.add (differentiableAt_const (1 : ℝ))).sub differentiableAt_id).div
          (hu_diff.const_mul 2) (by positivity)
      have hL' : HasDerivAt (radicalOptLam α) (deriv (radicalOptLam α) t) t := hlam_diff.hasDerivAt
      set L' := deriv (radicalOptLam α) t
      obtain ⟨⟨hlam_ge, hlam_lt⟩, hEL, _⟩ := radical_hyperplane_bijection hα ht.1 ht.2.le
      have hlam_pos : 0 < radicalOptLam α t := by linarith
      have h1 := ((hasDerivAt_binEnt hlam_pos hlam_lt).sub
        (hasDerivAt_defectD hα hlam_pos.le hlam_lt.le)).comp t hL'
      have h2 := ((hasDerivAt_const t (1 : ℝ)).sub hL').mul (Real.hasDerivAt_log ht.1.ne')
      have h3 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
        have hadd : HasDerivAt (fun s : ℝ => 1 + s) 1 t :=
          ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ => rfl) |>.congr_deriv (by ring)
        exact hadd.log (by linarith [ht.1])
      refine ((h1.add h2).sub h3).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
      -- The `L'` coefficient vanishes by the Euler–Lagrange equation `hEL`!
      set lam := radicalOptLam α t
      set a := 1 - 1 / α
      have hp1 : 0 < 1 - a * lam := one_sub_aParam_mul_pos hα hlam_lt.le
      have hp2 : 0 < 1 - a * (1 - lam) := one_sub_aParam_mul_pos hα (by linarith)
      have hvanish : (Real.log (1 - lam) - Real.log lam -
          (Real.log (1 - a * lam) - Real.log (1 - a * (1 - lam)))) - Real.log t = 0 := by
        rw [← hEL]
        have hcomm1 : (1 - (1 - lam) * a) * (1 - lam) = (1 - a * (1 - lam)) * (1 - lam) := by ring
        have hcomm2 : (1 - lam * a) * lam = (1 - a * lam) * lam := by ring
        rw [hcomm1, hcomm2,
          Real.log_div (mul_pos hp2 (by linarith)).ne' (mul_pos hp1 hlam_pos).ne',
          Real.log_mul hp2.ne' (by linarith), Real.log_mul hp1.ne' hlam_pos.ne']
        ring
      have hmul0 : (Real.log (1 - lam) - Real.log lam -
          (Real.log (1 - a * lam) - Real.log (1 - a * (1 - lam))) - Real.log t) * L' = 0 := by
        rw [hvanish, zero_mul]
      change ((Real.log (1 - lam) - Real.log lam -
          (Real.log (1 - a * lam) - Real.log (1 - a * (1 - lam)))) * L' +
          ((0 - L') * Real.log t + (1 - lam) * t⁻¹)) - 1 / (1 + t) =
        (1 - (1 + t) * lam) / (t * (1 + t))
      have hsimp : (Real.log (1 - lam) - Real.log lam -
          (Real.log (1 - a * lam) - Real.log (1 - a * (1 - lam)))) * L' +
          ((0 - L') * Real.log t + (1 - lam) * t⁻¹) = (1 - lam) * t⁻¹ := by linarith [hmul0]
      rw [hsimp]
      field_simp [ht.1.ne', (by linarith [ht.1] : 1 + t ≠ 0)]; ring
    have hcont_log : ContinuousOn (fun s => Real.log (cRS α s)) (Ioc (0 : ℝ) 1) := by
      intro t ht
      have hdisc_pos : 0 < (1 + t) ^ 2 + (α ^ 2 - 1) * (1 - t) ^ 2 := by nlinarith [ht.1]
      obtain ⟨_, hlow, _⟩ := radicalOptU_spec hα ht.1 ht.2
      have hu_pos : 0 < radicalOptU α t := by linarith [ht.2]
      obtain ⟨⟨hlam_ge, hlam_lt⟩, _, _⟩ := radical_hyperplane_bijection hα ht.1 ht.2
      have hlam_pos : 0 < radicalOptLam α t := by linarith
      have hc_u : ContinuousAt (radicalOptU α) t := by
        unfold radicalOptU
        have h1 : ContinuousAt (fun s => (1 + s) ^ 2 + (α ^ 2 - 1) * (1 - s) ^ 2) t := by fun_prop
        exact ((continuousAt_const.add continuousAt_id).add (Real.continuous_sqrt.continuousAt.comp h1)).div_const _
      have hc_lam : ContinuousAt (radicalOptLam α) t := by
        unfold radicalOptLam
        exact ((hc_u.add continuousAt_const).sub continuousAt_id).div (hc_u.const_mul 2) (by positivity)
      have hc_expr : ContinuousAt (fun s => binEnt (radicalOptLam α s) - defectD α (radicalOptLam α s) +
          (1 - radicalOptLam α s) * Real.log s - Real.log (1 + s)) t := by
        have hc_b : ContinuousAt (fun s => binEnt (radicalOptLam α s)) t :=
          ((hasDerivAt_binEnt hlam_pos hlam_lt).continuousAt).comp hc_lam
        have hc_d : ContinuousAt (fun s => defectD α (radicalOptLam α s)) t :=
          ((hasDerivAt_defectD hα hlam_pos.le hlam_lt.le).continuousAt).comp hc_lam
        have hc_l : ContinuousAt (fun s => (1 - radicalOptLam α s) * Real.log s) t :=
          (continuousAt_const.sub hc_lam).mul (Real.continuousAt_log ht.1.ne')
        have hc_1s : ContinuousAt (fun s => Real.log (1 + s)) t :=
          (Real.continuousAt_log (by linarith [ht.1])).comp (continuousAt_const.add continuousAt_id)
        exact ((hc_b.sub hc_d).add hc_l).sub hc_1s
      refine (hc_expr.continuousWithinAt).congr (fun s hs => ?_) ?_
      · rw [cRS_eq_at_radicalOptLam hα hs.1 hs.2,
          Real.log_div (mul_pos (kernelK_pos α _) (Real.rpow_pos_of_pos hs.1 _)).ne' (by linarith [hs.1]),
          Real.log_mul (kernelK_pos α _).ne' (Real.rpow_pos_of_pos hs.1 _).ne',
          log_kernelK, Real.log_rpow hs.1]
      · rw [cRS_eq_at_radicalOptLam hα ht.1 ht.2,
          Real.log_div (mul_pos (kernelK_pos α _) (Real.rpow_pos_of_pos ht.1 _)).ne' (by linarith [ht.1]),
          Real.log_mul (kernelK_pos α _).ne' (Real.rpow_pos_of_pos ht.1 _).ne',
          log_kernelK, Real.log_rpow ht.1]
    intro t1 ht1 t2 ht2 hlt
    have hlog_lt : Real.log (cRS α t2) < Real.log (cRS α t1) := by
      obtain ⟨c, hc, hcmvt⟩ := exists_deriv_eq_slope (fun s => Real.log (cRS α s)) hlt
        (hcont_log.mono (Icc_subset_Ioc_iff hlt.le |>.mpr ⟨ht1.1, ht2.2⟩))
        (fun s hs => (hderiv_log s ⟨ht1.1.trans hs.1, hs.2.trans_le ht2.2⟩).differentiableAt.differentiableWithinAt)
      have hcm : c ∈ Ioo (0 : ℝ) 1 := ⟨ht1.1.trans hc.1, hc.2.trans_le ht2.2⟩
      rw [(hderiv_log c hcm).deriv] at hcmvt
      have hneg : (1 - (1 + c) * radicalOptLam α c) / (c * (1 + c)) < 0 :=
        div_neg_of_neg_of_pos (by linarith [hlam_gt c hcm]) (mul_pos hcm.1 (by linarith [hcm.1]))
      have hslope_neg : (Real.log (cRS α t2) - Real.log (cRS α t1)) / (t2 - t1) < 0 := hcmvt ▸ hneg
      have := (div_neg_iff.mp hslope_neg).resolve_left (fun h => by linarith [h.2])
      linarith [this.1]
    have hcpos : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < cRS α t := fun t ht => by
      rw [cRS_eq_at_radicalOptLam hα ht.1 ht.2]
      exact div_pos (mul_pos (kernelK_pos α _) (Real.rpow_pos_of_pos ht.1 _)) (by linarith [ht.1])
    exact (Real.log_lt_log_iff (hcpos t2 ht2) (hcpos t1 ht1)).mp hlog_lt
  -- Limit `cRS α t → 1` as `t → 0+`
  have hlim0 : Tendsto (cRS α) (𝓝[>] 0) (𝓝 1) := by
    -- Lower bound: evaluate at `lam = 1 / (1 + t) ∈ (0, 1)`, giving `exp(-defectD α (1/(1+t))) → 1`!
    -- Upper bound: `cRS α t ≤ 1` because at `lam0 = radicalOptLam α t`,
    -- `K_α(lam0) t^{1-lam0} / (1 + t) = exp(h(lam0) - D_a(lam0) + (1-lam0) ln t - ln(1+t)) ≤ 1`
    -- since `h(lam0) + (1-lam0) ln t - ln(1+t) = -KL(Bern(lam0) || Bern(1/(1+t))) ≤ 0` and `D_a(lam0) > 0`!
    have hupper : ∀ t ∈ Ioo (0 : ℝ) 1, cRS α t ≤ 1 := fun t ht => by
      rw [cRS_eq_at_radicalOptLam hα ht.1 ht.2.le]
      set lam := radicalOptLam α t
      obtain ⟨⟨hlam_ge, hlam_lt⟩, _, _⟩ := radical_hyperplane_bijection hα ht.1 ht.2.le
      have hlam_pos : 0 < lam := by linarith
      have hle : kernelK α lam * t ^ (1 - lam) ≤ 1 + t := by
        have h1 : Real.log (kernelK α lam * t ^ (1 - lam)) ≤ Real.log (1 + t) := by
          rw [Real.log_mul (kernelK_pos α _).ne' (Real.rpow_pos_of_pos ht.1 _).ne',
            log_kernelK, Real.log_rpow ht.1]
          have hDpos := defectD_pos hα hlam_pos hlam_lt
          -- Show `binEnt lam + (1 - lam) * Real.log t ≤ Real.log (1 + t)`
          -- i.e. `lam * log(1 / (lam * (1+t))) + (1-lam) * log(t / ((1-lam)*(1+t))) ≤ 0` by `log x ≤ x - 1`!
          have h1t : 0 < 1 + t := by linarith [ht.1]
          have h1ml : 0 < 1 - lam := by linarith
          have hkl1 := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos hlam_pos h1t))
          have hkl2 := Real.log_le_sub_one_of_pos (div_pos ht.1 (mul_pos h1ml h1t))
          rw [Real.log_div one_ne_zero (mul_pos hlam_pos (by linarith [ht.1])).ne',
            Real.log_one, Real.log_mul hlam_pos.ne' (by linarith [ht.1])] at hkl1
          rw [Real.log_div ht.1.ne' (mul_pos (by linarith) (by linarith [ht.1])).ne',
            Real.log_mul (by linarith) (by linarith [ht.1])] at hkl2
          have hm1 := mul_le_mul_of_nonneg_left hkl1 hlam_pos.le
          have hm2 := mul_le_mul_of_nonneg_left hkl2 (show 0 ≤ 1 - lam by linarith)
          have hsum : lam * (1 / (lam * (1 + t)) - 1) + (1 - lam) * (t / ((1 - lam) * (1 + t)) - 1) = 0 := by
            field_simp [hlam_pos.ne', (by linarith : 1 - lam ≠ 0), (by linarith [ht.1] : 1 + t ≠ 0)]; ring
          unfold binEnt; linarith
        exact (Real.log_le_log_iff (mul_pos (kernelK_pos α _) (Real.rpow_pos_of_pos ht.1 _)) (by linarith [ht.1])).mp h1
      exact (div_le_one (by linarith [ht.1])).mpr hle
    have hlower : ∀ t ∈ Ioo (0 : ℝ) 1, Real.exp (-defectD α (1 / (1 + t))) ≤ cRS α t := fun t ht => by
      have h1t : 0 < 1 + t := by linarith [ht.1]
      set lam := 1 / (1 + t)
      have hlam0 : 0 < lam := div_pos one_pos h1t
      have hlam1 : lam < 1 := (div_lt_one (by linarith [ht.1])).mpr (by linarith [ht.1])
      have h1ml : 1 - lam = t / (1 + t) := by dsimp only [lam]; field_simp [(by linarith [ht.1] : 1 + t ≠ 0)]; ring
      have heq : kernelK α lam * t ^ (1 - lam) / (1 + t) = Real.exp (-defectD α lam) := by
        refine Real.log_injOn_pos
          (Set.mem_Ioi.2 (div_pos (mul_pos (kernelK_pos α _) (Real.rpow_pos_of_pos ht.1 _)) (by linarith [ht.1])))
          (Set.mem_Ioi.2 (Real.exp_pos _)) ?_
        rw [Real.log_div (mul_pos (kernelK_pos α _) (Real.rpow_pos_of_pos ht.1 _)).ne' (by linarith [ht.1]),
          Real.log_mul (kernelK_pos α _).ne' (Real.rpow_pos_of_pos ht.1 _).ne',
          log_kernelK, Real.log_rpow ht.1, Real.log_exp]
        unfold binEnt
        rw [h1ml]
        dsimp only [lam]
        rw [Real.log_div one_ne_zero (by linarith [ht.1]), Real.log_one, zero_sub,
          Real.log_div ht.1.ne' (by linarith [ht.1])]
        field_simp [(by linarith [ht.1] : 1 + t ≠ 0)]; ring
      rw [← heq]
      refine le_csSup ?_ ⟨lam, ⟨hlam0, hlam1⟩, rfl⟩
      refine ⟨1, ?_⟩
      rintro y ⟨u, hu, rfl⟩
      have h1 : kernelK α u * t ^ (1 - u) / (1 + t) ≤ 1 := by
        have hle_t : kernelK α u * t ^ (1 - u) ≤ 1 + t := by
          have h1' : Real.log (kernelK α u * t ^ (1 - u)) ≤ Real.log (1 + t) := by
            rw [Real.log_mul (kernelK_pos α _).ne' (Real.rpow_pos_of_pos ht.1 _).ne',
              log_kernelK, Real.log_rpow ht.1]
            have hDpos := defectD_pos hα hu.1 hu.2
            have h1mu : 0 < 1 - u := by linarith [hu.2]
            have hkl1 := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos hu.1 h1t))
            have hkl2 := Real.log_le_sub_one_of_pos (div_pos ht.1 (mul_pos h1mu h1t))
            rw [Real.log_div one_ne_zero (mul_pos hu.1 (by linarith [ht.1])).ne',
              Real.log_one, Real.log_mul hu.1.ne' (by linarith [ht.1])] at hkl1
            rw [Real.log_div ht.1.ne' (mul_pos (by linarith [hu.2]) (by linarith [ht.1])).ne',
              Real.log_mul (by linarith [hu.2]) (by linarith [ht.1])] at hkl2
            have hm1 := mul_le_mul_of_nonneg_left hkl1 hu.1.le
            have hm2 := mul_le_mul_of_nonneg_left hkl2 (show 0 ≤ 1 - u by linarith [hu.2])
            have hsum : u * (1 / (u * (1 + t)) - 1) + (1 - u) * (t / ((1 - u) * (1 + t)) - 1) = 0 := by
              field_simp [hu.1.ne', (by linarith [hu.2] : 1 - u ≠ 0), (by linarith [ht.1] : 1 + t ≠ 0)]; ring
            unfold binEnt; linarith
          exact (Real.log_le_log_iff (mul_pos (kernelK_pos α _) (Real.rpow_pos_of_pos ht.1 _)) (by linarith [ht.1])).mp h1'
        exact (div_le_one (by linarith [ht.1])).mpr hle_t
      exact h1
    have hlow_lim : Tendsto (fun t : ℝ => Real.exp (-defectD α (1 / (1 + t)))) (𝓝[>] 0) (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ => 1 / (1 + t)) (𝓝[>] 0) (𝓝 1) := by
        have hc : ContinuousAt (fun t : ℝ => 1 / (1 + t)) 0 :=
          continuousAt_const.div (continuousAt_const.add continuousAt_id) (show (1 : ℝ) + 0 ≠ 0 by norm_num)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hD_cont : ContinuousAt (defectD α) 1 := (hasDerivAt_defectD hα zero_le_one le_rfl).continuousAt
      have hD1 : defectD α 1 = 0 := by unfold defectD; simp
      have h2 := (Real.continuous_exp.continuousAt.comp (continuous_neg.continuousAt.comp hD_cont)).tendsto.comp h1
      change Tendsto (fun t : ℝ => Real.exp (-defectD α (1 / (1 + t)))) (𝓝[>] 0)
        (𝓝 (Real.exp (-defectD α 1))) at h2
      rwa [hD1, neg_zero, Real.exp_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht; exact hlower t ht
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht; exact hupper t ht
  exact ⟨hanti, cRS_one_eq_cStar hα, hlim0⟩

end InfoTheory.PaperProofs.RenyiEpiDimensionSharp
