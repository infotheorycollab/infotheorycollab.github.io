import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.CurveUnitRoot

/-! The exact denominator-cleared kernel has a unique root in the unit
disk at each nontrivial point of the unit circle. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3

noncomputable section

open Complex

variable {P : Params3}

private lemma unit_arrival_norm_lt_one (hB1 : P.Branch1) (law : ArrivalLaw)
    {x : ℂ} (hx : ‖x‖ = 1) (hne : x ≠ 1) : ‖arrivalPGF law P.lam2 x‖ < 1 := by
  have hxs : x.re ^ 2 + x.im ^ 2 = 1 := by
    have hh := congrArg (· ^ 2) hx
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at hh
    simpa only [pow_two] using hh
  have hxre : x.re < 1 := by
    have hle := Complex.re_le_norm x
    rw [hx] at hle
    refine lt_of_le_of_ne hle fun he => hne ?_
    have him : x.im = 0 := by nlinarith
    exact Complex.ext he him
  have hlt := P.lam2_lt_one hB1
  cases law
  · have hsq : ‖arrivalPGF .bernoulli P.lam2 x‖ ^ 2 < 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      unfold arrivalPGF
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.add_im, Complex.sub_im, Complex.one_im, Complex.mul_im, add_zero]
      have h1 : ((1 - P.lam2) + P.lam2 * x.re) * ((1 - P.lam2) + P.lam2 * x.re) +
          (P.lam2 * x.im) * (P.lam2 * x.im) =
          1 - 2 * P.lam2 * (1 - P.lam2) * (1 - x.re) := by
        linear_combination P.lam2 ^ 2 * hxs
      have h2 := mul_pos (mul_pos (mul_pos two_pos P.hlam2_pos) (sub_pos.mpr hlt)) (sub_pos.mpr hxre)
      linarith
    nlinarith [norm_nonneg (arrivalPGF .bernoulli P.lam2 x)]
  · unfold arrivalPGF
    rw [norm_inv]
    have hre : 1 < ((1 : ℂ) + (P.lam2 : ℂ) * (1 - x)).re := by
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.sub_re, Complex.ofReal_im, zero_mul, sub_zero]
      linarith [mul_pos P.hlam2_pos (sub_pos.mpr hxre)]
    exact inv_lt_one_of_one_lt₀ (hre.trans_le (Complex.re_le_norm _))

def unitKernelFixedMap (P : Params3) (law : ArrivalLaw) (x y : ℂ) : ℂ :=
  let k := arrivalPGF law P.lam2 x
  let L := 1 - (P.s2 : ℂ) - (P.s3 : ℂ) + (P.s2 : ℂ) / x
  match law with
  | .bernoulli => k * arrivalPGF .bernoulli P.lam3 y * (L * y + (P.s3 : ℂ))
  | .geometric => ((P.lam3 : ℂ) * y ^ 2 + k * (L * y + (P.s3 : ℂ))) / ((1 + P.lam3 : ℝ) : ℂ)

/-- The cleared kernel's fixed-point map is quadratic with a strict
coefficient norm bound wherever the arrival and service product is strict. -/
theorem unitKernel_quadratic_of_norm_bound (hB1 : P.Branch1) (law : ArrivalLaw)
    {x : ℂ}
    (hbound : ‖arrivalPGF law P.lam2 x‖ *
      (‖1 - (P.s2 : ℂ) - (P.s3 : ℂ) + (P.s2 : ℂ) / x‖ + P.s3) < 1) :
    ∃ a b c : ℂ, (∀ y : ℂ, a * y ^ 2 + b * y + c = P.unitKernelFixedMap law x y) ∧
      ‖a‖ + ‖b‖ + ‖c‖ < 1 := by
  let k := arrivalPGF law P.lam2 x
  let L := 1 - (P.s2 : ℂ) - (P.s3 : ℂ) + (P.s2 : ℂ) / x
  have hkL : ‖k‖ * (‖L‖ + P.s3) < 1 := hbound
  have hs₃ : ‖(P.s3 : ℂ)‖ = P.s3 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.s3_pos]
  have hl₃ : ‖(P.lam3 : ℂ)‖ = P.lam3 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.hlam3_pos]
  cases law
  · let a := k * (P.lam3 : ℂ) * L
    let b := k * ((1 - (P.lam3 : ℂ)) * L + (P.lam3 : ℂ) * (P.s3 : ℂ))
    let c := k * (1 - (P.lam3 : ℂ)) * (P.s3 : ℂ)
    have h1m : ‖1 - (P.lam3 : ℂ)‖ = 1 - P.lam3 := by
      rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr (P.lam3_lt_one hB1))]
    have hn : ‖a‖ + ‖b‖ + ‖c‖ < 1 := by
      have hinner := norm_add_le ((1 - (P.lam3 : ℂ)) * L) ((P.lam3 : ℂ) * (P.s3 : ℂ))
      simp only [norm_mul, h1m, hl₃, hs₃] at hinner
      dsimp only [a, b, c]
      simp only [norm_mul, hl₃, hs₃, h1m]
      nlinarith [mul_le_mul_of_nonneg_left hinner (norm_nonneg k)]
    have heq (y : ℂ) : a * y ^ 2 + b * y + c = P.unitKernelFixedMap .bernoulli x y := by
      dsimp only [a, b, c, unitKernelFixedMap, arrivalPGF, k, L]
      ring
    exact ⟨a, b, c, heq, hn⟩
  · let d := ((1 + P.lam3 : ℝ) : ℂ)
    let a := (P.lam3 : ℂ) / d
    let b := k * L / d
    let c := k * (P.s3 : ℂ) / d
    have hd : 0 < 1 + P.lam3 := by linarith [P.hlam3_pos]
    have hdn : ‖d‖ = 1 + P.lam3 := by
      dsimp only [d]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
    have hn : ‖a‖ + ‖b‖ + ‖c‖ < 1 := by
      dsimp only [a, b, c]
      rw [norm_div, norm_div, norm_div, norm_mul, norm_mul, hdn, hl₃, hs₃, ← add_div, ← add_div]
      exact (div_lt_one₀ hd).mpr (by nlinarith)
    have heq (y : ℂ) : a * y ^ 2 + b * y + c = P.unitKernelFixedMap .geometric x y := by
      dsimp only [a, b, c, unitKernelFixedMap, d, k, L]
      simp only [div_eq_mul_inv]
      ring
    exact ⟨a, b, c, heq, hn⟩

/-- Strict comparison of the arrival and service factors gives the
unique unit-disk solution of the cleared kernel. -/
theorem unitKernel_unique_cleared_root_of_norm_bound (hB1 : P.Branch1) (law : ArrivalLaw)
    {x : ℂ}
    (hbound : ‖arrivalPGF law P.lam2 x‖ *
      (‖1 - (P.s2 : ℂ) - (P.s3 : ℂ) + (P.s2 : ℂ) / x‖ + P.s3) < 1) :
    ∃! y : ℂ, ‖y‖ < 1 ∧ P.unitKernelFixedMap law x y = y := by
  obtain ⟨a, b, c, heq, hn⟩ := unitKernel_quadratic_of_norm_bound hB1 law hbound
  simpa only [heq] using quadratic_unique_unit_fixed_point a b c hn

/-- Away from the rational denominators, the fixed-point equation is
equivalent to the original kernel equation. -/
theorem unitKernelFixedMap_eq_iff_kernel (law : ArrivalLaw) {x y : ℂ} (hy : y ≠ 0)
    (hpgf : arrivalPGF law P.lam2 x * arrivalPGF law P.lam3 y ≠ 0) :
    P.unitKernelFixedMap law x y = y ↔ kernelR P law x y = 0 := by
  cases law
  · let f := arrivalPGF .bernoulli P.lam2 x * arrivalPGF .bernoulli P.lam3 y
    have he : P.unitKernelFixedMap .bernoulli x y - y = -(y * f) * kernelR P .bernoulli x y := by
      have hf : f * f⁻¹ = 1 := mul_inv_cancel₀ hpgf
      have hyi := mul_inv_cancel₀ hy
      change f * ((1 - (P.s2 : ℂ) - (P.s3 : ℂ) + (P.s2 : ℂ) / x) * y + (P.s3 : ℂ)) - y =
        -(y * f) * (f⁻¹ - 1 - (P.s2 : ℂ) * (x⁻¹ - 1) - (P.s3 : ℂ) * (y⁻¹ - 1))
      simp only [div_eq_mul_inv]
      linear_combination y * hf - f * (P.s3 : ℂ) * hyi
    rw [← sub_eq_zero, he, mul_eq_zero, or_iff_right (neg_ne_zero.mpr (mul_ne_zero hy hpgf))]
  · let k := arrivalPGF .geometric P.lam2 x
    let d := ((1 + P.lam3 : ℝ) : ℂ)
    let L := 1 - (P.s2 : ℂ) - (P.s3 : ℂ) + (P.s2 : ℂ) / x
    have hk : k ≠ 0 := left_ne_zero_of_mul hpgf
    have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [P.hlam3_pos])
    have he : d * (P.unitKernelFixedMap .geometric x y - y) =
        -(k * y) * kernelR P .geometric x y := by
      calc
        _ = (P.lam3 : ℂ) * y ^ 2 + k * (L * y + (P.s3 : ℂ)) - d * y := by
          change d * ((((P.lam3 : ℂ) * y ^ 2 + k * (L * y + (P.s3 : ℂ))) / d) - y) = _
          rw [mul_sub, mul_comm d, div_mul_cancel₀ _ hd]
        _ = _ := by
          have hki := mul_inv_cancel₀ hk
          have hyi := mul_inv_cancel₀ hy
          have hge :
              (k * arrivalPGF .geometric P.lam3 y)⁻¹ = (1 + (P.lam3 : ℂ) * (1 - y)) * k⁻¹ := by
            rw [mul_inv_rev, arrivalPGF, inv_inv]
          change _ = -(k * y) * ((k * arrivalPGF .geometric P.lam3 y)⁻¹ -
            1 - (P.s2 : ℂ) * (x⁻¹ - 1) - (P.s3 : ℂ) * (y⁻¹ - 1))
          rw [hge]
          dsimp only [L, d]
          push_cast
          simp only [div_eq_mul_inv]
          linear_combination y * (1 + (P.lam3 : ℂ) * (1 - y)) * hki - k * (P.s3 : ℂ) * hyi
    constructor
    · intro hf
      rw [hf, sub_self, mul_zero] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (neg_ne_zero.mpr (mul_ne_zero hk hy))
    · intro hr
      rw [hr, mul_zero] at he
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hd)

/-- Strict norm comparison gives uniqueness on the nonsingular rational
kernel domain. -/
theorem unitKernel_unique_root_of_norm_bound (hB1 : P.Branch1) (law : ArrivalLaw)
    {x : ℂ} (hpx : arrivalPGF law P.lam2 x ≠ 0)
    (hbound : ‖arrivalPGF law P.lam2 x‖ *
      (‖1 - (P.s2 : ℂ) - (P.s3 : ℂ) + (P.s2 : ℂ) / x‖ + P.s3) < 1) :
    ∃! y : ℂ, ‖y‖ < 1 ∧ y ≠ 0 ∧ arrivalPGF law P.lam3 y ≠ 0 ∧ kernelR P law x y = 0 := by
  obtain ⟨y, ⟨hy, hfix⟩, huniq⟩ := unitKernel_unique_cleared_root_of_norm_bound hB1 law hbound
  have hyne : y ≠ 0 := by
    intro he
    subst y
    cases law
    · change (arrivalPGF .bernoulli P.lam2 x * (1 - (P.lam3 : ℂ) + (P.lam3 : ℂ) * 0)) *
          ((1 - (P.s2 : ℂ) - (P.s3 : ℂ) + (P.s2 : ℂ) / x) * 0 + (P.s3 : ℂ)) = 0 at hfix
      simp only [mul_zero, add_zero, zero_add] at hfix
      have h₃ : 1 - (P.lam3 : ℂ) ≠ 0 := by
        exact_mod_cast (sub_pos.mpr (P.lam3_lt_one hB1)).ne'
      exact (mul_ne_zero (mul_ne_zero hpx h₃) (Complex.ofReal_ne_zero.mpr P.s3_pos.ne')) hfix
    · have hd : ((1 + P.lam3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [P.hlam3_pos])
      have hC : arrivalPGF .geometric P.lam2 x * (P.s3 : ℂ) / ((1 + P.lam3 : ℝ) : ℂ) = 0 := by
        simpa [unitKernelFixedMap] using hfix
      exact (div_ne_zero (mul_ne_zero hpx (Complex.ofReal_ne_zero.mpr P.s3_pos.ne')) hd) hC
  have hpy : arrivalPGF law P.lam3 y ≠ 0 := by
    cases law
    · intro hp
      change arrivalPGF .bernoulli P.lam2 x * arrivalPGF .bernoulli P.lam3 y *
        ((1 - (P.s2 : ℂ) - (P.s3 : ℂ) + (P.s2 : ℂ) / x) * y + (P.s3 : ℂ)) = y at hfix
      rw [hp, mul_zero, zero_mul] at hfix
      exact hyne hfix.symm
    · simp only [arrivalPGF]
      apply inv_ne_zero
      have hre : 0 < ((1 : ℂ) + (P.lam3 : ℂ) * (1 - y)).re := by
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.sub_re, Complex.ofReal_im, zero_mul, sub_zero]
        linarith [mul_pos P.hlam3_pos (sub_pos.mpr ((Complex.re_le_norm y).trans_lt hy))]
      intro hz
      rw [hz] at hre
      exact (lt_irrefl _) hre
  refine ⟨y, ⟨hy, hyne, hpy, (unitKernelFixedMap_eq_iff_kernel law hyne (mul_ne_zero hpx hpy)).1 hfix⟩,
    ?_⟩
  rintro z ⟨hz, hzne, hpz, hRz⟩
  exact huniq z ⟨hz, (unitKernelFixedMap_eq_iff_kernel law hzne (mul_ne_zero hpx hpz)).2 hRz⟩

private theorem service_factor_norm_le {x : ℂ} :
    ‖1 - (P.s2 : ℂ) - (P.s3 : ℂ) + (P.s2 : ℂ) / x‖ + P.s3 ≤
      1 - P.s2 + P.s2 / ‖x‖ := by
  have hs : 0 < 1 - P.s2 - P.s3 := by linarith [P.s2_add_s3_lt_one]
  calc
    _ ≤ ‖(1 : ℂ) - (P.s2 : ℂ) - (P.s3 : ℂ)‖ + ‖(P.s2 : ℂ) / x‖ + P.s3 :=
      add_le_add (norm_add_le _ _) le_rfl
    _ = _ := by
      rw [show (1 : ℂ) - (P.s2 : ℂ) - (P.s3 : ℂ) = ((1 - P.s2 - P.s3 : ℝ) : ℂ)
        by push_cast <;> rfl, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos P.s2_pos]
      ring

theorem unit_kernel_norm_bound_on_circle (hB1 : P.Branch1) (law : ArrivalLaw)
    {x : ℂ} (hx : ‖x‖ = 1) (hne : x ≠ 1) :
    ‖arrivalPGF law P.lam2 x‖ *
      (‖1 - (P.s2 : ℂ) - (P.s3 : ℂ) + (P.s2 : ℂ) / x‖ + P.s3) < 1 := by
  have hk := unit_arrival_norm_lt_one hB1 law hx hne
  have hL := service_factor_norm_le (P := P) (x := x)
  rw [hx, div_one, sub_add_cancel] at hL
  exact (mul_le_of_le_one_right (norm_nonneg _) hL).trans_lt hk

/-- There is one cleared unit-disk root at every point of the unit circle
apart from one. -/
theorem lemma1_unit_circle_unique_cleared_root (hB1 : P.Branch1) (law : ArrivalLaw)
    {x : ℂ} (hx : ‖x‖ = 1) (hne : x ≠ 1) :
    ∃! y : ℂ, ‖y‖ < 1 ∧ P.unitKernelFixedMap law x y = y :=
  unitKernel_unique_cleared_root_of_norm_bound hB1 law (unit_kernel_norm_bound_on_circle hB1 law hx hne)

/-- On its nonsingular rational domain, the unit-circle kernel equation
selects a unique root in the unit disk. -/
theorem lemma1_unit_circle_unique_kernel_root (hB1 : P.Branch1) (law : ArrivalLaw)
    {x : ℂ} (hx : ‖x‖ = 1) (hne : x ≠ 1) (hpx : arrivalPGF law P.lam2 x ≠ 0) :
    ∃! y : ℂ, ‖y‖ < 1 ∧ y ≠ 0 ∧ arrivalPGF law P.lam3 y ≠ 0 ∧ kernelR P law x y = 0 :=
  unitKernel_unique_root_of_norm_bound hB1 law hpx (unit_kernel_norm_bound_on_circle hB1 law hx hne)

/-- The strict norm comparison also holds on the entire outer annulus,
up to the equilibrium modulus. -/
theorem unit_kernel_norm_bound_on_annulus (hB1 : P.Branch1) (law : ArrivalLaw)
    {x : ℂ} (hx : 1 < ‖x‖) (he : ‖x‖ < P.xEq law) :
    ‖arrivalPGF law P.lam2 x‖ *
      (‖1 - (P.s2 : ℂ) - (P.s3 : ℂ) + (P.s2 : ℂ) / x‖ + P.s3) < 1 := by
  let r := ‖x‖
  have hr : 0 < r := zero_lt_one.trans hx
  have hs : P.s2 < 1 := by linarith [P.s2_add_s3_lt_one, P.s3_pos]
  have hlam := P.lam2_lt_one hB1
  have hserv := service_factor_norm_le (P := P) (x := x)
  change _ ≤ 1 - P.s2 + P.s2 / r at hserv
  have hg0 : 0 ≤ ‖1 - (P.s2 : ℂ) - (P.s3 : ℂ) + (P.s2 : ℂ) / x‖ + P.s3 :=
    add_nonneg (norm_nonneg _) P.s3_pos.le
  have hbounds : ∃ k : ℝ, ‖arrivalPGF law P.lam2 x‖ ≤ k ∧
      k * (1 - P.s2 + P.s2 / r) < 1 := by
    cases law
    · let k := 1 - P.lam2 + P.lam2 * r
      refine ⟨k, ?_, ?_⟩
      · unfold arrivalPGF
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, ← ofReal_one, ← ofReal_sub, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlam), abs_of_pos P.hlam2_pos]
      · have hden : 0 < P.lam2 * (1 - P.s2) := mul_pos P.hlam2_pos (sub_pos.mpr hs)
        have he' : r * (P.lam2 * (1 - P.s2)) < P.s2 * (1 - P.lam2) :=
          (lt_div_iff₀ hden).mp he
        have hpos : 0 < ((r - 1) * (P.s2 * (1 - P.lam2) - P.lam2 * (1 - P.s2) * r)) / r :=
          div_pos (mul_pos (sub_pos.mpr hx) (by linarith)) hr
        have hid : 1 - k * (1 - P.s2 + P.s2 / r) =
            ((r - 1) * (P.s2 * (1 - P.lam2) - P.lam2 * (1 - P.s2) * r)) / r := by
          dsimp only [k]
          field_simp [hr.ne']
          ring
        linarith
    · let d := 1 + P.lam2 * (1 - r)
      have he' : r * P.lam2 < P.s2 := (lt_div_iff₀ P.hlam2_pos).mp he
      have hd : 0 < d := by dsimp only [d]; linarith [P.hlam2_pos]
      refine ⟨d⁻¹, ?_, ?_⟩
      · unfold arrivalPGF
        rw [norm_inv]
        apply inv_anti₀ hd
        calc
          d ≤ ((1 : ℂ) + (P.lam2 : ℂ) * (1 - x)).re := by
            simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
              Complex.sub_re, Complex.ofReal_im, zero_mul, sub_zero]
            dsimp only [d]
            linarith [mul_le_mul_of_nonneg_left (Complex.re_le_norm x) P.hlam2_pos.le]
          _ ≤ _ := Complex.re_le_norm _
      · have hpos : 0 < (r - 1) * (P.s2 - P.lam2 * r) / r :=
          div_pos (mul_pos (sub_pos.mpr hx) (by linarith)) hr
        have hid : d - (1 - P.s2 + P.s2 / r) = (r - 1) * (P.s2 - P.lam2 * r) / r := by
          dsimp only [d]
          field_simp [hr.ne']
          ring
        rw [← div_eq_inv_mul]
        exact (div_lt_one₀ hd).mpr (by linarith)
  obtain ⟨k, hk, hlt⟩ := hbounds
  have hk0 : 0 ≤ k := (norm_nonneg _).trans hk
  exact (mul_le_mul hk hserv hg0 hk0).trans_lt hlt

/-- The actual cleared outer branch has precisely one unit-disk root on
the entire annulus. -/
theorem lemma1_annulus_unique_cleared_root (hB1 : P.Branch1) (law : ArrivalLaw)
    {x : ℂ} (hx : 1 < ‖x‖) (he : ‖x‖ < P.xEq law) :
    ∃! y : ℂ, ‖y‖ < 1 ∧ P.unitKernelFixedMap law x y = y :=
  unitKernel_unique_cleared_root_of_norm_bound hB1 law (unit_kernel_norm_bound_on_annulus hB1 law hx he)

/-- In the nonsingular rational kernel, the same outer root solves the
original equation. -/
theorem lemma1_annulus_unique_kernel_root (hB1 : P.Branch1) (law : ArrivalLaw)
    {x : ℂ} (hx : 1 < ‖x‖) (he : ‖x‖ < P.xEq law)
    (hpx : arrivalPGF law P.lam2 x ≠ 0) :
    ∃! y : ℂ, ‖y‖ < 1 ∧ y ≠ 0 ∧ arrivalPGF law P.lam3 y ≠ 0 ∧ kernelR P law x y = 0 :=
  unitKernel_unique_root_of_norm_bound hB1 law hpx (unit_kernel_norm_bound_on_annulus hB1 law hx he)

end

open Lean Elab Command in
run_cmd do
  for n in [``lemma1_unit_circle_unique_cleared_root, ``unitKernelFixedMap_eq_iff_kernel,
      ``lemma1_unit_circle_unique_kernel_root, ``unitKernel_quadratic_of_norm_bound,
      ``unitKernel_unique_cleared_root_of_norm_bound,
      ``unitKernel_unique_root_of_norm_bound, ``unit_kernel_norm_bound_on_circle,
      ``unit_kernel_norm_bound_on_annulus, ``lemma1_annulus_unique_cleared_root,
      ``lemma1_annulus_unique_kernel_root] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability.Params3
