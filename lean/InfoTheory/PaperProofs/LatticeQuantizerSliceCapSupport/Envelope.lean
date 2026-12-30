import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.Shells
import Mathlib

/-! Theorem 2: the doubled-cell spherical-cap circular-cone envelope.

For a right circular cone of height `h` and base radius `h r` (here `κ` stands for `κ_{d-1}`):
`ω_r = (d-1) κ ∫₀^r t^{d-2} (1+t²)^{-d/2} dt` (eq. (omega-r)), `v_r(h) = κ h^d r^{d-1} / d` and
`j_r(h) = v_r(h) h² / (d+2) · (1 + (d-1) r² / (d+1))` (eq. (vj-r)), and, in polar coordinates,
`ψ_r(h) = ∫₀^r ω'(t) Ψ(h √(1+t²)) dt` with `Ψ(ρ) = ∫₀^ρ (T - 4 s²)_+ s^{d-1} ds`, `T = 4R²`
(eq. (psi-r) together with (shell-derivs)). -/

open Set MeasureTheory intervalIntegral Real

namespace InfoTheory.PaperProofs.LatticeQuantizerSliceCap

noncomputable section

/-- Solid-angle density `dω_r/dr` of a circular cone in its radius parameter. -/
def omegaD (d : ℕ) (κ t : ℝ) : ℝ := ((d : ℝ) - 1) * κ * t ^ (d - 2) / (√(1 + t ^ 2)) ^ d

/-- Solid angle `ω_r` of a circular cone. -/
def omegaR (d : ℕ) (κ r : ℝ) : ℝ := ∫ t in (0 : ℝ)..r, omegaD d κ t

/-- Volume `v_r(h)` of a circular cone. -/
def coneV (d : ℕ) (κ h r : ℝ) : ℝ := κ * h ^ d * r ^ (d - 1) / d

/-- `j_r(h) = (1/d) ∫ |y|²` over a circular cone. -/
def coneJ (d : ℕ) (κ h r : ℝ) : ℝ :=
  coneV d κ h r * h ^ 2 / ((d : ℝ) + 2) * (1 + ((d : ℝ) - 1) / ((d : ℝ) + 1) * r ^ 2)

/-- The clipped radial shell integral `Ψ(ρ) = ∫₀^ρ (4R² - 4s²)_+ s^{d-1} ds`. -/
def Psirad (d : ℕ) (R ρ : ℝ) : ℝ := ∫ s in (0 : ℝ)..ρ, max (4 * R ^ 2 - 4 * s ^ 2) 0 * s ^ (d - 1)

/-- `ψ_r(h) = ∫_{cone(h,r)} (T - 4|y|²)_+ dy` in polar coordinates. -/
def psiR (d : ℕ) (κ R h r : ℝ) : ℝ := ∫ t in (0 : ℝ)..r, omegaD d κ t * Psirad d R (h * √(1 + t ^ 2))

/-- `M_eff` of eq. (M-a-def). -/
def Meff (d : ℕ) (L b : ℝ) : ℝ := (((d : ℝ) + 2) * L - b ^ 2) * b ^ d / ((d : ℝ) * ((d : ℝ) + 2))

/-- `M_tot` of eq. (M-a-def), with `T^{(d+2)/2} = (2R)^{d+2}`. -/
def Mtot (d : ℕ) (L b R q : ℝ) : ℝ :=
  Meff d L b + 4 * q * (2 * R) ^ (d + 2) / ((d : ℝ) * ((d : ℝ) + 2))

/-- `a_d` of eq. (M-a-def). -/
def aD (d : ℕ) (L b : ℝ) : ℝ := (d : ℝ) * ((d : ℝ) + 1) / 2 * L - ((d : ℝ) - 1) / 2 * b ^ 2

/-- The cone functional `f_h(r)` of the proof of Theorem 2. -/
def fcone (d : ℕ) (κ L b R q h r : ℝ) : ℝ :=
  L * coneV d κ h r - coneJ d κ h r - Mtot d L b R q * omegaR d κ r + 2 ^ (d + 1) * q * psiR d κ R h r

/-- `H_d(h)` of eq. (Hd-def). -/
def Hd (d : ℕ) (κ L b h : ℝ) : ℝ :=
  if h < b then 2 * κ / ((d : ℝ) * ((d : ℝ) + 1)) *
    ∫ t in h..b, (t ^ 2 - aD d L b) * (√(b ^ 2 - t ^ 2)) ^ (d - 1) else 0

/-- `Δ_{T,d}(h)` of eq. (Delta-def), with `T = 4R²`. -/
def DeltaT (d : ℕ) (κ R q h : ℝ) : ℝ :=
  if h < R then (2 : ℝ) ^ (d + 4) / ((d : ℝ) + 1) * κ * q *
    ∫ t in h..R, (√(R ^ 2 - t ^ 2)) ^ (d + 1) else 0

/-! ### General two-coefficient cone functionals -/

/-- The radial profile `α ρ^d / d - β ρ^{d+2} / (d(d+2))`. -/
def Pfun (d : ℕ) (α β ρ : ℝ) : ℝ := α * ρ ^ d / d - β * ρ ^ (d + 2) / ((d : ℝ) * ((d : ℝ) + 2))

/-- The stationary radius `r_*(h) = √(c²/h² - 1)`. -/
def rstar (c h : ℝ) : ℝ := √(c ^ 2 / h ^ 2 - 1)

/-- The cone functional at the stationary radius. -/
def Hgen (d : ℕ) (κ α β c h : ℝ) : ℝ :=
  α * coneV d κ h (rstar c h) - β * coneJ d κ h (rstar c h) - Pfun d α β c * omegaR d κ (rstar c h)

def Agen (d : ℕ) (α β c : ℝ) : ℝ := (d : ℝ) * ((d : ℝ) + 1) / 2 * α - β * ((d : ℝ) - 1) / 2 * c ^ 2

def Hint (d : ℕ) (κ α β c h : ℝ) : ℝ :=
  2 * κ / ((d : ℝ) * ((d : ℝ) + 1)) *
    ∫ t in h..c, (β * t ^ 2 - Agen d α β c) * (√(c ^ 2 - t ^ 2)) ^ (d - 1)

theorem omegaD_continuous (d : ℕ) (κ : ℝ) : Continuous (omegaD d κ) := by
  have h1 : Continuous fun t : ℝ => ((d : ℝ) - 1) * κ * t ^ (d - 2) := by fun_prop
  have h2 : Continuous fun t : ℝ => (√(1 + t ^ 2)) ^ d := by fun_prop
  exact h1.div h2 fun t => pow_ne_zero _ (Real.sqrt_pos.mpr (by positivity)).ne'

theorem omegaR_hasDerivAt (d : ℕ) (κ r : ℝ) : HasDerivAt (omegaR d κ) (omegaD d κ r) r :=
  ((omegaD_continuous d κ).integral_hasStrictDerivAt 0 r).hasDerivAt

theorem omegaR_continuous (d : ℕ) (κ : ℝ) : Continuous (omegaR d κ) :=
  continuous_iff_continuousAt.2 fun r => (omegaR_hasDerivAt d κ r).continuousAt

theorem omegaD_nonneg (d : ℕ) (hd : 1 ≤ d) {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ t) :
    0 ≤ omegaD d κ t := by
  unfold omegaD
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  apply div_nonneg (mul_nonneg (mul_nonneg (by linarith) hκ) (pow_nonneg ht _))
  exact pow_nonneg (Real.sqrt_nonneg _) _

theorem omegaD_mul_Pfun (n : ℕ) (κ α β h t : ℝ) :
    omegaD (n + 2) κ t * Pfun (n + 2) α β (h * √(1 + t ^ 2)) =
      ((n : ℝ) + 1) * κ * t ^ n * (α * h ^ (n + 2) / ((n : ℝ) + 2) -
        β * h ^ (n + 4) * (1 + t ^ 2) / (((n : ℝ) + 2) * ((n : ℝ) + 4))) := by
  have hs : 0 < √(1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hsn : √(1 + t ^ 2) ^ (n + 2) ≠ 0 := pow_ne_zero _ hs.ne'
  unfold omegaD Pfun
  rw [Nat.add_sub_cancel, mul_pow, mul_pow, show n + 2 + 2 = n + 4 by omega,
    show √(1 + t ^ 2) ^ (n + 4) = √(1 + t ^ 2) ^ (n + 2) * √(1 + t ^ 2) ^ 2 by ring, hs2]
  push_cast
  field_simp
  ring

/-- Polar-coordinate identity: the closed-form cone functionals equal the radial integral. -/
theorem cone_identity (d : ℕ) (hd : 2 ≤ d) (κ α β M h r : ℝ) :
    ∫ t in (0 : ℝ)..r, omegaD d κ t * (Pfun d α β (h * √(1 + t ^ 2)) - M) =
      α * coneV d κ h r - β * coneJ d κ h r - M * omegaR d κ r := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hc := omegaD_continuous (n + 2) κ
  have hcont : Continuous fun t =>
      omegaD (n + 2) κ t * (Pfun (n + 2) α β (h * √(1 + t ^ 2)) - M) := by
    unfold Pfun; fun_prop
  have hR : (fun r => α * coneV (n + 2) κ h r - β * coneJ (n + 2) κ h r - M * omegaR (n + 2) κ r) =
      fun r => α * κ * h ^ (n + 2) / ((n : ℝ) + 2) * r ^ (n + 1) -
        β * κ * h ^ (n + 4) / (((n : ℝ) + 2) * ((n : ℝ) + 4)) * r ^ (n + 1) -
        β * κ * h ^ (n + 4) * ((n : ℝ) + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 4) * ((n : ℝ) + 3)) *
          r ^ (n + 3) - M * omegaR (n + 2) κ r := by
    funext r
    simp only [coneV, coneJ, show n + 2 - 1 = n + 1 from rfl]
    push_cast
    field_simp
    ring
  have hderiv : ∀ x, HasDerivAt (fun r =>
      (∫ t in (0 : ℝ)..r, omegaD (n + 2) κ t * (Pfun (n + 2) α β (h * √(1 + t ^ 2)) - M)) -
      (α * coneV (n + 2) κ h r - β * coneJ (n + 2) κ h r - M * omegaR (n + 2) κ r)) 0 x := by
    intro x
    have h1 := (hcont.integral_hasStrictDerivAt 0 x).hasDerivAt
    have h2 : HasDerivAt
        (fun r => α * coneV (n + 2) κ h r - β * coneJ (n + 2) κ h r - M * omegaR (n + 2) κ r)
        (α * κ * h ^ (n + 2) / ((n : ℝ) + 2) * (((n + 1 : ℕ) : ℝ) * x ^ (n + 1 - 1)) -
          β * κ * h ^ (n + 4) / (((n : ℝ) + 2) * ((n : ℝ) + 4)) *
            (((n + 1 : ℕ) : ℝ) * x ^ (n + 1 - 1)) -
          β * κ * h ^ (n + 4) * ((n : ℝ) + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 4) * ((n : ℝ) + 3)) *
            (((n + 3 : ℕ) : ℝ) * x ^ (n + 3 - 1)) - M * omegaD (n + 2) κ x) x := by
      rw [hR]
      exact ((((hasDerivAt_pow (n + 1) x).const_mul _).sub ((hasDerivAt_pow (n + 1) x).const_mul _)).sub
        ((hasDerivAt_pow (n + 3) x).const_mul _)).sub ((omegaR_hasDerivAt (n + 2) κ x).const_mul M)
    refine (h1.sub h2).congr_deriv ?_
    simp only [mul_sub, omegaD_mul_Pfun, show n + 1 - 1 = n from rfl, show n + 3 - 1 = n + 2 from rfl]
    push_cast
    field_simp
    ring
  have hconst := is_const_of_deriv_eq_zero (fun x => (hderiv x).differentiableAt)
    (fun x => (hderiv x).deriv) r 0
  beta_reduce at hconst
  have h0 : (∫ t in (0 : ℝ)..0, omegaD (n + 2) κ t * (Pfun (n + 2) α β (h * √(1 + t ^ 2)) - M)) -
      (α * coneV (n + 2) κ h 0 - β * coneJ (n + 2) κ h 0 - M * omegaR (n + 2) κ 0) = 0 := by
    simp [coneV, coneJ, omegaR]
  linarith

theorem rstar_hasDerivAt {c x : ℝ} (hx : 0 < x) (hxc : x < c) :
    ∃ ρ', HasDerivAt (rstar c) ρ' x := by
  have h1 : HasDerivAt (fun y : ℝ => c ^ 2 / y ^ 2 - 1) _ x :=
    ((hasDerivAt_const x (c ^ 2)).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx.ne')).sub_const 1
  have hpos : c ^ 2 / x ^ 2 - 1 ≠ 0 := by
    have : 1 < c ^ 2 / x ^ 2 := by
      rw [one_lt_div (by positivity)]; nlinarith
    linarith
  exact ⟨_, h1.sqrt hpos⟩

theorem rstar_facts {c x : ℝ} (hx : 0 < x) (hxc : x ≤ c) :
    0 ≤ rstar c x ∧ rstar c x ^ 2 = c ^ 2 / x ^ 2 - 1 ∧ √(1 + rstar c x ^ 2) = c / x ∧
      √(c ^ 2 - x ^ 2) = x * rstar c x ∧ c ^ 2 = x ^ 2 * (1 + rstar c x ^ 2) ∧
      x * √(1 + rstar c x ^ 2) = c := by
  have hc : 0 < c := hx.trans_le hxc
  have hge : 1 ≤ c ^ 2 / x ^ 2 := by rw [one_le_div (by positivity)]; nlinarith
  have hsq : rstar c x ^ 2 = c ^ 2 / x ^ 2 - 1 := Real.sq_sqrt (by linarith)
  have hb2 : c ^ 2 = x ^ 2 * (1 + rstar c x ^ 2) := by
    rw [hsq]; field_simp; ring
  have hs1 : √(1 + rstar c x ^ 2) = c / x := by
    rw [hsq, show 1 + (c ^ 2 / x ^ 2 - 1) = (c / x) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  refine ⟨Real.sqrt_nonneg _, hsq, hs1, ?_, hb2, ?_⟩
  · have : c ^ 2 - x ^ 2 = (x * rstar c x) ^ 2 := by rw [mul_pow, hsq]; field_simp
    rw [this]
    exact Real.sqrt_sq (mul_nonneg hx.le (Real.sqrt_nonneg _))
  · rw [hs1]; field_simp

theorem rstar_self {c : ℝ} (hc : c ≠ 0) : rstar c c = 0 := by
  simp [rstar, div_self (pow_ne_zero 2 hc)]

/-- The derivative of the cone functional at the stationary radius (envelope theorem). -/
theorem Hgen_hasDerivAt (n : ℕ) (κ α β c : ℝ) {x : ℝ} (hx : 0 < x) (hxc : x < c) :
    HasDerivAt (Hgen (n + 2) κ α β c)
      (2 * κ / (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) + 1)) *
        (-((β * x ^ 2 - Agen (n + 2) α β c) * (√(c ^ 2 - x ^ 2)) ^ (n + 2 - 1)))) x := by
  obtain ⟨_, _, _, hsb, hb2, hcx⟩ := rstar_facts hx hxc.le
  obtain ⟨ρ', hρ⟩ := rstar_hasDerivAt hx hxc
  have hfun : Hgen (n + 2) κ α β c = fun y =>
      α * κ / ((n : ℝ) + 2) * (y ^ (n + 2) * rstar c y ^ (n + 1)) -
        β * κ / (((n : ℝ) + 2) * ((n : ℝ) + 4)) * (y ^ (n + 4) * rstar c y ^ (n + 1)) -
        β * κ * ((n : ℝ) + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 4) * ((n : ℝ) + 3)) *
          (y ^ (n + 4) * rstar c y ^ (n + 3)) -
        Pfun (n + 2) α β c * (omegaR (n + 2) κ ∘ rstar c) y := by
    funext y
    simp only [Hgen, coneV, coneJ, Function.comp, show n + 2 - 1 = n + 1 from rfl]
    push_cast
    field_simp
    ring
  have hP1 := (hasDerivAt_pow (n + 2) x).mul (hρ.pow (n + 1))
  have hP2 := (hasDerivAt_pow (n + 4) x).mul (hρ.pow (n + 1))
  have hP3 := (hasDerivAt_pow (n + 4) x).mul (hρ.pow (n + 3))
  have hΩ := (omegaR_hasDerivAt (n + 2) κ (rstar c x)).comp x hρ
  have hall := (((hP1.const_mul (α * κ / ((n : ℝ) + 2))).sub
    (hP2.const_mul (β * κ / (((n : ℝ) + 2) * ((n : ℝ) + 4))))).sub
    (hP3.const_mul (β * κ * ((n : ℝ) + 1) / (((n : ℝ) + 2) * ((n : ℝ) + 4) * ((n : ℝ) + 3))))).sub
    (hΩ.const_mul (Pfun (n + 2) α β c))
  rw [hfun]
  refine hall.congr_deriv ?_
  simp only [Pi.pow_apply]
  set ρ := rstar c x with hρdef
  have hMo : Pfun (n + 2) α β c * (omegaD (n + 2) κ ρ * ρ') =
      ((n : ℝ) + 1) * κ * ρ ^ n * (α * x ^ (n + 2) / ((n : ℝ) + 2) -
        β * x ^ (n + 4) * (1 + ρ ^ 2) / (((n : ℝ) + 2) * ((n : ℝ) + 4))) * ρ' := by
    rw [← mul_assoc, mul_comm (Pfun (n + 2) α β c), ← hcx, omegaD_mul_Pfun]
  rw [hMo, hsb]
  simp only [Agen, show n + 2 - 1 = n + 1 from rfl, show n + 4 - 1 = n + 3 from rfl,
    show n + 3 - 1 = n + 2 from rfl, show n + 1 - 1 = n from rfl]
  rw [hb2]
  push_cast
  field_simp
  ring

theorem Hint_hasDerivAt (d : ℕ) (κ α β c x : ℝ) :
    HasDerivAt (Hint d κ α β c)
      (2 * κ / ((d : ℝ) * ((d : ℝ) + 1)) *
        (-((β * x ^ 2 - Agen d α β c) * (√(c ^ 2 - x ^ 2)) ^ (d - 1)))) x := by
  have hc : Continuous (fun t : ℝ => (β * t ^ 2 - Agen d α β c) * (√(c ^ 2 - t ^ 2)) ^ (d - 1)) := by
    fun_prop
  have h1 := (hc.integral_hasStrictDerivAt c x).hasDerivAt
  have h2 : HasDerivAt
      (fun y => ∫ t in y..c, (β * t ^ 2 - Agen d α β c) * (√(c ^ 2 - t ^ 2)) ^ (d - 1))
      (-((β * x ^ 2 - Agen d α β c) * (√(c ^ 2 - x ^ 2)) ^ (d - 1))) x := by
    have e : (fun y => ∫ t in y..c, (β * t ^ 2 - Agen d α β c) * (√(c ^ 2 - t ^ 2)) ^ (d - 1)) =
        fun y => -∫ t in c..y, (β * t ^ 2 - Agen d α β c) * (√(c ^ 2 - t ^ 2)) ^ (d - 1) := by
      funext y; exact intervalIntegral.integral_symm c y
    rw [e]; exact h1.neg
  exact h2.const_mul _

theorem Hint_continuous (d : ℕ) (κ α β c : ℝ) : Continuous (Hint d κ α β c) :=
  continuous_iff_continuousAt.2 fun x => (Hint_hasDerivAt d κ α β c x).continuousAt

theorem Hgen_continuousOn (n : ℕ) (κ α β : ℝ) {c h : ℝ} (hh : 0 < h) :
    ContinuousOn (Hgen (n + 2) κ α β c) (Icc h c) := by
  have hcont_r : ContinuousOn (rstar c) (Icc h c) := by
    unfold rstar
    apply ContinuousOn.sqrt
    apply ContinuousOn.sub _ continuousOn_const
    apply continuousOn_const.div (continuousOn_pow 2)
    intro y hy; exact pow_ne_zero 2 (hh.trans_le hy.1).ne'
  have hQ : Continuous (fun p : ℝ × ℝ => α * coneV (n + 2) κ p.1 p.2 - β * coneJ (n + 2) κ p.1 p.2 -
      Pfun (n + 2) α β c * omegaR (n + 2) κ p.2) := by
    have := omegaR_continuous (n + 2) κ
    simp only [coneV, coneJ]; fun_prop
  have e : Hgen (n + 2) κ α β c = (fun p : ℝ × ℝ => α * coneV (n + 2) κ p.1 p.2 -
      β * coneJ (n + 2) κ p.1 p.2 - Pfun (n + 2) α β c * omegaR (n + 2) κ p.2) ∘
      (fun y => (y, rstar c y)) := by
    funext y; simp only [Hgen, Function.comp]
  rw [e]
  exact hQ.comp_continuousOn (continuousOn_id.prodMk hcont_r)

theorem Hgen_sub_Hint_deriv (n : ℕ) (κ α β : ℝ) {c y : ℝ} (hy : 0 < y) (hyc : y < c) :
    HasDerivAt (fun y => Hgen (n + 2) κ α β c y - Hint (n + 2) κ α β c y) 0 y := by
  have h1 := Hgen_hasDerivAt n κ α β c hy hyc
  have h2 := Hint_hasDerivAt (n + 2) κ α β c y
  have h3 := h1.sub h2
  rwa [sub_self] at h3

/-- The envelope identity: the stationary cone functional equals its integrated derivative. -/
theorem Hgen_eq_Hint (d : ℕ) (hd : 2 ≤ d) (κ α β : ℝ) {c h : ℝ} (hh : 0 < h) (hhc : h < c) :
    Hgen d κ α β c h = Hint d κ α β c h := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  have hc0 : 0 < c := hh.trans hhc
  have hcont : ContinuousOn (fun y => Hgen (n + 2) κ α β c y - Hint (n + 2) κ α β c y) (Icc h c) :=
    (Hgen_continuousOn n κ α β hh).sub (Hint_continuous (n + 2) κ α β c).continuousOn
  obtain ⟨z, _, hz⟩ := exists_hasDerivAt_eq_slope
    (fun y => Hgen (n + 2) κ α β c y - Hint (n + 2) κ α β c y) (fun _ => (0 : ℝ)) hhc hcont
    (fun y hy => Hgen_sub_Hint_deriv n κ α β (hh.trans hy.1) hy.2)
  have e1 : Hgen (n + 2) κ α β c c = 0 := by
    rw [Hgen, rstar_self hc0.ne']; simp [coneV, coneJ, omegaR]
  have e2 : Hint (n + 2) κ α β c c = 0 := by simp [Hint]
  have hne : c - h ≠ 0 := sub_ne_zero.mpr hhc.ne'
  have hz' : (Hgen (n + 2) κ α β c c - Hint (n + 2) κ α β c c) -
      (Hgen (n + 2) κ α β c h - Hint (n + 2) κ α β c h) = 0 := by
    have := (div_eq_zero_iff.mp hz.symm).resolve_right hne
    exact this
  rw [e1, e2] at hz'
  linarith

/-! ### The clipped radial shell integral -/

theorem Psirad_eq (d : ℕ) (hd : 0 < d) {R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ) :
    Psirad d R ρ = (((d : ℝ) + 2) * (4 * R ^ 2) - 4 * d * (min ρ R) ^ 2) * (min ρ R) ^ d /
      ((d : ℝ) * ((d : ℝ) + 2)) := by
  have key : ∀ m, 0 ≤ m → m ≤ R → Psirad d R m =
      (((d : ℝ) + 2) * (4 * R ^ 2) - 4 * d * m ^ 2) * m ^ d / ((d : ℝ) * ((d : ℝ) + 2)) := by
    intro m hm hmR
    rw [Psirad, ← radialQuadratic_integral d hd (4 * R ^ 2) m]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hm] at hs
    simp only
    rw [max_eq_left (by nlinarith [hs.1, hs.2])]
  rcases le_total ρ R with h | h
  · rw [min_eq_left h]; exact key ρ hρ h
  · rw [min_eq_right h, ← key R hR le_rfl]
    have hc : Continuous (fun s : ℝ => max (4 * R ^ 2 - 4 * s ^ 2) 0 * s ^ (d - 1)) := by fun_prop
    rw [Psirad, Psirad, ← intervalIntegral.integral_add_adjacent_intervals (b := R)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    have hz : ∫ s in R..ρ, max (4 * R ^ 2 - 4 * s ^ 2) 0 * s ^ (d - 1) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
      · simp
      · intro s hs
        rw [uIcc_of_le h] at hs
        simp only
        rw [max_eq_right (by nlinarith [hs.1, hs.2]), zero_mul]
    rw [hz, add_zero]

theorem Psirad_continuous (d : ℕ) (R : ℝ) : Continuous (Psirad d R) := by
  have hc : Continuous (fun s : ℝ => max (4 * R ^ 2 - 4 * s ^ 2) 0 * s ^ (d - 1)) := by fun_prop
  exact continuous_iff_continuousAt.2 fun ρ =>
    (hc.integral_hasStrictDerivAt 0 ρ).hasDerivAt.continuousAt

theorem Psirad_eq_Pfun (d : ℕ) (hd : 0 < d) {R x : ℝ} (hR : 0 ≤ R) (hx : 0 ≤ x) (hxR : x ≤ R) :
    Psirad d R x = Pfun d (4 * R ^ 2) (4 * d) x := by
  rw [Psirad_eq d hd hR hx, min_eq_left hxR, Pfun]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [show x ^ (d + 2) = x ^ d * x ^ 2 by ring]
  field_simp

theorem Psirad_of_ge (d : ℕ) (hd : 0 < d) {R x : ℝ} (hR : 0 ≤ R) (hxR : R ≤ x) :
    Psirad d R x = Psirad d R R := by
  rw [Psirad_eq d hd hR (hR.trans hxR), Psirad_eq d hd hR hR, min_eq_right hxR, min_self]

/-- The shell coefficient identity behind eq. (fh-deriv). -/
theorem Kprof_eq (d : ℕ) (hd : 0 < d) (L b R q : ℝ) (hR : 0 < R) {x : ℝ} (hx : 0 ≤ x) :
    Pfun d L 1 x + 2 ^ (d + 1) * q * Psirad d R x - Mtot d L b R q =
      capShell d L b R q x / ((d : ℝ) * ((d : ℝ) + 2)) := by
  rw [Psirad_eq d hd hR.le hx]
  unfold Mtot Meff Pfun capShell capShellDeficit shellBase
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [mul_pow, show (2 : ℝ) ^ (d + 2) = 2 ^ (d + 1) * 2 by ring,
    show R ^ (d + 2) = R ^ d * R ^ 2 by ring, show x ^ (d + 2) = x ^ d * x ^ 2 by ring]
  field_simp
  ring

theorem capShell_continuous' (d : ℕ) (L b R q : ℝ) : Continuous (capShell d L b R q) := by
  unfold capShell capShellDeficit shellBase
  fun_prop

/-- Radial-integral form of `f_h(r)` (eq. (fh-deriv)). -/
theorem fcone_eq_integral (d : ℕ) (hd : 2 ≤ d) (κ L b R q : ℝ) (hR : 0 < R) {h : ℝ} (hh : 0 ≤ h)
    (r : ℝ) :
    fcone d κ L b R q h r = ∫ t in (0 : ℝ)..r,
      omegaD d κ t * (capShell d L b R q (h * √(1 + t ^ 2)) / ((d : ℝ) * ((d : ℝ) + 2))) := by
  have hci := cone_identity d hd κ L 1 (Mtot d L b R q) h r
  rw [one_mul] at hci
  have hω := omegaD_continuous d κ
  have hΨ := Psirad_continuous d R
  have hc1 : Continuous fun t => omegaD d κ t * (Pfun d L 1 (h * √(1 + t ^ 2)) - Mtot d L b R q) := by
    unfold Pfun; fun_prop
  have hc2 : Continuous fun t => omegaD d κ t * Psirad d R (h * √(1 + t ^ 2)) := by fun_prop
  rw [fcone, ← hci, psiR, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
      ((hc2.const_mul _).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t _
  have hx : 0 ≤ h * √(1 + t ^ 2) := mul_nonneg hh (Real.sqrt_nonneg _)
  simp only
  rw [← Kprof_eq d (by omega) L b R q hR hx]
  ring

/-- Value of `f_h` at the stationary radius `r_*(h)`. -/
theorem fcone_rstar (d : ℕ) (hd : 2 ≤ d) (κ L b R q : ℝ) (hR : 0 < R) (hRb : R < b)
    {h : ℝ} (hh : 0 < h) (hhb : h < b) :
    fcone d κ L b R q h (rstar b h) = Hd d κ L b h - DeltaT d κ R q h := by
  have hd0 : 0 < d := by omega
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hPR : Psirad d R R = 8 * R ^ (d + 2) / ((d : ℝ) * ((d : ℝ) + 2)) := by
    rw [Psirad_eq d hd0 hR.le hR.le, min_self, show R ^ (d + 2) = R ^ d * R ^ 2 by ring]
    field_simp; ring
  have hM : Mtot d L b R q = Meff d L b + 2 ^ (d + 1) * q * Psirad d R R := by
    rw [Mtot, hPR, mul_pow, show (2 : ℝ) ^ (d + 2) = 2 ^ (d + 1) * 2 by ring]
    field_simp; ring
  have hω := omegaD_continuous d κ
  have hΨ := Psirad_continuous d R
  have hc2 : Continuous fun t => omegaD d κ t * Psirad d R (h * √(1 + t ^ 2)) := by fun_prop
  have hP : Pfun d L 1 b = Meff d L b := by
    unfold Pfun Meff
    rw [show b ^ (d + 2) = b ^ d * b ^ 2 by ring]
    field_simp
  have hsplit : fcone d κ L b R q h (rstar b h) = Hgen d κ L 1 b h +
      2 ^ (d + 1) * q * ∫ t in (0 : ℝ)..(rstar b h),
        omegaD d κ t * (Psirad d R (h * √(1 + t ^ 2)) - Psirad d R R) := by
    have hI : ∫ t in (0 : ℝ)..(rstar b h),
        omegaD d κ t * (Psirad d R (h * √(1 + t ^ 2)) - Psirad d R R) =
        psiR d κ R h (rstar b h) - Psirad d R R * omegaR d κ (rstar b h) := by
      rw [psiR, omegaR, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hc2.intervalIntegrable _ _)
          ((hω.const_mul _).intervalIntegrable _ _)]
      apply intervalIntegral.integral_congr
      intro t _
      simp only
      ring
    rw [hI, fcone, Hgen, hP, hM]
    ring
  have hpart1 : Hgen d κ L 1 b h = Hd d κ L b h := by
    rw [Hgen_eq_Hint d hd κ L 1 hh hhb, Hd, ite_eq_left hhb, Hint]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    simp only [Agen, aD]
    ring
  have hmono : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → h * √(1 + t₁ ^ 2) ≤ h * √(1 + t₂ ^ 2) :=
    fun t₁ t₂ h1 h12 => mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by nlinarith)) hh.le
  have hpart2 : 2 ^ (d + 1) * q * (∫ t in (0 : ℝ)..(rstar b h),
      omegaD d κ t * (Psirad d R (h * √(1 + t ^ 2)) - Psirad d R R)) = -DeltaT d κ R q h := by
    obtain ⟨hρ0, _, _, _, _, hbx⟩ := rstar_facts hh hhb.le
    by_cases hhR : h < R
    · obtain ⟨hrc0, _, _, _, _, hRx⟩ := rstar_facts hh hhR.le
      have hrcρ : rstar R h ≤ rstar b h := by
        by_contra hlt
        push Not at hlt
        have := hmono (rstar b h) (rstar R h) hρ0 hlt.le
        rw [hRx, hbx] at this
        linarith
      have hci : Continuous fun t =>
          omegaD d κ t * (Psirad d R (h * √(1 + t ^ 2)) - Psirad d R R) := by fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := rstar R h)
        (hci.intervalIntegrable _ _) (hci.intervalIntegrable _ _)]
      have hz : ∫ t in (rstar R h)..(rstar b h),
          omegaD d κ t * (Psirad d R (h * √(1 + t ^ 2)) - Psirad d R R) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
        · simp
        · intro t ht
          rw [uIcc_of_le hrcρ] at ht
          have : R ≤ h * √(1 + t ^ 2) := hRx ▸ hmono (rstar R h) t hrc0 ht.1
          simp only
          rw [Psirad_of_ge d hd0 hR.le this, sub_self, mul_zero]
      have h1 : ∫ t in (0 : ℝ)..(rstar R h),
          omegaD d κ t * (Psirad d R (h * √(1 + t ^ 2)) - Psirad d R R) =
          Hgen d κ (4 * R ^ 2) (4 * d) R h := by
        rw [Hgen, ← cone_identity d hd κ (4 * R ^ 2) (4 * d)]
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hrc0] at ht
        have hx0 : 0 ≤ h * √(1 + t ^ 2) := mul_nonneg hh.le (Real.sqrt_nonneg _)
        have hxR : h * √(1 + t ^ 2) ≤ R := hRx ▸ hmono t (rstar R h) ht.1 ht.2
        simp only
        rw [Psirad_eq_Pfun d hd0 hR.le hx0 hxR, Psirad_eq_Pfun d hd0 hR.le hR.le le_rfl]
      rw [hz, add_zero, h1, Hgen_eq_Hint d hd κ _ _ hh hhR, Hint, DeltaT, ite_eq_left hhR]
      have hcongr : ∫ t in h..R, (4 * (d : ℝ) * t ^ 2 - Agen d (4 * R ^ 2) (4 * d) R) *
          (√(R ^ 2 - t ^ 2)) ^ (d - 1) =
          ∫ t in h..R, -(4 * (d : ℝ)) * (√(R ^ 2 - t ^ 2)) ^ (d + 1) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hhR.le] at ht
        have hsq : (√(R ^ 2 - t ^ 2)) ^ 2 = R ^ 2 - t ^ 2 :=
          Real.sq_sqrt (by nlinarith [ht.1, ht.2, hh.le])
        simp only [Agen]
        rw [show d + 1 = (d - 1) + 2 by omega, pow_add, hsq]
        ring
      rw [hcongr, intervalIntegral.integral_const_mul,
        show (2 : ℝ) ^ (d + 4) = 2 ^ (d + 1) * 8 by ring]
      have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    · push Not at hhR
      rw [DeltaT, ite_eq_right (not_lt.mpr hhR), neg_zero]
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
      · simp
      · intro t ht
        rw [uIcc_of_le hρ0] at ht
        have h1 : h ≤ h * √(1 + t ^ 2) := by
          have := hmono 0 t le_rfl ht.1
          simpa using this
        simp only
        rw [Psirad_of_ge d hd0 hR.le (hhR.trans h1), sub_self, mul_zero]
  rw [hsplit, hpart1, hpart2]
  ring

/-- **Theorem 2** (circular-cone form): for every height `h > 0` and every radius `r ≥ 0`,
`f_h(r) ≤ max(0, H_d(h) - Δ_{T,d}(h))`. -/
theorem envelope (d : ℕ) (hd : 2 ≤ d) {κ L b R q : ℝ} (hκ : 0 ≤ κ) (hL : 0 < L) (hb : 0 < b)
    (hR : 0 < R) (hq : 0 ≤ q) (hc : R ^ 2 ≤ (d : ℝ) * L) (hcb : (d : ℝ) * L < b ^ 2)
    (hbL : b ^ 2 < ((d : ℝ) + 2) * L) {h r : ℝ} (hh : 0 < h) (hr : 0 ≤ r) :
    fcone d κ L b R q h r ≤ max 0 (Hd d κ L b h - DeltaT d κ R q h) := by
  have hd0 : 0 < d := by omega
  have hRb : R < b := by
    have : R ^ 2 < b ^ 2 := hc.trans_lt hcb
    nlinarith
  set S : ℝ → ℝ := fun t =>
    omegaD d κ t * (capShell d L b R q (h * √(1 + t ^ 2)) / ((d : ℝ) * ((d : ℝ) + 2))) with hS
  have hSc : Continuous S := by
    have := omegaD_continuous d κ
    have := capShell_continuous' d L b R q
    simp only [hS]; fun_prop
  have hSi : ∀ a c : ℝ, IntervalIntegrable S volume a c := fun a c => hSc.intervalIntegrable a c
  have hf : ∀ r, fcone d κ L b R q h r = ∫ t in (0 : ℝ)..r, S t :=
    fun r => fcone_eq_integral d hd κ L b R q hR hh.le r
  have hden : (0 : ℝ) < (d : ℝ) * ((d : ℝ) + 2) := by positivity
  have hSnp : ∀ t, 0 ≤ t → capShell d L b R q (h * √(1 + t ^ 2)) ≤ 0 → S t ≤ 0 :=
    fun t ht hcap => mul_nonpos_of_nonneg_of_nonpos (omegaD_nonneg d (by omega) hκ ht)
      (div_nonpos_of_nonpos_of_nonneg hcap hden.le)
  have hSnn : ∀ t, 0 ≤ t → 0 ≤ capShell d L b R q (h * √(1 + t ^ 2)) → 0 ≤ S t :=
    fun t ht hcap => mul_nonneg (omegaD_nonneg d (by omega) hκ ht) (div_nonneg hcap hden.le)
  have hint_nonpos : ∀ a c, a ≤ c → (∀ t ∈ Icc a c, S t ≤ 0) → ∫ t in a..c, S t ≤ 0 := by
    intro a c hac hS'
    have := intervalIntegral.integral_nonneg (μ := volume) hac (f := fun t => -S t)
      (fun t ht => neg_nonneg.mpr (hS' t ht))
    rw [intervalIntegral.integral_neg] at this; linarith
  obtain ⟨x₀, _, hv₀, hvb, hneg, hpos, hneg2⟩ :=
    capShell_two_roots d hd0 L b R q hL hb hR hq hc hcb hbL
  have hcapb : ∀ x, b ≤ x → capShell d L b R q x ≤ 0 := fun x hx => by
    rcases eq_or_lt_of_le hx with h' | h'
    · rw [← h', hvb]
    · exact (hneg2 x h').le
  have hmono : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → h * √(1 + t₁ ^ 2) ≤ h * √(1 + t₂ ^ 2) :=
    fun t₁ t₂ h1 h12 => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) hh.le
  have hxh : ∀ t, h ≤ h * √(1 + t ^ 2) := fun t => by
    have : 1 ≤ √(1 + t ^ 2) := by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + t ^ 2 by nlinarith)
      rwa [Real.sqrt_one] at this
    nlinarith
  rw [hf r]
  by_cases hhb : b ≤ h
  · exact (hint_nonpos 0 r hr fun t ht => hSnp t ht.1 (hcapb _ (hhb.trans (hxh t)))).trans
      (le_max_left _ _)
  push Not at hhb
  obtain ⟨hρ0, _, _, _, _, hbx⟩ := rstar_facts hh hhb.le
  have hval : ∫ t in (0 : ℝ)..(rstar b h), S t = Hd d κ L b h - DeltaT d κ R q h := by
    rw [← hf]; exact fcone_rstar d hd κ L b R q hR hRb hh hhb
  rw [← hval]
  rcases le_total (rstar b h) r with hρr | hrρ
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hSi 0 (rstar b h)) (hSi (rstar b h) r)]
    have := hint_nonpos (rstar b h) r hρr fun t ht =>
      hSnp t (hρ0.trans ht.1) (hcapb _ (hbx ▸ hmono (rstar b h) t hρ0 ht.1))
    exact (by linarith : _ ≤ ∫ t in (0 : ℝ)..(rstar b h), S t).trans (le_max_right _ _)
  · by_cases hall : ∀ t ∈ Icc r (rstar b h), 0 ≤ capShell d L b R q (h * √(1 + t ^ 2))
    · have h1 := intervalIntegral.integral_nonneg (μ := volume) hrρ
        (fun t ht => hSnn t (hr.trans ht.1) (hall t ht))
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hSi 0 r) (hSi r (rstar b h))
      exact (by linarith : ∫ t in (0 : ℝ)..r, S t ≤ _).trans (le_max_right _ _)
    · push Not at hall
      obtain ⟨t₁, ht₁, hcap₁⟩ := hall
      have hx1b : h * √(1 + t₁ ^ 2) ≤ b := hbx ▸ hmono t₁ (rstar b h) (hr.trans ht₁.1) ht₁.2
      have hx1 : h * √(1 + t₁ ^ 2) < x₀ := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with he | hlt
        · rw [← he, hv₀] at hcap₁; exact lt_irrefl _ hcap₁
        · rcases eq_or_lt_of_le hx1b with he' | hlt'
          · rw [he', hvb] at hcap₁; exact lt_irrefl _ hcap₁
          · exact absurd (hpos _ ⟨hlt, hlt'⟩) (not_lt.mpr hcap₁.le)
      refine (hint_nonpos 0 r hr fun t ht => hSnp t ht.1 ?_).trans (le_max_left _ _)
      have hxt : h * √(1 + t ^ 2) < x₀ := (hmono t t₁ ht.1 (ht.2.trans ht₁.1)).trans_lt hx1
      exact (hneg _ ⟨mul_nonneg hh.le (Real.sqrt_nonneg _), hxt⟩).le

end

end InfoTheory.PaperProofs.LatticeQuantizerSliceCap
