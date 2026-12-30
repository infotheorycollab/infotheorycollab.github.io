module
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! A one-pole strip identity by subtracting the divided difference.
The jump of 1/z is integrated on the real line as 2i/(1+t²). -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Real Filter MeasureTheory
open scoped Topology
open Complex (I)

def Strip := {z : ℂ | |z.im| ≤ 1}

theorem strip_nhds : Strip ∈ 𝓝 (0 : ℂ) := by
  have h : Continuous (fun z : ℂ => |z.im|) := Complex.continuous_im.abs
  exact (h.tendsto 0).eventually (ge_mem_nhds (by simp : |(0:ℂ).im| < 1))

theorem regularize (A D : ℂ → ℂ) (ha : DifferentiableOn ℂ A Strip)
    (hd : DifferentiableOn ℂ D Strip) (hz : D 0 = 0)
    (hd' : deriv D 0 ≠ 0) (hn : ∀ z ∈ Strip, z ≠ 0 → D z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g Strip ∧
      ∀ z ≠ 0, g z = A z / D z - (A 0 / deriv D 0) / z := by
  let H := fun z => A z / dslope D 0 z
  have hne (z : ℂ) (h : z ≠ 0) : dslope D 0 z = D z / z := by
    rw [dslope_of_ne _ h,slope_def_field,hz,sub_zero,sub_zero]
  have hc : DifferentiableOn ℂ H Strip := by
    apply ha.div ((Complex.differentiableOn_dslope strip_nhds).mpr hd)
    intro z h
    by_cases he : z = 0
    · rwa [he,dslope_same]
    rw [hne z he]
    exact div_ne_zero (hn z h he) he
  refine ⟨dslope H 0,(Complex.differentiableOn_dslope strip_nhds).mpr hc,?_⟩
  intro z h
  rw [dslope_of_ne _ h,slope_def_field,sub_zero]
  simp only [H,hne z h, dslope_same]
  rw [sub_div, div_div_eq_mul_div, mul_div_right_comm, mul_div_cancel_right₀ _ h]

def StripDecay (f : ℂ → ℂ) :=
  ∃ c : ℝ, ∀ᶠ R : ℝ in atTop, ∀ z : ℂ, |z.re| = R → z ∈ Strip → ‖f z‖ ≤ c/R

theorem vertical {g : ℂ → ℂ} (h : StripDecay g) (s : ℝ → ℝ) (hs : ∀ R ≥ 0, |s R| = R) :
    Tendsto (fun R => ∫ y : ℝ in (-1)..1, g (s R + y*I)) atTop (𝓝 0) := by
  obtain ⟨c,hc⟩ := h
  have ht := (tendsto_const_nhds (x := c) |>.div_atTop (tendsto_id : Tendsto id (atTop : Filter ℝ) atTop)).mul_const
     |(1:ℝ)-(-1)|
  rw [zero_mul] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [hc,eventually_ge_atTop 0] with R hR hR'
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  rw [Set.uIoc_of_le (by norm_num)] at hy
  exact hR _ (by simp [hs R hR']) (by simpa [Strip,abs_le] using And.intro hy.1.le hy.2)

theorem horizontal {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g Strip)
    (hd : StripDecay g) :
    Tendsto (fun R : ℝ => ∫ t in (-R)..R, g (t-I) - g (t+I)) atTop (𝓝 0) := by
  have he := (vertical hd id (fun _ h => abs_of_nonneg h)).const_mul I
  have hw := (vertical hd (fun x => -x) (by intro R h; simp [abs_of_nonneg h])).const_mul I
  have hl := hw.sub he
  rw [mul_zero, sub_zero] at hl
  apply hl.congr'
  filter_upwards with R
  let a := (-(R:ℂ)-I)
  let b := ((R:ℂ)+I)
  have hh := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g a b (by
    apply hg.mono
    intro z hz
    have h := hz.2
    simp [a,b,Set.uIcc] at h
    exact abs_le.mpr h)
  have h1 (t : ℝ) : ((t:ℂ)-I) ∈ Strip := by simp [Strip]
  have h2 (t : ℝ) : ((t:ℂ)+I) ∈ Strip := by simp [Strip]
  have h₁ := hg.continuousOn.comp_continuous
    (show Continuous (fun t : ℝ => (t:ℂ)-I) by fun_prop) h1
  have h₂ := hg.continuousOn.comp_continuous
    (show Continuous (fun t : ℝ => (t:ℂ)+I) by fun_prop) h2
  erw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)]
  simp [a,b,smul_eq_mul,sub_eq_add_neg] at hh ⊢
  linear_combination -hh

theorem simple_pole {f g : ℂ → ℂ} (ρ : ℂ) (hg : DifferentiableOn ℂ g Strip)
    (he : ∀ z ≠ 0, g z = f z - ρ/z) (hd : StripDecay f)
    (hl : Integrable (fun t : ℝ => f (t-I))) (hu : Integrable (fun t : ℝ => f (t+I))) :
    (∫ t : ℝ, f (t-I)) - (∫ t : ℝ, f (t+I)) = ρ * (2*I) * π := by
  have hgd : StripDecay g := by
    obtain ⟨c,hc⟩ := hd
    refine ⟨c + ‖ρ‖,?_⟩
    filter_upwards [hc,eventually_gt_atTop 0] with R hR hR'
    intro z hz hs
    have hn : R ≤ ‖z‖ := hz ▸ Complex.abs_re_le_norm z
    rw [he z (norm_pos_iff.mp (hR'.trans_le hn)), add_div]
    apply le_trans (norm_sub_le _ _)
    rw [norm_div]
    exact add_le_add (hR z hz hs) (by gcongr)
  let j := fun t : ℝ => ρ * (2*I) * (((1+t^2)⁻¹ : ℝ) : ℂ)
  have hj : Integrable j := integrable_inv_one_add_sq.ofReal.const_mul _
  have hf (t : ℝ) : g (t-I) - g (t+I) = (f (t-I) - f (t+I)) - j t := by
    have h1 : (t:ℂ)-I ≠ 0 := by intro h; simpa using congrArg Complex.im h
    have h2 : (t:ℂ)+I ≠ 0 := by intro h; simpa using congrArg Complex.im h
    have h3 : (1:ℂ)+t^2 ≠ 0 := by exact_mod_cast (by positivity : (1:ℝ)+t^2 ≠ 0)
    rw [he _ h1,he _ h2]
    unfold j
    push_cast
    field_simp
    linear_combination -2*ρ*I*(Complex.I_sq)
  have ht := horizontal hg hgd
  simp_rw [hf] at ht
  have hk := intervalIntegral_tendsto_integral ((hl.sub hu).sub hj) tendsto_neg_atTop_atBot
    (tendsto_id : Tendsto id (atTop : Filter ℝ) atTop)
  have hh := tendsto_nhds_unique hk ht
  erw [integral_sub (hl.sub hu) hj, integral_sub hl hu, sub_eq_zero] at hh
  simpa only [integral_univ_inv_one_add_sq,j,integral_const_mul,integral_complex_ofReal] using hh

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
