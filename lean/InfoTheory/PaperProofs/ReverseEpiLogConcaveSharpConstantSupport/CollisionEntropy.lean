import InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstantSupport.MainTheorem

/-!
# Collision Entropy Inequality and Equality Characterization (Proposition 2)

This module proves:
* `entropyScale_mul_collisionFunc_le_one`: for any 1D log-concave density `f`,
  `s_X * T_X ≤ 1` (i.e., `h(X) ≤ h_2(X) + 1 - log 2`), proved directly from 1D
  Prékopa–Leindler (`prekopa_leindler_1d`).
* **Proposition 2 (`collision_entropy_subadditivity`)**: for independent real log-concave
  random variables `X, Y`, `1 / T_{X+Y} ≤ 1 / T_X + 1 / T_Y`, with equality if and only if
  both `X` and `Y` are translated or reflected one-sided exponential variables with arbitrary
  scales and orientations.
-/

open InfoTheory MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant

/-! ### `s_X * T_X ≤ 1` via 1D Prékopa–Leindler -/

set_option maxHeartbeats 800000 in
/-- For any 1D log-concave density `f`, `s_X * T_X ≤ 1`, equivalently
`diffEntropy f + Real.log (collisionFunc f) ≤ 1`. -/
theorem entropyScale_mul_collisionFunc_le_one {f : Density 1} (hf : LogConcaveLineDensity f) :
    entropyScale f * collisionFunc f ≤ 1 := by
  have hT_pos : 0 < collisionFunc f := by
    have h := logConcave_scale_collision_ge hf
    have hs := entropyScale_pos f
    have : 0 < 2 / Real.exp 1 := by positivity
    nlinarith
  have hI_open : IsOpen (interior {x : ℝ | 0 < pdf1 f x}) := isOpen_interior
  have hI_conv : Convex ℝ (interior {x : ℝ | 0 < pdf1 f x}) := hf.1.interior
  have hI_ne : (interior {x : ℝ | 0 < pdf1 f x}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hzero : ∀ᵐ x : ℝ, pdf1 f x = 0 := by
      filter_upwards [convex_diff_interior_measure_zero hf.1] with x hx
      have hnot : x ∉ {t : ℝ | 0 < pdf1 f t} := hx (by
        change x ∉ interior {t : ℝ | 0 < pdf1 f t}; rw [hempty]; exact Set.notMem_empty x)
      exact le_antisymm (not_lt.mp hnot) (pdf1_nonneg f x)
    have h1 := pdf1_integral_one f
    have h2 : (∫ x : ℝ, pdf1 f x) = 0 := by rw [integral_congr_ae hzero, integral_zero]
    linarith
  have hcont_I : ContinuousOn (pdf1 f) (interior {x : ℝ | 0 < pdf1 f x}) :=
    logConcave_continuousOn_interior hf
  have hae_I : ∀ᵐ x : ℝ, x ∉ interior {t : ℝ | 0 < pdf1 f t} → pdf1 f x = 0 := by
    filter_upwards [convex_diff_interior_measure_zero hf.1] with x hx hnot
    exact le_antisymm (not_lt.mp (hx hnot)) (pdf1_nonneg f x)
  have hM_nn : 0 ≤ supPdf f := (supPdf_pos hf).le
  -- Step 1: For every `θ ∈ (0, 1)`, `γ * ∫ (pdf1 f)^γ ≥ (collisionFunc f)^θ` where `γ = 1 + θ`:
  have hpl : ∀ θ : ℝ, 0 < θ → θ < 1 →
      (collisionFunc f) ^ θ ≤ (1 + θ) * ∫ x : ℝ, (pdf1 f x) ^ (1 + θ) := by
    intro θ hθ0 hθ1
    set γ := 1 + θ
    have hγ_pos : 0 < γ := by linarith
    set I := interior {x : ℝ | 0 < pdf1 f x}
    set J := (fun x : ℝ => 2 * x) '' I
    have hJ_open : IsOpen J := by
      have hhe := (Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num)).isOpenMap I hI_open
      simpa [J, smul_eq_mul] using hhe
    have hJ_conv : Convex ℝ J := by
      intro a ha b hb s t hs ht hst
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      refine ⟨s • x + t • y, hI_conv hx hy hs ht hst, ?_⟩
      simp only [smul_eq_mul]; ring
    have hJ_ne : J.Nonempty := hI_ne.image _
    set φ : ℝ → ℝ := pdf1 f
    set ψ : ℝ → ℝ := fun v => (pdf1 f (v / 2)) ^ (2 : ℝ)
    set χ : ℝ → ℝ := fun w => (pdf1 f (w / γ)) ^ γ
    have hφ_int : Integrable φ volume := pdf1_integrable f
    have hψ_int : Integrable ψ volume := by
      have hsq : Integrable (fun x : ℝ => (pdf1 f x) ^ (2 : ℝ)) volume := by
        have h := (logConcave_basic_integrability hf).2.2.1
        exact h.congr (Eventually.of_forall fun x => (Real.rpow_two (pdf1 f x)).symm)
      have hcomp := hsq.comp_mul_left' (by norm_num : (2⁻¹ : ℝ) ≠ 0)
      exact hcomp.congr (Eventually.of_forall fun v => by simp [ψ, div_eq_inv_mul])
    have hχ_int : Integrable χ volume := by
      have hγ_int : Integrable (fun x : ℝ => (pdf1 f x) ^ γ) volume := by
        have hdom : Integrable (fun x : ℝ => (supPdf f) ^ θ * pdf1 f x) volume :=
          (pdf1_integrable f).const_mul _
        refine hdom.mono' ((logConcave_measurable hf).pow_const γ).aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (pdf1_nonneg f x) γ)]
        by_cases hx0 : pdf1 f x = 0
        · rw [hx0, Real.zero_rpow hγ_pos.ne', mul_zero]
        · have hx_pos : 0 < pdf1 f x := lt_of_le_of_ne (pdf1_nonneg f x) (Ne.symm hx0)
          rw [show γ = θ + 1 by ring, Real.rpow_add hx_pos, Real.rpow_one]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hx_pos.le (pdf1_le_supPdf hf x) hθ0.le) hx_pos.le
      have hcomp := hγ_int.comp_mul_left' (inv_ne_zero hγ_pos.ne')
      exact hcomp.congr (Eventually.of_forall fun w => by simp [χ, div_eq_inv_mul])
    have hψ_cont : ContinuousOn ψ J := by
      intro v hv
      obtain ⟨x, hxI, rfl⟩ := hv
      have h1 : ContinuousAt (fun t : ℝ => t / 2) (2 * x) := continuous_id.div_const 2 |>.continuousAt
      have h2 : ContinuousAt (pdf1 f) x := hcont_I.continuousAt (hI_open.mem_nhds hxI)
      have h3 : ContinuousAt (fun t : ℝ => pdf1 f (t / 2)) (2 * x) :=
        h2.comp_of_eq h1 (mul_div_cancel_left₀ x (by norm_num))
      have h4 : ContinuousAt (fun t : ℝ => (pdf1 f (t / 2)) ^ (2 : ℝ)) (2 * x) :=
        h3.rpow_const (Or.inl (show 0 < pdf1 f (2 * x / 2) by
          rw [mul_div_cancel_left₀ _ (by norm_num)]; exact interior_subset hxI).ne')
      exact h4.continuousWithinAt
    have hψ_pos : ∀ v ∈ J, 0 < ψ v := by
      rintro _ ⟨x, hxI, rfl⟩
      dsimp only [ψ]; rw [mul_div_cancel_left₀ _ (by norm_num)]
      exact Real.rpow_pos_of_pos (interior_subset hxI) _
    have hψ_zero : ∀ᵐ v : ℝ, v ∉ J → ψ v = 0 := by
      have hpre : ∀ᵐ v : ℝ, v / 2 ∉ I → pdf1 f (v / 2) = 0 := by
        have h1 : ∀ᵐ v : ℝ, (2⁻¹ : ℝ) * v ∉ I → pdf1 f ((2⁻¹ : ℝ) * v) = 0 := by
          rw [ae_iff] at hae_I ⊢
          have hs : {v : ℝ | ¬((2⁻¹ : ℝ) * v ∉ I → pdf1 f ((2⁻¹ : ℝ) * v) = 0)} =
              (fun v : ℝ => (2⁻¹ : ℝ) • v) ⁻¹' {x : ℝ | ¬(x ∉ I → pdf1 f x = 0)} := by
            ext v; simp [smul_eq_mul]
          rw [hs, Measure.addHaar_preimage_smul volume (by norm_num : (2⁻¹ : ℝ) ≠ 0), hae_I, mul_zero]
        filter_upwards [h1] with v hv; simpa [div_eq_inv_mul] using hv
      filter_upwards [hpre] with v hv hnotJ
      have hnotI : v / 2 ∉ I := fun hmem => hnotJ ⟨v / 2, hmem, by ring⟩
      dsimp only [ψ]; rw [hv hnotI, Real.zero_rpow (by norm_num)]
    have hpoint : ∀ u ∈ I, ∀ v ∈ J, φ u ^ (1 - θ) * ψ v ^ θ ≤ χ ((1 - θ) * u + θ * v) := by
      intro u huI v hvJ
      obtain ⟨y, hyI, rfl⟩ := hvJ
      have hu_pos : 0 < pdf1 f u := interior_subset huI
      have hy_pos : 0 < pdf1 f y := interior_subset hyI
      set w₁ := (1 - θ) / γ
      set w₂ := 2 * θ / γ
      have hw1 : 0 ≤ w₁ := div_nonneg (by linarith) hγ_pos.le
      have hw2 : 0 ≤ w₂ := div_nonneg (by linarith) hγ_pos.le
      have hwsum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂, γ]; field_simp [hγ_pos.ne']; ring
      have harg : ((1 - θ) * u + θ * (2 * y)) / γ = (1 - w₂) * u + w₂ * y := by
        dsimp only [w₂, γ]; field_simp [hγ_pos.ne']; ring
      have hlc := logConcave_rpow_ge hf hu_pos hy_pos hw2 (show w₂ ≤ 1 by linarith)
      have hpow := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hu_pos.le _) (Real.rpow_nonneg hy_pos.le _))
        hlc hγ_pos.le
      rw [Real.mul_rpow (Real.rpow_nonneg hu_pos.le _) (Real.rpow_nonneg hy_pos.le _),
        ← Real.rpow_mul hu_pos.le, ← Real.rpow_mul hy_pos.le,
        show (1 - w₂) * γ = 1 - θ by dsimp only [w₂, γ]; field_simp [hγ_pos.ne']; ring,
        show w₂ * γ = 2 * θ by dsimp only [w₂]; exact div_mul_cancel₀ _ hγ_pos.ne'] at hpow
      dsimp only [φ, ψ, χ]
      rw [mul_div_cancel_left₀ _ (by norm_num), ← Real.rpow_mul hy_pos.le, harg]
      exact hpow
    have hχ_cont : ContinuousOn χ ((fun p : ℝ × ℝ => (1 - θ) * p.1 + θ * p.2) '' (I ×ˢ J)) := by
      intro w hw
      obtain ⟨⟨u, v⟩, ⟨huI, hvJ⟩, rfl⟩ := hw
      obtain ⟨y, hyI, rfl⟩ := hvJ
      set w₁ := (1 - θ) / γ
      set w₂ := 2 * θ / γ
      have hw1 : 0 ≤ w₁ := div_nonneg (by linarith) hγ_pos.le
      have hw2 : 0 ≤ w₂ := div_nonneg (by linarith) hγ_pos.le
      have hwsum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂, γ]; field_simp [hγ_pos.ne']; ring
      have hmemI : ((1 - θ) * u + θ * (2 * y)) / γ ∈ I := by
        have harg : ((1 - θ) * u + θ * (2 * y)) / γ = w₁ • u + w₂ • y := by
          simp only [smul_eq_mul, w₁, w₂]; field_simp [hγ_pos.ne']
        rw [harg]; exact hI_conv huI hyI hw1 hw2 hwsum
      have h1 : ContinuousAt (fun t : ℝ => t / γ) ((1 - θ) * u + θ * (2 * y)) :=
        continuous_id.div_const γ |>.continuousAt
      have h2 : ContinuousAt (pdf1 f) (((1 - θ) * u + θ * (2 * y)) / γ) :=
        hcont_I.continuousAt (hI_open.mem_nhds hmemI)
      have h3 : ContinuousAt (fun t : ℝ => pdf1 f (t / γ)) ((1 - θ) * u + θ * (2 * y)) :=
        h2.comp_of_eq h1 rfl
      exact (h3.rpow_const (Or.inl (show 0 < pdf1 f (((1 - θ) * u + θ * (2 * y)) / γ) from
        interior_subset hmemI).ne')).continuousWithinAt
    have hpl_res := prekopa_leindler_1d hθ0 hθ1 hI_open hI_conv hI_ne hJ_open hJ_conv hJ_ne
      hφ_int (pdf1_nonneg f) hcont_I (fun u hu => interior_subset hu) hae_I
      hψ_int (fun v => Real.rpow_nonneg (pdf1_nonneg f _) _) hψ_cont hψ_pos hψ_zero
      hχ_int (fun w => Real.rpow_nonneg (pdf1_nonneg f _) _) hχ_cont hpoint
    have hI_φ : ∫ u : ℝ, φ u = 1 := pdf1_integral_one f
    have hI_ψ : ∫ v : ℝ, ψ v = collisionFunc f := by
      have hch := Measure.integral_comp_mul_left (g := fun x : ℝ => (pdf1 f x) ^ (2 : ℝ)) (2⁻¹ : ℝ)
      rw [inv_inv, abs_of_pos (by norm_num : (0 : ℝ) < 2), smul_eq_mul] at hch
      have heq : (∫ v : ℝ, ψ v) = ∫ v : ℝ, (pdf1 f ((2⁻¹ : ℝ) * v)) ^ (2 : ℝ) :=
        integral_congr_ae (Eventually.of_forall fun v => by simp [ψ, div_eq_inv_mul])
      rw [heq, hch]; unfold collisionFunc
      congr 1; exact integral_congr_ae (Eventually.of_forall fun x => Real.rpow_two _)
    have hI_χ : ∫ w : ℝ, χ w = γ * ∫ x : ℝ, (pdf1 f x) ^ γ := by
      have hch := Measure.integral_comp_mul_left (g := fun x : ℝ => (pdf1 f x) ^ γ) γ⁻¹
      rw [inv_inv, abs_of_pos hγ_pos, smul_eq_mul] at hch
      have heq : (∫ w : ℝ, χ w) = ∫ w : ℝ, (pdf1 f (γ⁻¹ * w)) ^ γ :=
        integral_congr_ae (Eventually.of_forall fun w => by simp [χ, div_eq_inv_mul])
      rw [heq, hch]
    rw [hI_φ, Real.one_rpow, one_mul, hI_ψ, hI_χ] at hpl_res
    exact hpl_res
  -- Step 2: Divide `((1 + θ) ∫ f^(1+θ) - 1) / θ ≥ (T_X^θ - 1) / θ` and let `θ → 0⁺` via DCT:
  have hlog_le : Real.log (collisionFunc f) ≤ 1 - diffEntropy f := by
    -- Take sequence `θ n = 1 / (n + 2) → 0⁺`:
    set θ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
    have hθ_pos : ∀ n, 0 < θ n := fun n => by dsimp only [θ]; positivity
    have hθ_lt1 : ∀ n, θ n < 1 := fun n => by
      dsimp only [θ]; rw [div_lt_one (by positivity)]; linarith
    have hθ_lim : Tendsto θ atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hRHS_lim : Tendsto (fun n : ℕ => ((collisionFunc f) ^ θ n - 1) / θ n) atTop (𝓝 (Real.log (collisionFunc f))) := by
      have hd : HasDerivAt (fun t : ℝ => Real.exp (t * Real.log (collisionFunc f))) (Real.log (collisionFunc f)) 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (Real.log (collisionFunc f))).exp
        simpa using h1
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
      have hcomp := hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ_lim
        (Eventually.of_forall fun n => (hθ_pos n).ne'))
      refine hcomp.congr (fun n => ?_)
      simp only [Function.comp_def, smul_eq_mul, zero_add, zero_mul, Real.exp_zero, div_eq_inv_mul]
      rw [Real.rpow_def_of_pos hT_pos]; ring
    -- Rewrite `(((1 + θ n) * ∫ f^(1 + θ n)) - 1) / θ n = ∫ f^(1 + θ n) + ∫ (f^(1 + θ n) - f) / θ n`:
    have hI1_lim : Tendsto (fun n : ℕ => ∫ x : ℝ, (pdf1 f x) ^ (1 + θ n)) atTop (𝓝 1) := by
      suffices h : Tendsto (fun n : ℕ => ∫ x : ℝ, (pdf1 f x) ^ (1 + θ n)) atTop (𝓝 (∫ x : ℝ, pdf1 f x)) by
        rwa [pdf1_integral_one] at h
      refine tendsto_integral_of_dominated_convergence (fun x => max 1 (supPdf f) * pdf1 f x)
        (fun n => ((logConcave_measurable hf).pow_const _).aestronglyMeasurable)
        ((pdf1_integrable f).const_mul _)
        (fun n => Eventually.of_forall fun x => ?_)
        (Eventually.of_forall fun x => ?_)
      · rw [Real.norm_of_nonneg (Real.rpow_nonneg (pdf1_nonneg f x) _)]
        by_cases hx0 : pdf1 f x = 0
        · rw [hx0, Real.zero_rpow (by linarith [hθ_pos n]), mul_zero]
        · have hx_pos : 0 < pdf1 f x := lt_of_le_of_ne (pdf1_nonneg f x) (Ne.symm hx0)
          rw [Real.rpow_add hx_pos, Real.rpow_one, mul_comm]
          have hpow_le : (pdf1 f x) ^ θ n ≤ max 1 (supPdf f) := by
            by_cases h1 : pdf1 f x ≤ 1
            · exact (Real.rpow_le_one hx_pos.le h1 (hθ_pos n).le).trans (le_max_left _ _)
            · push Not at h1
              calc (pdf1 f x) ^ θ n ≤ (pdf1 f x) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1.le (hθ_lt1 n).le
                _ = pdf1 f x := Real.rpow_one _
                _ ≤ supPdf f := pdf1_le_supPdf hf x
                _ ≤ max 1 (supPdf f) := le_max_right _ _
          exact mul_le_mul_of_nonneg_right hpow_le hx_pos.le
      · by_cases hx0 : pdf1 f x = 0
        · rw [hx0]
          have h0 : ∀ n, (0 : ℝ) ^ (1 + θ n) = 0 := fun n => Real.zero_rpow (by linarith [hθ_pos n])
          simp_rw [h0]; exact tendsto_const_nhds
        · have hx_pos : 0 < pdf1 f x := lt_of_le_of_ne (pdf1_nonneg f x) (Ne.symm hx0)
          have h1 : Tendsto (fun n : ℕ => 1 + θ n) atTop (𝓝 1) := by simpa using tendsto_const_nhds.add hθ_lim
          simpa [Function.comp_def, Real.rpow_one] using (continuousAt_const_rpow hx_pos.ne').tendsto.comp h1
    have hI2_lim : Tendsto (fun n : ℕ => ∫ x : ℝ, ((pdf1 f x) ^ (1 + θ n) - pdf1 f x) / θ n) atTop
        (𝓝 (-diffEntropy f)) := by
      have hent_int : Integrable (fun x : ℝ => |pdf1 f x * Real.log (pdf1 f x)|) volume := by
        have h := logConcave_entropy_integrable hf
        refine h.norm.congr (Eventually.of_forall fun x => ?_)
        dsimp only
        by_cases hx : pdf1 f x ≤ 0
        · have hx0 : pdf1 f x = 0 := le_antisymm hx (pdf1_nonneg f x)
          simp [hx0]
        · rw [ite_eq_right hx, Real.norm_eq_abs, neg_mul, abs_neg]
      have hent_val : -diffEntropy f = ∫ x : ℝ, (if pdf1 f x ≤ 0 then 0 else pdf1 f x * Real.log (pdf1 f x)) := by
        rw [diffEntropy_eq_integral_pdf1, ← integral_neg]
        congr 1; funext x; split_ifs <;> ring
      rw [hent_val]
      refine tendsto_integral_of_dominated_convergence
        (fun x => max 1 (supPdf f) * |pdf1 f x * Real.log (pdf1 f x)|)
        (fun n => ((((logConcave_measurable hf).pow_const _).sub (logConcave_measurable hf)).div_const _).aestronglyMeasurable)
        (hent_int.const_mul _)
        (fun n => Eventually.of_forall fun x => ?_)
        (Eventually.of_forall fun x => ?_)
      · by_cases hx0 : pdf1 f x = 0
        · rw [hx0, Real.zero_rpow (show 1 + θ n ≠ 0 by linarith [hθ_pos n])]; simp
        · have hx_pos : 0 < pdf1 f x := lt_of_le_of_ne (pdf1_nonneg f x) (Ne.symm hx0)
          rw [Real.rpow_add hx_pos, Real.rpow_one, show pdf1 f x * (pdf1 f x) ^ θ n - pdf1 f x =
            pdf1 f x * ((pdf1 f x) ^ θ n - 1) by ring, mul_div_assoc, Real.norm_eq_abs, abs_mul, abs_of_pos hx_pos]
          have hderiv_rpow : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (pdf1 f x) ^ s) ((pdf1 f x) ^ t * Real.log (pdf1 f x)) t := fun t => by
            have heq : (fun s : ℝ => (pdf1 f x) ^ s) = fun s => Real.exp (Real.log (pdf1 f x) * s) := by
              funext s; exact Real.rpow_def_of_pos hx_pos s
            rw [heq]
            have hd := ((hasDerivAt_id t).const_mul (Real.log (pdf1 f x))).exp
            refine hd.congr_deriv ?_
            simp only [id_eq, mul_one]; rw [← Real.rpow_def_of_pos hx_pos t]
          have hmvt := exists_deriv_eq_slope (fun t : ℝ => (pdf1 f x) ^ t) (hθ_pos n)
            (fun t _ => (hderiv_rpow t).continuousAt.continuousWithinAt)
            (fun t _ => (hderiv_rpow t).differentiableAt.differentiableWithinAt)
          obtain ⟨ξ, hξ, hξ_eq⟩ := hmvt
          rw [Real.rpow_zero, sub_zero, (hderiv_rpow ξ).deriv] at hξ_eq
          rw [← hξ_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos ξ)]
          have hpow_le : (pdf1 f x) ^ ξ ≤ max 1 (supPdf f) := by
            by_cases h1 : pdf1 f x ≤ 1
            · exact (Real.rpow_le_one hx_pos.le h1 hξ.1.le).trans (le_max_left _ _)
            · push Not at h1
              calc (pdf1 f x) ^ ξ ≤ (pdf1 f x) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le h1.le (hξ.2.le.trans (hθ_lt1 n).le)
                _ = pdf1 f x := Real.rpow_one _
                _ ≤ supPdf f := pdf1_le_supPdf hf x
                _ ≤ max 1 (supPdf f) := le_max_right _ _
          rw [abs_mul, abs_of_pos hx_pos]
          have hnn := mul_nonneg hx_pos.le (abs_nonneg (Real.log (pdf1 f x)))
          nlinarith only [hpow_le, hnn]
      · by_cases hx0 : pdf1 f x ≤ 0
        · have hx' : pdf1 f x = 0 := le_antisymm hx0 (pdf1_nonneg f x)
          rw [ite_eq_left hx0]
          have h0 : ∀ n, ((pdf1 f x) ^ (1 + θ n) - pdf1 f x) / θ n = 0 := fun n => by
            rw [hx', Real.zero_rpow (by linarith [hθ_pos n]), sub_self, zero_div]
          simp_rw [h0]; exact tendsto_const_nhds
        · rw [ite_eq_right hx0]
          have hx_pos : 0 < pdf1 f x := lt_of_not_ge hx0
          have hd : HasDerivAt (fun s : ℝ => (pdf1 f x) ^ s) (Real.log (pdf1 f x)) 0 := by
            have heq : (fun s : ℝ => (pdf1 f x) ^ s) = fun s => Real.exp (Real.log (pdf1 f x) * s) := by
              funext s; exact Real.rpow_def_of_pos hx_pos s
            rw [heq]
            have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (Real.log (pdf1 f x))).exp
            simpa using h1
          have hcomp := (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθ_lim
              (Eventually.of_forall fun n => (hθ_pos n).ne'))
          have hmul := tendsto_const_nhds (x := pdf1 f x) |>.mul hcomp
          refine hmul.congr fun n => ?_
          simp only [Function.comp_def, smul_eq_mul, zero_add, Real.rpow_zero]
          rw [Real.rpow_add hx_pos, Real.rpow_one]; ring
    have hLHS_lim : Tendsto (fun n : ℕ => (((1 + θ n) * ∫ x : ℝ, (pdf1 f x) ^ (1 + θ n)) - 1) / θ n) atTop
        (𝓝 (1 - diffEntropy f)) := by
      have hadd := hI1_lim.add hI2_lim
      rw [show (1 : ℝ) + -diffEntropy f = 1 - diffEntropy f by ring] at hadd
      refine hadd.congr fun n => ?_
      have hint_pow : Integrable (fun x : ℝ => (pdf1 f x) ^ (1 + θ n)) volume := by
        refine ((pdf1_integrable f).const_mul (max 1 (supPdf f))).mono'
          ((logConcave_measurable hf).pow_const _).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (pdf1_nonneg f x) _)]
        by_cases hx0 : pdf1 f x = 0
        · rw [hx0, Real.zero_rpow (by linarith [hθ_pos n]), mul_zero]
        · have hx_pos : 0 < pdf1 f x := lt_of_le_of_ne (pdf1_nonneg f x) (Ne.symm hx0)
          rw [Real.rpow_add hx_pos, Real.rpow_one, mul_comm]
          have hpow_le : (pdf1 f x) ^ θ n ≤ max 1 (supPdf f) := by
            by_cases h1 : pdf1 f x ≤ 1
            · exact (Real.rpow_le_one hx_pos.le h1 (hθ_pos n).le).trans (le_max_left _ _)
            · push Not at h1
              calc (pdf1 f x) ^ θ n ≤ (pdf1 f x) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1.le (hθ_lt1 n).le
                _ = pdf1 f x := Real.rpow_one _
                _ ≤ supPdf f := pdf1_le_supPdf hf x
                _ ≤ max 1 (supPdf f) := le_max_right _ _
          exact mul_le_mul_of_nonneg_right hpow_le hx_pos.le
      rw [integral_div, integral_sub hint_pow (pdf1_integrable f), pdf1_integral_one]
      have hθne : θ n ≠ 0 := (hθ_pos n).ne'
      field_simp [hθne]; ring
    exact le_of_tendsto_of_tendsto hRHS_lim hLHS_lim (Eventually.of_forall fun n =>
      div_le_div_of_nonneg_right (sub_le_sub_right (hpl (θ n) (hθ_pos n) (hθ_lt1 n)) 1) (hθ_pos n).le)
  unfold entropyScale
  calc Real.exp (diffEntropy f - 1) * collisionFunc f
      = Real.exp (diffEntropy f - 1) * Real.exp (Real.log (collisionFunc f)) := by rw [Real.exp_log hT_pos]
    _ = Real.exp (diffEntropy f - 1 + Real.log (collisionFunc f)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    _ = 1 := Real.exp_zero

/-! ### Helper: `symSurv` of a one-sided exponential of scale `a ≠ 0` is `exp(-t / |a|)` -/

private lemma symSurv_oneSidedExp {f : Density 1} {a b : ℝ} (ha : a ≠ 0)
    (hf : ∀ᵐ x : ℝ, pdf1 f x = oneSidedExpPdf a b x) (t : ℝ) (ht : 0 ≤ t) :
    symSurv f t = Real.exp (-t / |a|) := by
  have habs : 0 < |a| := abs_pos.mpr ha
  -- Compute `pdf1 (diffDensity f) z = (2 * |a|)⁻¹ * exp (-|z| / |a|)` directly from `opposite_exponential_convolution_pdf`:
  have hdiff : ∀ z : ℝ, pdf1 (diffDensity f) z = (2 * |a|)⁻¹ * Real.exp (-|z| / |a|) := fun z => by
    have href : ∀ᵐ x : ℝ, pdf1 (reflectDensity f) x = oneSidedExpPdf (-a) (-b) x := by
      have hneg : ∀ᵐ x : ℝ, pdf1 f (-x) = oneSidedExpPdf a b (-x) :=
        (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hf
      filter_upwards [hneg] with x hx
      rw [pdf1_reflectDensity, hx]; unfold oneSidedExpPdf
      rw [show (-x - b) / a = (x - -b) / -a by field_simp [ha]; ring, abs_neg]
    have hstd_eq : ∀ (s : ℝ) (hs : 0 < s) (c : ℝ),
        ∀ᵐ x : ℝ, pdf1 (shiftDensity c (scaleDensity s hs standardExponential)) x = oneSidedExpPdf s c x := by
      intro s hs c
      have hae_ne : ∀ᵐ x : ℝ, x ≠ c := by
        rw [ae_iff]; have : {x : ℝ | ¬x ≠ c} = {c} := by ext x; simp
        rw [this]; exact Real.volume_singleton
      filter_upwards [hae_ne] with x hx
      rw [pdf1_shiftDensity, pdf1_scaleDensity]
      have hstd : pdf1 standardExponential ((x - c) / s) =
          (Ioi (0 : ℝ)).indicator (fun u => Real.exp (-u)) ((x - c) / s) := rfl
      rw [hstd]; unfold oneSidedExpPdf; rw [abs_of_pos hs]
      by_cases hxc : c < x
      · have hp : 0 < (x - c) / s := div_pos (sub_pos.mpr hxc) hs
        rw [Set.indicator_of_mem hp, ite_eq_left hp.le]
      · have hn : (x - c) / s < 0 := div_neg_of_neg_of_pos (sub_neg.mpr (lt_of_le_of_ne (not_lt.mp hxc) hx)) hs
        rw [Set.indicator_of_notMem (not_lt.mpr hn.le), mul_zero, ite_eq_right (not_le.mpr hn)]
    have href_eq : ∀ (s : ℝ) (hs : 0 < s) (c : ℝ),
        ∀ᵐ x : ℝ, pdf1 (shiftDensity c (scaleDensity s hs reflectedExponential)) x = oneSidedExpPdf (-s) c x := by
      intro s hs c
      have hae_ne : ∀ᵐ x : ℝ, x ≠ c := by
        rw [ae_iff]; have : {x : ℝ | ¬x ≠ c} = {c} := by ext x; simp
        rw [this]; exact Real.volume_singleton
      filter_upwards [hae_ne] with x hx
      rw [pdf1_shiftDensity, pdf1_scaleDensity]
      have hr : pdf1 reflectedExponential ((x - c) / s) =
          (Ioi (0 : ℝ)).indicator (fun u => Real.exp (-u)) (-((x - c) / s)) := by
        unfold pdf1 reflectedExponential Bridge.scaleDensity1D standardExponential; norm_num; rfl
      rw [hr]; unfold oneSidedExpPdf; rw [abs_neg, abs_of_pos hs, div_neg]
      by_cases hxc : x < c
      · have hp : 0 < -((x - c) / s) := neg_pos.mpr (div_neg_of_neg_of_pos (sub_neg.mpr hxc) hs)
        rw [Set.indicator_of_mem hp, ite_eq_left hp.le]
      · have hn : -((x - c) / s) < 0 := neg_neg_of_pos (div_pos (sub_pos.mpr (lt_of_le_of_ne (not_lt.mp hxc) (Ne.symm hx))) hs)
        rw [Set.indicator_of_notMem (not_lt.mpr hn.le), mul_zero, ite_eq_right (not_le.mpr hn)]
    have hcore : pdf1 (diffDensity f) z =
        pdf1 (scaleDensity |a| habs (Bridge.convDensity standardExponential reflectedExponential)) z := by
      unfold diffDensity
      rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
      · have hf' : ∀ᵐ x, pdf1 f x = pdf1 (shiftDensity b (scaleDensity |a| habs reflectedExponential)) x := by
          filter_upwards [hf, href_eq |a| habs b] with x h1 h2; rw [h1, h2, abs_of_neg ha_neg, neg_neg]
        have hrf' : ∀ᵐ x, pdf1 (reflectDensity f) x = pdf1 (shiftDensity (-b) (scaleDensity |a| habs standardExponential)) x := by
          filter_upwards [href, hstd_eq |a| habs (-b)] with x h1 h2; rw [h1, h2, abs_of_neg ha_neg]
        rw [pdf1_convDensity_congr_ae hf' hrf' z, pdf1_convDensity_comm,
          pdf1_convDensity_shiftDensity, pdf1_shiftDensity, show -b + b = 0 by ring, sub_zero,
          pdf1_convDensity_scaleDensity]
      · have hf' : ∀ᵐ x, pdf1 f x = pdf1 (shiftDensity b (scaleDensity |a| habs standardExponential)) x := by
          filter_upwards [hf, hstd_eq |a| habs b] with x h1 h2; rw [h1, h2, abs_of_pos ha_pos]
        have hrf' : ∀ᵐ x, pdf1 (reflectDensity f) x = pdf1 (shiftDensity (-b) (scaleDensity |a| habs reflectedExponential)) x := by
          filter_upwards [href, href_eq |a| habs (-b)] with x h1 h2; rw [h1, h2, abs_of_pos ha_pos]
        rw [pdf1_convDensity_congr_ae hf' hrf' z,
          pdf1_convDensity_shiftDensity, pdf1_shiftDensity, show b + -b = 0 by ring, sub_zero,
          pdf1_convDensity_scaleDensity]
    rw [hcore, pdf1_scaleDensity]
    change |a|⁻¹ * (Bridge.convDensity standardExponential reflectedExponential).pdf (fun _ => z / |a|) = _
    rw [opposite_exponential_convolution_pdf, abs_div, abs_of_pos habs, show -(|z| / |a|) = -|z| / |a| by ring]
    ring
  unfold symSurv tailFunc
  rw [setIntegral_congr_fun measurableSet_Ioi fun z hz => by
    rw [hdiff z, abs_of_pos (lt_of_le_of_lt ht (Set.mem_Ioi.mp hz))]]
  rw [integral_const_mul]
  have h1 : ∫ z in Ioi t, Real.exp (-z / |a|) = |a| * Real.exp (-t / |a|) := by
    have heq : ∫ z in Ioi t, Real.exp (-z / |a|) = ∫ z in Ioi t, Real.exp (-(|a|⁻¹) * z) :=
      setIntegral_congr_fun measurableSet_Ioi fun z _ => by congr 1; ring
    rw [heq, integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr habs)) t]
    field_simp [habs.ne']
  rw [h1]; field_simp [habs.ne']

/-! ### Proposition 2 (`prop:renyi2`): Collision Entropy Subadditivity + Equality -/

set_option maxHeartbeats 800000 in
/-- **Proposition 2 (`prop:renyi2`, Collision Entropy Subadditivity & Equality):**
For independent real log-concave random variables `X, Y`,
`1 / T_{X+Y} ≤ 1 / T_X + 1 / T_Y` (equivalently `e^{h_2(X+Y)} ≤ e^{h_2(X)} + e^{h_2(Y)}`).
Equality holds if and only if both `X` and `Y` are translated or reflected one-sided
exponential variables, with arbitrary scales and orientations. -/
theorem collision_entropy_subadditivity {f g : Density 1}
    (hf : LogConcaveLineDensity f) (hg : LogConcaveLineDensity g) :
    1 / collisionFunc (Bridge.convDensity f g) ≤ 1 / collisionFunc f + 1 / collisionFunc g ∧
    (1 / collisionFunc (Bridge.convDensity f g) = 1 / collisionFunc f + 1 / collisionFunc g ↔
      (∃ (a₁ b₁ : ℝ), a₁ ≠ 0 ∧ ∀ᵐ x : ℝ, pdf1 f x = oneSidedExpPdf a₁ b₁ x) ∧
      (∃ (a₂ b₂ : ℝ), a₂ ≠ 0 ∧ ∀ᵐ x : ℝ, pdf1 g x = oneSidedExpPdf a₂ b₂ x)) := by
  have hS := logConcave_conv hf hg
  have hTf_pos : 0 < collisionFunc f := by
    have h1 := logConcave_scale_collision_ge hf
    have h2 := entropyScale_pos f
    have h3 : 0 < 2 / Real.exp 1 := by positivity
    nlinarith
  have hTg_pos : 0 < collisionFunc g := by
    have h1 := logConcave_scale_collision_ge hg
    have h2 := entropyScale_pos g
    have h3 : 0 < 2 / Real.exp 1 := by positivity
    nlinarith
  have hTS_pos : 0 < collisionFunc (Bridge.convDensity f g) := by
    have h1 := logConcave_scale_collision_ge hS
    have h2 := entropyScale_pos (Bridge.convDensity f g)
    have h3 : 0 < 2 / Real.exp 1 := by positivity
    nlinarith
  obtain ⟨hsum, ha1_lo, ha1_hi, ha2_lo, ha2_hi, hTS_ge⟩ := hazard_bounds hf hg
  set H := survivalOverlap f g
  set a₁ := (∫ t in Ioi (0 : ℝ), (2 * pdf1 (diffDensity f) t) * symSurv g t) / H
  set a₂ := (∫ t in Ioi (0 : ℝ), symSurv f t * (2 * pdf1 (diffDensity g) t)) / H
  have hH_pos : 0 < H := survivalOverlap_pos hf hg
  have ha1_pos : 0 < a₁ := lt_of_lt_of_le hTf_pos ha1_lo
  have ha2_pos : 0 < a₂ := lt_of_lt_of_le hTg_pos ha2_lo
  have hH_eq : H = 1 / (a₁ + a₂) := by rw [hsum, one_div_one_div]
  have hineq1 : 1 / collisionFunc (Bridge.convDensity f g) ≤ 1 / a₁ + 1 / a₂ := by
    have hprod : 0 < H * a₁ * a₂ := by positivity
    calc 1 / collisionFunc (Bridge.convDensity f g)
        ≤ 1 / (H * a₁ * a₂) := one_div_le_one_div_of_le hprod hTS_ge
      _ = 1 / a₁ + 1 / a₂ := by rw [hH_eq]; field_simp [ha1_pos.ne', ha2_pos.ne', (add_pos ha1_pos ha2_pos).ne']; ring
  have hineq2 : 1 / a₁ + 1 / a₂ ≤ 1 / collisionFunc f + 1 / collisionFunc g :=
    add_le_add (one_div_le_one_div_of_le hTf_pos ha1_lo) (one_div_le_one_div_of_le hTg_pos ha2_lo)
  refine ⟨hineq1.trans hineq2, ⟨fun heq => ?_, fun ⟨⟨a₁, b₁, ha₁, hf_exp⟩, ⟨a₂, b₂, ha₂, hg_exp⟩⟩ => ?_⟩⟩
  · -- Equality `⇒`: `a₁ = T_X` and `a₂ = T_Y`:
    have ha1_eq : a₁ = collisionFunc f := by
      have h1 : 1 / a₁ = 1 / collisionFunc f := by
        have hle1 := one_div_le_one_div_of_le hTf_pos ha1_lo
        have hle2 := one_div_le_one_div_of_le hTg_pos ha2_lo
        linarith
      exact inv_injective (by simpa [one_div] using h1)
    have ha2_eq : a₂ = collisionFunc g := by
      have h1 : 1 / a₂ = 1 / collisionFunc g := by
        have hle1 := one_div_le_one_div_of_le hTf_pos ha1_lo
        have hle2 := one_div_le_one_div_of_le hTg_pos ha2_lo
        linarith
      exact inv_injective (by simpa [one_div] using h1)
    -- Show `2 * f_ΔX(t) = T_X * U(t)` and `2 * f_ΔY(t) = T_Y * V(t)` wherever `U(t) * V(t) > 0`:
    have hpt_f : ∀ t : ℝ, 0 ≤ t → collisionFunc f * symSurv f t ≤ 2 * pdf1 (diffDensity f) t := fun t ht => by
      by_cases h0 : symSurv f t = 0
      · rw [h0, mul_zero]; exact mul_nonneg (by norm_num) (pdf1_nonneg _ _)
      · have hpos : 0 < symSurv f t := lt_of_le_of_ne (symSurv_nonneg f t) (Ne.symm h0)
        have h0p : (0 : ℝ) ∈ {x : ℝ | 0 < symSurv f x} := by change 0 < symSurv f 0; rw [symSurv_zero]; exact zero_lt_one
        have hm := hazardRate_monotoneOn hf h0p hpos ht
        unfold hazardRate at hm
        rw [symSurv_zero, ite_eq_right one_ne_zero, div_one, two_mul_pdf1_diffDensity_zero, ite_eq_right h0] at hm
        exact (le_div_iff₀ hpos).mp hm
    have hpt_g : ∀ t : ℝ, 0 ≤ t → collisionFunc g * symSurv g t ≤ 2 * pdf1 (diffDensity g) t := fun t ht => by
      by_cases h0 : symSurv g t = 0
      · rw [h0, mul_zero]; exact mul_nonneg (by norm_num) (pdf1_nonneg _ _)
      · have hpos : 0 < symSurv g t := lt_of_le_of_ne (symSurv_nonneg g t) (Ne.symm h0)
        have h0p : (0 : ℝ) ∈ {x : ℝ | 0 < symSurv g x} := by change 0 < symSurv g 0; rw [symSurv_zero]; exact zero_lt_one
        have hm := hazardRate_monotoneOn hg h0p hpos ht
        unfold hazardRate at hm
        rw [symSurv_zero, ite_eq_right one_ne_zero, div_one, two_mul_pdf1_diffDensity_zero, ite_eq_right h0] at hm
        exact (le_div_iff₀ hpos).mp hm
    have hint1 : IntegrableOn (fun t => (2 * pdf1 (diffDensity f) t) * symSurv g t) (Ioi (0 : ℝ)) volume :=
      ((pdf1_integrable _).integrableOn.const_mul 2).mono'
        (((continuous_const.mul (continuous_pdf1_diffDensity hf)).aestronglyMeasurable).mul
          (symSurv_antitone g).measurable.aestronglyMeasurable) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pdf1_nonneg _ _)) (symSurv_nonneg g t))]
        nlinarith [pdf1_nonneg (diffDensity f) t, symSurv_le_one g (show 0 < t from ht).le])
    have hint2 : IntegrableOn (fun t => symSurv f t * (2 * pdf1 (diffDensity g) t)) (Ioi (0 : ℝ)) volume :=
      ((pdf1_integrable _).integrableOn.const_mul 2).mono'
        ((symSurv_antitone f).measurable.aestronglyMeasurable.mul
          ((continuous_const.mul (continuous_pdf1_diffDensity hg)).aestronglyMeasurable)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_of_nonneg (mul_nonneg (symSurv_nonneg f t) (mul_nonneg (by norm_num) (pdf1_nonneg _ _)))]
        nlinarith [pdf1_nonneg (diffDensity g) t, symSurv_le_one f (show 0 < t from ht).le])
    have hdiff_f_zero : ∫ t in Ioi (0 : ℝ), (2 * pdf1 (diffDensity f) t - collisionFunc f * symSurv f t) * symSurv g t = 0 := by
      have heq1 : (fun t => (2 * pdf1 (diffDensity f) t - collisionFunc f * symSurv f t) * symSurv g t) =
          fun t => (2 * pdf1 (diffDensity f) t) * symSurv g t - collisionFunc f * (symSurv f t * symSurv g t) := by
        funext t; ring
      rw [heq1, integral_sub hint1 ((survivalOverlap_integrable hf).const_mul _), integral_const_mul]
      have h1 := (div_eq_iff hH_pos.ne').mp ha1_eq
      change (∫ t in Ioi (0 : ℝ), (2 * pdf1 (diffDensity f) t) * symSurv g t) - collisionFunc f * H = 0
      linarith
    have hdiff_g_zero : ∫ t in Ioi (0 : ℝ), symSurv f t * (2 * pdf1 (diffDensity g) t - collisionFunc g * symSurv g t) = 0 := by
      have heq1 : (fun t => symSurv f t * (2 * pdf1 (diffDensity g) t - collisionFunc g * symSurv g t)) =
          fun t => symSurv f t * (2 * pdf1 (diffDensity g) t) - collisionFunc g * (symSurv f t * symSurv g t) := by
        funext t; ring
      rw [heq1, integral_sub hint2 ((survivalOverlap_integrable hf).const_mul _), integral_const_mul]
      have h1 := (div_eq_iff hH_pos.ne').mp ha2_eq
      change (∫ t in Ioi (0 : ℝ), symSurv f t * (2 * pdf1 (diffDensity g) t)) - collisionFunc g * H = 0
      linarith
    have hcontU : Continuous (symSurv f) := continuous_iff_continuousAt.mpr fun t => (symSurv_hasDerivAt hf t).continuousAt
    have hcontV : Continuous (symSurv g) := continuous_iff_continuousAt.mpr fun t => (symSurv_hasDerivAt hg t).continuousAt
    have hcont_f : Continuous (fun t => (2 * pdf1 (diffDensity f) t - collisionFunc f * symSurv f t) * symSurv g t) :=
      ((continuous_const.mul (continuous_pdf1_diffDensity hf)).sub (continuous_const.mul hcontU)).mul hcontV
    have hcont_g : Continuous (fun t => symSurv f t * (2 * pdf1 (diffDensity g) t - collisionFunc g * symSurv g t)) :=
      hcontU.mul ((continuous_const.mul (continuous_pdf1_diffDensity hg)).sub (continuous_const.mul hcontV))
    have hzero_f : ∀ t : ℝ, 0 < t → (2 * pdf1 (diffDensity f) t - collisionFunc f * symSurv f t) * symSurv g t = 0 := by
      intro t ht
      have hnn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ (2 * pdf1 (diffDensity f) s - collisionFunc f * symSurv f s) * symSurv g s :=
        fun s hs => mul_nonneg (sub_nonneg.mpr (hpt_f s (show 0 < s from hs).le)) (symSurv_nonneg g s)
      have hae0 : (fun s => (2 * pdf1 (diffDensity f) s - collisionFunc f * symSurv f s) * symSurv g s) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
        refine (integral_eq_zero_iff_of_nonneg_ae ?_ ?_).mp hdiff_f_zero
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact hnn s hs
        · have heq1 : (fun s => (2 * pdf1 (diffDensity f) s - collisionFunc f * symSurv f s) * symSurv g s) =
              fun s => (2 * pdf1 (diffDensity f) s) * symSurv g s - collisionFunc f * (symSurv f s * symSurv g s) := by
            funext s; ring
          rw [heq1]; exact hint1.sub ((survivalOverlap_integrable hf).const_mul _)
      by_contra hne
      have hpos : 0 < (2 * pdf1 (diffDensity f) t - collisionFunc f * symSurv f t) * symSurv g t :=
        lt_of_le_of_ne (hnn t ht) (Ne.symm hne)
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont_f.continuousAt (x := t))
        (((2 * pdf1 (diffDensity f) t - collisionFunc f * symSurv f t) * symSurv g t) / 2) (by linarith)
      have hopen : IsOpen (Ioi (0 : ℝ) ∩ Metric.ball t δ) := isOpen_Ioi.inter Metric.isOpen_ball
      have hne_set : (Ioi (0 : ℝ) ∩ Metric.ball t δ).Nonempty := ⟨t, ht, Metric.mem_ball_self hδ⟩
      have hvol_pos : 0 < volume (Ioi (0 : ℝ) ∩ Metric.ball t δ) := hopen.measure_pos volume hne_set
      have hnull : volume {s ∈ Ioi (0 : ℝ) | (2 * pdf1 (diffDensity f) s - collisionFunc f * symSurv f s) * symSurv g s ≠ 0} = 0 := by
        have h1 : ∀ᵐ s ∂volume, s ∈ Ioi (0 : ℝ) → (2 * pdf1 (diffDensity f) s - collisionFunc f * symSurv f s) * symSurv g s = 0 :=
          (ae_restrict_iff' measurableSet_Ioi).mp hae0
        rw [ae_iff] at h1; convert h1 using 2; ext s; simp [and_comm]
      have hsub : Ioi (0 : ℝ) ∩ Metric.ball t δ ⊆
          {s ∈ Ioi (0 : ℝ) | (2 * pdf1 (diffDensity f) s - collisionFunc f * symSurv f s) * symSurv g s ≠ 0} := fun s hs => by
        refine ⟨hs.1, ?_⟩
        have hd := hball hs.2; rw [Real.dist_eq, abs_lt] at hd; linarith
      exact hvol_pos.ne' (measure_mono_null hsub hnull)
    have hzero_g : ∀ t : ℝ, 0 < t → symSurv f t * (2 * pdf1 (diffDensity g) t - collisionFunc g * symSurv g t) = 0 := by
      intro t ht
      have hnn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ symSurv f s * (2 * pdf1 (diffDensity g) s - collisionFunc g * symSurv g s) :=
        fun s hs => mul_nonneg (symSurv_nonneg f s) (sub_nonneg.mpr (hpt_g s (show 0 < s from hs).le))
      have hae0 : (fun s => symSurv f s * (2 * pdf1 (diffDensity g) s - collisionFunc g * symSurv g s)) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
        refine (integral_eq_zero_iff_of_nonneg_ae ?_ ?_).mp hdiff_g_zero
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs; exact hnn s hs
        · have heq1 : (fun s => symSurv f s * (2 * pdf1 (diffDensity g) s - collisionFunc g * symSurv g s)) =
              fun s => symSurv f s * (2 * pdf1 (diffDensity g) s) - collisionFunc g * (symSurv f s * symSurv g s) := by
            funext s; ring
          rw [heq1]; exact hint2.sub ((survivalOverlap_integrable hf).const_mul _)
      by_contra hne
      have hpos : 0 < symSurv f t * (2 * pdf1 (diffDensity g) t - collisionFunc g * symSurv g t) :=
        lt_of_le_of_ne (hnn t ht) (Ne.symm hne)
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont_g.continuousAt (x := t))
        ((symSurv f t * (2 * pdf1 (diffDensity g) t - collisionFunc g * symSurv g t)) / 2) (by linarith)
      have hopen : IsOpen (Ioi (0 : ℝ) ∩ Metric.ball t δ) := isOpen_Ioi.inter Metric.isOpen_ball
      have hvol_pos : 0 < volume (Ioi (0 : ℝ) ∩ Metric.ball t δ) := hopen.measure_pos volume ⟨t, ht, Metric.mem_ball_self hδ⟩
      have hnull : volume {s ∈ Ioi (0 : ℝ) | symSurv f s * (2 * pdf1 (diffDensity g) s - collisionFunc g * symSurv g s) ≠ 0} = 0 := by
        have h1 : ∀ᵐ s ∂volume, s ∈ Ioi (0 : ℝ) → symSurv f s * (2 * pdf1 (diffDensity g) s - collisionFunc g * symSurv g s) = 0 :=
          (ae_restrict_iff' measurableSet_Ioi).mp hae0
        rw [ae_iff] at h1; convert h1 using 2; ext s; simp [and_comm]
      have hsub : Ioi (0 : ℝ) ∩ Metric.ball t δ ⊆
          {s ∈ Ioi (0 : ℝ) | symSurv f s * (2 * pdf1 (diffDensity g) s - collisionFunc g * symSurv g s) ≠ 0} := fun s hs => by
        refine ⟨hs.1, ?_⟩
        have hd := hball hs.2; rw [Real.dist_eq, abs_lt] at hd; linarith
      exact hvol_pos.ne' (measure_mono_null hsub hnull)
    -- Show `∀ t ≥ 0, U(t) = exp (-T_X * t) ∧ V(t) = exp (-T_Y * t)` by ODE uniqueness on `[0, ∞)`:
    -- `h(t) = exp(T_X * t) * U(t)` and `k(t) = exp(T_Y * t) * V(t)` have `h(0) = k(0) = 1` and `h'(t) = k'(t) = 0` wherever `U(t) > 0, V(t) > 0`:
    have hall_pos : ∀ t : ℝ, 0 ≤ t → 0 < symSurv f t ∧ 0 < symSurv g t := by
      by_contra hnot; push Not at hnot
      set S0 := {t : ℝ | 0 ≤ t ∧ (symSurv f t = 0 ∨ symSurv g t = 0)}
      have hS0_ne : S0.Nonempty := by
        obtain ⟨t, ht, h⟩ := hnot
        refine ⟨t, ht, ?_⟩
        by_cases hf0 : symSurv f t = 0
        · exact Or.inl hf0
        · exact Or.inr (le_antisymm (h (lt_of_le_of_ne (symSurv_nonneg f t) (Ne.symm hf0))) (symSurv_nonneg g t))
      have hS0_bdd : BddBelow S0 := ⟨0, fun _ ht => ht.1⟩
      set t₀ := sInf S0
      have ht0_nn : 0 ≤ t₀ := le_csInf hS0_ne fun _ ht => ht.1
      have ht0_pos : 0 < t₀ := by
        -- By continuity at 0 where `U(0) = V(0) = 1`, `U, V > 0` on `[0, δ)`:
        have hU0 := Metric.continuousAt_iff.mp (hcontU.continuousAt (x := 0)) (1 / 2) (by norm_num)
        have hV0 := Metric.continuousAt_iff.mp (hcontV.continuousAt (x := 0)) (1 / 2) (by norm_num)
        obtain ⟨δ₁, hδ1, hUδ⟩ := hU0
        obtain ⟨δ₂, hδ2, hVδ⟩ := hV0
        set δ := min δ₁ δ₂
        have hδ : 0 < δ := lt_min hδ1 hδ2
        have hle : δ ≤ t₀ := le_csInf hS0_ne fun t ht => by
          by_contra hlt; push Not at hlt
          have h1 := hUδ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact lt_of_lt_of_le hlt (min_le_left _ _))
          have h2 := hVδ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact lt_of_lt_of_le hlt (min_le_right _ _))
          rw [symSurv_zero, Real.dist_eq, abs_lt] at h1 h2
          rcases ht.2 with hf0 | hg0 <;> linarith
        linarith
      have hconst_on : ∀ (F : ℝ → ℝ) (b : ℝ), 0 ≤ b → ContinuousOn F (Icc 0 b) →
          (∀ s ∈ Ioo 0 b, HasDerivAt F 0 s) → ∀ t ∈ Icc 0 b, F t = F 0 := by
        intro F b hb hF_cont hF_deriv t ht
        have hmono : MonotoneOn F (Icc 0 b) := monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hF_cont
          (fun s hs => by rw [interior_Icc] at hs; exact (hF_deriv s hs).differentiableAt.differentiableWithinAt)
          (fun s hs => by rw [interior_Icc] at hs; rw [(hF_deriv s hs).deriv])
        have hanti : AntitoneOn F (Icc 0 b) := antitoneOn_of_deriv_nonpos (convex_Icc 0 b) hF_cont
          (fun s hs => by rw [interior_Icc] at hs; exact (hF_deriv s hs).differentiableAt.differentiableWithinAt)
          (fun s hs => by rw [interior_Icc] at hs; rw [(hF_deriv s hs).deriv])
        exact le_antisymm (hanti ⟨le_rfl, hb⟩ ht ht.1) (hmono ⟨le_rfl, hb⟩ ht ht.1)
      have hconst_U : ∀ t ∈ Icc (0 : ℝ) t₀, Real.exp (collisionFunc f * t) * symSurv f t = 1 := by
        intro t ht
        have h := hconst_on (fun s => Real.exp (collisionFunc f * s) * symSurv f s) t₀ ht0_nn
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hcontU).continuousOn)
          (fun s hs => by
            have hVs : 0 < symSurv g s := by
              by_contra hle; push Not at hle
              exact not_lt.mpr (csInf_le hS0_bdd ⟨hs.1.le, Or.inr (le_antisymm hle (symSurv_nonneg g s))⟩) hs.2
            have hz := (mul_eq_zero.mp (hzero_f s hs.1)).resolve_right hVs.ne'
            have hd := ((hasDerivAt_id s).const_mul (collisionFunc f) |>.exp).mul (symSurv_hasDerivAt hf s)
            refine hd.congr_deriv ?_
            simp only [id_eq, mul_one]
            rw [show 2 * pdf1 (diffDensity f) s = collisionFunc f * symSurv f s by linarith]; ring) t ht
        simpa [mul_zero, Real.exp_zero, symSurv_zero] using h
      have hconst_V : ∀ t ∈ Icc (0 : ℝ) t₀, Real.exp (collisionFunc g * t) * symSurv g t = 1 := by
        intro t ht
        have h := hconst_on (fun s => Real.exp (collisionFunc g * s) * symSurv g s) t₀ ht0_nn
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hcontV).continuousOn)
          (fun s hs => by
            have hUs : 0 < symSurv f s := by
              by_contra hle; push Not at hle
              exact not_lt.mpr (csInf_le hS0_bdd ⟨hs.1.le, Or.inl (le_antisymm hle (symSurv_nonneg f s))⟩) hs.2
            have hz := (mul_eq_zero.mp (hzero_g s hs.1)).resolve_left hUs.ne'
            have hd := ((hasDerivAt_id s).const_mul (collisionFunc g) |>.exp).mul (symSurv_hasDerivAt hg s)
            refine hd.congr_deriv ?_
            simp only [id_eq, mul_one]
            rw [show 2 * pdf1 (diffDensity g) s = collisionFunc g * symSurv g s by linarith]; ring) t ht
        simpa [mul_zero, Real.exp_zero, symSurv_zero] using h
      have hUt0 : 0 < symSurv f t₀ := by
        have h := hconst_U t₀ ⟨ht0_nn, le_rfl⟩
        have he := Real.exp_pos (collisionFunc f * t₀)
        nlinarith
      have hVt0 : 0 < symSurv g t₀ := by
        have h := hconst_V t₀ ⟨ht0_nn, le_rfl⟩
        have he := Real.exp_pos (collisionFunc g * t₀)
        nlinarith
      -- Contradiction: `t₀ = sInf S0` is a limit point of `S0`, so by continuity `U(t₀) = 0 ∨ V(t₀) = 0`:
      have hU0_t := Metric.continuousAt_iff.mp (hcontU.continuousAt (x := t₀)) (symSurv f t₀ / 2) (by linarith)
      have hV0_t := Metric.continuousAt_iff.mp (hcontV.continuousAt (x := t₀)) (symSurv g t₀ / 2) (by linarith)
      obtain ⟨δ₁, hδ1, hUδ⟩ := hU0_t
      obtain ⟨δ₂, hδ2, hVδ⟩ := hV0_t
      obtain ⟨t, htS0, ht_lt⟩ := Real.lt_sInf_add_pos hS0_ne (lt_min hδ1 hδ2)
      have hge : t₀ ≤ t := csInf_le hS0_bdd htS0
      have h1 := hUδ (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
        exact lt_of_lt_of_le (by linarith) (min_le_left _ _))
      have h2 := hVδ (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
        exact lt_of_lt_of_le (by linarith) (min_le_right _ _))
      rw [Real.dist_eq, abs_lt] at h1 h2
      rcases htS0.2 with hf0 | hg0
      · rw [hf0] at h1; linarith
      · rw [hg0] at h2; linarith
    -- Now `U(t) = exp (-T_X * t)` and `V(t) = exp (-T_Y * t)` for all `t ≥ 0`!
    have hconst_on2 : ∀ (F : ℝ → ℝ) (b : ℝ), 0 ≤ b → ContinuousOn F (Icc 0 b) →
        (∀ s ∈ Ioo 0 b, HasDerivAt F 0 s) → ∀ t ∈ Icc 0 b, F t = F 0 := by
      intro F b hb hF_cont hF_deriv t ht
      have hmono : MonotoneOn F (Icc 0 b) := monotoneOn_of_deriv_nonneg (convex_Icc 0 b) hF_cont
        (fun s hs => by rw [interior_Icc] at hs; exact (hF_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [interior_Icc] at hs; rw [(hF_deriv s hs).deriv])
      have hanti : AntitoneOn F (Icc 0 b) := antitoneOn_of_deriv_nonpos (convex_Icc 0 b) hF_cont
        (fun s hs => by rw [interior_Icc] at hs; exact (hF_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [interior_Icc] at hs; rw [(hF_deriv s hs).deriv])
      exact le_antisymm (hanti ⟨le_rfl, hb⟩ ht ht.1) (hmono ⟨le_rfl, hb⟩ ht ht.1)
    have hU_exp : ∀ t : ℝ, 0 ≤ t → symSurv f t = Real.exp (-collisionFunc f * t) := fun t ht => by
      have h1 := hconst_on2 (fun u => Real.exp (collisionFunc f * u) * symSurv f u) (t + 1) (by linarith)
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hcontU).continuousOn)
        (fun s hs => by
          have hVs := (hall_pos s hs.1.le).2
          have hz := (mul_eq_zero.mp (hzero_f s hs.1)).resolve_right hVs.ne'
          have hd := ((hasDerivAt_id s).const_mul (collisionFunc f) |>.exp).mul (symSurv_hasDerivAt hf s)
          refine hd.congr_deriv ?_
          simp only [id_eq, mul_one]
          rw [show 2 * pdf1 (diffDensity f) s = collisionFunc f * symSurv f s by linarith]; ring) t ⟨ht, by linarith⟩
      rw [mul_zero, Real.exp_zero, symSurv_zero, mul_one] at h1
      calc symSurv f t = Real.exp (-collisionFunc f * t) * (Real.exp (collisionFunc f * t) * symSurv f t) := by
            rw [← mul_assoc, ← Real.exp_add, show -collisionFunc f * t + collisionFunc f * t = 0 by ring, Real.exp_zero, one_mul]
        _ = Real.exp (-collisionFunc f * t) := by rw [h1, mul_one]
    have hV_exp : ∀ t : ℝ, 0 ≤ t → symSurv g t = Real.exp (-collisionFunc g * t) := fun t ht => by
      have h1 := hconst_on2 (fun u => Real.exp (collisionFunc g * u) * symSurv g u) (t + 1) (by linarith)
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hcontV).continuousOn)
        (fun s hs => by
          have hUs := (hall_pos s hs.1.le).1
          have hz := (mul_eq_zero.mp (hzero_g s hs.1)).resolve_left hUs.ne'
          have hd := ((hasDerivAt_id s).const_mul (collisionFunc g) |>.exp).mul (symSurv_hasDerivAt hg s)
          refine hd.congr_deriv ?_
          simp only [id_eq, mul_one]
          rw [show 2 * pdf1 (diffDensity g) s = collisionFunc g * symSurv g s by linarith]; ring) t ⟨ht, by linarith⟩
      rw [mul_zero, Real.exp_zero, symSurv_zero, mul_one] at h1
      calc symSurv g t = Real.exp (-collisionFunc g * t) * (Real.exp (collisionFunc g * t) * symSurv g t) := by
            rw [← mul_assoc, ← Real.exp_add, show -collisionFunc g * t + collisionFunc g * t = 0 by ring, Real.exp_zero, one_mul]
        _ = Real.exp (-collisionFunc g * t) := by rw [h1, mul_one]
    -- Hence `G_X = 1 / T_X ≥ s_X ≥ G_X` and `G_Y = 1 / T_Y ≥ s_Y ≥ G_Y` ⇒ equality in Theorem 2!
    have hGx_eq : giniMean f = 1 / collisionFunc f := by
      rw [← (integral_symSurv_eq_giniMean hf).2,
        setIntegral_congr_fun measurableSet_Ioi fun t ht => hU_exp t (Set.mem_Ioi.mp ht).le,
        integral_exp_mul_Ioi (neg_lt_zero.mpr hTf_pos) 0]
      simp [div_eq_inv_mul]
    have hGy_eq : giniMean g = 1 / collisionFunc g := by
      rw [← (integral_symSurv_eq_giniMean hg).2,
        setIntegral_congr_fun measurableSet_Ioi fun t ht => hV_exp t (Set.mem_Ioi.mp ht).le,
        integral_exp_mul_Ioi (neg_lt_zero.mpr hTg_pos) 0]
      simp [div_eq_inv_mul]
    have hsT_f := entropyScale_mul_collisionFunc_le_one hf
    have hsT_g := entropyScale_mul_collisionFunc_le_one hg
    obtain ⟨_, hGf_le, hGf_iff⟩ := gini_entropy_inequality hf
    obtain ⟨_, hGg_le, hGg_iff⟩ := gini_entropy_inequality hg
    have hsf_le_G : entropyScale f ≤ giniMean f := by
      rw [hGx_eq, le_div_iff₀ hTf_pos]; exact hsT_f
    have hsg_le_G : entropyScale g ≤ giniMean g := by
      rw [hGy_eq, le_div_iff₀ hTg_pos]; exact hsT_g
    have hGf_le_s : giniMean f ≤ entropyScale f := by
      have : 1 - max (1 - entropyScale f * collisionFunc f) 0 ^ 2 / 9 ≤ 1 := by nlinarith [sq_nonneg (max (1 - entropyScale f * collisionFunc f) 0)]
      nlinarith [entropyScale_pos f]
    have hGg_le_s : giniMean g ≤ entropyScale g := by
      have : 1 - max (1 - entropyScale g * collisionFunc g) 0 ^ 2 / 9 ≤ 1 := by nlinarith [sq_nonneg (max (1 - entropyScale g * collisionFunc g) 0)]
      nlinarith [entropyScale_pos g]
    exact ⟨hGf_iff.mp (le_antisymm hGf_le_s hsf_le_G), hGg_iff.mp (le_antisymm hGg_le_s hsg_le_G)⟩
  · -- Converse `⇐`: both `f` and `g` are one-sided exponentials of scales `a₁, a₂ ≠ 0`:
    have habs1 : 0 < |a₁| := abs_pos.mpr ha₁
    have habs2 : 0 < |a₂| := abs_pos.mpr ha₂
    -- `symSurv f t = exp(-t / |a₁|)` and `symSurv g t = exp(-t / |a₂|)` for `t ≥ 0`:
    -- By differentiating at `t ≥ 0`, `2 * pdf1 (diffDensity f) t = |a₁|⁻¹ * exp(-t / |a₁|)`:
    have hderiv_f : ∀ t : ℝ, 0 < t → 2 * pdf1 (diffDensity f) t = |a₁|⁻¹ * Real.exp (-t / |a₁|) := fun t ht => by
      have h1 := symSurv_hasDerivAt hf t
      have h2 : HasDerivAt (fun s => Real.exp (-s / |a₁|)) (-(|a₁|⁻¹ * Real.exp (-t / |a₁|))) t := by
        have hd := ((hasDerivAt_id t).neg.div_const |a₁|).exp
        refine hd.congr_deriv ?_; simp only [Pi.neg_apply, id_eq]; ring
      have hev : (fun s => Real.exp (-s / |a₁|)) =ᶠ[𝓝 t] symSurv f := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact (symSurv_oneSidedExp ha₁ hf_exp s (show 0 < s from hs).le).symm
      have h3 := (h1.congr_of_eventuallyEq hev).unique h2
      linarith
    have hderiv_g : ∀ t : ℝ, 0 < t → 2 * pdf1 (diffDensity g) t = |a₂|⁻¹ * Real.exp (-t / |a₂|) := fun t ht => by
      have h1 := symSurv_hasDerivAt hg t
      have h2 : HasDerivAt (fun s => Real.exp (-s / |a₂|)) (-(|a₂|⁻¹ * Real.exp (-t / |a₂|))) t := by
        have hd := ((hasDerivAt_id t).neg.div_const |a₂|).exp
        refine hd.congr_deriv ?_; simp only [Pi.neg_apply, id_eq]; ring
      have hev : (fun s => Real.exp (-s / |a₂|)) =ᶠ[𝓝 t] symSurv g := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact (symSurv_oneSidedExp ha₂ hg_exp s (show 0 < s from hs).le).symm
      have h3 := (h1.congr_of_eventuallyEq hev).unique h2
      linarith
    have hTf_eq : collisionFunc f = |a₁|⁻¹ := by
      have hcont : Continuous (fun t => 2 * pdf1 (diffDensity f) t) :=
        continuous_const.mul (continuous_pdf1_diffDensity hf)
      have hlim1 : Tendsto (fun t => 2 * pdf1 (diffDensity f) t) (𝓝[>] 0) (𝓝 (collisionFunc f)) := by
        rw [← two_mul_pdf1_diffDensity_zero]; exact (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have hlim2 : Tendsto (fun t => |a₁|⁻¹ * Real.exp (-t / |a₁|)) (𝓝[>] 0) (𝓝 |a₁|⁻¹) := by
        have hc : Continuous (fun t => |a₁|⁻¹ * Real.exp (-t / |a₁|)) :=
          continuous_const.mul (Real.continuous_exp.comp (continuous_neg.div_const |a₁|))
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have hcongr : Tendsto (fun t => 2 * pdf1 (diffDensity f) t) (𝓝[>] 0) (𝓝 |a₁|⁻¹) :=
        hlim2.congr' (eventually_nhdsWithin_of_forall fun t ht => (hderiv_f t ht).symm)
      exact tendsto_nhds_unique hlim1 hcongr
    have hTg_eq : collisionFunc g = |a₂|⁻¹ := by
      have hcont : Continuous (fun t => 2 * pdf1 (diffDensity g) t) :=
        continuous_const.mul (continuous_pdf1_diffDensity hg)
      have hlim1 : Tendsto (fun t => 2 * pdf1 (diffDensity g) t) (𝓝[>] 0) (𝓝 (collisionFunc g)) := by
        rw [← two_mul_pdf1_diffDensity_zero]; exact (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have hlim2 : Tendsto (fun t => |a₂|⁻¹ * Real.exp (-t / |a₂|)) (𝓝[>] 0) (𝓝 |a₂|⁻¹) := by
        have hc : Continuous (fun t => |a₂|⁻¹ * Real.exp (-t / |a₂|)) :=
          continuous_const.mul (Real.continuous_exp.comp (continuous_neg.div_const |a₂|))
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      have hcongr : Tendsto (fun t => 2 * pdf1 (diffDensity g) t) (𝓝[>] 0) (𝓝 |a₂|⁻¹) :=
        hlim2.congr' (eventually_nhdsWithin_of_forall fun t ht => (hderiv_g t ht).symm)
      exact tendsto_nhds_unique hlim1 hcongr
    have hTS_eq : collisionFunc (Bridge.convDensity f g) = (|a₁| + |a₂|)⁻¹ := by
      rw [(sum_survival_identities hf hg).2,
        setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [hderiv_f t ht, hderiv_g t ht]]
      have heq : ∫ t in Ioi (0 : ℝ), |a₁|⁻¹ * Real.exp (-t / |a₁|) * (|a₂|⁻¹ * Real.exp (-t / |a₂|)) =
          (|a₁|⁻¹ * |a₂|⁻¹) * ∫ t in Ioi (0 : ℝ), Real.exp (-(|a₁|⁻¹ + |a₂|⁻¹) * t) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        rw [show |a₁|⁻¹ * Real.exp (-t / |a₁|) * (|a₂|⁻¹ * Real.exp (-t / |a₂|)) =
          |a₁|⁻¹ * |a₂|⁻¹ * (Real.exp (-t / |a₁|) * Real.exp (-t / |a₂|)) by ring, ← Real.exp_add]
        congr 2; field_simp [habs1.ne', habs2.ne']; ring
      have hrate : -(|a₁|⁻¹ + |a₂|⁻¹) < 0 := neg_lt_zero.mpr (add_pos (inv_pos.mpr habs1) (inv_pos.mpr habs2))
      rw [heq, integral_exp_mul_Ioi hrate 0, mul_zero, Real.exp_zero]
      field_simp [habs1.ne', habs2.ne', (add_pos habs1 habs2).ne']; ring
    rw [hTS_eq, hTf_eq, hTg_eq]; simp only [one_div, inv_inv]

end InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant
