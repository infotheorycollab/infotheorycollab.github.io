import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.ConvCont
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Lemma 2: Euler–Lagrange Equations and Compact Support

Formalizes Lemma 2 (`lem:EL`) of the paper:
- **Part (a)**: For a minimizing pair `(f, g)` of even densities with finite `L²` norm,
  with `U = ‖f‖₂²`, `V = ‖g‖₂²`, `M = ‖f * g‖₂²`, `ω = V² / (U² + V²)`,
  `f = (U / ω) * (f * g * g / M - (1 - ω))_+` a.e. and
  `g = (V / (1 - ω)) * (g * f * f / M - ω)_+` a.e.
- **Part (b)**: For an even density `u` with `‖u‖₂ = 1` maximizing `J(q) / ‖q‖₂²` (with `j = J(u)`),
  `T_u ≤ (j / 2) (1 + u)` a.e. with equality a.e. on `{u > 0}`, equivalently
  `u = (2 T_u / j - 1)_+` a.e.
- **Regularity**: In both cases the right-hand sides are continuous and compactly supported.
-/

namespace InfoTheory.PaperProofs.RenyiEpiOrderTwoLine

open MeasureTheory Set Filter

noncomputable section

/-- Indicator of a finite-measure measurable set is in `L²(ℝ)`. -/
lemma hasFiniteL2_indicator_one {E : Set ℝ} (hE : MeasurableSet E) (hEfin : volume E < ⊤) :
    HasFiniteL2 (E.indicator (fun _ : ℝ => (1 : ℝ))) := by
  have hint : Integrable (E.indicator (fun _ : ℝ => (1 : ℝ))) volume :=
    (integrableOn_const (hs := hEfin.ne)).integrable_indicator hE
  rw [HasFiniteL2, memLp_two_iff_integrable_sq hint.aestronglyMeasurable]
  have hsq : (fun x => (E.indicator (fun _ : ℝ => (1 : ℝ)) x) ^ 2) =
      E.indicator (fun _ : ℝ => (1 : ℝ)) := by
    ext x; by_cases hx : x ∈ E <;> simp [hx]
  rw [hsq]
  exact hint

/-- Convolution of two densities is a density. -/
lemma isDensity_conv {f g : ℝ → ℝ} (hf : IsDensity f) (hg : IsDensity g) :
    IsDensity (conv f g) := by
  have hint : Integrable (conv f g) volume := integrable_conv_of_integrable hf.2.2.1 hg.2.2.1
  refine ⟨hint.aestronglyMeasurable,
          fun x => integral_nonneg (fun y => mul_nonneg (hf.2.1 y) (hg.2.1 (x - y))),
          hint, ?_⟩
  -- Fubini: `∫ x, ∫ y, f y * g (x - y) = (∫ y, f y) * (∫ u, g u) = 1`
  have hprod : Integrable (fun p : ℝ × ℝ => f p.1 * g p.2) (volume.prod volume) :=
    hf.2.2.1.mul_prod hg.2.2.1
  have hcomp : Integrable (fun p : ℝ × ℝ => f p.1 * g (p.2 - p.1)) (volume.prod volume) := by
    let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
      { toFun := fun p => (p.1, p.2 - p.1)
        invFun := fun p => (p.1, p.2 + p.1)
        left_inv := fun p => by simp
        right_inv := fun p => by simp
        measurable_toFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)
        measurable_invFun := measurable_fst.prodMk (measurable_snd.add measurable_fst) }
    have hmp : MeasurePreserving e (volume.prod volume) (volume.prod volume) := by
      -- Product of identity on first coordinate and translation on second
      refine ⟨e.measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply e.measurable hs, Measure.prod_apply hs,
          Measure.prod_apply (e.measurable hs)]
      refine lintegral_congr (fun x => ?_)
      have hpre : Prod.mk x ⁻¹' (e ⁻¹' s) = (fun y => y - x) ⁻¹' (Prod.mk x ⁻¹' s) := by
        ext y; simp [e]
      rw [hpre]
      exact (measurePreserving_sub_right volume x).measure_preimage
        (hs.preimage measurable_prodMk_left).nullMeasurableSet
    exact hmp.integrable_comp_emb e.measurableEmbedding |>.mpr hprod
  have hcomp_swap : Integrable (fun p : ℝ × ℝ => f p.2 * g (p.1 - p.2)) (volume.prod volume) :=
    (Measure.measurePreserving_swap (μ := volume) (ν := volume)).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding |>.mpr hcomp
  calc ∫ x, conv f g x
      = ∫ x, ∫ y, f y * g (x - y) := rfl
    _ = ∫ y, ∫ x, f y * g (x - y) := integral_integral_swap hcomp_swap
    _ = ∫ y, f y * ∫ x, g (x - y) := by
        congr 1; ext y; exact integral_const_mul (f y) (fun x => g (x - y))
    _ = ∫ y, f y * ∫ u, g u := by
        congr 1; ext y; rw [integral_sub_right_eq_self g y]
    _ = (∫ y, f y) * (∫ u, g u) := integral_mul_const _ _
    _ = 1 := by rw [hf.2.2.2, hg.2.2.2, mul_one]

/-- Convolution of two densities (with `g ∈ L²`) has strictly positive `L²` norm squared. -/
lemma l2Sq_conv_pos_of_isDensity {f g : ℝ → ℝ}
    (hf : IsDensity f) (hg : IsDensity g) (hg2 : HasFiniteL2 g) :
    0 < l2Sq (conv f g) :=
  l2Sq_pos_of_isDensity (isDensity_conv hf hg) (hasFiniteL2_conv hf.2.2.1 hg2)

/-- Right-hand derivative of a function maximized at `0` on `[0, t₀]` is `≤ 0`. -/
lemma deriv_nonpos_of_local_max_right {F : ℝ → ℝ} {d t₀ : ℝ}
    (ht₀ : 0 < t₀) (hd : HasDerivAt F d 0)
    (hmax : ∀ t ∈ Icc (0 : ℝ) t₀, F t ≤ F 0) :
    d ≤ 0 := by
  have htend := hd.tendsto_slope_zero_right
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), t⁻¹ • (F (0 + t) - F 0) ≤ 0 := by
    have hmem : Ioo (0 : ℝ) t₀ ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
      Ioo_mem_nhdsGT ht₀
    filter_upwards [hmem] with t ht
    rw [zero_add, smul_eq_mul]
    have hle : F t - F 0 ≤ 0 := sub_nonpos.mpr (hmax t ⟨ht.1.le, ht.2.le⟩)
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) hle
  exact le_of_tendsto htend hev

/-- If `h` is measurable, locally integrable on bounded sets, and `∫ x in E, h x ≤ 0`
for every bounded measurable set `E`, then `h ≤ 0` a.e. -/
lemma ae_nonpos_of_setIntegral_nonpos {h : ℝ → ℝ}
    (hm : AEStronglyMeasurable h volume)
    (hloc : ∀ N : ℕ, IntegrableOn h (Icc (-(N : ℝ)) (N : ℝ)) volume)
    (hneg : ∀ E : Set ℝ, MeasurableSet E → Bornology.IsBounded E → ∫ x in E, h x ≤ 0) :
    ∀ᵐ x ∂volume, h x ≤ 0 := by
  -- Show `volume {x | 0 < h x} = 0` using a countable cover by `E_{N, k} = {1/(k+1) ≤ h x} ∩ [-N, N]`
  rw [ae_iff]
  have hsub : {x : ℝ | ¬ h x ≤ 0} ⊆ ⋃ N : ℕ, ⋃ k : ℕ,
      ({x : ℝ | (1 : ℝ) / ((k : ℝ) + 1) ≤ h x} ∩ Icc (-(N : ℝ)) (N : ℝ)) := by
    intro x hx
    simp only [Set.mem_setOf_eq, not_le] at hx
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hx
    refine Set.mem_iUnion.mpr ⟨N, Set.mem_iUnion.mpr ⟨k, ?_, ?_⟩⟩
    · exact hk.le
    · exact abs_le.mp hN
  refine measure_mono_null hsub (measure_iUnion_null fun N => measure_iUnion_null fun k => ?_)
  -- Replace `h` by a measurable representative `h'` so the level set is measurable
  let h' := hm.mk h
  have h'_meas : Measurable h' := hm.stronglyMeasurable_mk.measurable
  have h_eq : h =ᵐ[volume] h' := hm.ae_eq_mk
  let E := {x : ℝ | (1 : ℝ) / ((k : ℝ) + 1) ≤ h' x} ∩ Icc (-(N : ℝ)) (N : ℝ)
  have hE_meas : MeasurableSet E :=
    (measurableSet_le measurable_const h'_meas).inter measurableSet_Icc
  have hE_bdd : Bornology.IsBounded E :=
    Metric.isBounded_Icc (-(N : ℝ)) (N : ℝ) |>.subset Set.inter_subset_right
  have hE_fin : volume E < ⊤ := hE_bdd.measure_lt_top
  have hdiff_null : volume (({x : ℝ | (1 : ℝ) / ((k : ℝ) + 1) ≤ h x} ∩ Icc (-(N : ℝ)) (N : ℝ)) \ E) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.mp h_eq)
    intro heq
    exact hx.2 ⟨by simpa [heq] using hx.1.1, hx.1.2⟩
  suffices hE0 : volume E = 0 by
    have hle : volume ({x : ℝ | (1 : ℝ) / ((k : ℝ) + 1) ≤ h x} ∩ Icc (-(N : ℝ)) (N : ℝ)) ≤
        volume E + volume (({x : ℝ | (1 : ℝ) / ((k : ℝ) + 1) ≤ h x} ∩ Icc (-(N : ℝ)) (N : ℝ)) \ E) := by
      calc volume ({x : ℝ | (1 : ℝ) / ((k : ℝ) + 1) ≤ h x} ∩ Icc (-(N : ℝ)) (N : ℝ))
          ≤ volume (E ∪ (({x : ℝ | (1 : ℝ) / ((k : ℝ) + 1) ≤ h x} ∩ Icc (-(N : ℝ)) (N : ℝ)) \ E)) :=
            measure_mono (fun x hx => by by_cases h : x ∈ E; exact Or.inl h; exact Or.inr ⟨hx, h⟩)
        _ ≤ volume E + volume _ := measure_union_le _ _
    rw [hE0, hdiff_null, add_zero] at hle
    exact le_antisymm hle zero_le'
  have hint_E : IntegrableOn h E volume := (hloc N).mono_set Set.inter_subset_right
  have hle0 : ∫ x in E, h x ≤ 0 := hneg E hE_meas hE_bdd
  have hge : (1 : ℝ) / ((k : ℝ) + 1) * (volume E).toReal ≤ ∫ x in E, h x := by
    have hcongr : ∫ x in E, h x = ∫ x in E, h' x :=
      setIntegral_congr_ae hE_meas (h_eq.mono fun x hx _ => hx)
    rw [hcongr]
    have hint_E' : IntegrableOn h' E volume := hint_E.congr_fun_ae (ae_restrict_of_ae h_eq)
    have hconst : ∫ _x in E, ((1 : ℝ) / ((k : ℝ) + 1)) = (1 : ℝ) / ((k : ℝ) + 1) * (volume E).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (hs := hE_fin.ne)) hint_E' hE_meas (fun x hx => hx.1)
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hvol0 : (volume E).toReal ≤ 0 := by nlinarith
  have hvol_eq0 : (volume E).toReal = 0 := le_antisymm hvol0 ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff (volume E)).mp hvol_eq0).resolve_right hE_fin.ne

/-- First variation identity for `Phi` on an even minimizing pair `(f, g)`:
for any `φ ∈ L¹ ∩ L²` with `∀ t ∈ [0, t₀], (∀ x, 0 ≤ f x + t * φ x) ∧ 0 < 1 + t * ∫ φ`,
`∫ x, (conv (conv f g) g x / M - (1 - ω) - ω * f x / U) * φ x ≤ 0`. -/
lemma el_first_variation_pair {f g φ : ℝ → ℝ}
    (hf : IsDensity f) (hf2 : HasFiniteL2 f)
    (hg : IsDensity g) (hg2 : HasFiniteL2 g) (hge : IsEvenFn g)
    (hmin : ∀ f' g', IsDensity f' → HasFiniteL2 f' → IsDensity g' → HasFiniteL2 g' →
      Phi f g ≤ Phi f' g')
    (hφ1 : Integrable φ volume) (hφ2 : HasFiniteL2 φ)
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hpos_f : ∀ t ∈ Icc (0 : ℝ) t₀, ∀ x, 0 ≤ f x + t * φ x)
    (hpos_den : ∀ t ∈ Icc (0 : ℝ) t₀, 0 < 1 + t * ∫ x, φ x) :
    let U := l2Sq f
    let V := l2Sq g
    let M := l2Sq (conv f g)
    let ω := V ^ 2 / (U ^ 2 + V ^ 2)
    ∫ x, (conv (conv f g) g x / M - (1 - ω) - ω * f x / U) * φ x ≤ 0 := by
  intro U V M ω
  have hU : 0 < U := l2Sq_pos_of_isDensity hf hf2
  have hV : 0 < V := l2Sq_pos_of_isDensity hg hg2
  have hM : 0 < M := l2Sq_conv_pos_of_isDensity hf hg hg2
  have hUV : 0 < U ^ 2 + V ^ 2 := by positivity
  set c := ∫ x, φ x
  set A := l2Inner (conv (conv f g) g) φ
  set B := l2Sq (conv φ g)
  set D := l2Inner f φ
  set E := l2Sq φ
  have hfg2 : HasFiniteL2 (conv f g) := hasFiniteL2_conv hf.2.2.1 hg2
  have hφg2 : HasFiniteL2 (conv φ g) := hasFiniteL2_conv hφ1 hg2
  have hinner_conv : l2Inner (conv f g) (conv φ g) = A := by
    have hcomm : conv φ g = conv g φ := conv_comm φ g
    rw [hcomm]
    exact (l2Inner_conv_right_even (isDensity_conv hf hg).2.2.1 hg.2.2.1 hφ1 hfg2 hg2 hφ2 hge).symm
  -- Define `F(t) = M(t)² * ((U(t)²)⁻¹ + (V²)⁻¹)`
  let mFun : ℝ → ℝ := fun t => (M + 2 * t * A + t ^ 2 * B) / (1 + t * c) ^ 2
  let uFun : ℝ → ℝ := fun t => (U + 2 * t * D + t ^ 2 * E) / (1 + t * c) ^ 2
  let F : ℝ → ℝ := fun t => (mFun t) ^ 2 * (((uFun t) ^ 2)⁻¹ + (V ^ 2)⁻¹)
  -- Show `F t ≤ F 0` for all `t ∈ [0, t₀]`
  have hF_max : ∀ t ∈ Icc (0 : ℝ) t₀, F t ≤ F 0 := by
    intro t ht
    have hden : 0 < 1 + t * c := hpos_den t ht
    let ft : ℝ → ℝ := fun x => (f x + t * φ x) / (1 + t * c)
    have hft_int : Integrable ft volume :=
      (hf.2.2.1.add (hφ1.const_mul t)).div_const (1 + t * c)
    have hft_dens : IsDensity ft := by
      refine ⟨hft_int.aestronglyMeasurable,
              fun x => div_nonneg (hpos_f t ht x) hden.le,
              hft_int, ?_⟩
      change (∫ x, (f x + t * φ x) / (1 + t * c)) = 1
      rw [integral_div, integral_add hf.2.2.1 (hφ1.const_mul t), integral_const_mul, hf.2.2.2]
      exact div_self hden.ne'
    have hft_l2 : HasFiniteL2 ft := by
      have h1 : HasFiniteL2 (fun x => f x + t * φ x) :=
        hasFiniteL2_fun_add hf2 (hasFiniteL2_fun_const_mul t hφ2)
      have heq : ft = fun x => (1 + t * c)⁻¹ * (f x + t * φ x) := by
        ext x; dsimp [ft]; ring
      rw [heq]
      exact hasFiniteL2_fun_const_mul _ h1
    have hUt : l2Sq ft = uFun t := by
      have h1 : l2Sq (fun x => f x + t * φ x) = U + 2 * t * D + t ^ 2 * E := by
        rw [l2Sq_add hf2 (hasFiniteL2_fun_const_mul t hφ2)]
        have hinner : l2Inner f (fun x => t * φ x) = t * D := by
          dsimp only [D]; unfold l2Inner
          rw [← integral_const_mul]; congr 1; ext x; ring
        have hsq : l2Sq (fun x => t * φ x) = t ^ 2 * E := by
          dsimp only [E]; unfold l2Sq
          rw [← integral_const_mul]; congr 1; ext x; ring
        rw [hinner, hsq]; ring
      unfold l2Sq uFun
      have heq : (fun x => ft x ^ 2) = fun x => ((1 + t * c) ^ 2)⁻¹ * (f x + t * φ x) ^ 2 := by
        ext x; dsimp [ft]; rw [div_pow, div_eq_inv_mul]
      rw [heq, integral_const_mul]
      change ((1 + t * c) ^ 2)⁻¹ * l2Sq (fun x => f x + t * φ x) = _
      rw [h1, inv_mul_eq_div]
    have hMt : l2Sq (conv ft g) = mFun t := by
      have hconv_eq : conv ft g = fun x => (1 + t * c)⁻¹ * (conv f g x + t * conv φ g x) := by
        ext x; unfold conv
        have hi1 : Integrable (fun y => f y * g (x - y)) volume :=
          integrable_fun_mul hf2 (hasFiniteL2_comp_sub_left hg2 x)
        have hi2 : Integrable (fun y => φ y * g (x - y)) volume :=
          integrable_fun_mul hφ2 (hasFiniteL2_comp_sub_left hg2 x)
        have heq : (fun y => ft y * g (x - y)) =
            fun y => (1 + t * c)⁻¹ * (f y * g (x - y) + t * (φ y * g (x - y))) := by
          ext y; dsimp [ft]; ring
        rw [heq, integral_const_mul, integral_add hi1 (hi2.const_mul t), integral_const_mul]
      have h1 : l2Sq (fun x => conv f g x + t * conv φ g x) = M + 2 * t * A + t ^ 2 * B := by
        rw [l2Sq_add hfg2 (hasFiniteL2_fun_const_mul t hφg2)]
        have hinner : l2Inner (conv f g) (fun x => t * conv φ g x) = t * A := by
          rw [← hinner_conv]; unfold l2Inner
          rw [← integral_const_mul]; congr 1; ext x; ring
        have hsq : l2Sq (fun x => t * conv φ g x) = t ^ 2 * B := by
          dsimp only [B]; unfold l2Sq
          rw [← integral_const_mul]; congr 1; ext x; ring
        rw [hinner, hsq]; ring
      unfold l2Sq mFun
      rw [hconv_eq]
      have heq : (fun x => ((1 + t * c)⁻¹ * (conv f g x + t * conv φ g x)) ^ 2) =
          fun x => ((1 + t * c) ^ 2)⁻¹ * (conv f g x + t * conv φ g x) ^ 2 := by
        ext x; rw [mul_pow, inv_pow]
      rw [heq, integral_const_mul]
      change ((1 + t * c) ^ 2)⁻¹ * l2Sq (fun x => conv f g x + t * conv φ g x) = _
      rw [h1, inv_mul_eq_div]
    have hphi := hmin ft g hft_dens hft_l2 hg hg2
    have hUt_pos : 0 < uFun t := hUt ▸ l2Sq_pos_of_isDensity hft_dens hft_l2
    have hMt_pos : 0 < mFun t := hMt ▸ l2Sq_conv_pos_of_isDensity hft_dens hg hg2
    have hF0_eq : F 0 = M ^ 2 * ((U ^ 2)⁻¹ + (V ^ 2)⁻¹) := by
      simp [F, mFun, uFun]
    have hF0_pos : 0 < F 0 := by rw [hF0_eq]; positivity
    have hFt_pos : 0 < F t := by dsimp [F]; positivity
    have hPhi0 : Phi f g = (F 0)⁻¹ := by
      unfold Phi; rw [hF0_eq, one_div]; congr 1
      change M ^ 2 * ((U⁻¹) ^ 2 + (V⁻¹) ^ 2) = M ^ 2 * ((U ^ 2)⁻¹ + (V ^ 2)⁻¹)
      rw [inv_pow, inv_pow]
    have hPhit : Phi ft g = (F t)⁻¹ := by
      unfold Phi; rw [hMt, hUt, one_div]; dsimp [F]; congr 1
      rw [inv_pow, inv_pow]
    rw [hPhi0, hPhit] at hphi
    exact (inv_le_inv₀ hF0_pos hFt_pos).mp hphi
  -- Compute derivative of `F` at `0`
  have hdm : HasDerivAt mFun (2 * A - 2 * c * M) 0 := by
    have hnum : HasDerivAt (fun t : ℝ => M + 2 * t * A + t ^ 2 * B) (2 * A) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => M + 2 * t * A) (0 + 2 * 1 * A) 0 :=
        (hasDerivAt_const 0 M).add (((hasDerivAt_id 0).const_mul 2).mul_const A)
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * B) ((2 * (0 : ℝ) ^ (2 - 1)) * B) 0 :=
        (hasDerivAt_pow 2 (0 : ℝ)).mul_const B
      convert h1.add h2 using 1; ring
    have hden : HasDerivAt (fun t : ℝ => (1 + t * c) ^ 2) (2 * c) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + t * c) (0 + 1 * c) 0 :=
        (hasDerivAt_const 0 (1 : ℝ)).add ((hasDerivAt_id 0).mul_const c)
      convert h1.pow 2 using 1; ring
    have hdiv := hnum.div hden (by norm_num : (1 + (0 : ℝ) * c) ^ 2 ≠ 0)
    convert hdiv using 1; ring
  have hdu : HasDerivAt uFun (2 * D - 2 * c * U) 0 := by
    have hnum : HasDerivAt (fun t : ℝ => U + 2 * t * D + t ^ 2 * E) (2 * D) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => U + 2 * t * D) (0 + 2 * 1 * D) 0 :=
        (hasDerivAt_const 0 U).add (((hasDerivAt_id 0).const_mul 2).mul_const D)
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * E) ((2 * (0 : ℝ) ^ (2 - 1)) * E) 0 :=
        (hasDerivAt_pow 2 (0 : ℝ)).mul_const E
      convert h1.add h2 using 1; ring
    have hden : HasDerivAt (fun t : ℝ => (1 + t * c) ^ 2) (2 * c) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + t * c) (0 + 1 * c) 0 :=
        (hasDerivAt_const 0 (1 : ℝ)).add ((hasDerivAt_id 0).mul_const c)
      convert h1.pow 2 using 1; ring
    have hdiv := hnum.div hden (by norm_num : (1 + (0 : ℝ) * c) ^ 2 ≠ 0)
    convert hdiv using 1; ring
  have hm0 : mFun 0 = M := by simp [mFun]
  have hu0 : uFun 0 = U := by simp [uFun]
  have hd_m2 : HasDerivAt (fun t => (mFun t) ^ 2) (2 * M * (2 * A - 2 * c * M)) 0 := by
    convert hdm.pow 2 using 1; rw [hm0]; ring
  have hd_u_inv2 : HasDerivAt (fun t => ((uFun t) ^ 2)⁻¹ + (V ^ 2)⁻¹)
      (-2 * (U ^ 3)⁻¹ * (2 * D - 2 * c * U)) 0 := by
    have hp : HasDerivAt (fun t => (uFun t) ^ 2) (2 * U * (2 * D - 2 * c * U)) 0 := by
      convert hdu.pow 2 using 1; rw [hu0]; ring
    have hi := hp.inv (by rw [hu0]; positivity)
    have h1 : HasDerivAt (fun t => ((uFun t) ^ 2)⁻¹)
        (-2 * (U ^ 3)⁻¹ * (2 * D - 2 * c * U)) 0 := by
      convert hi using 1
      rw [hu0]; field_simp [hU.ne']
    exact h1.add_const (V ^ 2)⁻¹
  have hdF : HasDerivAt F
      ((2 * M * (2 * A - 2 * c * M)) * ((U ^ 2)⁻¹ + (V ^ 2)⁻¹) +
       M ^ 2 * (-2 * (U ^ 3)⁻¹ * (2 * D - 2 * c * U))) 0 := by
    have h := hd_m2.mul hd_u_inv2
    convert h using 1
    rw [hm0, hu0]
  have hd_le := deriv_nonpos_of_local_max_right ht₀ hdF hF_max
  -- Factor out `4 * M^2 * ((U^2)⁻¹ + (V^2)⁻¹) > 0`
  have hfactor : (2 * M * (2 * A - 2 * c * M)) * ((U ^ 2)⁻¹ + (V ^ 2)⁻¹) +
      M ^ 2 * (-2 * (U ^ 3)⁻¹ * (2 * D - 2 * c * U)) =
      4 * M ^ 2 * ((U ^ 2)⁻¹ + (V ^ 2)⁻¹) * (A / M - (1 - ω) * c - ω * D / U) := by
    dsimp [ω]
    field_simp [hU.ne', hV.ne', hM.ne', hUV.ne']
    ring
  rw [hfactor] at hd_le
  have hfac_pos : 0 < 4 * M ^ 2 * ((U ^ 2)⁻¹ + (V ^ 2)⁻¹) := by positivity
  have hcomb : A / M - (1 - ω) * c - ω * D / U ≤ 0 := by nlinarith
  -- Rewrite `A / M - (1 - ω) * c - ω * D / U` as the integral
  have hconv3_l2 : HasFiniteL2 (conv (conv f g) g) := hasFiniteL2_conv (isDensity_conv hf hg).2.2.1 hg2
  have hi1 : Integrable (fun x => (conv (conv f g) g x / M) * φ x) volume := by
    have : (fun x => (conv (conv f g) g x / M) * φ x) =
        fun x => M⁻¹ * (conv (conv f g) g x * φ x) := by ext x; ring
    rw [this]; exact (integrable_fun_mul hconv3_l2 hφ2).const_mul _
  have hi2 : Integrable (fun x => (1 - ω) * φ x) volume := hφ1.const_mul _
  have hi3 : Integrable (fun x => (ω * f x / U) * φ x) volume := by
    have : (fun x => (ω * f x / U) * φ x) = fun x => (ω / U) * (f x * φ x) := by ext x; ring
    rw [this]; exact (integrable_fun_mul hf2 hφ2).const_mul _
  have hint_eq : ∫ x, (conv (conv f g) g x / M - (1 - ω) - ω * f x / U) * φ x =
      A / M - (1 - ω) * c - ω * D / U := by
    have hsplit : (fun x => (conv (conv f g) g x / M - (1 - ω) - ω * f x / U) * φ x) =
        fun x => (conv (conv f g) g x / M) * φ x - (1 - ω) * φ x - (ω * f x / U) * φ x := by
      ext x; ring
    rw [hsplit, integral_sub (integrable_fun_sub hi1 hi2) hi3, integral_sub hi1 hi2]
    have hA_eq : ∫ x, (conv (conv f g) g x / M) * φ x = A / M := by
      have : (fun x => (conv (conv f g) g x / M) * φ x) =
          fun x => M⁻¹ * (conv (conv f g) g x * φ x) := by ext x; ring
      rw [this, integral_const_mul]; dsimp only [A]; unfold l2Inner; ring
    have hc_eq : ∫ x, (1 - ω) * φ x = (1 - ω) * c := integral_const_mul _ _
    have hD_eq : ∫ x, (ω * f x / U) * φ x = ω * D / U := by
      have : (fun x => (ω * f x / U) * φ x) = fun x => (ω / U) * (f x * φ x) := by ext x; ring
      rw [this, integral_const_mul]; dsimp only [D]; unfold l2Inner; ring
    rw [hA_eq, hc_eq, hD_eq]
  rw [hint_eq]
  exact hcomb

/-- **Lemma 2(a)**: Euler–Lagrange equations for a minimizing pair `(f, g)` of even densities,
plus continuity and compact support of the right-hand sides. -/
theorem lemma2_a_EL {f g : ℝ → ℝ}
    (hf : IsDensity f) (hf2 : HasFiniteL2 f) (hfe : IsEvenFn f)
    (hg : IsDensity g) (hg2 : HasFiniteL2 g) (hge : IsEvenFn g)
    (hmin : ∀ f' g', IsDensity f' → HasFiniteL2 f' → IsDensity g' → HasFiniteL2 g' →
      Phi f g ≤ Phi f' g') :
    let U := l2Sq f
    let V := l2Sq g
    let M := l2Sq (conv f g)
    let ω := V ^ 2 / (U ^ 2 + V ^ 2)
    (∀ᵐ x ∂volume, f x = (U / ω) * max 0 (conv (conv f g) g x / M - (1 - ω))) ∧
    (∀ᵐ x ∂volume, g x = (V / (1 - ω)) * max 0 (conv (conv g f) f x / M - ω)) ∧
    Continuous (fun x => (U / ω) * max 0 (conv (conv f g) g x / M - (1 - ω))) ∧
    HasCompactSupport (fun x => (U / ω) * max 0 (conv (conv f g) g x / M - (1 - ω))) ∧
    Continuous (fun x => (V / (1 - ω)) * max 0 (conv (conv g f) f x / M - ω)) ∧
    HasCompactSupport (fun x => (V / (1 - ω)) * max 0 (conv (conv g f) f x / M - ω)) := by
  -- Helper proving the first equation for any minimizing even pair `(p, q)`
  have half : ∀ {p q : ℝ → ℝ} (hp : IsDensity p) (hp2 : HasFiniteL2 p)
      (hq : IsDensity q) (hq2 : HasFiniteL2 q) (hqe : IsEvenFn q)
      (hmin' : ∀ f' g', IsDensity f' → HasFiniteL2 f' → IsDensity g' → HasFiniteL2 g' →
        Phi p q ≤ Phi f' g'),
      let U := l2Sq p
      let V := l2Sq q
      let M := l2Sq (conv p q)
      let ω := V ^ 2 / (U ^ 2 + V ^ 2)
      (∀ᵐ x ∂volume, p x = (U / ω) * max 0 (conv (conv p q) q x / M - (1 - ω))) ∧
      Continuous (fun x => (U / ω) * max 0 (conv (conv p q) q x / M - (1 - ω))) ∧
      HasCompactSupport (fun x => (U / ω) * max 0 (conv (conv p q) q x / M - (1 - ω))) := by
    intro p q hp hp2 hq hq2 hqe hmin' U V M ω
    have hU : 0 < U := l2Sq_pos_of_isDensity hp hp2
    have hV : 0 < V := l2Sq_pos_of_isDensity hq hq2
    have hM : 0 < M := l2Sq_conv_pos_of_isDensity hp hq hq2
    have hω_pos : 0 < ω := by dsimp [ω]; positivity
    have h1mω_pos : 0 < 1 - ω := by
      dsimp [ω]; rw [sub_pos, div_lt_one (by positivity)]; nlinarith
    have hpq2 : HasFiniteL2 (conv p q) := hasFiniteL2_conv hp.2.2.1 hq2
    have h3cont : Continuous (conv (conv p q) q) := continuous_conv_of_hasFiniteL2 hpq2 hq2
    let h := fun x => conv (conv p q) q x / M - (1 - ω) - ω * p x / U
    have h_meas : AEStronglyMeasurable h volume := by
      have heq : h = fun x => M⁻¹ * conv (conv p q) q x - (1 - ω) - (ω / U) * p x := by
        ext x; dsimp [h]; ring
      rw [heq]
      exact ((h3cont.aestronglyMeasurable.const_mul _).sub aestronglyMeasurable_const).sub
        (hp.1.const_mul _)
    have h_loc : ∀ N : ℕ, IntegrableOn h (Icc (-(N : ℝ)) (N : ℝ)) volume := by
      intro N
      have h1 : IntegrableOn (fun x => conv (conv p q) q x / M) (Icc (-(N : ℝ)) (N : ℝ)) volume :=
        (h3cont.div_const M).integrableOn_Icc
      have h2 : IntegrableOn (fun _ => (1 - ω)) (Icc (-(N : ℝ)) (N : ℝ)) volume :=
        integrableOn_const (by simp)
      have h3 : IntegrableOn (fun x => ω * p x / U) (Icc (-(N : ℝ)) (N : ℝ)) volume :=
        ((hp.2.2.1.const_mul ω).div_const U).integrableOn
      exact (h1.sub h2).sub h3
    -- Inequality `h ≤ 0` a.e. using `φ = E.indicator 1`
    have h_le : ∀ᵐ x ∂volume, h x ≤ 0 := by
      refine ae_nonpos_of_setIntegral_nonpos h_meas h_loc (fun E hE hEbdd => ?_)
      have hEfin : volume E < ⊤ := hEbdd.measure_lt_top
      let φ := E.indicator (fun _ : ℝ => (1 : ℝ))
      have hφ1 : Integrable φ volume := (integrableOn_const (hs := hEfin.ne)).integrable_indicator hE
      have hφ2 : HasFiniteL2 φ := hasFiniteL2_indicator_one hE hEfin
      have hfv := el_first_variation_pair hp hp2 hq hq2 hqe hmin' hφ1 hφ2 zero_lt_one
        (fun t ht x => add_nonneg (hp.2.1 x) (mul_nonneg ht.1 (Set.indicator_nonneg (fun _ _ => zero_le_one) x)))
        (fun t ht => by
          have hint_nn : 0 ≤ ∫ x, φ x :=
            integral_nonneg (fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
          nlinarith [ht.1])
      have heq : ∫ x, h x * φ x = ∫ x in E, h x := by
        have : (fun x => h x * φ x) = E.indicator h := by
          ext x; by_cases hx : x ∈ E <;> simp [φ, hx]
        rw [this, integral_indicator hE]
      rw [← heq]; exact hfv
    -- Reverse inequality `0 ≤ h` a.e. on `{p > 0}` using `φ = -E.indicator 1` on `{p ≥ ε}`
    have h_ge_on_pos : ∀ᵐ x ∂volume, 0 < p x → 0 ≤ h x := by
      have hfor : ∀ k : ℕ, ∀ᵐ x ∂volume, (1 : ℝ) / ((k : ℝ) + 1) ≤ p x → 0 ≤ h x := by
        intro k
        let ε : ℝ := 1 / ((k : ℝ) + 1)
        have hε : 0 < ε := by positivity
        let S := {x : ℝ | ε ≤ p x}
        -- Show `(-h) * S.indicator 1 ≤ 0` a.e.
        have hneg_S : ∀ᵐ x ∂volume, S.indicator (fun y => -h y) x ≤ 0 := by
          have hS_meas : NullMeasurableSet S volume :=
            nullMeasurableSet_le aemeasurable_const hp.1.aemeasurable
          -- Use measurable representative `p'` of `p`
          let p' := hp.1.mk p
          have hp'_meas : Measurable p' := hp.1.stronglyMeasurable_mk.measurable
          have hp_eq : p =ᵐ[volume] p' := hp.1.ae_eq_mk
          let S' := {x : ℝ | ε ≤ p' x}
          have hS'_meas : MeasurableSet S' := measurableSet_le measurable_const hp'_meas
          suffices hS' : ∀ᵐ x ∂volume, S'.indicator (fun y => -h y) x ≤ 0 by
            filter_upwards [hS', hp_eq] with x hx heq
            change S.indicator (fun y => -h y) x ≤ 0
            by_cases hmem : ε ≤ p x
            · have hmem' : x ∈ S' := by dsimp [S']; rwa [← heq]
              have hmemS : x ∈ S := hmem
              simpa [Set.indicator_of_mem hmemS, Set.indicator_of_mem hmem'] using hx
            · have hnotS : x ∉ S := hmem
              simp [Set.indicator_of_notMem hnotS]
          refine ae_nonpos_of_setIntegral_nonpos (h_meas.neg.indicator hS'_meas)
            (fun N => (h_loc N).neg.indicator hS'_meas) (fun E hE hEbdd => ?_)
          obtain ⟨M₀, hM₀_sub, hM₀_meas, hM₀_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hp_eq)
          let E₁ := (E ∩ S') \ M₀
          have hE₁_meas : MeasurableSet E₁ := (hE.inter hS'_meas).diff hM₀_meas
          have hE₁_bdd : Bornology.IsBounded E₁ :=
            hEbdd.subset (Set.sdiff_subset.trans Set.inter_subset_left)
          have hE₁_fin : volume E₁ < ⊤ := hE₁_bdd.measure_lt_top
          let φ := fun x => -(E₁.indicator (fun _ : ℝ => (1 : ℝ)) x)
          have hφ1 : Integrable φ volume :=
            ((integrableOn_const (hs := hE₁_fin.ne)).integrable_indicator hE₁_meas).neg
          have hφ2 : HasFiniteL2 φ := (hasFiniteL2_indicator_one hE₁_meas hE₁_fin).neg
          have hvol_nn : 0 ≤ (volume E₁).toReal := ENNReal.toReal_nonneg
          let t₀ := min ε (1 / (2 * ((volume E₁).toReal + 1)))
          have ht₀ : 0 < t₀ := lt_min hε (by positivity)
          have hfv := el_first_variation_pair hp hp2 hq hq2 hqe hmin' hφ1 hφ2 ht₀
            (fun t ht x => by
              by_cases hx : x ∈ E₁
              · have hp_eq_x : p x = p' x := by
                  by_contra hne; exact hx.2 (hM₀_sub hne)
                have hge_ε : ε ≤ p x := by rw [hp_eq_x]; exact hx.1.2
                have ht_le : t ≤ ε := ht.2.trans (min_le_left _ _)
                simp only [φ, Set.indicator_of_mem hx]
                linarith
              · simp only [φ, Set.indicator_of_notMem hx, neg_zero, mul_zero, add_zero]
                exact hp.2.1 x)
            (fun t ht => by
              have hint_φ : ∫ x, φ x = -(volume E₁).toReal := by
                dsimp [φ]
                rw [integral_neg, integral_indicator hE₁_meas, setIntegral_const, smul_eq_mul,
                    mul_one, Measure.real]
              rw [hint_φ]
              have ht_le : t ≤ 1 / (2 * ((volume E₁).toReal + 1)) := ht.2.trans (min_le_right _ _)
              have hmul : t * (volume E₁).toReal ≤ 1 / 2 := by
                calc t * (volume E₁).toReal
                    ≤ (1 / (2 * ((volume E₁).toReal + 1))) * ((volume E₁).toReal + 1) := by
                      nlinarith [ht.1]
                  _ = 1 / 2 := by field_simp [show (volume E₁).toReal + 1 ≠ 0 by linarith]
              linarith)
          -- Compare `∫ x in E, S'.indicator (-h) x` with `∫ x, h x * φ x`
          have hae_eq : (fun x => h x * φ x) =ᵐ[volume] E.indicator (S'.indicator (fun y => -h y)) := by
            have hM₀_ae : ∀ᵐ x ∂volume, x ∉ M₀ := by
              rw [ae_iff]; simpa using hM₀_zero
            filter_upwards [hM₀_ae] with x hxM
            by_cases hxE : x ∈ E <;> by_cases hxS : x ∈ S' <;>
            simp [φ, E₁, hxE, hxS, hxM]
          rw [← integral_indicator hE, ← integral_congr_ae hae_eq]
          exact hfv
        filter_upwards [hneg_S] with x hx hpx
        have hxS : x ∈ S := hpx
        simp only [Set.indicator_of_mem hxS] at hx
        linarith
      rw [← ae_all_iff] at hfor
      filter_upwards [hfor] with x hx hpx
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpx
      exact hx k hk.le
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [h_le, h_ge_on_pos] with x hle hge
      by_cases hpx : 0 < p x
      · have heq0 : h x = 0 := le_antisymm hle (hge hpx)
        dsimp [h] at heq0
        have hpos_rhs : 0 ≤ conv (conv p q) q x / M - (1 - ω) := by
          have : conv (conv p q) q x / M - (1 - ω) = ω * p x / U := by linarith
          rw [this]; positivity
        rw [max_eq_right hpos_rhs]
        field_simp [hU.ne', hω_pos.ne'] at heq0 ⊢
        linarith
      · have hp0 : p x = 0 := le_antisymm (not_lt.mp hpx) (hp.2.1 x)
        dsimp [h] at hle
        rw [hp0] at hle ⊢
        simp only [mul_zero, zero_div, sub_zero] at hle
        rw [max_eq_left hle, mul_zero]
    · exact continuous_const.mul ((continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))).max ((h3cont.div_const M).sub continuous_const))
    · obtain ⟨R, hR0, hR⟩ := conv_vanishes_at_infty hpq2 hq2 (show 0 < (1 - ω) * M by positivity)
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
      intro x hx
      by_contra hnot
      have hgt : R < |x| := by
        rw [Set.mem_Icc, not_and_or] at hnot
        rcases hnot with h1 | h2
        · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
        · push Not at h2; rw [abs_of_nonneg (by linarith)]; linarith
      have hsmall := hR x hgt
      have hle0 : conv (conv p q) q x / M - (1 - ω) ≤ 0 := by
        have h1 : conv (conv p q) q x ≤ (1 - ω) * M := (le_abs_self _).trans hsmall.le
        have h2 : conv (conv p q) q x / M ≤ 1 - ω := (div_le_iff₀ hM).mpr h1
        linarith
      have hzero : (U / ω) * max 0 (conv (conv p q) q x / M - (1 - ω)) = 0 := by
        rw [max_eq_left hle0, mul_zero]
      exact hx hzero
  have h1 := half hf hf2 hg hg2 hge hmin
  have hmin_swap : ∀ f' g', IsDensity f' → HasFiniteL2 f' → IsDensity g' → HasFiniteL2 g' →
      Phi g f ≤ Phi f' g' := by
    intro f' g' hf' hf2' hg' hg2'
    rw [Phi_comm g f]
    exact hmin f' g' hf' hf2' hg' hg2'
  have h2 := half hg hg2 hf hf2 hfe hmin_swap
  have hM_eq : l2Sq (conv g f) = l2Sq (conv f g) := by
    congr 1; exact conv_comm g f
  have hω_eq : l2Sq f ^ 2 / (l2Sq g ^ 2 + l2Sq f ^ 2) = 1 - l2Sq g ^ 2 / (l2Sq f ^ 2 + l2Sq g ^ 2) := by
    have hpos : 0 < l2Sq f ^ 2 + l2Sq g ^ 2 := by
      have := l2Sq_pos_of_isDensity hf hf2; positivity
    field_simp [hpos.ne', (show l2Sq g ^ 2 + l2Sq f ^ 2 ≠ 0 by linarith)]
    ring
  have h1mω_eq : 1 - l2Sq f ^ 2 / (l2Sq g ^ 2 + l2Sq f ^ 2) = l2Sq g ^ 2 / (l2Sq f ^ 2 + l2Sq g ^ 2) := by
    linarith [hω_eq]
  dsimp only at h2
  rw [hM_eq, hω_eq] at h2
  simp only [sub_sub_cancel] at h2
  exact ⟨h1.1, h2.1, h1.2.1, h1.2.2, h2.2.1, h2.2.2⟩

/-- First variation identity for `J(q) / l2Sq q` at an even unit-norm maximizer `u`. -/
lemma el_first_variation_iid {u φ : ℝ → ℝ}
    (hu : IsDensity u) (hu2 : HasFiniteL2 u) (hue : IsEvenFn u) (hu_norm : l2Sq u = 1)
    (hmax : ∀ q, IsDensity q → HasFiniteL2 q → 0 < l2Sq q → J q / l2Sq q ≤ J u)
    (hφ1 : Integrable φ volume) (hφ2 : HasFiniteL2 φ)
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hpos_u : ∀ t ∈ Icc (0 : ℝ) t₀, ∀ x, 0 ≤ u x + t * φ x)
    (hpos_den : ∀ t ∈ Icc (0 : ℝ) t₀, 0 < 1 + t * ∫ x, φ x) :
    ∫ x, (tripleConv u x - (J u / 2) * (1 + u x)) * φ x ≤ 0 := by
  set j := J u
  have hj : 0 < j := l2Sq_conv_pos_of_isDensity hu hu hu2
  set c := ∫ x, φ x
  set D := l2Inner u φ
  set E := l2Sq φ
  set uu := conv u u
  set uφ := conv u φ
  set φφ := conv φ φ
  have huu2 : HasFiniteL2 uu := hasFiniteL2_conv hu.2.2.1 hu2
  have huφ2 : HasFiniteL2 uφ := hasFiniteL2_conv hu.2.2.1 hφ2
  have hφφ2 : HasFiniteL2 φφ := hasFiniteL2_conv hφ1 hφ2
  have hA_eq : l2Inner uu uφ = l2Inner (tripleConv u) φ := by
    exact (l2Inner_conv_right_even (isDensity_conv hu hu).2.2.1 hu.2.2.1 hφ1 huu2 hu2 hφ2 hue).symm
  set A := l2Inner (tripleConv u) φ
  -- `J(u_t) / l2Sq u_t = l2Sq (uu + 2 t uφ + t² φφ) / ((1 + t c)² * (1 + 2 t D + t² E))`
  let num : ℝ → ℝ := fun t =>
    j + 4 * t * A + t ^ 2 * (4 * l2Sq uφ + 2 * l2Inner uu φφ) +
    t ^ 3 * (4 * l2Inner uφ φφ) + t ^ 4 * l2Sq φφ
  let den : ℝ → ℝ := fun t => (1 + t * c) ^ 2 * (1 + 2 * t * D + t ^ 2 * E)
  let F : ℝ → ℝ := fun t => num t / den t
  have hF_max : ∀ t ∈ Icc (0 : ℝ) t₀, F t ≤ F 0 := by
    intro t ht
    have hden_pos : 0 < 1 + t * c := hpos_den t ht
    let ut : ℝ → ℝ := fun x => (u x + t * φ x) / (1 + t * c)
    have hut_int : Integrable ut volume :=
      (hu.2.2.1.add (hφ1.const_mul t)).div_const (1 + t * c)
    have hut_dens : IsDensity ut := by
      refine ⟨hut_int.aestronglyMeasurable,
              fun x => div_nonneg (hpos_u t ht x) hden_pos.le,
              hut_int, ?_⟩
      change (∫ x, (u x + t * φ x) / (1 + t * c)) = 1
      rw [integral_div, integral_add hu.2.2.1 (hφ1.const_mul t), integral_const_mul, hu.2.2.2]
      exact div_self hden_pos.ne'
    have hut_l2 : HasFiniteL2 ut := by
      have h1 : HasFiniteL2 (fun x => u x + t * φ x) :=
        hasFiniteL2_fun_add hu2 (hasFiniteL2_fun_const_mul t hφ2)
      have heq : ut = fun x => (1 + t * c)⁻¹ * (u x + t * φ x) := by ext x; dsimp [ut]; ring
      rw [heq]; exact hasFiniteL2_fun_const_mul _ h1
    have hUt : l2Sq ut = (1 + 2 * t * D + t ^ 2 * E) / (1 + t * c) ^ 2 := by
      have h1 : l2Sq (fun x => u x + t * φ x) = 1 + 2 * t * D + t ^ 2 * E := by
        rw [l2Sq_add hu2 (hasFiniteL2_fun_const_mul t hφ2), hu_norm]
        have hi : l2Inner u (fun x => t * φ x) = t * D := by
          dsimp only [D]; unfold l2Inner; rw [← integral_const_mul]; congr 1; ext x; ring
        have hs : l2Sq (fun x => t * φ x) = t ^ 2 * E := by
          dsimp only [E]; unfold l2Sq; rw [← integral_const_mul]; congr 1; ext x; ring
        rw [hi, hs]; ring
      unfold l2Sq
      have heq : (fun x => ut x ^ 2) = fun x => ((1 + t * c) ^ 2)⁻¹ * (u x + t * φ x) ^ 2 := by
        ext x; dsimp [ut]; rw [div_pow, div_eq_inv_mul]
      rw [heq, integral_const_mul]
      change ((1 + t * c) ^ 2)⁻¹ * l2Sq (fun x => u x + t * φ x) = _
      rw [h1, inv_mul_eq_div]
    have hconv_ut : conv ut ut = fun x =>
        ((1 + t * c) ^ 2)⁻¹ * (uu x + 2 * t * uφ x + t ^ 2 * φφ x) := by
      ext x; unfold conv
      have hi1 : Integrable (fun y => u y * u (x - y)) volume :=
        integrable_fun_mul hu2 (hasFiniteL2_comp_sub_left hu2 x)
      have hi2 : Integrable (fun y => u y * φ (x - y)) volume :=
        integrable_fun_mul hu2 (hasFiniteL2_comp_sub_left hφ2 x)
      have hi3 : Integrable (fun y => φ y * u (x - y)) volume :=
        integrable_fun_mul hφ2 (hasFiniteL2_comp_sub_left hu2 x)
      have hi4 : Integrable (fun y => φ y * φ (x - y)) volume :=
        integrable_fun_mul hφ2 (hasFiniteL2_comp_sub_left hφ2 x)
      have heq : (fun y => ut y * ut (x - y)) = fun y =>
          ((1 + t * c) ^ 2)⁻¹ *
          (u y * u (x - y) + t * (u y * φ (x - y)) + t * (φ y * u (x - y)) + t ^ 2 * (φ y * φ (x - y))) := by
        ext y; dsimp [ut]; field_simp [hden_pos.ne']; ring
      rw [heq, integral_const_mul,
          integral_add (integrable_fun_add (integrable_fun_add hi1 (hi2.const_mul t)) (hi3.const_mul t)) (hi4.const_mul (t ^ 2)),
          integral_add (integrable_fun_add hi1 (hi2.const_mul t)) (hi3.const_mul t),
          integral_add hi1 (hi2.const_mul t),
          integral_const_mul, integral_const_mul, integral_const_mul]
      have hcomm_x : (∫ y, φ y * u (x - y)) = uφ x := congr_fun (conv_comm φ u) x
      rw [hcomm_x]
      change ((1 + t * c) ^ 2)⁻¹ * (uu x + t * uφ x + t * uφ x + t ^ 2 * φφ x) = _
      ring
    have hJt : J ut = num t / (1 + t * c) ^ 4 := by
      unfold J l2Sq
      rw [hconv_ut]
      have heq : (fun x => (((1 + t * c) ^ 2)⁻¹ * (uu x + 2 * t * uφ x + t ^ 2 * φφ x)) ^ 2) =
          fun x => ((1 + t * c) ^ 4)⁻¹ * (uu x + 2 * t * uφ x + t ^ 2 * φφ x) ^ 2 := by
        ext x; rw [mul_pow, inv_pow]; ring_nf
      rw [heq, integral_const_mul]
      have hsq : l2Sq (fun x => uu x + 2 * t * uφ x + t ^ 2 * φφ x) = num t := by
        have h12 : HasFiniteL2 (fun x => uu x + 2 * t * uφ x) :=
          hasFiniteL2_fun_add huu2 (hasFiniteL2_fun_const_mul (2 * t) huφ2)
        have h3 : HasFiniteL2 (fun x => t ^ 2 * φφ x) := hasFiniteL2_fun_const_mul (t ^ 2) hφφ2
        rw [l2Sq_add h12 h3, l2Sq_add huu2 (hasFiniteL2_fun_const_mul (2 * t) huφ2)]
        have hi1 : l2Inner uu (fun x => 2 * t * uφ x) = 2 * t * A := by
          rw [← hA_eq]; unfold l2Inner; rw [← integral_const_mul]; congr 1; ext x; ring
        have hs1 : l2Sq (fun x => 2 * t * uφ x) = 4 * t ^ 2 * l2Sq uφ := by
          unfold l2Sq; rw [← integral_const_mul]; congr 1; ext x; ring
        have hi2 : l2Inner (fun x => uu x + 2 * t * uφ x) (fun x => t ^ 2 * φφ x) =
            t ^ 2 * l2Inner uu φφ + 2 * t ^ 3 * l2Inner uφ φφ := by
          unfold l2Inner
          have hia : Integrable (fun x => t ^ 2 * (uu x * φφ x)) volume :=
            (integrable_fun_mul huu2 hφφ2).const_mul _
          have hib : Integrable (fun x => 2 * t ^ 3 * (uφ x * φφ x)) volume :=
            (integrable_fun_mul huφ2 hφφ2).const_mul _
          have heq' : (fun x => (uu x + 2 * t * uφ x) * (t ^ 2 * φφ x)) =
              fun x => t ^ 2 * (uu x * φφ x) + 2 * t ^ 3 * (uφ x * φφ x) := by ext x; ring
          rw [heq', integral_add hia hib, integral_const_mul, integral_const_mul]
        have hs2 : l2Sq (fun x => t ^ 2 * φφ x) = t ^ 4 * l2Sq φφ := by
          unfold l2Sq; rw [← integral_const_mul]; congr 1; ext x; ring
        rw [hi1, hs1, hi2, hs2]
        change j + 2 * (2 * t * A) + 4 * t ^ 2 * l2Sq uφ +
          2 * (t ^ 2 * l2Inner uu φφ + 2 * t ^ 3 * l2Inner uφ φφ) + t ^ 4 * l2Sq φφ = num t
        dsimp [num]; ring
      change ((1 + t * c) ^ 4)⁻¹ * l2Sq (fun x => uu x + 2 * t * uφ x + t ^ 2 * φφ x) = _
      rw [hsq, inv_mul_eq_div]
    have hle := hmax ut hut_dens hut_l2 (l2Sq_pos_of_isDensity hut_dens hut_l2)
    have hF0 : F 0 = j := by simp [F, num, den]
    have hFt : F t = J ut / l2Sq ut := by
      rw [hJt, hUt]; dsimp [F, den]
      have hUpos : 0 < 1 + 2 * t * D + t ^ 2 * E := by
        have := l2Sq_pos_of_isDensity hut_dens hut_l2
        rw [hUt] at this
        exact (div_pos_iff_of_pos_right (sq_pos_of_pos hden_pos)).mp this
      field_simp [hden_pos.ne', hUpos.ne']
    rw [hFt, hF0]; exact hle
  -- Compute derivative of `F` at `0`
  have hd_num : HasDerivAt num (4 * A) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => j + 4 * t * A) (0 + 4 * 1 * A) 0 :=
      (hasDerivAt_const 0 j).add (((hasDerivAt_id 0).const_mul 4).mul_const A)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * (4 * l2Sq uφ + 2 * l2Inner uu φφ))
        ((2 * (0 : ℝ) ^ (2 - 1)) * (4 * l2Sq uφ + 2 * l2Inner uu φφ)) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).mul_const _
    have h3 : HasDerivAt (fun t : ℝ => t ^ 3 * (4 * l2Inner uφ φφ))
        ((3 * (0 : ℝ) ^ (3 - 1)) * (4 * l2Inner uφ φφ)) 0 :=
      (hasDerivAt_pow 3 (0 : ℝ)).mul_const _
    have h4 : HasDerivAt (fun t : ℝ => t ^ 4 * l2Sq φφ)
        ((4 * (0 : ℝ) ^ (4 - 1)) * l2Sq φφ) 0 :=
      (hasDerivAt_pow 4 (0 : ℝ)).mul_const _
    convert ((h1.add h2).add h3).add h4 using 1; ring
  have hd_den : HasDerivAt den (2 * c + 2 * D) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (1 + t * c) ^ 2) (2 * c) 0 := by
      have ha : HasDerivAt (fun t : ℝ => 1 + t * c) (0 + 1 * c) 0 :=
        (hasDerivAt_const 0 (1 : ℝ)).add ((hasDerivAt_id 0).mul_const c)
      convert ha.pow 2 using 1; ring
    have h2 : HasDerivAt (fun t : ℝ => 1 + 2 * t * D + t ^ 2 * E) (2 * D) 0 := by
      have ha : HasDerivAt (fun t : ℝ => 1 + 2 * t * D) (0 + 2 * 1 * D) 0 :=
        (hasDerivAt_const 0 (1 : ℝ)).add (((hasDerivAt_id 0).const_mul 2).mul_const D)
      have hb : HasDerivAt (fun t : ℝ => t ^ 2 * E) ((2 * (0 : ℝ) ^ (2 - 1)) * E) 0 :=
        (hasDerivAt_pow 2 (0 : ℝ)).mul_const E
      convert ha.add hb using 1; ring
    convert h1.mul h2 using 1; ring
  have hdF : HasDerivAt F (4 * A - j * (2 * c + 2 * D)) 0 := by
    have h := hd_num.div hd_den (by simp [den])
    have hn0 : num 0 = j := by simp [num]
    have hd0 : den 0 = 1 := by simp [den]
    rw [hn0, hd0] at h
    convert h using 1; ring
  have hd_le := deriv_nonpos_of_local_max_right ht₀ hdF hF_max
  have hcomb : A - (j / 2) * (c + D) ≤ 0 := by linarith
  have h3l2 : HasFiniteL2 (tripleConv u) := hasFiniteL2_conv (isDensity_conv hu hu).2.2.1 hu2
  have hi1 : Integrable (fun x => tripleConv u x * φ x) volume := integrable_fun_mul h3l2 hφ2
  have hi2 : Integrable (fun x => (j / 2) * φ x) volume := hφ1.const_mul _
  have hi3 : Integrable (fun x => (j / 2) * (u x * φ x)) volume :=
    (integrable_fun_mul hu2 hφ2).const_mul _
  have hint_eq : ∫ x, (tripleConv u x - (j / 2) * (1 + u x)) * φ x = A - (j / 2) * (c + D) := by
    have hsplit : (fun x => (tripleConv u x - (j / 2) * (1 + u x)) * φ x) =
        fun x => tripleConv u x * φ x - ((j / 2) * φ x + (j / 2) * (u x * φ x)) := by
      ext x; ring
    rw [hsplit, integral_sub hi1 (integrable_fun_add hi2 hi3), integral_add hi2 hi3,
        integral_const_mul, integral_const_mul]
    change A - ((j / 2) * c + (j / 2) * D) = A - (j / 2) * (c + D)
    ring
  rw [hint_eq]
  exact hcomb

/-- **Lemma 2(b)**: Euler–Lagrange equation for an even unit-norm i.i.d. maximizer `u` of `J(q)/‖q‖₂²`,
plus continuity and compact support of the right-hand side. -/
theorem lemma2_b_EL {u : ℝ → ℝ}
    (hu : IsDensity u) (hu2 : HasFiniteL2 u) (hue : IsEvenFn u) (hu_norm : l2Sq u = 1)
    (hmax : ∀ q, IsDensity q → HasFiniteL2 q → 0 < l2Sq q → J q / l2Sq q ≤ J u) :
    let j := J u
    (∀ᵐ x ∂volume, tripleConv u x ≤ (j / 2) * (1 + u x)) ∧
    (∀ᵐ x ∂volume, 0 < u x → tripleConv u x = (j / 2) * (1 + u x)) ∧
    (∀ᵐ x ∂volume, u x = max 0 (2 * tripleConv u x / j - 1)) ∧
    Continuous (fun x => max 0 (2 * tripleConv u x / j - 1)) ∧
    HasCompactSupport (fun x => max 0 (2 * tripleConv u x / j - 1)) := by
  intro j
  have hj : 0 < j := l2Sq_conv_pos_of_isDensity hu hu hu2
  have huu2 : HasFiniteL2 (conv u u) := hasFiniteL2_conv hu.2.2.1 hu2
  have h3cont : Continuous (tripleConv u) := continuous_conv_of_hasFiniteL2 huu2 hu2
  let h := fun x => tripleConv u x - (j / 2) * (1 + u x)
  have h_meas : AEStronglyMeasurable h volume :=
    h3cont.aestronglyMeasurable.sub ((aestronglyMeasurable_const.add hu.1).const_mul (j / 2))
  have h_loc : ∀ N : ℕ, IntegrableOn h (Icc (-(N : ℝ)) (N : ℝ)) volume := by
    intro N
    have h1 : IntegrableOn (tripleConv u) (Icc (-(N : ℝ)) (N : ℝ)) volume := h3cont.integrableOn_Icc
    have h2 : IntegrableOn (fun _ : ℝ => (j / 2 : ℝ)) (Icc (-(N : ℝ)) (N : ℝ)) volume :=
      integrableOn_const (by simp)
    have h3 : IntegrableOn (fun x => (j / 2) * u x) (Icc (-(N : ℝ)) (N : ℝ)) volume :=
      (hu.2.2.1.const_mul (j / 2)).integrableOn
    have heq : h = fun x => tripleConv u x - ((j / 2) + (j / 2) * u x) := by ext x; dsimp [h]; ring
    rw [heq]; exact h1.sub (h2.add h3)
  have h_le : ∀ᵐ x ∂volume, h x ≤ 0 := by
    refine ae_nonpos_of_setIntegral_nonpos h_meas h_loc (fun E hE hEbdd => ?_)
    have hEfin : volume E < ⊤ := hEbdd.measure_lt_top
    let φ := E.indicator (fun _ : ℝ => (1 : ℝ))
    have hφ1 : Integrable φ volume := (integrableOn_const (hs := hEfin.ne)).integrable_indicator hE
    have hφ2 : HasFiniteL2 φ := hasFiniteL2_indicator_one hE hEfin
    have hfv := el_first_variation_iid hu hu2 hue hu_norm hmax hφ1 hφ2 zero_lt_one
      (fun t ht x => add_nonneg (hu.2.1 x) (mul_nonneg ht.1 (Set.indicator_nonneg (fun _ _ => zero_le_one) x)))
      (fun t ht => by
        have hint_nn : 0 ≤ ∫ x, φ x :=
          integral_nonneg (fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
        nlinarith [ht.1])
    have heq : ∫ x, h x * φ x = ∫ x in E, h x := by
      have : (fun x => h x * φ x) = E.indicator h := by
        ext x; by_cases hx : x ∈ E <;> simp [φ, hx]
      rw [this, integral_indicator hE]
    rw [← heq]; exact hfv
  have h_ge_on_pos : ∀ᵐ x ∂volume, 0 < u x → 0 ≤ h x := by
    have hfor : ∀ k : ℕ, ∀ᵐ x ∂volume, (1 : ℝ) / ((k : ℝ) + 1) ≤ u x → 0 ≤ h x := by
      intro k
      let ε : ℝ := 1 / ((k : ℝ) + 1)
      have hε : 0 < ε := by positivity
      let u' := hu.1.mk u
      have hu'_meas : Measurable u' := hu.1.stronglyMeasurable_mk.measurable
      have hu_eq : u =ᵐ[volume] u' := hu.1.ae_eq_mk
      let S' := {x : ℝ | ε ≤ u' x}
      have hS'_meas : MeasurableSet S' := measurableSet_le measurable_const hu'_meas
      have hS' : ∀ᵐ x ∂volume, S'.indicator (fun y => -h y) x ≤ 0 := by
        refine ae_nonpos_of_setIntegral_nonpos (h_meas.neg.indicator hS'_meas)
          (fun N => (h_loc N).neg.indicator hS'_meas) (fun E hE hEbdd => ?_)
        obtain ⟨M₀, hM₀_sub, hM₀_meas, hM₀_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hu_eq)
        let E₁ := (E ∩ S') \ M₀
        have hE₁_meas : MeasurableSet E₁ := (hE.inter hS'_meas).diff hM₀_meas
        have hE₁_bdd : Bornology.IsBounded E₁ :=
          hEbdd.subset (Set.sdiff_subset.trans Set.inter_subset_left)
        have hE₁_fin : volume E₁ < ⊤ := hE₁_bdd.measure_lt_top
        let φ := fun x => -(E₁.indicator (fun _ : ℝ => (1 : ℝ)) x)
        have hφ1 : Integrable φ volume :=
          ((integrableOn_const (hs := hE₁_fin.ne)).integrable_indicator hE₁_meas).neg
        have hφ2 : HasFiniteL2 φ := (hasFiniteL2_indicator_one hE₁_meas hE₁_fin).neg
        let t₀ := min ε (1 / (2 * ((volume E₁).toReal + 1)))
        have ht₀ : 0 < t₀ := lt_min hε (by positivity)
        have hfv := el_first_variation_iid hu hu2 hue hu_norm hmax hφ1 hφ2 ht₀
          (fun t ht x => by
            by_cases hx : x ∈ E₁
            · have hu_eq_x : u x = u' x := by by_contra hne; exact hx.2 (hM₀_sub hne)
              have hge_ε : ε ≤ u x := by rw [hu_eq_x]; exact hx.1.2
              have ht_le : t ≤ ε := ht.2.trans (min_le_left _ _)
              simp only [φ, Set.indicator_of_mem hx]; linarith
            · simp only [φ, Set.indicator_of_notMem hx, neg_zero, mul_zero, add_zero]
              exact hu.2.1 x)
          (fun t ht => by
            have hint_φ : ∫ x, φ x = -(volume E₁).toReal := by
              dsimp [φ]
              rw [integral_neg, integral_indicator hE₁_meas, setIntegral_const, smul_eq_mul,
                  mul_one, Measure.real]
            rw [hint_φ]
            have ht_le : t ≤ 1 / (2 * ((volume E₁).toReal + 1)) := ht.2.trans (min_le_right _ _)
            have hmul : t * (volume E₁).toReal ≤ 1 / 2 := by
              calc t * (volume E₁).toReal
                  ≤ (1 / (2 * ((volume E₁).toReal + 1))) * ((volume E₁).toReal + 1) := by
                    nlinarith [ht.1, ENNReal.toReal_nonneg (a := volume E₁)]
                _ = 1 / 2 := by
                    field_simp [show (volume E₁).toReal + 1 ≠ 0 by
                      linarith [ENNReal.toReal_nonneg (a := volume E₁)]]
            linarith)
        have hae_eq : (fun x => h x * φ x) =ᵐ[volume] E.indicator (S'.indicator (fun y => -h y)) := by
          have hM₀_ae : ∀ᵐ x ∂volume, x ∉ M₀ := by rw [ae_iff]; simpa using hM₀_zero
          filter_upwards [hM₀_ae] with x hxM
          by_cases hxE : x ∈ E <;> by_cases hxS : x ∈ S' <;>
          simp [φ, E₁, hxE, hxS, hxM]
        rw [← integral_indicator hE, ← integral_congr_ae hae_eq]
        exact hfv
      filter_upwards [hS', hu_eq] with x hx heq hux
      have hxS : x ∈ S' := by dsimp [S']; rw [← heq]; exact hux
      simp only [Set.indicator_of_mem hxS] at hx
      linarith
    rw [← ae_all_iff] at hfor
    filter_upwards [hfor] with x hx hux
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hux
    exact hx k hk.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [h_le] with x hx; dsimp [h] at hx; linarith
  · filter_upwards [h_le, h_ge_on_pos] with x hle hge hpos
    dsimp [h] at hle hge; linarith [hge hpos]
  · filter_upwards [h_le, h_ge_on_pos] with x hle hge
    by_cases hux : 0 < u x
    · have heq : tripleConv u x = (j / 2) * (1 + u x) := by
        dsimp [h] at hle hge; linarith [hge hux]
      have hpos_rhs : 0 ≤ 2 * tripleConv u x / j - 1 := by
        rw [heq]; field_simp [hj.ne']; linarith
      rw [max_eq_right hpos_rhs, heq]; field_simp [hj.ne']; ring
    · have hu0 : u x = 0 := le_antisymm (not_lt.mp hux) (hu.2.1 x)
      dsimp [h] at hle
      rw [hu0] at hle ⊢
      have hle0 : 2 * tripleConv u x / j - 1 ≤ 0 := by
        have h1 : 2 * tripleConv u x ≤ j := by linarith
        have h2 : 2 * tripleConv u x / j ≤ 1 := (div_le_one hj).mpr h1
        linarith
      rw [max_eq_left hle0]
  · exact continuous_const.max (((continuous_const.mul h3cont).div_const j).sub continuous_const)
  · obtain ⟨R, hR0, hR⟩ := conv_vanishes_at_infty huu2 hu2 (show 0 < j / 2 by positivity)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
    intro x hx
    by_contra hnot
    have hgt : R < |x| := by
      rw [Set.mem_Icc, not_and_or] at hnot
      rcases hnot with h1 | h2
      · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
      · push Not at h2; rw [abs_of_nonneg (by linarith)]; linarith
    have hsmall := hR x hgt
    have hle0 : 2 * tripleConv u x / j - 1 ≤ 0 := by
      have h1 : tripleConv u x ≤ j / 2 := (le_abs_self _).trans hsmall.le
      have h2 : 2 * tripleConv u x / j ≤ 1 := (div_le_one hj).mpr (by linarith)
      linarith
    have hzero : max 0 (2 * tripleConv u x / j - 1) = 0 := max_eq_left hle0
    exact hx hzero

end

end InfoTheory.PaperProofs.RenyiEpiOrderTwoLine
