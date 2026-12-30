import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.Compactness

/-!
# Lemma 1: Rearrangement and Attainment

Formalizes Lemma 1 (`lem:attain`) of the paper:
- **Part (a)** (`lemma1_a_rearrangement`): Given the cited Riesz rearrangement inequality
  (`RieszRearrangement`, Lieb–Loss Thm. 3.7), for densities `f, g ∈ L²(ℝ)`,
  `Phi (rearr f) (rearr g) ≤ Phi f g` and `J f ≤ J (rearr f)`.
- **Domination** (`symmDecr_domination`): Any symmetric decreasing density `q` with `‖q‖₂² ≤ 2`
  satisfies `q x ≤ min ((2 |x|)⁻¹) (|x|^(-1/2))` for `x ≠ 0`.
- **Mass restoration** (`lemma1_b_mass_restoration`, `lemma1_c_mass_restoration`):
  Exact algebraic inequalities showing that restoring mass `m_f, m_g ≤ 1` only improves `Phi` and `J / ‖·‖₂²`.
- **Young `(4/3, 4/3; 2)`** (`young_four_thirds_l2`): `‖a * b‖₂² ≤ (∫ |a|^(4/3))^(3/2) * (∫ |b|^(4/3))^(3/2)`.
- **Parts (b) and (c)** (`lemma1_b_attainment`, `lemma1_c_attainment`): Attainment of `c*` and `j`
  by continuous compactly supported symmetric decreasing densities (via Helly selection, dominated
  convergence in `L^(4/3)`, Young's inequality, Fatou, mass restoration, and Lemma 2).
-/

namespace InfoTheory.PaperProofs.RenyiEpiOrderTwoLine

open MeasureTheory Set Filter

noncomputable section

/-- **Cited Riesz Rearrangement Inequality** (`Lieb–Loss [2001], Thm. 3.7`):
Every density `f ∈ L²(ℝ)` has a symmetric decreasing rearrangement `rearr f` preserving `L¹` and `L²`
norms and satisfying `⟨h, f * g⟩ ≤ ⟨h*, f* * g*⟩` for nonnegative `f, g, h ∈ L¹ ∩ L²`. -/
structure RieszRearrangement where
  rearr : (ℝ → ℝ) → (ℝ → ℝ)
  rearr_density : ∀ {f}, IsDensity f → IsDensity (rearr f)
  rearr_l2 : ∀ {f}, HasFiniteL2 f → HasFiniteL2 (rearr f)
  rearr_symmDecr : ∀ {f}, IsDensity f → IsSymmDecrOffZero (rearr f)
  rearr_l2Sq : ∀ {f}, HasFiniteL2 f → l2Sq (rearr f) = l2Sq f
  riesz_ineq : ∀ {f g h : ℝ → ℝ},
    IsDensity f → HasFiniteL2 f →
    IsDensity g → HasFiniteL2 g →
    IsDensity h → HasFiniteL2 h →
    l2Inner h (conv f g) ≤ l2Inner (rearr h) (conv (rearr f) (rearr g))

/-- **Lemma 1(a)**: For densities `f, g ∈ L²(ℝ)`,
`l2Sq (conv f g) ≤ l2Sq (conv (rearr f) (rearr g))`,
`Phi (rearr f) (rearr g) ≤ Phi f g`, and `J f ≤ J (rearr f)`. -/
theorem lemma1_a_rearrangement (riesz : RieszRearrangement)
    {f g : ℝ → ℝ} (hf : IsDensity f) (hf2 : HasFiniteL2 f)
    (hg : IsDensity g) (hg2 : HasFiniteL2 g) :
    l2Sq (conv f g) ≤ l2Sq (conv (riesz.rearr f) (riesz.rearr g)) ∧
    Phi (riesz.rearr f) (riesz.rearr g) ≤ Phi f g ∧
    J f ≤ J (riesz.rearr f) := by
  have hconv_le : ∀ {p q : ℝ → ℝ},
      IsDensity p → HasFiniteL2 p → IsDensity q → HasFiniteL2 q →
      l2Sq (conv p q) ≤ l2Sq (conv (riesz.rearr p) (riesz.rearr q)) := by
    intro p q hp hp2 hq hq2
    set H := conv p q
    have hH_dens : IsDensity H := isDensity_conv hp hq
    have hH_l2 : HasFiniteL2 H := hasFiniteL2_conv hp.2.2.1 hq2
    have hR := riesz.riesz_ineq hp hp2 hq hq2 hH_dens hH_l2
    have hcs := l2Inner_le_mul_l2Norm (riesz.rearr_l2 hH_l2)
      (hasFiniteL2_conv (riesz.rearr_density hp).2.2.1 (riesz.rearr_l2 hq2))
    have hH_eq : l2Inner H H = l2Sq H := by
      unfold l2Inner l2Sq; congr 1; ext x; ring
    have hH_norm : l2Norm (riesz.rearr H) = l2Norm H := by
      unfold l2Norm; rw [riesz.rearr_l2Sq hH_l2]
    rw [hH_eq] at hR
    rw [hH_norm] at hcs
    have hle : l2Sq H ≤ l2Norm H * l2Norm (conv (riesz.rearr p) (riesz.rearr q)) :=
      hR.trans ((le_abs_self _).trans hcs)
    have hH_pos : 0 < l2Norm H := by
      unfold l2Norm; exact Real.sqrt_pos.mpr (l2Sq_conv_pos_of_isDensity hp hq hq2)
    have hnorm_le : l2Norm H ≤ l2Norm (conv (riesz.rearr p) (riesz.rearr q)) := by
      have hsq : l2Norm H * l2Norm H = l2Sq H := Real.mul_self_sqrt (l2Sq_nonneg H)
      nlinarith
    have hnn1 : 0 ≤ l2Sq H := l2Sq_nonneg H
    have hnn2 : 0 ≤ l2Sq (conv (riesz.rearr p) (riesz.rearr q)) := l2Sq_nonneg _
    rw [← Real.sq_sqrt hnn1, ← Real.sq_sqrt hnn2]
    change l2Norm H ^ 2 ≤ l2Norm (conv (riesz.rearr p) (riesz.rearr q)) ^ 2
    nlinarith [l2Norm_nonneg H]
  have hM := hconv_le hf hf2 hg hg2
  have hJf := hconv_le hf hf2 hf hf2
  refine ⟨hM, ?_, hJf⟩
  unfold Phi
  rw [riesz.rearr_l2Sq hf2, riesz.rearr_l2Sq hg2]
  have hM_pos : 0 < l2Sq (conv f g) := l2Sq_conv_pos_of_isDensity hf hg hg2
  have hU_pos : 0 < l2Sq f := l2Sq_pos_of_isDensity hf hf2
  have hV_pos : 0 < l2Sq g := l2Sq_pos_of_isDensity hg hg2
  have hden1 : 0 < l2Sq (conv f g) ^ 2 * ((l2Sq f)⁻¹ ^ 2 + (l2Sq g)⁻¹ ^ 2) := by positivity
  have hden2 : 0 < l2Sq (conv (riesz.rearr f) (riesz.rearr g)) ^ 2 * ((l2Sq f)⁻¹ ^ 2 + (l2Sq g)⁻¹ ^ 2) := by
    have : 0 < l2Sq (conv (riesz.rearr f) (riesz.rearr g)) := hM_pos.trans_le hM
    positivity
  rw [one_div_le_one_div hden2 hden1]
  have hM2 : l2Sq (conv f g) ^ 2 ≤ l2Sq (conv (riesz.rearr f) (riesz.rearr g)) ^ 2 := by nlinarith
  have hpos_sum : 0 ≤ (l2Sq f)⁻¹ ^ 2 + (l2Sq g)⁻¹ ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_right hM2 hpos_sum

lemma symmDecr_domination {q : ℝ → ℝ} (hq : IsDensity q) (hq2 : HasFiniteL2 q)
    (hq_sd : IsSymmDecrOffZero q) (hl2 : l2Sq q ≤ 2) {x : ℝ} (hx : x ≠ 0) :
    q x ≤ domEnv x := by
  have habs_pos : 0 < |x| := abs_pos.mpr hx
  have hq_abs : q x = q |x| := by
    rcases le_or_gt 0 x with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg h0, hq_sd.1 x]
  have hne : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
    simp [ae_iff]
  have hge_on : ∀ᵐ y ∂volume.restrict (Icc (-|x|) |x|), q x ≤ q y := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne] with y hy hy0
    have hqy : q y = q |y| := by
      rcases le_or_gt 0 y with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_neg h0, hq_sd.1 y]
    rw [hq_abs, hqy]
    exact hq_sd.2 (Set.mem_Ioi.mpr (abs_pos.mpr hy0)) (Set.mem_Ioi.mpr habs_pos) (abs_le.mpr hy)
  have hIcc_fin : volume (Icc (-|x|) |x|) < ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hvol_eq : (volume (Icc (-|x|) |x|)).toReal = 2 * |x| := by
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  -- Bound 1: `2 |x| q x ≤ ∫_{-|x|}^{|x|} q ≤ 1`
  have h1 : 2 * |x| * q x ≤ 1 := by
    have hconst : ∫ _y in Icc (-|x|) |x|, q x = 2 * |x| * q x := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_eq]
    rw [← hconst]
    calc ∫ _y in Icc (-|x|) |x|, q x
        ≤ ∫ y in Icc (-|x|) |x|, q y :=
          setIntegral_mono_ae_restrict (integrableOn_const (hs := hIcc_fin.ne)) hq.2.2.1.integrableOn
            hge_on
      _ ≤ ∫ y, q y := setIntegral_le_integral hq.2.2.1 (Filter.Eventually.of_forall hq.2.1)
      _ = 1 := hq.2.2.2
  -- Bound 2: `2 |x| q x ^ 2 ≤ ∫_{-|x|}^{|x|} q² ≤ 2`
  have h2 : 2 * |x| * q x ^ 2 ≤ 2 := by
    have hconst : ∫ _y in Icc (-|x|) |x|, q x ^ 2 = 2 * |x| * q x ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_eq]
    rw [← hconst]
    calc ∫ _y in Icc (-|x|) |x|, q x ^ 2
        ≤ ∫ y in Icc (-|x|) |x|, q y ^ 2 :=
          setIntegral_mono_ae_restrict (integrableOn_const (hs := hIcc_fin.ne)) hq2.integrable_sq.integrableOn
            (hge_on.mono fun y hy => pow_le_pow_left₀ (hq.2.1 x) hy 2)
      _ ≤ ∫ y, q y ^ 2 := setIntegral_le_integral hq2.integrable_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      _ ≤ 2 := hl2
  unfold domEnv
  apply le_min
  · rw [← one_div, le_div_iff₀ (by positivity)]; linarith
  · have hq2_le : q x ^ 2 ≤ |x|⁻¹ := by
      rw [← one_div, le_div_iff₀ habs_pos]; linarith
    have hrpow : (|x| ^ (-(1 / 2 : ℝ))) ^ 2 = |x|⁻¹ := by
      rw [← Real.rpow_natCast (|x| ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul habs_pos.le]
      norm_num
      exact Real.rpow_neg_one |x|
    have hnn : 0 ≤ |x| ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg habs_pos.le _
    nlinarith [hq.2.1 x]

/-- **Lemma 1(b) mass-restoration inequality**:
For nonnegative `f, g ∈ L¹ ∩ L²` with `0 < m_f = ∫ f ≤ 1`, `0 < m_g = ∫ g ≤ 1`,
`l2Sq f ≤ U`, `l2Sq g ≤ V`, and `M = l2Sq (conv f g) > 0`, the normalized densities
`f̂ = f / m_f`, `ĝ = g / m_g` satisfy `Phi f̂ ĝ ≤ 1 / (M² (U⁻² + V⁻²))`. -/
theorem lemma1_b_mass_restoration {f g : ℝ → ℝ} {U V : ℝ}
    (hf_l2 : HasFiniteL2 f) (hg_l2 : HasFiniteL2 g)
    {mf mg : ℝ} (hmf0 : 0 < mf) (hmf1 : mf ≤ 1) (hmg0 : 0 < mg) (hmg1 : mg ≤ 1)
    (hfU : l2Sq f ≤ U) (hgV : l2Sq g ≤ V)
    (hf_pos : 0 < l2Sq f) (hg_pos : 0 < l2Sq g) (hM_pos : 0 < l2Sq (conv f g)) :
    Phi (fun x => f x / mf) (fun x => g x / mg) ≤
      1 / (l2Sq (conv f g) ^ 2 * ((U⁻¹) ^ 2 + (V⁻¹) ^ 2)) := by
  set M := l2Sq (conv f g)
  have hU_pos : 0 < U := hf_pos.trans_le hfU
  have hV_pos : 0 < V := hg_pos.trans_le hgV
  have hconv_scale : l2Sq (conv (fun x => f x / mf) (fun x => g x / mg)) = M / (mf ^ 2 * mg ^ 2) := by
    have hce : conv (fun x => f x / mf) (fun x => g x / mg) = fun x => (mf * mg)⁻¹ * conv f g x := by
      ext x; unfold conv
      rw [← integral_const_mul]; congr 1; ext y; field_simp [hmf0.ne', hmg0.ne']
    unfold l2Sq; rw [hce]
    have hsq : (fun x => ((mf * mg)⁻¹ * conv f g x) ^ 2) =
        fun x => (mf ^ 2 * mg ^ 2)⁻¹ * conv f g x ^ 2 := by
      ext x; rw [mul_pow, inv_pow, mul_pow]
    rw [hsq, integral_const_mul]; change (mf ^ 2 * mg ^ 2)⁻¹ * M = _; ring
  have hf_scale : l2Sq (fun x => f x / mf) = l2Sq f / mf ^ 2 := by
    unfold l2Sq
    have : (fun x => (f x / mf) ^ 2) = fun x => (mf ^ 2)⁻¹ * f x ^ 2 := by ext x; ring
    rw [this, integral_const_mul, inv_mul_eq_div]
  have hg_scale : l2Sq (fun x => g x / mg) = l2Sq g / mg ^ 2 := by
    unfold l2Sq
    have : (fun x => (g x / mg) ^ 2) = fun x => (mg ^ 2)⁻¹ * g x ^ 2 := by ext x; ring
    rw [this, integral_const_mul, inv_mul_eq_div]
  unfold Phi
  rw [hconv_scale, hf_scale, hg_scale]
  have hden_rhs : 0 < M ^ 2 * (U⁻¹ ^ 2 + V⁻¹ ^ 2) := by positivity
  have hden_lhs : 0 < (M / (mf ^ 2 * mg ^ 2)) ^ 2 * ((l2Sq f / mf ^ 2)⁻¹ ^ 2 + (l2Sq g / mg ^ 2)⁻¹ ^ 2) := by
    positivity
  rw [one_div_le_one_div hden_lhs hden_rhs]
  have hsimp : (M / (mf ^ 2 * mg ^ 2)) ^ 2 * ((l2Sq f / mf ^ 2)⁻¹ ^ 2 + (l2Sq g / mg ^ 2)⁻¹ ^ 2) =
      M ^ 2 * (mg⁻¹ ^ 4 * (l2Sq f)⁻¹ ^ 2 + mf⁻¹ ^ 4 * (l2Sq g)⁻¹ ^ 2) := by
    field_simp [hmf0.ne', hmg0.ne', hf_pos.ne', hg_pos.ne']
  rw [hsimp]
  have hmf_inv : 1 ≤ mf⁻¹ ^ 4 := one_le_pow₀ ((one_le_inv₀ hmf0).mpr hmf1)
  have hmg_inv : 1 ≤ mg⁻¹ ^ 4 := one_le_pow₀ ((one_le_inv₀ hmg0).mpr hmg1)
  have hU_inv : U⁻¹ ^ 2 ≤ (l2Sq f)⁻¹ ^ 2 := by
    have : U⁻¹ ≤ (l2Sq f)⁻¹ := inv_anti₀ hf_pos hfU
    nlinarith [inv_pos.mpr hU_pos]
  have hV_inv : V⁻¹ ^ 2 ≤ (l2Sq g)⁻¹ ^ 2 := by
    have : V⁻¹ ≤ (l2Sq g)⁻¹ := inv_anti₀ hg_pos hgV
    nlinarith [inv_pos.mpr hV_pos]
  have hterm1 : U⁻¹ ^ 2 ≤ mg⁻¹ ^ 4 * (l2Sq f)⁻¹ ^ 2 := by nlinarith [sq_nonneg (l2Sq f)⁻¹]
  have hterm2 : V⁻¹ ^ 2 ≤ mf⁻¹ ^ 4 * (l2Sq g)⁻¹ ^ 2 := by nlinarith [sq_nonneg (l2Sq g)⁻¹]
  nlinarith [sq_nonneg M]

/-- **Lemma 1(c) mass-restoration inequality**:
If `0 < m ≤ 1`, `0 < l2Sq f ≤ 1`, then `J (f / m) / l2Sq (f / m) ≥ J f`. -/
theorem lemma1_c_mass_restoration {f : ℝ → ℝ} {m : ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hf_pos : 0 < l2Sq f) (hf1 : l2Sq f ≤ 1) :
    J f ≤ J (fun x => f x / m) / l2Sq (fun x => f x / m) := by
  have hJ_scale : J (fun x => f x / m) = J f / m ^ 4 := by
    have hce : conv (fun x => f x / m) (fun x => f x / m) = fun x => (m ^ 2)⁻¹ * conv f f x := by
      ext x; unfold conv
      rw [← integral_const_mul]; congr 1; ext y; field_simp [hm0.ne']
    unfold J l2Sq; rw [hce]
    have hsq : (fun x => ((m ^ 2)⁻¹ * conv f f x) ^ 2) = fun x => (m ^ 4)⁻¹ * conv f f x ^ 2 := by
      ext x; rw [mul_pow, inv_pow]; ring
    rw [hsq, integral_const_mul, inv_mul_eq_div]
  have hf_scale : l2Sq (fun x => f x / m) = l2Sq f / m ^ 2 := by
    unfold l2Sq
    have : (fun x => (f x / m) ^ 2) = fun x => (m ^ 2)⁻¹ * f x ^ 2 := by ext x; ring
    rw [this, integral_const_mul, inv_mul_eq_div]
  rw [hJ_scale, hf_scale]
  have heq : (J f / m ^ 4) / (l2Sq f / m ^ 2) = J f / (m ^ 2 * l2Sq f) := by
    field_simp [hm0.ne', hf_pos.ne']
  rw [heq]
  have hprod_le : m ^ 2 * l2Sq f ≤ 1 := by nlinarith
  have hprod_pos : 0 < m ^ 2 * l2Sq f := by positivity
  rw [le_div_iff₀ hprod_pos]
  unfold J
  nlinarith [l2Sq_nonneg (conv f f)]

/-- Continuity + a.e. equality with an even `(0, ∞)`-antitone function implies symmetric decreasing
everywhere on `ℝ` (including at `0`). -/
lemma symmDecr_of_cont_ae_Ioi {p q : ℝ → ℝ} (hp_even : IsEvenFn p) (hp_anti : AntitoneOn p (Ioi 0))
    (hqc : Continuous q) (hae : p =ᵐ[volume] q) : IsSymmDecr q := by
  constructor
  · intro x
    have hae_even : (fun y => q (-y)) =ᵐ[volume] q := by
      have hneg : (fun y => p (-y)) =ᵐ[volume] (fun y => q (-y)) :=
        (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp hae
      filter_upwards [hneg, hae] with y hy1 hy2
      rw [← hy1, hp_even y, hy2]
    have heq_fn : (fun y => q (-y)) = q :=
      (Continuous.ae_eq_iff_eq volume (hqc.comp continuous_neg) hqc).mp hae_even
    exact congr_fun heq_fn x
  · intro x hx y hy hxy
    by_contra hlt; push Not at hlt
    have hxy_lt : x < y := lt_of_le_of_ne hxy (fun heq => by subst heq; linarith)
    set ε := (q y - q x) / 3
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuous_iff.mp hqc x ε hε
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuous_iff.mp hqc y ε hε
    let δ := min (min δ₁ δ₂) ((y - x) / 2)
    have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by linarith)
    have hexists_eq : ∀ a : ℝ, ∃ z ∈ Ioo a (a + δ), p z = q z := by
      intro a
      by_contra hnone; push Not at hnone
      have hsub : Ioo a (a + δ) ⊆ {z : ℝ | p z ≠ q z} := fun z hz => hnone z hz
      have h0 : volume (Ioo a (a + δ)) = 0 := measure_mono_null hsub (ae_iff.mp hae)
      rw [Real.volume_Ioo] at h0
      have hpos : (0 : ENNReal) < ENNReal.ofReal (a + δ - a) := ENNReal.ofReal_pos.mpr (by linarith)
      rw [h0] at hpos; exact lt_irrefl 0 hpos
    obtain ⟨u, hu_mem, hu_eq⟩ := hexists_eq x
    obtain ⟨v, hv_mem, hv_eq⟩ := hexists_eq y
    have hδ_le1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_le2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_le3 : δ ≤ (y - x) / 2 := min_le_right _ _
    have hu_dist : dist u x < δ₁ := by
      rw [Real.dist_eq, abs_of_pos (by linarith [hu_mem.1])]; linarith [hu_mem.2]
    have hv_dist : dist v y < δ₂ := by
      rw [Real.dist_eq, abs_of_pos (by linarith [hv_mem.1])]; linarith [hv_mem.2]
    have hqu := h1 u hu_dist
    have hqv := h2 v hv_dist
    rw [Real.dist_eq, abs_lt] at hqu hqv
    have huv : u ≤ v := by linarith [hu_mem.2, hv_mem.1]
    have hp_anti' : p v ≤ p u :=
      hp_anti (Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hx, hu_mem.1]))
              (Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hy, hv_mem.1])) huv
    rw [hu_eq, hv_eq] at hp_anti'
    dsimp [ε] at hqu hqv
    linarith

/-- Continuity + a.e. equality with a symmetric decreasing function implies symmetric decreasing
everywhere. -/
lemma symmDecr_of_cont_ae {p q : ℝ → ℝ} (hp : IsSymmDecr p) (hqc : Continuous q)
    (hae : p =ᵐ[volume] q) : IsSymmDecr q :=
  symmDecr_of_cont_ae_Ioi hp.1 (hp.2.mono Ioi_subset_Ici_self) hqc hae

private lemma l2Sq_congr_ae {f₁ f₂ : ℝ → ℝ} (hf : f₁ =ᵐ[volume] f₂) : l2Sq f₁ = l2Sq f₂ := by
  unfold l2Sq
  exact integral_congr_ae (hf.mono fun x hx => by dsimp only; rw [hx])

private lemma conv_congr_ae {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) : conv f₁ g₁ = conv f₂ g₂ := by
  ext x; unfold conv
  have hgsub := (measurePreserving_sub_left_vol x).quasiMeasurePreserving.ae_eq_comp hg
  exact integral_congr_ae (hf.mp (hgsub.mono fun y hy1 hy2 => by
    simp only [Function.comp_apply] at hy1; dsimp only; rw [hy1, hy2]))

private lemma integral_pos_of_l2Sq_conv_pos {F G : ℝ → ℝ}
    (hF_int : Integrable F volume) (hF_nn : ∀ x, 0 ≤ F x)
    (hM_pos : 0 < l2Sq (conv F G)) : 0 < ∫ x, F x := by
  by_contra hle; push Not at hle
  have h0 : ∫ x, F x = 0 := le_antisymm hle (integral_nonneg hF_nn)
  have hae : F =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hF_nn hF_int).mp h0
  have hconv0 : conv F G = 0 := by
    ext x; unfold conv
    have : (fun y => F y * G (x - y)) =ᵐ[volume] 0 :=
      hae.mono fun y hy => by dsimp only at hy ⊢; rw [hy, Pi.zero_apply, zero_mul]
    rw [integral_congr_ae this]; simp
  rw [hconv0] at hM_pos
  have : l2Sq (0 : ℝ → ℝ) = 0 := by unfold l2Sq; simp
  linarith

private lemma l2Sq_pos_of_l2Sq_conv_pos {F G : ℝ → ℝ}
    (hF_l2 : HasFiniteL2 F) (hM_pos : 0 < l2Sq (conv F G)) : 0 < l2Sq F := by
  by_contra hle; push Not at hle
  have h0 : l2Sq F = 0 := le_antisymm hle (l2Sq_nonneg F)
  have hae_sq : (fun x => F x ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hF_l2.integrable_sq).mp h0
  have hae : F =ᵐ[volume] 0 := hae_sq.mono fun x hx => sq_eq_zero_iff.mp hx
  have hconv0 : conv F G = 0 := by
    ext x; unfold conv
    have : (fun y => F y * G (x - y)) =ᵐ[volume] 0 :=
      hae.mono fun y hy => by dsimp only at hy ⊢; rw [hy, Pi.zero_apply, zero_mul]
    rw [integral_congr_ae this]; simp
  rw [hconv0] at hM_pos
  have : l2Sq (0 : ℝ → ℝ) = 0 := by unfold l2Sq; simp
  linarith

/-- **Direct Helly–Young–Fatou compactness for Lemma 1(b)**:
From `RieszRearrangement` alone, there exist even, `(0, ∞)`-antitone densities `(f₀, g₀)`
attaining `cStar`. -/
theorem attains_cStar_of_riesz (riesz : RieszRearrangement) :
    ∃ f g : ℝ → ℝ,
      IsDensity f ∧ HasFiniteL2 f ∧ IsEvenFn f ∧ AntitoneOn f (Ioi 0) ∧
      IsDensity g ∧ HasFiniteL2 g ∧ IsEvenFn g ∧ AntitoneOn g (Ioi 0) ∧
      Phi f g = cStar ∧
      (∀ f' g', IsDensity f' → HasFiniteL2 f' → IsDensity g' → HasFiniteL2 g' →
        Phi f g ≤ Phi f' g') := by
  let S : Set ℝ := {r : ℝ | ∃ f g, IsDensity f ∧ HasFiniteL2 f ∧ IsDensity g ∧ HasFiniteL2 g ∧ r = Phi f g}
  have hS_ne : S.Nonempty :=
    ⟨Phi tentDensity tentDensity, tentDensity, tentDensity,
     isDensity_tent, hasFiniteL2_tent, isDensity_tent, hasFiniteL2_tent, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨0, fun r hr => ?_⟩
    rcases hr with ⟨f, g, _, _, _, _, rfl⟩
    unfold Phi; positivity
  have hcStar_le : ∀ f' g', IsDensity f' → HasFiniteL2 f' → IsDensity g' → HasFiniteL2 g' →
      cStar ≤ Phi f' g' := fun f' g' hf' hf2' hg' hg2' =>
    csInf_le hS_bdd ⟨f', g', hf', hf2', hg', hg2', rfl⟩
  -- Pick `θ = (1 + cStar) / 2 < 1` and a minimizing sequence with `Phi f_n g_n < min θ (cStar + 1/(n+1))`
  set θ := (1 + cStar) / 2
  have hθ_lt : θ < 1 := by dsimp [θ]; linarith [cStar_lt_one]
  have hθ_gt : cStar < θ := by dsimp [θ]; linarith [cStar_lt_one]
  have hcStar_ge_half : (1 / 2 : ℝ) ≤ cStar := by
    refine le_csInf hS_ne ?_
    rintro r ⟨f, g, hf, hf2, hg, hg2, rfl⟩
    exact (half_le_max_sq_div (l2Sq f) (l2Sq g) (l2Sq_pos_of_isDensity hf hf2) (l2Sq_pos_of_isDensity hg hg2)).trans
      (Phi_ge_max_sq_div hf hf2 hg hg2 (l2Sq_conv_pos_of_isDensity hf hg hg2))
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith
  -- Choose normalized symmetric decreasing minimizing sequence `(f_n, g_n)` with `U_n + V_n = 2`
  have hex_seq : ∀ n : ℕ, ∃ f g : ℝ → ℝ,
      IsDensity f ∧ HasFiniteL2 f ∧ IsSymmDecrOffZero f ∧
      IsDensity g ∧ HasFiniteL2 g ∧ IsSymmDecrOffZero g ∧
      l2Sq f + l2Sq g = 2 ∧
      Phi f g < min θ (cStar + 1 / ((n : ℝ) + 1)) := by
    intro n
    have hlt : cStar < min θ (cStar + 1 / ((n : ℝ) + 1)) :=
      lt_min hθ_gt (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    obtain ⟨r, ⟨f₁, g₁, hf₁, hf₁2, hg₁, hg₁2, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt
    -- Rearrange via Lemma 1(a)
    obtain ⟨_, hPhi_rearr, _⟩ := lemma1_a_rearrangement riesz hf₁ hf₁2 hg₁ hg₁2
    let f₂ := riesz.rearr f₁
    let g₂ := riesz.rearr g₁
    have hf₂ := riesz.rearr_density hf₁; have hf₂2 := riesz.rearr_l2 hf₁2; have hf₂_sd := riesz.rearr_symmDecr hf₁
    have hg₂ := riesz.rearr_density hg₁; have hg₂2 := riesz.rearr_l2 hg₁2; have hg₂_sd := riesz.rearr_symmDecr hg₁
    -- Dilate both by `s = 2 / (l2Sq f₂ + l2Sq g₂)` so `l2Sq f + l2Sq g = 2`
    have hU2 : 0 < l2Sq f₂ := l2Sq_pos_of_isDensity hf₂ hf₂2
    have hV2 : 0 < l2Sq g₂ := l2Sq_pos_of_isDensity hg₂ hg₂2
    set s := 2 / (l2Sq f₂ + l2Sq g₂)
    have hs : 0 < s := by positivity
    refine ⟨dilate s f₂, dilate s g₂,
            isDensity_dilate hs hf₂, hasFiniteL2_dilate hs hf₂2, ?_,
            isDensity_dilate hs hg₂, hasFiniteL2_dilate hs hg₂2, ?_, ?_, ?_⟩
    · refine ⟨fun x => by unfold dilate; rw [mul_neg]; dsimp [f₂]; rw [hf₂_sd.1], fun x hx y hy hxy => ?_⟩
      unfold dilate
      exact mul_le_mul_of_nonneg_left
        (hf₂_sd.2 (Set.mem_Ioi.mpr (mul_pos hs (Set.mem_Ioi.mp hx)))
                  (Set.mem_Ioi.mpr (mul_pos hs (Set.mem_Ioi.mp hy)))
                  (mul_le_mul_of_nonneg_left hxy hs.le)) hs.le
    · refine ⟨fun x => by unfold dilate; rw [mul_neg]; dsimp [g₂]; rw [hg₂_sd.1], fun x hx y hy hxy => ?_⟩
      unfold dilate
      exact mul_le_mul_of_nonneg_left
        (hg₂_sd.2 (Set.mem_Ioi.mpr (mul_pos hs (Set.mem_Ioi.mp hx)))
                  (Set.mem_Ioi.mpr (mul_pos hs (Set.mem_Ioi.mp hy)))
                  (mul_le_mul_of_nonneg_left hxy hs.le)) hs.le
    · rw [l2Sq_dilate hs, l2Sq_dilate hs]; dsimp [s]
      field_simp [(show l2Sq f₂ + l2Sq g₂ ≠ 0 by linarith)]
    · rw [Phi_dilate hs f₂ g₂]; exact hPhi_rearr.trans_lt hr_lt
  choose fseq gseq hf_d hf_l2 hf_sd hg_d hg_l2 hg_sd hsum2 hPhi_lt using hex_seq
  -- Uniform lower bound `δ ≤ U_n, V_n ≤ 2`
  set δ := Real.sqrt ((1 - θ) / θ)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos (by linarith) hθ_pos)
  have hUV_bounds : ∀ n, l2Sq (fseq n) ∈ Icc δ 2 ∧ l2Sq (gseq n) ∈ Icc δ 2 := by
    intro n
    set Un := l2Sq (fseq n); set Vn := l2Sq (gseq n)
    have hUpos : 0 < Un := l2Sq_pos_of_isDensity (hf_d n) (hf_l2 n)
    have hVpos : 0 < Vn := l2Sq_pos_of_isDensity (hg_d n) (hg_l2 n)
    have hle2U : Un ≤ 2 := by linarith [hsum2 n]
    have hle2V : Vn ≤ 2 := by linarith [hsum2 n]
    have hmax := Phi_ge_max_sq_div (hf_d n) (hf_l2 n) (hg_d n) (hg_l2 n)
      (l2Sq_conv_pos_of_isDensity (hf_d n) (hg_d n) (hg_l2 n))
    have hltθ : max Un Vn ^ 2 / (Un ^ 2 + Vn ^ 2) ≤ θ :=
      hmax.trans ((hPhi_lt n).le.trans (min_le_left _ _))
    have hmul : max Un Vn ^ 2 ≤ θ * (Un ^ 2 + Vn ^ 2) :=
      (div_le_iff₀ (by positivity)).mp hltθ
    have hδ_sq : δ ^ 2 = (1 - θ) / θ := Real.sq_sqrt (div_nonneg (by linarith) hθ_pos.le)
    have hgeU : δ ≤ Un := by
      rcases le_total Un Vn with hUV | hVU
      · have hVn1 : 1 ≤ Vn := by linarith [hsum2 n]
        rw [max_eq_right hUV] at hmul
        have h1 : (1 - θ) * Vn ^ 2 ≤ θ * Un ^ 2 := by linarith
        have hVn_sq : 1 ≤ Vn ^ 2 := by nlinarith
        have h2 : 1 - θ ≤ θ * Un ^ 2 := by nlinarith [hθ_lt]
        have h3 : δ ^ 2 ≤ Un ^ 2 := by rw [hδ_sq, div_le_iff₀ hθ_pos]; linarith
        nlinarith [hδ_pos]
      · have hUn1 : 1 ≤ Un := by linarith [hsum2 n]
        have hδ1 : δ ≤ 1 := by
          have : (1 - θ) / θ ≤ 1 := by rw [div_le_one hθ_pos]; dsimp [θ]; linarith [hcStar_ge_half]
          calc δ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt this
            _ = 1 := Real.sqrt_one
        linarith
    have hgeV : δ ≤ Vn := by
      rcases le_total Vn Un with hVU | hUV
      · have hUn1 : 1 ≤ Un := by linarith [hsum2 n]
        rw [max_eq_left hVU] at hmul
        have h1 : (1 - θ) * Un ^ 2 ≤ θ * Vn ^ 2 := by linarith
        have hUn_sq : 1 ≤ Un ^ 2 := by nlinarith
        have h2 : 1 - θ ≤ θ * Vn ^ 2 := by nlinarith [hθ_lt]
        have h3 : δ ^ 2 ≤ Vn ^ 2 := by rw [hδ_sq, div_le_iff₀ hθ_pos]; linarith
        nlinarith [hδ_pos]
      · have hVn1 : 1 ≤ Vn := by linarith [hsum2 n]
        have hδ1 : δ ≤ 1 := by
          have : (1 - θ) / θ ≤ 1 := by rw [div_le_one hθ_pos]; dsimp [θ]; linarith [hcStar_ge_half]
          calc δ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt this
            _ = 1 := Real.sqrt_one
        linarith
    exact ⟨⟨hgeU, hle2U⟩, ⟨hgeV, hle2V⟩⟩
  -- Helly selection for `fseq`, then for `gseq ∘ φ₁`, then compact subsequence for `(U, V)`
  obtain ⟨φ₁, F, hφ₁, hF_even, hF_anti, hF_nn, hF_dom, hF_ae⟩ :=
    helly_symmDecr_subseq (fun n => (hf_sd n).1) (fun n => (hf_sd n).2)
      (fun n => (hf_d n).2.1) (fun n x hx => symmDecr_domination (hf_d n) (hf_l2 n) (hf_sd n) (hUV_bounds n).1.2 hx)
  obtain ⟨φ₂, G, hφ₂, hG_even, hG_anti, hG_nn, hG_dom, hG_ae⟩ :=
    helly_symmDecr_subseq (fun k => (hg_sd (φ₁ k)).1) (fun k => (hg_sd (φ₁ k)).2)
      (fun k => (hg_d (φ₁ k)).2.1)
      (fun k x hx => symmDecr_domination (hg_d (φ₁ k)) (hg_l2 (φ₁ k)) (hg_sd (φ₁ k)) (hUV_bounds (φ₁ k)).2.2 hx)
  obtain ⟨U₀, hU₀_mem, φ₃, hφ₃, hU_tend⟩ :=
    isCompact_Icc.tendsto_subseq (x := fun k => l2Sq (fseq (φ₁ (φ₂ k))))
      (fun k => (hUV_bounds (φ₁ (φ₂ k))).1)
  let φ : ℕ → ℕ := fun k => φ₁ (φ₂ (φ₃ k))
  have hφ_mono : StrictMono φ := hφ₁.comp (hφ₂.comp hφ₃)
  set V₀ := 2 - U₀
  have hV_tend : Tendsto (fun k => l2Sq (gseq (φ k))) atTop (nhds V₀) := by
    have heq : (fun k => l2Sq (gseq (φ k))) = fun k => 2 - l2Sq (fseq (φ k)) := by
      ext k; linarith [hsum2 (φ k)]
    rw [heq]
    exact tendsto_const_nhds.sub hU_tend
  have hV₀_mem : V₀ ∈ Icc δ 2 := by
    exact isClosed_Icc.mem_of_tendsto hV_tend (Eventually.of_forall fun k => (hUV_bounds (φ k)).2)
  have hU₀_pos : 0 < U₀ := hδ_pos.trans_le hU₀_mem.1
  have hV₀_pos : 0 < V₀ := hδ_pos.trans_le hV₀_mem.1
  have hF_ae' : ∀ᵐ x : ℝ, Tendsto (fun k => fseq (φ k) x) atTop (nhds (F x)) :=
    hF_ae.mono fun x hx => hx.comp (hφ₂.comp hφ₃).tendsto_atTop
  have hG_ae' : ∀ᵐ x : ℝ, Tendsto (fun k => gseq (φ k) x) atTop (nhds (G x)) :=
    hG_ae.mono fun x hx => hx.comp hφ₃.tendsto_atTop
  have hF_m : AEStronglyMeasurable F volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hf_d (φ k)).1) hF_ae'
  have hG_m : AEStronglyMeasurable G volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hg_d (φ k)).1) hG_ae'
  -- `L²` convergence of convolutions via Young `(4/3, 4/3; 2)` + DCT
  have ⟨hFG_l2, hM_tend⟩ := l2Sq_conv_tendsto_of_ae_tendsto
    (fun k => (hf_d (φ k)).1) (fun k => (hg_d (φ k)).1) hF_m hG_m
    (fun k => (hf_d (φ k)).2.1) (fun k => (hg_d (φ k)).2.1) hF_nn hG_nn
    (fun k x hx => symmDecr_domination (hf_d (φ k)) (hf_l2 (φ k)) (hf_sd (φ k)) (hUV_bounds (φ k)).1.2 hx)
    (fun k x hx => symmDecr_domination (hg_d (φ k)) (hg_l2 (φ k)) (hg_sd (φ k)) (hUV_bounds (φ k)).2.2 hx)
    hF_dom hG_dom hF_ae' hG_ae'
  -- `Phi (fseq (φ k)) (gseq (φ k)) → cStar`
  have hPhi_tend : Tendsto (fun k => Phi (fseq (φ k)) (gseq (φ k))) atTop (nhds cStar) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun k => hcStar_le _ _ (hf_d (φ k)) (hf_l2 (φ k)) (hg_d (φ k)) (hg_l2 (φ k)))
      (fun k => (hPhi_lt (φ k)).le.trans (min_le_right _ _))
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
    simpa using tendsto_const_nhds.add hinv
  -- Show `M := l2Sq (conv F G) > 0`
  have hM_pos : 0 < l2Sq (conv F G) := by
    have hM_lb : ∀ k, δ / Real.sqrt (2 * θ) ≤ l2Sq (conv (fseq (φ k)) (gseq (φ k))) := by
      intro k
      have hphi_le : Phi (fseq (φ k)) (gseq (φ k)) ≤ θ :=
        (hPhi_lt (φ k)).le.trans (min_le_left _ _)
      unfold Phi at hphi_le
      have hUk : δ ≤ l2Sq (fseq (φ k)) := (hUV_bounds (φ k)).1.1
      have hVk : δ ≤ l2Sq (gseq (φ k)) := (hUV_bounds (φ k)).2.1
      have hMk : 0 < l2Sq (conv (fseq (φ k)) (gseq (φ k))) :=
        l2Sq_conv_pos_of_isDensity (hf_d (φ k)) (hg_d (φ k)) (hg_l2 (φ k))
      have hsum_le : (l2Sq (fseq (φ k)))⁻¹ ^ 2 + (l2Sq (gseq (φ k)))⁻¹ ^ 2 ≤ 2 / δ ^ 2 := by
        have h1 : (l2Sq (fseq (φ k)))⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ_pos hUk
        have h2 : (l2Sq (gseq (φ k)))⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ_pos hVk
        have h1sq : (l2Sq (fseq (φ k)))⁻¹ ^ 2 ≤ δ⁻¹ ^ 2 := by nlinarith [inv_nonneg.mpr (hδ_pos.trans_le hUk).le]
        have h2sq : (l2Sq (gseq (φ k)))⁻¹ ^ 2 ≤ δ⁻¹ ^ 2 := by nlinarith [inv_nonneg.mpr (hδ_pos.trans_le hVk).le]
        rw [div_eq_mul_inv, ← inv_pow]; linarith
      have hden_pos : 0 < l2Sq (conv (fseq (φ k)) (gseq (φ k))) ^ 2 *
          ((l2Sq (fseq (φ k)))⁻¹ ^ 2 + (l2Sq (gseq (φ k)))⁻¹ ^ 2) := by
        have : 0 < (l2Sq (fseq (φ k)))⁻¹ ^ 2 + (l2Sq (gseq (φ k)))⁻¹ ^ 2 := by
          have : 0 < l2Sq (fseq (φ k)) := hδ_pos.trans_le hUk
          positivity
        positivity
      have h1 : 1 ≤ θ * (l2Sq (conv (fseq (φ k)) (gseq (φ k))) ^ 2 *
          ((l2Sq (fseq (φ k)))⁻¹ ^ 2 + (l2Sq (gseq (φ k)))⁻¹ ^ 2)) := by
        rwa [div_le_iff₀ hden_pos] at hphi_le
      have h2 : 1 ≤ θ * (l2Sq (conv (fseq (φ k)) (gseq (φ k))) ^ 2 * (2 / δ ^ 2)) :=
        h1.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)) hθ_pos.le)
      have h3 : (δ / Real.sqrt (2 * θ)) ^ 2 ≤ l2Sq (conv (fseq (φ k)) (gseq (φ k))) ^ 2 := by
        have hsq2 : Real.sqrt (2 * θ) ^ 2 = 2 * θ := Real.sq_sqrt (by positivity)
        rw [div_pow, hsq2, div_le_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right h2 (sq_nonneg δ)
        have hsimp : θ * (l2Sq (conv (fseq (φ k)) (gseq (φ k))) ^ 2 * (2 / δ ^ 2)) * δ ^ 2 =
            l2Sq (conv (fseq (φ k)) (gseq (φ k))) ^ 2 * (2 * θ) := by
          field_simp [hδ_pos.ne']
        linarith only [hmul, hsimp]
      nlinarith [div_pos hδ_pos (Real.sqrt_pos.mpr (by positivity : 0 < 2 * θ))]
    have hge := ge_of_tendsto hM_tend (Eventually.of_forall hM_lb)
    exact lt_of_lt_of_le (div_pos hδ_pos (Real.sqrt_pos.mpr (by positivity))) hge
  -- Identify `cStar = 1 / (M² (U₀⁻² + V₀⁻²))`
  have hcStar_eq_lim : 1 / (l2Sq (conv F G) ^ 2 * (U₀⁻¹ ^ 2 + V₀⁻¹ ^ 2)) = cStar := by
    have hPhi_lim : Tendsto (fun k => Phi (fseq (φ k)) (gseq (φ k))) atTop
        (nhds (1 / (l2Sq (conv F G) ^ 2 * (U₀⁻¹ ^ 2 + V₀⁻¹ ^ 2)))) := by
      unfold Phi
      have hden_ne : l2Sq (conv F G) ^ 2 * (U₀⁻¹ ^ 2 + V₀⁻¹ ^ 2) ≠ 0 := by positivity
      exact tendsto_const_nhds.div
        ((hM_tend.pow 2).mul (((hU_tend.inv₀ hU₀_pos.ne').pow 2).add ((hV_tend.inv₀ hV₀_pos.ne').pow 2)))
        hden_ne
    exact tendsto_nhds_unique hPhi_lim hPhi_tend
  -- Fatou for `L¹` and `L²`
  obtain ⟨hF_int, hF_int_le⟩ := fatou_integral_le (fun k => (hf_d (φ k)).2.2.1) hF_m
    (fun k => (hf_d (φ k)).2.1) hF_nn hF_ae' (fun k => (hf_d (φ k)).2.2.2.le) zero_le_one
  obtain ⟨hG_int, hG_int_le⟩ := fatou_integral_le (fun k => (hg_d (φ k)).2.2.1) hG_m
    (fun k => (hg_d (φ k)).2.1) hG_nn hG_ae' (fun k => (hg_d (φ k)).2.2.2.le) zero_le_one
  obtain ⟨hF_l2, hF_l2_le⟩ := fatou_l2Sq_le (fun k => hf_l2 (φ k)) hF_m hF_ae'
    (fun _ => le_rfl) hU_tend hU₀_pos.le
  obtain ⟨hG_l2, hG_l2_le⟩ := fatou_l2Sq_le (fun k => hg_l2 (φ k)) hG_m hG_ae'
    (fun _ => le_rfl) hV_tend hV₀_pos.le
  -- Positivity of `∫ F`, `∫ G`, `l2Sq F`, `l2Sq G`
  have hmf_pos : 0 < ∫ x, F x := integral_pos_of_l2Sq_conv_pos hF_int hF_nn hM_pos
  have hmg_pos : 0 < ∫ x, G x :=
    integral_pos_of_l2Sq_conv_pos hG_int hG_nn (by rw [conv_comm]; exact hM_pos)
  have hF_sq_pos : 0 < l2Sq F := l2Sq_pos_of_l2Sq_conv_pos hF_l2 hM_pos
  have hG_sq_pos : 0 < l2Sq G := l2Sq_pos_of_l2Sq_conv_pos hG_l2 (by rw [conv_comm]; exact hM_pos)
  -- Mass restoration via `lemma1_b_mass_restoration`!
  set mf := ∫ x, F x; set mg := ∫ x, G x
  let fhat := fun x => F x / mf
  let ghat := fun x => G x / mg
  have hfhat_d : IsDensity fhat := by
    refine ⟨(hF_int.div_const mf).aestronglyMeasurable, fun x => div_nonneg (hF_nn x) hmf_pos.le, hF_int.div_const mf, ?_⟩
    rw [integral_div, div_self hmf_pos.ne']
  have hghat_d : IsDensity ghat := by
    refine ⟨(hG_int.div_const mg).aestronglyMeasurable, fun x => div_nonneg (hG_nn x) hmg_pos.le, hG_int.div_const mg, ?_⟩
    rw [integral_div, div_self hmg_pos.ne']
  have hfhat_l2 : HasFiniteL2 fhat := by
    have : fhat = fun x => mf⁻¹ * F x := by ext x; exact div_eq_inv_mul _ _
    rw [this]; exact hasFiniteL2_fun_const_mul _ hF_l2
  have hghat_l2 : HasFiniteL2 ghat := by
    have : ghat = fun x => mg⁻¹ * G x := by ext x; exact div_eq_inv_mul _ _
    rw [this]; exact hasFiniteL2_fun_const_mul _ hG_l2
  have hPhi_rest : Phi fhat ghat ≤ cStar := by
    rw [← hcStar_eq_lim]
    exact lemma1_b_mass_restoration hF_l2 hG_l2 hmf_pos hF_int_le hmg_pos hG_int_le
      hF_l2_le hG_l2_le hF_sq_pos hG_sq_pos hM_pos
  have hPhi_eq : Phi fhat ghat = cStar :=
    le_antisymm hPhi_rest (hcStar_le fhat ghat hfhat_d hfhat_l2 hghat_d hghat_l2)
  refine ⟨fhat, ghat, hfhat_d, hfhat_l2, fun x => by dsimp [fhat]; rw [hF_even x],
          fun x hx y hy hxy => div_le_div_of_nonneg_right (hF_anti hx hy hxy) hmf_pos.le,
          hghat_d, hghat_l2, fun x => by dsimp [ghat]; rw [hG_even x],
          fun x hx y hy hxy => div_le_div_of_nonneg_right (hG_anti hx hy hxy) hmg_pos.le,
          hPhi_eq, fun f' g' hf' hf2' hg' hg2' => hPhi_eq ▸ hcStar_le f' g' hf' hf2' hg' hg2'⟩

/-- **Direct Helly–Young–Fatou compactness for Lemma 1(c)**:
From `RieszRearrangement` alone, there exists an even, `(0, ∞)`-antitone density `u₀` with
`l2Sq u₀ = 1` and `J u₀ = jConst` maximizing `J q / l2Sq q`. -/
theorem attains_jConst_of_riesz (riesz : RieszRearrangement) :
    ∃ u : ℝ → ℝ,
      IsDensity u ∧ HasFiniteL2 u ∧ IsEvenFn u ∧ AntitoneOn u (Ioi 0) ∧ l2Sq u = 1 ∧
      J u = jConst ∧
      (∀ q, IsDensity q → HasFiniteL2 q → 0 < l2Sq q → J q / l2Sq q ≤ J u) := by
  let S : Set ℝ := {r : ℝ | ∃ f, IsDensity f ∧ HasFiniteL2 f ∧ 0 < l2Sq f ∧ r = J f / l2Sq f}
  have hS_ne : S.Nonempty :=
    ⟨J tentDensity / l2Sq tentDensity, tentDensity, isDensity_tent, hasFiniteL2_tent,
     by rw [l2Sq_tent]; norm_num, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨1, fun r hr => ?_⟩
    rcases hr with ⟨f, hf, hf2, hpos, rfl⟩
    rw [div_le_one hpos]
    exact (l2Sq_conv_le_min hf hf2 hf hf2).trans (min_le_left _ _)
  have hj_ge : ∀ q, IsDensity q → HasFiniteL2 q → 0 < l2Sq q → J q / l2Sq q ≤ jConst :=
    fun q hq hq2 hpos => le_csSup hS_bdd ⟨q, hq, hq2, hpos, rfl⟩
  have hj_pos : 0 < jConst := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 99 / 140) jConst_ge_tent
  -- Maximizing sequence of symmetric decreasing densities with `l2Sq q_n = 1`
  have hex_seq : ∀ n : ℕ, ∃ q : ℝ → ℝ,
      IsDensity q ∧ HasFiniteL2 q ∧ IsSymmDecrOffZero q ∧ l2Sq q = 1 ∧
      jConst - 1 / ((n : ℝ) + 1) < J q := by
    intro n
    have hlt : jConst - 1 / ((n : ℝ) + 1) < jConst := by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨r, ⟨q₁, hq₁, hq₁2, hq₁_pos, rfl⟩, hr_gt⟩ := exists_lt_of_lt_csSup hS_ne hlt
    obtain ⟨_, _, hJ_rearr⟩ := lemma1_a_rearrangement riesz hq₁ hq₁2 hq₁ hq₁2
    let q₂ := riesz.rearr q₁
    have hq₂ := riesz.rearr_density hq₁; have hq₂2 := riesz.rearr_l2 hq₁2; have hq₂_sd := riesz.rearr_symmDecr hq₁
    have hq₂_sq : l2Sq q₂ = l2Sq q₁ := riesz.rearr_l2Sq hq₁2
    set s := (l2Sq q₂)⁻¹
    have hs : 0 < s := inv_pos.mpr (hq₂_sq.symm ▸ hq₁_pos)
    refine ⟨dilate s q₂, isDensity_dilate hs hq₂, hasFiniteL2_dilate hs hq₂2, ?_, ?_, ?_⟩
    · refine ⟨fun x => by unfold dilate; rw [mul_neg]; dsimp [q₂]; rw [hq₂_sd.1], fun x hx y hy hxy => ?_⟩
      unfold dilate
      exact mul_le_mul_of_nonneg_left
        (hq₂_sd.2 (Set.mem_Ioi.mpr (mul_pos hs (Set.mem_Ioi.mp hx)))
                  (Set.mem_Ioi.mpr (mul_pos hs (Set.mem_Ioi.mp hy)))
                  (mul_le_mul_of_nonneg_left hxy hs.le)) hs.le
    · rw [l2Sq_dilate hs]; dsimp [s]; exact inv_mul_cancel₀ (hq₂_sq.symm ▸ hq₁_pos).ne'
    · rw [J_dilate hs q₂]; dsimp [s]; rw [inv_mul_eq_div, hq₂_sq]
      exact hr_gt.trans_le (div_le_div_of_nonneg_right hJ_rearr hq₁_pos.le)
  choose qseq hq_d hq_l2 hq_sd hq_sq hJ_gt using hex_seq
  obtain ⟨φ, F, hφ_mono, hF_even, hF_anti, hF_nn, hF_dom, hF_ae⟩ :=
    helly_symmDecr_subseq (fun n => (hq_sd n).1) (fun n => (hq_sd n).2)
      (fun n => (hq_d n).2.1)
      (fun n x hx => symmDecr_domination (hq_d n) (hq_l2 n) (hq_sd n) (by linarith [hq_sq n]) hx)
  have hF_m : AEStronglyMeasurable F volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hq_d (φ k)).1) hF_ae
  have ⟨hFF_l2, hJ_tend⟩ := l2Sq_conv_tendsto_of_ae_tendsto
    (fun k => (hq_d (φ k)).1) (fun k => (hq_d (φ k)).1) hF_m hF_m
    (fun k => (hq_d (φ k)).2.1) (fun k => (hq_d (φ k)).2.1) hF_nn hF_nn
    (fun k x hx => symmDecr_domination (hq_d (φ k)) (hq_l2 (φ k)) (hq_sd (φ k)) (by linarith [hq_sq (φ k)]) hx)
    (fun k x hx => symmDecr_domination (hq_d (φ k)) (hq_l2 (φ k)) (hq_sd (φ k)) (by linarith [hq_sq (φ k)]) hx)
    hF_dom hF_dom hF_ae hF_ae
  have hJ_seq_tend : Tendsto (fun k => J (qseq (φ k))) atTop (nhds jConst) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun k => (hJ_gt (φ k)).le)
      (fun k => by
        have h := hj_ge (qseq (φ k)) (hq_d (φ k)) (hq_l2 (φ k)) (by linarith [hq_sq (φ k)])
        rwa [hq_sq (φ k), div_one] at h)
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
    simpa using tendsto_const_nhds.sub hinv
  have hJF_eq : J F = jConst := tendsto_nhds_unique hJ_tend hJ_seq_tend
  have hJF_pos : 0 < l2Sq (conv F F) := by change 0 < J F; linarith
  -- Fatou for `L¹` and `L²`
  obtain ⟨hF_int, hF_int_le⟩ := fatou_integral_le (fun k => (hq_d (φ k)).2.2.1) hF_m
    (fun k => (hq_d (φ k)).2.1) hF_nn hF_ae (fun k => (hq_d (φ k)).2.2.2.le) zero_le_one
  obtain ⟨hF_l2, hF_l2_le⟩ := fatou_l2Sq_le (fun k => hq_l2 (φ k)) hF_m hF_ae
    (fun k => (hq_sq (φ k)).le) tendsto_const_nhds zero_le_one
  have hm_pos : 0 < ∫ x, F x := integral_pos_of_l2Sq_conv_pos hF_int hF_nn hJF_pos
  have hF_sq_pos : 0 < l2Sq F := l2Sq_pos_of_l2Sq_conv_pos hF_l2 hJF_pos
  -- Mass restoration via `lemma1_c_mass_restoration`, then dilate to `l2Sq = 1`
  set m := ∫ x, F x
  let uhat := fun x => F x / m
  have huhat_d : IsDensity uhat := by
    refine ⟨(hF_int.div_const m).aestronglyMeasurable, fun x => div_nonneg (hF_nn x) hm_pos.le, hF_int.div_const m, ?_⟩
    rw [integral_div, div_self hm_pos.ne']
  have huhat_l2 : HasFiniteL2 uhat := by
    have : uhat = fun x => m⁻¹ * F x := by ext x; exact div_eq_inv_mul _ _
    rw [this]; exact hasFiniteL2_fun_const_mul _ hF_l2
  have huhat_sq_pos : 0 < l2Sq uhat := l2Sq_pos_of_isDensity huhat_d huhat_l2
  have hrest : jConst ≤ J uhat / l2Sq uhat := by
    rw [← hJF_eq]; exact lemma1_c_mass_restoration hm_pos hF_int_le hF_sq_pos hF_l2_le
  have hJ_uhat : J uhat / l2Sq uhat = jConst :=
    le_antisymm (hj_ge uhat huhat_d huhat_l2 huhat_sq_pos) hrest
  set s := (l2Sq uhat)⁻¹
  have hs : 0 < s := inv_pos.mpr huhat_sq_pos
  let u := dilate s uhat
  have hu_d : IsDensity u := isDensity_dilate hs huhat_d
  have hu_l2 : HasFiniteL2 u := hasFiniteL2_dilate hs huhat_l2
  have hu_sq : l2Sq u = 1 := by rw [l2Sq_dilate hs]; dsimp [s]; exact inv_mul_cancel₀ huhat_sq_pos.ne'
  have hu_J : J u = jConst := by
    rw [J_dilate hs uhat]; dsimp [s]; rw [inv_mul_eq_div]; exact hJ_uhat
  refine ⟨u, hu_d, hu_l2, fun x => by unfold u dilate; rw [mul_neg]; dsimp [uhat]; rw [hF_even],
          fun x hx y hy hxy => by
            unfold u dilate
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right
                (hF_anti (Set.mem_Ioi.mpr (mul_pos hs (Set.mem_Ioi.mp hx)))
                         (Set.mem_Ioi.mpr (mul_pos hs (Set.mem_Ioi.mp hy)))
                         (mul_le_mul_of_nonneg_left hxy hs.le)) hm_pos.le) hs.le,
          hu_sq, hu_J, fun q hq hq2 hpos => hu_J ▸ hj_ge q hq hq2 hpos⟩

/-- **Lemma 1(b) (with continuous compactly supported EL version)**:
From `RieszRearrangement`, there exists a pair `(f, g)` of continuous, compactly supported,
symmetric decreasing densities attaining `cStar` and satisfying the Euler–Lagrange equations
(eq. (5)) everywhere. -/
theorem lemma1_b_attainment (riesz : RieszRearrangement) :
    ∃ f g : ℝ → ℝ,
      IsDensity f ∧ HasFiniteL2 f ∧ IsSymmDecr f ∧ Continuous f ∧ HasCompactSupport f ∧
      IsDensity g ∧ HasFiniteL2 g ∧ IsSymmDecr g ∧ Continuous g ∧ HasCompactSupport g ∧
      Phi f g = cStar ∧
      (∀ f' g', IsDensity f' → HasFiniteL2 f' → IsDensity g' → HasFiniteL2 g' →
        Phi f g ≤ Phi f' g') ∧
      (let U := l2Sq f; let V := l2Sq g; let M := l2Sq (conv f g); let ω := V ^ 2 / (U ^ 2 + V ^ 2)
       (∀ x, f x = (U / ω) * max 0 (conv (conv f g) g x / M - (1 - ω))) ∧
       (∀ x, g x = (V / (1 - ω)) * max 0 (conv (conv g f) f x / M - ω))) := by
  obtain ⟨f₀, g₀, hf₀, hf₀2, hf₀_even, hf₀_anti, hg₀, hg₀2, hg₀_even, hg₀_anti, hPhi0, hmin0⟩ :=
    attains_cStar_of_riesz riesz
  obtain ⟨hEL_f, hEL_g, hcont_f, hsupp_f, hcont_g, hsupp_g⟩ :=
    lemma2_a_EL hf₀ hf₀2 hf₀_even hg₀ hg₀2 hg₀_even hmin0
  set U := l2Sq f₀
  set V := l2Sq g₀
  set M := l2Sq (conv f₀ g₀)
  set ω := V ^ 2 / (U ^ 2 + V ^ 2)
  let f := fun x => (U / ω) * max 0 (conv (conv f₀ g₀) g₀ x / M - (1 - ω))
  let g := fun x => (V / (1 - ω)) * max 0 (conv (conv g₀ f₀) f₀ x / M - ω)
  have hf_ae : f₀ =ᵐ[volume] f := hEL_f
  have hg_ae : g₀ =ᵐ[volume] g := hEL_g
  have hU_pos : 0 < U := l2Sq_pos_of_isDensity hf₀ hf₀2
  have hV_pos : 0 < V := l2Sq_pos_of_isDensity hg₀ hg₀2
  have hω_pos : 0 < ω := by dsimp [ω]; positivity
  have h1mω_pos : 0 < 1 - ω := by dsimp [ω]; rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  have hf_dens : IsDensity f := by
    refine ⟨hcont_f.aestronglyMeasurable,
            fun x => mul_nonneg (div_nonneg hU_pos.le hω_pos.le) (le_max_left _ _),
            hf₀.2.2.1.congr hf_ae, ?_⟩
    rw [← integral_congr_ae hf_ae]; exact hf₀.2.2.2
  have hg_dens : IsDensity g := by
    refine ⟨hcont_g.aestronglyMeasurable,
            fun x => mul_nonneg (div_nonneg hV_pos.le h1mω_pos.le) (le_max_left _ _),
            hg₀.2.2.1.congr hg_ae, ?_⟩
    rw [← integral_congr_ae hg_ae]; exact hg₀.2.2.2
  have hf_l2 : HasFiniteL2 f := hf₀2.ae_eq hf_ae
  have hg_l2 : HasFiniteL2 g := hg₀2.ae_eq hg_ae
  have hf_sd : IsSymmDecr f := symmDecr_of_cont_ae_Ioi hf₀_even hf₀_anti hcont_f hf_ae
  have hg_sd : IsSymmDecr g := symmDecr_of_cont_ae_Ioi hg₀_even hg₀_anti hcont_g hg_ae
  have hU_eq : l2Sq f = U := l2Sq_congr_ae hf_ae.symm
  have hV_eq : l2Sq g = V := l2Sq_congr_ae hg_ae.symm
  have hconv_eq : conv f g = conv f₀ g₀ := conv_congr_ae hf_ae.symm hg_ae.symm
  have hconv_gf_eq : conv g f = conv g₀ f₀ := by
    rw [conv_comm g f, conv_comm g₀ f₀, hconv_eq]
  have hfgg_eq : conv (conv f g) g = conv (conv f₀ g₀) g₀ := by
    rw [hconv_eq]; exact conv_congr_ae Filter.EventuallyEq.rfl hg_ae.symm
  have hgff_eq : conv (conv g f) f = conv (conv g₀ f₀) f₀ := by
    rw [hconv_gf_eq]; exact conv_congr_ae Filter.EventuallyEq.rfl hf_ae.symm
  have hM_eq : l2Sq (conv f g) = M := by rw [hconv_eq]
  have hPhi_eq : Phi f g = Phi f₀ g₀ := by
    unfold Phi; rw [hU_eq, hV_eq, hM_eq]
  refine ⟨f, g, hf_dens, hf_l2, hf_sd, hcont_f, hsupp_f,
          hg_dens, hg_l2, hg_sd, hcont_g, hsupp_g,
          hPhi_eq.trans hPhi0,
          fun f' g' hf' hf2' hg' hg2' => hPhi_eq ▸ hmin0 f' g' hf' hf2' hg' hg2', ?_⟩
  dsimp only
  rw [hU_eq, hV_eq, hM_eq, hfgg_eq, hgff_eq]
  exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- **Lemma 1(c) (with continuous compactly supported EL version)**:
From `RieszRearrangement`, there exists a continuous, compactly supported, symmetric decreasing
density `u` with `‖u‖₂ = 1`, `J(u) = jConst`, maximizing `J(q)/‖q‖₂²`, and satisfying eq. (6)
everywhere. -/
theorem lemma1_c_attainment (riesz : RieszRearrangement) :
    ∃ u : ℝ → ℝ,
      IsDensity u ∧ HasFiniteL2 u ∧ IsSymmDecr u ∧ Continuous u ∧ HasCompactSupport u ∧
      l2Sq u = 1 ∧ J u = jConst ∧
      (∀ q, IsDensity q → HasFiniteL2 q → 0 < l2Sq q → J q / l2Sq q ≤ J u) ∧
      (∀ x, u x = max 0 (2 * tripleConv u x / J u - 1)) := by
  obtain ⟨u₀, hu₀, hu₀2, hu₀_even, hu₀_anti, hu₀_norm, hJ0, hmax0⟩ := attains_jConst_of_riesz riesz
  obtain ⟨_, _, hEL, hcont, hsupp⟩ := lemma2_b_EL hu₀ hu₀2 hu₀_even hu₀_norm hmax0
  let u := fun x => max 0 (2 * tripleConv u₀ x / J u₀ - 1)
  have hu_ae : u₀ =ᵐ[volume] u := hEL
  have hu_dens : IsDensity u := by
    refine ⟨hcont.aestronglyMeasurable, fun _ => le_max_left _ _, hu₀.2.2.1.congr hu_ae, ?_⟩
    rw [← integral_congr_ae hu_ae]; exact hu₀.2.2.2
  have hu_l2 : HasFiniteL2 u := hu₀2.ae_eq hu_ae
  have hu_sd : IsSymmDecr u := symmDecr_of_cont_ae_Ioi hu₀_even hu₀_anti hcont hu_ae
  have hu_norm : l2Sq u = 1 := (l2Sq_congr_ae hu_ae.symm).trans hu₀_norm
  have hconv_eq : conv u u = conv u₀ u₀ := conv_congr_ae hu_ae.symm hu_ae.symm
  have htriple_eq : tripleConv u = tripleConv u₀ := by
    unfold tripleConv; rw [hconv_eq]; exact conv_congr_ae Filter.EventuallyEq.rfl hu_ae.symm
  have hJ_eq : J u = J u₀ := by unfold J; rw [hconv_eq]
  refine ⟨u, hu_dens, hu_l2, hu_sd, hcont, hsupp, hu_norm, hJ_eq.trans hJ0,
          fun q hq hq2 hq_pos => hJ_eq ▸ hmax0 q hq hq2 hq_pos, ?_⟩
  intro x; dsimp [u]; rw [htriple_eq, hJ_eq]

end

end InfoTheory.PaperProofs.RenyiEpiOrderTwoLine
