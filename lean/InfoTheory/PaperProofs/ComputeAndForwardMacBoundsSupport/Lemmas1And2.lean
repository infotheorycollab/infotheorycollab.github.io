import InfoTheory.PaperProofs.ComputeAndForwardMacBoundsSupport.CutsetAndMidpoint

/-!
# Lemmas 1 and 2, and Proposition 2 (Part 1)

Proves genuinely from first principles (zero external axioms):
- `MACCode.cutset_perturbed_left`, `MACCode.cutset_perturbed_right`:
  unified 1-step Gibbs proof of the perturbed-channel cut-set bound.
- `MACCode.lemma_1_cutset`: **Lemma 1** (single-user cut-set entropy-power & divergence bounds).
- `MACCode.lemma_2_midpoint`: **Lemma 2** (smoothed midpoint inequality & perturbed-arm bounds).
- `MACCode.twoInputFunctional`, `MACCode.proposition_2_part1`: **Proposition 2** eq. (21).
-/

open MeasureTheory ProbabilityTheory Real InformationTheory
open scoped ENNReal NNReal BigOperators
open InfoTheory.PaperProofs.TwoWayRelayStrictConverse

namespace InfoTheory.PaperProofs.ComputeAndForwardMacBounds

namespace MACCode

variable {G : Type} [Group G] [Fintype G] {n : ℕ} (c : MACCode G n)

local instance : MeasurableSpace G := ⊤
local instance : DiscreteMeasurableSpace G := ⟨fun _ => trivial⟩

/-! ### Unified Perturbed-Channel Cut-Set Bound (1-step Gibbs) -/

/-- Unified perturbed cut-set inequality (user 1):
`h(a X₁ + b X₂ + √v Z) - h(a X₁ + b X₂ + √v Z | U) ≤ h(a X₁ + √v Z) - h(√v Z)`. -/
theorem cutset_perturbed_left {P : ℝ} (hp : c.PowerLE P) (a b : ℝ) {v : ℝ} (hv : 0 < v) :
    diffEnt (c.linLaw a b) v - c.condDiffEntLin a b v ≤
      diffEnt (scaleM a c.X₁Law) v - gaussEnt n v := by
  haveI := isProb_unifM G
  haveI := c.isProb_X₁Law
  haveI := c.isProb_X₂Law
  haveI := isProb_scaleM c.X₁Law a
  haveI := c.isProb_linLaw a b
  haveI := fun u => c.isProb_condLinLaw a b u
  haveI := isProb_smLaw (c.linLaw a b) hv
  haveI := isProb_smLaw (scaleM a c.X₁Law) hv
  haveI := fun u => isProb_smLaw (c.condLinLaw a b u) hv
  have hm_lin := c.hasFinSecMom_linLaw hp a b
  have hm_cond := fun u => c.hasFinSecMom_condLinLaw hp a b u
  have hm_aX1 := hasFinSecMom_scaleM c.X₁Law a hp.hm₁
  -- Sample space: (u, w₂, θ₁, θ₂, z) ~ (unifM G × unifM G) × (ν₁ × ν₂) × gam n v
  let Ω := (G × G) × (c.Ω₁ × c.Ω₂) × V n
  let μ : Measure Ω := (unifM (G × G)).prod ((c.ν₁.prod c.ν₂).prod (gam n v))
  haveI : IsProbabilityMeasure μ := by
    haveI := isProb_unifM (G × G); unfold μ; infer_instance
  let x1 : Ω → V n := fun ω => a • c.f₁ (ω.1.1 * ω.1.2⁻¹) ω.2.1.1
  let x2 : Ω → V n := fun ω => b • c.f₂ ω.1.2 ω.2.1.2
  let yv : Ω → V n := fun ω => x1 ω + x2 ω + ω.2.2
  let t1 : Ω → V n := fun ω => x1 ω + ω.2.2
  have hx1_m : Measurable x1 :=
    (c.measurable_f₁_pair.comp (((measurable_of_countable (fun p : G × G => p.1 * p.2⁻¹)).comp measurable_fst).prodMk
      (measurable_fst.comp (measurable_fst.comp measurable_snd)))).const_smul a
  have hx2_m : Measurable x2 :=
    (c.measurable_f₂_pair.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.comp (measurable_fst.comp measurable_snd)))).const_smul b
  have hyv_m : Measurable yv := (hx1_m.add hx2_m).add (measurable_snd.comp measurable_snd)
  have ht1_m : Measurable t1 := hx1_m.add (measurable_snd.comp measurable_snd)
  have hu_m : Measurable (fun ω : Ω => ω.1.1) := measurable_fst.comp measurable_fst
  let F : Ω → ℝ := fun ω =>
    smPdf (c.condLinLaw a b ω.1.1) v (yv ω) * smPdf (scaleM a c.X₁Law) v (t1 ω) /
      (smPdf (c.linLaw a b) v (yv ω) * gd v ω.2.2)
  have hF_m : Measurable F := by
    have m1 : Measurable fun ω : Ω => smPdf (c.condLinLaw a b ω.1.1) v (yv ω) :=
      measurable_eval_finite (F := fun u : G => smPdf (c.condLinLaw a b u) v)
        (fun u => measurable_smPdf _ v) hu_m hyv_m
    have m2 : Measurable fun ω : Ω => smPdf (scaleM a c.X₁Law) v (t1 ω) :=
      (measurable_smPdf _ v).comp ht1_m
    have m3 : Measurable fun ω : Ω => smPdf (c.linLaw a b) v (yv ω) :=
      (measurable_smPdf _ v).comp hyv_m
    have m4 : Measurable fun ω : Ω => gd v ω.2.2 :=
      (measurable_gd v).comp (measurable_snd.comp measurable_snd)
    exact (m1.mul m2).div (m3.mul m4)
  have hF_pos : ∀ ω : Ω, 0 < F ω := fun ω =>
    div_pos (mul_pos (smPdf_pos _ hv _) (smPdf_pos _ hv _))
      (mul_pos (smPdf_pos _ hv _) (gd_pos hv _))
  -- Step 1: ∫⁻ ofReal (F ω) ∂μ = 1
  have hE1 : ∫⁻ ω, ENNReal.ofReal (F ω) ∂μ ≤ 1 := by
    unfold μ
    rw [lintegral_prod _ hF_m.ennreal_ofReal.aemeasurable, lintegral_unifM]
    have hcard : (Fintype.card (G × G) : ℝ≥0∞)⁻¹ =
        (Fintype.card G : ℝ≥0∞)⁻¹ * (Fintype.card G : ℝ≥0∞)⁻¹ := by
      rw [Fintype.card_prod, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (Or.inl (ENNReal.natCast_ne_top _))]
    rw [hcard, Fintype.sum_prod_type, Finset.sum_comm, mul_assoc]
    have hinner : ∀ w₂ : G, (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ u : G,
        ∫⁻ q : (c.Ω₁ × c.Ω₂) × V n, ENNReal.ofReal (F ((u, w₂), q)) ∂((c.ν₁.prod c.ν₂).prod (gam n v)) = 1 := by
      intro w₂
      have hshift : ∀ u : G, ∫⁻ q : (c.Ω₁ × c.Ω₂) × V n, ENNReal.ofReal (F ((u, w₂), q))
          ∂((c.ν₁.prod c.ν₂).prod (gam n v)) =
          ∫⁻ θ : c.Ω₁ × c.Ω₂, ∫⁻ y : V n,
            ENNReal.ofReal (smPdf (c.condLinLaw a b u) v y) *
              ENNReal.ofReal (smPdf (scaleM a c.X₁Law) v (y - b • c.f₂ w₂ θ.2)) /
              ENNReal.ofReal (smPdf (c.linLaw a b) v y) ∂volume ∂(c.ν₁.prod c.ν₂) := fun u => by
        have hFq : Measurable fun q : (c.Ω₁ × c.Ω₂) × V n => ENNReal.ofReal (F ((u, w₂), q)) :=
          (hF_m.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
        rw [lintegral_prod _ hFq.aemeasurable]
        refine lintegral_congr fun θ => ?_
        set s := a • c.f₁ (u * w₂⁻¹) θ.1 + b • c.f₂ w₂ θ.2
        have hY : Measurable fun y : V n => ENNReal.ofReal (F ((u, w₂), (θ, y - s))) :=
          (hF_m.comp (measurable_const.prodMk (measurable_const.prodMk (measurable_id.sub measurable_const)))).ennreal_ofReal
        have hs := lintegral_gam_shift hv hY s
        simp only [add_sub_cancel_left] at hs
        rw [hs]
        refine lintegral_congr fun y => ?_
        have hrew : F ((u, w₂), (θ, y - s)) * gd v (y - s) =
            smPdf (c.condLinLaw a b u) v y * smPdf (scaleM a c.X₁Law) v (y - b • c.f₂ w₂ θ.2) /
              smPdf (c.linLaw a b) v y := by
          unfold F yv t1 x1 x2
          have e1 : a • c.f₁ (u * w₂⁻¹) θ.1 + b • c.f₂ w₂ θ.2 + (y - s) = y := by
            dsimp only [s]; abel
          have e2 : a • c.f₁ (u * w₂⁻¹) θ.1 + (y - s) = y - b • c.f₂ w₂ θ.2 := by
            dsimp only [s]; abel
          rw [e1, e2]
          have hg := (gd_pos hv (y - s)).ne'
          have hsm := (smPdf_pos (c.linLaw a b) hv y).ne'
          field_simp [hg, hsm]
        rw [← ENNReal.ofReal_mul (hF_pos _).le, hrew,
          ENNReal.ofReal_div_of_pos (smPdf_pos _ hv y),
          ENNReal.ofReal_mul (smPdf_pos _ hv y).le]
      simp_rw [hshift]
      rw [← lintegral_finsetSum _ fun u _ => by
        have hm : Measurable fun q : (c.Ω₁ × c.Ω₂) × V n =>
            ENNReal.ofReal (smPdf (c.condLinLaw a b u) v q.2) *
              ENNReal.ofReal (smPdf (scaleM a c.X₁Law) v (q.2 - b • c.f₂ w₂ q.1.2)) /
              ENNReal.ofReal (smPdf (c.linLaw a b) v q.2) :=
          (((measurable_smPdf _ v).comp measurable_snd).ennreal_ofReal.mul
            (((measurable_smPdf _ v).comp (measurable_snd.sub
              (((c.mf₂ w₂).comp (measurable_snd.comp measurable_fst)).const_smul b))).ennreal_ofReal)).div
            (((measurable_smPdf _ v).comp measurable_snd).ennreal_ofReal)
        exact hm.lintegral_prod_right',
        ← lintegral_const_mul _ (Finset.measurable_sum _ fun u _ => by
          have hm : Measurable fun q : (c.Ω₁ × c.Ω₂) × V n =>
              ENNReal.ofReal (smPdf (c.condLinLaw a b u) v q.2) *
                ENNReal.ofReal (smPdf (scaleM a c.X₁Law) v (q.2 - b • c.f₂ w₂ q.1.2)) /
                ENNReal.ofReal (smPdf (c.linLaw a b) v q.2) :=
            (((measurable_smPdf _ v).comp measurable_snd).ennreal_ofReal.mul
              (((measurable_smPdf _ v).comp (measurable_snd.sub
                (((c.mf₂ w₂).comp (measurable_snd.comp measurable_fst)).const_smul b))).ennreal_ofReal)).div
              (((measurable_smPdf _ v).comp measurable_snd).ennreal_ofReal)
          exact hm.lintegral_prod_right')]
      have hpt : ∀ θ : c.Ω₁ × c.Ω₂, (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ u : G, ∫⁻ y : V n,
          ENNReal.ofReal (smPdf (c.condLinLaw a b u) v y) *
            ENNReal.ofReal (smPdf (scaleM a c.X₁Law) v (y - b • c.f₂ w₂ θ.2)) /
            ENNReal.ofReal (smPdf (c.linLaw a b) v y) ∂volume = 1 := fun θ => by
        have hm_u : ∀ u : G, Measurable fun y : V n =>
            ENNReal.ofReal (smPdf (c.condLinLaw a b u) v y) *
              ENNReal.ofReal (smPdf (scaleM a c.X₁Law) v (y - b • c.f₂ w₂ θ.2)) /
              ENNReal.ofReal (smPdf (c.linLaw a b) v y) := fun u =>
          (((measurable_smPdf _ v).ennreal_ofReal).mul
            (((measurable_smPdf _ v).comp (measurable_id.sub measurable_const)).ennreal_ofReal)).div
            ((measurable_smPdf _ v).ennreal_ofReal)
        rw [← lintegral_finsetSum _ fun u _ => hm_u u,
          ← lintegral_const_mul _ (Finset.measurable_sum _ fun u _ => hm_u u)]
        have hsum_y : ∀ y : V n, (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ u : G,
            ENNReal.ofReal (smPdf (c.condLinLaw a b u) v y) *
              ENNReal.ofReal (smPdf (scaleM a c.X₁Law) v (y - b • c.f₂ w₂ θ.2)) /
              ENNReal.ofReal (smPdf (c.linLaw a b) v y) =
            ENNReal.ofReal (smPdf (scaleM a c.X₁Law) v (y - b • c.f₂ w₂ θ.2)) := fun y => by
          have h1 : ∀ u : G,
              ENNReal.ofReal (smPdf (c.condLinLaw a b u) v y) *
                ENNReal.ofReal (smPdf (scaleM a c.X₁Law) v (y - b • c.f₂ w₂ θ.2)) /
                ENNReal.ofReal (smPdf (c.linLaw a b) v y) =
              ENNReal.ofReal (smPdf (c.condLinLaw a b u) v y) *
                (ENNReal.ofReal (smPdf (scaleM a c.X₁Law) v (y - b • c.f₂ w₂ θ.2)) /
                  ENNReal.ofReal (smPdf (c.linLaw a b) v y)) := fun u => mul_div_assoc _ _ _
          simp_rw [h1, ← Finset.sum_mul, ← mul_assoc]
          have havg : (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ u : G, ENNReal.ofReal (smPdf (c.condLinLaw a b u) v y) =
              ENNReal.ofReal (smPdf (c.linLaw a b) v y) := by
            rw [c.smPdf_linLaw_eq_avg a b hv y,
              ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
              ENNReal.ofReal_natCast,
              ENNReal.ofReal_sum_of_nonneg (fun u _ => smPdf_nonneg _ hv y)]
          rw [havg, mul_comm, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr (smPdf_pos _ hv y)).ne' ENNReal.ofReal_ne_top]
        simp_rw [hsum_y]
        rw [lintegral_sub_right_eq_self (fun y => ENNReal.ofReal (smPdf (scaleM a c.X₁Law) v y))
          (b • c.f₂ w₂ θ.2)]
        have h1 : ∫⁻ y : V n, ENNReal.ofReal (smPdf (scaleM a c.X₁Law) v y) ∂volume =
            (smLaw (scaleM a c.X₁Law) v) Set.univ := by
          unfold smLaw; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        rw [h1, measure_univ]
      simp_rw [hpt]; simp
    rw [Finset.mul_sum]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
  -- Step 2: Apply Gibbs' inequality ∫ log F ∂μ ≤ 0
  have hgibbs := integral_log_nonpos (μ := μ) hF_m.aestronglyMeasurable
    (ae_of_all _ hF_pos) hE1
  -- Evaluate the 4 integrals of log F using exact marginals of μ:
  -- (ω.1.1, yv ω) has conditional law smLaw (condLinLaw a b u) v;
  -- yv ω has law smLaw (linLaw a b) v;
  -- t1 ω has law smLaw (scaleM a X₁Law) v;
  -- ω.2.2 has law gam n v.
  have hmap_y : μ.map yv = smLaw (c.linLaw a b) v := by
    refine Measure.ext fun s hs => ?_
    have hind : Measurable (s.indicator (1 : V n → ℝ≥0∞)) := measurable_const.indicator hs
    have hind_add : Measurable fun p : V n × V n => s.indicator (1 : V n → ℝ≥0∞) (p.1 + p.2) :=
      hind.comp (by fun_prop)
    have hind_yv : Measurable ((yv ⁻¹' s).indicator (1 : Ω → ℝ≥0∞)) :=
      measurable_const.indicator (hyv_m hs)
    rw [Measure.map_apply hyv_m hs, ← lintegral_indicator_one (hyv_m hs),
      ← lintegral_indicator_one hs, lintegral_smLaw (c.linLaw a b) hv hind,
      c.lintegral_linLaw hind_add.lintegral_prod_right' a b]
    unfold μ
    rw [lintegral_prod _ hind_yv.aemeasurable, lintegral_unifM]
    have hcard : (Fintype.card (G × G) : ℝ≥0∞)⁻¹ =
        (Fintype.card G : ℝ≥0∞)⁻¹ * (Fintype.card G : ℝ≥0∞)⁻¹ := by
      rw [Fintype.card_prod, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (Or.inl (ENNReal.natCast_ne_top _))]
    rw [hcard, Fintype.sum_prod_type, mul_assoc]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold condLinLaw
    rw [lintegral_map hind_add.lintegral_prod_right' (c.measurable_condLinMap a b u)]
    dsimp only
    have hind_u : Measurable fun p : G × c.Ω₁ × c.Ω₂ =>
        ∫⁻ z : V n, s.indicator (1 : V n → ℝ≥0∞) (a • c.f₁ (u * p.1⁻¹) p.2.1 + b • c.f₂ p.1 p.2.2 + z) ∂(gam n v) :=
      hind_add.lintegral_prod_right'.comp (c.measurable_condLinMap a b u)
    rw [lintegral_prod _ hind_u.aemeasurable, lintegral_unifM]
    congr 1; refine Finset.sum_congr rfl fun w₂ _ => ?_
    have hind_q : Measurable fun q : (c.Ω₁ × c.Ω₂) × V n =>
        (yv ⁻¹' s).indicator (1 : Ω → ℝ≥0∞) ((u, w₂), q) :=
      hind_yv.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hind_q.aemeasurable]
    rfl
  have hmap_t1 : μ.map t1 = smLaw (scaleM a c.X₁Law) v := by
    refine Measure.ext fun s hs => ?_
    have hind : Measurable (s.indicator (1 : V n → ℝ≥0∞)) := measurable_const.indicator hs
    have hind_add : Measurable fun p : V n × V n => s.indicator (1 : V n → ℝ≥0∞) (p.1 + p.2) :=
      hind.comp (by fun_prop)
    have hind_t1 : Measurable ((t1 ⁻¹' s).indicator (1 : Ω → ℝ≥0∞)) :=
      measurable_const.indicator (ht1_m hs)
    rw [Measure.map_apply ht1_m hs, ← lintegral_indicator_one (ht1_m hs),
      ← lintegral_indicator_one hs, lintegral_smLaw (scaleM a c.X₁Law) hv hind]
    unfold scaleM X₁Law
    rw [lintegral_map hind_add.lintegral_prod_right' (by fun_prop)]
    dsimp only
    have hind_sc : Measurable fun x : V n =>
        ∫⁻ z : V n, s.indicator (1 : V n → ℝ≥0∞) (a • x + z) ∂(gam n v) :=
      hind_add.lintegral_prod_right'.comp (by fun_prop)
    rw [lintegral_map hind_sc c.measurable_f₁_pair]
    have hind_f1 : Measurable fun p : G × c.Ω₁ =>
        ∫⁻ z : V n, s.indicator (1 : V n → ℝ≥0∞) (a • c.f₁ p.1 p.2 + z) ∂(gam n v) :=
      hind_sc.comp c.measurable_f₁_pair
    rw [lintegral_prod _ hind_f1.aemeasurable, lintegral_unifM]
    unfold μ
    rw [lintegral_prod _ hind_t1.aemeasurable, lintegral_unifM]
    have hcard : (Fintype.card (G × G) : ℝ≥0∞)⁻¹ =
        (Fintype.card G : ℝ≥0∞)⁻¹ * (Fintype.card G : ℝ≥0∞)⁻¹ := by
      rw [Fintype.card_prod, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (Or.inl (ENNReal.natCast_ne_top _))]
    rw [hcard, Fintype.sum_prod_type, Finset.sum_comm, mul_assoc]
    have hbij : ∀ w₂ : G, (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ u : G,
        ∫⁻ q : (c.Ω₁ × c.Ω₂) × V n, (t1 ⁻¹' s).indicator (1 : Ω → ℝ≥0∞) ((u, w₂), q)
          ∂((c.ν₁.prod c.ν₂).prod (gam n v)) =
        (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ w₁ : G, ∫⁻ θ₁ : c.Ω₁, ∫⁻ z : V n,
          s.indicator (1 : V n → ℝ≥0∞) (a • c.f₁ w₁ θ₁ + z) ∂(gam n v) ∂c.ν₁ := fun w₂ => by
      congr 1
      refine (Equiv.sum_comp (Equiv.mulRight w₂) (fun u =>
        ∫⁻ q : (c.Ω₁ × c.Ω₂) × V n, (t1 ⁻¹' s).indicator (1 : Ω → ℝ≥0∞) ((u, w₂), q)
          ∂((c.ν₁.prod c.ν₂).prod (gam n v)))).symm.trans ?_
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      simp only [Equiv.coe_mulRight]
      have hind_q : Measurable fun q : (c.Ω₁ × c.Ω₂) × V n =>
          (t1 ⁻¹' s).indicator (1 : Ω → ℝ≥0∞) ((w₁ * w₂, w₂), q) :=
        hind_t1.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ hind_q.aemeasurable,
        lintegral_prod _ hind_q.lintegral_prod_right'.aemeasurable]
      refine lintegral_congr fun θ₁ => ?_
      have hconst : ∀ y : c.Ω₂, ∫⁻ z : V n, (t1 ⁻¹' s).indicator (1 : Ω → ℝ≥0∞) ((w₁ * w₂, w₂), (θ₁, y), z) ∂(gam n v) =
          ∫⁻ z : V n, s.indicator (1 : V n → ℝ≥0∞) (a • c.f₁ w₁ θ₁ + z) ∂(gam n v) := fun y => by
        refine lintegral_congr fun z => ?_
        by_cases hmem : a • c.f₁ w₁ θ₁ + z ∈ s <;>
          simp [Set.indicator, Set.mem_preimage, t1, x1, hmem]
      simp_rw [hconst]
      rw [lintegral_const, measure_univ, mul_one]
    rw [Finset.mul_sum]
    simp_rw [hbij]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
      one_mul]
  have hmap_z : μ.map (fun ω : Ω => ω.2.2) = gam n v := by
    have := isProb_unifM (G × G)
    unfold μ
    rw [show (fun ω : Ω => ω.2.2) = Prod.snd ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_snd measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_snd_prod, measure_univ, one_smul]
  -- Integrals of the 3 marginal terms:
  have hi2 : Integrable (fun ω : Ω => Real.log (smPdf (scaleM a c.X₁Law) v (t1 ω))) μ := by
    have h := integrable_log_smPdf _ _ hv hm_aX1 (hasFinSecMom_smLaw _ hv hm_aX1)
    rw [← hmap_t1] at h
    exact (integrable_map_measure (measurable_smPdf _ v).log.aestronglyMeasurable ht1_m.aemeasurable).mp h
  have hv2 : ∫ ω : Ω, Real.log (smPdf (scaleM a c.X₁Law) v (t1 ω)) ∂μ = -diffEnt (scaleM a c.X₁Law) v := by
    have h := integral_map (μ := μ) ht1_m.aemeasurable
      (measurable_smPdf (scaleM a c.X₁Law) v).log.aestronglyMeasurable
    rw [hmap_t1] at h; unfold diffEnt; linarith
  have hi3 : Integrable (fun ω : Ω => Real.log (smPdf (c.linLaw a b) v (yv ω))) μ := by
    have h := integrable_log_smPdf _ _ hv hm_lin (hasFinSecMom_smLaw _ hv hm_lin)
    rw [← hmap_y] at h
    exact (integrable_map_measure (measurable_smPdf _ v).log.aestronglyMeasurable hyv_m.aemeasurable).mp h
  have hv3 : ∫ ω : Ω, Real.log (smPdf (c.linLaw a b) v (yv ω)) ∂μ = -diffEnt (c.linLaw a b) v := by
    have h := integral_map (μ := μ) hyv_m.aemeasurable
      (measurable_smPdf (c.linLaw a b) v).log.aestronglyMeasurable
    rw [hmap_y] at h; unfold diffEnt; linarith
  have hlog_gd_int : Integrable (fun z : V n => Real.log (gd v z)) (gam n v) := by
    have hrew : (fun z : V n => Real.log (gd v z)) = fun z => -lz n v - nsq z / (2 * v) :=
      funext fun z => log_gd hv z
    rw [hrew]; exact (integrable_const _).sub (integrable_nsq_gam.div_const _)
  have hi4 : Integrable (fun ω : Ω => Real.log (gd v ω.2.2)) μ := by
    rw [← hmap_z] at hlog_gd_int
    exact (integrable_map_measure (measurable_gd v).log.aestronglyMeasurable
      (measurable_snd.comp measurable_snd).aemeasurable).mp hlog_gd_int
  have hv4 : ∫ ω : Ω, Real.log (gd v ω.2.2) ∂μ = -gaussEnt n v := by
    have hm_z : Measurable (fun ω : Ω => ω.2.2) := measurable_snd.comp measurable_snd
    have h := integral_map (μ := μ) hm_z.aemeasurable (measurable_gd v).log.aestronglyMeasurable
    rw [hmap_z] at h
    have hrew : (fun z : V n => Real.log (gd v z)) = fun z => -lz n v - nsq z / (2 * v) :=
      funext fun z => log_gd hv z
    rw [← h, hrew, integral_sub (integrable_const _) (integrable_nsq_gam.div_const _), integral_div,
      integral_nsq_gam hv.le, gaussEnt_eq_lz n hv]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    field_simp [hv.ne']; ring
  -- Integral of the conditional term log (smPdf (condLinLaw a b u) v (yv ω)):
  have hmap_u : ∀ u : G,
      ((unifM G).prod ((c.ν₁.prod c.ν₂).prod (gam n v))).map
        (fun r => a • c.f₁ (u * r.1⁻¹) r.2.1.1 + b • c.f₂ r.1 r.2.1.2 + r.2.2) =
      smLaw (c.condLinLaw a b u) v := fun u => by
    refine Measure.ext fun s hs => ?_
    have hind : Measurable (s.indicator (1 : V n → ℝ≥0∞)) := measurable_const.indicator hs
    have hind_add : Measurable fun p : V n × V n => s.indicator (1 : V n → ℝ≥0∞) (p.1 + p.2) :=
      hind.comp (by fun_prop)
    let fr : G × (c.Ω₁ × c.Ω₂) × V n → V n :=
      fun r => a • c.f₁ (u * r.1⁻¹) r.2.1.1 + b • c.f₂ r.1 r.2.1.2 + r.2.2
    have hm_r : Measurable fr :=
      ((c.measurable_condLinMap a b u).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add
        (measurable_snd.comp measurable_snd)
    have hind_r : Measurable ((fr ⁻¹' s).indicator (1 : G × (c.Ω₁ × c.Ω₂) × V n → ℝ≥0∞)) :=
      measurable_const.indicator (hm_r hs)
    rw [Measure.map_apply hm_r hs, ← lintegral_indicator_one (hm_r hs),
      ← lintegral_indicator_one hs, lintegral_smLaw (c.condLinLaw a b u) hv hind]
    unfold condLinLaw
    rw [lintegral_map hind_add.lintegral_prod_right' (c.measurable_condLinMap a b u)]
    dsimp only
    have hind_u : Measurable fun p : G × c.Ω₁ × c.Ω₂ =>
        ∫⁻ z : V n, s.indicator (1 : V n → ℝ≥0∞) (a • c.f₁ (u * p.1⁻¹) p.2.1 + b • c.f₂ p.1 p.2.2 + z) ∂(gam n v) :=
      hind_add.lintegral_prod_right'.comp (c.measurable_condLinMap a b u)
    rw [lintegral_prod _ hind_u.aemeasurable, lintegral_unifM,
      lintegral_prod _ hind_r.aemeasurable, lintegral_unifM]
    congr 1; refine Finset.sum_congr rfl fun w₂ _ => ?_
    have hind_q : Measurable fun q : (c.Ω₁ × c.Ω₂) × V n =>
        (fr ⁻¹' s).indicator (1 : G × (c.Ω₁ × c.Ω₂) × V n → ℝ≥0∞) (w₂, q) :=
      hind_r.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hind_q.aemeasurable]
    rfl
  have hi1 : Integrable (fun ω : Ω => Real.log (smPdf (c.condLinLaw a b ω.1.1) v (yv ω))) μ := by
    have hm1 : Measurable fun ω : Ω => Real.log (smPdf (c.condLinLaw a b ω.1.1) v (yv ω)) :=
      (measurable_eval_finite (fun u : G => measurable_smPdf (c.condLinLaw a b u) v) hu_m hyv_m).log
    refine ⟨hm1.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    unfold μ
    rw [lintegral_prod _ hm1.eNorm.aemeasurable, lintegral_unifM]
    have hcard : (Fintype.card (G × G) : ℝ≥0∞)⁻¹ =
        (Fintype.card G : ℝ≥0∞)⁻¹ * (Fintype.card G : ℝ≥0∞)⁻¹ := by
      rw [Fintype.card_prod, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (Or.inl (ENNReal.natCast_ne_top _))]
    rw [hcard, Fintype.sum_prod_type, mul_assoc]
    refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr Fintype.card_pos)) ?_
    rw [Finset.mul_sum]
    refine ENNReal.sum_lt_top.mpr fun u _ => ?_
    have hfin := (integrable_log_smPdf _ _ hv (hm_cond u) (hasFinSecMom_smLaw _ hv (hm_cond u))).2
    rw [← hmap_u u] at hfin
    have hm_r : Measurable fun r : G × (c.Ω₁ × c.Ω₂) × V n =>
        a • c.f₁ (u * r.1⁻¹) r.2.1.1 + b • c.f₂ r.1 r.2.1.2 + r.2.2 :=
      ((c.measurable_condLinMap a b u).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add
        (measurable_snd.comp measurable_snd)
    have hfin_m : Measurable fun r : G × (c.Ω₁ × c.Ω₂) × V n =>
        ‖Real.log (smPdf (c.condLinLaw a b u) v (a • c.f₁ (u * r.1⁻¹) r.2.1.1 + b • c.f₂ r.1 r.2.1.2 + r.2.2))‖ₑ :=
      (measurable_smPdf _ v).log.eNorm.comp hm_r
    rw [HasFiniteIntegral, lintegral_map (measurable_smPdf _ v).log.eNorm hm_r,
      lintegral_prod _ hfin_m.aemeasurable, lintegral_unifM] at hfin
    exact hfin
  have hv1 : ∫ ω : Ω, Real.log (smPdf (c.condLinLaw a b ω.1.1) v (yv ω)) ∂μ = -c.condDiffEntLin a b v := by
    unfold μ
    rw [integral_prod _ hi1, integral_unifM]
    have hcard : (Fintype.card (G × G) : ℝ)⁻¹ = (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ := by
      rw [Fintype.card_prod, Nat.cast_mul, mul_inv]
    rw [hcard, Fintype.sum_prod_type, mul_assoc]
    unfold condDiffEntLin diffEnt
    rw [Finset.sum_neg_distrib, mul_neg, neg_neg]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hm_r : Measurable fun r : G × (c.Ω₁ × c.Ω₂) × V n =>
        a • c.f₁ (u * r.1⁻¹) r.2.1.1 + b • c.f₂ r.1 r.2.1.2 + r.2.2 :=
      ((c.measurable_condLinMap a b u).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add
        (measurable_snd.comp measurable_snd)
    have h1 := integral_map (μ := (unifM G).prod ((c.ν₁.prod c.ν₂).prod (gam n v)))
      hm_r.aemeasurable (measurable_smPdf (c.condLinLaw a b u) v).log.aestronglyMeasurable
    rw [hmap_u u] at h1
    rw [h1]
    have hi_u : Integrable (fun r : G × (c.Ω₁ × c.Ω₂) × V n =>
        Real.log (smPdf (c.condLinLaw a b u) v (a • c.f₁ (u * r.1⁻¹) r.2.1.1 + b • c.f₂ r.1 r.2.1.2 + r.2.2)))
        ((unifM G).prod ((c.ν₁.prod c.ν₂).prod (gam n v))) := by
      have h := integrable_log_smPdf _ _ hv (hm_cond u) (hasFinSecMom_smLaw _ hv (hm_cond u))
      rw [← hmap_u u] at h
      exact (integrable_map_measure (measurable_smPdf _ v).log.aestronglyMeasurable hm_r.aemeasurable).mp h
    rw [integral_prod _ hi_u, integral_unifM]
  -- Combine all 4 integrals with hgibbs
  have hlogF : (fun ω => Real.log (F ω)) = fun ω =>
      (Real.log (smPdf (c.condLinLaw a b ω.1.1) v (yv ω)) +
        Real.log (smPdf (scaleM a c.X₁Law) v (t1 ω))) -
      (Real.log (smPdf (c.linLaw a b) v (yv ω)) + Real.log (gd v ω.2.2)) := by
    funext ω; unfold F
    rw [Real.log_div (mul_pos (smPdf_pos _ hv _) (smPdf_pos _ hv _)).ne'
      (mul_pos (smPdf_pos _ hv _) (gd_pos hv _)).ne',
      Real.log_mul (smPdf_pos _ hv _).ne' (smPdf_pos _ hv _).ne',
      Real.log_mul (smPdf_pos _ hv _).ne' (gd_pos hv _).ne']
  have hi12 : Integrable (fun ω =>
      Real.log (smPdf (c.condLinLaw a b ω.1.1) v (yv ω)) +
        Real.log (smPdf (scaleM a c.X₁Law) v (t1 ω))) μ := hi1.add hi2
  have hi34 : Integrable (fun ω =>
      Real.log (smPdf (c.linLaw a b) v (yv ω)) + Real.log (gd v ω.2.2)) μ := hi3.add hi4
  rw [hlogF, integral_sub hi12 hi34, integral_add hi1 hi2, integral_add hi3 hi4,
    hv1, hv2, hv3, hv4] at hgibbs
  linarith

/-- Swapped code over the opposite group `Gᵐᵒᵖ`: swaps users 1 and 2 while preserving `U = W₁ * W₂`
(as `W₂ * W₁` in `Gᵐᵒᵖ`) and all linear-combination laws with `(a, b)` swapped! -/
local instance instFintypeMulOpposite : Fintype (MulOpposite G) :=
  Fintype.ofEquiv G MulOpposite.opEquiv

local instance instMeasurableSpaceMulOpposite : MeasurableSpace (MulOpposite G) := ⊤
local instance instDiscreteMeasurableSpaceMulOpposite : DiscreteMeasurableSpace (MulOpposite G) :=
  ⟨fun _ => trivial⟩

def swapCode : MACCode (MulOpposite G) n where
  Ω₁ := c.Ω₂
  Ω₂ := c.Ω₁
  instM₁ := c.instM₂
  instM₂ := c.instM₁
  ν₁ := c.ν₂
  ν₂ := c.ν₁
  instP₁ := c.instP₂
  instP₂ := c.instP₁
  f₁ := fun w ω => c.f₂ (MulOpposite.unop w) ω
  f₂ := fun w ω => c.f₁ (MulOpposite.unop w) ω
  g := fun y => MulOpposite.op (c.g y)
  mf₁ := fun w => c.mf₂ _
  mf₂ := fun w => c.mf₁ _
  mg := fun u => by
    have hpre : (fun y => MulOpposite.op (c.g y)) ⁻¹' {u} = c.g ⁻¹' {MulOpposite.unop u} := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h; rw [← h]; rfl
      · intro h; rw [h]; rfl
    rw [hpre]; exact c.mg (MulOpposite.unop u)

/-- Symmetric perturbed cut-set inequality (user 2):
`h(a X₁ + b X₂ + √v Z) - h(a X₁ + b X₂ + √v Z | U) ≤ h(b X₂ + √v Z) - h(√v Z)`. -/
theorem cutset_perturbed_right {P : ℝ} (hp : c.PowerLE P) (a b : ℝ) {v : ℝ} (hv : 0 < v) :
    diffEnt (c.linLaw a b) v - c.condDiffEntLin a b v ≤
      diffEnt (scaleM b c.X₂Law) v - gaussEnt n v := by
  let eOpp : MulOpposite G ≃ G := MulOpposite.opEquiv.symm
  have heOpp : (unifM (MulOpposite G)).map eOpp = unifM G := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply (measurable_of_countable _) hs, ← lintegral_indicator_one hs,
      ← lintegral_indicator_one ((measurable_of_countable _) hs), lintegral_unifM, lintegral_unifM,
      Fintype.card_congr eOpp]
    congr 1
    exact Equiv.sum_comp eOpp (fun g => s.indicator (1 : G → ℝ≥0∞) g)
  have hX1 : c.swapCode.X₁Law = c.X₂Law := by
    unfold swapCode X₁Law X₂Law
    have hprod : (unifM G).prod c.ν₂ =
        ((unifM (MulOpposite G)).prod c.ν₂).map (Prod.map eOpp id) := by
      conv_lhs => rw [← heOpp, ← Measure.map_id (μ := c.ν₂)]
      exact Measure.map_prod_map (unifM (MulOpposite G)) c.ν₂ (measurable_of_countable eOpp) measurable_id
    rw [hprod, Measure.map_map c.measurable_f₂_pair ((measurable_of_countable eOpp).prodMap measurable_id)]
    rfl
  have hX2 : c.swapCode.X₂Law = c.X₁Law := by
    unfold swapCode X₁Law X₂Law
    have hprod : (unifM G).prod c.ν₁ =
        ((unifM (MulOpposite G)).prod c.ν₁).map (Prod.map eOpp id) := by
      conv_lhs => rw [← heOpp, ← Measure.map_id (μ := c.ν₁)]
      exact Measure.map_prod_map (unifM (MulOpposite G)) c.ν₁ (measurable_of_countable eOpp) measurable_id
    rw [hprod, Measure.map_map c.measurable_f₁_pair ((measurable_of_countable eOpp).prodMap measurable_id)]
    rfl
  have hpow : c.swapCode.PowerLE P := ⟨hX1 ▸ hp.hm₂, hX2 ▸ hp.hm₁, hX1 ▸ hp.p₂, hX2 ▸ hp.p₁⟩
  have hsw := c.swapCode.cutset_perturbed_left hpow b a hv
  have hlin : c.swapCode.linLaw b a = c.linLaw a b := by
    unfold linLaw convM
    rw [hX1, hX2]
    have := c.isProb_X₁Law; have := c.isProb_X₂Law
    have := isProb_scaleM c.X₁Law a; have := isProb_scaleM c.X₂Law b
    rw [← Measure.prod_swap (μ := scaleM a c.X₁Law) (ν := scaleM b c.X₂Law),
      Measure.map_map (by fun_prop) measurable_swap]
    congr 1; funext p; exact add_comm p.2 p.1
  have hcond : ∀ u : G, c.swapCode.condLinLaw b a (MulOpposite.op u) = c.condLinLaw a b u := fun u => by
    refine Measure.ext fun s hs => ?_
    unfold condLinLaw
    have h1m : Measurable (((fun p : MulOpposite G × c.swapCode.Ω₁ × c.swapCode.Ω₂ =>
        b • c.swapCode.f₁ (MulOpposite.op u * p.1⁻¹) p.2.1 + a • c.swapCode.f₂ p.1 p.2.2) ⁻¹' s).indicator
        (1 : MulOpposite G × c.swapCode.Ω₁ × c.swapCode.Ω₂ → ℝ≥0∞)) :=
      measurable_const.indicator ((c.swapCode.measurable_condLinMap b a _) hs)
    have h2m : Measurable (((fun p : G × c.Ω₁ × c.Ω₂ =>
        a • c.f₁ (u * p.1⁻¹) p.2.1 + b • c.f₂ p.1 p.2.2) ⁻¹' s).indicator
        (1 : G × c.Ω₁ × c.Ω₂ → ℝ≥0∞)) :=
      measurable_const.indicator ((c.measurable_condLinMap a b u) hs)
    rw [Measure.map_apply (c.swapCode.measurable_condLinMap b a _) hs,
      Measure.map_apply (c.measurable_condLinMap a b u) hs,
      ← lintegral_indicator_one ((c.swapCode.measurable_condLinMap b a _) hs),
      ← lintegral_indicator_one ((c.measurable_condLinMap a b u) hs),
      lintegral_prod _ h1m.aemeasurable, lintegral_prod _ h2m.aemeasurable,
      lintegral_unifM, lintegral_unifM, Fintype.card_congr MulOpposite.opEquiv.symm]
    congr 1
    -- Bijection w₁ ↦ op (u * w₂⁻¹) on G
    let e : G ≃ MulOpposite G :=
      { toFun := fun w₂ => MulOpposite.op (u * w₂⁻¹)
        invFun := fun w => (MulOpposite.unop w)⁻¹ * u
        left_inv := fun w₂ => by simp [mul_assoc]
        right_inv := fun w => by apply MulOpposite.unop_injective; simp [mul_assoc] }
    refine (Equiv.sum_comp e _).symm.trans ?_
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    have h1w : Measurable fun p : c.swapCode.Ω₁ × c.swapCode.Ω₂ =>
        ((fun p : MulOpposite G × c.swapCode.Ω₁ × c.swapCode.Ω₂ =>
          b • c.swapCode.f₁ (MulOpposite.op u * p.1⁻¹) p.2.1 + a • c.swapCode.f₂ p.1 p.2.2) ⁻¹' s).indicator
          (1 : MulOpposite G × c.swapCode.Ω₁ × c.swapCode.Ω₂ → ℝ≥0∞) (e w₂, p) :=
      h1m.comp (measurable_const.prodMk measurable_id)
    have h2w : Measurable fun p : c.Ω₁ × c.Ω₂ =>
        ((fun p : G × c.Ω₁ × c.Ω₂ =>
          a • c.f₁ (u * p.1⁻¹) p.2.1 + b • c.f₂ p.1 p.2.2) ⁻¹' s).indicator
          (1 : G × c.Ω₁ × c.Ω₂ → ℝ≥0∞) (w₂, p) :=
      h2m.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod_symm _ h1w.aemeasurable, lintegral_prod _ h2w.aemeasurable]
    unfold swapCode
    dsimp only
    refine lintegral_congr fun θ₁ => lintegral_congr fun θ₂ => ?_
    have heq : b • c.f₂ (MulOpposite.unop (MulOpposite.op u * (e w₂)⁻¹)) θ₂ +
        a • c.f₁ (MulOpposite.unop (e w₂)) θ₁ =
        a • c.f₁ (u * w₂⁻¹) θ₁ + b • c.f₂ w₂ θ₂ := by
      have h1 : MulOpposite.unop (MulOpposite.op u * (e w₂)⁻¹) = w₂ := by
        simp [e, MulOpposite.unop_mul, MulOpposite.unop_inv, mul_assoc]
      have h2 : MulOpposite.unop (e w₂) = u * w₂⁻¹ := by simp [e]
      rw [h1, h2, add_comm]
    by_cases hmem : a • c.f₁ (u * w₂⁻¹) θ₁ + b • c.f₂ w₂ θ₂ ∈ s <;>
      simp only [Set.indicator, Set.mem_preimage, heq, hmem, ite_true, ite_false, Pi.one_apply]
  have hcondEnt : c.swapCode.condDiffEntLin b a v = c.condDiffEntLin a b v := by
    unfold condDiffEntLin
    rw [Fintype.card_congr MulOpposite.opEquiv.symm]
    congr 1
    exact (Equiv.sum_comp MulOpposite.opEquiv (fun w => diffEnt (c.swapCode.condLinLaw b a w) v)).symm.trans
      (Finset.sum_congr rfl fun u _ => by
        change diffEnt (c.swapCode.condLinLaw b a (MulOpposite.op u)) v = diffEnt (c.condLinLaw a b u) v
        rw [hcond u])
  rw [hX1, hlin, hcondEnt] at hsw
  exact hsw

/-! ### Lemma 1 (Single-User Cut-Set Entropy-Power and Divergence Bounds, eq. (4)) -/

/-- **Lemma 1 (`lem:cutset`)**: For every length-`n` code (`n > 0`) under power `P > 0`:
`N(Tᵢ) ≥ exp(2 R_MI)` and `δᵢ = dᵢ + Δᵢ / (2B) = C(P) - (h(Tᵢ) - h(Zᵢ))/n ≤ δ` (`i = 1, 2`). -/
theorem lemma_1_cutset {P : ℝ} (hn : 0 < n) (hP : 0 < P) (hp : c.PowerLE P) :
    let B := 1 + P
    let d₁ := (klDiv (smLaw c.X₁Law 1) (gam n B)).toReal / (n : ℝ)
    let d₂ := (klDiv (smLaw c.X₂Law 1) (gam n B)).toReal / (n : ℝ)
    let Δ₁ := P - secMom c.X₁Law / (n : ℝ)
    let Δ₂ := P - secMom c.X₂Law / (n : ℝ)
    let δ₁ := (gaussEnt n B - diffEnt c.X₁Law 1) / (n : ℝ)
    let δ₂ := (gaussEnt n B - diffEnt c.X₂Law 1) / (n : ℝ)
    (0 ≤ d₁ ∧ 0 ≤ d₂ ∧ 0 ≤ Δ₁ ∧ 0 ≤ Δ₂) ∧
    (Real.exp (2 * c.RMI) ≤ entPower n c.X₁Law 1 ∧
      Real.exp (2 * c.RMI) ≤ entPower n c.X₂Law 1) ∧
    (δ₁ = d₁ + Δ₁ / (2 * B) ∧ δ₁ = Cap P - (diffEnt c.X₁Law 1 - gaussEnt n 1) / (n : ℝ) ∧
      δ₁ ≤ c.deficit P) ∧
    (δ₂ = d₂ + Δ₂ / (2 * B) ∧ δ₂ = Cap P - (diffEnt c.X₂Law 1 - gaussEnt n 1) / (n : ℝ) ∧
      δ₂ ≤ c.deficit P) := by
  haveI := c.isProb_X₁Law
  haveI := c.isProb_X₂Law
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hB_pos : 0 < 1 + P := by linarith
  have hsc1 : scaleM 1 c.X₁Law = c.X₁Law := by
    unfold scaleM; simp [Measure.map_id]
  have hsc2 : scaleM 1 c.X₂Law = c.X₂Law := by
    unfold scaleM; simp [Measure.map_id]
  have hmi1 : c.MI_UY ≤ diffEnt c.X₁Law 1 - gaussEnt n 1 := by
    rw [c.MI_UY_eq_diffEnt_sub hp, ← hsc1]
    exact c.cutset_perturbed_left hp 1 1 one_pos
  have hmi2 : c.MI_UY ≤ diffEnt c.X₂Law 1 - gaussEnt n 1 := by
    rw [c.MI_UY_eq_diffEnt_sub hp, ← hsc2]
    exact c.cutset_perturbed_right hp 1 1 one_pos
  have hkl1 := (klDiv_smLaw_gam c.X₁Law hB_pos one_pos hp.hm₁).2
  have hkl2 := (klDiv_smLaw_gam c.X₂Law hB_pos one_pos hp.hm₂).2
  rw [secMom_smLaw c.X₁Law one_pos hp.hm₁, mul_one] at hkl1
  rw [secMom_smLaw c.X₂Law one_pos hp.hm₂, mul_one] at hkl2
  have hN1 : Real.exp (2 * c.RMI) ≤ entPower n c.X₁Law 1 := by
    unfold entPower RMI
    have hg1 : (2 * π * Real.exp 1)⁻¹ = Real.exp (-(2 / (n : ℝ) * gaussEnt n 1)) := by
      unfold gaussEnt
      have h1 : 2 / (n : ℝ) * ((n : ℝ) / 2 * Real.log (2 * π * Real.exp 1 * 1)) =
          Real.log (2 * π * Real.exp 1) := by field_simp [hn_pos.ne']
      rw [h1, Real.exp_neg, Real.exp_log (by positivity)]
    rw [hg1, ← Real.exp_add, Real.exp_le_exp]
    have hdiv : 2 * (c.MI_UY / (n : ℝ)) ≤ 2 / (n : ℝ) * (diffEnt c.X₁Law 1 - gaussEnt n 1) := by
      have hle := div_le_div_of_nonneg_right hmi1 hn_pos.le
      have heq : 2 / (n : ℝ) * (diffEnt c.X₁Law 1 - gaussEnt n 1) =
          2 * ((diffEnt c.X₁Law 1 - gaussEnt n 1) / (n : ℝ)) := by ring
      linarith
    linarith
  have hN2 : Real.exp (2 * c.RMI) ≤ entPower n c.X₂Law 1 := by
    unfold entPower RMI
    have hg1 : (2 * π * Real.exp 1)⁻¹ = Real.exp (-(2 / (n : ℝ) * gaussEnt n 1)) := by
      unfold gaussEnt
      have h1 : 2 / (n : ℝ) * ((n : ℝ) / 2 * Real.log (2 * π * Real.exp 1 * 1)) =
          Real.log (2 * π * Real.exp 1) := by field_simp [hn_pos.ne']
      rw [h1, Real.exp_neg, Real.exp_log (by positivity)]
    rw [hg1, ← Real.exp_add, Real.exp_le_exp]
    have hdiv : 2 * (c.MI_UY / (n : ℝ)) ≤ 2 / (n : ℝ) * (diffEnt c.X₂Law 1 - gaussEnt n 1) := by
      have hle := div_le_div_of_nonneg_right hmi2 hn_pos.le
      have heq : 2 / (n : ℝ) * (diffEnt c.X₂Law 1 - gaussEnt n 1) =
          2 * ((diffEnt c.X₂Law 1 - gaussEnt n 1) / (n : ℝ)) := by ring
      linarith
    linarith
  have hΔ1 : 0 ≤ P - secMom c.X₁Law / (n : ℝ) := by
    have : secMom c.X₁Law / (n : ℝ) ≤ P := (div_le_iff₀ hn_pos).mpr (by linarith [hp.p₁])
    linarith
  have hΔ2 : 0 ≤ P - secMom c.X₂Law / (n : ℝ) := by
    have : secMom c.X₂Law / (n : ℝ) ≤ P := (div_le_iff₀ hn_pos).mpr (by linarith [hp.p₂])
    linarith
  have hgb := gaussEnt_B_sub_one n hP
  have hcap : Cap P = (gaussEnt n (1 + P) - gaussEnt n 1) / (n : ℝ) := by
    rw [hgb, mul_div_cancel_left₀ _ hn_pos.ne']
  refine ⟨⟨div_nonneg ENNReal.toReal_nonneg hn_pos.le, div_nonneg ENNReal.toReal_nonneg hn_pos.le,
    hΔ1, hΔ2⟩, ⟨hN1, hN2⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [hkl1]; field_simp [hn_pos.ne', hB_pos.ne']; ring
  · rw [hcap]; ring
  · unfold deficit RMI
    rw [hcap, sub_div, sub_div]
    have hmi1_div := div_le_div_of_nonneg_right hmi1 hn_pos.le
    rw [sub_div] at hmi1_div
    linarith
  · rw [hkl2]; field_simp [hn_pos.ne', hB_pos.ne']; ring
  · rw [hcap]; ring
  · unfold deficit RMI
    rw [hcap, sub_div, sub_div]
    have hmi2_div := div_le_div_of_nonneg_right hmi2 hn_pos.le
    rw [sub_div] at hmi2_div
    linarith

/-! ### Lemma 2 (Smoothed Midpoint Inequality and Perturbed-Arm Lower Bounds, eqs. (7)–(9)) -/

/-- **Lemma 2 (`lem:midpoint`)**: For every centered length-`n` code (`n > 0`), `t ∈ [0, 1]`,
and `s2 ≥ 1` (`a = 1 + t`, `b = 1 - t`):
(7) `(h(Y₊^(σ)|U) + h(Y₋^(σ)|U))/2 - h(σ Z) ≤ h(Y) - h(Z) - n R_MI + (t² / (2 s2)) E[‖X₁ - X₂‖²]`,
(8) `h(Y₊^(σ)|U) - h(σ Z) ≥ h(Y₊^(σ)) - h(b X₂ + σ Z)`,
(9) `h(Y₋^(σ)|U) - h(σ Z) ≥ h(Y₋^(σ)) - h(b X₁ + σ Z)`. -/
theorem lemma_2_midpoint {P t s2 : ℝ} (hn : 0 < n) (hp : c.PowerLE P) (hc : c.IsCentered)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs2 : 1 ≤ s2) :
    let a := 1 + t
    let b := 1 - t
    ((c.condDiffEntLin a b s2 + c.condDiffEntLin b a s2) / 2 - gaussEnt n s2 ≤
      diffEnt (c.linLaw 1 1) 1 - gaussEnt n 1 - (n : ℝ) * c.RMI +
        t ^ 2 / (2 * s2) * c.expDiffSq) ∧
    (diffEnt (c.linLaw a b) s2 - diffEnt (scaleM b c.X₂Law) s2 ≤
      c.condDiffEntLin a b s2 - gaussEnt n s2) ∧
    (diffEnt (c.linLaw b a) s2 - diffEnt (scaleM b c.X₁Law) s2 ≤
      c.condDiffEntLin b a s2 - gaussEnt n s2) := by
  intro a b
  have hs2_pos : 0 < s2 := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  haveI := isProb_unifM G
  haveI := fun u => c.isProb_condLinLaw 1 1 u
  haveI := fun u => c.isProb_condLinLaw a b u
  haveI := fun u => c.isProb_condLinLaw b a u
  haveI := fun u => isProb_smLaw (c.condLinLaw 1 1 u) hs2_pos
  haveI := fun u => isProb_smLaw (c.condLinLaw a b u) hs2_pos
  haveI := fun u => isProb_smLaw (c.condLinLaw b a u) hs2_pos
  -- Eqs. (8) and (9) are immediate from cutset_perturbed_right and cutset_perturbed_left!
  have harm_p : diffEnt (c.linLaw a b) s2 - diffEnt (scaleM b c.X₂Law) s2 ≤
      c.condDiffEntLin a b s2 - gaussEnt n s2 := by
    have h := c.cutset_perturbed_right hp a b hs2_pos; linarith
  have harm_m : diffEnt (c.linLaw b a) s2 - diffEnt (scaleM b c.X₁Law) s2 ≤
      c.condDiffEntLin b a s2 - gaussEnt n s2 := by
    have h := c.cutset_perturbed_left hp b a hs2_pos; linarith
  -- Eq. (7): midpoint convexity of φ_u + Gibbs + parallelogram + degraded DPI!
  have hmid_u : ∀ u : G,
      (diffEnt (c.condLinLaw a b u) s2 + diffEnt (c.condLinLaw b a u) s2) / 2 ≤
        diffEnt (c.condLinLaw 1 1 u) s2 +
          t ^ 2 / (2 * s2) * ∫ p : G × c.Ω₁ × c.Ω₂,
            nsq (c.f₁ (u * p.1⁻¹) p.2.1 - c.f₂ p.1 p.2.2) ∂((unifM G).prod (c.ν₁.prod c.ν₂)) := by
    intro u
    set μu := c.condLinLaw 1 1 u
    set μp := c.condLinLaw a b u
    set μm := c.condLinLaw b a u
    have hmu := c.hasFinSecMom_condLinLaw hp 1 1 u
    have hmp := c.hasFinSecMom_condLinLaw hp a b u
    have hmm := c.hasFinSecMom_condLinLaw hp b a u
    -- Gibbs: diffEnt μp s2 ≤ -∫ log (smPdf μu s2 y) ∂(smLaw μp s2)
    have hgp := diffEnt_le_crossEnt μu μp hs2_pos hs2_pos hmu hmp
    have hgm := diffEnt_le_crossEnt μu μm hs2_pos hs2_pos hmu hmm
    -- Couple (Y, Y₊, Y₋) on Ω_u = (G × Ω₁ × Ω₂) × V n with measure ν_u = (unifM G × ν₁ × ν₂) × gam n s2
    let νu : Measure ((G × c.Ω₁ × c.Ω₂) × V n) := ((unifM G).prod (c.ν₁.prod c.ν₂)).prod (gam n s2)
    haveI : IsProbabilityMeasure νu := by unfold νu; infer_instance
    let y0 : (G × c.Ω₁ × c.Ω₂) × V n → V n := fun q =>
      (1 : ℝ) • c.f₁ (u * q.1.1⁻¹) q.1.2.1 + (1 : ℝ) • c.f₂ q.1.1 q.1.2.2 + q.2
    let yp : (G × c.Ω₁ × c.Ω₂) × V n → V n := fun q =>
      a • c.f₁ (u * q.1.1⁻¹) q.1.2.1 + b • c.f₂ q.1.1 q.1.2.2 + q.2
    let ym : (G × c.Ω₁ × c.Ω₂) × V n → V n := fun q =>
      b • c.f₁ (u * q.1.1⁻¹) q.1.2.1 + a • c.f₂ q.1.1 q.1.2.2 + q.2
    have hy0_m : Measurable y0 := ((c.measurable_condLinMap 1 1 u).comp measurable_fst).add measurable_snd
    have hyp_m : Measurable yp := ((c.measurable_condLinMap a b u).comp measurable_fst).add measurable_snd
    have hym_m : Measurable ym := ((c.measurable_condLinMap b a u).comp measurable_fst).add measurable_snd
    have hmap0 : νu.map y0 = smLaw μu s2 := by
      rw [smLaw_eq_map μu hs2_pos]; unfold μu condLinLaw νu
      conv_rhs =>
        rw [← Measure.map_id (μ := gam n s2),
          Measure.map_prod_map _ (gam n s2) (c.measurable_condLinMap 1 1 u) measurable_id,
          Measure.map_map (by fun_prop) ((c.measurable_condLinMap 1 1 u).prodMap measurable_id)]
      rfl
    have hmapp : νu.map yp = smLaw μp s2 := by
      rw [smLaw_eq_map μp hs2_pos]; unfold μp condLinLaw νu
      conv_rhs =>
        rw [← Measure.map_id (μ := gam n s2),
          Measure.map_prod_map _ (gam n s2) (c.measurable_condLinMap a b u) measurable_id,
          Measure.map_map (by fun_prop) ((c.measurable_condLinMap a b u).prodMap measurable_id)]
      rfl
    have hmapm : νu.map ym = smLaw μm s2 := by
      rw [smLaw_eq_map μm hs2_pos]; unfold μm condLinLaw νu
      conv_rhs =>
        rw [← Measure.map_id (μ := gam n s2),
          Measure.map_prod_map _ (gam n s2) (c.measurable_condLinMap b a u) measurable_id,
          Measure.map_map (by fun_prop) ((c.measurable_condLinMap b a u).prodMap measurable_id)]
      rfl
    -- Pointwise midpoint + parallelogram identity:
    -- -½(log p_u(yp) + log p_u(ym)) ≤ -log p_u(y0) + t²/(2 s2) ‖X₁ - X₂‖²
    have hpt : ∀ q, -(1 / 2 : ℝ) * (Real.log (smPdf μu s2 (yp q)) + Real.log (smPdf μu s2 (ym q))) ≤
        -Real.log (smPdf μu s2 (y0 q)) +
          t ^ 2 / (2 * s2) * nsq (c.f₁ (u * q.1.1⁻¹) q.1.2.1 - c.f₂ q.1.1 q.1.2.2) := fun q => by
      have hmid_eq : (1 / 2 : ℝ) • (yp q + ym q) = y0 q := by
        ext i; simp only [yp, ym, y0, a, b, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
      have hphi := phi_midpoint μu hs2_pos (yp q) (ym q)
      rw [hmid_eq] at hphi
      unfold phi at hphi
      have hpara : (1 / 2 : ℝ) * (nsq (yp q) + nsq (ym q)) - nsq (y0 q) =
          t ^ 2 * nsq (c.f₁ (u * q.1.1⁻¹) q.1.2.1 - c.f₂ q.1.1 q.1.2.2) := by
        unfold nsq
        simp only [yp, ym, y0, a, b, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hdiv : (1 / 2 : ℝ) * (nsq (yp q) / (2 * s2) + nsq (ym q) / (2 * s2)) - nsq (y0 q) / (2 * s2) =
          t ^ 2 / (2 * s2) * nsq (c.f₁ (u * q.1.1⁻¹) q.1.2.1 - c.f₂ q.1.1 q.1.2.2) := by
        rw [show (1 / 2 : ℝ) * (nsq (yp q) / (2 * s2) + nsq (ym q) / (2 * s2)) - nsq (y0 q) / (2 * s2) =
            ((1 / 2 : ℝ) * (nsq (yp q) + nsq (ym q)) - nsq (y0 q)) / (2 * s2) by ring, hpara]
        ring
      linarith
    -- Integrate hpt over νu
    have hi_p : Integrable (fun q => Real.log (smPdf μu s2 (yp q))) νu := by
      have h := integrable_log_smPdf μu (smLaw μp s2) hs2_pos hmu (hasFinSecMom_smLaw μp hs2_pos hmp)
      rw [← hmapp] at h
      exact (integrable_map_measure (measurable_smPdf μu s2).log.aestronglyMeasurable hyp_m.aemeasurable).mp h
    have hi_m : Integrable (fun q => Real.log (smPdf μu s2 (ym q))) νu := by
      have h := integrable_log_smPdf μu (smLaw μm s2) hs2_pos hmu (hasFinSecMom_smLaw μm hs2_pos hmm)
      rw [← hmapm] at h
      exact (integrable_map_measure (measurable_smPdf μu s2).log.aestronglyMeasurable hym_m.aemeasurable).mp h
    have hi_0 : Integrable (fun q => Real.log (smPdf μu s2 (y0 q))) νu := by
      have h := integrable_log_smPdf μu (smLaw μu s2) hs2_pos hmu (hasFinSecMom_smLaw μu hs2_pos hmu)
      rw [← hmap0] at h
      exact (integrable_map_measure (measurable_smPdf μu s2).log.aestronglyMeasurable hy0_m.aemeasurable).mp h
    have hi_diff : Integrable (fun q : (G × c.Ω₁ × c.Ω₂) × V n =>
        nsq (c.f₁ (u * q.1.1⁻¹) q.1.2.1 - c.f₂ q.1.1 q.1.2.2)) νu := by
      have hm_d : HasFinSecMom (c.condLinLaw 1 (-1) u) := c.hasFinSecMom_condLinLaw hp 1 (-1) u
      unfold HasFinSecMom condLinLaw at hm_d
      rw [integrable_map_measure measurable_nsq.aestronglyMeasurable
        (c.measurable_condLinMap 1 (-1) u).aemeasurable] at hm_d
      have hrew : (fun p : G × c.Ω₁ × c.Ω₂ => nsq ((1 : ℝ) • c.f₁ (u * p.1⁻¹) p.2.1 + (-1 : ℝ) • c.f₂ p.1 p.2.2)) =
          fun p => nsq (c.f₁ (u * p.1⁻¹) p.2.1 - c.f₂ p.1 p.2.2) := by
        funext p; congr 1; funext i; simp [sub_eq_add_neg]
      rw [Function.comp_def, hrew] at hm_d
      exact hm_d.comp_fst (gam n s2)
    have hi_0neg : Integrable (fun q => -Real.log (smPdf μu s2 (y0 q))) νu := hi_0.neg
    have hint : ∫ q, -(1 / 2 : ℝ) * (Real.log (smPdf μu s2 (yp q)) + Real.log (smPdf μu s2 (ym q))) ∂νu ≤
        ∫ q, (-Real.log (smPdf μu s2 (y0 q)) +
          t ^ 2 / (2 * s2) * nsq (c.f₁ (u * q.1.1⁻¹) q.1.2.1 - c.f₂ q.1.1 q.1.2.2)) ∂νu :=
      integral_mono ((hi_p.add hi_m).const_mul (-(1 / 2 : ℝ)))
        (hi_0neg.add (hi_diff.const_mul (t ^ 2 / (2 * s2)))) hpt
    rw [integral_const_mul, integral_add hi_p hi_m, integral_add hi_0neg (hi_diff.const_mul _),
      integral_neg, integral_const_mul] at hint
    have hv_p : ∫ q, Real.log (smPdf μu s2 (yp q)) ∂νu = ∫ y, Real.log (smPdf μu s2 y) ∂(smLaw μp s2) := by
      rw [← hmapp, integral_map hyp_m.aemeasurable (measurable_smPdf μu s2).log.aestronglyMeasurable]
    have hv_m : ∫ q, Real.log (smPdf μu s2 (ym q)) ∂νu = ∫ y, Real.log (smPdf μu s2 y) ∂(smLaw μm s2) := by
      rw [← hmapm, integral_map hym_m.aemeasurable (measurable_smPdf μu s2).log.aestronglyMeasurable]
    have hv_0 : ∫ q, Real.log (smPdf μu s2 (y0 q)) ∂νu = -diffEnt μu s2 := by
      unfold diffEnt
      rw [← hmap0, integral_map hy0_m.aemeasurable (measurable_smPdf μu s2).log.aestronglyMeasurable]
      ring
    have hv_d : ∫ q, nsq (c.f₁ (u * q.1.1⁻¹) q.1.2.1 - c.f₂ q.1.1 q.1.2.2) ∂νu =
        ∫ p : G × c.Ω₁ × c.Ω₂, nsq (c.f₁ (u * p.1⁻¹) p.2.1 - c.f₂ p.1 p.2.2)
          ∂((unifM G).prod (c.ν₁.prod c.ν₂)) := by
      unfold νu; rw [integral_prod _ hi_diff]; simp
    rw [hv_p, hv_m, hv_0, hv_d] at hint
    linarith
  -- Average hmid_u over u ∈ G and apply degraded DPI diffEnt_degraded_le
  have havg : (c.condDiffEntLin a b s2 + c.condDiffEntLin b a s2) / 2 ≤
      c.condDiffEntLin 1 1 s2 + t ^ 2 / (2 * s2) * c.expDiffSq := by
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hmid_u u
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hdiv := mul_le_mul_of_nonneg_left hsum
      (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card G)))
    -- Show (1/|G|) ∑ u ∫ ‖X₁ - X₂‖² = c.expDiffSq
    have hexp_eq : (Fintype.card G : ℝ)⁻¹ * ∑ u : G,
        ∫ p : G × c.Ω₁ × c.Ω₂, nsq (c.f₁ (u * p.1⁻¹) p.2.1 - c.f₂ p.1 p.2.2)
          ∂((unifM G).prod (c.ν₁.prod c.ν₂)) = c.expDiffSq := by
      have h1 : ∀ u : G, ∫ p : G × c.Ω₁ × c.Ω₂, nsq (c.f₁ (u * p.1⁻¹) p.2.1 - c.f₂ p.1 p.2.2)
          ∂((unifM G).prod (c.ν₁.prod c.ν₂)) = secMom (c.condLinLaw 1 (-1) u) := fun u => by
        unfold secMom condLinLaw
        rw [integral_map (c.measurable_condLinMap 1 (-1) u).aemeasurable measurable_nsq.aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        dsimp only
        have hsub : c.f₁ (u * p.1⁻¹) p.2.1 - c.f₂ p.1 p.2.2 =
            (1 : ℝ) • c.f₁ (u * p.1⁻¹) p.2.1 + (-1 : ℝ) • c.f₂ p.1 p.2.2 := by
          funext i; simp [sub_eq_add_neg]
        rw [hsub]
      simp_rw [h1]
      have hlin_sec : secMom (c.linLaw 1 (-1)) =
          (Fintype.card G : ℝ)⁻¹ * ∑ u : G, secMom (c.condLinLaw 1 (-1) u) := by
        have hlin_l := c.lintegral_linLaw measurable_nsq.ennreal_ofReal 1 (-1)
        rw [← ofReal_integral_eq_lintegral_ofReal (c.hasFinSecMom_linLaw hp 1 (-1))
          (ae_of_all _ nsq_nonneg)] at hlin_l
        have hr : ∀ u : G, ∫⁻ x, ENNReal.ofReal (nsq x) ∂(c.condLinLaw 1 (-1) u) =
            ENNReal.ofReal (secMom (c.condLinLaw 1 (-1) u)) := fun u =>
          (ofReal_integral_eq_lintegral_ofReal (c.hasFinSecMom_condLinLaw hp 1 (-1) u)
            (ae_of_all _ nsq_nonneg)).symm
        simp_rw [hr] at hlin_l
        rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => secMom_nonneg _),
          ← ENNReal.ofReal_natCast (Fintype.card G),
          ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
          ← ENNReal.ofReal_mul (by positivity)] at hlin_l
        exact (ENNReal.ofReal_eq_ofReal_iff (secMom_nonneg _)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => secMom_nonneg _))).mp hlin_l
      have hI := c.isProb_X₁Law; have hI2 := c.isProb_X₂Law
      have hexp_sec : c.expDiffSq = secMom (c.linLaw 1 (-1)) := by
        unfold expDiffSq secMom linLaw convM scaleM
        rw [Measure.map_prod_map c.X₁Law c.X₂Law (by fun_prop) (by fun_prop),
          Measure.map_map (by fun_prop) (by fun_prop),
          integral_map (by fun_prop) measurable_nsq.aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun p => ?_)
        simp only [Function.comp_apply]
        have hsub : p.1 - p.2 = (1 : ℝ) • p.1 + (-1 : ℝ) • p.2 := by
          funext i; simp [sub_eq_add_neg]
        rw [hsub]; rfl
      rw [hexp_sec, hlin_sec]
    unfold condDiffEntLin
    rw [mul_add, ← mul_assoc, mul_comm ((Fintype.card G : ℝ)⁻¹) (t ^ 2 / (2 * s2)),
      mul_assoc, hexp_eq] at hdiv
    have hrew_lhs : (Fintype.card G : ℝ)⁻¹ * ∑ u : G,
        (diffEnt (c.condLinLaw a b u) s2 + diffEnt (c.condLinLaw b a u) s2) / 2 =
        ((Fintype.card G : ℝ)⁻¹ * ∑ u : G, diffEnt (c.condLinLaw a b u) s2 +
          (Fintype.card G : ℝ)⁻¹ * ∑ u : G, diffEnt (c.condLinLaw b a u) s2) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]; ring
    linarith
  -- Degraded Gaussian DPI averaged over u:
  have hdpi : c.condDiffEntLin 1 1 s2 - gaussEnt n s2 ≤ c.condDiffEntLin 1 1 1 - gaussEnt n 1 := by
    have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
      diffEnt_degraded_le (c.condLinLaw 1 1 u) (c.hasFinSecMom_condLinLaw hp 1 1 u) hs2
    have hdiv := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card G)))
    have hcard_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_sub, ← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul] at hdiv
    unfold condDiffEntLin; linarith
  have hmi_eq : (n : ℝ) * c.RMI = diffEnt (c.linLaw 1 1) 1 - c.condDiffEntLin 1 1 1 := by
    unfold RMI; rw [mul_div_cancel₀ _ hn_pos.ne', c.MI_UY_eq_diffEnt_sub hp]
  refine ⟨by linarith, harm_p, harm_m⟩

/-! ### Proposition 2 (Part 1): Pure Two-Input Reduction (eq. (21)) -/

/-- The pure two-input functional `Φ(X₁, X₂; t, σ)` from Proposition 2 (eq. (21)). -/
noncomputable def twoInputFunctional (t s2 : ℝ) : ℝ :=
  (diffEnt (c.linLaw 1 1) 1 - gaussEnt n 1) + t ^ 2 / (2 * s2) * c.expDiffSq -
    (1 / 2 : ℝ) * ((diffEnt (c.linLaw (1 + t) (1 - t)) s2 - diffEnt (scaleM (1 - t) c.X₂Law) s2) +
      (diffEnt (c.linLaw (1 - t) (1 + t)) s2 - diffEnt (scaleM (1 - t) c.X₁Law) s2))

/-- **Proposition 2 (Part 1, eq. (21))**: For every centered length-`n` code (`n > 0`),
`t ∈ [0, 1]`, and `s2 ≥ 1`, `R_MI ≤ min((I(X₁; T₁) + I(X₂; T₂))/(2n), Φ(X₁, X₂; t, σ)/n)`. -/
theorem proposition_2_part1 {P t s2 : ℝ} (hn : 0 < n) (hP : 0 < P) (hp : c.PowerLE P)
    (hc : c.IsCentered) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs2 : 1 ≤ s2) :
    c.RMI ≤ min
      (((diffEnt c.X₁Law 1 - gaussEnt n 1) + (diffEnt c.X₂Law 1 - gaussEnt n 1)) / (2 * (n : ℝ)))
      (c.twoInputFunctional t s2 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 := c.lemma_1_cutset hn hP hp
  have ⟨h7, h8, h9⟩ := c.lemma_2_midpoint hn hp hc ht0 ht1 hs2
  refine le_min ?_ ?_
  · have hle1 : c.RMI ≤ (diffEnt c.X₁Law 1 - gaussEnt n 1) / (n : ℝ) := by
      have := h1.2.2.1.2.1; have := h1.2.2.1.2.2; unfold deficit at this; linarith
    have hle2 : c.RMI ≤ (diffEnt c.X₂Law 1 - gaussEnt n 1) / (n : ℝ) := by
      have := h1.2.2.2.2.1; have := h1.2.2.2.2.2; unfold deficit at this; linarith
    have : ((diffEnt c.X₁Law 1 - gaussEnt n 1) + (diffEnt c.X₂Law 1 - gaussEnt n 1)) / (2 * (n : ℝ)) =
        ((diffEnt c.X₁Law 1 - gaussEnt n 1) / (n : ℝ) + (diffEnt c.X₂Law 1 - gaussEnt n 1) / (n : ℝ)) / 2 := by
      field_simp [hn_pos.ne']
    linarith
  · rw [le_div_iff₀ hn_pos]
    unfold twoInputFunctional
    linarith

end MACCode

end InfoTheory.PaperProofs.ComputeAndForwardMacBounds
