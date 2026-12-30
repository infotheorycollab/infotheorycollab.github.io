import InfoTheory.PaperProofs.ComputeAndForwardMacBoundsSupport.StructuralLemmas

/-!
# Lemmas 1–2 and Proposition 2 (Part 1)

Proves genuinely from first principles (zero external axioms):
- `MACCode.MI_UY_eq_diffEnt_sub`: `I(U; Y) = h(Y) - h(Y | U)`.
- `MACCode.cutset_perturbed_left`, `MACCode.cutset_perturbed_right`:
  the unified 1-step Gibbs proof of `h(a X₁ + b X₂ + √v Z) - h(a X₁ + b X₂ + √v Z | U) ≤
  h(a X₁ + √v Z) - h(√v Z)` (and symmetrically for `b X₂`).
- `lemma_1_cutset`: **Lemma 1** (single-user cut-set entropy-power and divergence bounds, eq. (4)).
- `lemma_2_midpoint`: **Lemma 2** (smoothed midpoint inequality & perturbed-arm lower bounds,
  eqs. (7)–(9)).
- `twoInputFunctional` & `proposition_2_part1`: **Proposition 2** two-input reduction (eq. (21)).
-/

open MeasureTheory ProbabilityTheory Real InformationTheory
open scoped ENNReal NNReal BigOperators
open InfoTheory.PaperProofs.TwoWayRelayStrictConverse

namespace InfoTheory.PaperProofs.ComputeAndForwardMacBounds

namespace MACCode

variable {G : Type} [Group G] [Fintype G] {n : ℕ} (c : MACCode G n)

local instance : MeasurableSpace G := ⊤
local instance : DiscreteMeasurableSpace G := ⟨fun _ => trivial⟩

/-! ### Helper lemmas for `condLinLaw` and `linLaw` -/

lemma measurable_condLinMap (a b : ℝ) (u : G) :
    Measurable fun p : G × c.Ω₁ × c.Ω₂ =>
      a • c.f₁ (u * p.1⁻¹) p.2.1 + b • c.f₂ p.1 p.2.2 := by
  have h1 : Measurable fun p : G × c.Ω₁ × c.Ω₂ => c.f₁ (u * p.1⁻¹) p.2.1 :=
    c.measurable_f₁_pair.comp (((measurable_of_countable (fun w : G => u * w⁻¹)).comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))
  have h2 : Measurable fun p : G × c.Ω₁ × c.Ω₂ => c.f₂ p.1 p.2.2 :=
    c.measurable_f₂_pair.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  exact (h1.const_smul a).add (h2.const_smul b)

lemma lintegral_linLaw {h : V n → ℝ≥0∞} (hh : Measurable h) (a b : ℝ) :
    ∫⁻ x, h x ∂(c.linLaw a b) =
      (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ u : G, ∫⁻ x, h x ∂(c.condLinLaw a b u) := by
  haveI := isProb_unifM G
  haveI := c.isProb_X₁Law
  haveI := c.isProb_X₂Law
  haveI := isProb_scaleM c.X₁Law a
  haveI := isProb_scaleM c.X₂Law b
  -- Expand LHS
  unfold linLaw convM scaleM X₁Law X₂Law
  have hadd_m : Measurable fun p : V n × V n => h (p.1 + p.2) := hh.comp (by fun_prop)
  rw [lintegral_map hh (by fun_prop), lintegral_prod _ hadd_m.aemeasurable]
  dsimp only
  have hadd_y : ∀ x : V n, Measurable fun y : V n => h (x + y) := fun x => hh.comp (by fun_prop)
  have hadd_b : ∀ x : V n, Measurable fun y : V n => h (x + b • y) := fun x => hh.comp (by fun_prop)
  have hm_step1 : ∀ x : V n, ∫⁻ y : V n, h (x + y) ∂Measure.map (fun y => b • y)
      (Measure.map (fun p : G × c.Ω₂ => c.f₂ p.1 p.2) ((unifM G).prod c.ν₂)) =
      ∫⁻ y : V n, h (x + b • y) ∂Measure.map (fun p : G × c.Ω₂ => c.f₂ p.1 p.2) ((unifM G).prod c.ν₂) :=
    fun x => lintegral_map (hadd_y x) (by fun_prop)
  have hm_step2 : ∀ x : V n, ∫⁻ y : V n, h (x + b • y) ∂Measure.map (fun p : G × c.Ω₂ => c.f₂ p.1 p.2)
      ((unifM G).prod c.ν₂) =
      ∫⁻ p : G × c.Ω₂, h (x + b • c.f₂ p.1 p.2) ∂((unifM G).prod c.ν₂) :=
    fun x => lintegral_map (hadd_b x) c.measurable_f₂_pair
  simp_rw [hm_step1, hm_step2]
  rw [lintegral_map (by
    have hm : Measurable fun q : V n × (G × c.Ω₂) => h (q.1 + b • c.f₂ q.2.1 q.2.2) :=
      hh.comp (measurable_fst.add ((c.measurable_f₂_pair.comp measurable_snd).const_smul b))
    exact hm.lintegral_prod_right' (ν := (unifM G).prod c.ν₂)) (by fun_prop)]
  rw [lintegral_map (by
    have hm : Measurable fun q : V n × (G × c.Ω₂) =>
        h (a • q.1 + b • c.f₂ q.2.1 q.2.2) :=
      hh.comp ((measurable_fst.const_smul a).add
        ((c.measurable_f₂_pair.comp measurable_snd).const_smul b))
    exact hm.lintegral_prod_right' (ν := (unifM G).prod c.ν₂)) c.measurable_f₁_pair]
  -- Expand integrals over unifM G × ν₁ and unifM G × ν₂
  have hLHS : ∀ w₁ : G, ∀ θ₁ : c.Ω₁,
      ∫⁻ p₂ : G × c.Ω₂, h (a • c.f₁ w₁ θ₁ + b • c.f₂ p₂.1 p₂.2) ∂((unifM G).prod c.ν₂) =
      (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ w₂ : G, ∫⁻ θ₂ : c.Ω₂,
        h (a • c.f₁ w₁ θ₁ + b • c.f₂ w₂ θ₂) ∂c.ν₂ := fun w₁ θ₁ => by
    have hm2 : Measurable fun p₂ : G × c.Ω₂ => h (a • c.f₁ w₁ θ₁ + b • c.f₂ p₂.1 p₂.2) :=
      hh.comp (measurable_const.add (c.measurable_f₂_pair.const_smul b))
    rw [lintegral_prod _ hm2.aemeasurable, lintegral_unifM]
  simp_rw [hLHS]
  rw [lintegral_prod _ (by
    have hm : Measurable fun p₁ : G × c.Ω₁ =>
        (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ w₂ : G, ∫⁻ θ₂ : c.Ω₂, h (a • c.f₁ p₁.1 p₁.2 + b • c.f₂ w₂ θ₂) ∂c.ν₂ :=
      measurable_const.mul (Finset.measurable_sum _ fun w₂ _ =>
        (hh.comp (((c.measurable_f₁_pair.comp measurable_fst).const_smul a).add
          ((c.mf₂ w₂ |>.comp measurable_snd).const_smul b))).lintegral_prod_right')
    exact hm.aemeasurable), lintegral_unifM]
  -- Expand RHS
  have hRHS : ∀ u : G, ∫⁻ x, h x ∂(c.condLinLaw a b u) =
      (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ w₂ : G, ∫⁻ θ₁ : c.Ω₁, ∫⁻ θ₂ : c.Ω₂,
        h (a • c.f₁ (u * w₂⁻¹) θ₁ + b • c.f₂ w₂ θ₂) ∂c.ν₂ ∂c.ν₁ := fun u => by
    unfold condLinLaw
    have hmc : Measurable fun p : G × c.Ω₁ × c.Ω₂ =>
        h (a • c.f₁ (u * p.1⁻¹) p.2.1 + b • c.f₂ p.1 p.2.2) :=
      hh.comp (c.measurable_condLinMap a b u)
    rw [lintegral_map hh (c.measurable_condLinMap a b u),
      lintegral_prod _ hmc.aemeasurable, lintegral_unifM]
    congr 1
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    have hm12 : Measurable fun p : c.Ω₁ × c.Ω₂ => h (a • c.f₁ (u * w₂⁻¹) p.1 + b • c.f₂ w₂ p.2) :=
      hh.comp ((((c.mf₁ (u * w₂⁻¹)).comp measurable_fst).const_smul a).add
        (((c.mf₂ w₂).comp measurable_snd).const_smul b))
    rw [lintegral_prod _ hm12.aemeasurable]
  simp_rw [hRHS]
  -- Pull out (|G|⁻¹) and swap sums using bijection (w₁, w₂) ↦ (w₁ * w₂, w₂)
  have hpull1 : ∀ w₁ : G, ∫⁻ θ₁ : c.Ω₁, (Fintype.card G : ℝ≥0∞)⁻¹ *
      ∑ w₂ : G, ∫⁻ θ₂ : c.Ω₂, h (a • c.f₁ w₁ θ₁ + b • c.f₂ w₂ θ₂) ∂c.ν₂ ∂c.ν₁ =
      (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ w₂ : G, ∫⁻ θ₁ : c.Ω₁, ∫⁻ θ₂ : c.Ω₂,
        h (a • c.f₁ w₁ θ₁ + b • c.f₂ w₂ θ₂) ∂c.ν₂ ∂c.ν₁ := fun w₁ => by
    have hms : ∀ w₂ : G, Measurable fun θ₁ : c.Ω₁ =>
        ∫⁻ θ₂ : c.Ω₂, h (a • c.f₁ w₁ θ₁ + b • c.f₂ w₂ θ₂) ∂c.ν₂ := fun w₂ =>
      (hh.comp (((c.mf₁ w₁ |>.comp measurable_fst).const_smul a).add
        ((c.mf₂ w₂ |>.comp measurable_snd).const_smul b))).lintegral_prod_right'
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun w₂ _ => hms w₂),
      lintegral_finsetSum _ fun w₂ _ => hms w₂]
  simp_rw [hpull1, ← Finset.mul_sum]
  congr 1; congr 1
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w₂ _ => ?_
  exact (Finset.sum_congr rfl fun w₁ _ => by simp).trans
    (Equiv.sum_comp (Equiv.mulRight w₂) (fun u =>
      ∫⁻ θ₁ : c.Ω₁, ∫⁻ θ₂ : c.Ω₂, h (a • c.f₁ (u * w₂⁻¹) θ₁ + b • c.f₂ w₂ θ₂) ∂c.ν₂ ∂c.ν₁))

lemma hasFinSecMom_condLinLaw {P : ℝ} (hp : c.PowerLE P) (a b : ℝ) (u : G) :
    HasFinSecMom (c.condLinLaw a b u) := by
  haveI := c.isProb_condLinLaw a b u
  refine ⟨measurable_nsq.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ nsq_nonneg)]
  have hlin := c.lintegral_linLaw measurable_nsq.ennreal_ofReal a b
  have hfin : ∫⁻ x, ENNReal.ofReal (nsq x) ∂(c.linLaw a b) < ⊤ := by
    rw [← hasFiniteIntegral_iff_ofReal (ae_of_all _ nsq_nonneg)]
    exact (c.hasFinSecMom_linLaw hp a b).2
  have hle := Finset.single_le_sum (f := fun u' => ∫⁻ x, ENNReal.ofReal (nsq x) ∂(c.condLinLaw a b u'))
    (fun _ _ => zero_le) (Finset.mem_univ u)
  have hcard : (Fintype.card G : ℝ≥0∞)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  rw [hc] at hle
  rw [top_le_iff.mp hle, ENNReal.mul_top hcard] at hlin
  exact hfin.ne hlin

lemma smPdf_linLaw_eq_avg (a b : ℝ) {v : ℝ} (hv : 0 < v) (y : V n) :
    smPdf (c.linLaw a b) v y =
      (Fintype.card G : ℝ)⁻¹ * ∑ u : G, smPdf (c.condLinLaw a b u) v y := by
  haveI := c.isProb_linLaw a b
  haveI := fun u => c.isProb_condLinLaw a b u
  have hgd_m : Measurable fun x : V n => ENNReal.ofReal (gd v (y - x)) :=
    ((measurable_gd v).comp (by fun_prop)).ennreal_ofReal
  have h1 := c.lintegral_linLaw hgd_m a b
  have hlhs : ∫⁻ x, ENNReal.ofReal (gd v (y - x)) ∂(c.linLaw a b) =
      ENNReal.ofReal (smPdf (c.linLaw a b) v y) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_gd_sub _ hv y)
      (ae_of_all _ fun _ => gd_nonneg hv _)).symm
  have hrhs : ∀ u : G, ∫⁻ x, ENNReal.ofReal (gd v (y - x)) ∂(c.condLinLaw a b u) =
      ENNReal.ofReal (smPdf (c.condLinLaw a b u) v y) := fun u =>
    (ofReal_integral_eq_lintegral_ofReal (integrable_gd_sub _ hv y)
      (ae_of_all _ fun _ => gd_nonneg hv _)).symm
  rw [hlhs] at h1
  simp_rw [hrhs] at h1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => smPdf_nonneg _ hv y),
    ← ENNReal.ofReal_natCast (Fintype.card G),
    ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
    ← ENNReal.ofReal_mul (by positivity)] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (smPdf_nonneg _ hv y)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => smPdf_nonneg _ hv y))).mp h1

/-! ### Exact Identity `I(U; Y) = h(Y) - h(Y | U)` -/

theorem MI_UY_eq_diffEnt_sub {P : ℝ} (hp : c.PowerLE P) :
    c.MI_UY = diffEnt (c.linLaw 1 1) 1 - c.condDiffEntLin 1 1 1 := by
  haveI := c.isProb_jointLaw
  haveI := c.isProb_linLaw 1 1
  haveI := fun u => c.isProb_condLinLaw 1 1 u
  haveI := isProb_smLaw (c.linLaw 1 1) one_pos
  haveI := fun u => isProb_smLaw (c.condLinLaw 1 1 u) one_pos
  let Q : G → V n → ℝ := fun u y =>
    (Fintype.card G : ℝ)⁻¹ * smPdf (c.condLinLaw 1 1 u) 1 y / smPdf (c.linLaw 1 1) 1 y
  have hQ_pos : ∀ u y, 0 < Q u y := fun u y =>
    div_pos (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) (smPdf_pos _ one_pos y))
      (smPdf_pos _ one_pos y)
  have hQ_sum : ∀ y, ∑ u : G, Q u y = 1 := fun y => by
    unfold Q
    rw [← Finset.sum_div, ← Finset.mul_sum, ← c.smPdf_linLaw_eq_avg 1 1 one_pos y]
    exact div_self (smPdf_pos _ one_pos y).ne'
  -- Verify IsPost c.jointLaw c.U_rv c.Y_rv Q
  have hpost : IsPost c.jointLaw c.U_rv c.Y_rv Q :=
    { meas := fun u => (measurable_const.mul (measurable_smPdf _ 1)).div (measurable_smPdf _ 1)
      nonneg := fun u y => (hQ_pos u y).le
      sum_one := hQ_sum
      disint := fun h hh => by
        -- Both sides equal (1/|G|) ∑ u, ∫⁻ y, h u y ∂(smLaw (condLinLaw 1 1 u) 1)
        have hLHS : ∫⁻ ω, h (c.U_rv ω) (c.Y_rv ω) ∂c.jointLaw =
            (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ u : G, ∫⁻ y, h u y ∂(smLaw (c.condLinLaw 1 1 u) 1) := by
          unfold jointLaw
          rw [lintegral_prod _ (by
            have hF : Measurable fun p : G × V n => h p.1 p.2 :=
              measurable_from_prod_countable_right hh
            exact (hF.comp (c.measurable_U_rv.prodMk c.measurable_Y_rv)).aemeasurable),
            lintegral_unifM]
          have hcard : (Fintype.card (G × G) : ℝ≥0∞)⁻¹ =
              (Fintype.card G : ℝ≥0∞)⁻¹ * (Fintype.card G : ℝ≥0∞)⁻¹ := by
            rw [Fintype.card_prod, Nat.cast_mul,
              ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
                (Or.inl (ENNReal.natCast_ne_top _))]
          rw [hcard, Fintype.sum_prod_type, Finset.sum_comm, mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          have hbij : ∀ w₂ : G, ∑ w₁ : G, ∫⁻ q : (c.Ω₁ × c.Ω₂) × V n,
              h (w₁ * w₂) (c.f₁ w₁ q.1.1 + c.f₂ w₂ q.1.2 + q.2) ∂((c.ν₁.prod c.ν₂).prod (gam n 1)) =
              ∑ u : G, ∫⁻ q : (c.Ω₁ × c.Ω₂) × V n,
                h u (c.f₁ (u * w₂⁻¹) q.1.1 + c.f₂ w₂ q.1.2 + q.2) ∂((c.ν₁.prod c.ν₂).prod (gam n 1)) :=
            fun w₂ => (Finset.sum_congr rfl fun w₁ _ => by simp).trans
              (Equiv.sum_comp (Equiv.mulRight w₂) (fun u =>
                ∫⁻ q : (c.Ω₁ × c.Ω₂) × V n,
                  h u (c.f₁ (u * w₂⁻¹) q.1.1 + c.f₂ w₂ q.1.2 + q.2) ∂((c.ν₁.prod c.ν₂).prod (gam n 1))))
          simp only [U_rv, Y_rv]
          simp_rw [hbij]
          rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hu_add : Measurable fun p : V n × V n => h u (p.1 + p.2) := (hh u).comp (by fun_prop)
          rw [lintegral_smLaw (c.condLinLaw 1 1 u) one_pos (hh u)]
          unfold condLinLaw
          rw [lintegral_map hu_add.lintegral_prod_right' (c.measurable_condLinMap 1 1 u)]
          dsimp only
          have hu_comp : Measurable fun p : G × c.Ω₁ × c.Ω₂ =>
              ∫⁻ z : V n, h u ((1 : ℝ) • c.f₁ (u * p.1⁻¹) p.2.1 + (1 : ℝ) • c.f₂ p.1 p.2.2 + z) ∂(gam n 1) :=
            hu_add.lintegral_prod_right'.comp (c.measurable_condLinMap 1 1 u)
          rw [lintegral_prod _ hu_comp.aemeasurable, lintegral_unifM]
          congr 1
          refine Finset.sum_congr rfl fun w₂ _ => ?_
          have hq_m : Measurable fun q : (c.Ω₁ × c.Ω₂) × V n =>
              h u (c.f₁ (u * w₂⁻¹) q.1.1 + c.f₂ w₂ q.1.2 + q.2) :=
            (hh u).comp ((((c.mf₁ (u * w₂⁻¹)).comp (measurable_fst.comp measurable_fst)).add
              ((c.mf₂ w₂).comp (measurable_snd.comp measurable_fst))).add measurable_snd)
          rw [lintegral_prod _ hq_m.aemeasurable]
          simp only [one_smul]
        have hRHS : ∫⁻ ω, ∑ u : G, ENNReal.ofReal (Q u (c.Y_rv ω)) * h u (c.Y_rv ω) ∂c.jointLaw =
            (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ u : G, ∫⁻ y, h u y ∂(smLaw (c.condLinLaw 1 1 u) 1) := by
          -- Law of Y_rv under jointLaw is smLaw (linLaw 1 1) 1
          have hmapY : ∀ f : V n → ℝ≥0∞, Measurable f →
              ∫⁻ ω, f (c.Y_rv ω) ∂c.jointLaw = ∫⁻ y, f y ∂(smLaw (c.linLaw 1 1) 1) := fun f hf => by
            have hf_add : Measurable fun p : V n × V n => f (p.1 + p.2) := hf.comp (by fun_prop)
            rw [lintegral_smLaw (c.linLaw 1 1) one_pos hf,
              c.lintegral_linLaw hf_add.lintegral_prod_right' 1 1]
            unfold jointLaw
            have hfY : Measurable fun ω => f (c.Y_rv ω) := hf.comp c.measurable_Y_rv
            rw [lintegral_prod _ hfY.aemeasurable, lintegral_unifM]
            have hcard : (Fintype.card (G × G) : ℝ≥0∞)⁻¹ =
                (Fintype.card G : ℝ≥0∞)⁻¹ * (Fintype.card G : ℝ≥0∞)⁻¹ := by
              rw [Fintype.card_prod, Nat.cast_mul,
                ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
                  (Or.inl (ENNReal.natCast_ne_top _))]
            rw [hcard, Fintype.sum_prod_type, Finset.sum_comm, mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            have hbij : ∀ w₂ : G, ∑ w₁ : G, ∫⁻ q : (c.Ω₁ × c.Ω₂) × V n,
                f (c.f₁ w₁ q.1.1 + c.f₂ w₂ q.1.2 + q.2) ∂((c.ν₁.prod c.ν₂).prod (gam n 1)) =
                ∑ u : G, ∫⁻ q : (c.Ω₁ × c.Ω₂) × V n,
                  f (c.f₁ (u * w₂⁻¹) q.1.1 + c.f₂ w₂ q.1.2 + q.2) ∂((c.ν₁.prod c.ν₂).prod (gam n 1)) :=
              fun w₂ => (Finset.sum_congr rfl fun w₁ _ => by simp).trans
                (Equiv.sum_comp (Equiv.mulRight w₂) (fun u =>
                  ∫⁻ q : (c.Ω₁ × c.Ω₂) × V n,
                    f (c.f₁ (u * w₂⁻¹) q.1.1 + c.f₂ w₂ q.1.2 + q.2) ∂((c.ν₁.prod c.ν₂).prod (gam n 1))))
            simp only [Y_rv]
            simp_rw [hbij]
            rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            unfold condLinLaw
            rw [lintegral_map hf_add.lintegral_prod_right' (c.measurable_condLinMap 1 1 u)]
            dsimp only
            have hf_comp : Measurable fun p : G × c.Ω₁ × c.Ω₂ =>
                ∫⁻ z : V n, f ((1 : ℝ) • c.f₁ (u * p.1⁻¹) p.2.1 + (1 : ℝ) • c.f₂ p.1 p.2.2 + z) ∂(gam n 1) :=
              hf_add.lintegral_prod_right'.comp (c.measurable_condLinMap 1 1 u)
            rw [lintegral_prod _ hf_comp.aemeasurable, lintegral_unifM]
            congr 1
            refine Finset.sum_congr rfl fun w₂ _ => ?_
            have hq_m : Measurable fun q : (c.Ω₁ × c.Ω₂) × V n =>
                f (c.f₁ (u * w₂⁻¹) q.1.1 + c.f₂ w₂ q.1.2 + q.2) :=
              hf.comp ((((c.mf₁ (u * w₂⁻¹)).comp (measurable_fst.comp measurable_fst)).add
                ((c.mf₂ w₂).comp (measurable_snd.comp measurable_fst))).add measurable_snd)
            rw [lintegral_prod _ hq_m.aemeasurable]
            simp only [one_smul]
          have hm_sum : Measurable fun y : V n => ∑ u : G, ENNReal.ofReal (Q u y) * h u y :=
            Finset.measurable_sum _ fun u _ =>
              (((measurable_const.mul (measurable_smPdf _ 1)).div (measurable_smPdf _ 1)).ennreal_ofReal).mul (hh u)
          rw [hmapY _ hm_sum]
          unfold smLaw
          rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_smPdf _ 1).ennreal_ofReal hm_sum]
          simp only [Pi.mul_apply, Finset.mul_sum]
          have hm_u : ∀ u : G, Measurable (fun y : V n =>
              ENNReal.ofReal (smPdf (c.linLaw 1 1) 1 y) * (ENNReal.ofReal (Q u y) * h u y)) :=
            fun u => (measurable_smPdf _ 1).ennreal_ofReal.mul
              ((((measurable_const.mul (measurable_smPdf _ 1)).div (measurable_smPdf _ 1)).ennreal_ofReal).mul (hh u))
          rw [lintegral_finsetSum _ fun u _ => hm_u u]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_smPdf _ 1).ennreal_ofReal (hh u)]
          simp only [Pi.mul_apply]
          have hmu_y : Measurable fun y : V n =>
              ENNReal.ofReal (smPdf (c.condLinLaw 1 1 u) 1 y) * h u y :=
            (measurable_smPdf _ 1).ennreal_ofReal.mul (hh u)
          rw [← lintegral_const_mul _ hmu_y]
          refine lintegral_congr fun y => ?_
          rw [← mul_assoc, ← mul_assoc]
          congr 1
          unfold Q
          rw [← ENNReal.ofReal_mul (smPdf_pos _ one_pos y).le,
            mul_div_cancel₀ _ (smPdf_pos _ one_pos y).ne',
            ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
            ENNReal.ofReal_natCast]
        rw [hLHS, hRHS] }
  -- Now evaluate condEnt via IsPost.condEnt_eq
  rw [MI_UY, hpost.condEnt_eq c.measurable_U_rv c.measurable_Y_rv]
  -- Evaluate ∫ log (Q U Y) ∂jointLaw = -log |G| - condDiffEntLin + diffEnt
  have hlogQ : ∀ u y, Real.log (Q u y) =
      -Real.log (Fintype.card G) + Real.log (smPdf (c.condLinLaw 1 1 u) 1 y) -
        Real.log (smPdf (c.linLaw 1 1) 1 y) := fun u y => by
    unfold Q
    rw [Real.log_div (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
      (smPdf_pos _ one_pos y)).ne' (smPdf_pos _ one_pos y).ne',
      Real.log_mul (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne' (smPdf_pos _ one_pos y).ne',
      Real.log_inv]
  -- Compute integral of each of the 3 terms under jointLaw
  have hm_lin := c.hasFinSecMom_linLaw hp 1 1
  have hm_cond : ∀ u, HasFinSecMom (c.condLinLaw 1 1 u) := fun u => c.hasFinSecMom_condLinLaw hp 1 1 u
  -- Pushforward of (U_rv, Y_rv) under jointLaw: integral of F (U_rv ω) (Y_rv ω)
  have hint_joint : ∀ (F : G → V n → ℝ), (∀ u, Measurable (F u)) →
      (∀ u, Integrable (F u) (smLaw (c.condLinLaw 1 1 u) 1)) →
      Integrable (fun ω => F (c.U_rv ω) (c.Y_rv ω)) c.jointLaw ∧
      ∫ ω, F (c.U_rv ω) (c.Y_rv ω) ∂c.jointLaw =
        (Fintype.card G : ℝ)⁻¹ * ∑ u : G, ∫ y, F u y ∂(smLaw (c.condLinLaw 1 1 u) 1) := by
    intro F hFm hFi
    have hmF : Measurable fun ω => F (c.U_rv ω) (c.Y_rv ω) :=
      measurable_eval_finite hFm c.measurable_U_rv c.measurable_Y_rv
    have hint : Integrable (fun ω => F (c.U_rv ω) (c.Y_rv ω)) c.jointLaw := by
      refine ⟨hmF.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      -- Use hpost.disint with h u y := ‖F u y‖ₑ!
      have hdis := hpost.disint (fun u y => ‖F u y‖ₑ) (fun u => (hFm u).enorm)
      -- Wait: hLHS from hpost gives (1/|G|) ∑ u ∫⁻ ‖F u y‖ₑ ∂smLaw
      -- Even simpler: compute directly via the same decomposition
      have hfin_rhs : (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ u : G, ∫⁻ y, ‖F u y‖ₑ ∂(smLaw (c.condLinLaw 1 1 u) 1) < ⊤ :=
        ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr Fintype.card_pos))
          (ENNReal.sum_lt_top.mpr fun u _ => (hFi u).2)
      -- Show LHS = (1/|G|) ∑ u ∫⁻ ‖F u y‖ₑ ∂smLaw via hpost.disint
      have h1 : ∫⁻ ω, ‖F (c.U_rv ω) (c.Y_rv ω)‖ₑ ∂c.jointLaw =
          (Fintype.card G : ℝ≥0∞)⁻¹ * ∑ u : G, ∫⁻ y, ‖F u y‖ₑ ∂(smLaw (c.condLinLaw 1 1 u) 1) := by
        unfold jointLaw
        rw [lintegral_prod _ hmF.enorm.aemeasurable, lintegral_unifM]
        have hcard : (Fintype.card (G × G) : ℝ≥0∞)⁻¹ =
            (Fintype.card G : ℝ≥0∞)⁻¹ * (Fintype.card G : ℝ≥0∞)⁻¹ := by
          rw [Fintype.card_prod, Nat.cast_mul,
            ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
              (Or.inl (ENNReal.natCast_ne_top _))]
        rw [hcard, Fintype.sum_prod_type, Finset.sum_comm, mul_assoc]
        congr 1; rw [Finset.mul_sum]
        have hbij : ∀ w₂ : G, ∑ w₁ : G, ∫⁻ q : (c.Ω₁ × c.Ω₂) × V n,
            ‖F (w₁ * w₂) (c.f₁ w₁ q.1.1 + c.f₂ w₂ q.1.2 + q.2)‖ₑ ∂((c.ν₁.prod c.ν₂).prod (gam n 1)) =
            ∑ u : G, ∫⁻ q : (c.Ω₁ × c.Ω₂) × V n,
              ‖F u (c.f₁ (u * w₂⁻¹) q.1.1 + c.f₂ w₂ q.1.2 + q.2)‖ₑ ∂((c.ν₁.prod c.ν₂).prod (gam n 1)) :=
          fun w₂ => (Finset.sum_congr rfl fun w₁ _ => by simp).trans
            (Equiv.sum_comp (Equiv.mulRight w₂) (fun u =>
              ∫⁻ q : (c.Ω₁ × c.Ω₂) × V n,
                ‖F u (c.f₁ (u * w₂⁻¹) q.1.1 + c.f₂ w₂ q.1.2 + q.2)‖ₑ ∂((c.ν₁.prod c.ν₂).prod (gam n 1))))
        simp only [U_rv, Y_rv]
        simp_rw [hbij]; rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hFu_add : Measurable fun p : V n × V n => ‖F u (p.1 + p.2)‖ₑ :=
          (hFm u).eNorm.comp (by fun_prop)
        rw [lintegral_smLaw (c.condLinLaw 1 1 u) one_pos (hFm u).eNorm]
        unfold condLinLaw
        rw [lintegral_map hFu_add.lintegral_prod_right' (c.measurable_condLinMap 1 1 u)]
        dsimp only
        have hFu_comp : Measurable fun p : G × c.Ω₁ × c.Ω₂ =>
            ∫⁻ z : V n, ‖F u ((1 : ℝ) • c.f₁ (u * p.1⁻¹) p.2.1 + (1 : ℝ) • c.f₂ p.1 p.2.2 + z)‖ₑ ∂(gam n 1) :=
          hFu_add.lintegral_prod_right'.comp (c.measurable_condLinMap 1 1 u)
        rw [lintegral_prod _ hFu_comp.aemeasurable, lintegral_unifM]
        congr 1; refine Finset.sum_congr rfl fun w₂ _ => ?_
        have hq_m : Measurable fun q : (c.Ω₁ × c.Ω₂) × V n =>
            ‖F u (c.f₁ (u * w₂⁻¹) q.1.1 + c.f₂ w₂ q.1.2 + q.2)‖ₑ :=
          (hFm u).eNorm.comp ((((c.mf₁ (u * w₂⁻¹)).comp (measurable_fst.comp measurable_fst)).add
            ((c.mf₂ w₂).comp (measurable_snd.comp measurable_fst))).add measurable_snd)
        rw [lintegral_prod _ hq_m.aemeasurable]
        simp only [one_smul]
      rw [h1]; exact hfin_rhs
    refine ⟨hint, ?_⟩
    -- Evaluate Bochner integral using integral_prod and integral_unifM
    unfold jointLaw
    rw [integral_prod _ hint, integral_unifM]
    have hcard : (Fintype.card (G × G) : ℝ)⁻¹ = (Fintype.card G : ℝ)⁻¹ * (Fintype.card G : ℝ)⁻¹ := by
      rw [Fintype.card_prod, Nat.cast_mul, mul_inv]
    rw [hcard, Fintype.sum_prod_type, Finset.sum_comm, mul_assoc]
    congr 1; rw [Finset.mul_sum]
    have hbij : ∀ w₂ : G, ∑ w₁ : G, ∫ q : (c.Ω₁ × c.Ω₂) × V n,
        F (w₁ * w₂) (c.f₁ w₁ q.1.1 + c.f₂ w₂ q.1.2 + q.2) ∂((c.ν₁.prod c.ν₂).prod (gam n 1)) =
        ∑ u : G, ∫ q : (c.Ω₁ × c.Ω₂) × V n,
          F u (c.f₁ (u * w₂⁻¹) q.1.1 + c.f₂ w₂ q.1.2 + q.2) ∂((c.ν₁.prod c.ν₂).prod (gam n 1)) :=
      fun w₂ => (Finset.sum_congr rfl fun w₁ _ => by simp).trans
        (Equiv.sum_comp (Equiv.mulRight w₂) (fun u =>
          ∫ q : (c.Ω₁ × c.Ω₂) × V n,
            F u (c.f₁ (u * w₂⁻¹) q.1.1 + c.f₂ w₂ q.1.2 + q.2) ∂((c.ν₁.prod c.ν₂).prod (gam n 1))))
    simp only [U_rv, Y_rv]
    simp_rw [hbij]; rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_smLaw (c.condLinLaw 1 1 u) one_pos (hFm u)]
    have hprod_i : Integrable (fun p : V n × V n => F u (p.1 + p.2)) ((c.condLinLaw 1 1 u).prod (gam n 1)) :=
      (integrable_smLaw_iff _ one_pos (hFm u)).mp (hFi u)
    rw [integral_prod _ hprod_i]
    unfold condLinLaw
    rw [integral_map (c.measurable_condLinMap 1 1 u).aemeasurable
      hprod_i.integral_prod_left.aestronglyMeasurable]
    dsimp only
    have hcomp_i : Integrable (fun p : G × c.Ω₁ × c.Ω₂ =>
        ∫ z : V n, F u ((1 : ℝ) • c.f₁ (u * p.1⁻¹) p.2.1 + (1 : ℝ) • c.f₂ p.1 p.2.2 + z) ∂(gam n 1))
        ((unifM G).prod (c.ν₁.prod c.ν₂)) := by
      simpa only [Function.comp_def] using
        (integrable_map_measure hprod_i.integral_prod_left.aestronglyMeasurable
          (c.measurable_condLinMap 1 1 u).aemeasurable).mp hprod_i.integral_prod_left
    rw [integral_prod _ hcomp_i, integral_unifM]
    congr 1; refine Finset.sum_congr rfl fun w₂ _ => ?_
    have hq_i : Integrable (fun q : (c.Ω₁ × c.Ω₂) × V n =>
        F u (c.f₁ (u * w₂⁻¹) q.1.1 + c.f₂ w₂ q.1.2 + q.2)) ((c.ν₁.prod c.ν₂).prod (gam n 1)) := by
      have hqm : Measurable fun q : (c.Ω₁ × c.Ω₂) × V n =>
          F u (c.f₁ (u * w₂⁻¹) q.1.1 + c.f₂ w₂ q.1.2 + q.2) :=
        (hFm u).comp ((((c.mf₁ (u * w₂⁻¹)).comp (measurable_fst.comp measurable_fst)).add
          ((c.mf₂ w₂).comp (measurable_snd.comp measurable_fst))).add measurable_snd)
      refine ⟨hqm.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have hfin_j : ∫⁻ ω, ‖F (c.U_rv ω) (c.Y_rv ω)‖ₑ ∂c.jointLaw < ⊤ := hint.2
      unfold jointLaw at hfin_j
      rw [lintegral_prod _ hmF.eNorm.aemeasurable, lintegral_unifM] at hfin_j
      simp only [U_rv, Y_rv] at hfin_j
      have hcard_ne : (Fintype.card (G × G) : ℝ≥0∞)⁻¹ ≠ 0 :=
        ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
      have hle := Finset.single_le_sum (f := fun p : G × G =>
        ∫⁻ q : (c.Ω₁ × c.Ω₂) × V n, ‖F (p.1 * p.2) (c.f₁ p.1 q.1.1 + c.f₂ p.2 q.1.2 + q.2)‖ₑ
          ∂((c.ν₁.prod c.ν₂).prod (gam n 1)))
        (fun _ _ => zero_le) (Finset.mem_univ (u * w₂⁻¹, w₂))
      simp only [inv_mul_cancel_right] at hle
      by_contra hc; rw [not_lt, top_le_iff] at hc
      rw [hc] at hle; rw [top_le_iff.mp hle, ENNReal.mul_top hcard_ne] at hfin_j
      exact lt_irrefl ⊤ hfin_j
    rw [integral_prod _ hq_i]
    simp only [one_smul]
  have h1 := hint_joint (fun u y => Real.log (smPdf (c.condLinLaw 1 1 u) 1 y))
    (fun u => (measurable_smPdf _ 1).log)
    (fun u => integrable_log_smPdf _ _ one_pos (hm_cond u) (hasFinSecMom_smLaw _ one_pos (hm_cond u)))
  have h2 := hint_joint (fun _ y => Real.log (smPdf (c.linLaw 1 1) 1 y))
    (fun _ => (measurable_smPdf _ 1).log)
    (fun u => integrable_log_smPdf _ _ one_pos hm_lin (hasFinSecMom_smLaw _ one_pos (hm_cond u)))
  have h3 : ∫ ω, Real.log (Q (c.U_rv ω) (c.Y_rv ω)) ∂c.jointLaw =
      -Real.log (Fintype.card G) +
        (Fintype.card G : ℝ)⁻¹ * ∑ u : G, ∫ y, Real.log (smPdf (c.condLinLaw 1 1 u) 1 y)
          ∂(smLaw (c.condLinLaw 1 1 u) 1) -
        (Fintype.card G : ℝ)⁻¹ * ∑ u : G, ∫ y, Real.log (smPdf (c.linLaw 1 1) 1 y)
          ∂(smLaw (c.condLinLaw 1 1 u) 1) := by
    have hrew : (fun ω => Real.log (Q (c.U_rv ω) (c.Y_rv ω))) = fun ω =>
        (-Real.log (Fintype.card G) + Real.log (smPdf (c.condLinLaw 1 1 (c.U_rv ω)) 1 (c.Y_rv ω))) -
          Real.log (smPdf (c.linLaw 1 1) 1 (c.Y_rv ω)) := funext fun ω => hlogQ _ _
    have h1' : Integrable (fun ω =>
        -Real.log (Fintype.card G) + Real.log (smPdf (c.condLinLaw 1 1 (c.U_rv ω)) 1 (c.Y_rv ω)))
        c.jointLaw := (integrable_const _).add h1.1
    rw [hrew, integral_sub h1' h2.1, integral_add (integrable_const _) h1.1, h1.2, h2.2]
    simp
  -- Also (1/|G|) ∑ u ∫ log (smPdf linLaw) ∂(smLaw condLinLaw u) = ∫ log (smPdf linLaw) ∂(smLaw linLaw) = -diffEnt linLaw
  have h4 : (Fintype.card G : ℝ)⁻¹ * ∑ u : G, ∫ y, Real.log (smPdf (c.linLaw 1 1) 1 y)
      ∂(smLaw (c.condLinLaw 1 1 u) 1) = -diffEnt (c.linLaw 1 1) 1 := by
    unfold diffEnt
    have hle : ∀ y, 0 ≤ -Real.log (smPdf (c.linLaw 1 1) 1 y) - lz n 1 := fun y => by
      linarith [log_smPdf_le (c.linLaw 1 1) one_pos y]
    -- Use smLaw (linLaw 1 1) 1 = (1/|G|) ∑ u, smLaw (condLinLaw 1 1 u) 1
    have hsm_avg : smLaw (c.linLaw 1 1) 1 =
        (Fintype.card G : ℝ≥0∞)⁻¹ • ∑ u : G, smLaw (c.condLinLaw 1 1 u) 1 := by
      refine Measure.ext fun s hs => ?_
      have hind : Measurable (s.indicator (1 : V n → ℝ≥0∞)) := measurable_const.indicator hs
      have hind_add : Measurable fun p : V n × V n => s.indicator (1 : V n → ℝ≥0∞) (p.1 + p.2) :=
        hind.comp (by fun_prop)
      rw [← lintegral_indicator_one hs, lintegral_smLaw _ one_pos hind,
        c.lintegral_linLaw hind_add.lintegral_prod_right' 1 1]
      simp_rw [← lintegral_smLaw _ one_pos hind, lintegral_indicator_one hs]
      have hsum_apply : ∀ (S : Finset G),
          (∑ u ∈ S, smLaw (c.condLinLaw 1 1 u) 1) s =
            ∑ u ∈ S, (smLaw (c.condLinLaw 1 1 u) 1) s := fun S => by
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a S ha ih => simp [Finset.sum_cons, Measure.add_apply, ih]
      rw [Measure.smul_apply, smul_eq_mul, hsum_apply Finset.univ]
    have hint_sum : ∀ (S : Finset G),
        Integrable (fun y => Real.log (smPdf (c.linLaw 1 1) 1 y))
          (∑ u ∈ S, smLaw (c.condLinLaw 1 1 u) 1) ∧
        ∫ y, Real.log (smPdf (c.linLaw 1 1) 1 y) ∂(∑ u ∈ S, smLaw (c.condLinLaw 1 1 u) 1) =
        ∑ u ∈ S, ∫ y, Real.log (smPdf (c.linLaw 1 1) 1 y) ∂(smLaw (c.condLinLaw 1 1 u) 1) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp [integrable_zero_measure]
      | cons a S ha ih =>
        have ha_int := integrable_log_smPdf _ _ one_pos hm_lin (hasFinSecMom_smLaw _ one_pos (hm_cond a))
        rw [Finset.sum_cons, Finset.sum_cons]
        exact ⟨ha_int.add_measure ih.1, by rw [integral_add_measure ha_int ih.1, ih.2]⟩
    rw [hsm_avg, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
      (hint_sum Finset.univ).2]
    ring
  rw [h3, h4]
  unfold condDiffEntLin diffEnt
  simp only [Finset.sum_neg_distrib]
  ring

end MACCode

end InfoTheory.PaperProofs.ComputeAndForwardMacBounds
