import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.System

/-! Tower properties: averaging over the posterior of a finite variable and over a fresh noise. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal BigOperators

namespace InfoTheory.PaperProofs.TwoWayRelayStrictConverse

section Tower

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
variable {𝒪 : Type*} [MeasurableSpace 𝒪] {U : Ω → ι} {O : Ω → 𝒪} {Q : ι → 𝒪 → ℝ}

lemma IsPost.tower_nonneg (hQ : IsPost μ U O Q) (hU : Measurable U) (hO : Measurable O)
    {φ : ι → 𝒪 → ℝ} (hφ : ∀ u, Measurable (φ u)) (h0 : ∀ u o, 0 ≤ φ u o)
    (hi : Integrable (fun ω => φ (U ω) (O ω)) μ) :
    Integrable (fun ω => ∑ u, Q u (O ω) * φ u (O ω)) μ ∧
      ∫ ω, φ (U ω) (O ω) ∂μ = ∫ ω, ∑ u, Q u (O ω) * φ u (O ω) ∂μ := by
  have hm : Measurable fun ω => ∑ u, Q u (O ω) * φ u (O ω) :=
    Finset.measurable_sum _ fun u _ => ((hQ.meas u).comp hO).fun_mul ((hφ u).comp hO)
  have hs0 : ∀ ω, 0 ≤ ∑ u, Q u (O ω) * φ u (O ω) := fun ω =>
    Finset.sum_nonneg fun u _ => mul_nonneg (hQ.nonneg _ _) (h0 _ _)
  have h := hQ.disint (fun u o => ENNReal.ofReal (φ u o)) fun u => (hφ u).ennreal_ofReal
  have h2 : ∀ ω, ∑ u, ENNReal.ofReal (Q u (O ω)) * ENNReal.ofReal (φ u (O ω)) =
      ENNReal.ofReal (∑ u, Q u (O ω) * φ u (O ω)) := fun ω => by
    rw [ENNReal.ofReal_sum_of_nonneg fun u _ => mul_nonneg (hQ.nonneg _ _) (h0 _ _)]
    exact Finset.sum_congr rfl fun u _ => (ENNReal.ofReal_mul (hQ.nonneg _ _)).symm
  simp only [h2] at h
  constructor
  · refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hs0), ← h]
    exact hi.lintegral_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => h0 _ _)
      (measurable_eval_finite hφ hU hO).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hs0) hm.aestronglyMeasurable, h]

/-- Averaging a function of `(U,O)` over the posterior of `U`. -/
theorem IsPost.tower (hQ : IsPost μ U O Q) (hU : Measurable U) (hO : Measurable O)
    {φ : ι → 𝒪 → ℝ} (hφ : ∀ u, Measurable (φ u))
    (hi : Integrable (fun ω => φ (U ω) (O ω)) μ) :
    Integrable (fun ω => ∑ u, Q u (O ω) * φ u (O ω)) μ ∧
      ∫ ω, φ (U ω) (O ω) ∂μ = ∫ ω, ∑ u, Q u (O ω) * φ u (O ω) ∂μ := by
  obtain ⟨a1, a2⟩ := hQ.tower_nonneg hU hO (φ := fun u o => max (φ u o) 0)
    (fun u => (hφ u).max measurable_const) (fun _ _ => le_max_right _ _) hi.pos_part
  obtain ⟨b1, b2⟩ := hQ.tower_nonneg hU hO (φ := fun u o => max (-φ u o) 0)
    (fun u => (hφ u).fun_neg.max measurable_const) (fun _ _ => le_max_right _ _) hi.neg_part
  have e : ∀ x : ℝ, x = max x 0 - max (-x) 0 := fun x => by
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have e1 : ∀ ω, ∑ u, Q u (O ω) * φ u (O ω) = ∑ u, Q u (O ω) * max (φ u (O ω)) 0 -
      ∑ u, Q u (O ω) * max (-φ u (O ω)) 0 := fun ω => by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← mul_sub, ← e]
  simp only [e1]
  refine ⟨a1.fun_sub b1, ?_⟩
  rw [integral_sub a1 b1, ← a2, ← b2, ← integral_sub hi.pos_part hi.neg_part]
  exact integral_congr_ae (ae_of_all _ fun ω => e _)

/-- Posterior from a joint density. -/
theorem isPost_of_density {ρ : Measure 𝒪} {c : ℝ≥0∞} {g : ι → 𝒪 → ℝ} [Nonempty ι]
    (hg : ∀ u, Measurable (g u)) (hg0 : ∀ u o, 0 < g u o)
    (hlaw : ∀ h : ι → 𝒪 → ℝ≥0∞, (∀ u, Measurable (h u)) →
      ∫⁻ ω, h (U ω) (O ω) ∂μ = ∑ u, c * ∫⁻ o, h u o * ENNReal.ofReal (g u o) ∂ρ) :
    IsPost μ U O (fun u o => g u o / ∑ v, g v o) where
  meas u := (hg u).fun_div (Finset.measurable_sum _ fun v _ => hg v)
  nonneg u o := div_nonneg (hg0 u o).le (Finset.sum_nonneg fun v _ => (hg0 v o).le)
  sum_one o := by
    rw [← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun v _ => hg0 v o) Finset.univ_nonempty).ne'
  disint h hh := by
    have hS : ∀ o, 0 < ∑ v, g v o := fun o =>
      Finset.sum_pos (fun v _ => hg0 v o) Finset.univ_nonempty
    have hSm : Measurable fun o => ∑ v, g v o := Finset.measurable_sum _ fun v _ => hg v
    rw [hlaw h hh, hlaw (fun _ o => ∑ u, ENNReal.ofReal (g u o / ∑ v, g v o) * h u o)
      (fun _ => Finset.measurable_sum _ fun u _ =>
        ((hg u).fun_div hSm).ennreal_ofReal.fun_mul (hh u))]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    rw [← lintegral_finsetSum _ fun u _ => (hh u).fun_mul (hg u).ennreal_ofReal,
      ← lintegral_finsetSum _ fun v _ => (Finset.measurable_sum _ fun u _ =>
        ((hg u).fun_div hSm).ennreal_ofReal.fun_mul (hh u)).fun_mul (hg v).ennreal_ofReal]
    refine lintegral_congr fun o => ?_
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun v _ => (hg0 v o).le, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_right_comm, ← ENNReal.ofReal_mul (div_nonneg (hg0 u o).le (hS o).le),
      div_mul_cancel₀ _ (hS o).ne', mul_comm]

end Tower

/-! ### Rotations and fresh noise -/

section Rot

variable {n : ℕ}

/-- The normalized combination `(z + l w)/√(1+l²)` of two standard Gaussians is standard. -/
lemma mp_rot (l : ℝ) : MeasurePreserving
    (fun p : V n × V n => (√(1 + l ^ 2))⁻¹ • (p.1 + l • p.2)) ((gam n 1).prod (gam n 1))
      (gam n 1) := by
  have hm : Measurable fun p : V n × V n => (√(1 + l ^ 2))⁻¹ • (p.1 + l • p.2) := by fun_prop
  refine ⟨hm, Measure.ext_of_lintegral _ fun h hh => ?_⟩
  have hc : Measurable fun p : V n × V n => h ((√(1 + l ^ 2))⁻¹ • (p.1 + l • p.2)) := hh.comp hm
  rw [lintegral_map hh hm, lintegral_prod _ hc.aemeasurable, lintegral_gam_rot l hh]

lemma mp_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν) {g : β → ℝ} (hg : Measurable g) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable]

end Rot

namespace Sys

variable {ι κ : Type*} {n : ℕ}
variable [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

/-- The law of the two probe noises. -/
noncomputable abbrev gg (n : ℕ) : Measure (V n × V n) := (gam n 1).prod (gam n 1)

/-- The probe noises are independent of messages and transcript. -/
lemma lintegral_fresh (S : Sys ι κ n) {h : Om ι κ n → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, h ω ∂S.P = ∫⁻ ω : Om ι κ n, (∫⁻ w, h (ω.1, ω.2.1, w) ∂(gg n)) ∂S.P := by
  have hmm : ∀ m, Measurable fun p : Tr n × (V n × V n) => h (m, p.1, p.2) := fun m =>
    hh.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  have hm2 : ∀ m, Measurable fun o : Tr n => ∫⁻ w, h (m, o, w) ∂(gg n) := fun m =>
    (hmm m).lintegral_prod_right'
  have h1 := S.lintegral_P' (h := fun m o => ∫⁻ w, h (m, o, w) ∂(gg n)) hm2
  have h2 := S.lintegral_P hh
  refine h2.trans (Eq.trans ?_ h1.symm)
  refine Finset.sum_congr rfl fun m _ => ?_
  refine congrArg (fun t => wt ι κ * t) ?_
  have hF : Measurable fun o => ENNReal.ofReal (S.F m o) := (S.measurable_F m).ennreal_ofReal
  have hj : Measurable fun p : (V n × V n) × Tr n => h (m, p.2, p.1) * ENNReal.ofReal (S.F m p.2) :=
    ((hmm m).comp measurable_swap).mul (hF.comp measurable_snd)
  refine (lintegral_lintegral_swap (μ := gg n) (ν := (volume : Measure (Tr n)))
    (f := fun w o => h (m, o, w) * ENNReal.ofReal (S.F m o)) hj.aemeasurable).trans ?_
  refine lintegral_congr fun o => ?_
  exact lintegral_mul_const _ ((hmm m).comp measurable_prodMk_left)

/-- Averaging over the probe noises. -/
theorem fresh (S : Sys ι κ n) {f : Om ι κ n → ℝ} (hf : Measurable f) (hi : Integrable f S.P) :
    Integrable (fun ω : Om ι κ n => ∫ w, f (ω.1, ω.2.1, w) ∂(gg n)) S.P ∧
      ∫ ω, f ω ∂S.P = ∫ ω : Om ι κ n, (∫ w, f (ω.1, ω.2.1, w) ∂(gg n)) ∂S.P := by
  let q : Om ι κ n → (ι × κ) × Tr n := fun ω => (ω.1, ω.2.1)
  let e : ((ι × κ) × Tr n) × (V n × V n) → Om ι κ n := fun p => (p.1.1, p.1.2, p.2)
  have hq : Measurable q := by fun_prop
  have he : Measurable e := by fun_prop
  have hprob : IsProbabilityMeasure (S.P.map q) :=
    ⟨by rw [Measure.map_apply hq MeasurableSet.univ]; simp⟩
  have hP : S.P = ((S.P.map q).prod (gg n)).map e := by
    refine Measure.ext_of_lintegral _ fun h hh => ?_
    have hm : Measurable fun p => h (e p) := hh.comp he
    rw [lintegral_map hh he, lintegral_prod _ hm.aemeasurable,
      lintegral_map hm.lintegral_prod_right' hq]
    exact S.lintegral_fresh hh
  have hfe : Measurable fun p => f (e p) := hf.comp he
  have hi2 : Integrable (fun p => f (e p)) ((S.P.map q).prod (gg n)) := by
    rw [hP] at hi
    exact (integrable_map_measure hf.aestronglyMeasurable he.aemeasurable).mp hi
  have hi3 := hi2.integral_prod_left
  have h1 : ∫ ω, f ω ∂S.P = ∫ p, f (e p) ∂((S.P.map q).prod (gg n)) := by
    conv_lhs => rw [hP]
    exact integral_map he.aemeasurable hf.aestronglyMeasurable
  have hsm : AEStronglyMeasurable (fun p => ∫ w, f (e (p, w)) ∂(gg n)) (S.P.map q) := hi3.1
  refine ⟨(integrable_map_measure hsm hq.aemeasurable).mp hi3, ?_⟩
  rw [h1, integral_prod _ hi2]
  exact integral_map hq.aemeasurable hsm

end Sys

end InfoTheory.PaperProofs.TwoWayRelayStrictConverse
