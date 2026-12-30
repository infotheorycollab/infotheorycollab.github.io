import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.Commuting
import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.GLInvariance
import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.TwoScale

/-! # Sharpness of `K_*` and the exponents of commuting data (Theorem 2) -/

noncomputable section
namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open MeasureTheory ProbabilityTheory InformationTheory Real Module
open scoped ENNReal RealInnerProductSpace

section Ball
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- The standard Gaussian conditioned on the unit ball around `z`. -/
def ballLaw (z : W) : Measure W := (stdGaussian W)[|Metric.closedBall z 1]

theorem stdGaussian_ball_ne_zero (z : W) : stdGaussian W (Metric.closedBall z 1) ≠ 0 := by
  intro h
  have h1 := volume_ac_stdGaussian h
  have h2 : (volume : Measure W) (Metric.ball z 1) = 0 :=
    measure_mono_null Metric.ball_subset_closedBall h1
  exact (Metric.measure_ball_pos volume z one_pos).ne' h2

instance (z : W) : IsProbabilityMeasure (ballLaw z) :=
  cond_isProbabilityMeasure (stdGaussian_ball_ne_zero z)

theorem ae_mem_ballLaw (z : W) : ∀ᵐ x ∂(ballLaw z), x ∈ Metric.closedBall z 1 :=
  ae_cond_mem measurableSet_closedBall

theorem isAdm_ballLaw (z : W) : IsAdm (ballLaw z) := by
  have h0 := stdGaussian_ball_ne_zero z
  set p := stdGaussian W (Metric.closedBall z 1) with hp
  have hpt : p ≠ ∞ := measure_ne_top _ _
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos h0 hpt
  have hp1 : p.toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := stdGaussian W)
      (s := Metric.closedBall z 1))
  refine isAdm_of_kl ?_ ?_
  · refine Integrable.of_bound (by fun_prop) ((‖z‖ + 1) ^ 2) ?_
    filter_upwards [ae_mem_ballLaw z] with x hx
    rw [norm_pow, norm_norm]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h1 : ‖x - z‖ ≤ 1 := by rwa [← dist_eq_norm]
    have h2 := norm_add_le z (x - z)
    rw [add_sub_cancel] at h2
    linarith
  · refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (klDiv_le_log_of_le (K := p.toReal⁻¹) _ _ ((one_le_inv₀ hp0).mpr hp1) ?_)
    rw [← ENNReal.toReal_inv, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr h0)]
    change p⁻¹ • (stdGaussian W).restrict _ ≤ p⁻¹ • stdGaussian W
    gcongr
    exact Measure.restrict_le_self

/-- Mixtures of admissible laws are admissible. -/
theorem IsAdm.mix {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) {P Q : Measure W} (hP : IsAdm P)
    (hQ : IsAdm Q) : IsAdm (mix ε P Q) := by
  have := hP.prob
  have := hQ.prob
  have := isProbabilityMeasure_mix P Q h0 h1
  exact isAdm_of_kl ((hP.sq.smul_measure ENNReal.ofReal_ne_top).add_measure
    (hQ.sq.smul_measure ENNReal.ofReal_ne_top))
    (klDiv_mix P Q _ h0 h1 hP.kl_ne_top hQ.kl_ne_top).1

end Ball

variable {ι : Type*} [Fintype ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {H : ι → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
  [∀ j, FiniteDimensional ℝ (H j)] [∀ j, MeasurableSpace (H j)] [∀ j, BorelSpace (H j)]

theorem blockDeficit_mix {r : ℕ} (A : ι → BlockSet r) (c : ι → ℝ) (t : ℝ)
    (f g u : BlockSet r → ℝ) :
    blockDeficit A c (fun T => (1 - t) * f T + t * g T + u T) =
      (1 - t) * blockDeficit A c f + t * blockDeficit A c g + blockDeficit A c u := by
  unfold blockDeficit
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
  have h1 : ∀ j, c j * ((1 - t) * f (A j)) = (1 - t) * (c j * f (A j)) := fun j => by ring
  have h2 : ∀ j, c j * (t * g (A j)) = t * (c j * g (A j)) := fun j => by ring
  simp_rw [h1, h2]
  ring

theorem blockTC_mix {r : ℕ} (t : ℝ) (f g u : BlockSet r → ℝ) :
    blockTotalCorrelation (fun T => (1 - t) * f T + t * g T + u T) =
      (1 - t) * blockTotalCorrelation f + t * blockTotalCorrelation g +
        blockTotalCorrelation u := by
  unfold blockTotalCorrelation
  simp_rw [Finset.sum_add_distrib]
  rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
  ring

namespace Datum
variable {D : Datum ι V H} (hU : D.dep = ⊥)

/-- The law of the blocks in `T` depends only on the block laws in `T`. -/
theorem map_PT_blockProd_congr {ρ σ : ∀ i, Measure (D.Vb i)} [∀ i, IsProbabilityMeasure (ρ i)]
    [∀ i, IsProbabilityMeasure (σ i)] {T : BlockSet D.r} (h : ∀ i ∈ T, ρ i = σ i) :
    (D.blockProd hU ρ).map (D.PT T) = (D.blockProd hU σ).map (D.PT T) := by
  classical
  let f : ∀ i, D.Vb i → D.Vb i := fun i y => if i ∈ T then y else 0
  have hf : ∀ i, Measurable (f i) := fun i => by
    by_cases hi : i ∈ T
    · simp only [f, if_pos hi]; exact measurable_id
    · simp only [f, if_neg hi]; exact measurable_const
  have key : ∀ (τ : ∀ i, Measure (D.Vb i)) [∀ i, IsProbabilityMeasure (τ i)],
      (D.blockProd hU τ).map (D.PT T) =
        (Measure.pi fun i => (τ i).map (f i)).map (compEquiv (isDecomp_Vb hU)).symm := by
    intro τ _
    have hp : ∀ i, IsProbabilityMeasure ((τ i).map (f i)) := fun i => isProb_map _ (hf i)
    have hm : Measurable fun (x : ∀ i, D.Vb i) i => f i (x i) :=
      measurable_pi_iff.mpr fun i => (hf i).comp (measurable_pi_apply i)
    unfold blockProd compProd
    rw [← Measure.pi_map_pi fun i => (hf i).aemeasurable,
      Measure.map_map (D.PT T).measurable (compEquiv (isDecomp_Vb hU)).symm.measurable,
      Measure.map_map (compEquiv (isDecomp_Vb hU)).symm.measurable
        hm]
    congr 1
    ext y
    change D.PT T (∑ i, (y i : V)) = ∑ i, ((f i (y i) : D.Vb i) : V)
    have hs : ∀ i, (D.Vb i).starProjection (∑ k, (y k : V)) = y i := fun i =>
      congrArg Subtype.val (congrFun ((compEquiv (isDecomp_Vb hU)).right_inv y) i)
    rw [PT_apply]
    simp_rw [hs]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T), Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_eq_zero (s := Finset.univ.filter fun i => i ∉ T), add_zero]
    · exact Finset.sum_congr rfl fun i hi => by simp only [f, if_pos hi]
    · intro i hi
      simp only [f, if_neg (Finset.mem_filter.mp hi).2, ZeroMemClass.coe_zero]
  rw [key ρ, key σ]
  congr 2
  funext i
  by_cases hi : i ∈ T
  · rw [h i hi]
  · have h0 : f i = fun _ => 0 := funext fun y => by simp only [f, if_neg hi]
    rw [h0, Measure.map_const, Measure.map_const, measure_univ, measure_univ]

include hU in
/-- **Theorem 2(b), sharpness.** There is a family of admissible laws, indexed by
`t ∈ (0, 1/2)`, with positive deficit tending to zero and `D(X_t ‖ E) = K_* δ(X_t)`. -/
theorem IsGeom.exists_sharp_family (hG : D.IsGeom) (hr : 2 ≤ D.r) :
    ∃ X : ℝ → Measure V, (∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), IsAdm (X t) ∧ 0 < D.deficit (X t) ∧
        D.klE (X t) = ENNReal.ofReal (D.Kstar hr * D.deficit (X t))) ∧
      Filter.Tendsto (fun t => D.deficit (X t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  classical
  obtain ⟨S, hS2, hS⟩ := commutingConstant_step_sharp D.blk D.c hr D.cpos
    (balance hG.resolve) incident_injective
  have hex : ∀ i, ∃ e : D.Vb i, ‖e‖ = 1 := fun i => by
    have : Nontrivial (D.Vb i) := Submodule.nontrivial_iff_ne_bot.mpr (Vb_ne_bot i)
    exact exists_norm_eq _ zero_le_one
  choose e he using hex
  let ρ : ∀ i, Measure (D.Vb i) := fun i => ballLaw 0
  let σ : ∀ i, Measure (D.Vb i) := fun i => if i ∈ S then ballLaw ((3 : ℝ) • e i) else ballLaw 0
  have hσp : ∀ i, IsAdm (σ i) := fun i => by
    simp only [σ]; split_ifs <;> exact isAdm_ballLaw _
  have hρp : ∀ i, IsAdm (ρ i) := fun i => isAdm_ballLaw _
  have := fun i => (hσp i).prob
  have := fun i => (hρp i).prob
  let P := D.blockProd hU ρ
  let Q := D.blockProd hU σ
  have hPm : P ∈ D.extremizers := hG.blockProd_mem hU hρp
  have hQm : Q ∈ D.extremizers := hG.blockProd_mem hU hσp
  have hPp : IsProbabilityMeasure P := hPm.1.prob
  have hQp : IsProbabilityMeasure Q := hQm.1.prob
  let X : ℝ → Measure V := fun t => mix t P Q
  have hadm : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), IsAdm (X t) := fun t ht =>
    hPm.1.mix ht.1 (by linarith [ht.2]) hQm.1
  have hlab : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ T : BlockSet D.r,
      labelInfo t (P.map (D.PT T)) (Q.map (D.PT T)) = binEntropy t * hit S T := by
    intro t ht T
    have ht1 : t < 1 := by linarith [ht.2]
    have := isProb_map P (D.PT T).measurable
    have := isProb_map Q (D.PT T).measurable
    by_cases hST : (S ∩ T).Nonempty
    · obtain ⟨i, hi⟩ := hST
      have hiS := (Finset.mem_inter.mp hi).1
      have hiT := (Finset.mem_inter.mp hi).2
      have hh : hit S T = 1 := by simp [hit, show (S ∩ T).Nonempty from ⟨i, hi⟩]
      rw [hh, mul_one]
      let s : Set V := D.pr i ⁻¹' Metric.closedBall ((3 : ℝ) • e i) 1
      have hs : MeasurableSet s := (D.pr i).measurable measurableSet_closedBall
      have hpre : (D.PT T) ⁻¹' s = s := by
        ext x
        have hx : D.pr i (D.PT T x) = D.pr i x := by
          refine Subtype.ext ?_
          change (D.Vb i).starProjection (D.PT T x) = (D.Vb i).starProjection x
          rw [star_PT, if_pos hiT]
        change D.pr i (D.PT T x) ∈ Metric.closedBall ((3 : ℝ) • e i) 1 ↔
          D.pr i x ∈ Metric.closedBall ((3 : ℝ) • e i) 1
        rw [hx]
      refine labelInfo_of_singular _ _ ht.1 ht1 hs ?_ ?_
      · rw [Measure.map_apply (D.PT T).measurable hs, hpre,
          ← Measure.map_apply (D.pr i).measurable measurableSet_closedBall, map_pr_blockProd]
        change ballLaw 0 _ = 0
        refine measure_mono_null ?_ (ae_iff.mp (ae_mem_ballLaw (0 : D.Vb i)))
        intro y hy hy'
        have h1 : ‖y - (3 : ℝ) • e i‖ ≤ 1 := by rwa [← dist_eq_norm]
        have h2 : ‖y‖ ≤ 1 := by simpa using hy'
        have h3 : ‖(3 : ℝ) • e i‖ = 3 := by rw [norm_smul, he i]; norm_num
        have h4 := norm_sub_norm_le ((3 : ℝ) • e i) y
        rw [norm_sub_rev, h3] at h4
        linarith
      · rw [Measure.map_apply (D.PT T).measurable hs.compl, Set.preimage_compl, hpre,
          ← Set.preimage_compl, ← Measure.map_apply (D.pr i).measurable
            measurableSet_closedBall.compl, map_pr_blockProd]
        simp only [σ, if_pos hiS]
        exact ae_iff.mp (ae_mem_ballLaw ((3 : ℝ) • e i))
    · have hh : hit S T = 0 := by simp [hit, hST]
      rw [hh, mul_zero]
      have : P.map (D.PT T) = Q.map (D.PT T) := by
        refine map_PT_blockProd_congr hU fun i hi => ?_
        have : i ∉ S := fun hiS => hST ⟨i, Finset.mem_inter.mpr ⟨hiS, hi⟩⟩
        simp only [ρ, σ, if_neg this]
      rw [this]
      exact labelInfo_self _ ht.1 ht1
  have hent : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), (fun T => -D.blkKL (X t) T) =
      fun T => (1 - t) * (-D.blkKL P T) + t * (-D.blkKL Q T) + binEntropy t * hit S T := by
    intro t ht
    have ht1 : t < 1 := by linarith [ht.2]
    funext T
    have := isProb_map P (D.PT T).measurable
    have := isProb_map Q (D.PT T).measurable
    have := isProb_map (stdGaussian V) (D.PT T).measurable
    have h1 := (klDiv_mix (P.map (D.PT T)) (Q.map (D.PT T)) ((stdGaussian V).map (D.PT T))
      ht.1 ht1 (blkKL_ne_top hPm.1 T) (blkKL_ne_top hQm.1 T)).2
    rw [hlab t ht T, ← map_mix (D.PT T).measurable] at h1
    unfold blkKL
    rw [h1]
    ring
  have hδ : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), D.deficit (X t) =
      blockDeficit D.blk D.c fun T => binEntropy t * hit S T := by
    intro t ht
    rw [hG.deficit_eq_block hU (hadm t ht), hent t ht, blockDeficit_mix,
      ← hG.deficit_eq_block hU hPm.1, ← hG.deficit_eq_block hU hQm.1, hPm.2, hQm.2]
    ring
  have hT : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), D.blkTC (X t) =
      blockTotalCorrelation fun T => binEntropy t * hit S T := by
    intro t ht
    have h1 : D.blkTC P = 0 := IsGeom.blkTC_blockProd hU hρp
    have h2 : D.blkTC Q = 0 := IsGeom.blkTC_blockProd hU hσp
    unfold blkTC at h1 h2 ⊢
    rw [hent t ht, blockTC_mix, h1, h2]
    ring
  have hpos : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < binEntropy t := fun t ht =>
    binEntropy_pos ht.1 (by linarith [ht.2])
  refine ⟨X, fun t ht => ⟨hadm t ht, ?_, ?_⟩, ?_⟩
  · rw [hδ t ht]; exact (hS _ (hpos t ht)).1
  · rw [hG.klE_eq hU hr (hadm t ht), hT t ht, hδ t ht, (hS _ (hpos t ht)).2]
    rfl
  · have h1 : ∀ s : ℝ, blockDeficit D.blk D.c (fun T => s * hit S T) =
        s * blockDeficit D.blk D.c (fun T => hit S T) := fun s => by
      unfold blockDeficit
      rw [mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 := binEntropy_tendsto_right_zero.mul_const (blockDeficit D.blk D.c fun T => hit S T)
    rw [zero_mul] at h2
    refine h2.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    rw [hδ t ht, h1]

theorem l1Dist_self (μ : Measure V) : l1Dist μ μ = 0 := by simp [l1Dist]

theorem w2Dist_self (μ : Measure V) : w2Dist μ μ = 0 := by
  have hm : Measurable (fun x : V => (x, x)) := measurable_id.prodMk measurable_id
  have h1 : (μ.map fun x : V => (x, x)).fst = μ := by
    rw [Measure.fst, Measure.map_map measurable_fst hm]; exact Measure.map_id
  have h2 : (μ.map fun x : V => (x, x)).snd = μ := by
    rw [Measure.snd, Measure.map_map measurable_snd hm]; exact Measure.map_id
  have hc : (μ.map fun x : V => (x, x)) ∈ couplings μ μ := ⟨h1, h2⟩
  refine le_antisymm ((iInf₂_le _ hc).trans_eq ?_) zero_le
  · rw [eLpNorm_map_measure (by fun_prop) hm.aemeasurable]
    have : (fun z : V × V => z.1 - z.2) ∘ (fun x : V => (x, x)) = fun _ => 0 := by ext x; simp
    rw [this]
    exact eLpNorm_zero'

/-- Exponents when the deficit vanishes identically on admissible laws. -/
theorem stabExp_eq_top_of_deficit_zero (h : ∀ μ, IsAdm μ → D.deficit μ = 0) :
    D.stabExp D.klE = ∞ ∧ D.stabExp D.l1E = ∞ ∧ D.stabExp D.w2E = ∞ := by
  have key : ∀ d : Measure V → Measure V → ℝ≥0∞, (∀ μ, IsAdm μ → d μ μ = 0) →
      D.stabExp (fun μ => ⨅ ν ∈ D.extremizers, d μ ν) = ∞ := fun d hd =>
    stabExp_eq_top fun α hα => ⟨hα, 0, le_rfl, fun μ hμ _ => by
      refine (iInf₂_le μ ⟨hμ, h μ hμ⟩).trans ?_
      rw [hd μ hμ]; exact zero_le⟩
  exact ⟨key _ fun μ hμ => by have := hμ.prob; exact klDiv_self μ, key _ fun μ _ => l1Dist_self μ,
    key _ fun μ _ => w2Dist_self μ⟩

include hU in
/-- **Theorem 2(b), exponent.** -/
theorem IsGeom.stabExp_kl_commuting (hG : D.IsGeom) (hr : 2 ≤ D.r) : D.stabExp D.klE = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨X, hX, hlim⟩ := hG.exists_sharp_family hU hr
    rw [← ENNReal.ofReal_one]
    refine stabExp_le zero_le_one (hG.Kstar_pos hr) (show (0 : ℝ) < 1 / 2 by norm_num) X
      (fun t ht => (hX t ht).1) (fun t ht => (hX t ht).2.1) hlim fun t ht => ?_
    rw [rpow_one, (hX t ht).2.2]
  · rw [← ENNReal.ofReal_one]
    refine le_stabExp ⟨one_pos, D.Kstar hr, (hG.Kstar_pos hr).le, fun μ hμ _ => ?_⟩
    rw [rpow_one]
    exact hG.klE_le hU hr hμ

end Datum
end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
