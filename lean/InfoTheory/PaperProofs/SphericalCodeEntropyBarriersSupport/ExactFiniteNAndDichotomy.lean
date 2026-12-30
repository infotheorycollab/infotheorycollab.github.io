import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.SubspaceCoupling
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.RateBoundGlue

/-!
# Exact Statements of Theorem 2 and Corollary 1 from Theorem 1

This module eliminates the modular `hSummandCoupling` and `hThm2b` hypotheses from
Theorem 2(a)–(b) and Corollary 1 by deriving the rank-sensitive single-summand couplings
directly from `theorem_1_subspace_coupling` (Theorem 1 + Remark 1).
-/

namespace InfoTheory.PaperProofs.SphericalCodeEntropyBarriers

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory Topology

private theorem snd_compProd_parallelComp_l2 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η] :
    ((μ.prod ν) ⊗ₘ (κ ∥ₖ η)).map Prod.snd =
      ((μ ⊗ₘ κ).map Prod.snd).prod ((ν ⊗ₘ η).map Prod.snd) := by
  have : IsProbabilityMeasure (((μ.prod ν) ⊗ₘ (κ ∥ₖ η)).map Prod.snd) :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ]; exact measure_univ⟩
  have : IsProbabilityMeasure ((μ ⊗ₘ κ).map Prod.snd) :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ]; exact measure_univ⟩
  have : IsProbabilityMeasure ((ν ⊗ₘ η).map Prod.snd) :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ]; exact measure_univ⟩
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [Measure.map_apply measurable_snd (hs.prod ht)]
  have hpre : Prod.snd ⁻¹' (s ×ˢ t) = (Set.univ : Set (α × α)) ×ˢ (s ×ˢ t) := by ext z; simp
  rw [hpre, Measure.compProd_apply_prod MeasurableSet.univ (hs.prod ht)]
  simp_rw [Kernel.parallelComp_apply_prod s t]
  rw [setLIntegral_univ, lintegral_prod_mul (κ.measurable_coe hs).aemeasurable
    (η.measurable_coe ht).aemeasurable]
  rw [Measure.prod_prod, Measure.map_apply measurable_snd hs, Measure.map_apply measurable_snd ht]
  have hp1 : Prod.snd ⁻¹' s = (Set.univ : Set α) ×ˢ s := by ext z; simp
  have hp2 : Prod.snd ⁻¹' t = (Set.univ : Set α) ×ˢ t := by ext z; simp
  rw [hp1, hp2, Measure.compProd_apply_prod MeasurableSet.univ hs,
    Measure.compProd_apply_prod MeasurableSet.univ ht, setLIntegral_univ, setLIntegral_univ]

private theorem fst_fst_compProd_parallelComp_l2 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (Q : Measure (α × α)) [IsProbabilityMeasure Q]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    (Q ⊗ₘ (κ ∥ₖ κ)).map (fun z : (α × α) × (β × β) => (z.1.1, z.2.1)) =
      (Q.map Prod.fst) ⊗ₘ κ := by
  have : IsProbabilityMeasure (Q.map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ]; exact measure_univ⟩
  have : IsProbabilityMeasure ((Q ⊗ₘ (κ ∥ₖ κ)).map (fun z => (z.1.1, z.2.1))) :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; exact measure_univ⟩
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [Measure.map_apply (by fun_prop) (hs.prod ht)]
  have hpre : (fun z : (α × α) × (β × β) => (z.1.1, z.2.1)) ⁻¹' (s ×ˢ t) =
      (s ×ˢ Set.univ) ×ˢ (t ×ˢ Set.univ) := by ext z; simp
  rw [hpre, Measure.compProd_apply_prod (hs.prod MeasurableSet.univ) (ht.prod MeasurableSet.univ)]
  simp_rw [Kernel.parallelComp_apply_prod t Set.univ, measure_univ, mul_one]
  rw [Measure.compProd_apply_prod hs ht]
  have h1 : (∫⁻ x in s, κ x t ∂(Q.map Prod.fst)) =
      ∫⁻ p in Prod.fst ⁻¹' s, κ p.1 t ∂Q :=
    setLIntegral_map hs (κ.measurable_coe ht) measurable_fst
  rw [h1]; congr 2; ext p; simp

private theorem snd_snd_compProd_parallelComp_l2 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (Q : Measure (α × α)) [IsProbabilityMeasure Q]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    (Q ⊗ₘ (κ ∥ₖ κ)).map (fun z : (α × α) × (β × β) => (z.1.2, z.2.2)) =
      (Q.map Prod.snd) ⊗ₘ κ := by
  have : IsProbabilityMeasure (Q.map Prod.snd) :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ]; exact measure_univ⟩
  have : IsProbabilityMeasure ((Q ⊗ₘ (κ ∥ₖ κ)).map (fun z => (z.1.2, z.2.2))) :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; exact measure_univ⟩
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [Measure.map_apply (by fun_prop) (hs.prod ht)]
  have hpre : (fun z : (α × α) × (β × β) => (z.1.2, z.2.2)) ⁻¹' (s ×ˢ t) =
      (Set.univ ×ˢ s) ×ˢ (Set.univ ×ˢ t) := by ext z; simp
  rw [hpre, Measure.compProd_apply_prod (MeasurableSet.univ.prod hs) (MeasurableSet.univ.prod ht)]
  simp_rw [Kernel.parallelComp_apply_prod Set.univ t, measure_univ, one_mul]
  rw [Measure.compProd_apply_prod hs ht]
  have h1 : (∫⁻ x in s, κ x t ∂(Q.map Prod.snd)) =
      ∫⁻ p in Prod.snd ⁻¹' s, κ p.2 t ∂Q :=
    setLIntegral_map hs (κ.measurable_coe ht) measurable_snd
  rw [h1]; congr 2; ext p; simp

private theorem sq_sum_le_fin_mul_sum_sq_l2 {k : ℕ} (f : Fin k → ℝ) :
    (∑ i : Fin k, f i) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, (f i) ^ 2 := by
  have h0 : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i : Fin k, ∑ j : Fin k, (f i - f j) ^ 2 =
      2 * ((k : ℝ) * ∑ i : Fin k, (f i) ^ 2 - (∑ i : Fin k, f i) ^ 2) := by
    have h1 : ∀ i : Fin k, ∑ j : Fin k, (f i - f j) ^ 2 =
        (k : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j : Fin k, f j) + ∑ j : Fin k, (f j) ^ 2 := by
      intro i
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  linarith

/-- Helper: fourth-moment integrability implies second-moment integrability on a probability space. -/
theorem integrable_norm_sq_of_fourth {n : ℕ} {μ : Measure (Euc n)} [IsProbabilityMeasure μ]
    (hFourth : Integrable (fun x : Euc n => ‖x‖ ^ 4) μ) :
    Integrable (fun x : Euc n => ‖x‖ ^ 2) μ := by
  refine Integrable.mono' (hFourth.add (integrable_const (1 : ℝ)))
    (continuous_norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (‖x‖ ^ 2 - 1)]

/-- Helper: `theorem_1_subspace_coupling` specialized to independent `L⁴` summands. -/
theorem summand_couplings_of_subspace {n k : ℕ}
    (μs : Fin k → Measure (Euc n)) [∀ i, IsProbabilityMeasure (μs i)]
    (d : Fin k → ℕ)
    (hCentered : ∀ i, (∫ x : Euc n, x ∂(μs i)) = 0)
    (hFourth : ∀ i, Integrable (fun x : Euc n => ‖x‖ ^ 4) (μs i))
    (hSub : ∀ i, ∃ W : Submodule ℝ (Euc n), Module.finrank ℝ W ≤ d i ∧ ∀ᵐ x ∂(μs i), x ∈ W)
    (hT1 : Theorem1CitedInputs) :
    ∀ r : ℝ, 0 < r → r < 1 → ∀ i : Fin k,
      ∃ Q : Measure (Euc n × Euc n),
        IsCoupling (μs i) (μs i) Q ∧
        (∫ z : Euc n × Euc n, ⟪z.1, z.2⟫_ℝ ∂Q) = r * ∫ x : Euc n, ‖x‖ ^ 2 ∂(μs i) ∧
        klDiv Q ((μs i).prod (μs i)) ≤ ENNReal.ofReal ((d i : ℝ) * gaussianRate r) := by
  intro r hr0 hr1 i
  obtain ⟨Q, hCoup, _, hInner, hKL⟩ :=
    theorem_1_subspace_coupling (μs i) (integrable_norm_sq_of_fourth (hFourth i))
      (hCentered i) (hSub i) hr0 hr1 hT1
  exact ⟨Q, hCoup, hInner, hKL⟩

set_option maxHeartbeats 800000 in
/-- **Theorem 2(a) (Exact Variational Rate Bound from Theorem 1):**
Directly from an independent-summand approximation `Z = m + ∑ U_i` with subspace ranks `d_i`
and `W₂²(P, Law(Z)) ≤ ε ≤ 1`, derives the variational rate bound without assuming external
per-summand couplings. -/
theorem theorem_2a_from_l2_summands {n k : ℕ} (hn : 0 < n)
    {s r ε : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hsr : s < r) (hr1 : r < 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (P : Measure (Euc n)) [IsProbabilityMeasure P]
    (hPunit : ∀ᵐ x ∂P, ‖x‖ = 1)
    (m : Euc n) (μs : Fin k → Measure (Euc n)) [∀ i, IsProbabilityMeasure (μs i)]
    (d : Fin k → ℕ)
    (hCentered : ∀ i, (∫ x : Euc n, x ∂(μs i)) = 0)
    (hFourth : ∀ i, Integrable (fun x : Euc n => ‖x‖ ^ 4) (μs i))
    (hSub : ∀ i, ∃ W : Submodule ℝ (Euc n), Module.finrank ℝ W ≤ d i ∧ ∀ᵐ x ∂(μs i), x ∈ W)
    (hW2 : HasW2SqLe P ((Measure.pi μs).map (fun u : Fin k → Euc n => m + ∑ i, u i)) ε)
    (hT1 : Theorem1CitedInputs)
    (hη0 : 0 < r * (1 - Real.sqrt ε) ^ 2 - s)
    (hη1 : r * (1 - Real.sqrt ε) ^ 2 - s ≤ 1)
    (hΔlt : ((summandSigmaSq m μs) ^ ((1 : ℝ) / 3) + (12 * ε) ^ ((1 : ℝ) / 3)) ^ 3 <
      (r * (1 - Real.sqrt ε) ^ 2 - s) ^ 2) :
    conflictRate n s P ≤
      (1 / (1 - ((summandSigmaSq m μs) ^ ((1 : ℝ) / 3) + (12 * ε) ^ ((1 : ℝ) / 3)) ^ 3 /
        (r * (1 - Real.sqrt ε) ^ 2 - s) ^ 2)) *
        ((((∑ i : Fin k, d i : ℕ) : ℝ) / (n : ℝ)) * gaussianRate r + Real.log 2 / (n : ℝ)) := by
  let sumFn : (Fin k → Euc n) → Euc n := fun u => m + ∑ i : Fin k, u i
  have hsm : Measurable sumFn := by dsimp [sumFn]; fun_prop
  let PZ : Measure (Euc n) := (Measure.pi μs).map sumFn
  have : IsProbabilityMeasure PZ :=
    ⟨by rw [Measure.map_apply hsm MeasurableSet.univ]; exact measure_univ⟩
  obtain ⟨γPX, ⟨hProbγ, hγfst, hγsnd⟩, hγInt, hγLe⟩ := hW2
  have := hProbγ
  set ε₀ : ℝ := ∫ w : Euc n × Euc n, ‖w.1 - w.2‖ ^ 2 ∂γPX with hε₀_def
  have hε₀_nonneg : 0 ≤ ε₀ := integral_nonneg fun _ => sq_nonneg _
  have hε₀_le : ε₀ ≤ ε := hγLe
  have hε₀_le1 : ε₀ ≤ 1 := hε₀_le.trans hε1
  have hσ_nonneg : 0 ≤ summandSigmaSq m μs := summandSigmaSq_nonneg m μs
  have hr0 : 0 < r := hs0.trans hsr
  -- Monotonicity of Δ and η from ε₀ ≤ ε
  set Δ₀ : ℝ := (summandSigmaSq m μs) ^ ((1 : ℝ) / 3) + (12 * ε₀) ^ ((1 : ℝ) / 3)
  set Δ : ℝ := (summandSigmaSq m μs) ^ ((1 : ℝ) / 3) + (12 * ε) ^ ((1 : ℝ) / 3)
  set η₀ : ℝ := r * (1 - Real.sqrt ε₀) ^ 2 - s
  set η : ℝ := r * (1 - Real.sqrt ε) ^ 2 - s
  have hΔ₀_nonneg : 0 ≤ Δ₀ := by dsimp [Δ₀]; positivity
  have hΔ₀_le : Δ₀ ≤ Δ := by
    dsimp [Δ₀, Δ]
    have h := Real.rpow_le_rpow (by positivity) (show 12 * ε₀ ≤ 12 * ε by linarith)
      (by positivity : (0 : ℝ) ≤ (1 : ℝ) / 3)
    linarith
  have hη_le_η₀ : η ≤ η₀ := by
    dsimp [η, η₀]
    have hsq : Real.sqrt ε₀ ≤ Real.sqrt ε := Real.sqrt_le_sqrt hε₀_le
    have h1 : 0 ≤ 1 - Real.sqrt ε := sub_nonneg.mpr (Real.sqrt_le_one.mpr hε1)
    have h2 : 1 - Real.sqrt ε ≤ 1 - Real.sqrt ε₀ := by linarith
    have h3 : (1 - Real.sqrt ε) ^ 2 ≤ (1 - Real.sqrt ε₀) ^ 2 := pow_le_pow_left₀ h1 h2 2
    nlinarith
  have hη₀_pos : 0 < η₀ := hη0.trans_le hη_le_η₀
  have hη₀_le1 : η₀ ≤ 1 := by
    dsimp [η₀]
    have h1 : (1 - Real.sqrt ε₀) ^ 2 ≤ 1 := by
      have ha : 0 ≤ Real.sqrt ε₀ := Real.sqrt_nonneg _
      have hb : Real.sqrt ε₀ ≤ 1 := Real.sqrt_le_one.mpr hε₀_le1
      nlinarith
    nlinarith
  have hΔ₀_lt : Δ₀ ^ 3 < η₀ ^ 2 := by
    calc Δ₀ ^ 3 ≤ Δ ^ 3 := pow_le_pow_left₀ hΔ₀_nonneg hΔ₀_le 3
      _ < η ^ 2 := hΔlt
      _ ≤ η₀ ^ 2 := pow_le_pow_left₀ hη0.le hη_le_η₀ 2
  -- Disintegrate γPX.map Prod.swap into PZ ⊗ₘ κ
  let γZP : Measure (Euc n × Euc n) := γPX.map Prod.swap
  have : IsProbabilityMeasure γZP :=
    ⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ]; exact measure_univ⟩
  have hγZP_fst : γZP.fst = PZ := by
    rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]; exact hγsnd
  have hγZP_snd : γZP.snd = P := by
    rw [Measure.snd, Measure.map_map measurable_snd measurable_swap]; exact hγfst
  let κ : Kernel (Euc n) (Euc n) := γZP.condKernel
  have hdis : PZ ⊗ₘ κ = γZP := by rw [← hγZP_fst]; exact Measure.IsCondKernel.disintegrate
  -- Second moment of PZ
  have hPZ_norm2_int : Integrable (fun z : Euc n => ‖z‖ ^ 2) PZ := by
    have hZ2_pi : Integrable (fun u : Fin k → Euc n => ‖sumFn u‖ ^ 2) (Measure.pi μs) := by
      have h2i : ∀ i : Fin k, Integrable (fun u : Fin k → Euc n => ‖u i‖ ^ 2) (Measure.pi μs) := fun i =>
        (integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable
          (measurable_pi_apply i).aemeasurable).mp
          (by rw [(measurePreserving_eval μs i).map_eq]; exact integrable_norm_sq_of_fourth (hFourth i))
      have hdom : Integrable (fun u : Fin k → Euc n =>
          ((k : ℝ) + 1) * (‖m‖ ^ 2 + ∑ i : Fin k, ‖u i‖ ^ 2)) (Measure.pi μs) :=
        ((integrable_const (‖m‖ ^ 2)).add (integrable_finsetSum _ fun i _ => h2i i)).const_mul _
      refine Integrable.mono' hdom (hsm.norm.pow_const 2).aestronglyMeasurable ?_
      filter_upwards with u
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖sumFn u‖ ≤ ‖m‖ + ∑ i : Fin k, ‖u i‖ := by
        dsimp [sumFn]
        exact (norm_add_le m _).trans (add_le_add le_rfl (norm_sum_le Finset.univ u))
      have hsum_cs : (∑ i : Fin k, ‖u i‖) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, ‖u i‖ ^ 2 :=
        sq_sum_le_fin_mul_sum_sq_l2 fun i => ‖u i‖
      have hcross : 2 * ‖m‖ * (∑ i : Fin k, ‖u i‖) ≤ (k : ℝ) * ‖m‖ ^ 2 + ∑ i : Fin k, ‖u i‖ ^ 2 := by
        have : 0 ≤ ∑ i : Fin k, (‖m‖ - ‖u i‖) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hexp : ∑ i : Fin k, (‖m‖ - ‖u i‖) ^ 2 =
            (k : ℝ) * ‖m‖ ^ 2 - 2 * ‖m‖ * (∑ i : Fin k, ‖u i‖) + ∑ i : Fin k, ‖u i‖ ^ 2 := by
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        linarith
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (by nlinarith)
    exact (integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable hsm.aemeasurable).mpr hZ2_pi
  have hEZ2_ge : (1 - Real.sqrt ε₀) ^ 2 ≤ ∫ z : Euc n, ‖z‖ ^ 2 ∂PZ := by
    have hXunit : ∀ᵐ w ∂γPX, ‖w.1‖ = 1 :=
      (⟨measurable_fst, hγfst⟩ : MeasurePreserving Prod.fst γPX P).quasiMeasurePreserving.ae hPunit
    have hZint : Integrable (fun w : Euc n × Euc n => ‖w.2‖ ^ 2) γPX :=
      (integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable
        measurable_snd.aemeasurable).mp (by rwa [hγsnd])
    have hge := mean_norm_sq_ge_one_sub_sqrt γPX Prod.fst Prod.snd measurable_fst measurable_snd
      hXunit hγInt hZint hε₀_nonneg hε₀_le1 rfl
    dsimp [PZ]
    rw [← hγsnd, integral_map measurable_snd.aemeasurable
      (by fun_prop : Continuous (fun z : Euc n => ‖z‖ ^ 2)).aestronglyMeasurable]
    exact hge
  have hEZ2_eq : (∫ z : Euc n, ‖z‖ ^ 2 ∂PZ) = ‖m‖ ^ 2 + ∑ i : Fin k, ∫ x : Euc n, ‖x‖ ^ 2 ∂(μs i) := by
    let diag : Euc n → Euc n × Euc n := fun x => (x, x)
    let Qd : Fin k → Measure (Euc n × Euc n) := fun i => (μs i).map diag
    have : ∀ i, IsProbabilityMeasure (Qd i) := fun i =>
      ⟨by rw [Measure.map_apply (by dsimp [diag]; fun_prop) MeasurableSet.univ]; exact measure_univ⟩
    have hfst : ∀ i, (Qd i).map Prod.fst = μs i := fun i => by
      dsimp [Qd, diag]; rw [Measure.map_map measurable_fst (by fun_prop)]; exact Measure.map_id
    have hsnd : ∀ i, (Qd i).map Prod.snd = μs i := fun i => by
      dsimp [Qd, diag]; rw [Measure.map_map measurable_snd (by fun_prop)]; exact Measure.map_id
    obtain ⟨hmean, _⟩ := lemma_1_coupled_variance_le m Qd
      (fun i => by rw [hfst i, hsnd i])
      (fun i => by rw [hfst i]; exact hCentered i)
      (fun i => by rw [hfst i]; exact hFourth i)
    have hmapQ : (Measure.pi μs).map (fun u : Fin k → Euc n => fun i => diag (u i)) = Measure.pi Qd :=
      Measure.pi_map_pi (μ := μs) (f := fun _ : Fin k => diag)
        (fun _ => (by dsimp [diag]; fun_prop : Measurable diag).aemeasurable)
    have hLHS : (∫ z : Euc n, ‖z‖ ^ 2 ∂PZ) =
        ∫ ω, ⟪m + ∑ i : Fin k, (ω i).1, m + ∑ i : Fin k, (ω i).2⟫_ℝ ∂(Measure.pi Qd) := by
      dsimp [PZ]
      rw [integral_map hsm.aemeasurable
          (by fun_prop : Continuous (fun z : Euc n => ‖z‖ ^ 2)).aestronglyMeasurable,
        ← hmapQ, integral_map
          (by dsimp [diag]; fun_prop : Measurable (fun u : Fin k → Euc n => fun i => diag (u i))).aemeasurable
          (by fun_prop : Continuous (fun ω : Fin k → Euc n × Euc n =>
            ⟪m + ∑ i, (ω i).1, m + ∑ i, (ω i).2⟫_ℝ)).aestronglyMeasurable]
      congr 1; ext u; dsimp [sumFn, diag]; rw [real_inner_self_eq_norm_sq]
    rw [hLHS, hmean]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [Qd, diag]
    rw [integral_map (by fun_prop : Measurable (fun x : Euc n => (x, x))).aemeasurable
      (by fun_prop : Continuous (fun z : Euc n × Euc n => ⟪z.1, z.2⟫_ℝ)).aestronglyMeasurable]
    congr 1; ext x; exact real_inner_self_eq_norm_sq x
  -- Obtain single-summand couplings from Theorem 1 + Remark 1
  choose Q hQ using summand_couplings_of_subspace μs d hCentered hFourth hSub hT1 r hr0 hr1
  have : ∀ i, IsProbabilityMeasure (Q i) := fun i => (hQ i).1.1
  have hQfst : ∀ i, (Q i).map Prod.fst = μs i := fun i => (hQ i).1.2.1
  have hQsnd : ∀ i, (Q i).map Prod.snd = μs i := fun i => (hQ i).1.2.2
  have hSame : ∀ i, (Q i).map Prod.snd = (Q i).map Prod.fst := fun i => by rw [hQfst i, hQsnd i]
  obtain ⟨hWZ_eq, hZW_mean_eq, hZW_kl, hZW_var⟩ := lemma_1_variance_bound m Q d hSame
    (fun i => by rw [hQfst i]; exact hCentered i)
    (fun i => by rw [hQfst i]; exact hFourth i)
    (fun i => by rw [hQfst i]; exact (hQ i).2.1)
    (fun i => by rw [hQfst i]; exact (hQ i).2.2) hr0.le hr1
  let μQ := Measure.pi Q
  have : IsProbabilityMeasure μQ := Measure.pi.instIsProbabilityMeasure Q
  let Zfn : (Fin k → Euc n × Euc n) → Euc n := fun ω => m + ∑ i : Fin k, (ω i).1
  let Wfn : (Fin k → Euc n × Euc n) → Euc n := fun ω => m + ∑ i : Fin k, (ω i).2
  have hZfnm : Measurable Zfn := by dsimp [Zfn]; fun_prop
  have hWfnm : Measurable Wfn := by dsimp [Wfn]; fun_prop
  have hZWm : Measurable (fun ω => (Zfn ω, Wfn ω)) := hZfnm.prodMk hWfnm
  have hZlaw : μQ.map Zfn = PZ := by
    have hLaw1 : μQ.map (fun ω : Fin k → Euc n × Euc n => fun i => (ω i).1) = Measure.pi μs := by
      have h := Measure.pi_map_pi (μ := Q) (f := fun _ : Fin k => Prod.fst)
        (fun _ => measurable_fst.aemeasurable)
      simpa [hQfst] using h
    dsimp [PZ]; rw [← hLaw1, Measure.map_map hsm (by fun_prop)]; rfl
  let QZW : Measure (Euc n × Euc n) := μQ.map (fun ω => (Zfn ω, Wfn ω))
  have : IsProbabilityMeasure QZW :=
    ⟨by rw [Measure.map_apply hZWm MeasurableSet.univ]; exact measure_univ⟩
  have hQZW_fst : QZW.map Prod.fst = PZ := by
    dsimp [QZW]; rw [Measure.map_map measurable_fst hZWm]; exact hZlaw
  have hQZW_snd : QZW.map Prod.snd = PZ := by
    dsimp [QZW]; rw [Measure.map_map measurable_snd hZWm]; exact hWZ_eq.trans hZlaw
  let ν : Measure ((Euc n × Euc n) × (Euc n × Euc n)) := QZW ⊗ₘ (κ ∥ₖ κ)
  have : IsProbabilityMeasure ν := inferInstance
  let Xv : (Euc n × Euc n) × (Euc n × Euc n) → Euc n := fun w => w.2.1
  let Yv : (Euc n × Euc n) × (Euc n × Euc n) → Euc n := fun w => w.2.2
  let Zv : (Euc n × Euc n) × (Euc n × Euc n) → Euc n := fun w => w.1.1
  let Wv : (Euc n × Euc n) × (Euc n × Euc n) → Euc n := fun w => w.1.2
  have hZX_law : ν.map (fun w => (w.1.1, w.2.1)) = γZP := by
    rw [fst_fst_compProd_parallelComp_l2 QZW κ, hQZW_fst, hdis]
  have hWY_law : ν.map (fun w => (w.1.2, w.2.2)) = γZP := by
    rw [snd_snd_compProd_parallelComp_l2 QZW κ, hQZW_snd, hdis]
  have hZW_law : ν.map Prod.fst = QZW := Measure.fst_compProd QZW (κ ∥ₖ κ)
  have hXlaw : ν.map Xv = P := by
    have h1 : Xv = Prod.snd ∘ (fun w : (Euc n × Euc n) × (Euc n × Euc n) => (w.1.1, w.2.1)) := rfl
    rw [h1, ← Measure.map_map measurable_snd (by fun_prop), hZX_law]; exact hγZP_snd
  have hYlaw : ν.map Yv = P := by
    have h1 : Yv = Prod.snd ∘ (fun w : (Euc n × Euc n) × (Euc n × Euc n) => (w.1.2, w.2.2)) := rfl
    rw [h1, ← Measure.map_map measurable_snd (by fun_prop), hWY_law]; exact hγZP_snd
  have hInt_γZP : Integrable (fun w : Euc n × Euc n => ‖w.2 - w.1‖ ^ 2) γZP :=
    (integrable_map_measure
      (by fun_prop : Continuous (fun w : Euc n × Euc n => ‖w.2 - w.1‖ ^ 2)).aestronglyMeasurable
      measurable_swap.aemeasurable).mpr (by simpa [Function.comp_def] using hγInt)
  have hXZ_int : Integrable (fun w => ‖Xv w - Zv w‖ ^ 2) ν :=
    (integrable_map_measure
      (by fun_prop : Continuous (fun p : Euc n × Euc n => ‖p.2 - p.1‖ ^ 2)).aestronglyMeasurable
      (by fun_prop : Measurable (fun w : (Euc n × Euc n) × (Euc n × Euc n) => (w.1.1, w.2.1))).aemeasurable).mp
      (by rwa [hZX_law])
  have hYW_int : Integrable (fun w => ‖Yv w - Wv w‖ ^ 2) ν :=
    (integrable_map_measure
      (by fun_prop : Continuous (fun p : Euc n × Euc n => ‖p.2 - p.1‖ ^ 2)).aestronglyMeasurable
      (by fun_prop : Measurable (fun w : (Euc n × Euc n) × (Euc n × Euc n) => (w.1.2, w.2.2))).aemeasurable).mp
      (by rwa [hWY_law])
  have hXZ_eq : (∫ w, ‖Xv w - Zv w‖ ^ 2 ∂ν) = ε₀ := by
    calc (∫ w, ‖Xv w - Zv w‖ ^ 2 ∂ν)
        = ∫ p, ‖p.2 - p.1‖ ^ 2 ∂γZP := by
            rw [← hZX_law, integral_map
              (by fun_prop : Measurable (fun w : (Euc n × Euc n) × (Euc n × Euc n) => (w.1.1, w.2.1))).aemeasurable
              (by fun_prop : Continuous (fun p : Euc n × Euc n => ‖p.2 - p.1‖ ^ 2)).aestronglyMeasurable]
      _ = ε₀ := by
            dsimp [γZP]
            rw [integral_map measurable_swap.aemeasurable
              (by fun_prop : Continuous (fun p : Euc n × Euc n => ‖p.2 - p.1‖ ^ 2)).aestronglyMeasurable]
            exact hε₀_def.symm
  have hYW_eq : (∫ w, ‖Yv w - Wv w‖ ^ 2 ∂ν) = ε₀ := by
    calc (∫ w, ‖Yv w - Wv w‖ ^ 2 ∂ν)
        = ∫ p, ‖p.2 - p.1‖ ^ 2 ∂γZP := by
            rw [← hWY_law, integral_map
              (by fun_prop : Measurable (fun w : (Euc n × Euc n) × (Euc n × Euc n) => (w.1.2, w.2.2))).aemeasurable
              (by fun_prop : Continuous (fun p : Euc n × Euc n => ‖p.2 - p.1‖ ^ 2)).aestronglyMeasurable]
      _ = ε₀ := by
            dsimp [γZP]
            rw [integral_map measurable_swap.aemeasurable
              (by fun_prop : Continuous (fun p : Euc n × Euc n => ‖p.2 - p.1‖ ^ 2)).aestronglyMeasurable]
            exact hε₀_def.symm
  have hZW_mean_ν : (∫ w, ⟪Zv w, Wv w⟫_ℝ ∂ν) =
      ‖m‖ ^ 2 + r * ∑ i : Fin k, ∫ x, ‖x‖ ^ 2 ∂(μs i) := by
    calc (∫ w, ⟪Zv w, Wv w⟫_ℝ ∂ν)
        = ∫ p, ⟪p.1, p.2⟫_ℝ ∂QZW := by
            rw [← hZW_law, integral_map measurable_fst.aemeasurable
              (by fun_prop : Continuous (fun p : Euc n × Euc n => ⟪p.1, p.2⟫_ℝ)).aestronglyMeasurable]
      _ = ∫ ω, ⟪Zfn ω, Wfn ω⟫_ℝ ∂μQ := by
            dsimp [QZW]
            rw [integral_map hZWm.aemeasurable
              (by fun_prop : Continuous (fun p : Euc n × Euc n => ⟪p.1, p.2⟫_ℝ)).aestronglyMeasurable]
      _ = ‖m‖ ^ 2 + r * ∑ i : Fin k, ∫ x, ‖x‖ ^ 2 ∂(μs i) := by
            simpa only [hQfst] using hZW_mean_eq
  have hZW_mean_ge : r * (1 - Real.sqrt ε₀) ^ 2 ≤ ∫ w, ⟪Zv w, Wv w⟫_ℝ ∂ν := by
    rw [hZW_mean_ν]
    have h1 : r * (‖m‖ ^ 2 + ∑ i : Fin k, ∫ x, ‖x‖ ^ 2 ∂(μs i)) ≤
        ‖m‖ ^ 2 + r * ∑ i : Fin k, ∫ x, ‖x‖ ^ 2 ∂(μs i) := by
      have : 0 ≤ (1 - r) * ‖m‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    have h2 : r * (1 - Real.sqrt ε₀) ^ 2 ≤ r * (‖m‖ ^ 2 + ∑ i : Fin k, ∫ x, ‖x‖ ^ 2 ∂(μs i)) := by
      rw [← hEZ2_eq]; exact mul_le_mul_of_nonneg_left hEZ2_ge hr0.le
    linarith
  have hZW_sq_int_μQ : Integrable (fun ω => (⟪Zfn ω, Wfn ω⟫_ℝ - ∫ ω', ⟪Zfn ω', Wfn ω'⟫_ℝ ∂μQ) ^ 2) μQ := by
    have hZ4 : Integrable (fun ω => ‖Zfn ω‖ ^ 4) μQ := by
      have h4i : ∀ i : Fin k, Integrable (fun ω : Fin k → Euc n × Euc n => ‖(ω i).1‖ ^ 4) μQ := by
        intro i
        have h1 : Integrable (fun z : Euc n × Euc n => ‖z.1‖ ^ 4) (Q i) :=
          (integrable_map_measure (continuous_norm.pow 4).aestronglyMeasurable
            measurable_fst.aemeasurable).mp (by rw [hQfst i]; exact hFourth i)
        exact (integrable_map_measure
          (by fun_prop : Continuous (fun z : Euc n × Euc n => ‖z.1‖ ^ 4)).aestronglyMeasurable
          (measurable_pi_apply i).aemeasurable).mp (by rwa [(measurePreserving_eval Q i).map_eq])
      have hdom : Integrable (fun ω : Fin k → Euc n × Euc n =>
          (((k : ℝ) + 1) ^ 3) * (‖m‖ ^ 4 + ∑ i : Fin k, ‖(ω i).1‖ ^ 4)) μQ :=
        ((integrable_const (‖m‖ ^ 4)).add (integrable_finsetSum _ fun i _ => h4i i)).const_mul _
      refine Integrable.mono' hdom
        (by dsimp [Zfn]; fun_prop : Continuous (fun ω => ‖Zfn ω‖ ^ 4)).aestronglyMeasurable ?_
      filter_upwards with ω
      rw [Real.norm_of_nonneg (by positivity)]
      have htri : ‖Zfn ω‖ ≤ ‖m‖ + ∑ i : Fin k, ‖(ω i).1‖ := by
        dsimp [Zfn]
        exact (norm_add_le m _).trans (add_le_add le_rfl (norm_sum_le Finset.univ fun i => (ω i).1))
      have h1 : (‖m‖ + ∑ i : Fin k, ‖(ω i).1‖) ^ 2 ≤
          ((k : ℝ) + 1) * (‖m‖ ^ 2 + ∑ i : Fin k, ‖(ω i).1‖ ^ 2) := by
        have hsum_cs : (∑ i : Fin k, ‖(ω i).1‖) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, ‖(ω i).1‖ ^ 2 :=
          sq_sum_le_fin_mul_sum_sq_l2 fun i => ‖(ω i).1‖
        have hcross : 2 * ‖m‖ * (∑ i : Fin k, ‖(ω i).1‖) ≤
            (k : ℝ) * ‖m‖ ^ 2 + ∑ i : Fin k, ‖(ω i).1‖ ^ 2 := by
          have : 0 ≤ ∑ i : Fin k, (‖m‖ - ‖(ω i).1‖) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hexp : ∑ i : Fin k, (‖m‖ - ‖(ω i).1‖) ^ 2 =
              (k : ℝ) * ‖m‖ ^ 2 - 2 * ‖m‖ * (∑ i : Fin k, ‖(ω i).1‖) + ∑ i : Fin k, ‖(ω i).1‖ ^ 2 := by
            simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          linarith
        nlinarith
      have h2 : (‖m‖ ^ 2 + ∑ i : Fin k, ‖(ω i).1‖ ^ 2) ^ 2 ≤
          ((k : ℝ) + 1) * (‖m‖ ^ 4 + ∑ i : Fin k, ‖(ω i).1‖ ^ 4) := by
        have hsum_cs : (∑ i : Fin k, ‖(ω i).1‖ ^ 2) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, (‖(ω i).1‖ ^ 2) ^ 2 :=
          sq_sum_le_fin_mul_sum_sq_l2 fun i => ‖(ω i).1‖ ^ 2
        have hcross : 2 * ‖m‖ ^ 2 * (∑ i : Fin k, ‖(ω i).1‖ ^ 2) ≤
            (k : ℝ) * ‖m‖ ^ 4 + ∑ i : Fin k, ‖(ω i).1‖ ^ 4 := by
          have : 0 ≤ ∑ i : Fin k, (‖m‖ ^ 2 - ‖(ω i).1‖ ^ 2) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hexp : ∑ i : Fin k, (‖m‖ ^ 2 - ‖(ω i).1‖ ^ 2) ^ 2 =
              (k : ℝ) * ‖m‖ ^ 4 - 2 * ‖m‖ ^ 2 * (∑ i : Fin k, ‖(ω i).1‖ ^ 2) + ∑ i : Fin k, ‖(ω i).1‖ ^ 4 := by
            have h4p : ∀ i : Fin k, (‖(ω i).1‖ ^ 2) ^ 2 = ‖(ω i).1‖ ^ 4 := fun _ => by ring
            have hm4 : (‖m‖ ^ 2) ^ 2 = ‖m‖ ^ 4 := by ring
            simp_rw [sub_sq, h4p, hm4, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          linarith
        have h4p : ∀ i : Fin k, (‖(ω i).1‖ ^ 2) ^ 2 = ‖(ω i).1‖ ^ 4 := fun _ => by ring
        simp_rw [h4p] at hsum_cs
        nlinarith
      have hpow4 : ‖Zfn ω‖ ^ 4 ≤ (‖m‖ + ∑ i : Fin k, ‖(ω i).1‖) ^ 4 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 4
      have hsq2 : ((‖m‖ + ∑ i : Fin k, ‖(ω i).1‖) ^ 2) ^ 2 ≤
          (((k : ℝ) + 1) * (‖m‖ ^ 2 + ∑ i : Fin k, ‖(ω i).1‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
      have hsq4 : (‖m‖ + ∑ i : Fin k, ‖(ω i).1‖) ^ 4 = ((‖m‖ + ∑ i : Fin k, ‖(ω i).1‖) ^ 2) ^ 2 := by ring
      have hmul := mul_le_mul_of_nonneg_left h2 (sq_nonneg ((k : ℝ) + 1))
      nlinarith [hpow4, hsq2, hsq4, hmul]
    have hW4 : Integrable (fun ω => ‖Wfn ω‖ ^ 4) μQ := by
      have h1 : Integrable (fun z : Euc n => ‖z‖ ^ 4) (μQ.map Zfn) :=
        (integrable_map_measure (continuous_norm.pow 4).aestronglyMeasurable hZfnm.aemeasurable).mpr hZ4
      rw [← hWZ_eq] at h1
      exact (integrable_map_measure (continuous_norm.pow 4).aestronglyMeasurable hWfnm.aemeasurable).mp h1
    set cM := ∫ ω', ⟪Zfn ω', Wfn ω'⟫_ℝ ∂μQ
    refine Integrable.mono' (((hZ4.add hW4).const_mul 2).add (integrable_const (2 * cM ^ 2)))
      (by dsimp [Zfn, Wfn]; fun_prop : Continuous (fun ω => (⟪Zfn ω, Wfn ω⟫_ℝ - cM) ^ 2)).aestronglyMeasurable ?_
    filter_upwards with ω
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    have hcs : ⟪Zfn ω, Wfn ω⟫_ℝ ^ 2 ≤ ‖Zfn ω‖ ^ 2 * ‖Wfn ω‖ ^ 2 := by
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (Zfn ω) (Wfn ω)) 2
    have h2ab : 2 * (‖Zfn ω‖ ^ 2 * ‖Wfn ω‖ ^ 2) ≤ ‖Zfn ω‖ ^ 4 + ‖Wfn ω‖ ^ 4 := by
      have h := sq_nonneg (‖Zfn ω‖ ^ 2 - ‖Wfn ω‖ ^ 2)
      have ha : (‖Zfn ω‖ ^ 2) ^ 2 = ‖Zfn ω‖ ^ 4 := by ring
      have hb : (‖Wfn ω‖ ^ 2) ^ 2 = ‖Wfn ω‖ ^ 4 := by ring
      nlinarith
    nlinarith [sq_nonneg (⟪Zfn ω, Wfn ω⟫_ℝ + cM)]
  set cM := ∫ ω', ⟪Zfn ω', Wfn ω'⟫_ℝ ∂μQ
  have hcM_eq : (∫ w, ⟪Zv w, Wv w⟫_ℝ ∂ν) = cM := by
    calc (∫ w, ⟪Zv w, Wv w⟫_ℝ ∂ν)
        = ∫ p, ⟪p.1, p.2⟫_ℝ ∂QZW := by
            rw [← hZW_law, integral_map measurable_fst.aemeasurable
              (by fun_prop : Continuous (fun p : Euc n × Euc n => ⟪p.1, p.2⟫_ℝ)).aestronglyMeasurable]
      _ = cM := by
            dsimp [QZW, cM]
            rw [integral_map hZWm.aemeasurable
              (by fun_prop : Continuous (fun p : Euc n × Euc n => ⟪p.1, p.2⟫_ℝ)).aestronglyMeasurable]
  have hZW_sq_int_ν : Integrable (fun w => (⟪Zv w, Wv w⟫_ℝ - ∫ w', ⟪Zv w', Wv w'⟫_ℝ ∂ν) ^ 2) ν := by
    rw [hcM_eq]
    have hQZW_int : Integrable (fun p : Euc n × Euc n => (⟪p.1, p.2⟫_ℝ - cM) ^ 2) QZW :=
      (integrable_map_measure
        (by fun_prop : Continuous (fun p : Euc n × Euc n => (⟪p.1, p.2⟫_ℝ - cM) ^ 2)).aestronglyMeasurable
        hZWm.aemeasurable).mpr hZW_sq_int_μQ
    exact (integrable_map_measure
      (by fun_prop : Continuous (fun p : Euc n × Euc n => (⟪p.1, p.2⟫_ℝ - cM) ^ 2)).aestronglyMeasurable
      measurable_fst.aemeasurable).mp (by rwa [hZW_law])
  have hZW_var_ν : (∫ w, (⟪Zv w, Wv w⟫_ℝ - ∫ w', ⟪Zv w', Wv w'⟫_ℝ ∂ν) ^ 2 ∂ν) ≤ summandSigmaSq m μs := by
    rw [hcM_eq]
    calc (∫ w, (⟪Zv w, Wv w⟫_ℝ - cM) ^ 2 ∂ν)
        = ∫ p, (⟪p.1, p.2⟫_ℝ - cM) ^ 2 ∂QZW := by
            rw [← hZW_law, integral_map measurable_fst.aemeasurable
              (by fun_prop : Continuous (fun p : Euc n × Euc n => (⟪p.1, p.2⟫_ℝ - cM) ^ 2)).aestronglyMeasurable]
      _ = ∫ ω, (⟪Zfn ω, Wfn ω⟫_ℝ - cM) ^ 2 ∂μQ := by
            dsimp [QZW]
            rw [integral_map hZWm.aemeasurable
              (by fun_prop : Continuous (fun p : Euc n × Euc n => (⟪p.1, p.2⟫_ℝ - cM) ^ 2)).aestronglyMeasurable]
      _ ≤ summandSigmaSq m μs := by simpa only [hQfst] using hZW_var
  have hKL_XY : klDiv (ν.map (fun w => (Xv w, Yv w))) (P.prod P) ≤
      ENNReal.ofReal (((∑ i : Fin k, d i : ℕ) : ℝ) * gaussianRate r) := by
    have hprod_law : ((PZ.prod PZ) ⊗ₘ (κ ∥ₖ κ)).map Prod.snd = P.prod P := by
      rw [snd_compProd_parallelComp_l2 PZ PZ κ κ, hdis]
      exact congrArg₂ Measure.prod hγZP_snd hγZP_snd
    have hdpi := klDiv_map_le (QZW ⊗ₘ (κ ∥ₖ κ)) ((PZ.prod PZ) ⊗ₘ (κ ∥ₖ κ)) measurable_snd
    rw [hprod_law, klDiv_compProd_left QZW (PZ.prod PZ) (κ ∥ₖ κ)] at hdpi
    have hQZW_kl : klDiv QZW (PZ.prod PZ) ≤
        ENNReal.ofReal (((∑ i : Fin k, d i : ℕ) : ℝ) * gaussianRate r) := by
      change klDiv QZW ((μQ.map Zfn).prod (μQ.map Zfn)) ≤ _ at hZW_kl
      rwa [hZlaw] at hZW_kl
    exact hdpi.trans hQZW_kl
  have hbound₀ := theorem_2a_variational_rate_bound hn hs0 hs1 hsr hr1 (Nat.cast_nonneg _)
    hσ_nonneg hε₀_nonneg hε₀_le1 P hPunit ν Xv Yv Zv Wv
    (by dsimp [Xv]; fun_prop) (by dsimp [Yv]; fun_prop) hXlaw hYlaw
    hXZ_int hYW_int hXZ_eq hYW_eq hZW_sq_int_ν hZW_mean_ge hZW_var_ν hKL_XY
    hη₀_pos hη₀_le1 hΔ₀_lt
  -- Lift denominator from (Δ₀, η₀) to (Δ, η)
  have hratio_le : Δ₀ ^ 3 / η₀ ^ 2 ≤ Δ ^ 3 / η ^ 2 := by
    calc Δ₀ ^ 3 / η₀ ^ 2 ≤ Δ ^ 3 / η₀ ^ 2 :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hΔ₀_nonneg hΔ₀_le 3) (sq_nonneg _)
      _ ≤ Δ ^ 3 / η ^ 2 :=
          div_le_div_of_nonneg_left (pow_nonneg (hΔ₀_nonneg.trans hΔ₀_le) 3) (sq_pos_of_pos hη0)
            (pow_le_pow_left₀ hη0.le hη_le_η₀ 2)
  have hden_pos : 0 < 1 - Δ ^ 3 / η ^ 2 :=
    sub_pos.mpr ((div_lt_one (sq_pos_of_pos hη0)).mpr hΔlt)
  have hinv_le : 1 / (1 - Δ₀ ^ 3 / η₀ ^ 2) ≤ 1 / (1 - Δ ^ 3 / η ^ 2) :=
    one_div_le_one_div_of_le hden_pos (sub_le_sub_left hratio_le 1)
  have hIr_nonneg : 0 ≤ gaussianRate r := by
    dsimp [gaussianRate]
    have h1 : 0 ≤ 1 - r ^ 2 := sub_nonneg.mpr (by rw [sq]; exact mul_le_one₀ hr1.le hr0.le hr1.le)
    have h2 : 1 - r ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg r)
    exact mul_nonneg_of_nonpos_of_nonpos (by norm_num) (Real.log_nonpos h1 h2)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hfac_nonneg : 0 ≤ (((∑ i : Fin k, d i : ℕ) : ℝ) / (n : ℝ)) * gaussianRate r + Real.log 2 / (n : ℝ) := by
    positivity
  exact hbound₀.trans (mul_le_mul_of_nonneg_right hinv_le hfac_nonneg)

/-- **Theorem 2(b) (Explicit Cubic Excess Rate from Theorem 1):**
Directly from an independent-summand approximation `Z = m + ∑ U_i` with subspace ranks `d_i`
and `W₂²(P, Law(Z)) ≤ ε`, derives the explicit cubic rate bound without external summand couplings. -/
theorem theorem_2b_from_l2_summands {n k : ℕ} (hn : 0 < n)
    {s ε : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hε0 : 0 ≤ ε)
    (P : Measure (Euc n)) [IsProbabilityMeasure P]
    (hPunit : ∀ᵐ x ∂P, ‖x‖ = 1)
    (m : Euc n) (μs : Fin k → Measure (Euc n)) [∀ i, IsProbabilityMeasure (μs i)]
    (d : Fin k → ℕ)
    (hCentered : ∀ i, (∫ x : Euc n, x ∂(μs i)) = 0)
    (hFourth : ∀ i, Integrable (fun x : Euc n => ‖x‖ ^ 4) (μs i))
    (hSub : ∀ i, ∃ W : Submodule ℝ (Euc n), Module.finrank ℝ W ≤ d i ∧ ∀ᵐ x ∂(μs i), x ∈ W)
    (hW2 : HasW2SqLe P ((Measure.pi μs).map (fun u : Fin k → Euc n => m + ∑ i, u i)) ε)
    (hT1 : Theorem1CitedInputs)
    (hΔle : (summandSigmaSq m μs) ^ ((1 : ℝ) / 3) + (12 * ε) ^ ((1 : ℝ) / 3) ≤ (1 - s) / 8) :
    conflictRate n s P ≤
      (((∑ i : Fin k, d i : ℕ) : ℝ) / (n : ℝ)) * gaussianRate s +
      (((∑ i : Fin k, d i : ℕ) : ℝ) / (n : ℝ)) * (2 * gaussianRate s + 8 * rateLipConst s) *
        ((summandSigmaSq m μs) ^ ((1 : ℝ) / 3) + (12 * ε) ^ ((1 : ℝ) / 3)) +
      2 * Real.log 2 / (n : ℝ) :=
  rate_bound_of_w2_summands hn hs0 hs1 hε0 P hPunit m μs d hCentered hFourth hW2
    (summand_couplings_of_subspace μs d hCentered hFourth hSub hT1) hΔle

/-- **Corollary 1 (Quantitative Structural Dichotomy — Finite-$n$ Exact Form):**
Eliminates the extra `hThm2b` input and quantifies directly over every rank-`≤ n`
independent-summand approximation `(m, μs, d, ε)` of `P`. -/
theorem corollary_1_structural_dichotomy_from_l2 {n k : ℕ} (hn : 0 < n)
    {s γ ε : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hγ : 0 < γ)
    (hnγ : 4 * Real.log 2 / γ ≤ (n : ℝ))
    (P : Measure (Euc n)) [IsProbabilityMeasure P]
    (hPunit : ∀ᵐ x ∂P, ‖x‖ = 1)
    (hRate : gaussianRate s + γ ≤ conflictRate n s P)
    (m : Euc n) (μs : Fin k → Measure (Euc n)) [∀ i, IsProbabilityMeasure (μs i)]
    (d : Fin k → ℕ)
    (hRank : (∑ i : Fin k, d i) ≤ n)
    (hCentered : ∀ i, (∫ x : Euc n, x ∂(μs i)) = 0)
    (hFourth : ∀ i, Integrable (fun x : Euc n => ‖x‖ ^ 4) (μs i))
    (hSub : ∀ i, ∃ W : Submodule ℝ (Euc n), Module.finrank ℝ W ≤ d i ∧ ∀ᵐ x ∂(μs i), x ∈ W)
    (hε0 : 0 ≤ ε)
    (hW2 : HasW2SqLe P ((Measure.pi μs).map (fun u : Fin k → Euc n => m + ∑ i, u i)) ε)
    (hT1 : Theorem1CitedInputs) :
    dichotomyConst s γ ≤ summandSigmaSq m μs + 12 * ε :=
  corollary_1_structural_dichotomy hn hs0 hs1 hγ hnγ (D := ((∑ i : Fin k, d i : ℕ) : ℝ))
    (by exact_mod_cast hRank) (summandSigmaSq_nonneg m μs) hε0 P hRate
    (theorem_2b_from_l2_summands hn hs0 hs1 hε0 P hPunit m μs d hCentered hFourth hSub hW2 hT1)

/-- **Corollary 1 (Asymptotic Spherical-Code Sequence — Exact Form):**
Any sequence of spherical codes `C_n ⊂ S^{n-1}` with rate eventually at least `I(s) + γ/2`
eventually satisfies `σ² + 12 ε ≥ c₀(s, γ/2)` against *every* rank-`≤ n` independent-summand
approximation of `Unif(C_n)`. -/
theorem corollary_1_asymptotic_codes_from_l2 {s γ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hγ : 0 < γ)
    (C : ∀ n, Finset (Euc n))
    (hCode : ∀ᶠ n in atTop, IsSphericalCode n s (C n) ∧ (C n).Nonempty)
    (hRate : ∀ᶠ n in atTop, gaussianRate s + γ / 2 ≤ Real.log ((C n).card : ℝ) / (n : ℝ))
    (hT1 : Theorem1CitedInputs) :
    ∀ᶠ n in atTop,
      ∀ (k : ℕ) (m : Euc n) (μs : Fin k → Measure (Euc n)) [∀ i, IsProbabilityMeasure (μs i)]
        (d : Fin k → ℕ) (ε : ℝ),
        (∑ i : Fin k, d i) ≤ n →
        (∀ i, (∫ x : Euc n, x ∂(μs i)) = 0) →
        (∀ i, Integrable (fun x : Euc n => ‖x‖ ^ 4) (μs i)) →
        (∀ i, ∃ W : Submodule ℝ (Euc n), Module.finrank ℝ W ≤ d i ∧ ∀ᵐ x ∂(μs i), x ∈ W) →
        0 ≤ ε →
        HasW2SqLe (uniformOnCode (C n))
          ((Measure.pi μs).map (fun u : Fin k → Euc n => m + ∑ i, u i)) ε →
        dichotomyConst s (γ / 2) ≤ summandSigmaSq m μs + 12 * ε := by
  have hlarge : ∀ᶠ n : ℕ in atTop, 4 * Real.log 2 / (γ / 2) ≤ (n : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (4 * Real.log 2 / (γ / 2))
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN.trans (by exact_mod_cast hn)
  filter_upwards [eventually_gt_atTop 0, hlarge, hCode, hRate] with n hn hng ⟨hCn, hne⟩ hr
  intro k m μs _ d ε hRank hCentered hFourth hSub hε0 hW2
  have : IsProbabilityMeasure (uniformOnCode (C n)) := uniformOnCode_isProb hne
  have hPunit : ∀ᵐ x ∂(uniformOnCode (C n)), ‖x‖ = 1 := uniformOnCode_ae_unit hCn
  have hcr : conflictRate n s (uniformOnCode (C n)) = Real.log ((C n).card : ℝ) / (n : ℝ) := by
    unfold conflictRate
    rw [uniformOnCode_conflict_prob hs1 hCn hne, one_div, Real.log_inv, neg_neg]
  exact corollary_1_structural_dichotomy_from_l2 hn hs0 hs1 (by positivity) hng
    (uniformOnCode (C n)) hPunit (by rwa [hcr]) m μs d hRank hCentered hFourth hSub hε0 hW2 hT1

open Lean in
run_cmd do
  for name in #[``theorem_2a_from_l2_summands, ``theorem_2b_from_l2_summands,
      ``corollary_1_structural_dichotomy_from_l2, ``corollary_1_asymptotic_codes_from_l2] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.SphericalCodeEntropyBarriers
