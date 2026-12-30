import InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrierSupport.EquivariantBarrierMain

/-!
# Non-Equivariant Known-Covariance Barrier (Theorem 2, Part (a))

This module proves **Theorem 2, Part (a)** (`thm:nonequivariant`, eq. 13) in `main.tex`:
for any public-seed `(ε, e^{-L})`-DP log-concave perturbation mechanism with `S ≡ 1`
(with **no** equivariance assumption), `d ≥ 1`, `0 < α ≤ 1`, `L ≥ 640`, `e^{-L/16} ≤ ε ≤ 1`,
and either `d ≤ e^{L/8}` or constant seed `R`, achieving `(2/3)`-Mahalanobis accuracy at
`Σ = I_d` for all `μ ∈ ℝ^d` forces:
`n ≥ c (d / α² + d (L / t_L) / (α ε)) ≥ (c / 18) (d / α² + d min(√L, √d) / (α ε))`
with explicit universal constant `c = 1 / 60000000`.
-/

open MeasureTheory Set Filter
open scoped Matrix MatrixOrder NNReal ENNReal BigOperators Topology

namespace InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier

lemma measurable_snd_fix {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α × β → ℝ} (hf : Measurable f) (x : α) :
    Measurable (fun y => f (x, y)) :=
  hf.comp (Measurable.prodMk measurable_const measurable_id)

/-! ### 1. Uniform Box Prior `Unif([-M, M]^d)` and Shift Boundary Bound -/

/-- The box `[-M, M]^d ⊆ ℝ^d`. -/
def boxSet (d : ℕ) (M : ℝ) : Set (Vec d) :=
  Set.univ.pi fun _ : Fin d => Icc (-M) M

lemma measurableSet_boxSet (d : ℕ) (M : ℝ) : MeasurableSet (boxSet d M) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

lemma volume_boxSet {d : ℕ} {M : ℝ} (hM : 0 < M) :
    (volume : Measure (Vec d)) (boxSet d M) = ENNReal.ofReal ((2 * M) ^ d) := by
  unfold boxSet
  rw [MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
             Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

/-- Uniform probability measure on `[-M, M]^d`. -/
noncomputable def unifBox (d : ℕ) (M : ℝ) : Measure (Vec d) :=
  (ENNReal.ofReal ((2 * M) ^ d))⁻¹ • (volume : Measure (Vec d)).restrict (boxSet d M)

lemma isProbabilityMeasure_unifBox {d : ℕ} {M : ℝ} (hM : 0 < M) :
    IsProbabilityMeasure (unifBox d M) := by
  constructor
  unfold unifBox
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, volume_boxSet hM, ENNReal.inv_mul_cancel]
  · exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · exact ENNReal.ofReal_ne_top

/-- **Boundary bound for coordinate shifts on `Unif([-M, M]^d)`**:
For any measurable `h : Vec d → ℝ` bounded by `B ≥ 0` and any `0 < t < M`,
`|∫ μ, h (μ + t • e_a) ∂(unifBox d M) - ∫ μ, h μ ∂(unifBox d M)| ≤ B * t / M`. -/
lemma unifBox_shift_sub_le {d : ℕ} (a : Fin d) {M B t : ℝ}
    (hM : 0 < M) (hB : 0 ≤ B) (ht_pos : 0 < t) (ht_lt : t < M)
    {h : Vec d → ℝ} (hh_meas : Measurable h) (hh_bdd : ∀ μ, |h μ| ≤ B) :
    |∫ μ, h (μ + t • stdBasis a) ∂(unifBox d M) - ∫ μ, h μ ∂(unifBox d M)| ≤ B * t / M := by
  haveI : IsProbabilityMeasure (unifBox d M) := isProbabilityMeasure_unifBox hM
  have hvol_pos : 0 < (2 * M) ^ d := by positivity
  have hint_unif : ∀ f : Vec d → ℝ, Measurable f → (∀ μ, |f μ| ≤ B) →
      ∫ μ, f μ ∂(unifBox d M) = ((2 * M) ^ d)⁻¹ * ∫ μ, (boxSet d M).indicator f μ ∂volume := by
    intro f hf_meas hf_bdd
    unfold unifBox
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hvol_pos.le, smul_eq_mul,
        ← integral_indicator (measurableSet_boxSet d M)]
  rw [hint_unif (fun μ => h (μ + t • stdBasis a)) (hh_meas.comp (measurable_id.add measurable_const))
        (fun μ => hh_bdd _),
      hint_unif h hh_meas hh_bdd, ← mul_sub]
  have hshift_eq : (∫ μ, (boxSet d M).indicator (fun μ => h (μ + t • stdBasis a)) μ ∂volume) =
      ∫ μ, ((fun x => x - t • stdBasis a) ⁻¹' boxSet d M).indicator h μ ∂volume := by
    have h1 := MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure (Vec d)))
      (fun μ : Vec d => (boxSet d M).indicator (fun x => h (x + t • stdBasis a)) μ) (t • stdBasis a)
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun μ => ?_)
    dsimp only
    by_cases hmem : μ - t • stdBasis a ∈ boxSet d M
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (show μ ∈ (fun x => x - t • stdBasis a) ⁻¹' boxSet d M from hmem)]
      simp
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (show μ ∉ (fun x => x - t • stdBasis a) ⁻¹' boxSet d M from hmem)]
  rw [hshift_eq]
  let S_hi : Set (Vec d) := Set.univ.pi fun k : Fin d => if k = a then Ioc M (M + t) else Icc (-M) M
  let S_lo : Set (Vec d) := Set.univ.pi fun k : Fin d => if k = a then Ico (-M) (-M + t) else Icc (-M) M
  have hShi_meas : MeasurableSet S_hi :=
    MeasurableSet.univ_pi fun k => by split_ifs; exact measurableSet_Ioc; exact measurableSet_Icc
  have hSlo_meas : MeasurableSet S_lo :=
    MeasurableSet.univ_pi fun k => by split_ifs; exact measurableSet_Ico; exact measurableSet_Icc
  have hvol_Shi : (volume : Measure (Vec d)) S_hi = ENNReal.ofReal (t * (2 * M) ^ (d - 1)) := by
    dsimp only [S_hi]; rw [MeasureTheory.volume_pi_pi]
    have h1 : (∏ k : Fin d, volume (if k = a then Ioc M (M + t) else Icc (-M) M)) =
        volume (Ioc M (M + t)) * ∏ k ∈ Finset.univ.erase a, volume (Icc (-M) M) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), if_pos rfl]
      congr 1; exact Finset.prod_congr rfl fun k hk => by rw [if_neg (Finset.ne_of_mem_erase hk)]
    rw [h1, Real.volume_Ioc, add_sub_cancel_left, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin, Real.volume_Icc, sub_neg_eq_add, ← two_mul,
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul ht_pos.le]
  have hvol_Slo : (volume : Measure (Vec d)) S_lo = ENNReal.ofReal (t * (2 * M) ^ (d - 1)) := by
    dsimp only [S_lo]; rw [MeasureTheory.volume_pi_pi]
    have h1 : (∏ k : Fin d, volume (if k = a then Ico (-M) (-M + t) else Icc (-M) M)) =
        volume (Ico (-M) (-M + t)) * ∏ k ∈ Finset.univ.erase a, volume (Icc (-M) M) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), if_pos rfl]
      congr 1; exact Finset.prod_congr rfl fun k hk => by rw [if_neg (Finset.ne_of_mem_erase hk)]
    rw [h1, Real.volume_Ico, add_sub_cancel_left, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin, Real.volume_Icc, sub_neg_eq_add, ← two_mul,
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul ht_pos.le]
  have hS1_meas : MeasurableSet ((fun x : Vec d => x - t • stdBasis a) ⁻¹' boxSet d M) :=
    (measurable_id.sub measurable_const) (measurableSet_boxSet d M)
  have hvol_S1 : (volume : Measure (Vec d)) ((fun x : Vec d => x - t • stdBasis a) ⁻¹' boxSet d M) < ⊤ := by
    have h1 : (fun x : Vec d => x - t • stdBasis a) ⁻¹' boxSet d M =
        (fun x : Vec d => x + (-(t • stdBasis a))) ⁻¹' boxSet d M := by ext x; simp [sub_eq_add_neg]
    rw [h1, MeasureTheory.measure_preimage_add_right, volume_boxSet hM]
    exact ENNReal.ofReal_lt_top
  have hint1 : Integrable (((fun x : Vec d => x - t • stdBasis a) ⁻¹' boxSet d M).indicator h) volume := by
    refine Integrable.mono' (g := ((fun x : Vec d => x - t • stdBasis a) ⁻¹' boxSet d M).indicator (fun _ => B))
      ((integrable_indicator_iff hS1_meas).mpr (integrableOn_const hvol_S1.ne))
      (hh_meas.indicator hS1_meas).aestronglyMeasurable (ae_of_all _ fun μ => ?_)
    by_cases hm : μ ∈ (fun x : Vec d => x - t • stdBasis a) ⁻¹' boxSet d M
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, Real.norm_eq_abs]; exact hh_bdd μ
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, norm_zero]
  have hint2 : Integrable ((boxSet d M).indicator h) volume := by
    have hvol_lt : (volume : Measure (Vec d)) (boxSet d M) < ⊤ := by rw [volume_boxSet hM]; exact ENNReal.ofReal_lt_top
    refine Integrable.mono' (g := (boxSet d M).indicator (fun _ => B))
      ((integrable_indicator_iff (measurableSet_boxSet d M)).mpr (integrableOn_const hvol_lt.ne))
      (hh_meas.indicator (measurableSet_boxSet d M)).aestronglyMeasurable (ae_of_all _ fun μ => ?_)
    by_cases hm : μ ∈ boxSet d M
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, Real.norm_eq_abs]; exact hh_bdd μ
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, norm_zero]
  have hint_hi : Integrable (S_hi.indicator (fun _ => B)) volume :=
    (integrable_indicator_iff hShi_meas).mpr (integrableOn_const (by rw [hvol_Shi]; exact ENNReal.ofReal_ne_top))
  have hint_lo : Integrable (S_lo.indicator (fun _ => B)) volume :=
    (integrable_indicator_iff hSlo_meas).mpr (integrableOn_const (by rw [hvol_Slo]; exact ENNReal.ofReal_ne_top))
  have hpt : ∀ μ : Vec d,
      |((fun x : Vec d => x - t • stdBasis a) ⁻¹' boxSet d M).indicator h μ - (boxSet d M).indicator h μ| ≤
      S_hi.indicator (fun _ => B) μ + S_lo.indicator (fun _ => B) μ := by
    intro μ
    by_cases h1 : μ - t • stdBasis a ∈ boxSet d M <;> by_cases h2 : μ ∈ boxSet d M
    · rw [Set.indicator_of_mem (show μ ∈ _ from h1), Set.indicator_of_mem h2, sub_self, abs_zero]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ => hB) μ) (Set.indicator_nonneg (fun _ _ => hB) μ)
    · rw [Set.indicator_of_mem (show μ ∈ _ from h1), Set.indicator_of_notMem h2, sub_zero]
      have hmem_hi : μ ∈ S_hi := by
        intro k _
        have hk1 := h1 k (Set.mem_univ k)
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasis] at hk1
        by_cases hka : k = a
        · subst hka; simp only [ite_true, mul_one, mem_Icc, mem_Ioc] at hk1 ⊢
          have hgt : M < μ k := by
            by_contra hle; push Not at hle
            apply h2; intro j _
            by_cases hjk : j = k
            · subst hjk; exact ⟨by linarith, hle⟩
            · have hj1 := h1 j (Set.mem_univ j)
              simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasis, hjk] using hj1
          exact ⟨hgt, by linarith⟩
        · simp only [if_neg hka, mul_zero, sub_zero] at hk1 ⊢; exact hk1
      rw [Set.indicator_of_mem hmem_hi]
      linarith [hh_bdd μ, Set.indicator_nonneg (s := S_lo) (fun _ _ => hB) μ]
    · rw [Set.indicator_of_notMem (show μ ∉ _ from h1), Set.indicator_of_mem h2, zero_sub, abs_neg]
      have hmem_lo : μ ∈ S_lo := by
        intro k _
        have hk2 := h2 k (Set.mem_univ k)
        by_cases hka : k = a
        · subst hka; simp only [ite_true, mem_Icc, mem_Ico] at hk2 ⊢
          have hlt : μ k < -M + t := by
            by_contra hge; push Not at hge
            apply h1; intro j _
            by_cases hjk : j = k
            · subst hjk; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasis, ite_true, mul_one, mem_Icc]
              exact ⟨by linarith, by linarith⟩
            · have hj2 := h2 j (Set.mem_univ j)
              simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, stdBasis, hjk] using hj2
          exact ⟨hk2.1, hlt⟩
        · simp only [if_neg hka]; exact hk2
      rw [Set.indicator_of_mem hmem_lo]
      linarith [hh_bdd μ, Set.indicator_nonneg (s := S_hi) (fun _ _ => hB) μ]
    · rw [Set.indicator_of_notMem (show μ ∉ _ from h1), Set.indicator_of_notMem h2, sub_self, abs_zero]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ => hB) μ) (Set.indicator_nonneg (fun _ _ => hB) μ)
  rw [← integral_sub hint1 hint2, abs_mul, abs_of_pos (inv_pos.mpr hvol_pos)]
  have hint_le : |∫ μ, (((fun x : Vec d => x - t • stdBasis a) ⁻¹' boxSet d M).indicator h μ - (boxSet d M).indicator h μ) ∂volume| ≤
      2 * B * t * (2 * M) ^ (d - 1) := by
    calc |∫ μ, _ ∂volume| ≤ ∫ μ, |_| ∂volume := abs_integral_le_integral_abs
      _ ≤ ∫ μ, (S_hi.indicator (fun _ => B) μ + S_lo.indicator (fun _ => B) μ) ∂volume :=
          integral_mono (hint1.sub hint2).abs (hint_hi.add hint_lo) hpt
      _ = (volume : Measure (Vec d)).real S_hi * B + (volume : Measure (Vec d)).real S_lo * B := by
          rw [integral_add hint_hi hint_lo, integral_indicator_const _ hShi_meas,
              integral_indicator_const _ hSlo_meas, smul_eq_mul, smul_eq_mul]
      _ = 2 * B * t * (2 * M) ^ (d - 1) := by
          rw [Measure.real_def, Measure.real_def, hvol_Shi, hvol_Slo,
              ENNReal.toReal_ofReal (by positivity)]; ring
  have hpow : (2 * M) ^ d = (2 * M) * (2 * M) ^ (d - 1) := by
    have hd_pos : 1 ≤ d := Fin.pos a
    conv_lhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ, mul_comm]
  calc ((2 * M) ^ d)⁻¹ * |∫ μ, _ ∂volume|
      ≤ ((2 * M) ^ d)⁻¹ * (2 * B * t * (2 * M) ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hvol_pos.le)
    _ = B * t / M := by rw [hpow]; field_simp

/-! ### 2. Box-Averaged Gaussian Translation Stein Inequality -/

/-- Helper: if `HasDerivAt Φ D0 0` and `|Φ t - Φ 0| ≤ B * t / M` on `(0, M)`, then `|D0| ≤ B / M`. -/
lemma abs_deriv_le_of_shift_bound {Φ : ℝ → ℝ} {D0 B M : ℝ} (hM : 0 < M)
    (hd : HasDerivAt Φ D0 0) (hb : ∀ t, 0 < t → t < M → |Φ t - Φ 0| ≤ B * t / M) :
    |D0| ≤ B / M := by
  have habs : Filter.Tendsto (fun t : ℝ => |t⁻¹ • (Φ (0 + t) - Φ 0)|) (𝓝[>] 0) (𝓝 |D0|) :=
    continuous_abs.continuousAt.tendsto.comp hd.tendsto_slope_zero_right
  refine le_of_tendsto habs ?_
  filter_upwards [Ioo_mem_nhdsGT hM] with t ht
  rw [zero_add, smul_eq_mul, abs_mul, abs_inv, abs_of_pos ht.1, inv_mul_le_iff₀ ht.1]
  linarith [hb t ht.1 ht.2, show t * (B / M) = B * t / M by ring]

set_option maxHeartbeats 800000 in
/-- **Local derivative of `t ↦ ∫ D, g (μ + t e_a) D ∂N(μ + t e_a, I_d)^n` on `ball 0 (1/16)`**:
For fixed `μ`, `φ(t)` has derivative `φ'(t)` at every `t ∈ ball 0 (1/16)`, with
`φ'(0) = ∫ Z, g' 0 μ (Z + μ) ∂μ0 + ∫ Z, g μ (Z + μ) * (∑ i, Z i a) ∂μ0`
and uniform bound `|φ'(t)| ≤ B' + n * B` on `ball 0 (1/16)`. -/
lemma hasDerivAt_gaussian_shift_expectation {n d : ℕ} (a : Fin d)
    {g : Vec d → (Fin n → Vec d) → ℝ} {g' : ℝ → Vec d → (Fin n → Vec d) → ℝ} {B B' : ℝ}
    (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hg_meas : ∀ μ, Measurable (g μ))
    (hg_bdd : ∀ μ D, |g μ D| ≤ B)
    (hg'_meas : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ), ∀ μ, Measurable (g' t μ))
    (hg_diff : ∀ μ D, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ),
      HasDerivAt (fun s => g (μ + s • stdBasis a) D) (g' t μ D) t)
    (hg'_bdd : ∀ μ D, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ), |g' t μ D| ≤ B')
    (μ : Vec d) :
    let μ0 := gaussianSampleMeasure n d 0 1
    let φ : ℝ → ℝ := fun t => ∫ D, g (μ + t • stdBasis a) D ∂(gaussianSampleMeasure n d (μ + t • stdBasis a) 1)
    let φ' : ℝ → ℝ := fun t =>
      (∫ Z, g' t μ (affineDataset 1 μ Z) ∂(gaussianSampleMeasure n d (t • stdBasis a) 1)) +
      (∫ Z, g (μ + t • stdBasis a) (affineDataset 1 μ Z) * (∑ i : Fin n, (Z i a - t)) ∂(gaussianSampleMeasure n d (t • stdBasis a) 1))
    (∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ), HasDerivAt φ (φ' t) t) ∧
    (∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ), |φ' t| ≤ B' + (n : ℝ) * B) ∧
    φ' 0 = (∫ Z, g' 0 μ (affineDataset 1 μ Z) ∂μ0) +
      (∫ Z, g μ (affineDataset 1 μ Z) * (∑ i : Fin n, Z i a) ∂μ0) := by
  intro μ0 φ φ'
  have : IsProbabilityMeasure μ0 := by
    dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]; infer_instance
  have hm_aff : Measurable (affineDataset (n := n) 1 μ) :=
    measurable_pi_iff.mpr fun i => ((measurable_mulVec _).comp (measurable_pi_apply i)).add measurable_const
  have hshift_eq : ∀ t : ℝ,
      φ t = ∫ Z, g (μ + t • stdBasis a) (affineDataset 1 μ Z) ∂(gaussianSampleMeasure n d (t • stdBasis a) 1) := by
    intro t
    dsimp only [φ]
    have hmap : Measure.map (affineDataset (n := n) 1 μ) (gaussianSampleMeasure n d (t • stdBasis a) 1) =
        gaussianSampleMeasure n d (μ + t • stdBasis a) 1 := by
      have hm1 : Measurable (affineDataset (n := n) 1 (t • stdBasis a)) :=
        measurable_pi_iff.mpr fun i => ((measurable_mulVec _).comp (measurable_pi_apply i)).add measurable_const
      rw [← gaussianSample_affine_map (n := n) 1 (t • stdBasis a),
          ← gaussianSample_affine_map (n := n) 1 (μ + t • stdBasis a),
          Measure.map_map hm_aff hm1]
      congr 1; ext Z i k; simp [affineDataset, Matrix.one_mulVec]; ring
    rw [← hmap, integral_map hm_aff.aemeasurable (hg_meas _).aestronglyMeasurable]
  let r_fn : ℝ → (Fin n → Vec d) → ℝ := fun t Z =>
    Real.exp (t * (∑ i : Fin n, Z i a) - (n : ℝ) * t ^ 2 / 2)
  let F : ℝ → (Fin n → Vec d) → ℝ := fun t Z => g (μ + t • stdBasis a) (affineDataset 1 μ Z) * r_fn t Z
  let F' : ℝ → (Fin n → Vec d) → ℝ := fun t Z =>
    (g' t μ (affineDataset 1 μ Z) + g (μ + t • stdBasis a) (affineDataset 1 μ Z) * (∑ i : Fin n, (Z i a - t))) * r_fn t Z
  have hdens_meas : ∀ t : ℝ, Measurable (fun Z : Fin n → Vec d =>
      ENNReal.ofReal (Real.exp ((∑ i : Fin n, dot (t • stdBasis a) (Z i)) -
        (n : ℝ) * euclidNormSq (t • stdBasis a) / 2))) := by
    intro t
    have hm1 : Measurable (fun Z : Fin n → Vec d => ∑ i : Fin n, dot (t • stdBasis a) (Z i)) := by
      refine Finset.measurable_sum Finset.univ fun i _ => ?_
      change Measurable (fun Z : Fin n → Vec d => ∑ k : Fin d, (t • stdBasis a) k * Z i k)
      exact Finset.measurable_sum Finset.univ fun k _ =>
        measurable_const.mul ((measurable_pi_apply k).comp (measurable_pi_apply i))
    exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (hm1.sub measurable_const))
  have hF_eq : ∀ t : ℝ, φ t = ∫ Z, F t Z ∂μ0 := by
    intro t
    rw [hshift_eq t, gaussianSampleMeasure_one_withDensity (t • stdBasis a),
        integral_withDensity_eq_integral_toReal_smul (hdens_meas t) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun Z => ?_)
    have hdot : ∀ i : Fin n, dot (t • stdBasis a) (Z i) = t * Z i a := fun i => by
      simp [dot, stdBasis, Pi.smul_apply, smul_eq_mul]
    have hnsq : euclidNormSq (t • stdBasis a) = t ^ 2 := by
      unfold euclidNormSq; simp [stdBasis, Pi.smul_apply, smul_eq_mul]
    have hsum : (∑ i : Fin n, dot (t • stdBasis a) (Z i)) - (n : ℝ) * euclidNormSq (t • stdBasis a) / 2 =
        t * (∑ i : Fin n, Z i a) - (n : ℝ) * t ^ 2 / 2 := by
      simp_rw [hdot, hnsq, ← Finset.mul_sum]
    dsimp only
    rw [hsum, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
  have hr_le : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ), ∀ Z : Fin n → Vec d,
      r_fn t Z ≤ Real.exp ((1 / 8 : ℝ) * ∑ i : Fin n, euclidNormSq (Z i) + (n : ℝ) / 16) := by
    intro t ht Z
    have ht_abs : |t| < 1 / 16 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    apply Real.exp_le_exp.mpr
    have h1 : t * (∑ i : Fin n, Z i a) ≤ (1 / 16 : ℝ) * ∑ i : Fin n, |Z i a| := by
      calc t * (∑ i : Fin n, Z i a) ≤ |t * (∑ i : Fin n, Z i a)| := le_abs_self _
        _ = |t| * |∑ i : Fin n, Z i a| := abs_mul _ _
        _ ≤ (1 / 16 : ℝ) * (∑ i : Fin n, |Z i a|) :=
            mul_le_mul ht_abs.le (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (by norm_num)
    have h2 : ∑ i : Fin n, |Z i a| ≤ ∑ i : Fin n, (euclidNormSq (Z i) + 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hsq : (Z i a) ^ 2 ≤ euclidNormSq (Z i) :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      nlinarith [sq_abs (Z i a), sq_nonneg (|Z i a| - 1)]
    have h3 : ∑ i : Fin n, (euclidNormSq (Z i) + 1) = (∑ i : Fin n, euclidNormSq (Z i)) + (n : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h4 : 0 ≤ (n : ℝ) * t ^ 2 / 2 := by positivity
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => euclidNormSq_nonneg (Z i))]
  -- Actually let's use bound2 := (B' + 16 * B * (n + 1)) * exp(n/16 + 1) * exp(1/4 ∑ ‖Z i‖²)!
  let C_dom : ℝ := (B' + 16 * B * ((n : ℝ) + 1)) * Real.exp ((n : ℝ) / 16 + 1)
  let bound2 : (Fin n → Vec d) → ℝ := fun Z =>
    C_dom * Real.exp ((1 / 4 : ℝ) * ∑ i : Fin n, euclidNormSq (Z i))
  have hbound2_int : Integrable bound2 μ0 :=
    (integrable_exp_quarter_sample (n := n) (d := d)).const_mul C_dom
  have hF'_le : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ), ∀ Z : Fin n → Vec d, ‖F' t Z‖ ≤ bound2 Z := by
    intro t ht Z
    have ht_abs : |t| < 1 / 16 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    rw [Real.norm_eq_abs]
    dsimp only [F']
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsum_le : |∑ i : Fin n, (Z i a - t)| ≤ (∑ i : Fin n, euclidNormSq (Z i)) + 2 * (n : ℝ) := by
      calc |∑ i : Fin n, (Z i a - t)| ≤ ∑ i : Fin n, |Z i a - t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, (euclidNormSq (Z i) + 2) := Finset.sum_le_sum fun i _ => by
            have hsq : (Z i a) ^ 2 ≤ euclidNormSq (Z i) :=
              Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
            have htri := abs_sub_le (Z i a) 0 t
            simp only [sub_zero, zero_sub, abs_neg] at htri
            nlinarith [sq_abs (Z i a), sq_nonneg (|Z i a| - 1), ht_abs]
        _ = (∑ i : Fin n, euclidNormSq (Z i)) + 2 * (n : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hcoef : |g' t μ (affineDataset 1 μ Z) + g (μ + t • stdBasis a) (affineDataset 1 μ Z) * (∑ i : Fin n, (Z i a - t))| ≤
        B' + B * ((∑ i : Fin n, euclidNormSq (Z i)) + 2 * (n : ℝ)) := by
      have htri := abs_add_le (g' t μ (affineDataset 1 μ Z)) (g (μ + t • stdBasis a) (affineDataset 1 μ Z) * (∑ i : Fin n, (Z i a - t)))
      rw [abs_mul] at htri
      have h1 := hg'_bdd μ (affineDataset 1 μ Z) t ht
      have h2 := mul_le_mul (hg_bdd (μ + t • stdBasis a) (affineDataset 1 μ Z)) hsum_le (abs_nonneg _) hB
      linarith
    -- Use 1 + (1/8) S ≤ exp((1/8) S) where S = ∑ ‖Z i‖²
    set S : ℝ := ∑ i : Fin n, euclidNormSq (Z i)
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => euclidNormSq_nonneg (Z i)
    have hexp_S : 1 + (1 / 8 : ℝ) * S ≤ Real.exp ((1 / 8 : ℝ) * S) := by
      have := Real.add_one_le_exp ((1 / 8 : ℝ) * S); linarith
    have hcoef2 : B' + B * (S + 2 * (n : ℝ)) ≤ (B' + 16 * B * ((n : ℝ) + 1)) * Real.exp ((1 / 8 : ℝ) * S) := by
      have h1 : B' + B * (S + 2 * (n : ℝ)) ≤ (B' + 16 * B * ((n : ℝ) + 1)) * (1 + (1 / 8 : ℝ) * S) := by
        have ha1 : 0 ≤ B' * S := mul_nonneg hB' hS_nn
        have ha2 : 0 ≤ B * S := mul_nonneg hB hS_nn
        have ha3 : 0 ≤ B * (n : ℝ) * S := mul_nonneg (mul_nonneg hB (Nat.cast_nonneg n)) hS_nn
        have ha4 : 0 ≤ B * (n : ℝ) := mul_nonneg hB (Nat.cast_nonneg n)
        linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_left hexp_S (by positivity))
    have hexp_prod : Real.exp ((1 / 8 : ℝ) * S) * Real.exp ((1 / 8 : ℝ) * S + (n : ℝ) / 16) ≤
        Real.exp ((n : ℝ) / 16 + 1) * Real.exp ((1 / 4 : ℝ) * S) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc |g' t μ (affineDataset 1 μ Z) + g (μ + t • stdBasis a) (affineDataset 1 μ Z) * (∑ i : Fin n, (Z i a - t))| * r_fn t Z
        ≤ ((B' + 16 * B * ((n : ℝ) + 1)) * Real.exp ((1 / 8 : ℝ) * S)) *
          Real.exp ((1 / 8 : ℝ) * S + (n : ℝ) / 16) :=
          mul_le_mul (le_trans hcoef hcoef2) (hr_le t ht Z) (Real.exp_pos _).le (by positivity)
      _ = (B' + 16 * B * ((n : ℝ) + 1)) * (Real.exp ((1 / 8 : ℝ) * S) * Real.exp ((1 / 8 : ℝ) * S + (n : ℝ) / 16)) := by ring
      _ ≤ (B' + 16 * B * ((n : ℝ) + 1)) * (Real.exp ((n : ℝ) / 16 + 1) * Real.exp ((1 / 4 : ℝ) * S)) :=
          mul_le_mul_of_nonneg_left hexp_prod (by positivity)
      _ = bound2 Z := by dsimp only [bound2, C_dom]; ring
  have hF_diff : ∀ Z, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ), HasDerivAt (fun s => F s Z) (F' t Z) t := by
    intro Z t ht
    have hd_g := hg_diff μ (affineDataset 1 μ Z) t ht
    have hd_r : HasDerivAt (fun s => r_fn s Z) ((∑ i : Fin n, (Z i a - t)) * r_fn t Z) t := by
      have harg : HasDerivAt (fun s : ℝ => s * (∑ i : Fin n, Z i a) - (n : ℝ) * s ^ 2 / 2)
          (∑ i : Fin n, (Z i a - t)) t := by
        have h1 : HasDerivAt (fun s : ℝ => s * (∑ i : Fin n, Z i a)) (1 * (∑ i : Fin n, Z i a)) t :=
          (hasDerivAt_id t).mul_const _
        have h2 : HasDerivAt (fun s : ℝ => (n : ℝ) * s ^ 2 / 2) ((n : ℝ) * (2 * t ^ (2 - 1)) / 2) t :=
          (((hasDerivAt_pow 2 t).const_mul (n : ℝ)).div_const 2)
        have heq : 1 * (∑ i : Fin n, Z i a) - (n : ℝ) * (2 * t ^ (2 - 1)) / 2 = ∑ i : Fin n, (Z i a - t) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num; ring
        rw [← heq]; exact h1.sub h2
      simpa [r_fn, mul_comm] using harg.exp
    convert hd_g.mul hd_r using 1
    dsimp only [F']; ring
  -- Also F' t Z integrates to φ' t for t ∈ ball 0 (1/16)
  have hF'_int_eq : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ), φ' t = ∫ Z, F' t Z ∂μ0 := by
    intro t ht
    dsimp only [φ']
    have hr_meas : Measurable (fun Z : Fin n → Vec d => r_fn t Z) :=
      Real.continuous_exp.measurable.comp
        ((measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply a).comp (measurable_pi_apply i))).sub measurable_const)
    have hsum_meas : Measurable (fun Z : Fin n → Vec d => ∑ i : Fin n, (Z i a - t)) :=
      Finset.measurable_sum Finset.univ fun i _ =>
        Measurable.sub (f := fun Z : Fin n → Vec d => Z i a) (g := fun _ => t)
          ((measurable_pi_apply a).comp (measurable_pi_apply i)) measurable_const
    have h1 : (∫ Z, g' t μ (affineDataset 1 μ Z) ∂(gaussianSampleMeasure n d (t • stdBasis a) 1)) =
        ∫ Z, g' t μ (affineDataset 1 μ Z) * r_fn t Z ∂μ0 := by
      rw [gaussianSampleMeasure_one_withDensity (t • stdBasis a),
          integral_withDensity_eq_integral_toReal_smul (hdens_meas t) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun Z => ?_)
      have hdot : ∀ i : Fin n, dot (t • stdBasis a) (Z i) = t * Z i a := fun i => by
        simp [dot, stdBasis, Pi.smul_apply, smul_eq_mul]
      have hnsq : euclidNormSq (t • stdBasis a) = t ^ 2 := by
        unfold euclidNormSq; simp [stdBasis, Pi.smul_apply, smul_eq_mul]
      have hsum : (∑ i : Fin n, dot (t • stdBasis a) (Z i)) - (n : ℝ) * euclidNormSq (t • stdBasis a) / 2 =
          t * (∑ i : Fin n, Z i a) - (n : ℝ) * t ^ 2 / 2 := by
        simp_rw [hdot, hnsq, ← Finset.mul_sum]
      dsimp only
      rw [hsum, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
    have h2 : (∫ Z, g (μ + t • stdBasis a) (affineDataset 1 μ Z) * (∑ i : Fin n, (Z i a - t)) ∂(gaussianSampleMeasure n d (t • stdBasis a) 1)) =
        ∫ Z, g (μ + t • stdBasis a) (affineDataset 1 μ Z) * (∑ i : Fin n, (Z i a - t)) * r_fn t Z ∂μ0 := by
      rw [gaussianSampleMeasure_one_withDensity (t • stdBasis a),
          integral_withDensity_eq_integral_toReal_smul (hdens_meas t) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun Z => ?_)
      have hdot : ∀ i : Fin n, dot (t • stdBasis a) (Z i) = t * Z i a := fun i => by
        simp [dot, stdBasis, Pi.smul_apply, smul_eq_mul]
      have hnsq : euclidNormSq (t • stdBasis a) = t ^ 2 := by
        unfold euclidNormSq; simp [stdBasis, Pi.smul_apply, smul_eq_mul]
      have hsum : (∑ i : Fin n, dot (t • stdBasis a) (Z i)) - (n : ℝ) * euclidNormSq (t • stdBasis a) / 2 =
          t * (∑ i : Fin n, Z i a) - (n : ℝ) * t ^ 2 / 2 := by
        simp_rw [hdot, hnsq, ← Finset.mul_sum]
      dsimp only
      rw [hsum, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
    have hint1 : Integrable (fun Z => g' t μ (affineDataset 1 μ Z) * r_fn t Z) μ0 := by
      refine hbound2_int.mono' (((hg'_meas t ht μ).comp hm_aff).mul hr_meas).aestronglyMeasurable (ae_of_all _ fun Z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      set S : ℝ := ∑ i : Fin n, euclidNormSq (Z i)
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => euclidNormSq_nonneg (Z i)
      calc |g' t μ (affineDataset 1 μ Z)| * r_fn t Z
          ≤ B' * Real.exp ((1 / 8 : ℝ) * S + (n : ℝ) / 16) :=
            mul_le_mul (hg'_bdd μ _ t ht) (hr_le t ht Z) (Real.exp_pos _).le hB'
        _ ≤ C_dom * Real.exp ((1 / 4 : ℝ) * S) := by
            have h1 : B' ≤ B' + 16 * B * ((n : ℝ) + 1) := le_add_of_nonneg_right (by positivity)
            have h2 : Real.exp ((1 / 8 : ℝ) * S + (n : ℝ) / 16) ≤ Real.exp ((n : ℝ) / 16 + 1) * Real.exp ((1 / 4 : ℝ) * S) := by
              rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
            dsimp only [C_dom]
            calc B' * Real.exp ((1 / 8 : ℝ) * S + (n : ℝ) / 16)
                ≤ (B' + 16 * B * ((n : ℝ) + 1)) * (Real.exp ((n : ℝ) / 16 + 1) * Real.exp ((1 / 4 : ℝ) * S)) :=
                  mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
              _ = _ := by ring
    have hint2 : Integrable (fun Z => g (μ + t • stdBasis a) (affineDataset 1 μ Z) * (∑ i : Fin n, (Z i a - t)) * r_fn t Z) μ0 := by
      have hrew : (fun Z => g (μ + t • stdBasis a) (affineDataset 1 μ Z) * (∑ i : Fin n, (Z i a - t)) * r_fn t Z) =
          fun Z => F' t Z - g' t μ (affineDataset 1 μ Z) * r_fn t Z := by
        ext Z; dsimp only [F']; ring
      rw [hrew]
      have hF'_int : Integrable (F' t) μ0 :=
        hbound2_int.mono' ((((hg'_meas t ht μ).comp hm_aff).add (((hg_meas _).comp hm_aff).mul hsum_meas)).mul hr_meas).aestronglyMeasurable
          (ae_of_all _ fun Z => hF'_le t ht Z)
      exact hF'_int.sub hint1
    rw [h1, h2, ← integral_add hint1 hint2]
    refine integral_congr_ae (ae_of_all _ fun Z => ?_)
    dsimp only [F']; ring
  -- Part 1: HasDerivAt φ (φ' t) t via hasDerivAt_integral_of_dominated_loc_of_deriv_le!
  have hpart1 : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ), HasDerivAt φ (φ' t) t := by
    intro t ht
    have hfun_eq : φ = fun s => ∫ Z, F s Z ∂μ0 := funext hF_eq
    rw [hfun_eq, hF'_int_eq t ht]
    have hball_nhds : Metric.ball (0 : ℝ) (1 / 16 : ℝ) ∈ 𝓝 t := Metric.isOpen_ball.mem_nhds ht
    have hF_meas_all : ∀ s ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ), AEStronglyMeasurable (F s) μ0 := fun s _ =>
      (((hg_meas _).comp hm_aff).mul (Real.continuous_exp.measurable.comp
        ((measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply a).comp (measurable_pi_apply i))).sub measurable_const))).aestronglyMeasurable
    have hF_int_t : Integrable (F t) μ0 := by
      refine hbound2_int.mono' (hF_meas_all t ht) (ae_of_all _ fun Z => ?_)
      rw [Real.norm_eq_abs]; dsimp only [F]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      set S : ℝ := ∑ i : Fin n, euclidNormSq (Z i)
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => euclidNormSq_nonneg (Z i)
      have h1 : B ≤ B' + 16 * B * ((n : ℝ) + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : Real.exp ((1 / 8 : ℝ) * S + (n : ℝ) / 16) ≤ Real.exp ((n : ℝ) / 16 + 1) * Real.exp ((1 / 4 : ℝ) * S) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      calc |g (μ + t • stdBasis a) (affineDataset 1 μ Z)| * r_fn t Z
          ≤ B * Real.exp ((1 / 8 : ℝ) * S + (n : ℝ) / 16) :=
            mul_le_mul (hg_bdd _ _) (hr_le t ht Z) (Real.exp_pos _).le hB
        _ ≤ (B' + 16 * B * ((n : ℝ) + 1)) * (Real.exp ((n : ℝ) / 16 + 1) * Real.exp ((1 / 4 : ℝ) * S)) :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ = bound2 Z := by dsimp only [bound2, C_dom]; ring
    have hsum_meas_t : Measurable (fun Z : Fin n → Vec d => ∑ i : Fin n, (Z i a - t)) :=
      Finset.measurable_sum Finset.univ fun i _ =>
        Measurable.sub (f := fun Z : Fin n → Vec d => Z i a) (g := fun _ => t)
          ((measurable_pi_apply a).comp (measurable_pi_apply i)) measurable_const
    have hF'_meas_t : AEStronglyMeasurable (F' t) μ0 :=
      ((((hg'_meas t ht μ).comp hm_aff).add (((hg_meas _).comp hm_aff).mul hsum_meas_t)).mul
        (Real.continuous_exp.measurable.comp
          ((measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply a).comp (measurable_pi_apply i))).sub measurable_const))).aestronglyMeasurable
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ0) hball_nhds
      (Filter.Eventually.of_forall fun s => by
        by_cases hs : s ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ)
        · exact hF_meas_all s hs
        · exact (((hg_meas _).comp hm_aff).mul (Real.continuous_exp.measurable.comp
            ((measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply a).comp (measurable_pi_apply i))).sub measurable_const))).aestronglyMeasurable)
      hF_int_t hF'_meas_t (ae_of_all _ fun Z s hs => hF'_le s hs Z) hbound2_int
      (ae_of_all _ fun Z s hs => hF_diff Z s hs)).2
  -- Part 2: |φ' t| ≤ B' + n * B on ball 0 (1/16) (change variables Z = W + t e_a!)
  have hpart2 : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ), |φ' t| ≤ B' + (n : ℝ) * B := by
    intro t ht
    dsimp only [φ']
    have hmap_t := gaussianSample_affine_map (n := n) 1 (t • stdBasis a)
    have hm_t : Measurable (affineDataset (n := n) 1 (t • stdBasis a)) :=
      measurable_pi_iff.mpr fun i => ((measurable_mulVec _).comp (measurable_pi_apply i)).add measurable_const
    have h1 : |∫ Z, g' t μ (affineDataset 1 μ Z) ∂(gaussianSampleMeasure n d (t • stdBasis a) 1)| ≤ B' := by
      rw [← gaussianSample_affine_map (n := n) 1 (t • stdBasis a),
          integral_map (f := fun Z => g' t μ (affineDataset 1 μ Z)) hm_t.aemeasurable ((hg'_meas t ht μ).comp hm_aff).aestronglyMeasurable]
      calc |∫ W, g' t μ (affineDataset 1 μ (affineDataset 1 (t • stdBasis a) W)) ∂μ0|
          ≤ ∫ W, |g' t μ (affineDataset 1 μ (affineDataset 1 (t • stdBasis a) W))| ∂μ0 := abs_integral_le_integral_abs
        _ ≤ ∫ _W, B' ∂μ0 := integral_mono (Integrable.of_bound
            (((hg'_meas t ht μ).comp hm_aff).comp hm_t).aestronglyMeasurable B'
            (ae_of_all _ fun W => by simp only [Function.comp_apply, Real.norm_eq_abs]; exact hg'_bdd μ _ t ht)).abs
            (integrable_const B') (fun W => hg'_bdd μ _ t ht)
        _ = B' := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have h2 : |∫ Z, g (μ + t • stdBasis a) (affineDataset 1 μ Z) * (∑ i : Fin n, (Z i a - t))
        ∂(gaussianSampleMeasure n d (t • stdBasis a) 1)| ≤ (n : ℝ) * B := by
      have hsum_meas_t2 : Measurable (fun Z : Fin n → Vec d => ∑ i : Fin n, (Z i a - t)) :=
        Finset.measurable_sum Finset.univ fun i _ =>
          Measurable.sub (f := fun Z : Fin n → Vec d => Z i a) (g := fun _ => t)
            ((measurable_pi_apply a).comp (measurable_pi_apply i)) measurable_const
      rw [← gaussianSample_affine_map (n := n) 1 (t • stdBasis a),
          integral_map (f := fun Z => g (μ + t • stdBasis a) (affineDataset 1 μ Z) * (∑ i : Fin n, (Z i a - t)))
            hm_t.aemeasurable (((hg_meas _).comp hm_aff).mul hsum_meas_t2).aestronglyMeasurable]
      have hrew : ∀ W : Fin n → Vec d, (∑ i : Fin n, (affineDataset 1 (t • stdBasis a) W i a - t)) = ∑ i : Fin n, W i a := fun W =>
        Finset.sum_congr rfl fun i _ => by simp [affineDataset, Matrix.one_mulVec, stdBasis]
      have hint_W : ∀ i : Fin n, Integrable (fun W : Fin n → Vec d => |W i a|) μ0 := fun i => by
        have hmp_i : MeasurePreserving (fun W : Fin n → Vec d => W i) μ0 (stdGaussian d) := by
          dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]
          exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussian d) i
        exact (hmp_i.integrable_comp_of_integrable (stdGaussian_integrable_coord a)).abs
      have hint_sum : Integrable (fun W : Fin n → Vec d => B * ∑ i : Fin n, |W i a|) μ0 :=
        (integrable_finset_sum' Finset.univ fun i _ => hint_W i).const_mul B
      have hW_int : ∀ i : Fin n, (∫ W : Fin n → Vec d, |W i a| ∂μ0) ≤ 1 := fun i => by
        have hmp_i : MeasurePreserving (fun W : Fin n → Vec d => W i) μ0 (stdGaussian d) := by
          dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]
          exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussian d) i
        have h_eq : (∫ x : Vec d, |x a| ∂(stdGaussian d)) = ∫ W : Fin n → Vec d, |W i a| ∂μ0 := by
          conv_lhs => rw [← hmp_i.map_eq]
          exact integral_map hmp_i.measurable.aemeasurable
            (by rw [hmp_i.map_eq]; exact (stdGaussian_integrable_coord a).abs.aestronglyMeasurable)
        rw [← h_eq]
        have hdot_eq : (fun x : Vec d => |x a|) = fun x => |dot (stdBasis a) x| := by ext x; simp [dot, stdBasis]
        rw [hdot_eq]
        have hle := stdGaussian_abs_dot_le (stdBasis a)
        have hne : euclidNorm (stdBasis a) = 1 := by
          unfold euclidNorm euclidNormSq; simp [stdBasis]
        linarith
      calc |∫ W, g (μ + t • stdBasis a) (affineDataset 1 μ (affineDataset 1 (t • stdBasis a) W)) *
            (∑ i : Fin n, (affineDataset 1 (t • stdBasis a) W i a - t)) ∂μ0|
          ≤ ∫ W, |g (μ + t • stdBasis a) (affineDataset 1 μ (affineDataset 1 (t • stdBasis a) W)) *
              (∑ i : Fin n, (affineDataset 1 (t • stdBasis a) W i a - t))| ∂μ0 := abs_integral_le_integral_abs
        _ ≤ ∫ W, (B * ∑ i : Fin n, |W i a|) ∂μ0 := by
            refine integral_mono ?_ hint_sum fun W => ?_
            · refine hint_sum.mono' ?_ (ae_of_all _ fun W => ?_)
              · exact (continuous_abs.measurable.comp ((((hg_meas _).comp hm_aff).comp hm_t).mul (Finset.measurable_sum Finset.univ fun i _ =>
                  Measurable.sub (f := fun W : Fin n → Vec d => affineDataset 1 (t • stdBasis a) W i a) (g := fun _ => t)
                    (Measurable.comp (g := fun Z : Fin n → Vec d => Z i a) ((measurable_pi_apply a).comp (measurable_pi_apply i)) hm_t) measurable_const))).aestronglyMeasurable
              · rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul, hrew W]
                exact mul_le_mul (hg_bdd _ _) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) hB
            · rw [abs_mul, hrew W]
              exact mul_le_mul (hg_bdd _ _) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) hB
        _ = B * ∑ i : Fin n, ∫ W, |W i a| ∂μ0 := by
            rw [integral_const_mul, integral_finset_sum' Finset.univ fun i _ => hint_W i]
        _ ≤ B * ∑ _i : Fin n, (1 : ℝ) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hW_int i) hB
        _ = (n : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have htri := abs_add_le
      (∫ Z, g' t μ (affineDataset 1 μ Z) ∂(gaussianSampleMeasure n d (t • stdBasis a) 1))
      (∫ Z, g (μ + t • stdBasis a) (affineDataset 1 μ Z) * (∑ i : Fin n, (Z i a - t)) ∂(gaussianSampleMeasure n d (t • stdBasis a) 1))
    linarith
  have hpart3 : φ' 0 = (∫ Z, g' 0 μ (affineDataset 1 μ Z) ∂μ0) +
      (∫ Z, g μ (affineDataset 1 μ Z) * (∑ i : Fin n, Z i a) ∂μ0) := by
    simp [φ', μ0]
  exact ⟨hpart1, hpart2, hpart3⟩

set_option maxHeartbeats 800000 in
/-- **Box-averaged Gaussian translation Stein inequality**:
For any `M > 0`, `a : Fin d`, and bounded differentiable `g(μ, D)` with `|g| ≤ B`, `|g'| ≤ B'`,
`∫ μ, ∫ Z, -(g' 0 μ (Z + μ)) ∂μ0 ∂(unifBox d M) ≤ ∫ μ, ∫ Z, g μ (Z + μ) * (∑ i, Z i a) ∂μ0 ∂(unifBox d M) + B / M`. -/
lemma unifBox_translation_stein {n d : ℕ} (a : Fin d) {M B B' : ℝ}
    (hM : 0 < M) (hB : 0 ≤ B) (hB' : 0 ≤ B')
    {g : Vec d → (Fin n → Vec d) → ℝ} {g' : ℝ → Vec d → (Fin n → Vec d) → ℝ}
    (hg_joint : Measurable (fun q : Vec d × (Fin n → Vec d) => g q.1 q.2))
    (hg_bdd : ∀ μ D, |g μ D| ≤ B)
    (hg'_joint : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ),
      Measurable (fun q : Vec d × (Fin n → Vec d) => g' t q.1 q.2))
    (hg_diff : ∀ μ D, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ),
      HasDerivAt (fun s => g (μ + s • stdBasis a) D) (g' t μ D) t)
    (hg'_bdd : ∀ μ D, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ), |g' t μ D| ≤ B') :
    let μ0 := gaussianSampleMeasure n d 0 1
    (∫ μ, ∫ Z, -(g' 0 μ (affineDataset 1 μ Z)) ∂μ0 ∂(unifBox d M)) ≤
    (∫ μ, ∫ Z, g μ (affineDataset 1 μ Z) * (∑ i : Fin n, Z i a) ∂μ0 ∂(unifBox d M)) + B / M := by
  intro μ0
  haveI : IsProbabilityMeasure (unifBox d M) := isProbabilityMeasure_unifBox hM
  have : IsProbabilityMeasure μ0 := by
    dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]; infer_instance
  let h : Vec d → ℝ := fun μ => ∫ D, g μ D ∂(gaussianSampleMeasure n d μ 1)
  have hm_aff_joint : Measurable (fun q : Vec d × (Fin n → Vec d) => (q.1, affineDataset 1 q.1 q.2)) :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
      (((measurable_mulVec (1 : Mat d)).comp ((measurable_pi_apply i).comp measurable_snd)).add measurable_fst))
  have hh_eq : ∀ μ : Vec d, h μ = ∫ Z, g μ (affineDataset 1 μ Z) ∂μ0 := fun μ => by
    dsimp only [h]
    rw [← gaussianSample_affine_map 1 μ]
    have hm_aff : Measurable (affineDataset (n := n) 1 μ) :=
      measurable_pi_iff.mpr fun i => ((measurable_mulVec _).comp (measurable_pi_apply i)).add measurable_const
    exact integral_map hm_aff.aemeasurable (hg_joint.comp (Measurable.prodMk (measurable_const (a := μ)) measurable_id)).aestronglyMeasurable
  have hh_meas : Measurable h := by
    have hrew : h = fun μ => ∫ Z, g μ (affineDataset 1 μ Z) ∂μ0 := funext hh_eq
    rw [hrew]
    exact measurable_integral_prod_right (f := fun q : Vec d × (Fin n → Vec d) => g q.1 (affineDataset 1 q.1 q.2))
      (hg_joint.comp hm_aff_joint)
  have hh_bdd : ∀ μ, |h μ| ≤ B := fun μ => by
    rw [hh_eq μ]
    calc |∫ Z, g μ (affineDataset 1 μ Z) ∂μ0| ≤ ∫ Z, |g μ (affineDataset 1 μ Z)| ∂μ0 := abs_integral_le_integral_abs
      _ ≤ ∫ _Z, B ∂μ0 := integral_mono (Integrable.of_bound
          ((hg_joint.comp hm_aff_joint).comp (Measurable.prodMk (measurable_const (a := μ)) measurable_id)).aestronglyMeasurable B
          (ae_of_all _ fun Z => by simp only [Function.comp_apply, id_eq, Real.norm_eq_abs]; exact hg_bdd μ _)).abs
          (integrable_const B) (fun Z => hg_bdd μ _)
      _ = B := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  let φ : ℝ → Vec d → ℝ := fun t μ => h (μ + t • stdBasis a)
  let φ' : ℝ → Vec d → ℝ := fun t μ =>
    (∫ Z, g' t μ (affineDataset 1 μ Z) ∂(gaussianSampleMeasure n d (t • stdBasis a) 1)) +
    (∫ Z, g (μ + t • stdBasis a) (affineDataset 1 μ Z) * (∑ i : Fin n, (Z i a - t)) ∂(gaussianSampleMeasure n d (t • stdBasis a) 1))
  have hper_μ := fun μ => hasDerivAt_gaussian_shift_expectation a hB hB'
    (fun μ' => hg_joint.comp (Measurable.prodMk (measurable_const (a := μ')) measurable_id))
    hg_bdd
    (fun t ht μ' => (hg'_joint t ht).comp (Measurable.prodMk (measurable_const (a := μ')) measurable_id))
    hg_diff hg'_bdd μ
  have hΦ_deriv : HasDerivAt (fun t => ∫ μ, φ t μ ∂(unifBox d M)) (∫ μ, φ' 0 μ ∂(unifBox d M)) 0 := by
    have hball_nhds : Metric.ball (0 : ℝ) (1 / 16 : ℝ) ∈ 𝓝 (0 : ℝ) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num))
    have hφ_meas : ∀ s : ℝ, AEStronglyMeasurable (φ s) (unifBox d M) := fun s =>
      (hh_meas.comp (measurable_id.add measurable_const)).aestronglyMeasurable
    have hφ_int0 : Integrable (φ 0) (unifBox d M) :=
      Integrable.of_bound (hφ_meas 0) B (ae_of_all _ fun μ => by
        rw [Real.norm_eq_abs]; dsimp only [φ]; rw [zero_smul, add_zero]; exact hh_bdd μ)
    have hφ'_meas0 : AEStronglyMeasurable (φ' 0) (unifBox d M) := by
      have hrew : φ' 0 = fun μ =>
          (∫ Z, g' 0 μ (affineDataset 1 μ Z) ∂μ0) +
          (∫ Z, g μ (affineDataset 1 μ Z) * (∑ i : Fin n, Z i a) ∂μ0) := funext fun μ => (hper_μ μ).2.2
      rw [hrew]
      have hm1 : Measurable (fun μ => ∫ Z, g' 0 μ (affineDataset 1 μ Z) ∂μ0) :=
        measurable_integral_prod_right (f := fun q : Vec d × (Fin n → Vec d) => g' 0 q.1 (affineDataset 1 q.1 q.2))
          ((hg'_joint 0 (Metric.mem_ball_self (by norm_num))).comp hm_aff_joint)
      have hm2 : Measurable (fun μ => ∫ Z, g μ (affineDataset 1 μ Z) * (∑ i : Fin n, Z i a) ∂μ0) :=
        measurable_integral_prod_right (f := fun q : Vec d × (Fin n → Vec d) => g q.1 (affineDataset 1 q.1 q.2) * (∑ i : Fin n, q.2 i a))
          ((hg_joint.comp hm_aff_joint).mul (Finset.measurable_sum Finset.univ fun i _ =>
            (measurable_pi_apply a).comp ((measurable_pi_apply i).comp measurable_snd)))
      exact (hm1.add hm2).aestronglyMeasurable
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := unifBox d M) hball_nhds
      (Filter.Eventually.of_forall hφ_meas) hφ_int0 hφ'_meas0
      (ae_of_all _ fun μ t ht => by rw [Real.norm_eq_abs]; exact (hper_μ μ).2.1 t ht)
      (integrable_const (B' + (n : ℝ) * B))
      (ae_of_all _ fun μ t ht => (hper_μ μ).1 t ht)).2
  -- From hΦ_deriv and unifBox_shift_sub_le: |∫ μ, φ' 0 μ ∂(unifBox d M)| ≤ B / M!
  have hderiv_le : |∫ μ, φ' 0 μ ∂(unifBox d M)| ≤ B / M :=
    abs_deriv_le_of_shift_bound hM hΦ_deriv fun t ht0 htM => by
      have h0 : (∫ μ, φ 0 μ ∂(unifBox d M)) = ∫ μ, h μ ∂(unifBox d M) := by
        refine integral_congr_ae (ae_of_all _ fun μ => ?_); simp [φ]
      rw [h0]
      exact unifBox_shift_sub_le a hM hB ht0 htM hh_meas hh_bdd
  -- Unpack φ' 0 = ∫ g' + ∫ g * score into -∫ g' ≤ ∫ g * score + B / M!
  have hint_g' : Integrable (fun μ => ∫ Z, g' 0 μ (affineDataset 1 μ Z) ∂μ0) (unifBox d M) := by
    have hm1 : Measurable (fun μ => ∫ Z, g' 0 μ (affineDataset 1 μ Z) ∂μ0) :=
      measurable_integral_prod_right (f := fun q : Vec d × (Fin n → Vec d) => g' 0 q.1 (affineDataset 1 q.1 q.2))
        ((hg'_joint 0 (Metric.mem_ball_self (by norm_num))).comp hm_aff_joint)
    refine Integrable.of_bound hm1.aestronglyMeasurable B' (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs]
    calc |∫ Z, g' 0 μ (affineDataset 1 μ Z) ∂μ0| ≤ ∫ Z, |g' 0 μ (affineDataset 1 μ Z)| ∂μ0 := abs_integral_le_integral_abs
      _ ≤ ∫ _Z, B' ∂μ0 := integral_mono (Integrable.of_bound
          (((hg'_joint 0 (Metric.mem_ball_self (by norm_num))).comp hm_aff_joint).comp
            (Measurable.prodMk (measurable_const (a := μ)) measurable_id)).aestronglyMeasurable B'
          (ae_of_all _ fun Z => by
            simp only [Function.comp_apply, id_eq, Real.norm_eq_abs]
            exact hg'_bdd μ _ 0 (Metric.mem_ball_self (by norm_num)))).abs
          (integrable_const B') (fun Z => hg'_bdd μ _ 0 (Metric.mem_ball_self (by norm_num)))
      _ = B' := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  have hint_score : Integrable (fun μ => ∫ Z, g μ (affineDataset 1 μ Z) * (∑ i : Fin n, Z i a) ∂μ0) (unifBox d M) := by
    have hm2 : Measurable (fun μ => ∫ Z, g μ (affineDataset 1 μ Z) * (∑ i : Fin n, Z i a) ∂μ0) :=
      measurable_integral_prod_right (f := fun q : Vec d × (Fin n → Vec d) => g q.1 (affineDataset 1 q.1 q.2) * (∑ i : Fin n, q.2 i a))
        ((hg_joint.comp hm_aff_joint).mul (Finset.measurable_sum Finset.univ fun i _ =>
          (measurable_pi_apply a).comp ((measurable_pi_apply i).comp measurable_snd)))
    refine Integrable.of_bound hm2.aestronglyMeasurable (B' + (n : ℝ) * B + B') (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs]
    have h1 := (hper_μ μ).2.1 0 (Metric.mem_ball_self (by norm_num))
    rw [(hper_μ μ).2.2] at h1
    have h2 : |∫ Z, g' 0 μ (affineDataset 1 μ Z) ∂μ0| ≤ B' := by
      calc |∫ Z, g' 0 μ (affineDataset 1 μ Z) ∂μ0| ≤ ∫ Z, |g' 0 μ (affineDataset 1 μ Z)| ∂μ0 := abs_integral_le_integral_abs
        _ ≤ ∫ _Z, B' ∂μ0 := integral_mono (Integrable.of_bound
            (((hg'_joint 0 (Metric.mem_ball_self (by norm_num))).comp hm_aff_joint).comp
              (Measurable.prodMk (measurable_const (a := μ)) measurable_id)).aestronglyMeasurable B'
            (ae_of_all _ fun Z => by
              simp only [Function.comp_apply, id_eq, Real.norm_eq_abs]
              exact hg'_bdd μ _ 0 (Metric.mem_ball_self (by norm_num)))).abs
            (integrable_const B') (fun Z => hg'_bdd μ _ 0 (Metric.mem_ball_self (by norm_num)))
        _ = B' := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have htri := abs_add_le
      ((∫ Z, g' 0 μ (affineDataset 1 μ Z) ∂μ0) + (∫ Z, g μ (affineDataset 1 μ Z) * (∑ i : Fin n, Z i a) ∂μ0))
      (-(∫ Z, g' 0 μ (affineDataset 1 μ Z) ∂μ0))
    have hsimp : ((∫ Z, g' 0 μ (affineDataset 1 μ Z) ∂μ0) + (∫ Z, g μ (affineDataset 1 μ Z) * (∑ i : Fin n, Z i a) ∂μ0)) +
        (-(∫ Z, g' 0 μ (affineDataset 1 μ Z) ∂μ0)) = ∫ Z, g μ (affineDataset 1 μ Z) * (∑ i : Fin n, Z i a) ∂μ0 := by ring
    rw [hsimp, abs_neg] at htri
    exact le_trans htri (add_le_add h1 h2)
  have hφ'0_int : (∫ μ, φ' 0 μ ∂(unifBox d M)) =
      (∫ μ, ∫ Z, g' 0 μ (affineDataset 1 μ Z) ∂μ0 ∂(unifBox d M)) +
      (∫ μ, ∫ Z, g μ (affineDataset 1 μ Z) * (∑ i : Fin n, Z i a) ∂μ0 ∂(unifBox d M)) := by
    have hrew : φ' 0 = fun μ => (∫ Z, g' 0 μ (affineDataset 1 μ Z) ∂μ0) +
        (∫ Z, g μ (affineDataset 1 μ Z) * (∑ i : Fin n, Z i a) ∂μ0) := funext fun μ => (hper_μ μ).2.2
    rw [hrew, integral_add hint_g' hint_score]
  have hneg_eq : (∫ μ, ∫ Z, -(g' 0 μ (affineDataset 1 μ Z)) ∂μ0 ∂(unifBox d M)) =
      -(∫ μ, ∫ Z, g' 0 μ (affineDataset 1 μ Z) ∂μ0 ∂(unifBox d M)) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun μ => ?_); exact integral_neg _
  rw [hφ'0_int] at hderiv_le
  rw [hneg_eq]
  linarith [(abs_le.mp hderiv_le).1]

/-! ### 3. Per-`μ` Translation Replacement Bound (Conditional on Fixed `μ`) -/

set_option maxHeartbeats 800000 in
/-- Conditional on fixed `μ ∈ ℝ^d`, the Gaussian score expectation for `F_μ(D, r) = w (b - μ) / B_μ`
is bounded by `n * (64 η_b + 2 √d * bad_prob)` (identical to Step 4 of Theorem 1, without needing
translation equivariance). -/
lemma fixed_mu_trans_score_rhs_le {n d : ℕ} {R : Type*} [MeasurableSpace R]
    {L ε α η_V η_b bad_prob : ℝ}
    (hL : 64 ≤ L) (hα : 0 < α) (hη_V_nn : 0 ≤ η_V) (hη_V_le : η_V ≤ 1 / 4)
    (hη_b_nn : 0 ≤ η_b) (hη_b_le : η_b ≤ 1 / 4)
    (hηV_le_10ηb : η_V ≤ 10 * η_b) (h16_le : 16 * ε / L ≤ η_V) (hbad_nn : 0 ≤ bad_prob)
    (ρ_R : Measure R) [IsProbabilityMeasure ρ_R]
    (p_fn : (Fin n → Vec d) → R → ℝ)
    (b_fn : (Fin n → Vec d) → R → Vec d)
    (V_fn : (Fin n → Vec d) → R → Mat d)
    (hp_meas : Measurable (fun q : (Fin n → Vec d) × R => p_fn q.1 q.2))
    (hb_meas : ∀ a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => b_fn q.1 q.2 a))
    (hV_meas : ∀ j a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => V_fn q.1 q.2 j a))
    (hp_range : ∀ D r, 0 ≤ p_fn D r ∧ p_fn D r ≤ 1)
    (hV_psd : ∀ D r, (V_fn D r).PosSemidef)
    (G : (Fin n → Vec d) → (Fin n → Vec d) → Set R)
    (hG_meas : ∀ D D', MeasurableSet (G D D'))
    (hG_bad : ∀ D D', Neighboring D D' → ρ_R.real (G D D')ᶜ ≤ bad_prob)
    (hG_sens : ∀ D D' r, Neighboring D D' → r ∈ G D D' →
      0 < max (passWeight L (p_fn D r)) (passWeight L (p_fn D' r)) →
      |passWeight L (p_fn D r) - passWeight L (p_fn D' r)| ≤ 16 * ε / L ∧
      (∀ v : Vec d, |dot v ((V_fn D r - V_fn D' r).mulVec v)| ≤ η_V * dot v ((V_fn D' r).mulVec v)) ∧
      (∀ v : Vec d, |dot v (b_fn D r - b_fn D' r)| ≤ η_b * Real.sqrt (dot v ((V_fn D' r).mulVec v))))
    (μ : Vec d) :
    let μ0 := gaussianSampleMeasure n d 0 1
    let Bμ : (Fin n → Vec d) → R → ℝ := fun D r =>
      Real.sqrt (α ^ 2 + (V_fn D r).trace + euclidNormSq (b_fn D r - μ))
    let Fμ : (Fin n → Vec d) → R → Vec d := fun D r a =>
      passWeight L (p_fn D r) * ((b_fn D r a - μ a) / Bμ D r)
    (∑ a : Fin d, ∫ Z, (∫ r, Fμ (affineDataset 1 μ Z) r a ∂ρ_R) * (∑ i : Fin n, Z i a) ∂μ0) ≤
    (n : ℝ) * (64 * η_b + 2 * Real.sqrt (d : ℝ) * bad_prob) := by
  -- Notice: if we define shifted functions p̃ Z r := p_fn (affineDataset 1 μ Z) r,
  -- b̃ Z r := b_fn (affineDataset 1 μ Z) r - μ, Ṽ Z r := V_fn (affineDataset 1 μ Z) r,
  -- then this is LITERALLY the RHS bound of equivariant_step4_trans_score!
  -- Even better: we prove it directly by calling equivariant_step4_trans_score? No, equivariant_step4_trans_score
  -- assumes hp_trans, hb_trans, hV_trans. Instead, we can just reuse the exact 100-line RHS proof!
  intro μ0 Bμ Fμ
  classical
  have : IsProbabilityMeasure μ0 := by
    dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]; infer_instance
  have hL_pos : 0 < L := by linarith
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
  have hm_aff : Measurable (affineDataset (n := n) 1 μ) :=
    measurable_pi_iff.mpr fun i => ((measurable_mulVec _).comp (measurable_pi_apply i)).add measurable_const
  let pS : (Fin n → Vec d) → R → ℝ := fun Z r => p_fn (affineDataset 1 μ Z) r
  let bS : (Fin n → Vec d) → R → Vec d := fun Z r => b_fn (affineDataset 1 μ Z) r - μ
  let VS : (Fin n → Vec d) → R → Mat d := fun Z r => V_fn (affineDataset 1 μ Z) r
  let GS : (Fin n → Vec d) → (Fin n → Vec d) → Set R := fun Z Z' => G (affineDataset 1 μ Z) (affineDataset 1 μ Z')
  have hnb_aff : ∀ (Z Z' : Fin n → Vec d), Neighboring Z Z' → Neighboring (affineDataset 1 μ Z) (affineDataset 1 μ Z') := by
    rintro Z Z' ⟨i, hi⟩; exact ⟨i, fun j hj => by simp [affineDataset, hi j hj]⟩
  let w : (Fin n → Vec d) → R → ℝ := fun Z r => passWeight L (pS Z r)
  let B0 : (Fin n → Vec d) → R → ℝ := fun Z r => Real.sqrt (α ^ 2 + (VS Z r).trace + euclidNormSq (bS Z r))
  let F0 : (Fin n → Vec d) → R → Vec d := fun Z r a => w Z r * (bS Z r a / B0 Z r)
  have hw_nn : ∀ Z r, 0 ≤ w Z r := fun Z r => passWeight_nonneg L _
  have hw_le1 : ∀ Z r, w Z r ≤ 1 := fun Z r => passWeight_le_one hL_pos (hp_range _ r).2
  have hVS_psd : ∀ Z r, (VS Z r).PosSemidef := fun Z r => hV_psd _ r
  have hden0_pos : ∀ Z r, 0 < α ^ 2 + (VS Z r).trace + euclidNormSq (bS Z r) := fun Z r => by
    linarith [hα2, psd_trace_nonneg (hVS_psd Z r), euclidNormSq_nonneg (bS Z r)]
  have hB0_pos : ∀ Z r, 0 < B0 Z r := fun Z r => Real.sqrt_pos.mpr (hden0_pos Z r)
  have hB0_sq : ∀ Z r, (B0 Z r) ^ 2 = α ^ 2 + (VS Z r).trace + euclidNormSq (bS Z r) := fun Z r =>
    Real.sq_sqrt (hden0_pos Z r).le
  have hF0_norm : ∀ Z r, euclidNorm (F0 Z r) ≤ 1 := fun Z r => by
    have hsq : euclidNormSq (F0 Z r) ≤ 1 := by
      unfold euclidNormSq
      have hrew : ∑ a : Fin d, (F0 Z r a) ^ 2 = (w Z r) ^ 2 * (euclidNormSq (bS Z r) / (B0 Z r) ^ 2) := by
        simp only [F0, mul_pow, div_pow, ← Finset.mul_sum, ← Finset.sum_div]; rfl
      rw [hrew, hB0_sq Z r]
      have h1 : (w Z r) ^ 2 ≤ 1 := by nlinarith [hw_nn Z r, hw_le1 Z r]
      have h2 : euclidNormSq (bS Z r) / (α ^ 2 + (VS Z r).trace + euclidNormSq (bS Z r)) ≤ 1 := by
        rw [div_le_one (hden0_pos Z r)]; linarith [hα2, psd_trace_nonneg (hVS_psd Z r)]
      nlinarith [sq_nonneg (w Z r), div_nonneg (euclidNormSq_nonneg (bS Z r)) (hden0_pos Z r).le]
    have h1 : (euclidNorm (F0 Z r)) ^ 2 ≤ 1 ^ 2 := by rw [euclidNorm_sq, one_pow]; exact hsq
    nlinarith [euclidNorm_nonneg (F0 Z r)]
  have hF0_coord_bdd : ∀ Z r a, |F0 Z r a| ≤ 1 := fun Z r a => by
    have h1 : (F0 Z r a) ^ 2 ≤ euclidNormSq (F0 Z r) := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
    have h2 : euclidNormSq (F0 Z r) ≤ 1 := by rw [← euclidNorm_sq]; nlinarith [hF0_norm Z r, euclidNorm_nonneg (F0 Z r)]
    have h3 : |F0 Z r a| ^ 2 ≤ 1 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (F0 Z r a)]
  have hm_pair : Measurable (fun q : (Fin n → Vec d) × R => (affineDataset 1 μ q.1, q.2)) :=
    (hm_aff.comp measurable_fst).prodMk measurable_snd
  have hw_meas : Measurable (fun q : (Fin n → Vec d) × R => w q.1 q.2) :=
    (measurable_passWeight L).comp (hp_meas.comp hm_pair)
  have hbS_meas : ∀ a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => bS q.1 q.2 a) := fun a =>
    ((hb_meas a).comp hm_pair).sub measurable_const
  have hVS_meas : ∀ j a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => VS q.1 q.2 j a) := fun j a =>
    (hV_meas j a).comp hm_pair
  have htr_meas : Measurable (fun q : (Fin n → Vec d) × R => (VS q.1 q.2).trace) :=
    Finset.measurable_sum Finset.univ fun i _ => hVS_meas i i
  have hB0_meas : Measurable (fun q : (Fin n → Vec d) × R => B0 q.1 q.2) :=
    Real.continuous_sqrt.measurable.comp
      ((measurable_const.add htr_meas).add (Finset.measurable_sum Finset.univ fun i _ => (hbS_meas i).pow_const 2))
  have hF0_meas : ∀ a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => F0 q.1 q.2 a) := fun a =>
    hw_meas.mul ((hbS_meas a).div hB0_meas)
  -- Rewrite each coordinate via independent-copy replacement!
  have hcoord_rep : ∀ a : Fin d,
      (∫ Z, (∫ r, Fμ (affineDataset 1 μ Z) r a ∂ρ_R) * (∑ i : Fin n, Z i a) ∂μ0) =
      ∑ i : Fin n, ∫ p : (Fin n → Vec d) × Vec d,
        p.1 i a * (∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R)
        ∂(μ0.prod (stdGaussian d)) := by
    intro a
    let ga : (Fin n → Vec d) → ℝ := fun Z => ∫ r, F0 Z r a ∂ρ_R
    have hga_meas : Measurable ga := measurable_integral_prod_right (hF0_meas a)
    have hga_bdd : ∀ Z, |ga Z| ≤ 1 := fun Z => by
      calc |ga Z| ≤ ∫ r, |F0 Z r a| ∂ρ_R := abs_integral_le_integral_abs
        _ ≤ ∫ _r, (1 : ℝ) ∂ρ_R := integral_mono (Integrable.of_bound
            ((hF0_meas a).comp (Measurable.prodMk (measurable_const (a := Z)) measurable_id)).aestronglyMeasurable 1
            (ae_of_all _ fun r => by simp only [Function.comp_apply, id_eq, Real.norm_eq_abs]; exact hF0_coord_bdd Z r a)).abs
            (integrable_const 1) (fun r => hF0_coord_bdd Z r a)
        _ = 1 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have hsum_eq : (∫ Z, ga Z * (∑ i : Fin n, Z i a) ∂μ0) = ∑ i : Fin n, ∫ Z, Z i a * ga Z ∂μ0 := by
      have hrew : (fun Z : Fin n → Vec d => ga Z * (∑ i : Fin n, Z i a)) = fun Z => ∑ i : Fin n, Z i a * ga Z := by
        ext Z; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hrew]
      refine integral_finset_sum' Finset.univ fun i _ => ?_
      have hmp_i : MeasurePreserving (fun Z : Fin n → Vec d => Z i) μ0 (stdGaussian d) := by
        dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]
        exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussian d) i
      have hφi : Integrable (fun Z : Fin n → Vec d => Z i a) μ0 :=
        hmp_i.integrable_comp_of_integrable (stdGaussian_integrable_coord a)
      refine hφi.norm.mono' (hφi.aestronglyMeasurable.mul hga_meas.aestronglyMeasurable) (ae_of_all _ fun Z => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |Z i a| * |ga Z| ≤ |Z i a| * 1 := mul_le_mul_of_nonneg_left (hga_bdd Z) (abs_nonneg _)
        _ = ‖Z i a‖ := by rw [mul_one, Real.norm_eq_abs]
    change (∫ Z, ga Z * (∑ i : Fin n, Z i a) ∂μ0) = _
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_mul_eq_integral_replace_sub i (stdGaussian_integrable_coord a) (stdGaussian_mean_zero a) hga_meas hga_bdd]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only [ga]; congr 1
    have hint_F : ∀ Z : Fin n → Vec d, Integrable (fun r => F0 Z r a) ρ_R := fun Z =>
      Integrable.of_bound ((hF0_meas a).comp (Measurable.prodMk (measurable_const (a := Z)) measurable_id)).aestronglyMeasurable 1
        (ae_of_all _ fun r => by simp only [Function.comp_apply, id_eq, Real.norm_eq_abs]; exact hF0_coord_bdd Z r a)
    exact (integral_sub (hint_F p.1) (hint_F (Function.update p.1 i p.2))).symm
  simp_rw [hcoord_rep]
  rw [Finset.sum_comm]
  -- Bound each sample i by 64 η_b + 2 √d * bad_prob (exact same argument as Step 4!)
  have hper_i : ∀ i : Fin n,
      (∑ a : Fin d, ∫ p : (Fin n → Vec d) × Vec d,
        p.1 i a * (∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R)
        ∂(μ0.prod (stdGaussian d))) ≤ 64 * η_b + 2 * Real.sqrt (d : ℝ) * bad_prob := by
    intro i
    have hmp_i : MeasurePreserving (fun p : (Fin n → Vec d) × Vec d => p.1 i)
        (μ0.prod (stdGaussian d)) (stdGaussian d) := by
      have h1 : MeasurePreserving (fun Z : Fin n → Vec d => Z i) μ0 (stdGaussian d) := by
        dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]
        exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussian d) i
      exact h1.comp MeasureTheory.measurePreserving_fst
    have hint_term : ∀ a : Fin d, Integrable (fun p : (Fin n → Vec d) × Vec d =>
        p.1 i a * (∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R)) (μ0.prod (stdGaussian d)) := by
      intro a
      have hφ_int : Integrable (fun p : (Fin n → Vec d) × Vec d => p.1 i a) (μ0.prod (stdGaussian d)) :=
        hmp_i.integrable_comp_of_integrable (stdGaussian_integrable_coord a)
      have hm_diff := measurable_comp_fst_upd i (hF0_meas a)
      refine (hφ_int.norm.const_mul 2).mono'
        (hφ_int.aestronglyMeasurable.mul (measurable_integral_prod_right hm_diff).aestronglyMeasurable)
        (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm 2]
      have hbdd : |∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R| ≤ 2 := by
        calc |∫ r, _ ∂ρ_R| ≤ ∫ r, |_| ∂ρ_R := abs_integral_le_integral_abs
          _ ≤ ∫ _r, (2 : ℝ) ∂ρ_R := integral_mono (Integrable.of_bound
              (hm_diff.comp (Measurable.prodMk (measurable_const (a := p)) measurable_id)).aestronglyMeasurable 2
              (ae_of_all _ fun r => by
                change ‖F0 p.1 r a - F0 (Function.update p.1 i p.2) r a‖ ≤ 2
                rw [Real.norm_eq_abs]
                have htri := abs_sub_le (F0 p.1 r a) 0 (F0 (Function.update p.1 i p.2) r a)
                simp only [sub_zero, zero_sub, abs_neg] at htri
                linarith [hF0_coord_bdd p.1 r a, hF0_coord_bdd (Function.update p.1 i p.2) r a])).abs
              (integrable_const 2) (fun r => by
                change |F0 p.1 r a - F0 (Function.update p.1 i p.2) r a| ≤ 2
                have htri := abs_sub_le (F0 p.1 r a) 0 (F0 (Function.update p.1 i p.2) r a)
                simp only [sub_zero, zero_sub, abs_neg] at htri
                linarith [hF0_coord_bdd p.1 r a, hF0_coord_bdd (Function.update p.1 i p.2) r a])
          _ = 2 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      exact mul_le_mul_of_nonneg_left hbdd (abs_nonneg _)
    rw [← integral_finset_sum' Finset.univ fun a _ => hint_term a]
    have hdot_eq : ∀ p : (Fin n → Vec d) × Vec d,
        (∑ a : Fin d, p.1 i a * (∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R)) =
        ∫ r, dot (p.1 i) (F0 p.1 r - F0 (Function.update p.1 i p.2) r) ∂ρ_R := by
      intro p
      have hint_r : ∀ a : Fin d, Integrable (fun r => p.1 i a * (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a)) ρ_R := fun a =>
        (Integrable.of_bound (measurable_fix_fst_sub p.1 (Function.update p.1 i p.2) (hF0_meas a)).aestronglyMeasurable 2
          (ae_of_all _ fun r => by
            change ‖F0 p.1 r a - F0 (Function.update p.1 i p.2) r a‖ ≤ 2
            rw [Real.norm_eq_abs]
            have htri := abs_sub_le (F0 p.1 r a) 0 (F0 (Function.update p.1 i p.2) r a)
            simp only [sub_zero, zero_sub, abs_neg] at htri
            linarith [hF0_coord_bdd p.1 r a, hF0_coord_bdd (Function.update p.1 i p.2) r a])).const_mul _
      have h1 : (∑ a : Fin d, p.1 i a * ∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R) =
          ∫ r, ∑ a : Fin d, p.1 i a * (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R := by
        rw [integral_finset_sum' Finset.univ fun a _ => hint_r a]
        exact Finset.sum_congr rfl fun a _ => (integral_const_mul _ _).symm
      rw [h1]; rfl
    have hpt_r : ∀ (p : (Fin n → Vec d) × Vec d) (r : R),
        dot (p.1 i) (F0 p.1 r - F0 (Function.update p.1 i p.2) r) ≤
        32 * η_b * (Real.sqrt (dot (p.1 i) ((VS (Function.update p.1 i p.2) r).mulVec (p.1 i))) / B0 (Function.update p.1 i p.2) r +
          |dot (p.1 i) (bS (Function.update p.1 i p.2) r)| / B0 (Function.update p.1 i p.2) r) +
        (GS p.1 (Function.update p.1 i p.2))ᶜ.indicator (fun _ => 2 * euclidNorm (p.1 i)) r := by
      intro p r
      set Z' := Function.update p.1 i p.2
      have hnb : Neighboring p.1 Z' := ⟨i, fun j hj => (Function.update_of_ne hj p.2 p.1).symm⟩
      by_cases hr : r ∈ GS p.1 Z'
      · rw [Set.indicator_of_notMem (by simp [hr]), add_zero]
        by_cases hmax : 0 < max (w p.1 r) (w Z' r)
        · obtain ⟨hw_lip, hV_sens, hb_sens0⟩ := hG_sens _ _ r (hnb_aff p.1 Z' hnb) hr hmax
          have hb_sens : ∀ v : Vec d, |dot v (bS p.1 r - bS Z' r)| ≤ η_b * Real.sqrt (dot v ((VS Z' r).mulVec v)) := by
            intro v
            have hsub : bS p.1 r - bS Z' r = b_fn (affineDataset 1 μ p.1) r - b_fn (affineDataset 1 μ Z') r := by
              ext k; dsimp only [bS]; simp
            rw [hsub]; exact hb_sens0 v
          have htr_diff : |(VS p.1 r).trace - (VS Z' r).trace| ≤ η_V * (VS Z' r).trace := by
            have h1 : (VS p.1 r).trace - (VS Z' r).trace =
                ∑ k : Fin d, dot (stdBasis k) ((VS p.1 r - VS Z' r).mulVec (stdBasis k)) := by
              simp [Matrix.trace, dot, stdBasis, Matrix.mulVec, dotProduct]
            have h2 : (VS Z' r).trace = ∑ k : Fin d, dot (stdBasis k) ((VS Z' r).mulVec (stdBasis k)) := by
              simp [Matrix.trace, dot, stdBasis, Matrix.mulVec, dotProduct]
            rw [h1, h2, Finset.mul_sum]
            exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => hV_sens (stdBasis k))
          have hsqrt_tr : |Real.sqrt (VS p.1 r).trace - Real.sqrt (VS Z' r).trace| ≤ η_V * Real.sqrt (VS Z' r).trace := by
            have hnn := psd_trace_nonneg (hVS_psd p.1 r)
            have hnn' := psd_trace_nonneg (hVS_psd Z' r)
            by_cases h0 : (VS Z' r).trace = 0
            · have h1 : (VS p.1 r).trace = 0 := by rw [h0, mul_zero, sub_zero, abs_le] at htr_diff; linarith
              simp [h0, h1]
            · have hpos' : 0 < (VS Z' r).trace := lt_of_le_of_ne hnn' (Ne.symm h0)
              have hprod : |Real.sqrt (VS p.1 r).trace - Real.sqrt (VS Z' r).trace| *
                  (Real.sqrt (VS p.1 r).trace + Real.sqrt (VS Z' r).trace) = |(VS p.1 r).trace - (VS Z' r).trace| := by
                rw [← abs_of_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hpos')), ← abs_mul]
                congr 1; nlinarith [Real.sq_sqrt hnn, Real.sq_sqrt hnn']
              have h1 : |Real.sqrt (VS p.1 r).trace - Real.sqrt (VS Z' r).trace| * Real.sqrt (VS Z' r).trace ≤
                  η_V * Real.sqrt (VS Z' r).trace * Real.sqrt (VS Z' r).trace := by
                calc |Real.sqrt (VS p.1 r).trace - Real.sqrt (VS Z' r).trace| * Real.sqrt (VS Z' r).trace
                    ≤ |Real.sqrt (VS p.1 r).trace - Real.sqrt (VS Z' r).trace| *
                      (Real.sqrt (VS p.1 r).trace + Real.sqrt (VS Z' r).trace) :=
                      mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (VS p.1 r).trace]) (abs_nonneg _)
                  _ = |(VS p.1 r).trace - (VS Z' r).trace| := hprod
                  _ ≤ η_V * (VS Z' r).trace := htr_diff
                  _ = η_V * Real.sqrt (VS Z' r).trace * Real.sqrt (VS Z' r).trace := by
                      rw [mul_assoc, Real.mul_self_sqrt hnn']
              exact le_of_mul_le_mul_right h1 (Real.sqrt_pos.mpr hpos')
          have hb_norm : euclidNorm (bS p.1 r - bS Z' r) ≤ η_b * Real.sqrt (VS Z' r).trace := by
            have hsq : euclidNormSq (bS p.1 r - bS Z' r) ≤ η_b ^ 2 * (VS Z' r).trace := by
              unfold euclidNormSq
              have htr_sum : (VS Z' r).trace = ∑ k : Fin d, dot (stdBasis k) ((VS Z' r).mulVec (stdBasis k)) := by
                simp [Matrix.trace, dot, stdBasis, Matrix.mulVec, dotProduct]
              rw [htr_sum, Finset.mul_sum]
              refine Finset.sum_le_sum fun k _ => ?_
              have hk := hb_sens (stdBasis k)
              have hdk : dot (stdBasis k) (bS p.1 r - bS Z' r) = bS p.1 r k - bS Z' r k := by simp [dot, stdBasis]
              rw [hdk] at hk
              have hnn_k := psd_quadForm_nonneg (hVS_psd Z' r) (stdBasis k)
              have hsq_k : (bS p.1 r k - bS Z' r k) ^ 2 ≤ (η_b * Real.sqrt (dot (stdBasis k) ((VS Z' r).mulVec (stdBasis k)))) ^ 2 := by
                rw [← sq_abs]
                nlinarith [abs_nonneg (bS p.1 r k - bS Z' r k),
                  mul_nonneg hη_b_nn (Real.sqrt_nonneg (dot (stdBasis k) ((VS Z' r).mulVec (stdBasis k))))]
              rwa [mul_pow, Real.sq_sqrt hnn_k] at hsq_k
            have h1 : (euclidNorm (bS p.1 r - bS Z' r)) ^ 2 ≤ (η_b * Real.sqrt (VS Z' r).trace) ^ 2 := by
              rw [euclidNorm_sq, mul_pow, Real.sq_sqrt (psd_trace_nonneg (hVS_psd Z' r))]; exact hsq
            nlinarith [euclidNorm_nonneg (bS p.1 r - bS Z' r), mul_nonneg hη_b_nn (Real.sqrt_nonneg (VS Z' r).trace)]
          have hB_diff : |B0 p.1 r - B0 Z' r| ≤ (η_V + η_b) * B0 Z' r := by
            have hBsq_diff : |(B0 p.1 r) ^ 2 - (B0 Z' r) ^ 2| ≤
                (|Real.sqrt (VS p.1 r).trace - Real.sqrt (VS Z' r).trace| + euclidNorm (bS p.1 r - bS Z' r)) *
                (B0 p.1 r + B0 Z' r) := by
              have htr_le : Real.sqrt (VS p.1 r).trace + Real.sqrt (VS Z' r).trace ≤ B0 p.1 r + B0 Z' r := by
                have h1 : Real.sqrt (VS p.1 r).trace ≤ B0 p.1 r :=
                  Real.sqrt_le_sqrt (by linarith [hα2, euclidNormSq_nonneg (bS p.1 r)])
                have h2 : Real.sqrt (VS Z' r).trace ≤ B0 Z' r :=
                  Real.sqrt_le_sqrt (by linarith [hα2, euclidNormSq_nonneg (bS Z' r)])
                linarith
              have hb_le : euclidNorm (bS p.1 r) + euclidNorm (bS Z' r) ≤ B0 p.1 r + B0 Z' r := by
                have h1 : euclidNorm (bS p.1 r) ≤ B0 p.1 r :=
                  Real.sqrt_le_sqrt (by linarith [hα2, psd_trace_nonneg (hVS_psd p.1 r)])
                have h2 : euclidNorm (bS Z' r) ≤ B0 Z' r :=
                  Real.sqrt_le_sqrt (by linarith [hα2, psd_trace_nonneg (hVS_psd Z' r)])
                linarith
              have hbn_diff : |euclidNorm (bS p.1 r) - euclidNorm (bS Z' r)| ≤ euclidNorm (bS p.1 r - bS Z' r) := by
                rw [abs_le]; constructor
                · have h1 := euclidNorm_add_le (bS p.1 r) (bS Z' r - bS p.1 r)
                  have heq : bS p.1 r + (bS Z' r - bS p.1 r) = bS Z' r := by ext k; simp
                  have hneg : euclidNorm (bS Z' r - bS p.1 r) = euclidNorm (bS p.1 r - bS Z' r) := by
                    unfold euclidNorm euclidNormSq; congr 1; exact Finset.sum_congr rfl fun k _ => by simp; ring
                  rw [heq, hneg] at h1; linarith
                · have h1 := euclidNorm_add_le (bS Z' r) (bS p.1 r - bS Z' r)
                  have heq : bS Z' r + (bS p.1 r - bS Z' r) = bS p.1 r := by ext k; simp
                  rw [heq] at h1; linarith
              rw [hB0_sq p.1 r, hB0_sq Z' r]
              have hexp : (α ^ 2 + (VS p.1 r).trace + euclidNormSq (bS p.1 r)) -
                  (α ^ 2 + (VS Z' r).trace + euclidNormSq (bS Z' r)) =
                  ((VS p.1 r).trace - (VS Z' r).trace) + (euclidNormSq (bS p.1 r) - euclidNormSq (bS Z' r)) := by ring
              rw [hexp]
              have h1 : |(VS p.1 r).trace - (VS Z' r).trace| =
                  |Real.sqrt (VS p.1 r).trace - Real.sqrt (VS Z' r).trace| *
                  (Real.sqrt (VS p.1 r).trace + Real.sqrt (VS Z' r).trace) := by
                rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ← abs_mul]
                congr 1; nlinarith [Real.sq_sqrt (psd_trace_nonneg (hVS_psd p.1 r)), Real.sq_sqrt (psd_trace_nonneg (hVS_psd Z' r))]
              have h2 : |euclidNormSq (bS p.1 r) - euclidNormSq (bS Z' r)| =
                  |euclidNorm (bS p.1 r) - euclidNorm (bS Z' r)| * (euclidNorm (bS p.1 r) + euclidNorm (bS Z' r)) := by
                rw [← abs_of_nonneg (add_nonneg (euclidNorm_nonneg _) (euclidNorm_nonneg _)), ← abs_mul]
                congr 1; nlinarith [euclidNorm_sq (bS p.1 r), euclidNorm_sq (bS Z' r)]
              have htri := abs_add_le ((VS p.1 r).trace - (VS Z' r).trace) (euclidNormSq (bS p.1 r) - euclidNormSq (bS Z' r))
              calc |((VS p.1 r).trace - (VS Z' r).trace) + (euclidNormSq (bS p.1 r) - euclidNormSq (bS Z' r))|
                  ≤ |Real.sqrt (VS p.1 r).trace - Real.sqrt (VS Z' r).trace| * (B0 p.1 r + B0 Z' r) +
                    euclidNorm (bS p.1 r - bS Z' r) * (B0 p.1 r + B0 Z' r) := by
                    have ha := mul_le_mul_of_nonneg_left htr_le (abs_nonneg (Real.sqrt (VS p.1 r).trace - Real.sqrt (VS Z' r).trace))
                    have hb := mul_le_mul hbn_diff hb_le (add_nonneg (euclidNorm_nonneg _) (euclidNorm_nonneg _)) (euclidNorm_nonneg _)
                    linarith
                _ = _ := by ring
            have hprod : |(B0 p.1 r) ^ 2 - (B0 Z' r) ^ 2| = |B0 p.1 r - B0 Z' r| * (B0 p.1 r + B0 Z' r) := by
              rw [← abs_of_pos (add_pos (hB0_pos p.1 r) (hB0_pos Z' r)), ← abs_mul]; congr 1; ring
            rw [hprod] at hBsq_diff
            have hle := le_of_mul_le_mul_right hBsq_diff (add_pos (hB0_pos p.1 r) (hB0_pos Z' r))
            have htr'_le_B' : Real.sqrt (VS Z' r).trace ≤ B0 Z' r :=
              Real.sqrt_le_sqrt (by linarith [hα2, euclidNormSq_nonneg (bS Z' r)])
            nlinarith [hsqrt_tr, hb_norm, htr'_le_B']
          have hB_ge_half : (1 / 2 : ℝ) * B0 Z' r ≤ B0 p.1 r := by
            have h1 := (abs_le.mp hB_diff).1; nlinarith [hB0_pos Z' r]
          have hexp : dot (p.1 i) (F0 p.1 r - F0 Z' r) =
              (w p.1 r / B0 p.1 r) * dot (p.1 i) (bS p.1 r - bS Z' r) +
              (w p.1 r * (B0 Z' r - B0 p.1 r) / (B0 p.1 r * B0 Z' r) + (w p.1 r - w Z' r) / B0 Z' r) *
              dot (p.1 i) (bS Z' r) := by
            simp only [dot, Pi.sub_apply, F0, Finset.mul_sum]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hBne : B0 p.1 r ≠ 0 := (hB0_pos p.1 r).ne'
            have hB'ne : B0 Z' r ≠ 0 := (hB0_pos Z' r).ne'
            field_simp; ring
          rw [hexp]
          have ht1 : |(w p.1 r / B0 p.1 r) * dot (p.1 i) (bS p.1 r - bS Z' r)| ≤
              2 * η_b * (Real.sqrt (dot (p.1 i) ((VS Z' r).mulVec (p.1 i))) / B0 Z' r) := by
            rw [abs_mul, abs_of_nonneg (div_nonneg (hw_nn p.1 r) (hB0_pos p.1 r).le)]
            have hinv : w p.1 r / B0 p.1 r ≤ 2 / B0 Z' r := by
              rw [div_le_div_iff₀ (hB0_pos p.1 r) (hB0_pos Z' r)]
              nlinarith [hw_le1 p.1 r, hB_ge_half, hB0_pos Z' r]
            calc w p.1 r / B0 p.1 r * |dot (p.1 i) (bS p.1 r - bS Z' r)|
                ≤ (2 / B0 Z' r) * (η_b * Real.sqrt (dot (p.1 i) ((VS Z' r).mulVec (p.1 i)))) :=
                  mul_le_mul hinv (hb_sens (p.1 i)) (abs_nonneg _) (by positivity)
              _ = 2 * η_b * (Real.sqrt (dot (p.1 i) ((VS Z' r).mulVec (p.1 i))) / B0 Z' r) := by ring
          have ht2 : |(w p.1 r * (B0 Z' r - B0 p.1 r) / (B0 p.1 r * B0 Z' r) + (w p.1 r - w Z' r) / B0 Z' r) *
              dot (p.1 i) (bS Z' r)| ≤ 32 * η_b * (|dot (p.1 i) (bS Z' r)| / B0 Z' r) := by
            rw [abs_mul]
            have hcoef : |w p.1 r * (B0 Z' r - B0 p.1 r) / (B0 p.1 r * B0 Z' r) + (w p.1 r - w Z' r) / B0 Z' r| ≤
                32 * η_b / B0 Z' r := by
              have hc1 : |w p.1 r * (B0 Z' r - B0 p.1 r) / (B0 p.1 r * B0 Z' r)| ≤ (2 * (η_V + η_b)) / B0 Z' r := by
                rw [abs_div, abs_mul, abs_of_nonneg (hw_nn p.1 r), abs_sub_comm,
                    abs_of_pos (mul_pos (hB0_pos p.1 r) (hB0_pos Z' r)),
                    div_le_div_iff₀ (mul_pos (hB0_pos p.1 r) (hB0_pos Z' r)) (hB0_pos Z' r)]
                have h1 : w p.1 r * |B0 p.1 r - B0 Z' r| ≤ (η_V + η_b) * B0 Z' r := by
                  calc w p.1 r * |B0 p.1 r - B0 Z' r| ≤ 1 * ((η_V + η_b) * B0 Z' r) :=
                        mul_le_mul (hw_le1 p.1 r) hB_diff (abs_nonneg _) zero_le_one
                    _ = (η_V + η_b) * B0 Z' r := one_mul _
                calc w p.1 r * |B0 p.1 r - B0 Z' r| * B0 Z' r
                    ≤ ((η_V + η_b) * B0 Z' r) * B0 Z' r := mul_le_mul_of_nonneg_right h1 (hB0_pos Z' r).le
                  _ = 2 * (η_V + η_b) * ((1 / 2 : ℝ) * B0 Z' r * B0 Z' r) := by ring
                  _ ≤ 2 * (η_V + η_b) * (B0 p.1 r * B0 Z' r) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB_ge_half (hB0_pos Z' r).le)
                        (mul_nonneg (by norm_num) (add_nonneg hη_V_nn hη_b_nn))
              have hc2 : |(w p.1 r - w Z' r) / B0 Z' r| ≤ (10 * η_b) / B0 Z' r := by
                rw [abs_div, abs_of_pos (hB0_pos Z' r)]
                exact div_le_div_of_nonneg_right (by linarith) (hB0_pos Z' r).le
              have htri := abs_add_le (w p.1 r * (B0 Z' r - B0 p.1 r) / (B0 p.1 r * B0 Z' r)) ((w p.1 r - w Z' r) / B0 Z' r)
              have h3 : (2 * (η_V + η_b)) / B0 Z' r + (10 * η_b) / B0 Z' r ≤ (32 * η_b) / B0 Z' r := by
                rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (hB0_pos Z' r).le
              linarith
            calc |_| * |dot (p.1 i) (bS Z' r)| ≤ (32 * η_b / B0 Z' r) * |dot (p.1 i) (bS Z' r)| :=
                  mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
              _ = 32 * η_b * (|dot (p.1 i) (bS Z' r)| / B0 Z' r) := by ring
          have h1 := le_trans (le_abs_self _) ht1
          have h2 := le_trans (le_abs_self _) ht2
          have hsq_nn : 0 ≤ Real.sqrt (dot (p.1 i) ((VS Z' r).mulVec (p.1 i))) / B0 Z' r :=
            div_nonneg (Real.sqrt_nonneg _) (hB0_pos Z' r).le
          nlinarith
        · push Not at hmax
          have hw0 : w p.1 r = 0 := le_antisymm (le_trans (le_max_left _ _) hmax) (hw_nn p.1 r)
          have hw'0 : w Z' r = 0 := le_antisymm (le_trans (le_max_right _ _) hmax) (hw_nn Z' r)
          have hdiff0 : F0 p.1 r - F0 Z' r = 0 := by ext a; simp [F0, hw0, hw'0]
          rw [hdiff0]; simp only [dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
          exact mul_nonneg (by positivity) (add_nonneg (div_nonneg (Real.sqrt_nonneg _) (hB0_pos Z' r).le)
            (div_nonneg (abs_nonneg _) (hB0_pos Z' r).le))
      · rw [Set.indicator_of_mem (by simp [hr])]
        have hcs := cauchy_schwarz_dot (p.1 i) (F0 p.1 r - F0 Z' r)
        have hnorm_diff : euclidNorm (F0 p.1 r - F0 Z' r) ≤ 2 := by
          have h1 := euclidNorm_add_le (F0 p.1 r) (-F0 Z' r)
          have hneg : euclidNorm (-F0 Z' r) = euclidNorm (F0 Z' r) := by unfold euclidNorm euclidNormSq; simp
          rw [sub_eq_add_neg]; linarith [hF0_norm p.1 r, hF0_norm Z' r]
        have h1 : dot (p.1 i) (F0 p.1 r - F0 Z' r) ≤ 2 * euclidNorm (p.1 i) := by
          calc dot (p.1 i) (F0 p.1 r - F0 Z' r) ≤ |dot (p.1 i) (F0 p.1 r - F0 Z' r)| := le_abs_self _
            _ ≤ euclidNorm (p.1 i) * euclidNorm (F0 p.1 r - F0 Z' r) := hcs
            _ ≤ euclidNorm (p.1 i) * 2 := mul_le_mul_of_nonneg_left hnorm_diff (euclidNorm_nonneg _)
            _ = 2 * euclidNorm (p.1 i) := mul_comm _ _
        have hnn : 0 ≤ 32 * η_b * (Real.sqrt (dot (p.1 i) ((VS Z' r).mulVec (p.1 i))) / B0 Z' r +
            |dot (p.1 i) (bS Z' r)| / B0 Z' r) :=
          mul_nonneg (by positivity) (add_nonneg (div_nonneg (Real.sqrt_nonneg _) (hB0_pos Z' r).le)
            (div_nonneg (abs_nonneg _) (hB0_pos Z' r).le))
        linarith
    -- Integrate hpt_r over r and p using swap!
    have hnorm_int_p : Integrable (fun p : (Fin n → Vec d) × Vec d => euclidNorm (p.1 i)) (μ0.prod (stdGaussian d)) :=
      hmp_i.integrable_comp_of_integrable (stdGaussian_integrable_euclidNorm d)
    have hnorm_le_p : (∫ p : (Fin n → Vec d) × Vec d, euclidNorm (p.1 i) ∂(μ0.prod (stdGaussian d))) ≤ Real.sqrt (d : ℝ) := by
      have h1 : (∫ x : Vec d, euclidNorm x ∂(stdGaussian d)) =
          ∫ p : (Fin n → Vec d) × Vec d, euclidNorm (p.1 i) ∂(μ0.prod (stdGaussian d)) := by
        conv_lhs => rw [← hmp_i.map_eq]
        exact integral_map hmp_i.measurable.aemeasurable
          (by rw [hmp_i.map_eq]; exact (stdGaussian_integrable_euclidNorm d).aestronglyMeasurable)
      rw [← h1]; exact stdGaussian_euclidNorm_integral_le d
    have hmp_sw := measurePreserving_swap_coord (n := n) (d := d) i
    have hpt_dom : ∀ (Z : Fin n → Vec d) (r : R) (x : Vec d),
        Real.sqrt (dot x ((VS Z r).mulVec x)) / B0 Z r + |dot x (bS Z r)| / B0 Z r ≤ 2 * euclidNorm x := by
      intro Z r x
      have h1 : Real.sqrt (dot x ((VS Z r).mulVec x)) ≤ B0 Z r * euclidNorm x := by
        have hq := psd_quad_le_trace_mul_normSq (hVS_psd Z r) x
        have htr_le : (VS Z r).trace ≤ (B0 Z r) ^ 2 := by
          rw [hB0_sq Z r]; linarith [hα2, euclidNormSq_nonneg (bS Z r)]
        have hsq : dot x ((VS Z r).mulVec x) ≤ (B0 Z r * euclidNorm x) ^ 2 := by
          rw [mul_pow, euclidNorm_sq]; nlinarith [euclidNormSq_nonneg x]
        calc Real.sqrt (dot x ((VS Z r).mulVec x)) ≤ Real.sqrt ((B0 Z r * euclidNorm x) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = B0 Z r * euclidNorm x := Real.sqrt_sq (mul_nonneg (hB0_pos Z r).le (euclidNorm_nonneg x))
      have h2 : |dot x (bS Z r)| ≤ B0 Z r * euclidNorm x := by
        have hb_le : euclidNorm (bS Z r) ≤ B0 Z r :=
          Real.sqrt_le_sqrt (by linarith [hα2, psd_trace_nonneg (hVS_psd Z r)])
        calc |dot x (bS Z r)| ≤ euclidNorm x * euclidNorm (bS Z r) := cauchy_schwarz_dot _ _
          _ ≤ euclidNorm x * B0 Z r := mul_le_mul_of_nonneg_left hb_le (euclidNorm_nonneg _)
          _ = B0 Z r * euclidNorm x := mul_comm _ _
      linarith [(div_le_iff₀ (hB0_pos Z r)).mpr (by linarith : Real.sqrt (dot x ((VS Z r).mulVec x)) ≤ euclidNorm x * B0 Z r),
                (div_le_iff₀ (hB0_pos Z r)).mpr (by linarith : |dot x (bS Z r)| ≤ euclidNorm x * B0 Z r)]
    let ψ : (Fin n → Vec d) × Vec d → ℝ := fun p =>
      ∫ r, (Real.sqrt (dot p.2 ((VS p.1 r).mulVec p.2)) / B0 p.1 r + |dot p.2 (bS p.1 r)| / B0 p.1 r) ∂ρ_R
    have hψ_meas : Measurable ψ := by
      refine measurable_integral_prod_right (f := fun q : ((Fin n → Vec d) × Vec d) × R =>
        Real.sqrt (dot q.1.2 ((VS q.1.1 q.2).mulVec q.1.2)) / B0 q.1.1 q.2 +
          |dot q.1.2 (bS q.1.1 q.2)| / B0 q.1.1 q.2) ?_
      have hq1 : Measurable (fun q : ((Fin n → Vec d) × Vec d) × R => dot q.1.2 ((VS q.1.1 q.2).mulVec q.1.2)) := by
        simp only [dot, Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum Finset.univ fun j _ =>
          ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).mul
            (Finset.measurable_sum Finset.univ fun a _ =>
              ((hVS_meas j a).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
                ((measurable_pi_apply a).comp (measurable_snd.comp measurable_fst)))
      have hq2 := measurable_dot_snd_comp hbS_meas
      have hBm : Measurable (fun q : ((Fin n → Vec d) × Vec d) × R => B0 q.1.1 q.2) := by
        have hcomp : ∀ (f : (Fin n → Vec d) × R → ℝ), Measurable f →
            Measurable (fun q : ((Fin n → Vec d) × Vec d) × R => f (q.1.1, q.2)) :=
          fun f hf => hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
        exact hcomp (fun p => B0 p.1 p.2) hB0_meas
      exact ((Real.continuous_sqrt.measurable.comp hq1).div hBm).add (hq2.div hBm)
    have hψ_inner_int : ∀ (Z : Fin n → Vec d) (x : Vec d),
        Integrable (fun r => Real.sqrt (dot x ((VS Z r).mulVec x)) / B0 Z r + |dot x (bS Z r)| / B0 Z r) ρ_R := by
      intro Z x
      have hm : Measurable (fun r => Real.sqrt (dot x ((VS Z r).mulVec x)) / B0 Z r + |dot x (bS Z r)| / B0 Z r) := by
        have hq1 : Measurable (fun r => dot x ((VS Z r).mulVec x)) := by
          simp only [dot, Matrix.mulVec, dotProduct]
          exact Finset.measurable_sum Finset.univ fun j _ => measurable_const.mul
            (Finset.measurable_sum Finset.univ fun a _ =>
              ((hVS_meas j a).comp (Measurable.prodMk (measurable_const (a := Z)) measurable_id)).mul measurable_const)
        have hq2 := measurable_dot_const_comp Z x hbS_meas
        have hBm : Measurable (fun r => B0 Z r) := by
          have hcomp : ∀ (f : (Fin n → Vec d) × R → ℝ), Measurable f →
              Measurable (fun r => f (Z, r)) :=
            fun f hf => hf.comp (Measurable.prodMk measurable_const measurable_id)
          exact hcomp (fun p => B0 p.1 p.2) hB0_meas
        exact ((Real.continuous_sqrt.measurable.comp hq1).div hBm).add (hq2.div hBm)
      refine Integrable.of_bound hm.aestronglyMeasurable (2 * euclidNorm x) (ae_of_all _ fun r => ?_)
      rw [Real.norm_of_nonneg (add_nonneg (div_nonneg (Real.sqrt_nonneg _) (hB0_pos Z r).le)
        (div_nonneg (abs_nonneg _) (hB0_pos Z r).le))]
      exact hpt_dom Z r x
    have hψ_int : Integrable ψ (μ0.prod (stdGaussian d)) := by
      have hdom : Integrable (fun p : (Fin n → Vec d) × Vec d => 2 * euclidNorm p.2) (μ0.prod (stdGaussian d)) :=
        ((stdGaussian_integrable_euclidNorm d).const_mul 2).comp_snd μ0
      refine hdom.mono' hψ_meas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun r =>
        add_nonneg (div_nonneg (Real.sqrt_nonneg _) (hB0_pos p.1 r).le) (div_nonneg (abs_nonneg _) (hB0_pos p.1 r).le))]
      calc ψ p ≤ ∫ _r, (2 * euclidNorm p.2) ∂ρ_R :=
            integral_mono (hψ_inner_int p.1 p.2) (integrable_const _) (fun r => hpt_dom p.1 r p.2)
        _ = 2 * euclidNorm p.2 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have hψ_swap_le : (∫ p : (Fin n → Vec d) × Vec d,
        ∫ r, (Real.sqrt (dot (p.1 i) ((VS (Function.update p.1 i p.2) r).mulVec (p.1 i))) / B0 (Function.update p.1 i p.2) r +
          |dot (p.1 i) (bS (Function.update p.1 i p.2) r)| / B0 (Function.update p.1 i p.2) r) ∂ρ_R
        ∂(μ0.prod (stdGaussian d))) ≤ 2 := by
      have hsw_eq : (∫ p : (Fin n → Vec d) × Vec d,
          ∫ r, (Real.sqrt (dot (p.1 i) ((VS (Function.update p.1 i p.2) r).mulVec (p.1 i))) / B0 (Function.update p.1 i p.2) r +
            |dot (p.1 i) (bS (Function.update p.1 i p.2) r)| / B0 (Function.update p.1 i p.2) r) ∂ρ_R
          ∂(μ0.prod (stdGaussian d))) = ∫ p, ψ p ∂(μ0.prod (stdGaussian d)) := by
        conv_rhs => rw [← hmp_sw.map_eq]
        exact (integral_map hmp_sw.measurable.aemeasurable (by rw [hmp_sw.map_eq]; exact hψ_meas.aestronglyMeasurable)).symm
      rw [hsw_eq, integral_prod _ hψ_int]
      have hinner_Z : ∀ Z, (∫ x : Vec d, ψ (Z, x) ∂(stdGaussian d)) ≤ 2 := by
        intro Z
        have hint_xr : Integrable (fun xr : Vec d × R =>
            Real.sqrt (dot xr.1 ((VS Z xr.2).mulVec xr.1)) / B0 Z xr.2 + |dot xr.1 (bS Z xr.2)| / B0 Z xr.2)
            ((stdGaussian d).prod ρ_R) := by
          have hdom : Integrable (fun xr : Vec d × R => 2 * euclidNorm xr.1) ((stdGaussian d).prod ρ_R) :=
            ((stdGaussian_integrable_euclidNorm d).const_mul 2).comp_fst ρ_R
          have hm : Measurable (fun xr : Vec d × R =>
              Real.sqrt (dot xr.1 ((VS Z xr.2).mulVec xr.1)) / B0 Z xr.2 + |dot xr.1 (bS Z xr.2)| / B0 Z xr.2) := by
            have hq1 : Measurable (fun xr : Vec d × R => dot xr.1 ((VS Z xr.2).mulVec xr.1)) := by
              simp only [dot, Matrix.mulVec, dotProduct]
              exact Finset.measurable_sum Finset.univ fun j _ => ((measurable_pi_apply j).comp measurable_fst).mul
                (Finset.measurable_sum Finset.univ fun a _ =>
                  ((hVS_meas j a).comp (Measurable.prodMk (measurable_const (a := Z)) measurable_snd)).mul
                    ((measurable_pi_apply a).comp measurable_fst))
            have hq2 := measurable_dot_fst_comp Z hbS_meas
            have hBm : Measurable (fun xr : Vec d × R => B0 Z xr.2) := by
              have hcomp : ∀ (f : (Fin n → Vec d) × R → ℝ), Measurable f →
                  Measurable (fun xr : Vec d × R => f (Z, xr.2)) :=
                fun f hf => hf.comp (Measurable.prodMk measurable_const measurable_snd)
              exact hcomp (fun p => B0 p.1 p.2) hB0_meas
            exact ((Real.continuous_sqrt.measurable.comp hq1).div hBm).add (hq2.div hBm)
          refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun ⟨x, r⟩ => ?_)
          rw [Real.norm_of_nonneg (add_nonneg (div_nonneg (Real.sqrt_nonneg _) (hB0_pos Z r).le)
            (div_nonneg (abs_nonneg _) (hB0_pos Z r).le))]
          exact hpt_dom Z r x
        have hfub := integral_integral_swap (f := fun x r =>
          Real.sqrt (dot x ((VS Z r).mulVec x)) / B0 Z r + |dot x (bS Z r)| / B0 Z r) hint_xr
        change (∫ x : Vec d, ∫ r : R, _ ∂ρ_R ∂(stdGaussian d)) ≤ 2
        rw [hfub]
        have hper_r : ∀ r, (∫ x : Vec d, (Real.sqrt (dot x ((VS Z r).mulVec x)) / B0 Z r +
            |dot x (bS Z r)| / B0 Z r) ∂(stdGaussian d)) ≤ 2 := by
          intro r
          have hi1 : Integrable (fun x : Vec d => Real.sqrt (dot x ((VS Z r).mulVec x)) / B0 Z r) (stdGaussian d) := by
            refine (stdGaussian_integrable_euclidNorm d).mono' ?_ (ae_of_all _ fun x => ?_)
            · have hq1 : Measurable (fun x : Vec d => dot x ((VS Z r).mulVec x)) := by
                simp only [dot, Matrix.mulVec, dotProduct]
                exact Finset.measurable_sum Finset.univ fun j _ => (measurable_pi_apply j).mul
                  (Finset.measurable_sum Finset.univ fun a _ => measurable_const.mul (measurable_pi_apply a))
              exact ((Real.continuous_sqrt.measurable.comp hq1).div_const _).aestronglyMeasurable
            · rw [Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (hB0_pos Z r).le)]
              have hq := psd_quad_le_trace_mul_normSq (hVS_psd Z r) x
              have htr_le : (VS Z r).trace ≤ (B0 Z r) ^ 2 := by rw [hB0_sq Z r]; linarith [hα2, euclidNormSq_nonneg (bS Z r)]
              have hsq : dot x ((VS Z r).mulVec x) ≤ (B0 Z r * euclidNorm x) ^ 2 := by
                rw [mul_pow, euclidNorm_sq]; nlinarith [euclidNormSq_nonneg x]
              have h1 : Real.sqrt (dot x ((VS Z r).mulVec x)) ≤ B0 Z r * euclidNorm x := by
                calc Real.sqrt (dot x ((VS Z r).mulVec x)) ≤ Real.sqrt ((B0 Z r * euclidNorm x) ^ 2) := Real.sqrt_le_sqrt hsq
                  _ = B0 Z r * euclidNorm x := Real.sqrt_sq (mul_nonneg (hB0_pos Z r).le (euclidNorm_nonneg x))
              exact (div_le_iff₀ (hB0_pos Z r)).mpr (by linarith)
          have hi2 : Integrable (fun x : Vec d => |dot x (bS Z r)| / B0 Z r) (stdGaussian d) := by
            refine (stdGaussian_integrable_euclidNorm d).mono' ?_ (ae_of_all _ fun x => ?_)
            · exact ((continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun a _ => (measurable_pi_apply a).mul measurable_const)).div_const _).aestronglyMeasurable
            · rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (hB0_pos Z r).le)]
              have hb_le : euclidNorm (bS Z r) ≤ B0 Z r :=
                Real.sqrt_le_sqrt (by linarith [hα2, psd_trace_nonneg (hVS_psd Z r)])
              have h1 : |dot x (bS Z r)| ≤ B0 Z r * euclidNorm x := by
                calc |dot x (bS Z r)| ≤ euclidNorm x * euclidNorm (bS Z r) := cauchy_schwarz_dot _ _
                  _ ≤ euclidNorm x * B0 Z r := mul_le_mul_of_nonneg_left hb_le (euclidNorm_nonneg _)
                  _ = B0 Z r * euclidNorm x := mul_comm _ _
              exact (div_le_iff₀ (hB0_pos Z r)).mpr (by linarith)
          rw [integral_add hi1 hi2, integral_div, integral_div]
          have hb1 : (∫ x : Vec d, Real.sqrt (dot x ((VS Z r).mulVec x)) ∂(stdGaussian d)) / B0 Z r ≤ 1 := by
            rw [div_le_one (hB0_pos Z r)]
            exact le_trans (stdGaussian_sqrt_quadForm_le (hVS_psd Z r))
              (Real.sqrt_le_sqrt (by linarith [hα2, euclidNormSq_nonneg (bS Z r)]))
          have hb2 : (∫ x : Vec d, |dot x (bS Z r)| ∂(stdGaussian d)) / B0 Z r ≤ 1 := by
            rw [div_le_one (hB0_pos Z r)]
            have hb_le : euclidNorm (bS Z r) ≤ B0 Z r :=
              Real.sqrt_le_sqrt (by linarith [hα2, psd_trace_nonneg (hVS_psd Z r)])
            have hcomm : (∫ x : Vec d, |dot x (bS Z r)| ∂(stdGaussian d)) =
                ∫ x : Vec d, |dot (bS Z r) x| ∂(stdGaussian d) :=
              integral_congr_ae (ae_of_all _ fun x => by
                dsimp only; congr 1; unfold dot; exact Finset.sum_congr rfl fun k _ => mul_comm (x k) (bS Z r k))
            rw [hcomm]; exact le_trans (stdGaussian_abs_dot_le (bS Z r)) hb_le
          linarith
        calc (∫ r : R, ∫ x : Vec d, _ ∂(stdGaussian d) ∂ρ_R)
            ≤ ∫ _r : R, (2 : ℝ) ∂ρ_R := integral_mono hint_xr.integral_prod_right (integrable_const 2) hper_r
          _ = 2 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      calc (∫ Z, ∫ x : Vec d, ψ (Z, x) ∂(stdGaussian d) ∂μ0)
          ≤ ∫ _Z, (2 : ℝ) ∂μ0 := integral_mono hψ_int.integral_prod_left (integrable_const 2) hinner_Z
        _ = 2 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    have hper_p : ∀ p : (Fin n → Vec d) × Vec d,
        (∑ a : Fin d, p.1 i a * (∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R)) ≤
        32 * η_b * (∫ r, (Real.sqrt (dot (p.1 i) ((VS (Function.update p.1 i p.2) r).mulVec (p.1 i))) / B0 (Function.update p.1 i p.2) r +
          |dot (p.1 i) (bS (Function.update p.1 i p.2) r)| / B0 (Function.update p.1 i p.2) r) ∂ρ_R) +
        bad_prob * (2 * euclidNorm (p.1 i)) := by
      intro p
      rw [hdot_eq p]
      set Z' := Function.update p.1 i p.2
      have hnb : Neighboring p.1 Z' := ⟨i, fun j hj => (Function.update_of_ne hj p.2 p.1).symm⟩
      have hint_L : Integrable (fun r => dot (p.1 i) (F0 p.1 r - F0 Z' r)) ρ_R := by
        have hm : Measurable (fun r => dot (p.1 i) (F0 p.1 r - F0 Z' r)) :=
          Finset.measurable_sum Finset.univ fun a _ => measurable_const.mul (measurable_fix_fst_sub p.1 Z' (hF0_meas a))
        refine Integrable.of_bound hm.aestronglyMeasurable (2 * euclidNorm (p.1 i)) (ae_of_all _ fun r => ?_)
        rw [Real.norm_eq_abs]
        have h1 := euclidNorm_add_le (F0 p.1 r) (-F0 Z' r)
        have hneg : euclidNorm (-F0 Z' r) = euclidNorm (F0 Z' r) := by unfold euclidNorm euclidNormSq; simp
        have hnorm_diff : euclidNorm (F0 p.1 r - F0 Z' r) ≤ 2 := by rw [sub_eq_add_neg]; linarith [hF0_norm p.1 r, hF0_norm Z' r]
        calc |dot (p.1 i) (F0 p.1 r - F0 Z' r)| ≤ euclidNorm (p.1 i) * euclidNorm (F0 p.1 r - F0 Z' r) := cauchy_schwarz_dot _ _
          _ ≤ euclidNorm (p.1 i) * 2 := mul_le_mul_of_nonneg_left hnorm_diff (euclidNorm_nonneg _)
          _ = 2 * euclidNorm (p.1 i) := mul_comm _ _
      have hint_ind : Integrable ((GS p.1 Z')ᶜ.indicator (fun _ => 2 * euclidNorm (p.1 i))) ρ_R :=
        (integrable_const _).indicator (hG_meas _ _).compl
      calc (∫ r, dot (p.1 i) (F0 p.1 r - F0 Z' r) ∂ρ_R)
          ≤ ∫ r, (32 * η_b * (Real.sqrt (dot (p.1 i) ((VS Z' r).mulVec (p.1 i))) / B0 Z' r +
              |dot (p.1 i) (bS Z' r)| / B0 Z' r) +
              (GS p.1 Z')ᶜ.indicator (fun _ => 2 * euclidNorm (p.1 i)) r) ∂ρ_R :=
            integral_mono hint_L (((hψ_inner_int Z' (p.1 i)).const_mul _).add hint_ind) (hpt_r p)
        _ = 32 * η_b * (∫ r, (Real.sqrt (dot (p.1 i) ((VS Z' r).mulVec (p.1 i))) / B0 Z' r +
              |dot (p.1 i) (bS Z' r)| / B0 Z' r) ∂ρ_R) +
            ρ_R.real (GS p.1 Z')ᶜ * (2 * euclidNorm (p.1 i)) := by
            rw [integral_add ((hψ_inner_int Z' (p.1 i)).const_mul _) hint_ind, integral_const_mul,
                integral_indicator_const _ (hG_meas _ _).compl, smul_eq_mul]
        _ ≤ 32 * η_b * (∫ r, (Real.sqrt (dot (p.1 i) ((VS Z' r).mulVec (p.1 i))) / B0 Z' r +
              |dot (p.1 i) (bS Z' r)| / B0 Z' r) ∂ρ_R) + bad_prob * (2 * euclidNorm (p.1 i)) := by
            linarith [mul_le_mul_of_nonneg_right (hG_bad _ _ (hnb_aff p.1 Z' hnb))
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (euclidNorm_nonneg (p.1 i)))]
    have hint_ψ_p : Integrable (fun p : (Fin n → Vec d) × Vec d =>
        ∫ r, (Real.sqrt (dot (p.1 i) ((VS (Function.update p.1 i p.2) r).mulVec (p.1 i))) / B0 (Function.update p.1 i p.2) r +
          |dot (p.1 i) (bS (Function.update p.1 i p.2) r)| / B0 (Function.update p.1 i p.2) r) ∂ρ_R)
        (μ0.prod (stdGaussian d)) := hmp_sw.integrable_comp_of_integrable hψ_int
    calc (∫ p : (Fin n → Vec d) × Vec d,
          ∑ a : Fin d, p.1 i a * (∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R)
          ∂(μ0.prod (stdGaussian d)))
        ≤ ∫ p : (Fin n → Vec d) × Vec d,
            (32 * η_b * (∫ r, (Real.sqrt (dot (p.1 i) ((VS (Function.update p.1 i p.2) r).mulVec (p.1 i))) / B0 (Function.update p.1 i p.2) r +
              |dot (p.1 i) (bS (Function.update p.1 i p.2) r)| / B0 (Function.update p.1 i p.2) r) ∂ρ_R) +
              bad_prob * (2 * euclidNorm (p.1 i))) ∂(μ0.prod (stdGaussian d)) :=
          integral_mono (integrable_finset_sum' Finset.univ fun a _ => hint_term a)
            ((hint_ψ_p.const_mul _).add ((hnorm_int_p.const_mul 2).const_mul _)) hper_p
      _ = 32 * η_b * (∫ p : (Fin n → Vec d) × Vec d,
            ∫ r, (Real.sqrt (dot (p.1 i) ((VS (Function.update p.1 i p.2) r).mulVec (p.1 i))) / B0 (Function.update p.1 i p.2) r +
              |dot (p.1 i) (bS (Function.update p.1 i p.2) r)| / B0 (Function.update p.1 i p.2) r) ∂ρ_R
            ∂(μ0.prod (stdGaussian d))) +
          bad_prob * (2 * ∫ p : (Fin n → Vec d) × Vec d, euclidNorm (p.1 i) ∂(μ0.prod (stdGaussian d))) := by
          rw [integral_add (hint_ψ_p.const_mul _) ((hnorm_int_p.const_mul 2).const_mul _),
              integral_const_mul, integral_const_mul, integral_const_mul]
      _ ≤ 32 * η_b * 2 + bad_prob * (2 * Real.sqrt (d : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hψ_swap_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) hη_b_nn))
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_le_p (by norm_num : (0 : ℝ) ≤ 2)) hbad_nn)
      _ = 64 * η_b + 2 * Real.sqrt (d : ℝ) * bad_prob := by ring
  calc (∑ i : Fin n, ∑ a : Fin d, ∫ p : (Fin n → Vec d) × Vec d,
        p.1 i a * (∫ r, (F0 p.1 r a - F0 (Function.update p.1 i p.2) r a) ∂ρ_R)
        ∂(μ0.prod (stdGaussian d)))
      ≤ ∑ _i : Fin n, (64 * η_b + 2 * Real.sqrt (d : ℝ) * bad_prob) :=
        Finset.sum_le_sum fun i _ => hper_i i
    _ = (n : ℝ) * (64 * η_b + 2 * Real.sqrt (d : ℝ) * bad_prob) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### 4. Theorem 2, Part (a): Non-Equivariant Known-Covariance Barrier (all `d ≥ 1`) -/

set_option maxHeartbeats 1200000 in
/-- **Theorem 2, Part (a) (`thm:nonequivariant`, known covariance `Σ = I_d`, all `d ≥ 1`, eq. 13)**:
For any public-seed `(ε, e^{-L})`-DP log-concave perturbation mechanism with `S ≡ 1`
(with **no** equivariance assumption), `d ≥ 1`, `0 < α ≤ 1`, `L ≥ 640`, `e^{-L/16} ≤ ε ≤ 1`,
and either `d ≤ e^{L/8}` or constant seed `R`, achieving `(2/3)`-Mahalanobis accuracy at
`Σ = I_d` for all `μ ∈ ℝ^d` forces:
`n ≥ c (d / α² + d (L / t_L) / (α ε)) ≥ (c / 18) (d / α² + d min(√L, √d) / (α ε))`
with explicit universal constant `c = 1 / 60000000`. -/
theorem thm_nonequivariant_known_cov {n d : ℕ} [NeZero d] {R : Type*} [MeasurableSpace R]
    {α ε L tL : ℝ}
    (hd : 1 ≤ d) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hL : 640 ≤ L) (hε_lo : Real.exp (-L / 16) ≤ ε) (hε_hi : ε ≤ 1)
    (ρ_R : Measure R) [IsProbabilityMeasure ρ_R]
    (hseed_or_dim : (d : ℝ) ≤ Real.exp (L / 8) ∨ ∃ r₀ : R, ρ_R = Measure.dirac r₀)
    (L_law : Measure (Vec d)) [IsProbabilityMeasure L_law]
    (hL_nd : IsNonDegenerate L_law) (hL_iso : IsIsotropic L_law)
    (hL_sym : IsSphericallySymmetric L_law) (hL_lc : IsLogConcaveMeasure L_law)
    (htL_pos : 0 < tL) (htL_eq : tailQ L_law tL = Real.exp (-L / 8))
    (hrad : 2 ≤ d → ∀ u : ℝ, 12 * Real.sqrt (d : ℝ) ≤ u →
      L_law.real {x : Vec d | u < euclidNorm x} ≤
        4 * Real.exp (-(Real.sqrt (d : ℝ) / 24) * (u - 12 * Real.sqrt (d : ℝ))))
    (hcap : 2 ≤ d → ∀ s : ℝ, 0 ≤ s → s ^ 2 ≤ 1 / 2 →
      L_law.real {x : Vec d | s * euclidNorm x < coord0 x} ≤ Real.exp (-(d : ℝ) * s ^ 2 / 2))
    (p_fn : (Fin n → Vec d) → R → ℝ)
    (b_fn : (Fin n → Vec d) → R → Vec d)
    (V_fn : (Fin n → Vec d) → R → Mat d)
    (hp_meas : Measurable (fun q : (Fin n → Vec d) × R => p_fn q.1 q.2))
    (hb_meas : ∀ a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => b_fn q.1 q.2 a))
    (hV_meas : ∀ j a : Fin d, Measurable (fun q : (Fin n → Vec d) × R => V_fn q.1 q.2 j a))
    (hp_range : ∀ D r, 0 ≤ p_fn D r ∧ p_fn D r ≤ 1)
    (hV_psd : ∀ D r, (V_fn D r).PosSemidef)
    (κ_mech : (Fin n → Vec d) → ProbabilityTheory.Kernel R (ReleaseOut d))
    [∀ D, ProbabilityTheory.IsMarkovKernel (κ_mech D)]
    (hκ_eq : ∀ D r, κ_mech D r = releaseMeasure (p_fn D r) (b_fn D r) (V_fn D r) (Measure.dirac 1) L_law)
    (hκ_joint : ∀ E : Set (ReleaseOut d), MeasurableSet E →
      Measurable (fun q : (Fin n → Vec d) × R => κ_mech q.1 q.2 E))
    (hDP : IsDP ε (Real.exp (-L)) (jointReleaseMeasure ρ_R κ_mech))
    (hacc : ∀ μ : Vec d, (2 / 3 : ℝ) ≤
      ∫ D, ∫ r, p_fn D r * L_law.real {x : Vec d | euclidNorm ((b_fn D r - μ) + (CFC.sqrt (V_fn D r)).mulVec x) ≤ α}
        ∂ρ_R ∂(gaussianSampleMeasure n d μ 1))
    (hacc_marg : ∀ μ : Vec d, (2 / 3 : ℝ) ≤
      ∫ D, (Measure.map Prod.snd (jointReleaseMeasure ρ_R κ_mech D)).real
        {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α}
        ∂(gaussianSampleMeasure n d μ 1))
    (hM_meas : ∀ (g : Vec d × (Fin n → Vec d) → ReleaseOut d → ℝ≥0∞),
      Measurable (fun p : (Vec d × (Fin n → Vec d)) × ReleaseOut d => g p.1 p.2) →
      Measurable (fun p : Vec d × (Fin n → Vec d) =>
        ∫⁻ y, g p y ∂(Measure.map Prod.snd (jointReleaseMeasure ρ_R κ_mech p.2)))) :
    let c : ℝ := 1 / 60000000
    c * ((d : ℝ) / α ^ 2 + (d : ℝ) * (L / tL) / (α * ε)) ≤ (n : ℝ) ∧
    (c / 18) * ((d : ℝ) / α ^ 2 + (d : ℝ) * min (Real.sqrt L) (Real.sqrt (d : ℝ)) / (α * ε)) ≤ (n : ℝ) := by
  intro c
  classical
  have hL_pos : 0 < L := by linarith
  have hε_pos : 0 < ε := lt_of_lt_of_le (Real.exp_pos _) hε_lo
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα_pos
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  -- Step 1: Bayes sampling bound n ≥ 0.12 d / α² for ALL d ≥ 1!
  let M_mech : (Fin n → Vec d) → Measure (ReleaseOut d) := fun D =>
    Measure.map Prod.snd (jointReleaseMeasure ρ_R κ_mech D)
  have hM_prob : ∀ D, IsProbabilityMeasure (M_mech D) := fun D => by
    dsimp only [M_mech, jointReleaseMeasure]
    exact ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hn_ge1 : 1 ≤ n := sample_size_ge_one_of_acc hα_pos hM_prob hacc_marg
  have hstep1 : 0.12 * (d : ℝ) / α ^ 2 ≤ (n : ℝ) :=
    (bayes_sampling_lower_bound hd hα_pos hn_ge1 hM_prob hM_meas hacc_marg).1
  have hstep1' : (d : ℝ) / α ^ 2 ≤ 9 * (n : ℝ) := by
    linarith [hstep1, show 0.12 * (d : ℝ) / α ^ 2 = 0.12 * ((d : ℝ) / α ^ 2) by ring]
  have htL_ge_half : 1 / 2 ≤ tL :=
    ((tail_cancel_quantile (by linarith) hL_nd hL_iso hL_sym hL_lc).2 tL htL_pos htL_eq).1
  have hquant := universal_quantile_bound (by linarith) hL_nd hL_iso hL_sym hL_lc htL_pos htL_eq hrad hcap
  -- Privacy sensitivity parameters
  let η_V : ℝ := 160 * ε / L
  let η_b : ℝ := 64 * ε * tL / L
  have hη_V_pos : 0 < η_V := by positivity
  have hη_V_le : η_V ≤ 1 / 4 := by dsimp only [η_V]; rw [div_le_iff₀ hL_pos]; linarith
  have hη_b_pos : 0 < η_b := by positivity
  have h16_le : 16 * ε / L ≤ η_V := by dsimp only [η_V]; exact div_le_div_of_nonneg_right (by linarith) hL_pos.le
  have hηV_le_10ηb : η_V ≤ 10 * η_b := by
    dsimp only [η_V, η_b]
    rw [show 10 * (64 * ε * tL / L) = (640 * ε * tL) / L by ring]
    exact div_le_div_of_nonneg_right (by nlinarith) hL_pos.le
  -- Translation barrier: d (L / tL) / (α ε) ≤ 50000000 n
  have htrans_bound : (d : ℝ) * (L / tL) / (α * ε) ≤ 50000000 * (n : ℝ) := by
    by_cases hηb_big : 1 / 4 < η_b
    · have h1 : (L / tL) / ε < 256 := by
        dsimp only [η_b] at hηb_big
        rw [div_lt_iff₀ hε_pos, div_lt_iff₀ htL_pos]
        have := (lt_div_iff₀ hL_pos).mp hηb_big
        linarith
      have h2 : (d : ℝ) * (L / tL) / (α * ε) ≤ 256 * ((d : ℝ) / α ^ 2) := by
        rw [show (d : ℝ) * (L / tL) / (α * ε) = ((d : ℝ) / α) * ((L / tL) / ε) by ring]
        have hda : (d : ℝ) / α ≤ (d : ℝ) / α ^ 2 := by
          rw [div_le_div_iff₀ hα_pos (sq_pos_of_pos hα_pos)]
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hα_pos.le, hα_le]
        calc (d : ℝ) / α * ((L / tL) / ε) ≤ (d : ℝ) / α * 256 :=
              mul_le_mul_of_nonneg_left h1.le (div_nonneg (Nat.cast_nonneg d) hα_pos.le)
          _ ≤ (d : ℝ) / α ^ 2 * 256 := mul_le_mul_of_nonneg_right hda (by norm_num)
          _ = 256 * ((d : ℝ) / α ^ 2) := mul_comm _ _
      linarith [hstep1']
    · push Not at hηb_big
      -- Good-seed reduction
      have hgs := good_seed_reduction (by linarith : (0 : ℝ) ≤ L) ρ_R κ_mech hκ_joint hDP
      let G : (Fin n → Vec d) → (Fin n → Vec d) → Set R := fun D D' =>
        goodSeeds ε L (fun D r => κ_mech D r) D D'
      have hG_meas : ∀ D D', MeasurableSet (G D D') := fun D D' => by
        have hcomp : Measurable (fun r : R => (D, (D', r))) :=
          measurable_const.prodMk (measurable_const.prodMk measurable_id)
        exact hcomp hgs.1
      let bad_prob : ℝ := if (d : ℝ) ≤ Real.exp (L / 8) then 2 * Real.exp (-L / 2) else 0
      have hbad_nn : 0 ≤ bad_prob := by dsimp only [bad_prob]; split_ifs <;> positivity
      have hG_bad : ∀ D D', Neighboring D D' → ρ_R.real (G D D')ᶜ ≤ bad_prob := by
        intro D D' hnb; dsimp only [bad_prob]; split_ifs with hdim
        · exact hgs.2.1 D D' hnb
        · rcases hseed_or_dim with hdim' | ⟨r₀, hr₀⟩
          · exact absurd hdim' hdim
          · have hmem := hgs.2.2 r₀ hr₀ D D' hnb
            rw [hr₀, Measure.real_def, Measure.dirac_apply' _ (hG_meas D D').compl,
                Set.indicator_of_notMem (show r₀ ∉ (G D D')ᶜ from not_not.mpr hmem), ENNReal.toReal_zero]
      have hbad_le_10ηb : 2 * Real.sqrt (d : ℝ) * bad_prob ≤ 10 * η_b := by
        have hbad_le : bad_prob * ((d : ℝ) + 1) + 2 * Real.sqrt (d : ℝ) * bad_prob ≤ 16 * ε / L := by
          dsimp only [bad_prob]; split_ifs with hdim
          · have := bad_seed_exp_le (by linarith) hdim hε_lo; linarith
          · simp only [zero_mul, mul_zero, add_zero]; positivity
        have h1 : 0 ≤ bad_prob * ((d : ℝ) + 1) := mul_nonneg hbad_nn (by positivity)
        linarith [hbad_le, h16_le, hηV_le_10ηb]
      have hG_sens : ∀ D D' r, Neighboring D D' → r ∈ G D D' →
          0 < max (passWeight L (p_fn D r)) (passWeight L (p_fn D' r)) →
          |passWeight L (p_fn D r) - passWeight L (p_fn D' r)| ≤ 16 * ε / L ∧
          (∀ v : Vec d, |dot v ((V_fn D r - V_fn D' r).mulVec v)| ≤ η_V * dot v ((V_fn D' r).mulVec v)) ∧
          (∀ v : Vec d, |dot v (b_fn D r - b_fn D' r)| ≤ η_b * Real.sqrt (dot v ((V_fn D' r).mulVec v))) := by
        intro D D' r _ hr hmax
        have hmax_p : Real.exp (-L / 8) < max (p_fn D r) (p_fn D' r) := by
          rcases lt_max_iff.mp hmax with h1 | h1
          · exact lt_of_lt_of_le ((passWeight_pos_iff hL_pos).mp h1) (le_max_left _ _)
          · exact lt_of_lt_of_le ((passWeight_pos_iff hL_pos).mp h1) (le_max_right _ _)
        have hgood : TwoSidedIndist ε (Real.exp (-L / 2))
            (releaseMeasure (p_fn D r) (b_fn D r) (V_fn D r) (Measure.dirac 1) L_law)
            (releaseMeasure (p_fn D' r) (b_fn D' r) (V_fn D' r) (Measure.dirac 1) L_law) := by
          rw [← hκ_eq D r, ← hκ_eq D' r]; exact hr
        obtain ⟨hp_pos, hp'_pos, hlog, hind_prod⟩ := good_seed_conditional_passing_indist
          (by linarith) hε_lo hε_hi (hp_range D r) (hp_range D' r) hmax_p (Measure.dirac 1) L_law hgood
        have hmap_dirac : ∀ (b : Vec d) (V : Mat d),
            Measure.map (fun sx : ℝ × Vec d => b + sx.1 • ((CFC.sqrt V).mulVec sx.2)) ((Measure.dirac (1 : ℝ)).prod L_law) =
            Measure.map (fun x : Vec d => b + (CFC.sqrt V).mulVec x) L_law := by
          intro b V
          have hm1 : Measurable (fun sx : ℝ × Vec d => b + sx.1 • ((CFC.sqrt V).mulVec sx.2)) :=
            measurable_const.add (measurable_fst.smul ((measurable_mulVec _).comp measurable_snd))
          have hm2 : Measurable (fun x : Vec d => b + (CFC.sqrt V).mulVec x) :=
            measurable_const.add (measurable_mulVec _)
          ext E hE
          rw [Measure.map_apply hm1 hE, Measure.map_apply hm2 hE,
              Measure.prod_apply (hm1 hE), lintegral_dirac]
          simp [Set.preimage]
        rw [hmap_dirac, hmap_dirac] at hind_prod
        have htc := tail_cancel_unmixed (by linarith) hε_lo hε_hi hL_nd hL_iso hL_sym hL_lc htL_pos htL_eq
          (hV_psd D r) (hV_psd D' r) hind_prod
        exact ⟨passWeight_lip hL_pos hp_pos hp'_pos hlog, fun v => (htc v).1, fun v => (htc v).2.1⟩
      -- Choose M := 10240 * α > 0 and apply unifBox_translation_stein for each a : Fin d!
      let M : ℝ := 10240 * α
      have hM_pos : 0 < M := by positivity
      haveI : IsProbabilityMeasure (unifBox d M) := isProbabilityMeasure_unifBox hM_pos
      let μ0 := gaussianSampleMeasure n d 0 1
      have : IsProbabilityMeasure μ0 := by
        dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]; infer_instance
      let Bμ : Vec d → (Fin n → Vec d) → R → ℝ := fun μ D r =>
        Real.sqrt (α ^ 2 + (V_fn D r).trace + euclidNormSq (b_fn D r - μ))
      let Fμ : Vec d → (Fin n → Vec d) → R → Vec d := fun μ D r a =>
        passWeight L (p_fn D r) * ((b_fn D r a - μ a) / Bμ μ D r)
      have hBμ_pos : ∀ μ D r, 0 < Bμ μ D r := fun μ D r =>
        Real.sqrt_pos.mpr (by linarith [hα2, psd_trace_nonneg (hV_psd D r), euclidNormSq_nonneg (b_fn D r - μ)])
      have hBμ_sq : ∀ μ D r, (Bμ μ D r) ^ 2 = α ^ 2 + (V_fn D r).trace + euclidNormSq (b_fn D r - μ) := fun μ D r =>
        Real.sq_sqrt (by linarith [hα2, psd_trace_nonneg (hV_psd D r), euclidNormSq_nonneg (b_fn D r - μ)])
      have hw_meas : Measurable (fun q : (Fin n → Vec d) × R => passWeight L (p_fn q.1 q.2)) :=
        (measurable_passWeight L).comp hp_meas
      have htr_meas : Measurable (fun q : (Fin n → Vec d) × R => (V_fn q.1 q.2).trace) :=
        Finset.measurable_sum Finset.univ fun i _ => hV_meas i i
      have hBμ_meas_3 : Measurable (fun q : (Vec d × (Fin n → Vec d)) × R => Bμ q.1.1 q.1.2 q.2) := by
        refine Real.continuous_sqrt.measurable.comp ((measurable_const.add (htr_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).add ?_)
        exact Finset.measurable_sum Finset.univ fun k _ =>
          (((hb_meas k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).sub
            ((measurable_pi_apply k).comp (measurable_fst.comp measurable_fst))).pow_const 2
      have hFμ_meas_3 : ∀ a : Fin d, Measurable (fun q : (Vec d × (Fin n → Vec d)) × R => Fμ q.1.1 q.1.2 q.2 a) := fun a =>
        (hw_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
          ((((hb_meas a).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).sub
            ((measurable_pi_apply a).comp (measurable_fst.comp measurable_fst))).div hBμ_meas_3)
      -- Per-coordinate Stein inequality averaged over unifBox d M
      have hcoord_stein : ∀ a : Fin d,
          (∫ μ, ∫ Z, ∫ r, passWeight L (p_fn (affineDataset 1 μ Z) r) / Bμ μ (affineDataset 1 μ Z) r *
            (1 - (b_fn (affineDataset 1 μ Z) r a - μ a) ^ 2 / (Bμ μ (affineDataset 1 μ Z) r) ^ 2) ∂ρ_R ∂μ0 ∂(unifBox d M)) ≤
          (∫ μ, ∫ Z, (∫ r, Fμ μ (affineDataset 1 μ Z) r a ∂ρ_R) * (∑ i : Fin n, Z i a) ∂μ0 ∂(unifBox d M)) + 1 / M := by
        intro a
        let g : Vec d → (Fin n → Vec d) → ℝ := fun μ D => ∫ r, Fμ μ D r a ∂ρ_R
        let g' : ℝ → Vec d → (Fin n → Vec d) → ℝ := fun t μ D =>
          ∫ r, passWeight L (p_fn D r) * (-(1 / Bμ (μ + t • stdBasis a) D r *
            (1 - (b_fn D r a - (μ a + t)) ^ 2 / (Bμ (μ + t • stdBasis a) D r) ^ 2))) ∂ρ_R
        have hg_joint : Measurable (fun q : Vec d × (Fin n → Vec d) => g q.1 q.2) :=
          measurable_integral_prod_right (hFμ_meas_3 a)
        have hg_bdd : ∀ μ D, |g μ D| ≤ 1 := fun μ D => by
          have hpt : ∀ r, |Fμ μ D r a| ≤ 1 := fun r => by
            dsimp only [Fμ]
            have h1 := (hasDerivAt_normVec_coord (show 0 < α ^ 2 + (V_fn D r).trace by linarith [hα2, psd_trace_nonneg (hV_psd D r)])
              (b_fn D r - μ) a 0).2.1
            simp only [sub_zero, zero_smul, Pi.sub_apply] at h1
            rw [abs_mul, abs_of_nonneg (passWeight_nonneg L _)]
            calc passWeight L (p_fn D r) * |_| ≤ 1 * 1 := mul_le_mul (passWeight_le_one hL_pos (hp_range D r).2) h1 (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          calc |g μ D| ≤ ∫ r, |Fμ μ D r a| ∂ρ_R := abs_integral_le_integral_abs
            _ ≤ ∫ _r, (1 : ℝ) ∂ρ_R := integral_mono (Integrable.of_bound
                ((hFμ_meas_3 a).comp (Measurable.prodMk (measurable_const (a := (μ, D))) measurable_id)).aestronglyMeasurable 1
                (ae_of_all _ fun r => by simp only [Function.comp_apply, id_eq, Real.norm_eq_abs]; exact hpt r)).abs
                (integrable_const 1) hpt
            _ = 1 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
        have hg'_joint : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ),
            Measurable (fun q : Vec d × (Fin n → Vec d) => g' t q.1 q.2) := fun t _ => by
          refine measurable_integral_prod_right (f := fun q : (Vec d × (Fin n → Vec d)) × R =>
            passWeight L (p_fn q.1.2 q.2) * (-(1 / Bμ (q.1.1 + t • stdBasis a) q.1.2 q.2 *
              (1 - (b_fn q.1.2 q.2 a - (q.1.1 a + t)) ^ 2 / (Bμ (q.1.1 + t • stdBasis a) q.1.2 q.2) ^ 2)))) ?_
          have hshift_m : Measurable (fun q : (Vec d × (Fin n → Vec d)) × R => ((q.1.1 + t • stdBasis a, q.1.2), q.2)) :=
            (((measurable_fst.comp measurable_fst).add measurable_const).prodMk (measurable_snd.comp measurable_fst)).prodMk measurable_snd
          have hBm := hBμ_meas_3.comp hshift_m
          exact (hw_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
            (((measurable_const (a := (1 : ℝ))).div hBm).mul
              ((measurable_const (a := (1 : ℝ))).sub
                (((((hb_meas a).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).sub
                  (((measurable_pi_apply a).comp (measurable_fst.comp measurable_fst)).add measurable_const)).pow_const 2).div (hBm.pow_const 2)))).neg
        have hg_diff_bdd : ∀ μ D, ∀ t ∈ Metric.ball (0 : ℝ) (1 / 16 : ℝ),
            HasDerivAt (fun s => g (μ + s • stdBasis a) D) (g' t μ D) t ∧ |g' t μ D| ≤ 1 / α := by
          intro μ D t ht
          have hΦ_eq : ∀ s r, Fμ (μ + s • stdBasis a) D r a =
              passWeight L (p_fn D r) * (((b_fn D r - μ) a - s) /
                Real.sqrt ((α ^ 2 + (V_fn D r).trace) + euclidNormSq ((b_fn D r - μ) - s • stdBasis a))) := fun s r => by
            dsimp only [Fμ, Bμ]
            have h1 : b_fn D r a - (μ + s • stdBasis a) a = (b_fn D r - μ) a - s := by simp [stdBasis]; ring
            have h2 : b_fn D r - (μ + s • stdBasis a) = (b_fn D r - μ) - s • stdBasis a := by ext k; simp; ring
            rw [h1, h2]
          have hΦ'_eq : ∀ s r, passWeight L (p_fn D r) * (-(1 / Bμ (μ + s • stdBasis a) D r *
                (1 - (b_fn D r a - (μ a + s)) ^ 2 / (Bμ (μ + s • stdBasis a) D r) ^ 2))) =
              passWeight L (p_fn D r) * (-(1 / Real.sqrt ((α ^ 2 + (V_fn D r).trace) + euclidNormSq ((b_fn D r - μ) - s • stdBasis a)) *
                (1 - ((b_fn D r - μ) a - s) ^ 2 / ((α ^ 2 + (V_fn D r).trace) + euclidNormSq ((b_fn D r - μ) - s • stdBasis a))))) := fun s r => by
            rw [hBμ_sq (μ + s • stdBasis a) D r]
            have h1 : b_fn D r a - (μ a + s) = (b_fn D r - μ) a - s := by simp; ring
            have h2 : b_fn D r - (μ + s • stdBasis a) = (b_fn D r - μ) - s • stdBasis a := by ext k; simp; ring
            dsimp only [Bμ]; rw [h1, h2]
          refine hasDerivAt_seed_integral ρ_R (by norm_num : (0 : ℝ) < 1 / 16)
            (Φ := fun s r => Fμ (μ + s • stdBasis a) D r a)
            (Φ' := fun s r => passWeight L (p_fn D r) * (-(1 / Bμ (μ + s • stdBasis a) D r *
              (1 - (b_fn D r a - (μ a + s)) ^ 2 / (Bμ (μ + s • stdBasis a) D r) ^ 2))))
            (B := 1) (B' := 1 / α)
            (fun s _ => measurable_snd_fix (hFμ_meas_3 a) (μ + s • stdBasis a, D))
            (fun s _ r => by
              rw [hΦ_eq s r, abs_mul, abs_of_nonneg (passWeight_nonneg L _)]
              have h1 := (hasDerivAt_normVec_coord (show 0 < α ^ 2 + (V_fn D r).trace by linarith [hα2, psd_trace_nonneg (hV_psd D r)])
                (b_fn D r - μ) a s).2.1
              calc passWeight L (p_fn D r) * |_| ≤ 1 * 1 := mul_le_mul (passWeight_le_one hL_pos (hp_range D r).2) h1 (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1)
            (fun s _ => by
              have hBm := measurable_snd_fix hBμ_meas_3 (μ + s • stdBasis a, D)
              exact (measurable_snd_fix hw_meas D).mul
                (((measurable_const (a := (1 : ℝ))).div hBm).mul
                  ((measurable_const (a := (1 : ℝ))).sub
                    (((measurable_snd_fix (hb_meas a) D).sub measurable_const).pow_const 2 |>.div (hBm.pow_const 2)))).neg)
            (fun r s _ => by
              have hrew : (fun u => Fμ (μ + u • stdBasis a) D r a) = fun u =>
                  passWeight L (p_fn D r) * (((b_fn D r - μ) a - u) /
                    Real.sqrt ((α ^ 2 + (V_fn D r).trace) + euclidNormSq ((b_fn D r - μ) - u • stdBasis a))) :=
                funext fun u => hΦ_eq u r
              rw [hrew, hΦ'_eq s r]
              exact ((hasDerivAt_normVec_coord (show 0 < α ^ 2 + (V_fn D r).trace by linarith [hα2, psd_trace_nonneg (hV_psd D r)])
                (b_fn D r - μ) a s).1).const_mul _)
            (fun r s _ => by
              rw [hΦ'_eq s r, abs_mul, abs_of_nonneg (passWeight_nonneg L _)]
              have h1 := (hasDerivAt_normVec_coord (show 0 < α ^ 2 + (V_fn D r).trace by linarith [hα2, psd_trace_nonneg (hV_psd D r)])
                (b_fn D r - μ) a s).2.2
              have h2 : 1 / Real.sqrt (α ^ 2 + (V_fn D r).trace) ≤ 1 / α := by
                calc 1 / Real.sqrt (α ^ 2 + (V_fn D r).trace)
                    ≤ 1 / Real.sqrt (α ^ 2) :=
                      one_div_le_one_div_of_le (Real.sqrt_pos.mpr hα2)
                        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (psd_trace_nonneg (hV_psd D r))))
                  _ = 1 / α := by rw [Real.sqrt_sq hα_pos.le]
              calc passWeight L (p_fn D r) * |_| ≤ 1 * (1 / α) := mul_le_mul (passWeight_le_one hL_pos (hp_range D r).2) (le_trans h1 h2) (abs_nonneg _) zero_le_one
                _ = 1 / α := one_mul _)
            ht
        have hst := unifBox_translation_stein a hM_pos zero_le_one (by positivity) hg_joint hg_bdd hg'_joint
          (fun μ D t ht => (hg_diff_bdd μ D t ht).1) (fun μ D t ht => (hg_diff_bdd μ D t ht).2)
        have hlhs_congr : (∫ μ, ∫ Z, -(g' 0 μ (affineDataset 1 μ Z)) ∂μ0 ∂(unifBox d M)) =
            ∫ μ, ∫ Z, ∫ r, passWeight L (p_fn (affineDataset 1 μ Z) r) / Bμ μ (affineDataset 1 μ Z) r *
              (1 - (b_fn (affineDataset 1 μ Z) r a - μ a) ^ 2 / (Bμ μ (affineDataset 1 μ Z) r) ^ 2) ∂ρ_R ∂μ0 ∂(unifBox d M) := by
          refine integral_congr_ae (ae_of_all _ fun μ => integral_congr_ae (ae_of_all _ fun Z => ?_))
          dsimp only [g']; rw [← integral_neg]
          refine integral_congr_ae (ae_of_all _ fun r => ?_)
          simp only [zero_smul, add_zero]; ring
        linarith
      -- Sum hcoord_stein over a : Fin d!
      -- Lower bound LHS for EVERY μ ∈ ℝ^d: ≥ d / (5120 α)
      have hlhs_per_μ : ∀ μ : Vec d,
          (d : ℝ) / (5120 * α) ≤
          ∑ a : Fin d, ∫ Z, ∫ r, passWeight L (p_fn (affineDataset 1 μ Z) r) / Bμ μ (affineDataset 1 μ Z) r *
            (1 - (b_fn (affineDataset 1 μ Z) r a - μ a) ^ 2 / (Bμ μ (affineDataset 1 μ Z) r) ^ 2) ∂ρ_R ∂μ0 := by
        intro μ
        -- First combine ∑ a inside the integral:
        have hm_aff : Measurable (affineDataset (n := n) 1 μ) :=
          measurable_pi_iff.mpr fun i => ((measurable_mulVec _).comp (measurable_pi_apply i)).add measurable_const
        have hm_pair : Measurable (fun q : (Fin n → Vec d) × R => ((μ, affineDataset 1 μ q.1), q.2)) :=
          (measurable_const.prodMk (hm_aff.comp measurable_fst)).prodMk measurable_snd
        have hint_a_r : ∀ a Z, Integrable (fun r => passWeight L (p_fn (affineDataset 1 μ Z) r) / Bμ μ (affineDataset 1 μ Z) r *
            (1 - (b_fn (affineDataset 1 μ Z) r a - μ a) ^ 2 / (Bμ μ (affineDataset 1 μ Z) r) ^ 2)) ρ_R := by
          intro a Z
          have hBm := hBμ_meas_3.comp (Measurable.prodMk (measurable_const (a := (μ, affineDataset 1 μ Z))) measurable_id)
          have hm : Measurable (fun r => passWeight L (p_fn (affineDataset 1 μ Z) r) / Bμ μ (affineDataset 1 μ Z) r *
              (1 - (b_fn (affineDataset 1 μ Z) r a - μ a) ^ 2 / (Bμ μ (affineDataset 1 μ Z) r) ^ 2)) :=
            ((hw_meas.comp (Measurable.prodMk (measurable_const (a := affineDataset 1 μ Z)) measurable_id)).div hBm).mul
              ((measurable_const (a := (1 : ℝ))).sub
                ((((hb_meas a).comp (Measurable.prodMk (measurable_const (a := affineDataset 1 μ Z)) measurable_id)).sub measurable_const).pow_const 2 |>.div (hBm.pow_const 2)))
          refine Integrable.of_bound hm.aestronglyMeasurable (1 / α) (ae_of_all _ fun r => ?_)
          have hB_ge : α ≤ Bμ μ (affineDataset 1 μ Z) r := by
            dsimp only [Bμ]
            calc α = Real.sqrt (α ^ 2) := (Real.sqrt_sq hα_pos.le).symm
              _ ≤ Real.sqrt (α ^ 2 + (V_fn (affineDataset 1 μ Z) r).trace + euclidNormSq (b_fn (affineDataset 1 μ Z) r - μ)) :=
                  Real.sqrt_le_sqrt (by linarith [psd_trace_nonneg (hV_psd (affineDataset 1 μ Z) r), euclidNormSq_nonneg (b_fn (affineDataset 1 μ Z) r - μ)])
          have hfrac_le : (b_fn (affineDataset 1 μ Z) r a - μ a) ^ 2 / (Bμ μ (affineDataset 1 μ Z) r) ^ 2 ≤ 1 := by
            rw [div_le_one (sq_pos_of_pos (hBμ_pos _ _ _)), hBμ_sq]
            have h1 : (b_fn (affineDataset 1 μ Z) r a - μ a) ^ 2 ≤ euclidNormSq (b_fn (affineDataset 1 μ Z) r - μ) := by
              simpa [euclidNormSq] using Finset.single_le_sum (fun k _ => sq_nonneg ((b_fn (affineDataset 1 μ Z) r - μ) k)) (Finset.mem_univ a)
            linarith [hα2, psd_trace_nonneg (hV_psd (affineDataset 1 μ Z) r)]
          rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (passWeight_nonneg L _) (hBμ_pos _ _ _).le) (by linarith))]
          calc passWeight L (p_fn (affineDataset 1 μ Z) r) / Bμ μ (affineDataset 1 μ Z) r * _
              ≤ (1 / α) * 1 := mul_le_mul (div_le_div₀ zero_le_one (passWeight_le_one hL_pos (hp_range _ r).2) hα_pos hB_ge)
                (by linarith [div_nonneg (sq_nonneg (b_fn (affineDataset 1 μ Z) r a - μ a)) (sq_nonneg (Bμ μ (affineDataset 1 μ Z) r))])
                (by linarith) (by positivity)
            _ = 1 / α := mul_one _
        have hint_a_Z : ∀ a, Integrable (fun Z => ∫ r, passWeight L (p_fn (affineDataset 1 μ Z) r) / Bμ μ (affineDataset 1 μ Z) r *
            (1 - (b_fn (affineDataset 1 μ Z) r a - μ a) ^ 2 / (Bμ μ (affineDataset 1 μ Z) r) ^ 2) ∂ρ_R) μ0 := by
          intro a
          have hBm := hBμ_meas_3.comp hm_pair
          have hmj : Measurable (fun q : (Fin n → Vec d) × R => passWeight L (p_fn (affineDataset 1 μ q.1) q.2) / Bμ μ (affineDataset 1 μ q.1) q.2 *
              (1 - (b_fn (affineDataset 1 μ q.1) q.2 a - μ a) ^ 2 / (Bμ μ (affineDataset 1 μ q.1) q.2) ^ 2)) :=
            ((hw_meas.comp ((hm_aff.comp measurable_fst).prodMk measurable_snd)).div hBm).mul
              ((measurable_const (a := (1 : ℝ))).sub
                ((((hb_meas a).comp ((hm_aff.comp measurable_fst).prodMk measurable_snd)).sub measurable_const).pow_const 2 |>.div (hBm.pow_const 2)))
          refine Integrable.of_bound (measurable_integral_prod_right hmj).aestronglyMeasurable (1 / α) (ae_of_all _ fun Z => ?_)
          rw [Real.norm_eq_abs]
          calc |∫ r, _ ∂ρ_R| ≤ ∫ r, |_| ∂ρ_R := abs_integral_le_integral_abs
            _ ≤ ∫ _r, (1 / α) ∂ρ_R := integral_mono (hint_a_r a Z).abs (integrable_const _) fun r => by
                have hB_ge : α ≤ Bμ μ (affineDataset 1 μ Z) r := by
                  dsimp only [Bμ]
                  calc α = Real.sqrt (α ^ 2) := (Real.sqrt_sq hα_pos.le).symm
                    _ ≤ Real.sqrt (α ^ 2 + (V_fn (affineDataset 1 μ Z) r).trace + euclidNormSq (b_fn (affineDataset 1 μ Z) r - μ)) :=
                        Real.sqrt_le_sqrt (by linarith [psd_trace_nonneg (hV_psd (affineDataset 1 μ Z) r), euclidNormSq_nonneg (b_fn (affineDataset 1 μ Z) r - μ)])
                have hfrac_le : (b_fn (affineDataset 1 μ Z) r a - μ a) ^ 2 / (Bμ μ (affineDataset 1 μ Z) r) ^ 2 ≤ 1 := by
                  rw [div_le_one (sq_pos_of_pos (hBμ_pos _ _ _)), hBμ_sq]
                  have h1 : (b_fn (affineDataset 1 μ Z) r a - μ a) ^ 2 ≤ euclidNormSq (b_fn (affineDataset 1 μ Z) r - μ) := by
                    simpa [euclidNormSq] using Finset.single_le_sum (fun k _ => sq_nonneg ((b_fn (affineDataset 1 μ Z) r - μ) k)) (Finset.mem_univ a)
                  linarith [hα2, psd_trace_nonneg (hV_psd (affineDataset 1 μ Z) r)]
                rw [abs_of_nonneg (mul_nonneg (div_nonneg (passWeight_nonneg L _) (hBμ_pos _ _ _).le) (by linarith))]
                calc passWeight L (p_fn (affineDataset 1 μ Z) r) / Bμ μ (affineDataset 1 μ Z) r * _
                    ≤ (1 / α) * 1 := mul_le_mul (div_le_div₀ zero_le_one (passWeight_le_one hL_pos (hp_range _ r).2) hα_pos hB_ge)
                      (by linarith [div_nonneg (sq_nonneg (b_fn (affineDataset 1 μ Z) r a - μ a)) (sq_nonneg (Bμ μ (affineDataset 1 μ Z) r))])
                      (by linarith) (by positivity)
                  _ = 1 / α := mul_one _
            _ = 1 / α := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
        rw [← integral_finset_sum' Finset.univ fun a _ => hint_a_Z a]
        have hsum_eq : (∫ Z, ∑ a : Fin d, ∫ r, passWeight L (p_fn (affineDataset 1 μ Z) r) / Bμ μ (affineDataset 1 μ Z) r *
            (1 - (b_fn (affineDataset 1 μ Z) r a - μ a) ^ 2 / (Bμ μ (affineDataset 1 μ Z) r) ^ 2) ∂ρ_R ∂μ0) =
            ∫ q : (Fin n → Vec d) × R, passWeight L (p_fn (affineDataset 1 μ q.1) q.2) / Bμ μ (affineDataset 1 μ q.1) q.2 *
              ((d : ℝ) - euclidNormSq (b_fn (affineDataset 1 μ q.1) q.2 - μ) / (Bμ μ (affineDataset 1 μ q.1) q.2) ^ 2) ∂(μ0.prod ρ_R) := by
          have hint_j : Integrable (fun q : (Fin n → Vec d) × R =>
              passWeight L (p_fn (affineDataset 1 μ q.1) q.2) / Bμ μ (affineDataset 1 μ q.1) q.2 *
              ((d : ℝ) - euclidNormSq (b_fn (affineDataset 1 μ q.1) q.2 - μ) / (Bμ μ (affineDataset 1 μ q.1) q.2) ^ 2)) (μ0.prod ρ_R) := by
            have hBm := hBμ_meas_3.comp hm_pair
            have hnsq : Measurable (fun q : (Fin n → Vec d) × R => euclidNormSq (b_fn (affineDataset 1 μ q.1) q.2 - μ)) :=
              Finset.measurable_sum Finset.univ fun k _ => (((hb_meas k).comp ((hm_aff.comp measurable_fst).prodMk measurable_snd)).sub measurable_const).pow_const 2
            have hm := ((hw_meas.comp ((hm_aff.comp measurable_fst).prodMk measurable_snd)).div hBm).mul
              ((measurable_const (a := (d : ℝ))).sub (hnsq.div (hBm.pow_const 2)))
            refine Integrable.of_bound hm.aestronglyMeasurable ((d : ℝ) / α) (ae_of_all _ fun q => ?_)
            have hB_ge : α ≤ Bμ μ (affineDataset 1 μ q.1) q.2 := by
              dsimp only [Bμ]
              calc α = Real.sqrt (α ^ 2) := (Real.sqrt_sq hα_pos.le).symm
                _ ≤ Real.sqrt (α ^ 2 + (V_fn (affineDataset 1 μ q.1) q.2).trace + euclidNormSq (b_fn (affineDataset 1 μ q.1) q.2 - μ)) :=
                    Real.sqrt_le_sqrt (by linarith [psd_trace_nonneg (hV_psd (affineDataset 1 μ q.1) q.2), euclidNormSq_nonneg (b_fn (affineDataset 1 μ q.1) q.2 - μ)])
            have hfrac_le : euclidNormSq (b_fn (affineDataset 1 μ q.1) q.2 - μ) / (Bμ μ (affineDataset 1 μ q.1) q.2) ^ 2 ≤ 1 := by
              rw [div_le_one (sq_pos_of_pos (hBμ_pos _ _ _)), hBμ_sq]
              linarith [hα2, psd_trace_nonneg (hV_psd (affineDataset 1 μ q.1) q.2)]
            rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (passWeight_nonneg L _) (hBμ_pos _ _ _).le) (by linarith))]
            calc _ ≤ (1 / α) * (d : ℝ) := mul_le_mul (div_le_div₀ zero_le_one (passWeight_le_one hL_pos (hp_range _ q.2).2) hα_pos hB_ge)
                  (by linarith [div_nonneg (euclidNormSq_nonneg (b_fn (affineDataset 1 μ q.1) q.2 - μ)) (sq_nonneg (Bμ μ (affineDataset 1 μ q.1) q.2))])
                  (by linarith) (by positivity)
              _ = (d : ℝ) / α := by ring
          rw [integral_prod _ hint_j]
          refine integral_congr_ae (ae_of_all _ fun Z => ?_)
          dsimp only; rw [← integral_finset_sum' Finset.univ fun a _ => hint_a_r a Z]
          refine integral_congr_ae (ae_of_all _ fun r => ?_)
          dsimp only; rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div]
          rfl
        rw [hsum_eq]
        -- Reverse Markov on P_μ(Z, r) ≥ 7/12 (prob ≥ 1/5) + exact identity d - ‖u‖²/B² = (d-1) + (α² + tr V)/B² ≥ d/64!
        let Pμ : (Fin n → Vec d) × R → ℝ := fun q =>
          p_fn (affineDataset 1 μ q.1) q.2 *
            L_law.real {x : Vec d | euclidNorm ((b_fn (affineDataset 1 μ q.1) q.2 - μ) + (CFC.sqrt (V_fn (affineDataset 1 μ q.1) q.2)).mulVec x) ≤ α}
        have hPμ_meas : Measurable Pμ := by
          have hS_meas := measurableSet_inl_ball μ α
          have hP_eq : ∀ q : (Fin n → Vec d) × R, Pμ q =
              (κ_mech (affineDataset 1 μ q.1) q.2 {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α}).toReal := by
            intro q
            dsimp only [Pμ]
            rw [hκ_eq _ q.2, Measure.real_def]
            dsimp only [releaseMeasure]
            have hm_map : Measurable (fun sx : ℝ × Vec d => Sum.inl (b_fn (affineDataset 1 μ q.1) q.2 + sx.1 • ((CFC.sqrt (V_fn (affineDataset 1 μ q.1) q.2)).mulVec sx.2)) : ℝ × Vec d → ReleaseOut d) :=
              measurable_inl.comp (measurable_const.add (measurable_fst.smul ((measurable_mulVec _).comp measurable_snd)))
            simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS_meas,
                       Set.mem_setOf_eq, reduceCtorEq, false_and, exists_false, Set.indicator_of_notMem,
                       not_false_eq_true, mul_zero, zero_add, Measure.map_apply hm_map hS_meas]
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp_range _ q.2).1]
            congr 2
            rw [Measure.prod_apply (hm_map hS_meas), lintegral_dirac]
            congr 1; ext x; simp [Set.preimage, add_sub_right_comm]
          have hrew : Pμ = fun q => (κ_mech (affineDataset 1 μ q.1) q.2 {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α}).toReal :=
            funext hP_eq
          rw [hrew]
          exact ((hκ_joint _ hS_meas).comp ((hm_aff.comp measurable_fst).prodMk measurable_snd)).ennreal_toReal
        have hPμ_nn : ∀ q, 0 ≤ Pμ q := fun q => mul_nonneg (hp_range _ q.2).1 ENNReal.toReal_nonneg
        have hPμ_le1 : ∀ q, Pμ q ≤ 1 := fun q => by
          have h1 : L_law.real {x : Vec d | euclidNorm ((b_fn (affineDataset 1 μ q.1) q.2 - μ) + (CFC.sqrt (V_fn (affineDataset 1 μ q.1) q.2)).mulVec x) ≤ α} ≤ 1 := by
            calc L_law.real _ ≤ L_law.real Set.univ := measureReal_mono (Set.subset_univ _)
              _ = 1 := by rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
          calc Pμ q ≤ 1 * 1 := mul_le_mul (hp_range _ q.2).2 h1 ENNReal.toReal_nonneg zero_le_one
            _ = 1 := one_mul 1
        have hPμ_int : Integrable Pμ (μ0.prod ρ_R) :=
          Integrable.of_bound hPμ_meas.aestronglyMeasurable 1 (ae_of_all _ fun q => by rw [Real.norm_of_nonneg (hPμ_nn q)]; exact hPμ_le1 q)
        have hPμ_E : (2 / 3 : ℝ) ≤ ∫ q, Pμ q ∂(μ0.prod ρ_R) := by
          rw [integral_prod _ hPμ_int]
          have hmap := gaussianSample_affine_map (n := n) 1 μ
          have hacc_μ := hacc μ
          rw [← hmap, integral_map hm_aff.aemeasurable] at hacc_μ
          · exact hacc_μ
          · have hm_int : Measurable (fun D : Fin n → Vec d => ∫ r, p_fn D r *
                L_law.real {x : Vec d | euclidNorm ((b_fn D r - μ) + (CFC.sqrt (V_fn D r)).mulVec x) ≤ α} ∂ρ_R) := by
              have hS_meas := measurableSet_inl_ball μ α
              have hrew : (fun D : Fin n → Vec d => ∫ r, p_fn D r *
                  L_law.real {x : Vec d | euclidNorm ((b_fn D r - μ) + (CFC.sqrt (V_fn D r)).mulVec x) ≤ α} ∂ρ_R) =
                  fun D => ∫ r, (κ_mech D r {y | ∃ v : Vec d, y = Sum.inl v ∧ euclidNorm (v - μ) ≤ α}).toReal ∂ρ_R := by
                ext D; refine integral_congr_ae (ae_of_all _ fun r => ?_)
                dsimp only
                rw [hκ_eq D r, Measure.real_def]; dsimp only [releaseMeasure]
                have hm_map : Measurable (fun sx : ℝ × Vec d => Sum.inl (b_fn D r + sx.1 • ((CFC.sqrt (V_fn D r)).mulVec sx.2)) : ℝ × Vec d → ReleaseOut d) :=
                  measurable_inl.comp (measurable_const.add (measurable_fst.smul ((measurable_mulVec _).comp measurable_snd)))
                simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS_meas,
                           Set.mem_setOf_eq, reduceCtorEq, false_and, exists_false, Set.indicator_of_notMem,
                           not_false_eq_true, mul_zero, zero_add, Measure.map_apply hm_map hS_meas]
                rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp_range D r).1]
                congr 2; rw [Measure.prod_apply (hm_map hS_meas), lintegral_dirac]
                congr 1; ext x; simp [Set.preimage, add_sub_right_comm]
              rw [hrew]
              exact measurable_integral_prod_right ((hκ_joint _ hS_meas).ennreal_toReal)
            exact hm_int.aestronglyMeasurable
        let E7 : Set ((Fin n → Vec d) × R) := {q | (7 / 12 : ℝ) ≤ Pμ q}
        have hE7_meas : MeasurableSet E7 := measurableSet_le measurable_const hPμ_meas
        have hrm_fifth : (1 / 5 : ℝ) ≤ (μ0.prod ρ_R).real E7 := by
          have := reverse_markov_prob (μ0.prod ρ_R) hPμ_meas hPμ_nn hPμ_le1 hPμ_E (by norm_num : (0 : ℝ) ≤ 7 / 12) (by norm_num)
          linarith
        have hint_j : Integrable (fun q : (Fin n → Vec d) × R =>
            passWeight L (p_fn (affineDataset 1 μ q.1) q.2) / Bμ μ (affineDataset 1 μ q.1) q.2 *
            ((d : ℝ) - euclidNormSq (b_fn (affineDataset 1 μ q.1) q.2 - μ) / (Bμ μ (affineDataset 1 μ q.1) q.2) ^ 2)) (μ0.prod ρ_R) := by
          have hBm := hBμ_meas_3.comp hm_pair
          have hnsq : Measurable (fun q : (Fin n → Vec d) × R => euclidNormSq (b_fn (affineDataset 1 μ q.1) q.2 - μ)) :=
            Finset.measurable_sum Finset.univ fun k _ => (((hb_meas k).comp ((hm_aff.comp measurable_fst).prodMk measurable_snd)).sub measurable_const).pow_const 2
          have hm := ((hw_meas.comp ((hm_aff.comp measurable_fst).prodMk measurable_snd)).div hBm).mul
            ((measurable_const (a := (d : ℝ))).sub (hnsq.div (hBm.pow_const 2)))
          refine Integrable.of_bound hm.aestronglyMeasurable ((d : ℝ) / α) (ae_of_all _ fun q => ?_)
          have hB_ge : α ≤ Bμ μ (affineDataset 1 μ q.1) q.2 := by
            dsimp only [Bμ]
            calc α = Real.sqrt (α ^ 2) := (Real.sqrt_sq hα_pos.le).symm
              _ ≤ Real.sqrt (α ^ 2 + (V_fn (affineDataset 1 μ q.1) q.2).trace + euclidNormSq (b_fn (affineDataset 1 μ q.1) q.2 - μ)) :=
                  Real.sqrt_le_sqrt (by linarith [psd_trace_nonneg (hV_psd (affineDataset 1 μ q.1) q.2), euclidNormSq_nonneg (b_fn (affineDataset 1 μ q.1) q.2 - μ)])
          have hfrac_le : euclidNormSq (b_fn (affineDataset 1 μ q.1) q.2 - μ) / (Bμ μ (affineDataset 1 μ q.1) q.2) ^ 2 ≤ 1 := by
            rw [div_le_one (sq_pos_of_pos (hBμ_pos _ _ _)), hBμ_sq]
            linarith [hα2, psd_trace_nonneg (hV_psd (affineDataset 1 μ q.1) q.2)]
          rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (passWeight_nonneg L _) (hBμ_pos _ _ _).le) (by linarith))]
          calc _ ≤ (1 / α) * (d : ℝ) := mul_le_mul (div_le_div₀ zero_le_one (passWeight_le_one hL_pos (hp_range _ q.2).2) hα_pos hB_ge)
                (by linarith [div_nonneg (euclidNormSq_nonneg (b_fn (affineDataset 1 μ q.1) q.2 - μ)) (sq_nonneg (Bμ μ (affineDataset 1 μ q.1) q.2))])
                (by linarith) (by positivity)
            _ = (d : ℝ) / α := by ring
        have hpt_E7 : ∀ q : (Fin n → Vec d) × R, E7.indicator (fun _ => (d : ℝ) / (1024 * α)) q ≤
            passWeight L (p_fn (affineDataset 1 μ q.1) q.2) / Bμ μ (affineDataset 1 μ q.1) q.2 *
            ((d : ℝ) - euclidNormSq (b_fn (affineDataset 1 μ q.1) q.2 - μ) / (Bμ μ (affineDataset 1 μ q.1) q.2) ^ 2) := by
          intro q
          have hBpos := hBμ_pos μ (affineDataset 1 μ q.1) q.2
          have hBsq := hBμ_sq μ (affineDataset 1 μ q.1) q.2
          have hfrac_le : euclidNormSq (b_fn (affineDataset 1 μ q.1) q.2 - μ) / (Bμ μ (affineDataset 1 μ q.1) q.2) ^ 2 ≤ 1 := by
            rw [div_le_one (sq_pos_of_pos hBpos), hBsq]
            linarith [hα2, psd_trace_nonneg (hV_psd (affineDataset 1 μ q.1) q.2)]
          by_cases hq : q ∈ E7
          · rw [Set.indicator_of_mem hq]
            have htc := trace_control_unmixed hL_nd hL_iso hL_sym hL_lc (hp_range _ q.2) hα_pos
              (b_fn (affineDataset 1 μ q.1) q.2 - μ) (hV_psd _ q.2) hq
            have hw_ge : 1 / 2 ≤ passWeight L (p_fn (affineDataset 1 μ q.1) q.2) :=
              passWeight_ge_half_of_gt_third (by linarith) (by linarith [htc.1])
            have hB_le : Bμ μ (affineDataset 1 μ q.1) q.2 ≤ 8 * α := by
              have hbn : euclidNormSq (b_fn (affineDataset 1 μ q.1) q.2 - μ) ≤ α ^ 2 := by
                rw [← euclidNorm_sq]; nlinarith [htc.2.1, euclidNorm_nonneg (b_fn (affineDataset 1 μ q.1) q.2 - μ)]
              calc Bμ μ (affineDataset 1 μ q.1) q.2 ≤ Real.sqrt ((8 * α) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [htc.2.2])
                _ = 8 * α := Real.sqrt_sq (by linarith)
            -- Exact identity: d - ‖u‖²/B² = (d - 1) + (α² + tr V)/B² ≥ (d - 1) + α²/(64 α²) = (d - 1) + 1/64 ≥ d / 64!
            have hid : (d : ℝ) / 64 ≤ (d : ℝ) - euclidNormSq (b_fn (affineDataset 1 μ q.1) q.2 - μ) / (Bμ μ (affineDataset 1 μ q.1) q.2) ^ 2 := by
              have h1 : (d : ℝ) - euclidNormSq (b_fn (affineDataset 1 μ q.1) q.2 - μ) / (Bμ μ (affineDataset 1 μ q.1) q.2) ^ 2 =
                  ((d : ℝ) - 1) + (α ^ 2 + (V_fn (affineDataset 1 μ q.1) q.2).trace) / (Bμ μ (affineDataset 1 μ q.1) q.2) ^ 2 := by
                have hBne : (Bμ μ (affineDataset 1 μ q.1) q.2) ^ 2 ≠ 0 := (sq_pos_of_pos hBpos).ne'
                field_simp; linarith [hBsq]
              have h2 : (1 / 64 : ℝ) ≤ (α ^ 2 + (V_fn (affineDataset 1 μ q.1) q.2).trace) / (Bμ μ (affineDataset 1 μ q.1) q.2) ^ 2 := by
                rw [le_div_iff₀ (sq_pos_of_pos hBpos)]
                have hB2_le : (Bμ μ (affineDataset 1 μ q.1) q.2) ^ 2 ≤ 64 * α ^ 2 := by nlinarith [hB_le, hBpos]
                linarith [psd_trace_nonneg (hV_psd (affineDataset 1 μ q.1) q.2)]
              linarith
            have hdiv_ge : (1 / 2 : ℝ) / (8 * α) ≤ passWeight L (p_fn (affineDataset 1 μ q.1) q.2) / Bμ μ (affineDataset 1 μ q.1) q.2 :=
              div_le_div₀ (passWeight_nonneg L _) hw_ge hBpos hB_le
            calc (d : ℝ) / (1024 * α) = (1 / 2 : ℝ) / (8 * α) * ((d : ℝ) / 64) := by ring
              _ ≤ passWeight L (p_fn (affineDataset 1 μ q.1) q.2) / Bμ μ (affineDataset 1 μ q.1) q.2 *
                  ((d : ℝ) - euclidNormSq (b_fn (affineDataset 1 μ q.1) q.2 - μ) / (Bμ μ (affineDataset 1 μ q.1) q.2) ^ 2) :=
                mul_le_mul hdiv_ge hid (by positivity) (div_nonneg (passWeight_nonneg L _) hBpos.le)
          · rw [Set.indicator_of_notMem hq]
            exact mul_nonneg (div_nonneg (passWeight_nonneg L _) hBpos.le) (by linarith)
        calc (d : ℝ) / (5120 * α) = (1 / 5 : ℝ) * ((d : ℝ) / (1024 * α)) := by ring
          _ ≤ (μ0.prod ρ_R).real E7 * ((d : ℝ) / (1024 * α)) := mul_le_mul_of_nonneg_right hrm_fifth (by positivity)
          _ = ∫ q, E7.indicator (fun _ => (d : ℝ) / (1024 * α)) q ∂(μ0.prod ρ_R) := by
              rw [integral_indicator_const _ hE7_meas, smul_eq_mul]
          _ ≤ ∫ q, _ ∂(μ0.prod ρ_R) := integral_mono ((integrable_const _).indicator hE7_meas) hint_j hpt_E7
      -- Average hlhs_per_μ and fixed_mu_trans_score_rhs_le over unifBox d M!
      have hm_aff_j : Measurable (fun q : Vec d × (Fin n → Vec d) => (q.1, affineDataset 1 q.1 q.2)) :=
        measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
          (((measurable_mulVec (1 : Mat d)).comp ((measurable_pi_apply i).comp measurable_snd)).add measurable_fst))
      have hint_lhs_a : ∀ a : Fin d, Integrable (fun μ : Vec d =>
          ∫ Z, ∫ r, passWeight L (p_fn (affineDataset 1 μ Z) r) / Bμ μ (affineDataset 1 μ Z) r *
            (1 - (b_fn (affineDataset 1 μ Z) r a - μ a) ^ 2 / (Bμ μ (affineDataset 1 μ Z) r) ^ 2) ∂ρ_R ∂μ0) (unifBox d M) := by
        intro a
        have hm3 : Measurable (fun q : (Vec d × (Fin n → Vec d)) × R =>
            passWeight L (p_fn (affineDataset 1 q.1.1 q.1.2) q.2) / Bμ q.1.1 (affineDataset 1 q.1.1 q.1.2) q.2 *
            (1 - (b_fn (affineDataset 1 q.1.1 q.1.2) q.2 a - q.1.1 a) ^ 2 / (Bμ q.1.1 (affineDataset 1 q.1.1 q.1.2) q.2) ^ 2)) := by
          have hm_comp : Measurable (fun q : (Vec d × (Fin n → Vec d)) × R => ((q.1.1, affineDataset 1 q.1.1 q.1.2), q.2)) :=
            (hm_aff_j.comp measurable_fst).prodMk measurable_snd
          have hBm := hBμ_meas_3.comp hm_comp
          have hwm := hw_meas.comp ((measurable_snd.comp (hm_aff_j.comp measurable_fst)).prodMk measurable_snd)
          have hbm := (hb_meas a).comp ((measurable_snd.comp (hm_aff_j.comp measurable_fst)).prodMk measurable_snd)
          exact (hwm.div hBm).mul ((measurable_const (a := (1 : ℝ))).sub
            (((hbm.sub ((measurable_pi_apply a).comp (measurable_fst.comp measurable_fst))).pow_const 2).div (hBm.pow_const 2)))
        have hm2 := measurable_integral_prod_right (ν := ρ_R) hm3
        have hm1 := measurable_integral_prod_right (ν := μ0) hm2
        refine Integrable.of_bound hm1.aestronglyMeasurable (1 / α) (ae_of_all _ fun μ => ?_)
        rw [Real.norm_eq_abs]
        have hpt_Z : ∀ Z, |∫ r, passWeight L (p_fn (affineDataset 1 μ Z) r) / Bμ μ (affineDataset 1 μ Z) r *
            (1 - (b_fn (affineDataset 1 μ Z) r a - μ a) ^ 2 / (Bμ μ (affineDataset 1 μ Z) r) ^ 2) ∂ρ_R| ≤ 1 / α := fun Z => by
          have hpt_r : ∀ r, |passWeight L (p_fn (affineDataset 1 μ Z) r) / Bμ μ (affineDataset 1 μ Z) r *
              (1 - (b_fn (affineDataset 1 μ Z) r a - μ a) ^ 2 / (Bμ μ (affineDataset 1 μ Z) r) ^ 2)| ≤ 1 / α := fun r => by
            have hB_ge : α ≤ Bμ μ (affineDataset 1 μ Z) r := by
              dsimp only [Bμ]
              calc α = Real.sqrt (α ^ 2) := (Real.sqrt_sq hα_pos.le).symm
                _ ≤ Real.sqrt (α ^ 2 + (V_fn (affineDataset 1 μ Z) r).trace + euclidNormSq (b_fn (affineDataset 1 μ Z) r - μ)) :=
                    Real.sqrt_le_sqrt (by linarith [psd_trace_nonneg (hV_psd (affineDataset 1 μ Z) r), euclidNormSq_nonneg (b_fn (affineDataset 1 μ Z) r - μ)])
            have hfrac_le : (b_fn (affineDataset 1 μ Z) r a - μ a) ^ 2 / (Bμ μ (affineDataset 1 μ Z) r) ^ 2 ≤ 1 := by
              rw [div_le_one (sq_pos_of_pos (hBμ_pos _ _ _)), hBμ_sq]
              have h1 : (b_fn (affineDataset 1 μ Z) r a - μ a) ^ 2 ≤ euclidNormSq (b_fn (affineDataset 1 μ Z) r - μ) := by
                simpa [euclidNormSq] using Finset.single_le_sum (fun k _ => sq_nonneg ((b_fn (affineDataset 1 μ Z) r - μ) k)) (Finset.mem_univ a)
              linarith [hα2, psd_trace_nonneg (hV_psd (affineDataset 1 μ Z) r)]
            rw [abs_of_nonneg (mul_nonneg (div_nonneg (passWeight_nonneg L _) (hBμ_pos _ _ _).le) (by linarith))]
            calc _ ≤ (1 / α) * 1 := mul_le_mul (div_le_div₀ zero_le_one (passWeight_le_one hL_pos (hp_range _ r).2) hα_pos hB_ge)
                  (by linarith [div_nonneg (sq_nonneg (b_fn (affineDataset 1 μ Z) r a - μ a)) (sq_nonneg (Bμ μ (affineDataset 1 μ Z) r))])
                  (by linarith) (by positivity)
              _ = 1 / α := mul_one _
          calc |∫ r, _ ∂ρ_R| ≤ ∫ r, |_| ∂ρ_R := abs_integral_le_integral_abs
            _ ≤ ∫ _r, (1 / α) ∂ρ_R := integral_mono (Integrable.of_bound
                (hm3.comp (Measurable.prodMk (measurable_const (a := (μ, Z))) measurable_id)).aestronglyMeasurable (1 / α)
                (ae_of_all _ fun r => by simp only [Function.comp_apply, id_eq, Real.norm_eq_abs]; exact hpt_r r)).abs
                (integrable_const _) hpt_r
            _ = 1 / α := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
        calc |∫ Z, _ ∂μ0| ≤ ∫ Z, |_| ∂μ0 := abs_integral_le_integral_abs
          _ ≤ ∫ _Z, (1 / α) ∂μ0 := integral_mono (Integrable.of_bound
              (hm2.comp (Measurable.prodMk (measurable_const (a := μ)) measurable_id)).aestronglyMeasurable (1 / α)
              (ae_of_all _ fun Z => by simp only [Function.comp_apply, id_eq, Real.norm_eq_abs]; exact hpt_Z Z)).abs
              (integrable_const _) hpt_Z
          _ = 1 / α := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
      have hint_rhs_a : ∀ a : Fin d, Integrable (fun μ : Vec d =>
          ∫ Z, (∫ r, Fμ μ (affineDataset 1 μ Z) r a ∂ρ_R) * (∑ i : Fin n, Z i a) ∂μ0) (unifBox d M) := by
        intro a
        have hFμ_comp : Measurable (fun q : (Vec d × (Fin n → Vec d)) × R => Fμ q.1.1 (affineDataset 1 q.1.1 q.1.2) q.2 a) := by
          have hcomp : ∀ (f : (Vec d × (Fin n → Vec d)) × R → ℝ), Measurable f →
              Measurable (fun q : (Vec d × (Fin n → Vec d)) × R => f ((q.1.1, affineDataset 1 q.1.1 q.1.2), q.2)) :=
            fun f hf => hf.comp ((hm_aff_j.comp measurable_fst).prodMk measurable_snd)
          exact hcomp (fun q => Fμ q.1.1 q.1.2 q.2 a) (hFμ_meas_3 a)
        have hm2 : Measurable (fun p : Vec d × (Fin n → Vec d) => ∫ r, Fμ p.1 (affineDataset 1 p.1 p.2) r a ∂ρ_R) :=
          measurable_integral_prod_right (ν := ρ_R) hFμ_comp
        have hm1 : Measurable (fun μ : Vec d => ∫ Z, (∫ r, Fμ μ (affineDataset 1 μ Z) r a ∂ρ_R) * (∑ i : Fin n, Z i a) ∂μ0) := by
          have hm_sc : Measurable (fun p : Vec d × (Fin n → Vec d) => ∑ i : Fin n, p.2 i a) :=
            Finset.measurable_sum Finset.univ fun i _ =>
              (measurable_pi_apply a).comp ((measurable_pi_apply i).comp measurable_snd)
          have hmul_int : ∀ (f : Vec d × (Fin n → Vec d) → ℝ), Measurable f →
              Measurable (fun μ : Vec d => ∫ Z, f (μ, Z) * (∑ i : Fin n, Z i a) ∂μ0) :=
            fun f hf => measurable_integral_prod_right (f := fun p => f p * (∑ i : Fin n, p.2 i a)) (ν := μ0) (hf.mul hm_sc)
          exact hmul_int (fun p => ∫ r, Fμ p.1 (affineDataset 1 p.1 p.2) r a ∂ρ_R) hm2
        refine Integrable.of_bound hm1.aestronglyMeasurable (n : ℝ) (ae_of_all _ fun μ => ?_)
        rw [Real.norm_eq_abs]
        have hga_bdd : ∀ Z, |∫ r, Fμ μ (affineDataset 1 μ Z) r a ∂ρ_R| ≤ 1 := fun Z => by
          have hpt : ∀ r, |Fμ μ (affineDataset 1 μ Z) r a| ≤ 1 := fun r => by
            dsimp only [Fμ]
            have h1 := (hasDerivAt_normVec_coord (show 0 < α ^ 2 + (V_fn (affineDataset 1 μ Z) r).trace by linarith [hα2, psd_trace_nonneg (hV_psd (affineDataset 1 μ Z) r)])
              (b_fn (affineDataset 1 μ Z) r - μ) a 0).2.1
            simp only [sub_zero, zero_smul, Pi.sub_apply] at h1
            rw [abs_mul, abs_of_nonneg (passWeight_nonneg L _)]
            calc passWeight L _ * |_| ≤ 1 * 1 := mul_le_mul (passWeight_le_one hL_pos (hp_range _ r).2) h1 (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          calc |∫ r, _ ∂ρ_R| ≤ ∫ r, |_| ∂ρ_R := abs_integral_le_integral_abs
            _ ≤ ∫ _r, (1 : ℝ) ∂ρ_R := integral_mono (Integrable.of_bound
                ((hFμ_meas_3 a).comp (Measurable.prodMk (measurable_const (a := (μ, affineDataset 1 μ Z))) measurable_id)).aestronglyMeasurable 1
                (ae_of_all _ fun r => by simp only [Function.comp_apply, id_eq, Real.norm_eq_abs]; exact hpt r)).abs
                (integrable_const 1) hpt
            _ = 1 := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
        have hint_W : ∀ i : Fin n, Integrable (fun Z : Fin n → Vec d => |Z i a|) μ0 := fun i => by
          have hmp_i : MeasurePreserving (fun Z : Fin n → Vec d => Z i) μ0 (stdGaussian d) := by
            dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]
            exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussian d) i
          exact (hmp_i.integrable_comp_of_integrable (stdGaussian_integrable_coord a)).abs
        have hW_int : ∀ i : Fin n, (∫ Z : Fin n → Vec d, |Z i a| ∂μ0) ≤ 1 := fun i => by
          have hmp_i : MeasurePreserving (fun Z : Fin n → Vec d => Z i) μ0 (stdGaussian d) := by
            dsimp only [μ0]; rw [gaussianSampleMeasure_zero_one]
            exact MeasureTheory.measurePreserving_eval (fun _ : Fin n => stdGaussian d) i
          have h_eq : (∫ x : Vec d, |x a| ∂(stdGaussian d)) = ∫ Z : Fin n → Vec d, |Z i a| ∂μ0 := by
            conv_lhs => rw [← hmp_i.map_eq]
            exact integral_map hmp_i.measurable.aemeasurable
              (by rw [hmp_i.map_eq]; exact (stdGaussian_integrable_coord a).abs.aestronglyMeasurable)
          rw [← h_eq]
          have hdot_eq : (fun x : Vec d => |x a|) = fun x => |dot (stdBasis a) x| := by ext x; simp [dot, stdBasis]
          rw [hdot_eq]
          have hle := stdGaussian_abs_dot_le (stdBasis a)
          have hne : euclidNorm (stdBasis a) = 1 := by unfold euclidNorm euclidNormSq; simp [stdBasis]
          linarith
        have hint_sum := integrable_finset_sum' Finset.univ fun i _ => hint_W i
        calc |∫ Z, (∫ r, Fμ μ (affineDataset 1 μ Z) r a ∂ρ_R) * (∑ i : Fin n, Z i a) ∂μ0|
            ≤ ∫ Z, |(∫ r, Fμ μ (affineDataset 1 μ Z) r a ∂ρ_R) * (∑ i : Fin n, Z i a)| ∂μ0 := abs_integral_le_integral_abs
          _ ≤ ∫ Z, ∑ i : Fin n, |Z i a| ∂μ0 := by
              refine integral_mono ?_ hint_sum fun Z => ?_
              · refine hint_sum.mono' (continuous_abs.measurable.comp ((hm2.comp (Measurable.prodMk (measurable_const (a := μ)) measurable_id)).mul
                    (Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply a).comp (measurable_pi_apply i)))).aestronglyMeasurable
                  (ae_of_all _ fun Z => by
                    rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
                    calc |∫ r, _ ∂ρ_R| * |∑ i : Fin n, Z i a| ≤ 1 * (∑ i : Fin n, |Z i a|) :=
                          mul_le_mul (hga_bdd Z) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
                      _ = ∑ i : Fin n, |Z i a| := one_mul _)
              · rw [abs_mul]
                calc |∫ r, _ ∂ρ_R| * |∑ i : Fin n, Z i a| ≤ 1 * (∑ i : Fin n, |Z i a|) :=
                      mul_le_mul (hga_bdd Z) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
                  _ = ∑ i : Fin n, |Z i a| := one_mul _
          _ = ∑ i : Fin n, ∫ Z, |Z i a| ∂μ0 := integral_finset_sum' Finset.univ fun i _ => hint_W i
          _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hW_int i
          _ = (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
      have hcomb_box : (d : ℝ) / (5120 * α) ≤ (n : ℝ) * (64 * η_b + 2 * Real.sqrt (d : ℝ) * bad_prob) + (d : ℝ) / M := by
        have h1 : (d : ℝ) / (5120 * α) ≤
            ∑ a : Fin d, ∫ μ, ∫ Z, ∫ r, passWeight L (p_fn (affineDataset 1 μ Z) r) / Bμ μ (affineDataset 1 μ Z) r *
              (1 - (b_fn (affineDataset 1 μ Z) r a - μ a) ^ 2 / (Bμ μ (affineDataset 1 μ Z) r) ^ 2) ∂ρ_R ∂μ0 ∂(unifBox d M) := by
          rw [← integral_finset_sum' Finset.univ fun a _ => hint_lhs_a a]
          calc (d : ℝ) / (5120 * α) = ∫ _μ, ((d : ℝ) / (5120 * α)) ∂(unifBox d M) := by
                rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
            _ ≤ ∫ μ, _ ∂(unifBox d M) := integral_mono (integrable_const _) (integrable_finset_sum' Finset.univ fun a _ => hint_lhs_a a) hlhs_per_μ
        have h2 : (∑ a : Fin d, ∫ μ, ∫ Z, ∫ r, passWeight L (p_fn (affineDataset 1 μ Z) r) / Bμ μ (affineDataset 1 μ Z) r *
              (1 - (b_fn (affineDataset 1 μ Z) r a - μ a) ^ 2 / (Bμ μ (affineDataset 1 μ Z) r) ^ 2) ∂ρ_R ∂μ0 ∂(unifBox d M)) ≤
            (∑ a : Fin d, ∫ μ, ∫ Z, (∫ r, Fμ μ (affineDataset 1 μ Z) r a ∂ρ_R) * (∑ i : Fin n, Z i a) ∂μ0 ∂(unifBox d M)) + (d : ℝ) / M := by
          have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun (a : Fin d) _ => hcoord_stein a
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
          linarith [show (d : ℝ) * (1 / M) = (d : ℝ) / M by ring]
        have h3 : (∑ a : Fin d, ∫ μ, ∫ Z, (∫ r, Fμ μ (affineDataset 1 μ Z) r a ∂ρ_R) * (∑ i : Fin n, Z i a) ∂μ0 ∂(unifBox d M)) ≤
            (n : ℝ) * (64 * η_b + 2 * Real.sqrt (d : ℝ) * bad_prob) := by
          rw [← integral_finset_sum' Finset.univ fun a _ => hint_rhs_a a]
          calc (∫ μ, ∑ a : Fin d, ∫ Z, (∫ r, Fμ μ (affineDataset 1 μ Z) r a ∂ρ_R) * (∑ i : Fin n, Z i a) ∂μ0 ∂(unifBox d M))
              ≤ ∫ _μ, ((n : ℝ) * (64 * η_b + 2 * Real.sqrt (d : ℝ) * bad_prob)) ∂(unifBox d M) :=
                integral_mono (integrable_finset_sum' Finset.univ fun a _ => hint_rhs_a a) (integrable_const _) fun μ =>
                  fixed_mu_trans_score_rhs_le (by linarith) hα_pos hη_V_pos.le hη_V_le hη_b_pos.le hηb_big
                    hηV_le_10ηb h16_le hbad_nn ρ_R p_fn b_fn V_fn hp_meas hb_meas hV_meas hp_range hV_psd
                    G hG_meas hG_bad hG_sens μ
            _ = (n : ℝ) * (64 * η_b + 2 * Real.sqrt (d : ℝ) * bad_prob) := by
                rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
        linarith
      -- M = 10240 α ⇒ d / (5120 α) - d / M = d / (10240 α) ≤ n * 74 η_b ⇒ d (L / tL) / (α ε) ≤ 48496640 n ≤ 50000000 n!
      have hcomb : (d : ℝ) / (10240 * α) ≤ (n : ℝ) * (74 * η_b) := by
        have hsub : (d : ℝ) / (10240 * α) = (d : ℝ) / (5120 * α) - (d : ℝ) / M := by dsimp only [M]; ring
        have hle : (n : ℝ) * (64 * η_b + 2 * Real.sqrt (d : ℝ) * bad_prob) ≤ (n : ℝ) * (74 * η_b) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
        linarith
      rw [div_le_iff₀ (mul_pos hα_pos hε_pos)]
      have h1 : (d : ℝ) * L / (10240 * α) ≤ (n : ℝ) * (74 * 64 * ε * tL) := by
        have := mul_le_mul_of_nonneg_right hcomb hL_pos.le
        have hl : (d : ℝ) / (10240 * α) * L = (d : ℝ) * L / (10240 * α) := by ring
        have hr : (n : ℝ) * (74 * η_b) * L = (n : ℝ) * (74 * 64 * ε * tL) := by dsimp only [η_b]; field_simp
        linarith
      have h2 : (d : ℝ) * (L / tL) ≤ (n : ℝ) * (10240 * 74 * 64 * (α * ε)) := by
        have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 10240 * α / tL)
        have hl : (d : ℝ) * L / (10240 * α) * (10240 * α / tL) = (d : ℝ) * (L / tL) := by field_simp
        have hr : (n : ℝ) * (74 * 64 * ε * tL) * (10240 * α / tL) = (n : ℝ) * (10240 * 74 * 64 * (α * ε)) := by field_simp
        linarith
      have hnn_nαε : 0 ≤ (n : ℝ) * (α * ε) := mul_nonneg (Nat.cast_nonneg n) (mul_pos hα_pos hε_pos).le
      calc (d : ℝ) * (L / tL) ≤ (n : ℝ) * (10240 * 74 * 64 * (α * ε)) := h2
        _ = (10240 * 74 * 64) * ((n : ℝ) * (α * ε)) := by ring
        _ ≤ 50000000 * ((n : ℝ) * (α * ε)) := mul_le_mul_of_nonneg_right (by norm_num) hnn_nαε
        _ = 50000000 * (n : ℝ) * (α * ε) := by ring
  have hmain : c * ((d : ℝ) / α ^ 2 + (d : ℝ) * (L / tL) / (α * ε)) ≤ (n : ℝ) := by
    dsimp only [c]; linarith [hstep1', htrans_bound]
  refine ⟨hmain, ?_⟩
  have hmin_le : (1 / 18 : ℝ) * ((d : ℝ) * min (Real.sqrt L) (Real.sqrt (d : ℝ)) / (α * ε)) ≤
      (d : ℝ) * (L / tL) / (α * ε) := by
    have := mul_le_mul_of_nonneg_left hquant.2 (div_nonneg (Nat.cast_nonneg d) (mul_pos hα_pos hε_pos).le)
    linarith [show (d : ℝ) / (α * ε) * ((1 / 18 : ℝ) * min (Real.sqrt L) (Real.sqrt (d : ℝ))) =
                (1 / 18 : ℝ) * ((d : ℝ) * min (Real.sqrt L) (Real.sqrt (d : ℝ)) / (α * ε)) by ring,
              show (d : ℝ) / (α * ε) * (L / tL) = (d : ℝ) * (L / tL) / (α * ε) by ring]
  have hnn1 : 0 ≤ (d : ℝ) / α ^ 2 := by positivity
  dsimp only [c] at hmain ⊢
  linarith

end InfoTheory.PaperProofs.PrivateGaussianLogconcaveReleaseBarrier

