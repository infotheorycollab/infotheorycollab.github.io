import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.SubspaceCoupling
import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.GapIndependentBlocks

/-!
# Exact Statements of Theorem 5(a) and Theorem 5(b) from Theorem 1 and Berbee's Lemma

This module closes the remaining modular hypotheses in Theorem 5:
1. Derives the rank-`B` block self-couplings for `blockRestrict B m j (Z ω)` directly from
   `theorem_1_subspace_coupling` (`Theorem1CitedInputs`).
2. Wires this into `theorem_5a_m_dependent_barrier_of_coordinate_dependence` (`GapIndependentBlocks`)
   to obtain `theorem_5a_m_dependent_barrier_from_l2`.
3. Connects the printed coordinate $\beta$-mixing hypothesis `CoordinateBetaMixingLe` to the
   blockwise total-variation condition of Berbee's (1979, Sec. 4.2) coupling lemma, derives block
   centering and block self-couplings, and proves `theorem_5b_beta_mixing_barrier_from_l2`.
-/

namespace InfoTheory.PaperProofs.SphericalCodeEntropyBarriers

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

/-! ### 1. Subspace Rank and Single-Summand Couplings for Retained Blocks -/

private theorem integrable_euclidean_of_coord_sq {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {Z : Ω → Euc n} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hZ : Measurable Z) (hSq : ∀ i : Fin n, Integrable (fun ω => (Z ω i) ^ 2) μ) :
    Integrable Z μ := by
  apply Integrable.of_eval_piLp
  intro i
  refine ((hSq i).add (integrable_const (1 : ℝ))).mono'
    (((PiLp.continuous_apply 2 _ i).measurable.comp hZ).aestronglyMeasurable) ?_
  filter_upwards with ω
  change ‖Z ω i‖ ≤ (Z ω i) ^ 2 + 1
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|Z ω i| - 1 / 2), sq_abs (Z ω i)]

/-- Every vector `blockRestrict B m j z` lies in a coordinate subspace of dimension at most `B`. -/
theorem blockRestrict_mem_subspace_le {n : ℕ} (B m j : ℕ) :
    ∃ W : Submodule ℝ (Euc n), Module.finrank ℝ W ≤ B ∧
      ∀ z : Euc n, blockRestrict B m j z ∈ W := by
  let S : Finset (Fin n) :=
    Finset.univ.filter (fun i : Fin n => j * (B + m) ≤ i.val ∧ i.val < j * (B + m) + B)
  refine ⟨coordSubspace S, ?_, ?_⟩
  · refine (finrank_coordSubspace_le S).trans ?_
    have hcard : S.card ≤ (Finset.range B).card := by
      refine Finset.card_le_card_of_injOn (fun i : Fin n => i.val - j * (B + m)) ?_ ?_
      · intro i hi
        have h := (Finset.mem_filter.mp hi).2
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega))
      · intro i₁ hi₁ i₂ hi₂ heq
        have h₁ := (Finset.mem_filter.mp hi₁).2
        have h₂ := (Finset.mem_filter.mp hi₂).2
        dsimp only at heq
        exact Fin.ext (by omega)
    simpa using hcard
  · intro z
    refine mem_coordSubspace_of_eq_zero fun i hi => ?_
    have hnot : ¬ (j * (B + m) ≤ i.val ∧ i.val < j * (B + m) + B) := by
      simpa [S] using hi
    simp [blockRestrict, PiLp.toLp_apply, hnot]

/-- Derives the rank-`B` self-coupling of each retained block `blockRestrict B m j (Z ω)`
directly from Theorem 1 (`Theorem1CitedInputs`). -/
theorem blockRestrict_coupling_of_theorem1 {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → Euc n} (hZm : Measurable Z)
    (hMean : (∫ ω, Z ω ∂μ) = 0)
    (hCoord2 : ∀ i : Fin n, Integrable (fun ω => (Z ω i) ^ 2) μ)
    (B m j : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hT1 : Theorem1CitedInputs) :
    let μj := μ.map (fun ω => blockRestrict B m j (Z ω))
    ∃ Q : Measure (Euc n × Euc n),
      IsCoupling μj μj Q ∧
      (∫ z : Euc n × Euc n, ⟪z.1, z.2⟫_ℝ ∂Q) = r * ∫ x : Euc n, ‖x‖ ^ 2 ∂μj ∧
      klDiv Q (μj.prod μj) ≤ ENNReal.ofReal ((B : ℝ) * gaussianRate r) := by
  intro μj
  have hbm : Measurable (fun ω => blockRestrict B m j (Z ω)) :=
    (measurable_blockRestrict B m j).comp hZm
  haveI : IsProbabilityMeasure μj :=
    ⟨by rw [Measure.map_apply hbm MeasurableSet.univ]; exact measure_univ⟩
  have hSq : Integrable (fun x : Euc n => ‖x‖ ^ 2) μj := by
    dsimp [μj]
    rw [integrable_map_measure (by fun_prop : Continuous (fun x : Euc n => ‖x‖ ^ 2)).aestronglyMeasurable
      hbm.aemeasurable]
    have hsum : Integrable (fun ω => ∑ i : Fin n, (Z ω i) ^ 2) μ :=
      integrable_finsetSum _ fun i _ => hCoord2 i
    refine Integrable.mono' hsum ((continuous_norm.pow 2).measurable.comp hbm).aestronglyMeasurable ?_
    filter_upwards with ω
    dsimp only [Function.comp_def]
    rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [blockRestrict, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
    split_ifs
    · exact le_rfl
    · simpa using sq_nonneg (Z ω i)
  have hMean_j : (∫ x : Euc n, x ∂μj) = 0 := by
    dsimp [μj]
    rw [integral_map hbm.aemeasurable (by fun_prop : Continuous (fun x : Euc n => x)).aestronglyMeasurable]
    exact blockRestrict_integral_eq_zero (integrable_euclidean_of_coord_sq hZm hCoord2) hMean B m j
  obtain ⟨W, hWdim, hWmem⟩ := blockRestrict_mem_subspace_le (n := n) B m j
  have hSub : ∃ W : Submodule ℝ (Euc n), Module.finrank ℝ W ≤ B ∧ ∀ᵐ x ∂μj, x ∈ W := by
    refine ⟨W, hWdim, ?_⟩
    exact (ae_map_iff hbm.aemeasurable W.isClosed_of_finiteDimensional.measurableSet).mpr
      (Filter.Eventually.of_forall fun ω => hWmem (Z ω))
  obtain ⟨Q, hCoup, _, hInner, hKL⟩ :=
    theorem_1_subspace_coupling μj hSq hMean_j hSub hr0 hr1 hT1
  exact ⟨Q, hCoup, hInner, hKL⟩

/-! ### 2. Theorem 5(a): Exact $m_n$-Dependent Barrier -/

/-- **Theorem 5(a) ($m_n$-Dependent Barrier — Exact Form):**
Derives retained-block independence, centering, and rank-`B` self-couplings directly from
coordinate $m_n$-dependence, ambient centering, and `Theorem1CitedInputs`. -/
theorem theorem_5a_m_dependent_barrier_from_l2 {s K1 K2 : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hK1 : 0 < K1) (hK2 : 0 < K2)
    (P : ∀ n, Measure (Euc n)) [∀ n, IsProbabilityMeasure (P n)]
    (hUnit : ∀ n, 1 ≤ n → ∀ᵐ x ∂(P n), ‖x‖ = 1)
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Z : ∀ n, Ω n → Euc n) (hZm : ∀ n, Measurable (Z n))
    (mSeq : ℕ → ℕ) (hm_sub : Tendsto (fun n : ℕ => (mSeq n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hW2_seq : ∃ εw : ℕ → ℝ, Tendsto εw atTop (𝓝 0) ∧
      ∀ n, 1 ≤ n → 0 ≤ εw n ∧ HasW2SqLe (P n) ((μ n).map (Z n)) (εw n))
    (hDep : ∀ n, CoordinateMDependence (mSeq n) (Z n) (μ n))
    (hMean : ∀ n, (∫ ω, Z n ω ∂(μ n)) = 0)
    (hCoord2 : ∀ n, 1 ≤ n → ∀ i : Fin n,
      Integrable (fun ω => (Z n ω i) ^ 2) (μ n) ∧ (∫ ω, (Z n ω i) ^ 2 ∂(μ n)) ≤ K1 / (n : ℝ))
    (hCoord4 : ∀ n, 1 ≤ n → ∀ i : Fin n,
      Integrable (fun ω => (Z n ω i) ^ 4) (μ n) ∧ (∫ ω, (Z n ω i) ^ 4 ∂(μ n)) ≤ K2 / (n : ℝ) ^ 2)
    (hT1 : Theorem1CitedInputs) :
    ∀ η > 0, ∀ᶠ n : ℕ in atTop, conflictRate n s (P n) ≤ gaussianRate s + η := by
  refine theorem_5a_m_dependent_barrier_of_coordinate_dependence hs0 hs1 hK1 hK2 P hUnit Ω μ Z hZm
    mSeq hm_sub hW2_seq hDep hMean hCoord2 hCoord4 ?_
  intro n B K r hr0 hr1 j
  have hn : 1 ≤ n := by
    by_contra! h
    have h0 : n = 0 := by omega
    have hK : K = 0 := by dsimp [K]; simp [h0]
    exact (Fin.elim0 (Fin.cast hK j) : False)
  exact blockRestrict_coupling_of_theorem1 (hZm n) (hMean n) (fun i => (hCoord2 n hn i).1)
    B (mSeq n) j.1 hr0 hr1 hT1

/-! ### 3. Coordinate $\beta$-Mixing, Berbee's Coupling Lemma, and Theorem 5(b) -/

/-- Coordinate $\beta$-mixing (absolute regularity) bound at gap length `m`:
for every cut `1 ≤ cut` with `cut + m < n`, the total-variation distance between the joint law
of `(Z_{< cut}, Z_{≥ cut + m})` and the product of its marginals is at most `β`. -/
def CoordinateBetaMixingLe {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (m : ℕ) (Z : Ω → Euc n) (μ : Measure Ω) (β : ℝ) : Prop :=
  ∀ cut : ℕ, 1 ≤ cut → cut + m < n →
    let L : Ω → Euc n := fun ω => WithLp.toLp 2 (fun i : Fin n => if i.val < cut then Z ω i else 0)
    let R : Ω → Euc n := fun ω => WithLp.toLp 2 (fun i : Fin n => if cut + m ≤ i.val then Z ω i else 0)
    ∀ A : Set (Euc n × Euc n), MeasurableSet A →
      |((μ.map (fun ω => (L ω, R ω))).real A) -
       (((μ.map L).prod (μ.map R)).real A)| ≤ β

/-- Blockwise total-variation mixing bound: each block `U_j` (`j ≥ 1`) has total-variation
distance at most `β` from independence with the past blocks `(U_0, ..., U_{j-1})`. -/
def BlockwiseBetaMixingLe {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (n K : ℕ) (U : Fin K → Ω → Euc n) (β : ℝ) : Prop :=
  ∀ (j : Fin K), 1 ≤ j.val →
    let Upast : Ω → (Fin j.val → Euc n) := fun ω i => U ⟨i.val, lt_trans i.isLt j.isLt⟩ ω
    let Ucurr : Ω → Euc n := U j
    ∀ A : Set ((Fin j.val → Euc n) × Euc n), MeasurableSet A →
      |((μ.map (fun ω => (Upast ω, Ucurr ω))).real A) -
       (((μ.map Upast).prod (μ.map Ucurr)).real A)| ≤ β

/-- Cited input: Berbee's (1979, Sec. 4.2) coupling lemma, applied inductively to `K` blocks
whose block-to-past total-variation distances are bounded by `β`. -/
def BerbeeCitedInput.{u, v} : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n K : ℕ) (U : Fin K → Ω → Euc n) (β : ℝ),
    (∀ j, Measurable (U j)) → 0 ≤ β →
    BlockwiseBetaMixingLe μ n K U β →
    Nonempty (BerbeeBlockCoupling.{u, v} μ n K U β)

/-- Coordinate $\beta$-mixing at gap length `m` implies blockwise $\beta$-mixing for
contiguous blocks of length `B` separated by gaps of length `m`. -/
theorem coordinateBetaMixing_to_blockwise {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (B m K : ℕ) (hB : 1 ≤ B) {Z : Ω → Euc n} (hZm : Measurable Z)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ℝ} (hβ : 0 ≤ β)
    (hBeta : CoordinateBetaMixingLe m Z μ β) :
    BlockwiseBetaMixingLe μ n K (fun j ω => blockRestrict B m j.val (Z ω)) β := by
  intro j hj Upast Ucurr A hA
  let cut : ℕ := j.val * (B + m) - m
  have hLen : B + m ≤ j.val * (B + m) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (B + m) hj
  have hCutAdd : cut + m = j.val * (B + m) := by dsimp [cut]; omega
  have hCut1 : 1 ≤ cut := by dsimp [cut]; omega
  by_cases hCutLt : cut + m < n
  · let maskL : Euc n → Euc n :=
      fun z => WithLp.toLp 2 (fun i : Fin n => if i.val < cut then z i else 0)
    let maskR : Euc n → Euc n :=
      fun z => WithLp.toLp 2 (fun i : Fin n => if cut + m ≤ i.val then z i else 0)
    have hmaskL_m : Measurable maskL := by
      refine ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp (continuous_pi fun i => ?_)).measurable
      by_cases hi : i.val < cut
      · simp only [hi, if_true]; exact PiLp.continuous_apply 2 _ i
      · simp only [hi, if_false]; exact continuous_const
    have hmaskR_m : Measurable maskR := by
      refine ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp (continuous_pi fun i => ?_)).measurable
      by_cases hi : cut + m ≤ i.val
      · simp only [hi, if_true]; exact PiLp.continuous_apply 2 _ i
      · simp only [hi, if_false]; exact continuous_const
    let L : Ω → Euc n := fun ω => maskL (Z ω)
    let R : Ω → Euc n := fun ω => maskR (Z ω)
    have hLm : Measurable L := hmaskL_m.comp hZm
    have hRm : Measurable R := hmaskR_m.comp hZm
    let φ₁ : Euc n → (Fin j.val → Euc n) := fun z i => blockRestrict B m i.val z
    let φ₂ : Euc n → Euc n := blockRestrict B m j.val
    have hφ₁m : Measurable φ₁ :=
      measurable_pi_iff.mpr fun (i : Fin j.val) => measurable_blockRestrict B m i.val
    have hφ₂m : Measurable φ₂ := measurable_blockRestrict B m j.val
    have hPast_eq : (fun ω => φ₁ (L ω)) = Upast := by
      funext ω i
      ext idx
      dsimp [φ₁, Upast, L, maskL, blockRestrict]
      by_cases hidx : i.val * (B + m) ≤ idx.val ∧ idx.val < i.val * (B + m) + B
      · have hil : i.val + 1 ≤ j.val := Nat.succ_le_of_lt i.isLt
        have hmul := Nat.mul_le_mul_right (B + m) hil
        rw [Nat.add_mul, one_mul] at hmul
        have hlt : idx.val < cut := by omega
        simp only [hidx, hlt, ite_true]
      · simp only [hidx, ite_false]
    have hCurr_eq : (fun ω => φ₂ (R ω)) = Ucurr := by
      funext ω
      ext idx
      dsimp [φ₂, Ucurr, R, maskR, blockRestrict]
      by_cases hidx : j.val * (B + m) ≤ idx.val ∧ idx.val < j.val * (B + m) + B
      · have hge : cut + m ≤ idx.val := by omega
        simp only [hidx, hge, ite_true]
      · simp only [hidx, ite_false]
    let φ : Euc n × Euc n → (Fin j.val → Euc n) × Euc n := Prod.map φ₁ φ₂
    have hφm : Measurable φ := hφ₁m.prodMap hφ₂m
    have hJoint : μ.map (fun ω => (Upast ω, Ucurr ω)) = (μ.map (fun ω => (L ω, R ω))).map φ := by
      rw [Measure.map_map hφm (hLm.prodMk hRm)]
      congr 1
      funext ω
      change (Upast ω, Ucurr ω) = (φ₁ (L ω), φ₂ (R ω))
      rw [← congrFun hPast_eq ω, ← congrFun hCurr_eq ω]
    have hProd : (μ.map Upast).prod (μ.map Ucurr) = ((μ.map L).prod (μ.map R)).map φ := by
      have : IsProbabilityMeasure (μ.map L) :=
        ⟨by rw [Measure.map_apply hLm MeasurableSet.univ]; exact measure_univ⟩
      have : IsProbabilityMeasure (μ.map R) :=
        ⟨by rw [Measure.map_apply hRm MeasurableSet.univ]; exact measure_univ⟩
      dsimp [φ]
      rw [← Measure.map_prod_map (μ.map L) (μ.map R) hφ₁m hφ₂m,
        Measure.map_map hφ₁m hLm, Measure.map_map hφ₂m hRm]
      have h1 : φ₁ ∘ L = Upast := hPast_eq
      have h2 : φ₂ ∘ R = Ucurr := hCurr_eq
      rw [h1, h2]
    rw [hJoint, hProd]
    have hA' : MeasurableSet (φ ⁻¹' A) := hφm hA
    rw [measureReal_def, Measure.map_apply hφm hA,
      measureReal_def, Measure.map_apply hφm hA]
    exact hBeta cut hCut1 hCutLt (φ ⁻¹' A) hA'
  · -- When `cut + m ≥ n`, `Ucurr` is identically `0`, so joint law equals product law!
    have hUcurr0 : Ucurr = fun _ => (0 : Euc n) := by
      funext ω
      ext idx
      dsimp [Ucurr, blockRestrict]
      have hnot : ¬ (j.val * (B + m) ≤ idx.val ∧ idx.val < j.val * (B + m) + B) := by omega
      simp only [hnot, ite_false, PiLp.zero_apply]
    have hUpast_m : Measurable Upast :=
      measurable_pi_iff.mpr fun (i : Fin j.val) => (measurable_blockRestrict B m i.val).comp hZm
    have hUcurr_map : μ.map Ucurr = Measure.dirac (0 : Euc n) := by
      rw [hUcurr0, Measure.map_const, measure_univ, one_smul]
    have hJoint_eq : μ.map (fun ω => (Upast ω, Ucurr ω)) = (μ.map Upast).prod (μ.map Ucurr) := by
      rw [hUcurr_map, hUcurr0]
      have : IsProbabilityMeasure (μ.map Upast) :=
        ⟨by rw [Measure.map_apply hUpast_m MeasurableSet.univ]; exact measure_univ⟩
      ext s hs
      rw [Measure.map_apply (hUpast_m.prodMk measurable_const) hs,
        Measure.prod_apply hs]
      simp_rw [Measure.dirac_apply' _ (measurable_prodMk_left hs)]
      have hset : (fun x : Fin j.val → Euc n => (Prod.mk x ⁻¹' s).indicator (1 : Euc n → ℝ≥0∞) (0 : Euc n)) =
          ((fun x : Fin j.val → Euc n => (x, (0 : Euc n))) ⁻¹' s).indicator 1 := by
        ext x
        by_cases hx : (x, (0 : Euc n)) ∈ s <;> simp [Set.indicator, hx]
      have hs0 : MeasurableSet ((fun x : Fin j.val → Euc n => (x, (0 : Euc n))) ⁻¹' s) :=
        (measurable_id.prodMk measurable_const) hs
      rw [hset, lintegral_indicator_one hs0, Measure.map_apply hUpast_m hs0]
      rfl
    rw [hJoint_eq, sub_self, abs_zero]
    exact hβ

/-- **Theorem 5(b) ($\beta$-Mixing Barrier — Exact Form):**
Derives block centering from ambient centering, invokes Berbee's (1979) coupling lemma directly
from the printed coordinate $\beta$-mixing hypothesis `CoordinateBetaMixingLe`, and derives
rank-`B_n` block self-couplings from `Theorem1CitedInputs`. -/
theorem theorem_5b_beta_mixing_barrier_from_l2.{u, v} {s K1 K2 K3 : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hK1 : 0 < K1) (hK2 : 0 < K2) (hK3 : 0 < K3)
    (P : ∀ n, Measure (Euc n)) [∀ n, IsProbabilityMeasure (P n)]
    (hUnit : ∀ n, 1 ≤ n → ∀ᵐ x ∂(P n), ‖x‖ = 1)
    (Ω : ℕ → Type u) [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Z : ∀ n, Ω n → Euc n) (hZm : ∀ n, Measurable (Z n))
    (mSeq BSeq : ℕ → ℕ) (βSeq : ℕ → ℝ)
    (hB_ge1 : ∀ n, 1 ≤ BSeq n)
    (hβ_nonneg : ∀ n, 0 ≤ βSeq n)
    (hmB_lim : Tendsto (fun n : ℕ => (mSeq n : ℝ) / (BSeq n : ℝ)) atTop (𝓝 0))
    (hBn_lim : Tendsto (fun n : ℕ => (BSeq n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hMix_lim : Tendsto (fun n : ℕ => ((n : ℝ) / (BSeq n : ℝ)) * βSeq n) atTop (𝓝 0))
    (hW2_seq : ∃ εw : ℕ → ℝ, Tendsto εw atTop (𝓝 0) ∧
      ∀ n, 1 ≤ n → 0 ≤ εw n ∧ HasW2SqLe (P n) ((μ n).map (Z n)) (εw n))
    (hBounded : ∀ n, 1 ≤ n → ∀ᵐ ω ∂(μ n), ∀ i : Fin n, |Z n ω i| ≤ K3 / Real.sqrt (n : ℝ))
    (hMean : ∀ n, (∫ ω, Z n ω ∂(μ n)) = 0)
    (hCoord2 : ∀ n, 1 ≤ n → ∀ i : Fin n,
      Integrable (fun ω => (Z n ω i) ^ 2) (μ n) ∧ (∫ ω, (Z n ω i) ^ 2 ∂(μ n)) ≤ K1 / (n : ℝ))
    (hCoord4 : ∀ n, 1 ≤ n → ∀ i : Fin n,
      Integrable (fun ω => (Z n ω i) ^ 4) (μ n) ∧ (∫ ω, (Z n ω i) ^ 4 ∂(μ n)) ≤ K2 / (n : ℝ) ^ 2)
    (hBeta : ∀ n, CoordinateBetaMixingLe (mSeq n) (Z n) (μ n) (βSeq n))
    (hBerbeeCited : BerbeeCitedInput.{u, v})
    (hT1 : Theorem1CitedInputs) :
    ∀ η > 0, ∀ᶠ n : ℕ in atTop, conflictRate n s (P n) ≤ gaussianRate s + η := by
  refine theorem_5b_beta_mixing_barrier hs0 hs1 hK1 hK2 hK3 P hUnit Ω μ Z hZm mSeq BSeq βSeq
    hB_ge1 hβ_nonneg hmB_lim hBn_lim hMix_lim hW2_seq hBounded ?_ hCoord2 hCoord4 ?_ ?_
  · intro n K j
    have hn : 1 ≤ n := by
      by_contra! h
      have h0 : n = 0 := by omega
      have hK : K = 0 := by dsimp [K]; simp [h0]
      exact (Fin.elim0 (Fin.cast hK j) : False)
    exact blockRestrict_integral_eq_zero
      (integrable_euclidean_of_coord_sq (hZm n) (fun i => (hCoord2 n hn i).1))
      (hMean n) (BSeq n) (mSeq n) j.1
  · intro n K
    exact Classical.choice (hBerbeeCited (Ω n) (μ n) n K
      (fun j ω => blockRestrict (BSeq n) (mSeq n) j.1 (Z n ω)) (βSeq n)
      (fun j => (measurable_blockRestrict (BSeq n) (mSeq n) j.1).comp (hZm n))
      (hβ_nonneg n)
      (coordinateBetaMixing_to_blockwise (BSeq n) (mSeq n) K (hB_ge1 n) (hZm n) (hβ_nonneg n) (hBeta n)))
  · intro n K r hr0 hr1 j
    have hn : 1 ≤ n := by
      by_contra! h
      have h0 : n = 0 := by omega
      have hK : K = 0 := by dsimp [K]; simp [h0]
      exact (Fin.elim0 (Fin.cast hK j) : False)
    exact blockRestrict_coupling_of_theorem1 (hZm n) (hMean n) (fun i => (hCoord2 n hn i).1)
      (BSeq n) (mSeq n) j.1 hr0 hr1 hT1

open Lean in
run_cmd do
  for name in #[``blockRestrict_mem_subspace_le, ``blockRestrict_coupling_of_theorem1,
      ``theorem_5a_m_dependent_barrier_from_l2, ``coordinateBetaMixing_to_blockwise,
      ``theorem_5b_beta_mixing_barrier_from_l2] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.SphericalCodeEntropyBarriers
