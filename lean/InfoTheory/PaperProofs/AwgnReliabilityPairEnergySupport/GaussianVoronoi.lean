import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianHalfspace

/-! Voronoi decision regions and their enlargement under constellation scaling. -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

open InfoTheory InfoTheory.Known.GaussianChannel

/-- The closed decision cell in noise coordinates of one indexed codeword. -/
def awgnVoronoiCell {n M : ℕ} (x : Fin M → Fin n → ℝ) (i : Fin M) : Set (Fin n → ℝ) :=
  {z | ∀ j, i ≠ j → innerProd (x j - x i) z ≤ sqDist (x i) (x j) / 2}

theorem measurableSet_awgnVoronoiCell {n M : ℕ} (x : Fin M → Fin n → ℝ) (i : Fin M) :
    MeasurableSet (awgnVoronoiCell x i) := by
  unfold awgnVoronoiCell
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ : i ≠ j =>
    measurableSet_le (continuous_innerProd_right _).measurable measurable_const

/-- The open Euclidean enlargement of a set of noise vectors. -/
def awgnEuclideanEnlargement {n : ℕ} (r : ℝ) (A : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {z | ∃ w ∈ A, Real.sqrt (sqDist z w) < r}

private theorem innerProd_sub_right_le {n : ℕ} (v z w : Fin n → ℝ) :
    innerProd v z - innerProd v w ≤ Real.sqrt (sqNorm v) * Real.sqrt (sqDist z w) := by
  unfold innerProd sqNorm sqDist
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ v (fun k => z k - w k)

/-- If every competitor is at distance at least (2a), scaling a constellation
by (s) adds the open Euclidean ((s-1)a) enlargement to the centered cell. -/
theorem awgn_voronoi_enlargement_subset_scaled {n M : ℕ} (x : Fin M → Fin n → ℝ)
    (i : Fin M) {s a : ℝ} (hs : 1 ≤ s)
    (ha : ∀ j, i ≠ j → a ≤ Real.sqrt (sqDist (x i) (x j)) / 2) :
    awgnEuclideanEnlargement ((s - 1) * a) (awgnVoronoiCell x i) ⊆
      awgnVoronoiCell (fun i k => s * x i k) i := by
  rintro z ⟨w, hw, hz⟩ j hij
  let v := x j - x i
  let d := Real.sqrt (sqDist (x i) (x j))
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = sqDist (x i) (x j) := Real.sq_sqrt (sqDist_nonneg _ _)
  have hnorm : sqNorm v = sqDist (x i) (x j) := by
    unfold sqNorm sqDist v
    exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.sub_apply]; ring
  have hDiff := innerProd_sub_right_le v z w
  rw [hnorm] at hDiff
  have hOld : innerProd v w ≤ sqDist (x i) (x j) / 2 := hw j hij
  have hRadius : d * Real.sqrt (sqDist z w) ≤ (s - 1) * d ^ 2 / 2 := by
    calc
      _ ≤ d * ((s - 1) * a) := mul_le_mul_of_nonneg_left hz.le hd
      _ ≤ d * ((s - 1) * (d / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ha j hij) (by linarith)) hd
      _ = _ := by ring
  have hProj : innerProd v z ≤ s * (sqDist (x i) (x j) / 2) := by
    change innerProd v z - innerProd v w ≤ d * Real.sqrt (sqDist z w) at hDiff
    rw [hd2] at hRadius
    linarith
  change innerProd ((fun k => s * x j k) - (fun k => s * x i k)) z ≤
    sqDist (fun k => s * x i k) (fun k => s * x j k) / 2
  have hL : innerProd ((fun k => s * x j k) - (fun k => s * x i k)) z =
      s * innerProd v z := by
    unfold innerProd v
    simp only [Pi.sub_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hR : sqDist (fun k => s * x i k) (fun k => s * x j k) =
      s ^ 2 * sqDist (x i) (x j) := by
    unfold sqDist
    simp_rw [← mul_sub, mul_pow, ← Finset.mul_sum]
  rw [hL, hR]
  nlinarith [mul_le_mul_of_nonneg_left hProj (zero_le_one.trans hs)]

/-- A nondegenerate Gaussian linear functional places no mass on any
particular level set. -/
theorem awgnRefLaw_innerProd_level_null {n : ℕ} (v : Fin n → ℝ) (hv : 0 < sqNorm v) (t : ℝ) :
    awgnRefLaw n 1 {z | innerProd v z = t} = 0 := by
  have hv' : (sqNorm v).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  letI := nullSingletonClass_gaussianReal (μ := 0) hv'
  change awgnRefLaw n 1 (innerProd v ⁻¹' {t}) = 0
  rw [← Measure.map_apply (continuous_innerProd_right v).measurable (measurableSet_singleton t),
    awgnRefLaw_map_innerProd, measure_singleton]

/-- With distinct codewords, a maximizing decoder's error event agrees almost
everywhere with the complement of the closed centered Voronoi cell. -/
theorem awgn_error_eq_voronoi_compl {n M : ℕ} (C : AwgnCode n M) (i : Fin M)
    (hDistinct : ∀ j, i ≠ j → 0 < sqDist (C.encoder i) (C.encoder j))
    (hMax : ∀ z j, awgnBlockLLR 1 1 (C.encoder j) z ≤
      awgnBlockLLR 1 1 (C.encoder (C.decoder z)) z) :
    (awgnErrorProb C 1 i).toReal = (awgnRefLaw n 1).real (awgnVoronoiCell C.encoder i)ᶜ := by
  let x := C.encoder
  let μ := awgnRefLaw n 1
  have hNoTie : ∀ᵐ z ∂μ, ∀ j, i ≠ j →
      innerProd (x j - x i) z ≠ sqDist (x i) (x j) / 2 := by
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => (h hij).elim
    · have hv : 0 < sqNorm (x j - x i) := by
        have hEq : sqNorm (x j - x i) = sqDist (x i) (x j) := by
          unfold sqNorm sqDist
          exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.sub_apply]; ring
        rw [hEq]
        exact hDistinct j hij
      refine (show ∀ᵐ z ∂μ, innerProd (x j - x i) z ≠ sqDist (x i) (x j) / 2 from ?_).mono
        fun z hz _ => hz
      rw [ae_iff]
      simpa [μ] using awgnRefLaw_innerProd_level_null (x j - x i) hv (sqDist (x i) (x j) / 2)
  change μ.real {z | C.decoder (x i + z) ≠ i} = μ.real (awgnVoronoiCell x i)ᶜ
  unfold Measure.real
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hNoTie] with z hz
  change (C.decoder (x i + z) ≠ i) ↔ (z ∉ awgnVoronoiCell x i)
  constructor
  · intro hErr hCell
    let j := C.decoder (x i + z)
    have hji : i ≠ j := hErr.symm
    have hLower := (awgn_score_le_iff_innerProd_ge (x i) (x j) z).mp (hMax _ i)
    exact hz j hji (le_antisymm (hCell j hji) hLower)
  · intro hCell hDec
    apply hCell
    intro j _
    have hScore := hMax (x i + z) j
    change awgnBlockLLR 1 1 (x j) (x i + z) ≤
      awgnBlockLLR 1 1 (x (C.decoder (x i + z))) (x i + z) at hScore
    rw [hDec] at hScore
    linarith [awgn_score_sub_eq_innerProd (x i) (x j) z]

/-- When the retained words are distinct, removing competitors cannot raise
their ML conditional error. The original indexed code may have repetitions. -/
theorem awgn_maximizing_distinct_subcode_error_le {n M L : ℕ}
    (C : AwgnCode n M) (D : AwgnCode n L)
    (e : Fin L ↪ Fin M) (hEnc : D.encoder = C.encoder ∘ e)
    (hDistinct : ∀ i j, i ≠ j → 0 < sqDist (D.encoder i) (D.encoder j))
    (hC : ∀ z j, awgnBlockLLR 1 1 (C.encoder j) z ≤
      awgnBlockLLR 1 1 (C.encoder (C.decoder z)) z)
    (hD : ∀ z j, awgnBlockLLR 1 1 (D.encoder j) z ≤
      awgnBlockLLR 1 1 (D.encoder (D.decoder z)) z) (i : Fin L) :
    (awgnErrorProb D 1 i).toReal ≤ (awgnErrorProb C 1 (e i)).toReal := by
  have hCell : awgnVoronoiCell C.encoder (e i) ⊆ awgnVoronoiCell D.encoder i := by
    rw [hEnc]
    intro z hz j hij
    exact hz (e j) (e.injective.ne hij)
  have hSubset : (awgnVoronoiCell C.encoder (e i))ᶜ ⊆
      {z | C.decoder (C.encoder (e i) + z) ≠ e i} := by
    intro z hz hDec
    apply hz
    intro j _
    have hScore := hC (C.encoder (e i) + z) j
    rw [hDec] at hScore
    linarith [awgn_score_sub_eq_innerProd (C.encoder (e i)) (C.encoder j) z]
  rw [awgn_error_eq_voronoi_compl D i (hDistinct i) hD]
  change (awgnRefLaw n 1).real (awgnVoronoiCell D.encoder i)ᶜ ≤
    (awgnRefLaw n 1).real {z | C.decoder (C.encoder (e i) + z) ≠ e i}
  exact measureReal_mono ((compl_subset_compl.mpr hCell).trans hSubset) (measure_ne_top _ _)

/-- With distinct codewords, each retained message's ML error can only
decrease when other competitors are removed. -/
theorem awgn_maximizing_subcode_error_le {n M L : ℕ} (C : AwgnCode n M) (D : AwgnCode n L)
    (e : Fin L ↪ Fin M) (hEnc : D.encoder = C.encoder ∘ e)
    (hDistinct : ∀ i j, i ≠ j → 0 < sqDist (C.encoder i) (C.encoder j))
    (hC : ∀ z j, awgnBlockLLR 1 1 (C.encoder j) z ≤
      awgnBlockLLR 1 1 (C.encoder (C.decoder z)) z)
    (hD : ∀ z j, awgnBlockLLR 1 1 (D.encoder j) z ≤
      awgnBlockLLR 1 1 (D.encoder (D.decoder z)) z) (i : Fin L) :
    (awgnErrorProb D 1 i).toReal ≤ (awgnErrorProb C 1 (e i)).toReal := by
  have hDistinctD (j k : Fin L) (hjk : j ≠ k) :
      0 < sqDist (D.encoder j) (D.encoder k) := by
    rw [hEnc]
    exact hDistinct _ _ (e.injective.ne hjk)
  exact awgn_maximizing_distinct_subcode_error_le C D e hEnc hDistinctD hC hD i

/-- The cited Borell--Sudakov--Tsirelson Gaussian enlargement inequality,
written in terms of the upper tail of a halfspace. -/
def GaussianIsoperimetricEnlargement : Prop :=
  ∀ {n : ℕ} (A : Set (Fin n → ℝ)), MeasurableSet A → ∀ {a r : ℝ}, 0 < r →
    (awgnRefLaw n 1).real Aᶜ ≤ Q_tail a →
    (awgnRefLaw n 1).real (awgnEuclideanEnlargement r A)ᶜ ≤ Q_tail (a + r)

/-- A finite-code consequence of Gaussian isoperimetry, with the explicit
initial tail threshold and the nearest-neighbor distance kept in the statement. -/
theorem awgn_scaled_conditional_error_le {n M : ℕ} (hIso : GaussianIsoperimetricEnlargement)
    (C D : AwgnCode n M) (i : Fin M) {s a : ℝ} (hs : 1 < s) (ha : 0 < a)
    (hDist : ∀ j, i ≠ j → a ≤ Real.sqrt (sqDist (C.encoder i) (C.encoder j)) / 2)
    (hEnc : D.encoder = fun j k => s * C.encoder j k)
    (hC : ∀ z j, awgnBlockLLR 1 1 (C.encoder j) z ≤
      awgnBlockLLR 1 1 (C.encoder (C.decoder z)) z)
    (hD : ∀ z j, awgnBlockLLR 1 1 (D.encoder j) z ≤
      awgnBlockLLR 1 1 (D.encoder (D.decoder z)) z)
    (hInitial : (awgnErrorProb C 1 i).toReal ≤ Q_tail a) :
    (awgnErrorProb D 1 i).toReal ≤ Q_tail (s * a) := by
  let A := awgnVoronoiCell C.encoder i
  let r := (s - 1) * a
  have hr : 0 < r := mul_pos (sub_pos.mpr hs) ha
  have hDistinct (j : Fin M) (hij : i ≠ j) : 0 < sqDist (C.encoder i) (C.encoder j) := by
    have h := hDist j hij
    by_contra! h0
    rw [le_antisymm h0 (sqDist_nonneg _ _), Real.sqrt_zero, zero_div] at h
    linarith
  have hDistinctD (j : Fin M) (hij : i ≠ j) : 0 < sqDist (D.encoder i) (D.encoder j) := by
    have hScale : sqDist (D.encoder i) (D.encoder j) =
        s ^ 2 * sqDist (C.encoder i) (C.encoder j) := by
      rw [hEnc]
      unfold sqDist
      simp_rw [← mul_sub, mul_pow, ← Finset.mul_sum]
    rw [hScale]
    exact mul_pos (pow_pos (zero_lt_one.trans hs) 2) (hDistinct j hij)
  have hA : (awgnRefLaw n 1).real Aᶜ ≤ Q_tail a := by
    simpa only [A, ← awgn_error_eq_voronoi_compl C i hDistinct hC] using hInitial
  have hEnlarge : awgnEuclideanEnlargement r A ⊆ awgnVoronoiCell D.encoder i := by
    rw [hEnc]
    exact awgn_voronoi_enlargement_subset_scaled C.encoder i hs.le hDist
  rw [awgn_error_eq_voronoi_compl D i hDistinctD hD]
  refine (measureReal_mono (compl_subset_compl.mpr hEnlarge) (measure_ne_top _ _)).trans ?_
  simpa only [show a + r = s * a by dsimp [r]; ring] using
    hIso A (measurableSet_awgnVoronoiCell C.encoder i) hr hA

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
