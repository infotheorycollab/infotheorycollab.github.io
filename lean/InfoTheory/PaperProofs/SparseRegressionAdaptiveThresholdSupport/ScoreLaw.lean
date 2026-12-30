import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Rotation

/-! Proposition 1(a): the exact conditional Gaussian representation of the true scores. -/

open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

open InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

variable {n p : ℕ}

/-- `(X_S, z/σ)` from one draw. -/
def trueColumns (σ : ℝ) (S : Finset (Fin p)) (ω : Sample n p) : (Fin n → S → ℝ) × (Fin n → ℝ) :=
  (fun i j => ω.1 i j.1, fun i => ω.2 i / σ)

theorem restrict_stdPi (S : Finset (Fin p)) :
    MeasurePreserving (fun (x : Fin p → ℝ) (j : S) => x j.1) (stdPi (Fin p)) (stdPi S) := by
  classical
  have hm : Measurable (fun (x : Fin p → ℝ) (j : S) => x j.1) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply j.1
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let s' : Fin p → Set ℝ := fun j => if h : j ∈ S then s ⟨j, h⟩ else Set.univ
  have he : (fun (x : Fin p → ℝ) (j : S) => x j.1) ⁻¹' (Set.univ.pi s) = Set.univ.pi s' := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, s']
    constructor
    · intro h j
      by_cases hj : j ∈ S
      · simpa [hj] using h ⟨j, hj⟩
      · simp [hj]
    · intro h j
      simpa [j.2] using h j.1
  rw [he, Measure.pi_pi, ← prod_subset (subset_univ S) (fun j _ hj => by simp [s', hj]),
    ← prod_coe_sort S (fun j => gaussianReal 0 1 (s' j))]
  refine prod_congr rfl fun j _ => ?_
  simp [s', j.2]

theorem noise_standardize {σ : ℝ} (hσ : 0 < σ) :
    MeasurePreserving (fun (z : Obs n) i => z i / σ) (noiseMeasure n σ) (gaussianRows n) := by
  have hm : Measurable (fun (z : Obs n) (i : Fin n) => z i / σ) := by fun_prop
  refine ⟨hm, ?_⟩
  unfold noiseMeasure
  have hm1 : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → Obs n) := by fun_prop
  rw [Measure.map_map hm hm1]
  have h := Measure.pi_map_pi (μ := fun _ : Fin n => gaussianReal 0 (σ^2).toNNReal)
    (f := fun _ (x : ℝ) => x / σ) (fun _ => by fun_prop)
  have h1 : (gaussianReal 0 (σ^2).toNNReal).map (fun x => x / σ) = gaussianReal 0 1 := by
    rw [gaussianReal_map_div_const]
    congr 1
    · simp
    · ext
      simp only [NNReal.coe_div, Real.coe_toNNReal _ (sq_nonneg σ), NNReal.coe_one]
      exact div_self (by positivity)
  simp_rw [h1] at h
  exact h

theorem trueColumns_preserving {σ : ℝ} (hσ : 0 < σ) (S : Finset (Fin p)) :
    MeasurePreserving (trueColumns (n := n) σ S) (regressionMeasure n p σ)
      ((Measure.pi fun _ : Fin n => stdPi S).prod (gaussianRows n)) := by
  have h1 := measurePreserving_pi (fun _ : Fin n => stdPi (Fin p)) (fun _ : Fin n => stdPi S)
    (fun _ => restrict_stdPi S)
  exact h1.prod (noise_standardize hσ)

/-- `y/√K` coordinatewise. -/
def scaledObservation (σ : ℝ) (S : Finset (Fin p)) (ω : Sample n p) : Fin n → ℝ :=
  fun i => observation S ω i / √((S.card : ℝ) + σ^2)

/-- The independent standard normal vector of Proposition 1(a). -/
def scoreNoise (σ : ℝ) (S : Finset (Fin p)) (ω : Sample n p) : S → ℝ :=
  directionScores (scaledObservation σ S ω) fun i j =>
    ω.1 i j.1 - (observation S ω i + √((S.card : ℝ) + σ^2) * (ω.2 i / σ)) /
      (√((S.card : ℝ) + σ^2) * (√((S.card : ℝ) + σ^2) + σ))

theorem observation_apply (S : Finset (Fin p)) (ω : Sample n p) (i : Fin n) :
    observation S ω i = ∑ j ∈ S, ω.1 i j + ω.2 i := by
  simp [observation, designApply, Matrix.mulVec, dotProduct, regressionIndicator]

/-- The pair `(y/√K, g)` consists of independent standard normal coordinates. -/
theorem score_joint_law {σ : ℝ} (hσ : 0 < σ) (hn : 0 < n) (S : Finset (Fin p)) :
    MeasurePreserving (fun ω : Sample n p => (scaledObservation σ S ω, scoreNoise σ S ω))
      (regressionMeasure n p σ) ((gaussianRows n).prod (stdPi S)) := by
  classical
  set q := √((S.card : ℝ) + σ^2) with hqdef
  have hq : 0 < q := sqrt_pos.mpr (by positivity)
  have hqq : q^2 = Fintype.card S + σ^2 := by
    rw [hqdef, sq_sqrt (by positivity), Fintype.card_coe]
  have h1 := trueColumns_preserving (n := n) hσ S
  have h2 := joinColumn_preserving (n := n) (J := S)
  have h3 := measurePreserving_pi (fun _ : Fin n => stdPi (Option S)) (fun _ : Fin n => stdPi (Option S))
    (fun _ => rowRotate_preserving hσ hq hqq)
  have h4 := splitColumn_preserving (n := n) (J := S)
  have h5 := direction_independent (J := S) hn
  have h := h5.comp (h4.comp (h3.comp (h2.comp h1)))
  convert h using 1
  funext ω
  have hobs (i : Fin n) : σ * (ω.2 i / σ) + ∑ j : S, ω.1 i j.1 = observation S ω i := by
    rw [observation_apply, sum_coe_sort S (fun j => ω.1 i j)]
    field_simp
    ring
  have e1 : scaledObservation σ S ω = fun i =>
      rowRotate σ q (joinColumn (trueColumns σ S ω) i) none := by
    funext i
    simp only [scaledObservation, rowRotate, joinColumn, trueColumns]
    rw [hobs i]
  refine Prod.ext e1 ?_
  change scoreNoise σ S ω = directionScores (fun i => rowRotate σ q (joinColumn (trueColumns σ S ω) i) none)
    (fun i j => rowRotate σ q (joinColumn (trueColumns σ S ω) i) (some j))
  rw [← e1]
  unfold scoreNoise
  congr 1
  funext i j
  simp only [rowRotate, joinColumn, trueColumns]
  rw [hobs i]

theorem rowEnergy_scaledObservation {σ : ℝ} (S : Finset (Fin p)) (ω : Sample n p)
    (hK : 0 < (S.card : ℝ) + σ^2) :
    rowEnergy (scaledObservation σ S ω) = ‖observation S ω‖^2 / ((S.card : ℝ) + σ^2) := by
  unfold rowEnergy scaledObservation
  simp only [div_pow, sq_sqrt hK.le]
  rw [← sum_div, EuclideanSpace.real_norm_sq_eq]

private theorem score_algebra {q σ : ℝ} (hq : 0 < q) (hσ : 0 < σ) (h : 0 < q - σ) (x A B : ℝ) :
    x = A/q^2 + ((x - (A + q/σ*B)/(q*(q+σ))) -
      (1-σ/q)*((A-B)/((q-σ)*(q+σ)) - (A + q/σ*B)/(q*(q+σ)))) := by
  have h2 : q + σ ≠ 0 := by positivity
  have h3 : q - σ ≠ 0 := h.ne'
  field_simp
  ring

/-- The exact identity `X_jᵀ y = ‖y‖²/K + ‖y‖ (g_j - (1 - σ/√K) ḡ)` for `y ≠ 0`. -/
theorem score_identity {σ : ℝ} (hσ : 0 < σ) {S : Finset (Fin p)} (hS : 0 < S.card) (ω : Sample n p)
    (hy : observation S ω ≠ 0) (j : S) :
    columnScore ω.1 (observation S ω) j.1 =
      ‖observation S ω‖^2 / ((S.card : ℝ) + σ^2) + ‖observation S ω‖ *
        (scoreNoise σ S ω j - (1 - σ/√((S.card : ℝ) + σ^2)) *
          ((S.card : ℝ)⁻¹ * ∑ i, scoreNoise σ S ω i)) := by
  have hkR : (0:ℝ) < S.card := by exact_mod_cast hS
  have hK : 0 < (S.card : ℝ) + σ^2 := by positivity
  set q := √((S.card : ℝ) + σ^2) with hqdef
  have hq : 0 < q := sqrt_pos.mpr hK
  have hqq : q^2 = S.card + σ^2 := sq_sqrt hK.le
  set y := observation S ω with hydef
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set B : ℝ := ∑ i, ω.2 i * y i with hB
  set c : ℝ := (‖y‖^2 + q/σ * B) / (q*(q+σ)) with hc
  -- the unit direction is `y/‖y‖`
  have hdir (i : Fin n) : scaledObservation σ S ω i / √(rowEnergy (scaledObservation σ S ω)) = y i / ‖y‖ := by
    rw [rowEnergy_scaledObservation S ω hK, ← hydef, sqrt_div (sq_nonneg _), sqrt_sq hyn.le]
    unfold scaledObservation
    rw [← hydef, ← hqdef]
    field_simp
  have hnsq : ∑ i, y i * y i = ‖y‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; exact sum_congr rfl fun i _ => (sq _).symm
  have hg (m : S) : ‖y‖ * scoreNoise σ S ω m = columnScore ω.1 y m.1 - c := by
    unfold scoreNoise directionScores
    simp only [hdir]
    rw [← hydef, ← hqdef, mul_sum]
    have e1 : ∀ i, ‖y‖ * ((ω.1 i m.1 - (y i + q * (ω.2 i / σ)) / (q*(q+σ))) * (y i / ‖y‖)) =
        ω.1 i m.1 * y i - (y i * y i + q/σ * (ω.2 i * y i)) / (q*(q+σ)) := by
      intro i; field_simp
    rw [sum_congr rfl fun i _ => e1 i, sum_sub_distrib, ← sum_div, sum_add_distrib, ← mul_sum, hnsq]
    rfl
  have hsum : ∑ m : S, columnScore ω.1 y m.1 = ‖y‖^2 - B := by
    unfold columnScore
    rw [sum_comm, ← hnsq, hB, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul, sum_coe_sort S (fun m => ω.1 i m)]
    have := observation_apply S ω i
    rw [← hydef] at this
    rw [show ∑ m ∈ S, ω.1 i m = y i - ω.2 i by linarith]
    ring
  have hbar : ‖y‖ * ((S.card : ℝ)⁻¹ * ∑ i, scoreNoise σ S ω i) = (‖y‖^2 - B)/S.card - c := by
    rw [show ‖y‖ * ((S.card : ℝ)⁻¹ * ∑ i, scoreNoise σ S ω i) =
      (S.card : ℝ)⁻¹ * ∑ i, ‖y‖ * scoreNoise σ S ω i by rw [← mul_sum]; ring]
    simp only [hg]
    rw [sum_sub_distrib, hsum, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    field_simp
  have e2 : ‖y‖ * (scoreNoise σ S ω j - (1 - σ/q) * ((S.card : ℝ)⁻¹ * ∑ i, scoreNoise σ S ω i)) =
      (columnScore ω.1 y j.1 - c) - (1 - σ/q) * ((‖y‖^2 - B)/S.card - c) := by
    rw [mul_sub, hg, ← hbar]; ring
  rw [e2, hc, ← hqq]
  have hk2 : (S.card : ℝ) = (q-σ)*(q+σ) := by nlinarith
  have hqσ : 0 < q - σ := by
    have : 0 < (q-σ)*(q+σ) := by rw [← hk2]; exact hkR
    exact (pos_iff_pos_of_mul_pos this).mpr (add_pos hq hσ)
  rw [hk2]
  exact score_algebra hq hσ hqσ _ _ _

theorem observation_ne_zero_ae {σ : ℝ} (hσ : 0 < σ) (hn : 0 < n) (S : Finset (Fin p)) :
    ∀ᵐ ω ∂(regressionMeasure n p σ), observation S ω ≠ 0 := by
  have h1 := (measurePreserving_fst (μ := gaussianRows n) (ν := stdPi S)).comp (score_joint_law hσ hn S)
  have h2 := h1.quasiMeasurePreserving.ae (rowEnergy_ne_zero_ae hn)
  filter_upwards [h2] with ω hω h0
  apply hω
  have : scaledObservation σ S ω = 0 := by
    funext i
    change observation S ω i / _ = 0
    rw [h0]
    exact zero_div _
  change rowEnergy (scaledObservation σ S ω) = 0
  rw [this]
  exact sum_eq_zero fun i _ => zero_pow two_ne_zero

/-- Proposition 1(a). The explicit vector `g = scoreNoise σ S` of the proof,
`g = ‖y‖⁻¹ M⁻¹ (X_Sᵀ y - (‖y‖²/K) 1)`, has independent standard normal coordinates and is
independent of `y` (the joint law of `(y, g)` is a product), and almost surely the printed
representation of every `W_j` holds, with `K = k + σ²`. -/
theorem conditional_score_factorization {k : ℕ} {σ : ℝ} (hσ : 0 < σ) (hn : 0 < n) (hk : 0 < k)
    {S : Finset (Fin p)} (hS : S.card = k) :
    Measurable (scoreNoise (n := n) σ S) ∧
      (regressionMeasure n p σ).map (fun ω => (observation S ω, scoreNoise σ S ω)) =
        ((regressionMeasure n p σ).map (observation S)).prod (Measure.pi fun _ : S => gaussianReal 0 1) ∧
      ∀ᵐ ω ∂(regressionMeasure n p σ), ∀ j : S,
        initialScore k S ω j.1 = ‖observation S ω‖^2 / (((k:ℝ) + σ^2) * √((n:ℝ)*k)) +
          ‖observation S ω‖ / √((n:ℝ)*k) *
            (scoreNoise σ S ω j - (1 - σ/√((k:ℝ) + σ^2)) * ((k:ℝ)⁻¹ * ∑ i, scoreNoise σ S ω i)) := by
  have hlaw := score_joint_law (n := n) hσ hn S
  have hgm : Measurable (scoreNoise (n := n) σ S) := measurable_snd.comp hlaw.measurable
  have hum : Measurable (scaledObservation (n := n) σ S) := measurable_fst.comp hlaw.measurable
  refine ⟨hgm, ?_, ?_⟩
  · -- `y = √K · u` is a function of the first coordinate
    have hK : 0 < (S.card : ℝ) + σ^2 := by positivity
    let ψ : (Fin n → ℝ) → Obs n := fun u => WithLp.toLp 2 fun i => √((S.card : ℝ) + σ^2) * u i
    have hψ : Measurable ψ := by fun_prop
    have hrec (ω : Sample n p) : observation S ω = ψ (scaledObservation σ S ω) := by
      ext i
      simp only [ψ, scaledObservation]
      field_simp
    have h1 : (fun ω : Sample n p => (observation S ω, scoreNoise σ S ω)) =
        (Prod.map ψ id) ∘ fun ω => (scaledObservation σ S ω, scoreNoise σ S ω) := by
      funext ω; exact Prod.ext (hrec ω) rfl
    have hu : (regressionMeasure n p σ).map (scaledObservation σ S) = gaussianRows n := by
      have h := (measurePreserving_fst (μ := gaussianRows n) (ν := stdPi S)).comp hlaw
      exact h.map_eq
    have h2 : (regressionMeasure n p σ).map (observation S) = (gaussianRows n).map ψ := by
      rw [← hu, Measure.map_map hψ hum]
      congr 1
      funext ω; exact hrec ω
    rw [h1, ← Measure.map_map (hψ.prodMap measurable_id) hlaw.measurable, hlaw.map_eq, h2,
      ← Measure.map_prod_map _ _ hψ measurable_id, Measure.map_id]
  · filter_upwards [observation_ne_zero_ae hσ hn S] with ω hω j
    have h := score_identity hσ (by rw [hS]; exact hk) ω hω j
    rw [hS] at h
    unfold initialScore
    rw [h]
    have hnk : 0 < √((n:ℝ)*k) := sqrt_pos.mpr (by positivity)
    field_simp

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
