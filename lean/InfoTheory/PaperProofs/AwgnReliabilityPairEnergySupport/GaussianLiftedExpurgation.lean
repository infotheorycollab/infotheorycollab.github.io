import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianExpurgation
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianBinaryTesting
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianMaximumLikelihood
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianVoronoi
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.GaussianTailThreshold
import InfoTheory.Known.Certificates.AwgnReliabilityLowRate
import InfoTheory.PaperProofs.AwgnReliabilityFinite

/-! Lifting a power-ball code to a sphere after finite expurgation. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

open InfoTheory InfoTheory.Known.GaussianChannel InfoTheory.Problems.AwgnReliabilityLowRate

/-- Add one coordinate to place a vector on an energy sphere, preserving all
its original coordinates. -/
def gaussianSphereLift {n : ℕ} (E : ℝ) (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc x (Real.sqrt (E - sqNorm x))

theorem sqNorm_gaussianSphereLift {n : ℕ} {E : ℝ} {x : Fin n → ℝ} (hE : sqNorm x ≤ E) :
    sqNorm (gaussianSphereLift E x) = E := by
  unfold sqNorm gaussianSphereLift
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [Real.sq_sqrt (sub_nonneg.mpr hE)]
  unfold sqNorm
  ring

theorem sqDist_le_gaussianSphereLift {n : ℕ} (E : ℝ) (x y : Fin n → ℝ) :
    sqDist x y ≤ sqDist (gaussianSphereLift E x) (gaussianSphereLift E y) := by
  unfold sqDist gaussianSphereLift
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Each lifted pair in an expurgated almost-optimal code satisfies the
binary testing tail bound at the original average error up to the prescribed
optimization tolerance. -/
theorem binary_test_expurgated_lift {n : ℕ} {R P : ℝ} (hn : 2 ≤ n) (hR : 0 < R)
    (hP : 0 < P) (ε : ℝ) (hε : 0 < ε) :
    ∃ (L : ℕ) (xtilde : Fin L → Fin (n + 1) → ℝ),
      (Mn n R + 1) / 2 ≤ L ∧
      (∀ i, sqNorm (xtilde i) = (n : ℝ) * P) ∧
      ∀ i j : Fin L, i ≠ j →
        Q_tail (Real.sqrt (sqDist (xtilde i) (xtilde j)) / 2) ≤
          2 * ((awgnMinError n (Mn n R) P).toReal + ε) := by
  let M := Mn n R
  let p := awgnMinError n M P
  have hM : 1 ≤ M := by
    exact (InfoTheory.PaperProofs.AwgnReliabilityFinite.two_le_ceil_exp (by omega : 1 ≤ n) hR).trans' (by decide)
  have hpFin : p ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (InfoTheory.Known.Certificates.AwgnReliabilityLowRate.awgnMinError_le_one hP.le hM)
  have hlt : p < ENNReal.ofReal (p.toReal + ε) := by
    calc
      p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hpFin).symm
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ hε)
  obtain ⟨_, ⟨C, hPower, rfl⟩, herr⟩ := sInf_lt_iff.mp hlt
  have hAvg : (awgnAvgErrorProb C 1).toReal ≤ p.toReal + ε :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) herr.le
  obtain ⟨L, e, D, hL, hEnc, hEach⟩ := awgn_exists_half_subcode hM C
  let xtilde (i : Fin L) := gaussianSphereLift ((n : ℝ) * P) (D.encoder i)
  refine ⟨L, xtilde, hL, fun i => sqNorm_gaussianSphereLift ?_, ?_⟩
  · rw [hEnc]
    exact hPower (e i)
  · intro i j hij
    have hOld := awgn_pair_conditional_error_ge_gaussian_tail D hij
    have hTemp : Q_tail (Real.sqrt (sqDist (D.encoder i) (D.encoder j)) / 2) ≤
        2 * (p.toReal + ε) := by
      linarith [hEach i, hEach j]
    refine (measureReal_mono (μ := gaussianReal 0 1) (Ici_subset_Ici.mpr ?_)).trans hTemp
    exact div_le_div_of_nonneg_right
      (Real.sqrt_le_sqrt (sqDist_le_gaussianSphereLift _ _ _)) (by norm_num)

/-- Lifting a power-ball code to an energy sphere leaves each conditional
error unchanged when the decoder ignores the new coordinate. -/
theorem awgn_code_lift_preserves_error {n M : ℕ} (C : AwgnCode n M) (N E : ℝ)
    (hPower : ∀ i, sqNorm (C.encoder i) ≤ E) :
    ∃ D : AwgnCode (n + 1) M,
      D.encoder = gaussianSphereLift E ∘ C.encoder ∧
      (∀ i, sqNorm (D.encoder i) = E) ∧
      (∀ i, awgnErrorProb D N i = awgnErrorProb C N i) ∧
      awgnAvgErrorProb D N = awgnAvgErrorProb C N := by
  let π (z : Fin (n + 1) → ℝ) (j : Fin n) := z j.castSucc
  have hπ : MeasurePreserving π (awgnNoise (n + 1) N) (awgnNoise n N) := by
    have hSplit := measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => gaussianReal 0 N.toNNReal) (Fin.last n)
    have hDrop := (measurePreserving_snd (μ := gaussianReal 0 N.toNNReal)
      (ν := awgnNoise n N)).comp hSplit
    change MeasurePreserving (fun z j => z ((Fin.last n).succAbove j))
      (awgnNoise (n + 1) N) (awgnNoise n N) at hDrop
    simpa only [π, Fin.succAbove_last] using hDrop
  let D : AwgnCode (n + 1) M :=
    ⟨gaussianSphereLift E ∘ C.encoder, C.decoder ∘ π, C.measurable_decoder.comp hπ.measurable⟩
  have hErr (i : Fin M) : awgnErrorProb D N i = awgnErrorProb C N i := by
    let A : Set (Fin n → ℝ) := {z | C.decoder (C.encoder i + z) ≠ i}
    have hA : MeasurableSet A :=
      (measurableSet_error C i).preimage (measurable_const_add (C.encoder i))
    have hPre : {z | D.decoder (D.encoder i + z) ≠ i} = π ⁻¹' A := by
      ext z
      have hAdd : π (D.encoder i + z) = C.encoder i + π z := by
        ext j
        simp only [π, D, Function.comp_apply, Pi.add_apply, gaussianSphereLift, Fin.snoc_castSucc]
      change (C.decoder (π (D.encoder i + z)) ≠ i) ↔
        (C.decoder (C.encoder i + π z) ≠ i)
      rw [hAdd]
    unfold awgnErrorProb
    rw [hPre]
    exact hπ.measure_preimage hA.nullMeasurableSet
  refine ⟨D, rfl, fun i => sqNorm_gaussianSphereLift (hPower i), hErr, ?_⟩
  unfold awgnAvgErrorProb
  simp only [hErr]

/-- A separated spherical code has at most one word in the truncated
antipodal cap. The cutoff is expressed as an inner product. -/
theorem antipodal_shell_subsingleton {n L : ℕ} (v : Fin L → Fin n → ℝ)
    (hUnit : ∀ j, OnUnitSphere (v j)) {d : ℝ}
    (hSep : ∀ j k, j ≠ k → innerProd (v j) (v k) ≤ 1 - d)
    (u : Fin n → ℝ) (hu : OnUnitSphere u) :
    Set.Subsingleton {j : Fin L | innerProd u (v j) < -1 + d / 4} := by
  have hDist (j : Fin L) : sqDist (v j) (-u) = 2 + 2 * innerProd u (v j) := by
    have hNorm : sqNorm (-u) = 1 := by
      have h := show sqNorm u = 1 from hu
      simpa [sqNorm, Pi.neg_apply] using h
    have hInner : innerProd (v j) (-u) = -innerProd u (v j) := by
      rw [innerProd_comm (v j)]
      unfold innerProd
      simp_rw [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    rw [sqDist_eq_expand, hNorm, hInner, show sqNorm (v j) = 1 from hUnit j]
    ring
  intro j hj k hk
  by_contra hne
  have hTriangle : sqDist (v j) (v k) ≤
      2 * sqDist (v j) (-u) + 2 * sqDist (v k) (-u) := by
    unfold sqDist
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    simp only [Pi.neg_apply]
    nlinarith only [sq_nonneg (v j i + v k i + 2 * u i)]
  have hLower : 2 * d ≤ sqDist (v j) (v k) := by
    rw [sqDist_eq_expand, show sqNorm (v j) = 1 from hUnit j,
      show sqNorm (v k) = 1 from hUnit k]
    linarith only [hSep j k hne]
  rw [hDist j, hDist k] at hTriangle
  change innerProd u (v j) < -1 + d / 4 at hj
  change innerProd u (v k) < -1 + d / 4 at hk
  linarith only [hTriangle, hLower, hj, hk]

/-- A power-ball code whose average error meets a Gaussian tail threshold
gives an equal-energy ML half-subcode with uniform conditional-error and
separation bounds. -/
theorem awgn_lifted_ml_half_code {n M : ℕ} (hM : 1 ≤ M) (C : AwgnCode n M)
    {E a : ℝ} (hPower : ∀ i, sqNorm (C.encoder i) ≤ E) (ha : 0 < a)
    (hTail : 2 * (awgnAvgErrorProb C 1).toReal ≤ Q_tail a) :
    ∃ (L : ℕ) (D : AwgnCode (n + 1) L),
      (M + 1) / 2 ≤ L ∧ L ≤ M ∧ (∀ i, sqNorm (D.encoder i) = E) ∧
      (∀ i, (awgnErrorProb D 1 i).toReal ≤ 2 * (awgnAvgErrorProb C 1).toReal) ∧
      (∀ i j, i ≠ j → 4 * a ^ 2 ≤ sqDist (D.encoder i) (D.encoder j)) ∧
      (∀ z j, awgnBlockLLR 1 1 (D.encoder j) z ≤
        awgnBlockLLR 1 1 (D.encoder (D.decoder z)) z) := by
  let p := (awgnAvgErrorProb C 1).toReal
  obtain ⟨D₀, _, hNorm₀, _, hAvg₀⟩ := awgn_code_lift_preserves_error C 1 E hPower
  obtain ⟨D₁, hEnc₁, hMax₁⟩ := exists_awgn_likelihood_maximizing_code hM D₀.encoder
  have hPe : PeML D₀.encoder ≤ (awgnAvgErrorProb D₀ 1).toReal :=
    ENNReal.toReal_mono (awgnAvgErrorProb_ne_top hM D₀ 1)
      (sInf_le ⟨D₀.decoder, D₀.measurable_decoder, rfl⟩)
  have hAvg₁ : (awgnAvgErrorProb D₁ 1).toReal ≤ p := by
    rw [← awgn_maximizing_code_optimal hM D₁ hMax₁, hEnc₁]
    simpa only [p, hAvg₀] using hPe
  let f (i : Fin M) := (awgnErrorProb D₁ 1 i).toReal
  have hSum : (∑ i, f i) ≤ (M : ℝ) * p := by
    have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    have hMean : (∑ i, f i) = (M : ℝ) * (awgnAvgErrorProb D₁ 1).toReal := by
      rw [awgnAvgErrorProb_toReal]
      dsimp [f]
      rw [← mul_assoc, mul_one_div_cancel hMne, one_mul]
    exact hMean.le.trans (mul_le_mul_of_nonneg_left hAvg₁ (by positivity))
  obtain ⟨L, e, hCard, hEach⟩ :=
    exists_half_indices_le_twice_average f (fun _ => ENNReal.toReal_nonneg)
      (by dsimp [p]; positivity) hSum
  have hL : 1 ≤ L := by omega
  obtain ⟨D₂, hEnc₂, hErr₂⟩ := awgn_restrict_code hL D₁ e
  have hEach₂ (i : Fin L) : (awgnErrorProb D₂ 1 i).toReal ≤ 2 * p := by
    have hFin := ne_top_of_le_ne_top ENNReal.one_ne_top (awgnErrorProb_le_one D₁ 1 (e i))
    exact (ENNReal.toReal_mono hFin (hErr₂ i)).trans (hEach i)
  have hDist (i j : Fin L) (hij : i ≠ j) : 4 * a ^ 2 ≤ sqDist (D₂.encoder i) (D₂.encoder j) := by
    have hPair := awgn_pair_conditional_error_ge_gaussian_tail D₂ hij
    have hTail₂ : Q_tail (Real.sqrt (sqDist (D₂.encoder i) (D₂.encoder j)) / 2) ≤ Q_tail a := by
      change 2 * p ≤ Q_tail a at hTail
      linarith only [hPair, hEach₂ i, hEach₂ j, hTail]
    have hs := Q_tail_strictAnti.le_iff_ge.mp hTail₂
    have hd := Real.sq_sqrt (sqDist_nonneg (D₂.encoder i) (D₂.encoder j))
    nlinarith only [hd, mul_nonneg (show 0 ≤ Real.sqrt (sqDist (D₂.encoder i) (D₂.encoder j)) -
      2 * a by linarith) (show 0 ≤ Real.sqrt (sqDist (D₂.encoder i) (D₂.encoder j)) + 2 * a by positivity)]
  obtain ⟨D, hEnc, hMax⟩ := exists_awgn_likelihood_maximizing_code hL D₂.encoder
  have hDistinct (i j : Fin L) (hij : i ≠ j) : 0 < sqDist (D.encoder i) (D.encoder j) := by
    rw [hEnc]
    exact (by positivity : 0 < 4 * a ^ 2).trans_le (hDist i j hij)
  have hLUpper : L ≤ M := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding e
  refine ⟨L, D, hCard, hLUpper, ?_, ?_, ?_, hMax⟩
  · intro i
    simp only [hEnc, hEnc₂, hEnc₁, Function.comp_apply, hNorm₀]
  · intro i
    exact (awgn_maximizing_distinct_subcode_error_le D₁ D e
      (hEnc.trans hEnc₂) hDistinct hMax₁ hMax i).trans (hEach i)
  · intro i j hij
    simpa only [hEnc] using hDist i j hij

/-- If a spherical code has more than twice its ambient dimension in
codewords, some pair has squared distance strictly below twice the energy. -/
theorem gaussian_spherical_rankin_pair {m L : ℕ} (hm : 1 ≤ m) (hL : 2 * m < L)
    (x : Fin L → Fin m → ℝ) {E : ℝ} (hE : 0 < E) (hPower : ∀ i, sqNorm (x i) = E) :
    ∃ i j, i ≠ j ∧ sqDist (x i) (x j) < 2 * E := by
  let r := Real.sqrt E
  let v (i : Fin L) (k : Fin m) := x i k / r
  have hr : 0 < r := Real.sqrt_pos.mpr hE
  have hr₂ : r ^ 2 = E := Real.sq_sqrt hE.le
  have hUnit (i : Fin L) : OnUnitSphere (v i) := by
    change sqNorm (v i) = 1
    unfold sqNorm v
    simp_rw [div_pow, ← Finset.sum_div, hr₂, show (∑ k, x i k ^ 2) = E from hPower i]
    exact div_self hE.ne'
  by_contra! hPairs
  apply hL.not_ge (lemma1_rankin_2m m hm L v hUnit ?_)
  intro i j hij
  have hd := hPairs i j hij
  rw [sqDist_eq_expand, hPower i, hPower j] at hd
  have hip : innerProd (x i) (x j) ≤ 0 := by linarith only [hd]
  have hScale : innerProd (v i) (v j) = innerProd (x i) (x j) / E := by
    unfold innerProd v
    simp_rw [div_mul_div_comm, ← Finset.sum_div, ← pow_two, hr₂]
  rw [hScale]
  exact div_nonpos_of_nonpos_of_nonneg hip hE.le

/-- A fixed positive rate eventually gives more than twice the lifted
ambient dimension even after retaining only half of the messages. -/
theorem awgn_half_count_eventually_gt_twice_dimension {R : ℝ} (hR : 0 < R) :
    ∀ᶠ n : ℕ in atTop, 2 * (n + 1) < (Mn n R + 1) / 2 := by
  have hScale : Tendsto (fun n : ℕ => (n : ℝ) * R) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hR
  have hGrow := (Real.tendsto_exp_div_pow_atTop 1).comp hScale
  filter_upwards [hGrow.eventually_gt_atTop (8 / R), eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn₁
  change 8 / R < Real.exp ((n : ℝ) * R) / (((n : ℝ) * R) ^ (1 : ℕ)) at hn
  rw [pow_one] at hn
  have hDiv := (lt_div_iff₀ (mul_pos (by linarith) hR)).mp hn
  rw [show (8 / R) * ((n : ℝ) * R) = (n : ℝ) * 8 by
    field_simp [hR.ne'] <;> ring] at hDiv
  have hCount : (4 * (n + 1 : ℕ) : ℝ) < Mn n R := calc
    _ ≤ (n : ℝ) * 8 := by push_cast; linarith only [hn']
    _ < Real.exp ((n : ℝ) * R) := hDiv
    _ ≤ _ := Nat.le_ceil _
  have hCount' : 4 * (n + 1) < Mn n R := by exact_mod_cast hCount
  omega

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
