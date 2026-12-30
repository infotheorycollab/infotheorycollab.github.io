import InfoTheory.PaperProofs.EnvelopeUniversalRedundancySupport.Words
import InfoTheory.PaperProofs.EnvelopeUniversalRedundancySupport.ScalarPoisson
import Mathlib.Probability.Distributions.Binomial

/-! Lower bound for the fixed-length redundancy by a sum of scalar Poisson redundancies. -/

open MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace InfoTheory.PaperProofs.EnvelopeUniversalRedundancy

/-- The scalar redundancy of `n` Bernoulli observations with success probability at most `F`. -/
noncomputable def binomialRedundancy (n : ℕ) (F : ℝ) : ℝ≥0∞ :=
  ⨅ Q : {Q : Measure ℕ // IsProbabilityMeasure Q},
    ⨆ p : {p : I // (p : ℝ) ≤ F}, klDiv Bin(n, p.val) Q.val

/-- Smoothing a coding law on the counts. -/
theorem exists_smoothed (Q : Measure ℕ) [IsProbabilityMeasure Q] {w : ℝ} (hw : 0 ≤ w)
    (hw1 : w ≤ 1) : ∃ Q' : Measure ℕ, IsProbabilityMeasure Q' ∧
      (∀ k, (1 - w) * Q.real {k} ≤ Q'.real {k}) ∧
      ∀ k : ℕ, w * (1 / (((k : ℝ) + 1) * (k + 2))) ≤ Q'.real {k} := by
  obtain ⟨N, hN, hNk⟩ := exists_smoothing
  obtain ⟨Q', hQ', h⟩ := exists_measure_of_hasSum
    (fun k => (1 - w) * Q.real {k} + w * N.real {k})
    (fun k => add_nonneg (mul_nonneg (by linarith) measureReal_nonneg)
      (mul_nonneg hw measureReal_nonneg))
    (by
      have := ((hasSum_real_singleton Q).mul_left (1 - w)).add
        ((hasSum_real_singleton N).mul_left w)
      simpa using this)
  refine ⟨Q', hQ', fun k => ?_, fun k => ?_⟩
  · rw [h k]
    linarith [mul_nonneg hw (measureReal_nonneg (μ := N) (s := {k}))]
  · rw [h k, ← hNk k]
    linarith [mul_nonneg (sub_nonneg.mpr hw1) (measureReal_nonneg (μ := Q) (s := {k}))]

theorem binomial_isBinomialLaw (n : ℕ) (p : I) : IsBinomialLaw n (p : ℝ) Bin(n, p) := by
  intro k
  rw [binomial_real_singleton]

/-- The error made when one rare letter is compared with a Poisson count. -/
noncomputable def rareError (n : ℕ) (F : ℝ) : ℝ :=
  4 * F + F * Real.log (1 / F) + 2 * F * Real.log (n + 2)

theorem poissonRedundancy_le_binomialRedundancy (n : ℕ) {F : ℝ} (hF : 0 < F) (hF1 : F ≤ 1 / 2) :
    poissonRedundancy (n * F.toNNReal) ≤
      binomialRedundancy n F + ENNReal.ofReal (rareError n F) := by
  unfold binomialRedundancy
  rw [ENNReal.iInf_add]
  refine le_iInf fun Q => ?_
  obtain ⟨Q, hQ⟩ := Q
  obtain ⟨Q', hQ', h1, h2⟩ := exists_smoothed Q hF.le (by linarith)
  refine (iInf_le _ ⟨Q', hQ'⟩).trans (iSup_le fun x => ?_)
  obtain ⟨x, hx⟩ := x
  have hxF : (x : ℝ) ≤ n * F := by
    have : (x : ℝ) ≤ ((n * F.toNNReal : ℝ≥0) : ℝ) := by exact_mod_cast hx
    push_cast at this
    rwa [Real.coe_toNNReal F hF.le] at this
  obtain ⟨p, hp0, hpF, hpx⟩ : ∃ p : ℝ, 0 ≤ p ∧ p ≤ F ∧ (x : ℝ) = n * p := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨0, le_rfl, hF.le, ?_⟩
      simp only [Nat.cast_zero, zero_mul] at hxF ⊢
      exact le_antisymm hxF x.2
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      refine ⟨x / n, by positivity, ?_, by field_simp⟩
      rw [div_le_iff₀ hn']
      linarith
  have hxp : x = n * p.toNNReal := by
    apply NNReal.coe_injective
    push_cast
    rw [Real.coe_toNNReal p hp0, hpx]
  have hB := binomial_isBinomialLaw n ⟨p, hp0, by linarith⟩
  have k1 := klDiv_poisson_le_binomial hp0 (by linarith) hF hB h2
  have k2 := klDiv_le_add_log_inv Bin(n, ⟨p, hp0, by linarith⟩) Q Q' (c := 1 - F)
    (by linarith) (by linarith) h1
  have k3 : klDiv Bin(n, ⟨p, hp0, by linarith⟩) Q ≤
      ⨆ p : {p : I // (p : ℝ) ≤ F}, klDiv Bin(n, p.val) Q :=
    le_iSup (fun p : {p : I // (p : ℝ) ≤ F} => klDiv Bin(n, p.val) Q)
      ⟨⟨p, hp0, by linarith⟩, hpF⟩
  have hl1 : 0 ≤ Real.log (1 / F) := Real.log_nonneg (by rw [le_div_iff₀ hF]; linarith)
  have hl2 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hl3 : 0 ≤ Real.log (1 / (1 - F)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hl4 : Real.log (1 / (1 - F)) ≤ 2 * F := by
    have hF' : 0 < 1 - F := by linarith
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one hF'.ne', div_le_iff₀ hF']
    nlinarith
  subst hxp
  refine k1.trans ((add_le_add_left (k2.trans (add_le_add_left k3 _)) _).trans ?_)
  rw [add_assoc, ← ENNReal.ofReal_add hl3 (by positivity)]
  gcongr
  unfold rareError
  have : p * (Real.log (1 / F) + 2 * Real.log (n + 2)) ≤
      F * (Real.log (1 / F) + 2 * Real.log (n + 2)) :=
    mul_le_mul_of_nonneg_right hpF (by positivity)
  linarith

/-- The envelope truncated to the letters `0, ..., l`. -/
noncomputable def truncEnvelope (f : ℕ → ℝ≥0∞) (l j : ℕ) : ℝ≥0∞ := if j ≤ l then f j else 0

/-- Move mass `φ` from the letter `0` to the unused letter `l + 1`. -/
private theorem exists_split (f : ℕ → ℝ≥0∞) (h0 : 1 ≤ f 0) (l : ℕ)
    (hs : ∑ j ∈ Finset.range (l + 1), f (j + 1) ≤ 1) (P : PMF ℕ)
    (hP : P ∈ envelopeClass (truncEnvelope f l)) (φ : ℝ≥0∞) (hφ : φ ≤ f (l + 1)) :
    ∃ P' ∈ envelopeClass (truncEnvelope f (l + 1)),
      P'.map (fun j => if j = l + 1 then 0 else j) = P ∧ P' (l + 1) = φ := by
  classical
  have hz (j : ℕ) (hj : l < j) : P j = 0 := by
    have := hP j
    unfold truncEnvelope at this
    rw [if_neg (by omega)] at this
    exact le_antisymm this zero_le
  have hφt : φ ≠ ∞ := ne_top_of_le_ne_top
    (ne_top_of_le_ne_top (ENNReal.one_ne_top)
      ((Finset.single_le_sum (f := fun j => f (j + 1)) (fun _ _ => zero_le)
        (Finset.mem_range.mpr (Nat.lt_succ_self l))).trans hs)) hφ
  have hP0 : φ ≤ P 0 := by
    have h1 : (1 : ℝ≥0∞) = P 0 + ∑ j ∈ Finset.range l, P (j + 1) := by
      rw [← P.tsum_coe, tsum_eq_zero_add' ENNReal.summable, tsum_eq_sum (s := Finset.range l)]
      intro j hj
      exact hz _ (by have := Finset.mem_range.not.mp hj; omega)
    have h2 : ∑ j ∈ Finset.range l, P (j + 1) ≤ ∑ j ∈ Finset.range l, f (j + 1) := by
      refine Finset.sum_le_sum fun j hj => (hP (j + 1)).trans ?_
      unfold truncEnvelope
      split_ifs <;> simp
    rw [Finset.sum_range_succ] at hs
    have hfin : ∑ j ∈ Finset.range l, f (j + 1) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hs)
    have h3 : ∑ j ∈ Finset.range l, f (j + 1) + φ ≤ ∑ j ∈ Finset.range l, f (j + 1) + P 0 := by
      calc _ ≤ ∑ j ∈ Finset.range l, f (j + 1) + f (l + 1) := by gcongr
        _ ≤ 1 := hs
        _ = P 0 + ∑ j ∈ Finset.range l, P (j + 1) := h1
        _ ≤ P 0 + ∑ j ∈ Finset.range l, f (j + 1) := by gcongr
        _ = _ := add_comm _ _
    exact (ENNReal.add_le_add_iff_left hfin).mp h3
  let q : ℕ → ℝ≥0∞ := fun j => if j = 0 then P 0 - φ else if j = l + 1 then φ else P j
  have hq0 : q 0 = P 0 - φ := by simp [q]
  have hql : q (l + 1) = φ := by simp [q]
  have hqo (j : ℕ) (h1 : j ≠ 0) (h2 : j ≠ l + 1) : q j = P j := by simp [q, h1, h2]
  have hqz (j : ℕ) (hj : l + 1 < j) : q j = 0 := by
    rw [hqo j (by omega) (by omega), hz j (by omega)]
  have hsum : ∑' j, q j = 1 := by
    rw [tsum_eq_sum (s := Finset.range (l + 2)) (fun j hj => hqz j (by
      have := Finset.mem_range.not.mp hj; omega)), Finset.sum_range_succ, Finset.sum_range_succ',
      hq0, hql]
    have h1 : (1 : ℝ≥0∞) = P 0 + ∑ j ∈ Finset.range l, P (j + 1) := by
      rw [← P.tsum_coe, tsum_eq_zero_add' ENNReal.summable, tsum_eq_sum (s := Finset.range l)]
      intro j hj
      exact hz _ (by have := Finset.mem_range.not.mp hj; omega)
    rw [Finset.sum_congr rfl (fun j hj => hqo (j + 1) (by omega) (by
      have := Finset.mem_range.mp hj; omega)), h1, add_assoc, tsub_add_cancel_of_le hP0, add_comm]
  let P' : PMF ℕ := ⟨q, hsum ▸ ENNReal.summable.hasSum⟩
  have hPq (j : ℕ) : P' j = q j := rfl
  refine ⟨P', fun j => ?_, ?_, by rw [hPq, hql]⟩
  · rw [hPq]
    unfold truncEnvelope
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [hq0, if_pos (by omega)]
      exact tsub_le_self.trans ((P.coe_le_one 0).trans h0)
    by_cases hjl : j = l + 1
    · rw [hjl, hql, if_pos le_rfl]; exact hφ
    rw [hqo j (by omega) hjl]
    by_cases hj2 : j ≤ l
    · have := hP j
      unfold truncEnvelope at this
      rw [if_pos hj2] at this
      rwa [if_pos (by omega)]
    · rw [hz j (by omega)]; exact zero_le
  · ext i
    rw [PMF.map_apply]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [tsum_eq_sum (s := {0, l + 1})]
      · rw [Finset.sum_pair (by omega)]
        simp only [hPq, hq0, hql, if_true, ite_self]
        exact tsub_add_cancel_of_le hP0
      · intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rw [if_neg]
        rw [if_neg hj.2]
        exact fun h => hj.1 h.symm
    · by_cases hil : i = l + 1
      · rw [hz i (by omega)]
        refine ENNReal.tsum_eq_zero.mpr fun j => ?_
        rw [if_neg]
        split_ifs <;> omega
      · rw [tsum_eq_single i]
        · rw [if_pos (by rw [if_neg hil]), hPq, hqo i (by omega) hil]
        · intro j hj
          rw [if_neg]
          split_ifs <;> omega

theorem count_law_eq_binomial (n : ℕ) (P : PMF ℕ) (j : ℕ) (p : I) (h : (P j).toReal = p) :
    (wordMeasure n P).map (fun x => envelopeWordCounts x j) = Bin(n, p) := by
  have : IsProbabilityMeasure ((wordMeasure n P).map fun x => envelopeWordCounts x j) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  refine Measure.ext_of_singleton fun k => ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top Bin(n, p) {k}),
    ← ENNReal.ofReal_toReal (measure_ne_top ((wordMeasure n P).map _) {k}), ← measureReal_def,
    ← measureReal_def, binomial_isBinomialLaw n p k, count_isBinomialLaw n P j k, h]

/-- One more letter adds at least its own binomial redundancy. -/
theorem expectedRedundancy_step (f : ℕ → ℝ≥0∞) (h0 : 1 ≤ f 0) (l n : ℕ)
    (hs : ∑ j ∈ Finset.range (l + 1), f (j + 1) ≤ 1) :
    expectedRedundancy (truncEnvelope f l) n + binomialRedundancy n (f (l + 1)).toReal ≤
      expectedRedundancy (truncEnvelope f (l + 1)) n := by
  classical
  have hft : f (l + 1) ≠ ∞ := ne_top_of_le_ne_top (ENNReal.one_ne_top)
      ((Finset.single_le_sum (f := fun j => f (j + 1)) (fun _ _ => zero_le)
        (Finset.mem_range.mpr (Nat.lt_succ_self l))).trans hs)
  refine le_iInf fun Q => ?_
  obtain ⟨Q, hQ⟩ := Q
  let ψ : ℕ → ℕ := fun j => if j = l + 1 then 0 else j
  let G : (Fin n → ℕ) → (Fin n → ℕ) × ℕ := fun x => (fun i => ψ (x i), envelopeWordCounts x (l + 1))
  have hG : Measurable G := Measurable.of_discrete
  let Θ := envelopeClass (truncEnvelope f l)
  let Φ := {p : I // (p : ℝ) ≤ (f (l + 1)).toReal}
  have hΘ : Nonempty Θ := ⟨⟨PMF.pure 0, fun j => by
    unfold truncEnvelope
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa using h0
    · rw [PMF.pure_apply, if_neg (by omega)]; exact zero_le⟩⟩
  have hΦ : Nonempty Φ := ⟨⟨0, by simp⟩⟩
  have hφ (φ : Φ) : ENNReal.ofReal (φ.val : ℝ) ≤ f (l + 1) :=
    ENNReal.ofReal_le_of_le_toReal φ.property
  choose! L hL1 hL2 hL3 using fun (θ : Θ) (φ : Φ) =>
    exists_split f h0 l hs θ.val θ.property (ENNReal.ofReal (φ.val : ℝ)) (hφ φ)
  have hQG : IsProbabilityMeasure (Q.map G) :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr hQ
  have key := iInf_iSup_klDiv_add_le (Θ := Θ) (Φ := Φ) (fun θ => wordMeasure n θ.val)
    (fun φ => Bin(n, φ.val)) (fun θ φ => (wordMeasure n (L θ φ)).map G)
    (fun θ φ => (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr inferInstance)
    (fun θ φ => by
      rw [Measure.fst, Measure.map_map measurable_fst hG, ← hL2 θ φ, ← wordMeasure_map]
      rfl)
    (fun θ φ => by
      rw [Measure.snd, Measure.map_map measurable_snd hG]
      exact count_law_eq_binomial n (L θ φ) (l + 1) φ.val (by
        rw [hL3 θ φ, ENNReal.toReal_ofReal φ.val.2.1]))
    (Q.map G)
  refine key.trans (iSup_le fun θ => iSup_le fun φ => ?_)
  exact (klDiv_map_le _ _ hG).trans
    (le_iSup (fun P : envelopeClass (truncEnvelope f (l + 1)) => klDiv (wordMeasure n P.val) Q)
      ⟨L θ φ, hL1 θ φ⟩)

theorem sum_binomialRedundancy_le (f : ℕ → ℝ≥0∞) (h0 : 1 ≤ f 0) (hs : ∑' j, f (j + 1) ≤ 1)
    (l n : ℕ) : ∑ j ∈ Finset.range l, binomialRedundancy n (f (j + 1)).toReal ≤
      expectedRedundancy f n := by
  have h (l : ℕ) : ∑ j ∈ Finset.range l, binomialRedundancy n (f (j + 1)).toReal ≤
      expectedRedundancy (truncEnvelope f l) n := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ]
      exact (add_le_add_left ih _).trans (expectedRedundancy_step f h0 l n
        ((ENNReal.sum_le_tsum _).trans hs))
  refine (h l).trans (expectedRedundancy_mono n fun j => ?_)
  unfold truncEnvelope
  split_ifs <;> simp

end InfoTheory.PaperProofs.EnvelopeUniversalRedundancy
