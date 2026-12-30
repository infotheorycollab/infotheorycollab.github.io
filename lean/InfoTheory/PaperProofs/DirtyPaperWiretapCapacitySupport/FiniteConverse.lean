import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.PositiveStateConverse
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.StateFreeGap
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.ZeroCapacity

/-! A unified scalar finite-block bound for all regimes in Theorem 2. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

/-- The explicit scalar converse bound in nats in the regimes where
the manuscript states a finite bound. -/
noncomputable def finiteConverseValue (P Q A B : ℝ) : ℝ :=
  if B ≤ A ∨ P = 0 then 0
  else if Q = 0 then wiretapRate A B P
  else scalarValue P Q A B

variable {n : ℕ} {P Q A B : ℝ} {M Ω : Type*}
  [MeasurableSpace M] [MeasurableSpace Ω] [Fintype M] [MeasurableSingletonClass M]

/-- The finite-block scalar bound for any finite message distribution
under the actual randomized-encoder block observations. -/
theorem finite_outputInformation_le (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {m : Ω → M} {S X NY NZ : Ω → Fin n → ℝ}
    (hm : Measurable m) (hS : Measurable S) (hX : Measurable X)
    (hNY : Measurable NY) (hNZ : Measurable NZ) (hInd : m ⟂ᵢ[μ] S)
    (hY : (fun ω => (m ω, X ω + S ω)) ⟂ᵢ[μ] NY)
    (hZ : (fun ω => (m ω, X ω + S ω)) ⟂ᵢ[μ] NZ)
    (hState : μ.map S = RdpFisherWassersteinLaw.heatNoise n Q)
    (hBob : μ.map NY = RdpFisherWassersteinLaw.heatNoise n A)
    (hEve : μ.map NZ = RdpFisherWassersteinLaw.heatNoise n B)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hregime : 0 < A ∨ B ≤ A ∨ P = 0)
    (hInt : Integrable (fun ω => blockPower (X ω)) μ)
    (hPower : (∫ ω, blockPower (X ω) ∂μ) / n ≤ P) :
    ((blockMutualInformation (μ.map (fun ω => (m ω, X ω + S ω + NY ω)))).toReal -
      (blockMutualInformation (μ.map (fun ω => (m ω, X ω + S ω + NZ ω)))).toReal) / n ≤
      finiteConverseValue P Q A B := by
  by_cases hzero : B ≤ A ∨ P = 0
  · rw [finiteConverseValue, if_pos hzero]
    rcases hzero with hBA | hp
    · exact normalized_outputInformation_difference_nonpos μ hm (hX.add hS) hNY hNZ
        hY hZ hBob hEve hB hBA
    · have hpow := hp ▸ hPower
      have hb := messageInformation_eq_zero_of_zero_power μ hm hS hInd hInt hpow hn A
      rw [noisyMessageLaw_eq_map μ (T := fun ω => X ω + S ω) hm (hX.add hS)
        hNY hY hBob] at hb
      rw [hb, ENNReal.toReal_zero, zero_sub]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ENNReal.toReal_nonneg)
        (Nat.cast_nonneg n)
  rw [finiteConverseValue, if_neg hzero]
  have hA := hregime.resolve_right hzero
  have hAB : A < B := lt_of_not_ge (fun h => hzero (Or.inl h))
  rcases eq_or_lt_of_le hQ with hq | hq
  · subst Q
    rw [if_pos rfl]
    have hs := zeroState_ae μ hS hState
    have hXY : (fun ω => (m ω, X ω)) ⟂ᵢ[μ] NY := hY.congr
      (hs.mono fun ω hw => by simp only [hw, add_zero]) Filter.EventuallyEq.rfl
    have hXZ : (fun ω => (m ω, X ω)) ⟂ᵢ[μ] NZ := hZ.congr
      (hs.mono fun ω hw => by simp only [hw, add_zero]) Filter.EventuallyEq.rfl
    have hy : μ.map (fun ω => (m ω, X ω + S ω + NY ω)) =
        μ.map (fun ω => (m ω, X ω + NY ω)) :=
      Measure.map_congr (hs.mono fun ω hw => by simp only [hw, add_zero])
    have hz : μ.map (fun ω => (m ω, X ω + S ω + NZ ω)) =
        μ.map (fun ω => (m ω, X ω + NZ ω)) :=
      Measure.map_congr (hs.mono fun ω hw => by simp only [hw, add_zero])
    rw [hy,hz]
    exact stateFree_outputInformation_le hI hn μ hm hX hNY hNZ hXY hXZ
      hBob hEve hA hAB hInt hPower
  · rw [if_neg hq.ne']
    exact positiveState_outputInformation_le hI hn μ hm hS hX hNY hNZ hInd.symm
      hY hZ hState hBob hEve hP hq hA hAB hInt hPower

/-- The finite-regime bound checked on an actual Gaussian block code. -/
theorem GaussianWiretapBlockCode.finite_informationGap
    (hI : GuoShamaiVerdu2005FiniteVectorIMMSE) (c : GaussianWiretapBlockCode n P Q A B)
    (hn : 0 < n) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hB : 0 ≤ B)
    (hregime : 0 < A ∨ B ≤ A ∨ P = 0) :
    c.informationGap ≤ finiteConverseValue P Q A B := by
  by_cases hzero : B ≤ A ∨ P = 0
  · rw [finiteConverseValue, if_pos hzero]
    exact c.informationGap_nonpos hn hB hzero
  · rw [finiteConverseValue, if_neg hzero]
    have hA := hregime.resolve_right hzero
    have hAB : A < B := lt_of_not_ge (fun h => hzero (Or.inl h))
    rcases eq_or_lt_of_le hQ with hq | hq
    · subst Q
      rw [if_pos rfl]
      exact c.stateFree_informationGap hI hn hA hAB
    · rw [if_neg hq.ne']
      exact c.positiveState_informationGap hI hn hP hq hA hAB

/-- The explicit scalar bound on operational rate equivocation in bits. -/
theorem finite_equivocationRate_le (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    (c : ∀ n, GaussianWiretapBlockCode n P Q A B) (R Re : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hregime : 0 < A ∨ B ≤ A ∨ P = 0)
    (hRate : Tendsto (fun n => (c n).rate) atTop (𝓝 R))
    (herr : Tendsto (fun n => (c n).error) atTop (𝓝 0))
    (hRe : Re ≤ liminf (fun n => (c n).equivocation) atTop) :
    Re ≤ finiteConverseValue P Q A B / Real.log 2 := by
  apply equivocationRate_le_of_informationGap c R Re _ hRate herr hRe
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  exact (c n).finite_informationGap hI hn hP hQ hB hregime

/-- The weak secrecy converse with the printed message-count lower bound. -/
theorem finite_weakRate_le (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    (c : ∀ n, GaussianWiretapBlockCode n P Q A B) (R : ℝ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hregime : 0 < A ∨ B ≤ A ∨ P = 0)
    (hSize : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((n : ℝ) * R) ≤ (((c n).extraMessages + 1 : ℕ) : ℝ))
    (herr : Tendsto (fun n => (c n).error) atTop (𝓝 0))
    (hleak : Tendsto (fun n => (c n).leakage) atTop (𝓝 0)) :
    R ≤ finiteConverseValue P Q A B / Real.log 2 := by
  have hRate : ∀ᶠ n in atTop, R ≤ (c n).rate := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hSize] with n hn hnSize
    exact ((c n).messageCount_ge_iff hn R).mp hnSize
  apply weakRate_le_of_informationGap c R _ hRate herr hleak
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  exact (c n).finite_informationGap hI hn hP hQ hB hregime

/-- Both operational secrecy capacities are bounded by the finite scalar
formula converted to bits per channel use. -/
theorem finite_secrecy_capacities_le (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hregime : 0 < A ∨ B ≤ A ∨ P = 0) :
    (⨆ r : {r : ℝ // WeaklySecretlyAchievable P Q A B r}, ENNReal.ofReal r.val) ≤
      ENNReal.ofReal (finiteConverseValue P Q A B / Real.log 2) ∧
    (⨆ r : {r : ℝ // StronglySecretlyAchievable P Q A B r}, ENNReal.ofReal r.val) ≤
      ENNReal.ofReal (finiteConverseValue P Q A B / Real.log 2) := by
  have hw (r : ℝ) (hr : WeaklySecretlyAchievable P Q A B r) :
      ENNReal.ofReal r ≤ ENNReal.ofReal (finiteConverseValue P Q A B / Real.log 2) := by
    obtain ⟨_, c, hsize, herr, hleak⟩ := hr
    exact ENNReal.ofReal_le_ofReal (finite_weakRate_le hI c r hP hQ hB hregime hsize herr hleak)
  refine ⟨iSup_le (fun r => hw r.val r.property), iSup_le (fun r => ?_)⟩
  obtain ⟨hr, c, hsize, herr, hleak, _⟩ := r.property
  exact hw r.val ⟨hr, c, hsize, herr, hleak⟩

open Lean in
run_cmd do
  for result in #[``finite_outputInformation_le, ``GaussianWiretapBlockCode.finite_informationGap,
      ``finite_equivocationRate_le, ``finite_weakRate_le, ``finite_secrecy_capacities_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
