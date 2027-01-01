import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianWzAnalogLaw
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianWzBlockPullback

/-! Continuous Gaussian Wyner--Ziv codes with bounded reconstruction. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory InfoTheory.Bridge Real
open InfoTheory.PaperProofs.CascadeRateDistortion
open scoped NNReal Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Gaussian source coding with decoder side information at a rate above
the Gaussian test-channel rate. The reconstruction has a bound per
coordinate that is independent of the source block length. -/
theorem gaussianWz_exists_continuous_codes (N τ : ℝ≥0) (hτ : 0 < τ) {rate D : ℝ}
    (hRate : (1 / 2 : ℝ) * log2 (1 + (gaussianWzInnovation N : ℝ) / (τ : ℝ)) < rate)
    (hD : (gaussianWzInnovation N : ℝ) * (τ : ℝ) /
          ((gaussianWzInnovation N : ℝ) + (τ : ℝ)) < D) :
    ∃ B ≥ (0 : ℝ), ∃ n₀ : ℕ, ∀ n ≥ n₀,
      let μ := Measure.pi (fun _ : Fin n => gaussianWzAnalogPairLaw N)
      let M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * rate)))
      ∃ (enc : (Fin n → ℝ) → Fin M) (dec : Fin M → (Fin n → ℝ) → (Fin n → ℝ)),
        Measurable enc ∧ (∀ m, Measurable (dec m)) ∧
        (∀ m y i, |dec m y i| ≤ B) ∧
        (∫ z : Fin n → ℝ × ℝ, ∑ i, ((z i).1 -
          dec (enc (fun j => (z j).1)) (fun j => (z j).2) i)^2 ∂μ) / (n : ℝ) ≤ D := by
  let d := (gaussianWzInnovation N : ℝ)
  let D₀ := d * (τ : ℝ) / (d + (τ : ℝ))
  let η (j : ℕ) := 1 / ((j : ℝ) + 1)
  let D₁ (j : ℕ) := (sqrt D₀ + η j)^2 + η j
  have hτ₀ : 0 < (τ : ℝ) := by exact_mod_cast hτ
  have hD₀ : 0 ≤ D₀ := by dsimp only [D₀, d]; positivity
  have hη (j : ℕ) : 0 < η j := by dsimp [η]; positivity
  have hηLim : Tendsto η atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hSquare (a : ℝ) (ha : 0 ≤ a) : Tendsto (fun j => (sqrt a + η j)^2) atTop (𝓝 a) := by
    have h : Tendsto (fun j => (sqrt a + η j)^2) atTop (𝓝 ((sqrt a + 0)^2)) :=
      (tendsto_const_nhds.add hηLim).pow 2
    rwa [add_zero, sq_sqrt ha] at h
  have hD₁ : Tendsto D₁ atTop (𝓝 D₀) := by
    have h : Tendsto D₁ atTop (𝓝 (D₀ + 0)) := (hSquare D₀ hD₀).add hηLim
    rwa [add_zero] at h
  have hDR : Tendsto (fun j => (sqrt (D₁ j) + η j)^2) atTop (𝓝 D₀) := by
    have hRoot : Tendsto (fun j => sqrt (D₁ j)) atTop (𝓝 (sqrt D₀)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hD₁
    have h : Tendsto (fun j => (sqrt (D₁ j) + η j)^2) atTop (𝓝 ((sqrt D₀ + 0)^2)) :=
      (hRoot.add hηLim).pow 2
    rwa [add_zero, sq_sqrt hD₀] at h
  have hPLim : Tendsto (fun j => 1 + (sqrt d + η j)^2 / (τ : ℝ)) atTop (𝓝 (1 + d / (τ : ℝ))) :=
    tendsto_const_nhds.add ((hSquare d (NNReal.coe_nonneg _)).div_const _)
  have hRateLim : Tendsto (fun j => (1 / 2 : ℝ) * log2 (1 + (sqrt d + η j)^2 / (τ : ℝ)))
      atTop (𝓝 ((1 / 2 : ℝ) * log2 (1 + d / (τ : ℝ)))) := by
    have hLog := (Real.continuousAt_log (by positivity : (1 + d / (τ : ℝ)) ≠ 0)).tendsto.comp hPLim
    exact (hLog.div_const (log 2)).const_mul _
  obtain ⟨j, hjD, hjR⟩ := (((tendsto_order.mp hDR).2 D hD).and
    ((tendsto_order.mp hRateLim).2 rate hRate)).exists
  obtain ⟨s, l, N₀, hSrc, hFinite⟩ := gaussianWz_exists_finite_codes N τ hτ (hη j) (hη j) hjR
  let X := GaussianWzGridAlphabet s
  let H := GaussianWzGridAlphabet l × X
  let src := gaussianWzGridValue s
  let reconstruct := gaussianWzFiniteReconstruction N τ s l
  obtain ⟨L, hL⟩ : BddAbove (Set.range fun z : H => |reconstruct z|) := (Set.finite_range _).bddAbove
  let B := max 0 L
  refine ⟨B, le_max_left _ _, N₀ + 1, fun n hn => ?_⟩
  have hn₀ : 0 < n := by omega
  let e (z : ℝ × ℝ) := z.1 - src (gaussianWzGridQuantize s z.1)
  have hSm : Measurable gaussianWzSource := measurable_fst.comp measurable_fst
  have hXL := (cascade_rms_gaussian hSm 1 (gaussianWz_source_side_laws N τ).1).1
  have hEL := hXL.sub (gaussianWzGridValue_memLp hSm s)
  let F (z : (ℝ × ℝ) × ℝ) := (z.1.1, z.1.1 + z.1.2)
  have hF : Measurable F := by unfold F; fun_prop
  have hFP : MeasurePreserving F (gaussianWzScalarLaw N τ) (gaussianWzAnalogPairLaw N) := by
    refine ⟨hF, ?_⟩
    let f (z : ℝ × ℝ) := (z.1, z.1 + z.2)
    have hf : Measurable f := measurable_fst.prodMk (measurable_fst.add measurable_snd)
    change (gaussianWzScalarLaw N τ).map (f ∘ Prod.fst) = _
    rw [← Measure.map_map hf measurable_fst]
    unfold gaussianWzScalarLaw gaussianWzAnalogPairLaw
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have he : Measurable e :=
    measurable_fst.sub ((measurable_of_finite src).comp ((gaussianWzGridQuantize_measurable s).comp measurable_fst))
  have hE : MemLp e 2 (gaussianWzAnalogPairLaw N) := by
    rw [← hFP.map_eq]
    exact (memLp_map_measure_iff he.aestronglyMeasurable hF.aemeasurable).mpr hEL
  have hQuant : (∫ z, (e z)^2 ∂gaussianWzAnalogPairLaw N) ≤ (η j)^2 := by
    have hMeas : AEStronglyMeasurable (fun z => (e z)^2) ((gaussianWzScalarLaw N τ).map F) :=
      (he.pow_const 2).aestronglyMeasurable
    have hPush := integral_map hFP.measurable.aemeasurable hMeas
    rw [hFP.map_eq] at hPush
    rw [hPush]
    have h := pow_le_pow_left₀ (cascade_rms_nonneg _ _) hSrc 2
    unfold cascadeRms at h
    rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at h
  obtain ⟨enc, dec, hCode⟩ := hFinite n (by omega)
  obtain ⟨hEnc, hDec, hBound⟩ := gaussianWz_block_pullback hn₀ (gaussianWzAnalogPairLaw N)
    (gaussianWzFiniteSource N s) (gaussianWzGridQuantize s) (gaussianWzGridQuantize s)
    (gaussianWzGridQuantize_measurable s) (gaussianWzGridQuantize_measurable s) src reconstruct
    (gaussianWzAnalogPair_quantized_law N s) enc dec (hη j).le hE hQuant hCode
  refine ⟨fun x => enc (gaussianWzGridQuantize s ∘ x),
    fun m y => reconstruct ∘ dec m (gaussianWzGridQuantize s ∘ y), hEnc, hDec, fun m y i => ?_, hBound.trans hjD.le⟩
  exact (hL ⟨_, rfl⟩).trans (le_max_right _ _)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
