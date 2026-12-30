import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.ConverseLimit
import InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptoticsSupport.LowSnr

/-! # The low signal-to-noise ratio capacity law -/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open MeasureTheory Filter Set Asymptotics
open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {W : Sig → Ω → ℝ} {P : Measure Ω}

/-- Non-asymptotic form: for every `η > 0` the capacity is within `η ρ^{3/2}` of the law for all
small `ρ`, uniformly over the noise model and the observation sets. -/
theorem capacity_bounds {η : ℝ} (hη : 0 < η) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {W : Sig → Ω → ℝ} {P : Measure Ω},
      IsWhiteNoise W P → ∀ {S : ℝ → Set ℝ}, (∀ T, MeasurableSet (S T)) → (∀ T, Icc 0 T ⊆ S T) →
      ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
        |capacity W P S ρ - (ρ / 2 - Real.sqrt (transitionCost / 6) * ρ ^ (3 / 2 : ℝ))|
          ≤ η * ρ ^ (3 / 2 : ℝ) := by
  obtain ⟨ρ₁, h₁, H₁⟩ := converse_low_snr hη
  obtain ⟨ρ₂, h₂, H₂⟩ := achievability_low_snr hη
  refine ⟨min ρ₁ ρ₂, lt_min h₁ h₂, ?_⟩
  intro Ω _ W P hW S hS hTS ρ hρ hle
  have hach := H₂ hW hS hTS hρ (hle.trans (min_le_right _ _))
  have hup : ∀ R ∈ {R | Achievable W P S ρ R}, R
      ≤ ρ / 2 - (Real.sqrt (transitionCost / 6) - η) * ρ ^ (3 / 2 : ℝ) := fun R hR =>
    H₁ hW hρ (hle.trans (min_le_left _ _)) hR
  have h1 := le_csSup ⟨_, hup⟩ hach
  have h2 := csSup_le ⟨_, hach⟩ hup
  rw [abs_le]
  unfold capacity
  constructor <;> linarith

/-- **The capacity law.** As the peak signal-to-noise ratio `ρ` tends to zero,
`C(ρ) = ρ / 2 - √(D / 6) ρ^{3/2} + o(ρ^{3/2})` nats per Nyquist interval, where `D` is the least
cost of a bandlimited sign change. The receiver may observe any sets `S T ⊇ [0, T]`. -/
theorem capacity_low_snr (hW : IsWhiteNoise W P) {S : ℝ → Set ℝ} (hS : ∀ T, MeasurableSet (S T))
    (hTS : ∀ T, Icc 0 T ⊆ S T) :
    (fun ρ => capacity W P S ρ
      - (ρ / 2 - Real.sqrt (transitionCost / 6) * ρ ^ (3 / 2 : ℝ))) =o[𝓝[>] 0]
      fun ρ => ρ ^ (3 / 2 : ℝ) := by
  refine isLittleO_iff.2 fun η hη => ?_
  obtain ⟨ρ₀, h0, H⟩ := capacity_bounds hη
  filter_upwards [Ioc_mem_nhdsGT h0] with ρ hρ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hρ.1.le _)]
  exact H hW hS hTS ρ hρ.1 hρ.2

/-- The same law as a limit. -/
theorem tendsto_deficit (hW : IsWhiteNoise W P) {S : ℝ → Set ℝ} (hS : ∀ T, MeasurableSet (S T))
    (hTS : ∀ T, Icc 0 T ⊆ S T) :
    Tendsto (fun ρ => (ρ / 2 - capacity W P S ρ) / ρ ^ (3 / 2 : ℝ)) (𝓝[>] 0)
      (𝓝 (Real.sqrt (transitionCost / 6))) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨ρ₀, h0, H⟩ := capacity_bounds (half_pos hη)
  filter_upwards [Ioc_mem_nhdsGT h0] with ρ hρ
  have h1 := H hW hS hTS ρ hρ.1 hρ.2
  have hp : 0 < ρ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hρ.1 _
  have e : (ρ / 2 - capacity W P S ρ) / ρ ^ (3 / 2 : ℝ) - Real.sqrt (transitionCost / 6)
      = -((capacity W P S ρ - (ρ / 2 - Real.sqrt (transitionCost / 6) * ρ ^ (3 / 2 : ℝ)))
        / ρ ^ (3 / 2 : ℝ)) := by field_simp; ring
  rw [Real.dist_eq, e, abs_neg, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  have : η / 2 * ρ ^ (3 / 2 : ℝ) < η * ρ ^ (3 / 2 : ℝ) := by gcongr; linarith
  linarith

/-- Shannon's low signal-to-noise ratio limit: to first order the peak limit costs nothing. -/
theorem capacity_first_order (hW : IsWhiteNoise W P) {S : ℝ → Set ℝ}
    (hS : ∀ T, MeasurableSet (S T)) (hTS : ∀ T, Icc 0 T ⊆ S T) :
    Tendsto (fun ρ => capacity W P S ρ / ρ) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h1 := tendsto_deficit hW hS hTS
  have h2 : Tendsto (fun ρ : ℝ => Real.sqrt ρ) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have h3 := (h1.mul h2).const_sub (1 / 2)
  rw [mul_zero, sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  have hs : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
  have hs2 : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ.le
  rw [rpow_three_halves hρ.le]
  have e : (ρ / 2 - capacity W P S ρ) / Real.sqrt ρ ^ 3 * Real.sqrt ρ
      = (ρ / 2 - capacity W P S ρ) / Real.sqrt ρ ^ 2 := by field_simp
  rw [e, hs2]
  field_simp
  ring

/-- The energy per nat `ρ / C(ρ)`, normalized by the noise level, exceeds its infimum `2` by
`4 √(D / 6) √ρ` to first order: the approach to the wideband limit is of square-root type. -/
theorem energy_per_nat (hW : IsWhiteNoise W P) {S : ℝ → Set ℝ}
    (hS : ∀ T, MeasurableSet (S T)) (hTS : ∀ T, Icc 0 T ⊆ S T) :
    Tendsto (fun ρ => (ρ / capacity W P S ρ - 2) / Real.sqrt ρ) (𝓝[>] 0)
      (𝓝 (4 * Real.sqrt (transitionCost / 6))) := by
  have h1 := tendsto_deficit hW hS hTS
  have h2 := capacity_first_order hW hS hTS
  have h3 := (h1.const_mul 2).div h2 (by norm_num)
  have e : 2 * Real.sqrt (transitionCost / 6) / (1 / 2) = 4 * Real.sqrt (transitionCost / 6) := by
    ring
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin, h2.eventually (lt_mem_nhds (show (0 : ℝ) < 1 / 2 by
    norm_num))] with ρ (hρ : 0 < ρ) hc
  have hs : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
  have hs2 : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ.le
  have hC : 0 < capacity W P S ρ := by
    have := mul_pos hc hρ
    rwa [div_mul_cancel₀ _ hρ.ne'] at this
  simp only [Pi.div_apply]
  rw [rpow_three_halves hρ.le]
  generalize capacity W P S ρ = c at hC ⊢
  rw [div_div_eq_mul_div, div_eq_div_iff hC.ne' hs.ne', ← sub_eq_zero]
  have e2 : 2 * ((ρ / 2 - c) / Real.sqrt ρ ^ 3) * ρ * Real.sqrt ρ - (ρ / c - 2) * c
      = 2 * (ρ / 2 - c) * (ρ / Real.sqrt ρ ^ 2) - (ρ - 2 * c) := by
    field_simp
  rw [e2, hs2, div_self hρ.ne']
  ring

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
