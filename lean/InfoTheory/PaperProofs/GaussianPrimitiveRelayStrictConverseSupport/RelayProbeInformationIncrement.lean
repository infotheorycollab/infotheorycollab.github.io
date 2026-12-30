import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeKappa

/-! The I–MMSE lower bound on the information increment of one probe. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

/-- Under any finite prior, the information gained across a nonnegative SNR step
is at least the step length times the squared error at its right end. -/
theorem relayProbeInformation_increment_lower {n M K : ℕ} (c : RelayCode n M K)
    [NeZero M] [NeZero K] (hIM : VectorIMMSE) (hinj : Function.Injective c.x) (S : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] {t Δ : ℝ} (ht : 0 ≤ t) (hΔ : 0 ≤ Δ) :
    Δ * c.relayProbeMeanRisk_prior S (t + Δ) π ≤
      c.relayProbeInformation_prior S (t + Δ) π - c.relayProbeInformation_prior S t π := by
  let m (v : ℝ) := c.relayProbeMeanRisk_prior S v π
  let L (v : ℝ) := c.relayProbeInformation_prior S v π
  obtain ⟨hAnti, hI⟩ := c.relayProbe_conditionalIMMSE hIM hinj S π
  change AntitoneOn m (Set.Ici 0) at hAnti
  change ∀ v, 0 ≤ v → L v = ∫ s in (0 : ℝ)..v, m s at hI
  have hle : t ≤ t + Δ := le_add_of_nonneg_right hΔ
  have hnn : 0 ≤ t + Δ := ht.trans hle
  have hint (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable m volume a b :=
    (hAnti.mono fun v hv => by
      simp only [Set.uIcc_of_le hab, Set.mem_Icc] at hv
      exact ha.trans hv.1).intervalIntegrable
  have hDiff : L (t + Δ) - L t = ∫ v in t..t + Δ, m v := by
    rw [hI _ hnn, hI _ ht]
    have hAdd := intervalIntegral.integral_add_adjacent_intervals
      (hint 0 t le_rfl ht) (hint t (t + Δ) ht hle)
    linarith
  have hBound := intervalIntegral.integral_mono_on hle
    (intervalIntegrable_const (c := m (t + Δ))) (hint t (t + Δ) ht hle)
    (fun v hv => hAnti (ht.trans hv.1) hnn hv.2)
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hBound
  change Δ * m (t + Δ) ≤ L (t + Δ) - L t
  rwa [hDiff]

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
