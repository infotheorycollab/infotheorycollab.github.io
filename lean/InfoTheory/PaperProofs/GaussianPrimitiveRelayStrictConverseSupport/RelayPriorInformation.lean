import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayGaussianInformation
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayPriorLaw
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayRatePinning

/-! Rate and entropy bounds on the Gaussian primitive relay with an arbitrary finite input prior. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

private theorem prior_mi_le_awgn_projection [NeZero M] (π : Measure (Fin M)) [IsProbabilityMeasure π]
    (hn : 0 < n) {S : ℝ} (hS : 0 ≤ S) {N : V n × V n → V n} (hN : Measurable N)
    (hNoise : ((gam n 1).prod (gam n 1)).map N = gam n 1) :
    (1 / (n : ℝ)) * mi (priorLaw n π) Prod.fst (fun p => Real.sqrt S • c.x p.1 + N p.2) ≤
      (1 / 2 : ℝ) * Real.log (1 + S) := by
  let T (p : Fin M × V n × V n) := (p.1, N p.2)
  let X (w : Fin M) := Real.sqrt S • c.x w
  let Y (p : Fin M × V n) := X p.1 + p.2
  have hT : Measurable T := measurable_fst.prodMk (hN.comp measurable_snd)
  have hX : Measurable X := measurable_of_finite _
  have hY : Measurable Y := (hX.comp measurable_fst).add measurable_snd
  have hLaw : (priorLaw n π).map T = π.prod (gam n 1) := by
    change (π.prod ((gam n 1).prod (gam n 1))).map (Prod.map id N) = _
    rw [← Measure.map_prod_map _ _ measurable_id hN, Measure.map_id, hNoise]
  have hJ : mi (priorLaw n π) (Prod.fst ∘ T) (Y ∘ T) = mi (π.prod (gam n 1)) Prod.fst Y := by
    refine (mi_pullback hT measurable_fst hY).trans ?_
    let P := (priorLaw n π).map T
    let Q := π.prod (gam n 1)
    have eqMI (A B : Measure (Fin M × V n)) [IsFiniteMeasure A] [IsFiniteMeasure B] (h : A = B) :
        mi A Prod.fst Y = mi B Prod.fst Y := by subst B; rfl
    exact eqMI P Q hLaw
  have hBound : ∀ w, nsq (X w) ≤ (n : ℝ) * S := by
    intro w
    change nsq (Real.sqrt S • c.x w) ≤ _
    rw [nsq_smul, Real.sq_sqrt hS, mul_comm (n : ℝ)]
    exact mul_le_mul_of_nonneg_left (c.hpow w) hS
  have hCap := mi_le_awgn_of_uniform_power (μ := π) (W := id) measurable_id hX hS hBound
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  change (1 / (n : ℝ)) * mi (priorLaw n π) (Prod.fst ∘ T) (Y ∘ T) ≤ _
  rw [hJ]
  calc
    _ ≤ (1 / (n : ℝ)) * ((n : ℝ) / 2 * Real.log (1 + S)) :=
      mul_le_mul_of_nonneg_left hCap (by positivity)
    _ = _ := by field_simp [hn'.ne']

/-- The relay observation obeys the Gaussian capacity bound under any finite input prior. -/
theorem prior_relay_mi_le_awgn [NeZero M] (π : Measure (Fin M)) [IsProbabilityMeasure π]
    (hn : 0 < n) {S : ℝ} (hS : 0 ≤ S) :
    (1 / (n : ℝ)) * mi (priorLaw n π) Prod.fst (c.Z S) ≤ (1 / 2 : ℝ) * Real.log (1 + S) :=
  c.prior_mi_le_awgn_projection π hn hS measurable_fst (by rw [Measure.map_fst_prod]; simp)

/-- The destination observation obeys the Gaussian capacity bound under any finite input prior. -/
theorem prior_destination_mi_le_awgn [NeZero M] (π : Measure (Fin M)) [IsProbabilityMeasure π]
    (hn : 0 < n) {S : ℝ} (hS : 0 ≤ S) :
    (1 / (n : ℝ)) * mi (priorLaw n π) Prod.fst (c.Y S) ≤ (1 / 2 : ℝ) * Real.log (1 + S) :=
  c.prior_mi_le_awgn_projection π hn hS measurable_snd (by rw [Measure.map_snd_prod]; simp)

/-- Information available at the destination under an arbitrary input prior. -/
noncomputable def priorRateMI [NeZero M] (π : Measure (Fin M)) [IsProbabilityMeasure π]
    (S12 S13 : ℝ) : ℝ :=
  (1 / (n : ℝ)) * mi (priorLaw n π) Prod.fst (fun p => (c.Y S13 p, c.J S12 p))

/-- The usual relay rate upper bound, with the actual relay-index entropy under any prior. -/
theorem prior_rateMI_le_relay_entropy [NeZero M] [NeZero K] (π : Measure (Fin M)) [IsProbabilityMeasure π]
    (hn : 0 < n) (S12 : ℝ) {S13 : ℝ} (hS13 : 0 ≤ S13) :
    c.priorRateMI π S12 S13 ≤ (1 / 2 : ℝ) * Real.log (1 + S13) +
      (Real.log (K : ℝ) - condEnt (priorLaw n π) (c.J S12) Prod.fst) / (n : ℝ) := by
  let μ := priorLaw n π
  let W : Fin M × V n × V n → Fin M := Prod.fst
  let J := c.J S12
  let Y := c.Y S13
  have hW : Measurable W := measurable_fst
  have hJ : Measurable J := c.measurable_J S12
  have hY : Measurable Y := c.measurable_Y S13
  have hEq : (c.priorRateMI π S12 S13) = (1 / (n : ℝ)) *
      (mi μ W Y + condEnt μ J Y - condEnt μ J W) := by
    change (1 / (n : ℝ)) * mi μ W (fun ω => (Y ω, J ω)) = _
    rw [mi_swap_observations hW hY hJ, mi_chain_rule W J Y, cmi_finite_symmetric hW hJ hY]
    change (1 / (n : ℝ)) * (mi μ W Y + (condEnt μ J Y - condEnt μ J (fun ω => (W ω, Y ω)))) = _
    rw [c.condEnt_relayIndex_given_destination_prior S12 S13 π]
    ring
  have hJmax : condEnt μ J Y ≤ Real.log (K : ℝ) := by
    simpa only [Fintype.card_fin] using condEnt_le_log_card (μ := μ) hJ hY
  have hYmax := c.prior_destination_mi_le_awgn π hn hS13
  have hScale : 0 ≤ 1 / (n : ℝ) := by positivity
  rw [hEq]
  calc
    _ = (1 / (n : ℝ)) * mi μ W Y + (1 / (n : ℝ)) * (condEnt μ J Y - condEnt μ J W) := by ring
    _ ≤ (1 / 2 : ℝ) * Real.log (1 + S13) +
        (1 / (n : ℝ)) * (Real.log (K : ℝ) - condEnt μ J W) :=
      add_le_add hYmax (mul_le_mul_of_nonneg_left (sub_le_sub_right hJmax _) hScale)
    _ = _ := by ring

/-- The entropy-power lower bound for every near-optimal code under an arbitrary prior. -/
theorem prior_relay_entropyPower_ge_dMin [NeZero M] [NeZero K] (π : Measure (Fin M)) [IsProbabilityMeasure π]
    (p : RelayParams) (hn : 0 < n) {ε : ℝ}
    (hK : (K : ℝ) ≤ Real.exp ((n : ℝ) * p.c0)) (hNear : p.b - ε ≤ c.priorRateMI π p.S12 p.S13) :
    p.dMin ε ≤ Real.exp (-2 * (condEnt (priorLaw n π) (c.J p.S12) Prod.fst / (n : ℝ))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hLogK : Real.log (K : ℝ) ≤ (n : ℝ) * p.c0 := by
    simpa only [Real.log_exp] using Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos K)) hK
  have hCap := c.prior_rateMI_le_relay_entropy π hn p.S12 p.h13.le
  rw [sub_div] at hCap
  have hb := p.b_eq_c0_add
  rw [Real.log_mul p.a_pos.ne' p.one_add_S13_pos.ne'] at hb
  have hLogRate := div_le_div_of_nonneg_right hLogK hn'.le
  rw [mul_div_cancel_left₀ _ hn'.ne'] at hLogRate
  unfold RelayParams.dMin
  rw [← Real.exp_log p.a_pos, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

/-- Given the relay index, the destination information under any finite prior is at most
its unconditional Gaussian capacity bound. -/
theorem prior_destination_cmi_le_awgn [NeZero M] [NeZero K] (π : Measure (Fin M)) [IsProbabilityMeasure π]
    (hn : 0 < n) (S12 : ℝ) {S13 : ℝ} (hS13 : 0 ≤ S13) :
    (1 / (n : ℝ)) * cmi (priorLaw n π) Prod.fst (c.Y S13) (c.J S12) ≤
      (1 / 2 : ℝ) * Real.log (1 + S13) := by
  let μ := priorLaw n π
  let W : Fin M × V n × V n → Fin M := Prod.fst
  let J := c.J S12
  let Y := c.Y S13
  have hW : Measurable W := measurable_fst
  have hJ : Measurable J := c.measurable_J S12
  have hY : Measurable Y := c.measurable_Y S13
  have hLeft : cmi μ W J Y ≤ mi μ W J := by
    rw [cmi_finite_symmetric hW hJ hY, mi_finite_symmetric hW hJ]
    unfold cmi mi
    change condEnt μ J Y - condEnt μ J (fun p => (p.1, c.Y S13 p)) ≤ _
    rw [c.condEnt_relayIndex_given_destination_prior S12 S13 π]
    exact sub_le_sub_right (condEnt_le_comp (μ := μ) (g := fun _ : V n => ()) hJ hY measurable_const) _
  have hUnscaled : cmi μ W Y J ≤ mi μ W Y := by
    linarith [mi_chain_rule (μ := μ) W J Y, mi_chain_rule (μ := μ) W Y J,
      mi_swap_observations (μ := μ) hW hY hJ, hLeft]
  exact (mul_le_mul_of_nonneg_left hUnscaled (by positivity)).trans (c.prior_destination_mi_le_awgn π hn hS13)

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
