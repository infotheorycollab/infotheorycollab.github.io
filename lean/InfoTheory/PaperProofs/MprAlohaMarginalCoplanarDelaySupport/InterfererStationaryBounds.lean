import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.InterfererQueueConvergence
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.InterfererLastMarkGap
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeoGeoUniqueness
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalInterfererStationarity
import Lean.Util.CollectAxioms

/-! Actual stationary limits of the finite-horizon covariance and marginal balances. -/

open Set Filter unitInterval
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

/-- A bounded test of a pointwise-convergent probability law converges
in mean by the total-variation bound. -/
theorem mpr_expectation_tendsto_of_pointwise {X A : Type*} {F : Filter A}
    (P : A → PMF X) (π : PMF X)
    (hP : ∀ x, Tendsto (fun n => (P n x).toReal) F (𝓝 (π x).toReal))
    (f : X → ℝ) (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => mprExpectation (P n) f) F (𝓝 (mprExpectation π f)) := by
  have hSummable (ν : PMF X) : Summable (fun x => (ν x).toReal * f x) :=
    (ENNReal.summable_toReal ν.tsum_coe_ne_top).of_nonneg_of_le
      (fun x => mul_nonneg ENNReal.toReal_nonneg (hf x).1)
      (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg (hf x).2)
  have hBound (n : A) : ‖mprExpectation (P n) f - mprExpectation π f‖ ≤
      ∑' x, |(P n x).toReal - (π x).toReal| := by
    rw [mprExpectation, mprExpectation, ← (hSummable (P n)).tsum_sub (hSummable π)]
    calc
      _ ≤ ∑' x, ‖(P n x).toReal * f x - (π x).toReal * f x‖ :=
        norm_tsum_le_tsum_norm ((hSummable (P n)).sub (hSummable π)).norm
      _ ≤ _ := by
        apply ((hSummable (P n)).sub (hSummable π)).norm.tsum_le_tsum _
          ((ENNReal.summable_toReal (P n).tsum_coe_ne_top).sub (ENNReal.summable_toReal π.tsum_coe_ne_top)).norm
        intro x
        rw [← sub_mul, norm_mul, Real.norm_of_nonneg (hf x).1, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hf x).2
  have hDiff : Tendsto (fun n => mprExpectation (P n) f - mprExpectation π f) F (𝓝 0) :=
    squeeze_zero_norm' (Eventually.of_forall hBound)
      (SlottedAlohaThreeUserStability.aloha_pmf_total_variation_of_pointwise P π hP)
  simpa only [sub_add_cancel, zero_add] using hDiff.add (tendsto_const_nhds (x := mprExpectation π f))

private theorem mpr_interferer_invariant_map (lam₂ lam₃ srv lam : I)
    (D : PMF (Bool × Bool)) (π : PMF (ℕ × ℕ))
    (hπ : π.bind (mprInterfererKernel lam₂ lam₃ D) = π)
    (e : ℕ × ℕ → ℕ) (he : ∀ q, (mprInterfererKernel lam₂ lam₃ D q).map e =
      mprGeoGeoKernel lam srv (e q)) :
    (π.map e).bind (mprGeoGeoKernel lam srv) = π.map e := by
  calc
    _ = (π.bind (mprInterfererKernel lam₂ lam₃ D)).map e := by
      rw [PMF.bind_map, PMF.map_bind]
      congr 1
      funext q
      exact (he q).symm
    _ = _ := by rw [hπ]

/-- The two marginals of any invariant autonomous interferer law have the
exact Geo/Geo stationary distribution under subcritical load. -/
theorem mpr_interferer_stationary_marginals (lam₂ lam₃ srv₂ srv₃ : I)
    (D : PMF (Bool × Bool)) (hD₂ : D.map Prod.fst = mprBernoulli srv₂)
    (hD₃ : D.map Prod.snd = mprBernoulli srv₃)
    (h₂ : (lam₂ : ℝ) < srv₂) (h₃ : (lam₃ : ℝ) < srv₃)
    (π : PMF (ℕ × ℕ)) (hπ : π.bind (mprInterfererKernel lam₂ lam₃ D) = π) :
    π.map Prod.fst = mprGeoGeoStationary lam₂ srv₂ h₂ ∧
      π.map Prod.snd = mprGeoGeoStationary lam₃ srv₃ h₃ := by
  exact ⟨mpr_geo_invariant_eq lam₂ srv₂ h₂ _
      (mpr_interferer_invariant_map lam₂ lam₃ srv₂ lam₂ D π hπ Prod.fst
        (mpr_interferer_kernel_fst lam₂ lam₃ D srv₂ hD₂)),
    mpr_geo_invariant_eq lam₃ srv₃ h₃ _
      (mpr_interferer_invariant_map lam₂ lam₃ srv₃ lam₃ D π hπ Prod.snd
        (mpr_interferer_kernel_snd lam₂ lam₃ D srv₃ hD₃))⟩

/-- An invariant Geo/Geo queue with a strictly interior service parameter
must have strictly subcritical mean load. -/
theorem mpr_geo_stationary_subcritical (lam srv : I)
    (hs₀ : 0 < (srv : ℝ)) (hs₁ : (srv : ℝ) < 1) (π : PMF ℕ)
    (hπ : π.bind (mprGeoGeoKernel lam srv) = π) : (lam : ℝ) < srv := by
  have hRate := mpr_geo_stationary_rate lam srv π hπ
  have hLe : (lam : ℝ) ≤ srv := hRate.le.trans
    (mul_le_of_le_one_right hs₀.le (sub_le_self _ ENNReal.toReal_nonneg))
  have hZero := mpr_geo_invariant_charges_zero lam srv (hLe.trans_lt hs₁) hs₀ π hπ
  have hMass : 0 < (π 0).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hZero) (π.apply_ne_top 0)
  rw [hRate]
  exact mul_lt_of_lt_one_right hs₀ (sub_lt_self _ hMass)

/-- For interior marginal service probabilities, the autonomous pair has a
proper stationary empty-start limit exactly at two subcritical loads. -/
theorem mpr_interferer_subcritical_limit_iff (lam₂ lam₃ srv₂ srv₃ : I)
    (D : PMF (Bool × Bool)) (hD₂ : D.map Prod.fst = mprBernoulli srv₂)
    (hD₃ : D.map Prod.snd = mprBernoulli srv₃)
    (hs₂₀ : 0 < (srv₂ : ℝ)) (hs₂₁ : (srv₂ : ℝ) < 1)
    (hs₃₀ : 0 < (srv₃ : ℝ)) (hs₃₁ : (srv₃ : ℝ) < 1) :
    (∃ π : PMF (ℕ × ℕ), π.bind (mprInterfererKernel lam₂ lam₃ D) = π ∧
      ∀ q, Tendsto (fun n => (mprInterfererIterate lam₂ lam₃ D n q).toReal)
        atTop (𝓝 (π q).toReal)) ↔ (lam₂ : ℝ) < srv₂ ∧ (lam₃ : ℝ) < srv₃ := by
  constructor
  · rintro ⟨π, hπ, _⟩
    exact ⟨mpr_geo_stationary_subcritical lam₂ srv₂ hs₂₀ hs₂₁ _
        (mpr_interferer_invariant_map lam₂ lam₃ srv₂ lam₂ D π hπ Prod.fst
          (mpr_interferer_kernel_fst lam₂ lam₃ D srv₂ hD₂)),
      mpr_geo_stationary_subcritical lam₃ srv₃ hs₃₀ hs₃₁ _
        (mpr_interferer_invariant_map lam₂ lam₃ srv₃ lam₃ D π hπ Prod.snd
          (mpr_interferer_kernel_snd lam₂ lam₃ D srv₃ hD₃))⟩
  · rintro ⟨h₂, h₃⟩
    exact mpr_interferer_subcritical_limit lam₂ lam₃ srv₂ srv₃ D hD₂ hD₃ h₂ h₃

/-- The exact last-service contribution passes to the proper stationary limit. -/
theorem mpr_interferer_stationary_last_mark (lam₂ lam₃ : I) (D : PMF (Bool × Bool))
    (orientation : ℝ) (hOrientation : 0 ≤ orientation * servicePairDet (fun b => (D b).toReal))
    (π : PMF (ℕ × ℕ))
    (hπ : ∀ q, Tendsto (fun n => (mprInterfererIterate lam₂ lam₃ D n q).toReal)
      atTop (𝓝 (π q).toReal)) :
    orientation * servicePairDet (fun b => (D b).toReal) * (1 - (lam₂ : ℝ)) *
        mprExpectation π (fun q => mprOneTest q.1) * (1 - (lam₃ : ℝ)) *
        mprExpectation π (fun q => mprOneTest q.2) ≤
      orientation * (mprExpectation π (fun q => mprBusyTest q.1 * mprBusyTest q.2) -
        mprExpectation π (fun q => mprBusyTest q.1) * mprExpectation π (fun q => mprBusyTest q.2)) := by
  let P := mprInterfererIterate lam₂ lam₃ D
  let c := orientation * servicePairDet (fun b => (D b).toReal) * (1 - (lam₂ : ℝ))
  let d := 1 - (lam₃ : ℝ)
  have hP (f : (ℕ × ℕ) → ℝ) (hf : ∀ q, f q ∈ Icc (0 : ℝ) 1) :=
    mpr_expectation_tendsto_of_pointwise P π hπ f hf
  have ht (q : ℕ) : mprOneTest q ∈ Icc (0 : ℝ) 1 := by
    unfold mprOneTest
    split <;> norm_num
  have hb (q : ℕ) : mprBusyTest q ∈ Icc (0 : ℝ) 1 := by
    unfold mprBusyTest
    split <;> norm_num
  have hj (q : ℕ × ℕ) : mprBusyTest q.1 * mprBusyTest q.2 ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (hb _).1 (hb _).1, mul_le_one₀ (hb _).2 (hb _).1 (hb _).2⟩
  have ha₁ := hP (fun q => mprOneTest q.1) (fun q => ht q.1)
  have ha₂ := hP (fun q => mprOneTest q.2) (fun q => ht q.2)
  have hb₁ := hP (fun q => mprBusyTest q.1) (fun q => hb q.1)
  have hb₂ := hP (fun q => mprBusyTest q.2) (fun q => hb q.2)
  have hxy := hP (fun q => mprBusyTest q.1 * mprBusyTest q.2) hj
  have hleft := (((tendsto_const_nhds (x := c)).mul ha₁).mul
    (tendsto_const_nhds (x := d))).mul ha₂
  have hright := (((hxy.sub (hb₁.mul hb₂)).const_mul orientation).comp (tendsto_add_atTop_nat 1))
  exact le_of_tendsto_of_tendsto hleft hright
    (Eventually.of_forall (mpr_interferer_last_mark_busy_gap lam₂ lam₃ D orientation hOrientation))

open Lean Elab Command in
run_cmd do
  for n in [``mpr_expectation_tendsto_of_pointwise, ``mpr_interferer_stationary_marginals,
      ``mpr_geo_stationary_subcritical,
      ``mpr_interferer_subcritical_limit_iff, ``mpr_interferer_stationary_last_mark] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
