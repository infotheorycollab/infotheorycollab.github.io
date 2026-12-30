import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelIStationaryProjection
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeoGeoStationaryRate
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.FirstUserStationaryRate
import Lean.Util.CollectAxioms

/-! Exact Channel I stationary throughput converse for the actual kernels. -/

open MeasureTheory Set Filter unitInterval
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

private theorem mpr_off_test (p : I) (q : ℕ) :
    (1 - (p : ℝ) * (if 0 < q then 1 else 0)) ∈ Icc (0 : ℝ) 1 := by
  by_cases hq : 0 < q
  · simpa [hq] using And.intro (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1)
  · simp [hq]

private theorem mpr_off_mean (P : PMF ℕ) (p : I) :
    mprExpectation P (fun q => 1 - (p : ℝ) * (if 0 < q then 1 else 0)) =
      1 - (p : ℝ) * (1 - (P 0).toReal) := by
  have hs := ENNReal.summable_toReal P.tsum_coe_ne_top
  have h := hs.tsum_eq_zero_add
  rw [← ENNReal.tsum_toReal_eq P.apply_ne_top, PMF.tsum_coe, ENNReal.toReal_one] at h
  have hw := hs.of_nonneg_of_le
    (g := fun q => (P q).toReal * (1 - (p : ℝ) * (if 0 < q then 1 else 0)))
    (fun q => mul_nonneg ENNReal.toReal_nonneg (mpr_off_test p q).1)
    (fun q => mul_le_of_le_one_right ENNReal.toReal_nonneg (mpr_off_test p q).2)
  unfold mprExpectation
  rw [hw.tsum_eq_zero_add]
  simp only [Nat.zero_lt_succ, ↓reduceIte, mul_one, lt_irrefl, mul_zero, sub_zero, tsum_mul_right]
  have he : (∑' j : ℕ, (P (j+1)).toReal) = 1 - (P 0).toReal := by linarith
  rw [he]
  ring

theorem mpr_first_user_offered_independent (ε p₀ p₂ p₃ : I) (π₂ π₃ : PMF ℕ) :
    mprExpectation (mprIndependentPair π₂ π₃) (fun Q =>
      (p₀ : ℝ) * ((ε : ℝ) + (1 - (ε : ℝ)) *
        (1 - (p₂ : ℝ) * (if 0 < Q.1 then 1 else 0)) *
        (1 - (p₃ : ℝ) * (if 0 < Q.2 then 1 else 0)))) =
      (p₀ : ℝ) * ((ε : ℝ) + (1 - (ε : ℝ)) *
        (1 - (p₂ : ℝ) * (1 - (π₂ 0).toReal)) *
        (1 - (p₃ : ℝ) * (1 - (π₃ 0).toReal))) := by
  let f (q : ℕ) := 1 - (p₂ : ℝ) * (if 0 < q then 1 else 0)
  let g (q : ℕ) := 1 - (p₃ : ℝ) * (if 0 < q then 1 else 0)
  have hfg (z : ℕ × ℕ) : f z.1 * g z.2 ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (mpr_off_test p₂ _).1 (mpr_off_test p₃ _).1,
      (mul_le_of_le_one_right (mpr_off_test p₂ _).1 (mpr_off_test p₃ _).2).trans
        (mpr_off_test p₂ _).2⟩
  have hpoint (z : ℕ × ℕ) :
      (p₀ : ℝ) * ((ε : ℝ) + (1 - (ε : ℝ)) * f z.1 * g z.2) =
      (p₀ : ℝ) * ε + ((p₀ : ℝ) * (1 - (ε : ℝ))) * (f z.1 * g z.2) := by ring
  let a : ℝ := (p₀ : ℝ) * ε
  let b : ℝ := (p₀ : ℝ) * (1 - (ε : ℝ))
  let P := mprIndependentPair π₂ π₃
  have hAffine := mpr_expectation_affine P (fun z => f z.1 * g z.2) hfg a b
  have hProduct := mpr_expectation_independent_product π₂ π₃ f g
    (mpr_off_test p₂) (mpr_off_test p₃)
  have hf : mprExpectation π₂ f = 1 - (p₂ : ℝ) * (1 - (π₂ 0).toReal) :=
    mpr_off_mean π₂ p₂
  have hg : mprExpectation π₃ g = 1 - (p₃ : ℝ) * (1 - (π₃ 0).toReal) :=
    mpr_off_mean π₃ p₃
  calc
    _ = mprExpectation P (fun z => a + b * (f z.1 * g z.2)) :=
      congrArg (mprExpectation P) (funext hpoint)
    _ = a + b * mprExpectation P (fun z => f z.1 * g z.2) := hAffine
    _ = a + b * (mprExpectation π₂ f * mprExpectation π₃ g) :=
      congrArg (fun t => a + b * t) hProduct
    _ = _ := by rw [hf, hg]; dsimp only [a, b]; ring

/-- The full actual invariant law gives the published upper bound, provided
its independent interferer limit is the one reached from empty. -/
theorem channelI_actual_invariant_converse (q ε : I) (hq : 0 < (q : ℝ))
    (p lam : Fin 3 → I) (π : PMF (Fin 3 → ℕ))
    (hInv : π.bind (mprQueueKernel (channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2)
      (mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat))
      (fun i => (p i : ℝ)) (fun i => (p i).2)) = π)
    (hArr : ∀ i, Integrable (fun a : Fin 3 → ℕ => (a i : ℝ))
      (mprProductArrivals (fun k => (mprBernoulli (lam k)).map Bool.toNat)).toMeasure)
    (hMean : ∀ i, (∫ a, (a i : ℝ) ∂(mprProductArrivals (fun k =>
      (mprBernoulli (lam k)).map Bool.toNat)).toMeasure) = (lam i : ℝ))
    (hprod : let pairLaw := π.map (mprQueuePair 1 2)
      pairLaw = mprIndependentPair (pairLaw.map Prod.fst) (pairLaw.map Prod.snd)) :
    (lam 1 : ℝ) ≤ q ∧ (lam 2 : ℝ) ≤ q ∧ (lam 0 : ℝ) ≤
      (p 0 : ℝ) * ((ε : ℝ) + (1 - (ε : ℝ)) *
        (1 - (lam 1 : ℝ) / q) * (1 - (lam 2 : ℝ) / q)) := by
  let C := channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2
  let A := mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat)
  let pairLaw := π.map (mprQueuePair 1 2)
  let π₂ := pairLaw.map Prod.fst
  let π₃ := pairLaw.map Prod.snd
  let s₂ := mprServiceProbability (p 1) q
  let s₃ := mprServiceProbability (p 2) q
  let D := mprIndependentPair (mprBernoulli s₂) (mprBernoulli s₃)
  let K := mprInterfererKernel (lam 1) (lam 2) D
  have hk (Q : Fin 3 → ℕ) :
      (mprQueueKernel C A (fun i => (p i : ℝ)) (fun i => (p i).2) Q).map (mprQueuePair 1 2) =
        K (mprQueuePair 1 2 Q) := by
    calc
      _ = mprIndependentPair (mprGeoGeoKernel (lam 1) s₂ (Q 1))
          (mprGeoGeoKernel (lam 2) s₃ (Q 2)) := channelI_actual_interferer_kernel q ε p lam Q
      _ = _ := (mpr_interferer_independent_kernel _ _ _ _ (mprQueuePair 1 2 Q)).symm
  have hpairLaw : pairLaw.bind K = pairLaw := mpr_queue_invariant_pair C A _ _ 1 2 K hk π hInv
  have hπ₂ : π₂.bind (mprGeoGeoKernel (lam 1) s₂) = π₂ := by
    calc
      _ = (pairLaw.bind K).map Prod.fst := by
        change (pairLaw.map Prod.fst).bind (mprGeoGeoKernel (lam 1) s₂) = (pairLaw.bind K).map Prod.fst
        rw [PMF.bind_map, PMF.map_bind]
        congr 1
        funext z
        exact (mpr_interferer_kernel_fst _ _ _ _ (mpr_independent_pair_fst _ _) z).symm
      _ = _ := congrArg (fun P : PMF (ℕ × ℕ) => P.map Prod.fst) hpairLaw
  have hπ₃ : π₃.bind (mprGeoGeoKernel (lam 2) s₃) = π₃ := by
    calc
      _ = (pairLaw.bind K).map Prod.snd := by
        change (pairLaw.map Prod.snd).bind (mprGeoGeoKernel (lam 2) s₃) = (pairLaw.bind K).map Prod.snd
        rw [PMF.bind_map, PMF.map_bind]
        congr 1
        funext z
        exact (mpr_interferer_kernel_snd _ _ _ _ (mpr_independent_pair_snd _ _) z).symm
      _ = _ := congrArg (fun P : PMF (ℕ × ℕ) => P.map Prod.snd) hpairLaw
  have hr₂ := mpr_geo_stationary_rate _ _ _ hπ₂
  have hr₃ := mpr_geo_stationary_rate _ _ _ hπ₃
  have hr₂' : (p 1 : ℝ) * (1 - (π₂ 0).toReal) = (lam 1 : ℝ) / q := by
    change (lam 1 : ℝ) = (p 1 : ℝ) * q * (1 - (π₂ 0).toReal) at hr₂
    apply (eq_div_iff hq.ne').2
    linear_combination -hr₂
  have hr₃' : (p 2 : ℝ) * (1 - (π₃ 0).toReal) = (lam 2 : ℝ) / q := by
    change (lam 2 : ℝ) = (p 2 : ℝ) * q * (1 - (π₃ 0).toReal) at hr₃
    apply (eq_div_iff hq.ne').2
    linear_combination -hr₃
  have hs₂ : (s₂ : ℝ) ≤ q := by exact mul_le_of_le_one_left q.2.1 (p 1).2.2
  have hs₃ : (s₃ : ℝ) ≤ q := by exact mul_le_of_le_one_left q.2.1 (p 2).2.2
  refine ⟨hr₂.le.trans ((mul_le_of_le_one_right s₂.2.1 (sub_le_self _ ENNReal.toReal_nonneg)).trans hs₂),
    hr₃.le.trans ((mul_le_of_le_one_right s₃.2.1 (sub_le_self _ ENNReal.toReal_nonneg)).trans hs₃), ?_⟩
  have hC (S : Finset (Fin 3)) : C.marginal S 0 =
      if 0 ∈ S then (if S.card = 1 then 1 else (ε : ℝ)) else 0 := channelI_marginal_first q ε S
  have hu := mpr_first_user_stationary_rate_upper C ε hC A π p hInv hArr
  have hMean₀ := hMean 0
  change (∫ a, (a 0 : ℝ) ∂A.toMeasure) = (lam 0 : ℝ) at hMean₀
  rw [hMean₀] at hu
  let f (z : ℕ × ℕ) := (p 0 : ℝ) * ((ε : ℝ) + (1 - (ε : ℝ)) *
    (1 - (p 1 : ℝ) * (if 0 < z.1 then 1 else 0)) *
    (1 - (p 2 : ℝ) * (if 0 < z.2 then 1 else 0)))
  have hf (z : ℕ × ℕ) : f z ∈ Icc (0 : ℝ) 1 := by
    dsimp [f]
    constructor
    · exact mul_nonneg (p 0).2.1 (add_nonneg ε.2.1 (mul_nonneg
        (mul_nonneg (sub_nonneg.mpr ε.2.2) (mpr_off_test (p 1) z.1).1)
        (mpr_off_test (p 2) z.2).1))
    · have h₂ := mpr_off_test (p 1) z.1
      have h₃ := mpr_off_test (p 2) z.2
      have he : (1 - (ε : ℝ)) * (1 - (p 1 : ℝ) * (if 0 < z.1 then 1 else 0)) *
          (1 - (p 2 : ℝ) * (if 0 < z.2 then 1 else 0)) ≤ 1 - (ε : ℝ) :=
        (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr ε.2.2) h₂.1) h₃.2).trans
          (mul_le_of_le_one_right (sub_nonneg.mpr ε.2.2) h₂.2)
      exact mul_le_one₀ (p 0).2.2
        (add_nonneg ε.2.1 (mul_nonneg (mul_nonneg (sub_nonneg.mpr ε.2.2) h₂.1) h₃.1)) (by linarith)
  change (lam 0 : ℝ) ≤ mprExpectation π (fun Q => f (mprQueuePair 1 2 Q)) at hu
  rw [← mpr_expectation_map _ _ _ hf] at hu
  change (lam 0 : ℝ) ≤ mprExpectation pairLaw f at hu
  change pairLaw = mprIndependentPair π₂ π₃ at hprod
  dsimp only [f] at hu
  rw [hprod, mpr_first_user_offered_independent, hr₂', hr₃'] at hu
  exact hu

open Lean Elab Command in
run_cmd do
  for n in [``mpr_first_user_offered_independent, ``channelI_actual_invariant_converse] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
