import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ActualInterfererCovariance
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeoGeoStationaryRate
import Lean.Util.CollectAxioms

/-! The sharp last-service-mark covariance contribution for actual queues. -/

open Set unitInterval
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

def mprOneTest (q : ℕ) : ℝ := if q = 1 then 1 else 0

private theorem mpr_busy_test_unit (q : ℕ) : mprBusyTest q ∈ Icc (0 : ℝ) 1 := by
  unfold mprBusyTest
  split <;> norm_num

private theorem mpr_one_test_unit (q : ℕ) : mprOneTest q ∈ Icc (0 : ℝ) 1 := by
  unfold mprOneTest
  split <;> norm_num

private theorem mpr_busy_test_monotone : Monotone mprBusyTest := by
  intro u v huv
  by_cases hu : 0 < u
  · simp [mprBusyTest, hu, hu.trans_le huv]
  · rw [show mprBusyTest u = 0 from if_neg hu]
    exact (mpr_busy_test_unit v).1

private theorem mpr_one_test_eval (P : PMF ℕ) : mprExpectation P mprOneTest = (P 1).toReal := by
  rw [mprExpectation, tsum_eq_single 1]
  · simp [mprOneTest]
  · intro q hq
    simp [mprOneTest, hq]

private theorem mpr_unit_weight_summable {X : Type*} (P : PMF X) (f : X → ℝ)
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) : Summable (fun x => (P x).toReal * f x) :=
  (ENNReal.hasSum_toReal P.tsum_coe_ne_top).summable.of_nonneg_of_le
    (fun x => mul_nonneg ENNReal.toReal_nonneg (hf x).1)
    (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg (hf x).2)

private theorem mpr_busy_test_slot (lam : I) (q : ℕ) :
    mprExpectation (mprBernoulli lam) (fun a => mprBusyTest (mprGeoGeoUpdate q false a)) -
      mprExpectation (mprBernoulli lam) (fun a => mprBusyTest (mprGeoGeoUpdate q true a)) =
        (1 - (lam : ℝ)) * mprOneTest q := by
  simp only [mprExpectation, tsum_fintype, Fintype.sum_bool, mpr_bernoulli_apply,
    Bool.false_eq_true, ↓reduceIte, ENNReal.toReal_ofReal lam.2.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr lam.2.2)]
  match q with
  | 0 => simp [mprGeoGeoUpdate, mprBusyTest, mprOneTest]
  | 1 => simp [mprGeoGeoUpdate, mprBusyTest, mprOneTest]
  | n + 2 => simp [mprGeoGeoUpdate, mprBusyTest, mprOneTest]

private theorem mpr_busy_test_diff (lam : I) (P : PMF ℕ) :
    (mprExpectation (P.bind (fun q => (mprBernoulli lam).map (mprGeoGeoUpdate q false))) mprBusyTest) -
      (mprExpectation (P.bind (fun q => (mprBernoulli lam).map (mprGeoGeoUpdate q true))) mprBusyTest) =
      (1 - (lam : ℝ)) * (P 1).toReal := by
  let G (d : Bool) (q : ℕ) := mprExpectation (mprBernoulli lam)
    (fun a => mprBusyTest (mprGeoGeoUpdate q d a))
  have hG (d : Bool) (q : ℕ) : G d q ∈ Icc (0 : ℝ) 1 :=
    mpr_expectation_unit _ _ (fun _ => mpr_busy_test_unit _)
  simp only [mpr_expectation_bind _ _ _ mpr_busy_test_unit,
    mpr_expectation_map _ _ _ mpr_busy_test_unit, ← mpr_one_test_eval P]
  change mprExpectation P (G false) - mprExpectation P (G true) =
    (1 - (lam : ℝ)) * mprExpectation P mprOneTest
  unfold mprExpectation
  rw [← (mpr_unit_weight_summable P _ (hG false)).tsum_sub (mpr_unit_weight_summable P _ (hG true)),
    ← tsum_mul_left]
  apply tsum_congr
  intro q
  rw [← mul_sub, mpr_busy_test_slot lam q]
  ring

/-- The difference between the conditional busy probabilities at the last
mark equals the probability of earlier queue length one times no arrival. -/
theorem mpr_conditional_busy_last_difference (lam : I) {X : Type*} [Fintype X]
    (w : X → ℝ) {n : ℕ} (s : (Fin n → X) → (Fin n → Bool)) :
    let F := fun b : Bool => prodExpect w (fun u : Fin n → X =>
      mprExpectation (mprConditionalQueue lam (Fin.cons b (s u))) mprBusyTest)
    F false - F true =
      (1 - (lam : ℝ)) * prodExpect w (fun u => (mprConditionalQueue lam (s u) 1).toReal) := by
  intro F
  unfold F prodExpect
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [← mul_sub]
  simp only [mprConditionalQueue, Fin.tail_cons, Fin.cons_zero, mpr_busy_test_diff]
  ring

/-- The actual busy covariance has the explicit last-slot determinant bound. -/
theorem mpr_interferer_last_mark_busy_gap (lam₂ lam₃ : I) (D : PMF (Bool × Bool))
    (orientation : ℝ) (hOrientation : 0 ≤ orientation * servicePairDet (fun b => (D b).toReal)) (n : ℕ) :
    let P := mprInterfererIterate lam₂ lam₃ D (n+1)
    let w := fun b => (D b).toReal
    let a := mprExpectation (mprInterfererIterate lam₂ lam₃ D n) (fun q => mprOneTest q.1)
    let b := mprExpectation (mprInterfererIterate lam₂ lam₃ D n) (fun q => mprOneTest q.2)
    orientation * servicePairDet w * (1 - (lam₂ : ℝ)) * a * (1 - (lam₃ : ℝ)) * b ≤
      orientation * (mprExpectation P (fun q => mprBusyTest q.1 * mprBusyTest q.2) -
        mprExpectation P (fun q => mprBusyTest q.1) *
          mprExpectation P (fun q => mprBusyTest q.2)) := by
  intro P w a b
  have hs : ∑ b, w b = 1 := by
    have hMass : ∑ b, D b = 1 := by simpa only [tsum_fintype] using D.tsum_coe
    change ∑ b, (D b).toReal = 1
    rw [← ENNReal.toReal_sum (fun b _ => D.apply_ne_top b), hMass, ENNReal.toReal_one]
  let f := fun u : Fin (n+1) → Bool => mprExpectation (mprConditionalQueue lam₂ u) mprBusyTest
  let g := fun u : Fin (n+1) → Bool => mprExpectation (mprConditionalQueue lam₃ u) mprBusyTest
  have h := mpr_service_history_last_mark_bound w (fun _ => ENNReal.toReal_nonneg) hs orientation hOrientation f g
    (mpr_conditional_queue_order _ _ mpr_busy_test_unit mpr_busy_test_monotone)
    (mpr_conditional_queue_order _ _ mpr_busy_test_unit mpr_busy_test_monotone)
  let F := fun b : Bool => prodExpect w (fun u : Fin n → Bool × Bool =>
    f (Fin.cons b (serviceHistoryFst u)))
  let G := fun b : Bool => prodExpect w (fun u : Fin n → Bool × Bool =>
    g (Fin.cons b (serviceHistorySnd u)))
  change orientation * mprBinaryCovariance w F G ≤ _ at h
  rw [mpr_binary_covariance_det _ hs] at h
  have ht : ∀ _ : ℕ, (1 : ℝ) ∈ Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have ha := mpr_interferer_history_test_product lam₂ lam₃ D n mprOneTest (fun _ => 1)
    mpr_one_test_unit ht
  have hb := mpr_interferer_history_test_product lam₂ lam₃ D n (fun _ => 1) mprOneTest
    ht mpr_one_test_unit
  simp only [mpr_expectation_const_one, mpr_one_test_eval, mul_one, one_mul] at ha hb
  have hF : F false - F true = (1 - (lam₂ : ℝ)) * a := by
    rw [mpr_conditional_busy_last_difference lam₂ w serviceHistoryFst]
    dsimp only [a]
    rw [ha]
  have hG : G false - G true = (1 - (lam₃ : ℝ)) * b := by
    rw [mpr_conditional_busy_last_difference lam₃ w serviceHistorySnd]
    dsimp only [b]
    rw [hb]
  have hbnd : orientation * (servicePairDet w * (F true - F false) * (G true - G false)) =
      orientation * servicePairDet w * (1 - (lam₂ : ℝ)) * a * (1 - (lam₃ : ℝ)) * b := by
    linear_combination
      -(orientation * servicePairDet w * (G true - G false)) * hF +
      orientation * servicePairDet w * (1 - (lam₂ : ℝ)) * a * hG
  change orientation * (servicePairDet w * (F true - F false) * (G true - G false)) ≤ _ at h
  rw [hbnd] at h
  have hfst := mpr_interferer_history_test_product lam₂ lam₃ D (n+1) mprBusyTest
    (fun _ => 1) mpr_busy_test_unit ht
  have hsnd := mpr_interferer_history_test_product lam₂ lam₃ D (n+1) (fun _ => 1)
    mprBusyTest ht mpr_busy_test_unit
  simp only [mpr_expectation_const_one, mul_one, one_mul] at hfst hsnd
  dsimp only [P]
  rw [mpr_interferer_history_test_product _ _ _ _ _ _ mpr_busy_test_unit mpr_busy_test_unit, hfst, hsnd]
  exact h

open Lean Elab Command in
run_cmd do
  for n in [``mpr_conditional_busy_last_difference, ``mpr_interferer_last_mark_busy_gap] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
