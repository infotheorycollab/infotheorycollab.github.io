import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ActualServiceHistory
import Lean.Util.CollectAxioms

/-! Conditional ordering and covariance of the actual finite-horizon interferer queues. -/

open Set unitInterval
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

private theorem mpr_geo_update_service_antitone (q : ℕ) (a : Bool) :
    Antitone (fun d => mprGeoGeoUpdate q d a) := by
  intro d d' h
  have hNat : d.toNat ≤ d'.toNat := Bool.toNat_le_toNat h
  change q - d'.toNat + a.toNat ≤ q - d.toNat + a.toNat
  exact Nat.add_le_add_right (Nat.sub_le_sub_left hNat q) a.toNat

/-- More potential services can only decrease a monotone test of queue length.
The comparison holds conditional on the entire service history. -/
theorem mpr_conditional_queue_order (lam : I) {n : ℕ} (f : ℕ → ℝ)
    (hf : ∀ q, f q ∈ Icc (0 : ℝ) 1) (hmono : Monotone f) :
    CoordAntitone (fun u : Fin n → Bool => mprExpectation (mprConditionalQueue lam u) f) := by
  induction n generalizing f with
  | zero =>
    intro u v _
    simp [mprConditionalQueue]
  | succ n ih =>
    intro u v huv
    let G (d : Bool) (q : ℕ) := mprExpectation (mprBernoulli lam)
      (fun a => f (mprGeoGeoUpdate q d a))
    have hG (d : Bool) (q : ℕ) : G d q ∈ Icc (0 : ℝ) 1 := mpr_expectation_unit _ _ (fun _ => hf _)
    have hGmono (d : Bool) : Monotone (G d) := by
      intro q r hqr
      apply mpr_expectation_mono _ _ _ (fun _ => (hf _).1) (fun _ => hf _)
      intro a
      exact hmono (Nat.add_le_add_right (Nat.sub_le_sub_right hqr d.toNat) a.toNat)
    have hGanti (q : ℕ) : G (v 0) q ≤ G (u 0) q := by
      apply mpr_expectation_mono _ _ _ (fun _ => (hf _).1) (fun _ => hf _)
      intro a
      exact hmono (mpr_geo_update_service_antitone q a (huv 0))
    simp only [mprConditionalQueue, mpr_expectation_bind _ _ _ hf, mpr_expectation_map _ _ _ hf]
    change mprExpectation (mprConditionalQueue lam (Fin.tail v)) (G (v 0)) ≤
      mprExpectation (mprConditionalQueue lam (Fin.tail u)) (G (u 0))
    exact (mpr_expectation_mono _ _ _ (fun q => (hG _ q).1) (hG _) hGanti).trans
      (ih _ (hG _) (hGmono _) _ _ (fun i => huv i.succ))

theorem mpr_interferer_history_test_product (lam₂ lam₃ : I) (D : PMF (Bool × Bool)) (n : ℕ)
    (f g : ℕ → ℝ) (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg : ∀ y, g y ∈ Icc (0 : ℝ) 1) :
    mprExpectation (mprInterfererIterate lam₂ lam₃ D n) (fun q => f q.1 * g q.2) =
      prodExpect (fun b => (D b).toReal) (fun u : Fin n → Bool × Bool =>
        mprExpectation (mprConditionalQueue lam₂ (serviceHistoryFst u)) f *
          mprExpectation (mprConditionalQueue lam₃ (serviceHistorySnd u)) g) := by
  have hfg (z : ℕ × ℕ) : f z.1 * g z.2 ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (hf _).1 (hg _).1, (mul_le_of_le_one_right (hf _).1 (hg _).2).trans (hf _).2⟩
  rw [mpr_interferer_history_mixture, mpr_expectation_bind _ _ _ hfg,
    mpr_mark_history_expectation]
  · apply congrArg (prodExpect _)
    funext u
    exact mpr_expectation_independent_product _ _ f g hf hg
  · intro u
    exact mpr_expectation_unit _ _ hfg

theorem mpr_expectation_const_one {X : Type*} (P : PMF X) :
    mprExpectation P (fun _ => 1) = 1 := by
  unfold mprExpectation
  simp only [mul_one]
  rw [← ENNReal.tsum_toReal_eq P.apply_ne_top, PMF.tsum_coe, ENNReal.toReal_one]

/-- The actual finite-horizon covariance has the sign of the determinant
of the paired service law. -/
theorem mpr_interferer_actual_signed_covariance (lam₂ lam₃ : I) (D : PMF (Bool × Bool))
    (orientation : ℝ) (hsign : 0 ≤ orientation * servicePairDet (fun b => (D b).toReal)) (n : ℕ)
    (f g : ℕ → ℝ) (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg : ∀ y, g y ∈ Icc (0 : ℝ) 1)
    (hmf : Monotone f) (hmg : Monotone g) :
    let P := mprInterfererIterate lam₂ lam₃ D n
    0 ≤ orientation * (mprExpectation P (fun q => f q.1 * g q.2) -
      mprExpectation P (fun q => f q.1) * mprExpectation P (fun q => g q.2)) := by
  intro P
  have hs : ∑ b, (D b).toReal = 1 := by
    have hMass : ∑ b, D b = 1 := by simpa only [tsum_fintype] using D.tsum_coe
    rw [← ENNReal.toReal_sum (fun b _ => D.apply_ne_top b), hMass, ENNReal.toReal_one]
  have ht : ∀ b : ℕ, (1 : ℝ) ∈ Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hfst := mpr_interferer_history_test_product lam₂ lam₃ D n f (fun _ => 1) hf ht
  have hsnd := mpr_interferer_history_test_product lam₂ lam₃ D n (fun _ => 1) g ht hg
  simp only [mpr_expectation_const_one, mul_one, one_mul] at hfst hsnd
  have hProduct := mpr_interferer_history_test_product lam₂ lam₃ D n f g hf hg
  let F (u : Fin n → Bool) := mprExpectation (mprConditionalQueue lam₂ u) f
  let G (u : Fin n → Bool) := mprExpectation (mprConditionalQueue lam₃ u) g
  have hF : CoordAntitone F := mpr_conditional_queue_order lam₂ f hf hmf
  have hG : CoordAntitone G := mpr_conditional_queue_order lam₃ g hg hmg
  have hCov := mpr_service_history_signed_cov (fun b => (D b).toReal)
    (fun _ => ENNReal.toReal_nonneg) hs orientation hsign (n := n) F G hF hG
  change 0 ≤ orientation * (mprExpectation (mprInterfererIterate lam₂ lam₃ D n) (fun q => f q.1 * g q.2) -
    mprExpectation (mprInterfererIterate lam₂ lam₃ D n) (fun q => f q.1) *
      mprExpectation (mprInterfererIterate lam₂ lam₃ D n) (fun q => g q.2))
  rw [hProduct, hfst, hsnd]
  exact hCov

open Lean Elab Command in
run_cmd do
  for n in [``mpr_conditional_queue_order, ``mpr_expectation_const_one, ``mpr_interferer_history_test_product,
      ``mpr_interferer_actual_signed_covariance] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
