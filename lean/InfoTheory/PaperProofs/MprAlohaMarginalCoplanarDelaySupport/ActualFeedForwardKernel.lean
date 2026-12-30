import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.LoynesFeedForward
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.PointwiseReceptionLaw
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.InterfererQueueKernels
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.InterfererCoinProjection
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.FirstUserPotentialService
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalIndependentCoins
import Lean.Util.CollectAxioms

/-! The physical marked MPR slot in the departure-before-arrival clock. -/

open Set unitInterval MeasureTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

def mprQueueSplit : (Fin 3 → ℕ) ≃ ℕ × (ℕ × ℕ) where
  toFun q := (q 0, q 1, q 2)
  invFun z := ![z.1, z.2.1, z.2.2]
  left_inv q := by funext i; fin_cases i <;> rfl
  right_inv z := by rcases z with ⟨q₀,q₁,q₂⟩; rfl

/-- Exact independent first arrival and ordinary arrival pair under the state split. -/
theorem mpr_product_arrivals_split (A : Fin 3 → PMF ℕ) :
    (mprProductArrivals A).map mprQueueSplit =
      mprIndependentPair (A 0) (mprIndependentPair (A 1) (A 2)) := by
  classical
  ext z
  rw [PMF.map_apply, tsum_eq_single (mprQueueSplit.symm z)]
  · rw [if_pos (mprQueueSplit.apply_symm_apply z).symm, mpr_independent_pair_apply,
      mpr_independent_pair_apply, ← PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
      mprProductArrivals, Measure.toPMF_toMeasure, Measure.pi_singleton, Fin.prod_univ_three]
    simp only [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
    exact mul_assoc _ _ _
  · intro x hx
    rw [if_neg]
    intro he
    exact hx (mprQueueSplit.eq_symm_apply.mpr he.symm)

/-- Sample offered service jointly with the next interferer state. -/
def mprOfferedEnvironment {Ω : Type*} (P : PMF Ω)
    (decode : Ω → Finset (Fin 3) → Finset (Fin 3))
    (arrivals : PMF (ℕ × ℕ)) (p : Fin 3 → I) (q : ℕ × ℕ) : PMF (Bool × (ℕ × ℕ)) := by
  classical
  exact (mprAttemptsPMF (fun i => (p i : ℝ)) (fun i => (p i).2)).bind fun B =>
    P.bind fun ω =>
      let sat : Fin 3 → ℕ := ![1, q.1, q.2]
      let R := decode ω (mprTransmitSet sat B)
      arrivals.map fun a => (decide (0 ∈ R),
        q.1 - (if 1 ∈ R then 1 else 0) + a.1, q.2 - (if 2 ∈ R then 1 else 0) + a.2)

private theorem mpr_queue_split_saturated_update {Ω : Type*}
    (decode : Ω → Finset (Fin 3) → Finset (Fin 3)) (e₂ e₃ : Ω → Bool)
    (h₂ : ∀ w S, (1 : Fin 3) ∈ decode w S ↔ 1 ∈ S ∧ e₂ w = true)
    (h₃ : ∀ w S, (2 : Fin 3) ∈ decode w S ↔ 2 ∈ S ∧ e₃ w = true)
    (Q : Fin 3 → ℕ) (B : Fin 3 → Bool) (w : Ω) (a : Fin 3 → ℕ) :
    let R := decode w (mprTransmitSet (![1, Q 1, Q 2] : Fin 3 → ℕ) B)
    mprQueueSplit (queueStep Q (decode w (mprTransmitSet Q B)) a) =
      (Q 0 - (if 0 ∈ R then 1 else 0) + a 0,
        Q 1 - (if 1 ∈ R then 1 else 0) + a 1, Q 2 - (if 2 ∈ R then 1 else 0) + a 2) := by
  classical
  intro R
  apply Prod.ext
  · change Q 0 - (if 0 ∈ decode w (mprTransmitSet Q B) then 1 else 0) + a 0 =
      Q 0 - (if 0 ∈ R then 1 else 0) + a 0
    by_cases hQ : Q 0 = 0
    · simp [hQ]
    · have hT : mprTransmitSet Q B = mprTransmitSet (![1, Q 1, Q 2] : Fin 3 → ℕ) B := by
        ext i
        fin_cases i <;> simp [Nat.pos_of_ne_zero hQ]
      rw [hT]
  · apply Prod.ext
    · change Q 1 - (if 1 ∈ decode w (mprTransmitSet Q B) then 1 else 0) + a 1 =
        Q 1 - (if 1 ∈ R then 1 else 0) + a 1
      simp [R,h₂]
    · change Q 2 - (if 2 ∈ decode w (mprTransmitSet Q B) then 1 else 0) + a 2 =
        Q 2 - (if 2 ∈ R then 1 else 0) + a 2
      simp [R,h₃]

/-- Exogenous ordinary reception eligibility makes the physical slot exactly
the feed-forward slot under the state relabeling. -/
theorem mpr_actual_feed_forward_kernel {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (decode : Ω → Finset (Fin 3) → Finset (Fin 3))
    (hsub : ∀ w S, decode w S ⊆ S) (e₂ e₃ : Ω → Bool)
    (h₂ : ∀ w S, (1 : Fin 3) ∈ decode w S ↔ 1 ∈ S ∧ e₂ w = true)
    (h₃ : ∀ w S, (2 : Fin 3) ∈ decode w S ↔ 2 ∈ S ∧ e₃ w = true)
    (A : PMF (Fin 3 → ℕ)) (A₂₃ : PMF (ℕ × ℕ)) (lam : I)
    (hA : A.map mprQueueSplit = mprIndependentPair ((mprBernoulli lam).map Bool.toNat) A₂₃)
    (p : Fin 3 → I) (Q : Fin 3 → ℕ) :
    (mprQueueKernel (mprChannelOfMarks P decode hsub) A (fun i => (p i : ℝ)) (fun i => (p i).2) Q).map
      mprQueueSplit =
      mprFeedForwardKernel (mprOfferedEnvironment P decode A₂₃ p) lam (mprQueueSplit Q) := by
  classical
  let R (B : Fin 3 → Bool) (w : Ω) := decode w (mprTransmitSet (![1, Q 1, Q 2] : Fin 3 → ℕ) B)
  let update (B : Fin 3 → Bool) (w : Ω) (a : ℕ × (ℕ × ℕ)) :=
    (Q 0 - (if 0 ∈ R B w then 1 else 0) + a.1,
      Q 1 - (if 1 ∈ R B w then 1 else 0) + a.2.1, Q 2 - (if 2 ∈ R B w then 1 else 0) + a.2.2)
  have hpoint (B : Fin 3 → Bool) (w : Ω) :
      (A.map (queueStep Q (decode w (mprTransmitSet Q B)))).map mprQueueSplit =
        (A.map mprQueueSplit).map (update B w) := by
    rw [PMF.map_comp, PMF.map_comp]
    congr 1
    funext a
    exact mpr_queue_split_saturated_update decode e₂ e₃ h₂ h₃ Q B w a
  simp only [mprQueueKernel, mprFeedForwardKernel, mprOfferedEnvironment, PMF.map_bind,
    PMF.bind_bind, mpr_marked_reception_pmf, PMF.bind_map, Function.comp_apply]
  simp_rw [hpoint, hA, mprIndependentPair, PMF.map_bind, PMF.map_comp, PMF.bind_map]
  apply congrArg ((mprAttemptsPMF _ _).bind)
  funext B
  apply congrArg (P.bind)
  funext w
  let offer (a : ℕ × ℕ) : Bool × (ℕ × ℕ) :=
    (decide (0 ∈ R B w),
      Q 1 - (if 1 ∈ R B w then 1 else 0) + a.1,
      Q 2 - (if 2 ∈ R B w then 1 else 0) + a.2)
  change (mprBernoulli lam).bind (fun b => A₂₃.bind (fun a => PMF.pure (update B w (b.toNat, a)))) =
    A₂₃.bind (fun a => (mprBernoulli lam).bind (fun b =>
      PMF.pure (mprGeoGeoUpdate (Q 0) (offer a).1 b, (offer a).2)))
  rw [PMF.bind_comm (mprBernoulli lam) A₂₃]
  apply congrArg (A₂₃.bind)
  funext a
  apply congrArg ((mprBernoulli lam).bind)
  funext b
  congr 1
  by_cases h : 0 ∈ R B w <;> simp [mprGeoGeoUpdate, update, offer, h]

/-- The environmental part of a feed-forward slot is independent of the
first queue and of its fresh arrivals. -/
theorem mpr_feed_forward_kernel_environment {X : Type*} (M : X → PMF (Bool × X)) (lam : I)
    (z : ℕ × X) : (mprFeedForwardKernel M lam z).map Prod.snd = (M z.2).map Prod.snd := by
  rw [mprFeedForwardKernel, PMF.map_bind]
  simp only [PMF.map_comp]
  change ((M z.2).bind fun b => (mprBernoulli lam).map (Function.const Bool b.2)) = _
  simp only [PMF.map_const]
  rfl

/-- The next-state projection of the actual offered-service mark is the
ordinary two-interferer kernel with its physical service law. -/
theorem mpr_offered_environment_ordinary_kernel {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (decode : Ω → Finset (Fin 3) → Finset (Fin 3))
    (hsub : ∀ w S, decode w S ⊆ S) (e₂ e₃ : Ω → Bool)
    (h₂ : ∀ w S, (1 : Fin 3) ∈ decode w S ↔ 1 ∈ S ∧ e₂ w = true)
    (h₃ : ∀ w S, (2 : Fin 3) ∈ decode w S ↔ 2 ∈ S ∧ e₃ w = true)
    (lam p : Fin 3 → I) (q : ℕ × ℕ) :
    let A₂₃ := (mprIndependentPair (mprBernoulli (lam 1)) (mprBernoulli (lam 2))).map
      (fun b => (b.1.toNat, b.2.toNat))
    (mprOfferedEnvironment P decode A₂₃ p q).map Prod.snd =
      mprInterfererKernel (lam 1) (lam 2)
        (mprMarkInterfererLaw (fun i => (p i : ℝ)) (fun i => (p i).2) P 1 2 e₂ e₃) q := by
  intro A₂₃
  let A := mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat)
  let Q : Fin 3 → ℕ := ![0, q.1, q.2]
  have hArr : A.map mprQueueSplit = mprIndependentPair ((mprBernoulli (lam 0)).map Bool.toNat) A₂₃ := by
    change (mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat)).map mprQueueSplit = _
    rw [mpr_product_arrivals_split]
    congr 1
    simp only [A₂₃, mprIndependentPair, PMF.bind_map, PMF.map_bind, PMF.map_comp]
    rfl
  have hK := mpr_actual_feed_forward_kernel P decode hsub e₂ e₃ h₂ h₃ A A₂₃ (lam 0) hArr p Q
  have hproj := congrArg (fun μ : PMF (ℕ × (ℕ × ℕ)) => μ.map Prod.snd) hK
  rw [PMF.map_comp, mpr_feed_forward_kernel_environment] at hproj
  change (mprQueueKernel (mprChannelOfMarks P decode hsub) A _ _ Q).map (mprQueuePair 1 2) =
    (mprOfferedEnvironment P decode A₂₃ p q).map Prod.snd at hproj
  rw [← hproj]
  exact mpr_marked_queue_kernel_pair P decode hsub 1 2 e₂ e₃ h₂ h₃ A (lam 1) (lam 2)
    (mpr_bernoulli_product_arrivals_pair lam 1 2 (by decide)) _ _ Q

/-- The current offered-service event reads the actual reception marginal
with the first queue held backlogged. -/
theorem mpr_offered_environment_service_mean {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (decode : Ω → Finset (Fin 3) → Finset (Fin 3))
    (hsub : ∀ w S, decode w S ⊆ S) (A : PMF (ℕ × ℕ)) (p : Fin 3 → I) (q : ℕ × ℕ) :
    mprExpectation (mprOfferedEnvironment P decode A p q) (fun b => if b.1 then 1 else 0) =
      mprExpectation (mprAttemptsPMF (fun i => (p i : ℝ)) (fun i => (p i).2)) (fun B =>
        (mprChannelOfMarks P decode hsub).marginal (mprTransmitSet (![1,q.1,q.2] : Fin 3 → ℕ) B) 0) := by
  classical
  let f (b : Bool × (ℕ × ℕ)) : ℝ := if b.1 then 1 else 0
  have hf (b : Bool × (ℕ × ℕ)) : f b ∈ Icc (0 : ℝ) 1 := by
    unfold f
    split <;> norm_num
  have hconst (c : ℝ) : mprExpectation A (fun _ => c) = c := by
    rw [mprExpectation, tsum_mul_right, ← ENNReal.tsum_toReal_eq A.apply_ne_top, PMF.tsum_coe,
      ENNReal.toReal_one, one_mul]
  change mprExpectation _ f = _
  simp only [mprOfferedEnvironment, mpr_expectation_bind _ _ _ hf, mpr_expectation_map _ _ _ hf, f,
    decide_eq_true_eq, hconst]
  apply congrArg ((mprExpectation (mprAttemptsPMF _ _)))
  funext B
  rw [mprExpectation, tsum_fintype, mprChannelOfMarks, mprOfPointwise_marginal, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  split_ifs <;> simp

open Lean Elab Command in
run_cmd do
  for n in [``mpr_product_arrivals_split, ``mpr_actual_feed_forward_kernel, ``mpr_feed_forward_kernel_environment,
      ``mpr_offered_environment_ordinary_kernel,
      ``mpr_offered_environment_service_mean] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
