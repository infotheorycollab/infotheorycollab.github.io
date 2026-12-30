import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.InterfererIterates
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.PairedServiceHistory
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.BoundedPmfExpectation
import Lean.Util.CollectAxioms

/-! Actual conditional queue laws given a finite history of potential services. -/

open Set unitInterval
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

/-- Independent service marks ordered with the most recent slot first. -/
def mprMarkHistory {X : Type*} (P : PMF X) : (n : ℕ) → PMF (Fin n → X)
  | 0 => PMF.pure (fun i => Fin.elim0 i)
  | n + 1 => P.bind fun b => (mprMarkHistory P n).map (Fin.cons b)

def mprConditionalQueue (lam : I) : {n : ℕ} → (Fin n → Bool) → PMF ℕ
  | 0, _ => PMF.pure 0
  | _ + 1, u => (mprConditionalQueue lam (Fin.tail u)).bind fun q =>
      (mprBernoulli lam).map (mprGeoGeoUpdate q (u 0))

/-- Conditional on all shared marks, each interferer depends on its own
potential-service history and uses its own independent arrivals. -/
theorem mpr_interferer_history_mixture (lam₂ lam₃ : I) (D : PMF (Bool × Bool)) (n : ℕ) :
    mprInterfererIterate lam₂ lam₃ D n =
      (mprMarkHistory D n).bind fun u =>
        mprIndependentPair (mprConditionalQueue lam₂ (serviceHistoryFst u))
          (mprConditionalQueue lam₃ (serviceHistorySnd u)) := by
  induction n with
  | zero => simp [mprInterfererIterate, mprMarkHistory, mprConditionalQueue, mprIndependentPair, PMF.pure_map]
  | succ n ih =>
    let P := mprMarkHistory D n
    let K₂ (x : ℕ) (b : Bool) := (mprBernoulli lam₂).map (mprGeoGeoUpdate x b)
    let K₃ (x : ℕ) (b : Bool) := (mprBernoulli lam₃).map (mprGeoGeoUpdate x b)
    have hK (q : ℕ × ℕ) :
        mprInterfererKernel lam₂ lam₃ D q = D.bind (fun b =>
          mprIndependentPair (K₂ q.1 b.1) (K₃ q.2 b.2)) := by
      apply congrArg (D.bind)
      funext b
      simp only [K₂, K₃, mprIndependentPair, PMF.map_bind, PMF.map_comp, PMF.bind_map]
      rfl
    let Q (u : Fin n → Bool × Bool) := mprIndependentPair
      (mprConditionalQueue lam₂ (serviceHistoryFst u)) (mprConditionalQueue lam₃ (serviceHistorySnd u))
    let F (u : Fin n → Bool × Bool) (b : Bool × Bool) := mprIndependentPair
      ((mprConditionalQueue lam₂ (serviceHistoryFst u)).bind fun x => K₂ x b.1)
      ((mprConditionalQueue lam₃ (serviceHistorySnd u)).bind fun x => K₃ x b.2)
    have hStep (u : Fin n → Bool × Bool) : (Q u).bind (mprInterfererKernel lam₂ lam₃ D) =
        D.bind (F u) := by
      change (Q u).bind (fun q => mprInterfererKernel lam₂ lam₃ D q) = _
      simp_rw [hK]
      rw [PMF.bind_comm (Q u) D]
      apply congrArg (D.bind)
      funext b
      exact mpr_independent_pair_bind _ _ (fun x => K₂ x b.1) (fun x => K₃ x b.2)
    let G (u : Fin (n + 1) → Bool × Bool) := mprIndependentPair
      (mprConditionalQueue lam₂ (serviceHistoryFst u)) (mprConditionalQueue lam₃ (serviceHistorySnd u))
    have hCons (u : Fin n → Bool × Bool) (b : Bool × Bool) : G (Fin.cons b u) = F u b := by
      simp only [G, F, serviceHistoryFst_cons, serviceHistorySnd_cons, mprConditionalQueue,
        Fin.tail_cons, Fin.cons_zero, K₂, K₃]
    calc
      _ = (P.bind Q).bind (mprInterfererKernel lam₂ lam₃ D) := by
        rw [mprInterfererIterate, ih]
      _ = P.bind (fun u => D.bind (F u)) := by
        rw [PMF.bind_bind]
        exact congrArg (P.bind) (funext hStep)
      _ = D.bind (fun b => P.bind fun u => F u b) := PMF.bind_comm P D F
      _ = _ := by
        change D.bind (fun b => P.bind fun u => F u b) = (mprMarkHistory D (n + 1)).bind G
        rw [mprMarkHistory, PMF.bind_bind]
        apply congrArg (D.bind)
        funext b
        rw [PMF.bind_map]
        exact congrArg (P.bind) (funext fun u => (hCons u b).symm)

/-- The finite history expectation coincides with the product-weight expectation. -/
theorem mpr_mark_history_expectation {X : Type*} [Fintype X] (P : PMF X) (n : ℕ)
    (f : (Fin n → X) → ℝ) (hf : ∀ u, f u ∈ Icc (0 : ℝ) 1) :
    mprExpectation (mprMarkHistory P n) f = prodExpect (fun b => (P b).toReal) f := by
  induction n with
  | zero =>
    rw [mprMarkHistory, mpr_expectation_pure]
    simp [prodExpect, prodWeight]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    rw [mprMarkHistory, mpr_expectation_bind _ _ _ hf, prodExpect_succ]
    change (∑' b, (P b).toReal * mprExpectation ((mprMarkHistory P n).map (Fin.cons b)) f) = _
    rw [tsum_fintype]
    apply Finset.sum_congr rfl
    intro b _
    congr 1
    rw [mpr_expectation_map _ _ _ hf]
    apply ih
    intro u
    exact hf (Fin.cons b u)

/-- Taking one coordinate of all marks yields an independent history with
the corresponding one-time marginal. -/
theorem mpr_mark_history_map {X Y : Type*} (P : PMF X) (e : X → Y) (n : ℕ) :
    (mprMarkHistory P n).map (fun u i => e (u i)) = mprMarkHistory (P.map e) n := by
  induction n with
  | zero =>
    simp only [mprMarkHistory, PMF.pure_map]
    exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    let consX (b : X) (u : Fin n → X) : Fin (n + 1) → X := Fin.cons b u
    let consY (b : Y) (u : Fin n → Y) : Fin (n + 1) → Y := Fin.cons b u
    let pushTail (u : Fin n → X) : Fin n → Y := fun i => e (u i)
    let pushFull (u : Fin (n + 1) → X) : Fin (n + 1) → Y := fun i => e (u i)
    have hCons (b : X) : pushFull ∘ consX b = consY (e b) ∘ pushTail := by
      funext u i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [pushFull, pushTail, consX, consY]
    simp only [mprMarkHistory, PMF.map_bind, PMF.bind_map, PMF.map_comp]
    apply congrArg (P.bind)
    funext b
    change (mprMarkHistory P n).map (pushFull ∘ consX b) =
      (mprMarkHistory (P.map e) n).map (consY (e b))
    rw [hCons b, ← PMF.map_comp, ih]

open Lean Elab Command in
run_cmd do
  for n in [``mpr_interferer_history_mixture, ``mpr_mark_history_expectation, ``mpr_mark_history_map] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
