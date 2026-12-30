import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeoGeoMarginalLaw
import Lean.Util.CollectAxioms

/-! The autonomous two-interferer queue with fresh arrival and service marks. -/

open unitInterval
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

/-- An independent pair of draws. -/
def mprIndependentPair {X Y : Type*} (P : PMF X) (Q : PMF Y) : PMF (X × Y) :=
  P.bind fun x => Q.map (Prod.mk x)

theorem mpr_independent_pair_fst {X Y : Type*} (P : PMF X) (Q : PMF Y) :
    (mprIndependentPair P Q).map Prod.fst = P := by
  simp only [mprIndependentPair, PMF.map_bind, PMF.map_comp]
  change (P.bind fun x => Q.map (Function.const Y x)) = P
  simp [PMF.map_const, PMF.bind_pure]

theorem mpr_independent_pair_snd {X Y : Type*} (P : PMF X) (Q : PMF Y) :
    (mprIndependentPair P Q).map Prod.snd = Q := by
  simp only [mprIndependentPair, PMF.map_bind, PMF.map_comp]
  change (P.bind fun _ => Q.map id) = Q
  simp [PMF.map_id, PMF.bind_const]

theorem mpr_independent_pair_apply {X Y : Type*} (P : PMF X) (Q : PMF Y) (x : X) (y : Y) :
    mprIndependentPair P Q (x, y) = P x * Q y := by
  classical
  rw [mprIndependentPair, PMF.bind_apply, tsum_eq_single x]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro b hb
      simp [hb.symm]
  · intro a ha
    rw [PMF.map_apply]
    simp [ha.symm]

/-- Applying independent coordinate kernels to an independent pair
gives the product of the two pushed-forward laws. -/
theorem mpr_independent_pair_bind {X Y U V : Type*} (P : PMF X) (Q : PMF Y)
    (K : X → PMF U) (L : Y → PMF V) :
    (mprIndependentPair P Q).bind (fun x => mprIndependentPair (K x.1) (L x.2)) =
      mprIndependentPair (P.bind K) (Q.bind L) := by
  unfold mprIndependentPair
  simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind]
  apply congrArg (P.bind)
  funext x
  exact PMF.bind_comm Q (K x) fun y u => (L y).map (Prod.mk u)

/-- The interferers may share service marks, while their arrivals are independent.
A potential service at an empty queue is unused. -/
def mprInterfererKernel (lam₂ lam₃ : I) (D : PMF (Bool × Bool))
    (q : ℕ × ℕ) : PMF (ℕ × ℕ) :=
  D.bind fun d => (mprIndependentPair (mprBernoulli lam₂) (mprBernoulli lam₃)).map fun a =>
    (mprGeoGeoUpdate q.1 d.1 a.1, mprGeoGeoUpdate q.2 d.2 a.2)

theorem mpr_interferer_kernel_fst (lam₂ lam₃ : I) (D : PMF (Bool × Bool))
    (s : I) (hD : D.map Prod.fst = mprBernoulli s) (q : ℕ × ℕ) :
    (mprInterfererKernel lam₂ lam₃ D q).map Prod.fst = mprGeoGeoKernel lam₂ s q.1 := by
  let A := mprIndependentPair (mprBernoulli lam₂) (mprBernoulli lam₃)
  have hA := mpr_independent_pair_fst (mprBernoulli lam₂) (mprBernoulli lam₃)
  calc
    _ = D.bind (fun d => (A.map Prod.fst).map (mprGeoGeoUpdate q.1 d.1)) := by
      simp only [mprInterfererKernel, PMF.map_bind, PMF.map_comp]
      rfl
    _ = (D.map Prod.fst).bind (fun d => (mprBernoulli lam₂).map (mprGeoGeoUpdate q.1 d)) := by
      rw [PMF.bind_map]
      simp only [A, hA] <;> rfl
    _ = _ := by rw [hD]; rfl

theorem mpr_interferer_kernel_snd (lam₂ lam₃ : I) (D : PMF (Bool × Bool))
    (s : I) (hD : D.map Prod.snd = mprBernoulli s) (q : ℕ × ℕ) :
    (mprInterfererKernel lam₂ lam₃ D q).map Prod.snd = mprGeoGeoKernel lam₃ s q.2 := by
  let A := mprIndependentPair (mprBernoulli lam₂) (mprBernoulli lam₃)
  have hA := mpr_independent_pair_snd (mprBernoulli lam₂) (mprBernoulli lam₃)
  calc
    _ = D.bind (fun d => (A.map Prod.snd).map (mprGeoGeoUpdate q.2 d.2)) := by
      simp only [mprInterfererKernel, PMF.map_bind, PMF.map_comp]
      rfl
    _ = (D.map Prod.snd).bind (fun d => (mprBernoulli lam₃).map (mprGeoGeoUpdate q.2 d)) := by
      rw [PMF.bind_map]
      simp only [A, hA] <;> rfl
    _ = _ := by rw [hD]; rfl

theorem mpr_interferer_independent_kernel (lam₂ lam₃ srv₂ srv₃ : I) (q : ℕ × ℕ) :
    mprInterfererKernel lam₂ lam₃ (mprIndependentPair (mprBernoulli srv₂) (mprBernoulli srv₃)) q =
      mprIndependentPair (mprGeoGeoKernel lam₂ srv₂ q.1) (mprGeoGeoKernel lam₃ srv₃ q.2) := by
  let K₂ := fun d => (mprBernoulli lam₂).map (mprGeoGeoUpdate q.1 d)
  let K₃ := fun d => (mprBernoulli lam₃).map (mprGeoGeoUpdate q.2 d)
  have hmap (d : Bool × Bool) :
      (mprIndependentPair (mprBernoulli lam₂) (mprBernoulli lam₃)).map
        (fun a => (mprGeoGeoUpdate q.1 d.1 a.1, mprGeoGeoUpdate q.2 d.2 a.2)) =
      mprIndependentPair (K₂ d.1) (K₃ d.2) := by
    simp only [mprIndependentPair, K₂, K₃, PMF.map_bind, PMF.map_comp, PMF.bind_map]
    rfl
  unfold mprInterfererKernel
  simp_rw [hmap]
  exact mpr_independent_pair_bind _ _ K₂ K₃

/-- The autonomous Channel I law has independent geometric-service
coordinates at stationarity. -/
theorem mpr_interferer_independent_invariant (lam₂ lam₃ srv₂ srv₃ : I)
    (h₂ : (lam₂ : ℝ) < srv₂) (h₃ : (lam₃ : ℝ) < srv₃) :
    let π := mprIndependentPair (mprGeoGeoStationary lam₂ srv₂ h₂)
      (mprGeoGeoStationary lam₃ srv₃ h₃)
    π.bind (mprInterfererKernel lam₂ lam₃ (mprIndependentPair
      (mprBernoulli srv₂) (mprBernoulli srv₃))) = π := by
  intro π
  have hK : mprInterfererKernel lam₂ lam₃
      (mprIndependentPair (mprBernoulli srv₂) (mprBernoulli srv₃)) = fun x =>
        mprIndependentPair (mprGeoGeoKernel lam₂ srv₂ x.1) (mprGeoGeoKernel lam₃ srv₃ x.2) :=
    funext (mpr_interferer_independent_kernel lam₂ lam₃ srv₂ srv₃)
  rw [hK]
  change (mprIndependentPair _ _).bind (fun x =>
      mprIndependentPair (mprGeoGeoKernel lam₂ srv₂ x.1) (mprGeoGeoKernel lam₃ srv₃ x.2)) = π
  rw [mpr_independent_pair_bind, mpr_geo_stationary_invariant, mpr_geo_stationary_invariant] <;> rfl

def mprServiceProbability (p q : I) : I :=
  ⟨(p : ℝ) * q, mul_nonneg p.2.1 q.2.1,
    (mul_le_of_le_one_right p.2.1 q.2.2).trans p.2.2⟩

/-- Channel A shares the success coin and uses distinct access coins. -/
def mprPositiveServiceMarks (p₂ p₃ q : I) : PMF (Bool × Bool) :=
  (mprBernoulli q).bind fun u =>
    (mprIndependentPair (mprBernoulli p₂) (mprBernoulli p₃)).map fun b =>
      (b.1 && u, b.2 && u)

theorem mpr_and_bernoulli (p q : I) :
    ((mprBernoulli q).bind fun u => (mprBernoulli p).map (fun b => b && u)) =
      mprBernoulli (mprServiceProbability p q) := by
  classical
  ext b
  cases b <;>
    simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype, Fintype.sum_bool, mpr_bernoulli_apply,
      mprServiceProbability, Bool.false_and, Bool.true_and, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, zero_add, add_zero, mul_zero]
  · have hsum : ENNReal.ofReal (p : ℝ) + ENNReal.ofReal (1 - (p : ℝ)) = 1 := by
      rw [← ENNReal.ofReal_add p.2.1 (sub_nonneg.mpr p.2.2)]
      simp
    rw [hsum, mul_one, ← ENNReal.ofReal_mul q.2.1,
      ← ENNReal.ofReal_add (mul_nonneg q.2.1 (sub_nonneg.mpr p.2.2)) (sub_nonneg.mpr q.2.2)]
    congr 1
    ring
  · rw [← ENNReal.ofReal_mul q.2.1]
    congr 1
    ring

theorem mpr_positive_marks_fst (p₂ p₃ q : I) :
    (mprPositiveServiceMarks p₂ p₃ q).map Prod.fst = mprBernoulli (mprServiceProbability p₂ q) := by
  rw [mprPositiveServiceMarks, PMF.map_bind]
  refine Eq.trans (congrArg ((mprBernoulli q).bind) ?_) (mpr_and_bernoulli p₂ q)
  funext u
  rw [PMF.map_comp]
  change (mprIndependentPair (mprBernoulli p₂) (mprBernoulli p₃)).map
      ((fun b : Bool => b && u) ∘ Prod.fst) = _
  rw [← PMF.map_comp, mpr_independent_pair_fst]

theorem mpr_positive_marks_snd (p₂ p₃ q : I) :
    (mprPositiveServiceMarks p₂ p₃ q).map Prod.snd = mprBernoulli (mprServiceProbability p₃ q) := by
  rw [mprPositiveServiceMarks, PMF.map_bind]
  refine Eq.trans (congrArg ((mprBernoulli q).bind) ?_) (mpr_and_bernoulli p₃ q)
  funext u
  rw [PMF.map_comp]
  change (mprIndependentPair (mprBernoulli p₂) (mprBernoulli p₃)).map
      ((fun b : Bool => b && u) ∘ Prod.snd) = _
  rw [← PMF.map_comp, mpr_independent_pair_snd]

open Lean Elab Command in
run_cmd do
  for n in [``mpr_independent_pair_fst, ``mpr_independent_pair_snd, ``mpr_independent_pair_apply,
      ``mpr_independent_pair_bind, ``mpr_interferer_kernel_fst, ``mpr_interferer_kernel_snd,
      ``mpr_interferer_independent_kernel, ``mpr_interferer_independent_invariant,
      ``mpr_and_bernoulli, ``mpr_positive_marks_fst, ``mpr_positive_marks_snd] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
