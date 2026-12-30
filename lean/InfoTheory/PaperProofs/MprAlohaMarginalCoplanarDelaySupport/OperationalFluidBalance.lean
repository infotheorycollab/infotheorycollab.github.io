import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalHistoryBalance
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalFluidErrors
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.FluidOccupation
import Lean.Util.CollectAxioms

/-! Fluid scaling of the actual persistent queue paths. -/

noncomputable section

open MeasureTheory Set Finset
open scoped BigOperators MeasureTheory

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- The persistent transmitting set at an integer path time. -/
def mprRecordedActive {N : ℕ} (initial : Fin N → ℕ) (L : ℕ)
    (h : List (MprSlot N)) (n : ℕ) : Finset (Fin N) :=
  mprTransmitSet (mprRecordedQueue initial L n h) (fun _ => true)

/-- The piecewise-linear scaled queue of a recorded path. -/
def mprRecordedFluidQueue {N : ℕ} (initial : Fin N → ℕ) (L : ℕ)
    (h : List (MprSlot N)) (r t : ℝ) (i : Fin N) : ℝ :=
  mprGridInterpolate r (fun n => (mprRecordedQueue initial L n h i : ℝ)) t

/-- The scaled cumulative arrival innovation minus the reception innovation. -/
def mprRecordedFluidError {N : ℕ} (C : MprChannel N) (initial : Fin N → ℕ)
    (L : ℕ) (h : List (MprSlot N)) (lam : Fin N → ℝ) (r t : ℝ) (i : Fin N) : ℝ :=
  mprGridInterpolate r (fun n => mprArrivalError L (fun a => (a i : ℝ)) (lam i) n h -
    mprReceptionError C initial L i n h) t

/-- The integer-time balance on the support of a persistent queue path. -/
theorem mpr_persistent_recorded_balance {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (hp : ∀ _i : Fin N, (1 : ℝ) ∈ Set.Icc 0 1)
    (initial : Fin N → ℕ) (L : ℕ) (h : List (MprSlot N))
    (hh : h ∈ (mprHistoryLaw C arrivals (fun _ => 1) hp initial L).support)
    (lam : Fin N → ℝ) (i : Fin N) (n : ℕ) (hn : n ≤ L) :
    (mprRecordedQueue initial L n h i : ℝ) = (initial i : ℝ) + lam i * n -
      (∑ k ∈ range n, C.vertex (mprRecordedActive initial L h k) i) +
      (mprArrivalError L (fun a => (a i : ℝ)) (lam i) n h -
        mprReceptionError C initial L i n h) := by
  induction n with
  | zero => simp [mprRecordedQueue_zero C arrivals _ hp initial L h hh,
      mprArrivalError, mprReceptionError, mprHistorySum]
  | succ n ih =>
    have hlt : n < L := hn
    have hbefore : mprHistoryQueue initial (mprHistoryPrefix L (n+1) h).tail =
        mprRecordedQueue initial L n h := by
      rw [mprRecordedQueue, mprHistoryPrefix, show L - n = L - (n+1) + 1 by omega,
        List.drop_add_one_eq_tail_drop]
    simp only [mprHistoryPrefix] at hbefore
    rw [mprRecordedQueue_succ C arrivals _ hp initial L n hlt h hh i,
      ih (Nat.le_of_succ_le hn), sum_range_succ, Nat.cast_succ]
    simp only [mprArrivalError, mprReceptionError, mprHistorySum, if_pos hlt, hbefore,
      mprRecordedActive, mprRecordedSlot, mprHistoryPrefix]
    ring

/-- Service accumulated across the fluid occupation counters is the
interpolation of its discrete cumulative service. -/
theorem mpr_gridOccupation_weighted {N : ℕ} (r : ℝ) (Srun : ℕ → Finset (Fin N))
    (f : Finset (Fin N) → ℝ) (t : ℝ) :
    (∑ S, f S * mprGridOccupation r Srun S t) =
      mprGridInterpolate r (fun n => ∑ k ∈ range n, f (Srun k)) t := by
  classical
  let n := ⌊r*t⌋₊
  let a := r*t - (n : ℝ)
  let hit (k : ℕ) (S : Finset (Fin N)) : ℝ := if Srun k = S then 1 else 0
  have hhit (k : ℕ) : (∑ S, f S * hit k S) = f (Srun k) := by
    simp [hit, mul_ite, eq_comm]
  have hsum : (∑ S, f S * ∑ k ∈ range n, hit k S) = ∑ k ∈ range n, f (Srun k) := by
    simp only [mul_sum]
    rw [sum_comm]
    simp only [hhit]
  have hlast : (∑ S, f S * (a * hit n S)) = a * f (Srun n) := by
    simp_rw [mul_left_comm (f _) a, ← mul_sum, hhit]
  simp only [mprGridOccupation, mprGridInterpolate, ← mul_div_assoc]
  change (∑ S, f S * ((∑ k ∈ range n, hit k S) + a * hit n S) / r) =
    ((1 - a) * (∑ k ∈ range n, f (Srun k)) + a * (∑ k ∈ range (n+1), f (Srun k))) / r
  simp_rw [mul_add]
  rw [← sum_div, sum_add_distrib, hsum, hlast, sum_range_succ]
  ring

theorem mpr_gridInterpolate_grid (r : ℝ) (hr : 0 < r) (X : ℕ → ℝ) (n : ℕ) :
    mprGridInterpolate r X ((n : ℝ) / r) = X n / r := by
  have hscale : r * ((n : ℝ) / r) = (n : ℝ) := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hr.ne']
  rw [mprGridInterpolate, hscale]
  simp

/-- Scaled queues remain nonnegative between consecutive grid points. -/
theorem mpr_recordedFluidQueue_nonneg {N : ℕ} (initial : Fin N → ℕ) (L : ℕ)
    (h : List (MprSlot N)) (r : ℝ) (hr : 0 < r) (t : ℝ) (ht : 0 ≤ t) (i : Fin N) :
    0 ≤ mprRecordedFluidQueue initial L h r t i := by
  let n := ⌊r*t⌋₊
  let a := r*t - (n : ℝ)
  have ha : 0 ≤ a := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hr.le ht))
  have ha' : a ≤ 1 := by
    dsimp [a, n]
    linarith only [Nat.lt_floor_add_one (r*t)]
  change 0 ≤ ((1 - a) * (mprRecordedQueue initial L n h i : ℝ) +
    a * (mprRecordedQueue initial L (n+1) h i : ℝ)) / r
  exact div_nonneg (add_nonneg
    (mul_nonneg (sub_nonneg.mpr ha') (Nat.cast_nonneg _))
    (mul_nonneg ha (Nat.cast_nonneg _))) hr.le

/-- At the slot grid the persistent active set includes every positive queue. -/
theorem mpr_recordedFluidQueue_active {N : ℕ} (initial : Fin N → ℕ) (L : ℕ)
    (h : List (MprSlot N)) (r : ℝ) (hr : 0 < r) (n : ℕ) (i : Fin N)
    (hpositive : 0 < mprRecordedFluidQueue initial L h r ((n : ℝ) / r) i) :
    i ∈ mprRecordedActive initial L h n := by
  rw [mprRecordedFluidQueue, mpr_gridInterpolate_grid r hr] at hpositive
  have hnat : 0 < mprRecordedQueue initial L n h i := by
    exact_mod_cast (div_pos_iff_of_pos_right hr).mp hpositive
  exact (mem_mprTransmitSet _ _ i).2 ⟨hnat, rfl⟩

/-- The interpolated persistent path satisfies the exact fluid-model balance
up to its centered stochastic error. -/
theorem mpr_persistent_fluid_balance {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (hp : ∀ _i : Fin N, (1 : ℝ) ∈ Set.Icc 0 1)
    (initial : Fin N → ℕ) (L : ℕ) (h : List (MprSlot N))
    (hh : h ∈ (mprHistoryLaw C arrivals (fun _ => 1) hp initial L).support)
    (lam : Fin N → ℝ) (r : ℝ) (hr : 0 < r) (t : ℝ) (i : Fin N)
    (horizon : ⌊r*t⌋₊ + 1 ≤ L) :
    mprRecordedFluidQueue initial L h r t i = (initial i : ℝ) / r + lam i * t -
      (∑ S, C.vertex S i * mprGridOccupation r (mprRecordedActive initial L h) S t) +
      mprRecordedFluidError C initial L h lam r t i := by
  rw [mprRecordedFluidQueue, mprRecordedFluidError, mpr_gridOccupation_weighted]
  simp only [mprGridInterpolate]
  let n := ⌊r*t⌋₊
  have hn : n ≤ L := (Nat.le_succ _).trans horizon
  rw [mpr_persistent_recorded_balance C arrivals hp initial L h hh lam i n hn,
    mpr_persistent_recorded_balance C arrivals hp initial L h hh lam i (n+1) horizon,
    Nat.cast_succ]
  field_simp [hr.ne'] <;> ring

/-- The fluid-scaled queue begins at the specified scaled initial state. -/
theorem mpr_recordedFluidQueue_initial {N : ℕ} (C : MprChannel N)
    (arrivals : PMF (Fin N → ℕ)) (p : Fin N → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (initial : Fin N → ℕ) (L : ℕ) (h : List (MprSlot N))
    (hh : h ∈ (mprHistoryLaw C arrivals p hp initial L).support) (r : ℝ) (i : Fin N) :
    mprRecordedFluidQueue initial L h r 0 i = (initial i : ℝ) / r := by
  simp [mprRecordedFluidQueue, mprGridInterpolate,
    mprRecordedQueue_zero C arrivals p hp initial L h hh]

open Lean Elab Command in
run_cmd do
  for n in #[``mpr_persistent_recorded_balance, ``mpr_gridOccupation_weighted,
      ``mpr_gridInterpolate_grid, ``mpr_recordedFluidQueue_nonneg, ``mpr_recordedFluidQueue_active,
      ``mpr_persistent_fluid_balance, ``mpr_recordedFluidQueue_initial] do
    let extra := (← Lean.collectAxioms n).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
