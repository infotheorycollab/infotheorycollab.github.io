import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryStationarity

/-!
# Exact peak-only KKT test for the stationary binary Poisson prior

An endpoint-equalizing binary prior achieves the peak-only capacity exactly when
its entire divergence curve lies below the common endpoint divergence.
-/

open scoped BigOperators
open Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

set_option maxHeartbeats 800000 in
/-- Necessary and sufficient peak-only KKT inequalities for a stationary endpoint prior. -/
theorem peak_only_binary_optimal_iff_kkt {lo A p : ℝ}
    (hlo : 0 < lo) (hA : 0 < A) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hstat : poissonKL (lo + A) (twoPointQ lo A p) = poissonKL lo (twoPointQ lo A p)) :
    dtpcCapNats lo A A = binaryMI lo A p ↔
      ∀ x ∈ Icc (0 : ℝ) A, poissonKL (x + lo) (twoPointQ lo A p) ≤
        poissonKL lo (twoPointQ lo A p) := by
  let w := binaryProbDist hp₀.le hp₁.le
  let pts := binaryPts A
  have hpts (i : Fin 2) : pts i ∈ Icc (0 : ℝ) A := by
    fin_cases i <;> simp [pts, binaryPts, mem_Icc, hA.le]
  let vals := {v : ℝ | ∃ (k : ℕ) (xs : Fin k → ℝ) (ws : ProbDist (Fin k)),
    (∀ i : Fin k, 0 ≤ xs i ∧ xs i ≤ A) ∧
    (∑ i : Fin k, ws.pmf i * xs i) ≤ A ∧ v = dtpcDiscreteMI lo k xs ws}
  have hCap : dtpcCapNats lo A A = Real.log 2 * sSup vals := rfl
  have hlog₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hbound : BddAbove vals := by
    refine ⟨(2 + Real.log 2 * (A + lo)) / Real.log 2, ?_⟩
    rintro v ⟨k, xs, ws, hxs, _, rfl⟩
    have hshift : dtpcDiscreteMI lo k xs ws = dtpcDiscreteMI 0 k (fun i => xs i + lo) ws := by
      unfold dtpcDiscreteMI
      simp [poissonTrans]
    rw [hshift]
    exact frozenMI_le_bound (fun i => xs i + lo) ws
      (fun i => ⟨by linarith [(hxs i).1], by linarith [(hxs i).2]⟩)
  have hfeas {k : ℕ} (xs : Fin k → ℝ) (ws : ProbDist (Fin k))
      (hxs : ∀ i, xs i ∈ Icc (0 : ℝ) A) :
      dtpcDiscreteMI lo k xs ws ∈ vals := by
    refine ⟨k, xs, ws, fun i => hxs i, ?_, rfl⟩
    calc
      (∑ i : Fin k, ws.pmf i * xs i) ≤ ∑ i : Fin k, ws.pmf i * A :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxs i).2 (ws.nonneg i)
      _ = A := by rw [← Finset.sum_mul, ws.sum_one, one_mul]
  have hMI (k : ℕ) (xs : Fin k → ℝ) (ws : ProbDist (Fin k))
      (hxs : ∀ i, xs i ∈ Icc (0 : ℝ) A) :
      dtpcMINats lo xs ws ≤ dtpcCapNats lo A A := by
    rw [hCap]
    exact mul_le_mul_of_nonneg_left (le_csSup hbound (hfeas xs ws hxs)) hlog₂.le
  have hbMi : binaryMI lo A p = dtpcMINats lo pts w := by
    unfold binaryMI
    rw [dite_eq_left ⟨hp₀.le, hp₁.le⟩]
  have hbval : binaryMI lo A p = poissonKL lo (twoPointQ lo A p) := by
    rw [binaryMI_eq_avg_KL hlo hA hp₀ hp₁, hstat]
    ring
  constructor
  · intro hCapEq x hx
    let u := fun i : Fin 2 => pts i + lo
    have hu (i : Fin 2) : 0 ≤ u i := add_nonneg (hpts i).1 hlo.le
    let rows := poissonRows u hu
    let row := poissonLaw (x + lo) (add_nonneg hx.1 hlo.le)
    have hMix : (mixLaw w rows).pmf = twoPointQ lo A p :=
      funext (twoPointLaw_pmf hlo hA hp₀.le hp₁.le)
    have hq (n : ℕ) : 0 < (mixLaw w rows).pmf n := by
      rw [hMix]
      unfold twoPointQ
      exact add_pos (mul_pos (by linarith) (poissonPmf_pos hlo n))
        (mul_pos hp₀ (poissonPmf_pos (add_pos hlo hA) n))
    obtain ⟨C, hC⟩ := twoPointQ_log_bound hlo hA hp₀ hp₁
    have hlogs (i : Fin 2) :
        Summable (fun n => (rows i).pmf n * Real.log ((mixLaw w rows).pmf n)) := by
      simp_rw [hMix]
      exact poisson_crossEntropy_summable_of_log_bound (hu i) hC
    have hlogr : Summable (fun n => row.pmf n * Real.log ((mixLaw w rows).pmf n)) := by
      simp_rw [hMix]
      exact poisson_crossEntropy_summable_of_log_bound (add_nonneg hx.1 hlo.le) hC
    have hm : countableMI w rows = binaryMI lo A p := by
      rw [hbMi, dtpcMINats_eq_countableMI hlo.le pts (fun i => (hpts i).1) w]
    have hopt (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
        countableMI (appendLaw w s hs hs') (Fin.lastCases row rows) ≤ countableMI w rows := by
      let xs : Fin 3 → ℝ := Fin.lastCases x pts
      have hxs (i : Fin 3) : xs i ∈ Icc (0 : ℝ) A := by
        refine Fin.lastCases (motive := fun i => xs i ∈ Icc 0 A) ?_ (fun j => ?_) i
        · simpa only [xs, Fin.lastCases_last] using hx
        · simpa only [xs, Fin.lastCases_castSucc] using hpts j
      have hrows : poissonRows (fun i => xs i + lo) (fun i => add_nonneg (hxs i).1 hlo.le) =
          Fin.lastCases row rows := by
        funext i
        refine Fin.lastCases (motive := fun i => poissonRows (fun j => xs j + lo)
          (fun j => add_nonneg (hxs j).1 hlo.le) i = Fin.lastCases row rows i) ?_ (fun j => ?_) i
        · change poissonLaw (xs (Fin.last 2) + lo) _ = Fin.lastCases row rows (Fin.last 2)
          rw [Fin.lastCases_last]
          unfold xs row
          simp only [Fin.lastCases_last]
        · simp [rows, xs, u, poissonRows]
      rw [hm, ← hCapEq, ← hrows, ← dtpcMINats_eq_countableMI hlo.le xs (fun i => (hxs i).1)]
      exact hMI 3 xs (appendLaw w s hs hs') hxs
    have hh := relativeEntropy_le_of_optimal w rows row hq hlogs hlogr hopt
    have hrpmf : row.pmf = poissonPmf (x + lo) :=
      funext (fun n => (poissonPmf_eq_poissonTrans_zero (x + lo) n).symm)
    rw [hMix, hrpmf, hm, hbval] at hh
    exact hh
  · intro hkkt
    have hlow : binaryMI lo A p ≤ dtpcCapNats lo A A := by
      rw [hbMi]
      exact hMI 2 pts w hpts
    apply le_antisymm _ hlow
    rw [hCap, ← le_div_iff₀' hlog₂]
    refine csSup_le ⟨_, hfeas pts w hpts⟩ ?_
    rintro v ⟨k, xs, ws, hxs, _, rfl⟩
    rw [le_div_iff₀' hlog₂]
    change dtpcMINats lo xs ws ≤ binaryMI lo A p
    rw [dtpcMINats_eq_avg_poissonKL_sub_twoPointQ hlo hA hp₀ hp₁ xs (fun i => (hxs i).1) ws,
      hbval]
    have hnn := countableRelativeEntropy_twoPointQ_nonneg hlo hA hp₀ hp₁ xs (fun i => (hxs i).1) ws
    apply (sub_le_self _ hnn).trans
    calc
      _ ≤ ∑ i : Fin k, ws.pmf i * poissonKL lo (twoPointQ lo A p) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hkkt (xs i) (hxs i)) (ws.nonneg i)
      _ = _ := by rw [← Finset.sum_mul, ws.sum_one, one_mul]

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.peak_only_binary_optimal_iff_kkt
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
