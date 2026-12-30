import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.CitedInputs
import Mathlib.Data.Fin.VecNotation

/-!
# From the three-atom divergence inequalities to capacity

The test law is the actual output of a finite Poisson input. The
countable-alphabet divergence decomposition converts its KKT conditions
into a certificate for peak-only capacity.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- Divergence decomposition for two finite Poisson input laws. -/
theorem dtpcMINats_eq_avg_poissonKL_sub_outputPmf {lam : ℝ} (hlam : 0 < lam)
    {k m : ℕ} (pts : Fin k → ℝ) (hpts : ∀ i, 0 ≤ pts i) (w : ProbDist (Fin k))
    (ref : Fin m → ℝ) (href : ∀ i, 0 ≤ ref i) (v : ProbDist (Fin m))
    (j : Fin m) (hj : 0 < v.pmf j) :
    dtpcMINats lam pts w =
      (∑ i : Fin k, w.pmf i * poissonKL (pts i + lam) (outputPmf lam ref v)) -
        countableRelativeEntropy (outputPmf lam pts w) (outputPmf lam ref v) := by
  let u : Fin k → ℝ := fun i => pts i + lam
  let r : Fin m → ℝ := fun i => ref i + lam
  have hu : ∀ i, 0 ≤ u i := fun i => add_nonneg (hpts i) hlam.le
  have hr : ∀ i, 0 ≤ r i := fun i => add_nonneg (href i) hlam.le
  have hjmean : 0 < r j := add_pos_of_nonneg_of_pos (href j) hlam
  let Q := mixLaw v (poissonRows r hr)
  have hlog (i : Fin k) : Summable (fun y : ℕ =>
      (poissonRows u hu i).pmf y * Real.log (Q.pmf y)) := by
    exact poissonOutput_crossEntropy_summable r hr v j hj hjmean (hu i)
  have hrow (i : Fin k) : (poissonRows u hu i).pmf = poissonPmf (pts i + lam) :=
    funext fun y => (poissonPmf_eq_poissonTrans_zero (pts i + lam) y).symm
  have hmix : (mixLaw w (poissonRows u hu)).pmf = outputPmf lam pts w := by
    ext y
    simp only [mixLaw, poissonRows, poissonLaw, outputPmf, u, poissonPmf_eq_poissonTrans_zero]
  have hQ : Q.pmf = outputPmf lam ref v := by
    ext y
    simp only [Q, mixLaw, poissonRows, poissonLaw, outputPmf, r, poissonPmf_eq_poissonTrans_zero]
  rw [dtpcMINats_eq_countableMI hlam.le pts hpts w,
    countableMI_eq_average_relative w (poissonRows u hu) Q hlog]
  simp only [poissonKL, hQ, hmix, hrow]

/-- A finite Poisson law with global KKT inequality and equality on its
atoms achieves peak-only capacity. -/
theorem dtpcCapNats_eq_of_finite_poisson_KKT {lam A C : ℝ} (hlam : 0 < lam)
    {m : ℕ} (ref : Fin m → ℝ) (href : ∀ i, 0 ≤ ref i ∧ ref i ≤ A)
    (v : ProbDist (Fin m)) (j : Fin m) (hj : 0 < v.pmf j)
    (hgap : ∀ x : ℝ, 0 ≤ x → x ≤ A → poissonKL (x + lam) (outputPmf lam ref v) ≤ C)
    (hcontacts : ∀ i, poissonKL (ref i + lam) (outputPmf lam ref v) = C) :
    dtpcCapNats lam A A = C ∧ dtpcMINats lam ref v = C := by
  have hI := dtpcMINats_eq_avg_poissonKL_sub_outputPmf hlam ref (fun i => (href i).1)
    v ref (fun i => (href i).1) v j hj
  simp_rw [hcontacts] at hI
  rw [← Finset.sum_mul, v.sum_one, one_mul] at hI
  have hself : countableRelativeEntropy (outputPmf lam ref v) (outputPmf lam ref v) = 0 := by
    simp [countableRelativeEntropy, relativeTerm_self]
  rw [hself, sub_zero] at hI
  have hQpos (y : ℕ) : 0 < outputPmf lam ref v y := by
    unfold outputPmf
    exact (mul_pos hj (poissonPmf_pos (add_pos_of_nonneg_of_pos (href j).1 hlam) y)).trans_le
      (Finset.single_le_sum (fun i _ => mul_nonneg (v.nonneg i)
        (poissonPmf_nonneg (add_nonneg (href i).1 hlam.le) y)) (Finset.mem_univ j))
  have hbound {k : ℕ} (pts : Fin k → ℝ) (hpts : ∀ i, 0 ≤ pts i ∧ pts i ≤ A)
      (w : ProbDist (Fin k)) : dtpcMINats lam pts w ≤ C := by
    rw [dtpcMINats_eq_avg_poissonKL_sub_outputPmf hlam pts (fun i => (hpts i).1)
      w ref (fun i => (href i).1) v j hj]
    have hKL : 0 ≤ countableRelativeEntropy (outputPmf lam pts w) (outputPmf lam ref v) := by
      unfold countableRelativeEntropy
      apply tsum_nonneg
      intro y
      apply relativeTerm_nonneg _ (hQpos y)
      exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (w.nonneg i) (poissonPmf_nonneg (add_nonneg (hpts i).1 hlam.le) y)
    calc
      _ ≤ ∑ i : Fin k, w.pmf i * poissonKL (pts i + lam) (outputPmf lam ref v) :=
        sub_le_self _ hKL
      _ ≤ ∑ i : Fin k, w.pmf i * C := by
        exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hgap (pts i) (hpts i).1 (hpts i).2) (w.nonneg i)
      _ = C := by rw [← Finset.sum_mul, w.sum_one, one_mul]
  let values : Set ℝ := {r | ∃ (k : ℕ) (pts : Fin k → ℝ) (w : ProbDist (Fin k)),
    (∀ i, 0 ≤ pts i ∧ pts i ≤ A) ∧ (∑ i : Fin k, w.pmf i * pts i) ≤ A ∧
      r = dtpcDiscreteMI lam k pts w}
  have hfit : dtpcDiscreteMI lam m ref v ∈ values := by
    refine ⟨m, ref, v, href, ?_, rfl⟩
    calc
      _ ≤ ∑ i : Fin m, v.pmf i * A := by
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (href i).2 (v.nonneg i)
      _ = A := by rw [← Finset.sum_mul, v.sum_one, one_mul]
  have hlog := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hupper (x : ℝ) (hx : x ∈ values) : x ≤ C / Real.log 2 := by
    obtain ⟨k, pts, w, hpts, _, rfl⟩ := hx
    apply (le_div_iff₀ hlog).2
    simpa only [dtpcMINats, mul_comm] using hbound pts hpts w
  have hsup_upper : sSup values ≤ C / Real.log 2 := csSup_le ⟨_, hfit⟩ hupper
  have hsup_lower := le_csSup (show BddAbove values from ⟨_, hupper⟩) hfit
  refine ⟨le_antisymm ?_ ?_, hI⟩
  · change Real.log 2 * sSup values ≤ C
    exact (mul_le_mul_of_nonneg_left hsup_upper hlog.le).trans_eq (by
      field_simp [hlog.ne'])
  · rw [← hI]
    exact mul_le_mul_of_nonneg_left hsup_lower hlog.le

/-- Explicit signed output expression for the two endpoint rows and one
interior row. It agrees with the finite input output when all weights are
positive and is defined for the small signed weights used by the IFT. -/
noncomputable def poissonTernaryOutput (lam A x p q : ℝ) (y : ℕ) : ℝ :=
  (1 - p - q) * poissonPmf lam y + q * poissonPmf (x + lam) y +
    p * poissonPmf (A + lam) y

/-- A genuine three-atom Poisson optimizer obtained from the global
inequality and the three matching divergence values. -/
theorem poissonTernaryOptimizer_of_kkt {lam A x p q : ℝ} (hlam : 0 < lam)
    (hx : 0 < x) (hxA : x < A) (hp : 0 < p) (hq : 0 < q) (hwl : 0 < 1 - p - q)
    (hgap : ∀ z : ℝ, 0 ≤ z → z ≤ A →
      poissonKL (z + lam) (poissonTernaryOutput lam A x p q) ≤
        poissonKL lam (poissonTernaryOutput lam A x p q))
    (hright : poissonKL (A + lam) (poissonTernaryOutput lam A x p q) =
      poissonKL lam (poissonTernaryOutput lam A x p q))
    (hmiddle : poissonKL (x + lam) (poissonTernaryOutput lam A x p q) =
      poissonKL lam (poissonTernaryOutput lam A x p q)) :
    ∃ opt : ShamaiOptimizer lam A, opt.k = 3 ∧
      opt.optQ = poissonTernaryOutput lam A x p q ∧
      ∃ i, opt.pts i = x ∧ opt.w.pmf i = q := by
  let pts : Fin 3 → ℝ := ![0, x, A]
  let w : ProbDist (Fin 3) :=
    { pmf := ![1 - p - q, q, p]
      nonneg := by
        intro i
        fin_cases i
        · exact hwl.le
        · exact hq.le
        · exact hp.le
      sum_one := by rw [Fin.sum_univ_three]; simp <;> ring }
  have hpma : ∀ i, 0 ≤ pts i ∧ pts i ≤ A := by
    intro i
    fin_cases i <;> simp [pts, hx.le, hxA.le, (hx.trans hxA).le]
  have hout : outputPmf lam pts w = poissonTernaryOutput lam A x p q := by
    ext y
    simp [outputPmf, pts, w, Fin.sum_univ_three, poissonTernaryOutput]
  have hpositive (i : Fin 3) : 0 < w.pmf i := by
    fin_cases i <;> simp [w, hp, hq, hwl]
  have hcts (i : Fin 3) : poissonKL (pts i + lam) (outputPmf lam pts w) =
      poissonKL lam (poissonTernaryOutput lam A x p q) := by
    rw [hout]
    fin_cases i <;> simp [pts, hright, hmiddle]
  have hopt := dtpcCapNats_eq_of_finite_poisson_KKT hlam pts hpma w 0 (hpositive 0)
    (by simpa only [hout] using hgap) hcts
  let opt : ShamaiOptimizer lam A :=
    { k := 3
      hk := by omega
      pts := pts
      w := w
      pts_inj := by
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp [pts, hx.ne', hx.ne, hxA.ne', hxA.ne, (hx.trans hxA).ne',
            (hx.trans hxA).ne] at hij ⊢
      pts_mem := hpma
      w_pos := hpositive
      achieves := hopt.2.trans hopt.1.symm
      kkt_le := fun z hz hzA => by rw [hout, hopt.1]; exact hgap z hz hzA
      kkt_eq := fun i => (hcts i).trans hopt.1.symm
      endpoints := ⟨⟨0, rfl⟩, ⟨2, rfl⟩⟩ }
  exact ⟨opt, rfl, hout, 1, rfl, rfl⟩

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.dtpcMINats_eq_avg_poissonKL_sub_outputPmf,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.dtpcCapNats_eq_of_finite_poisson_KKT,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.poissonTernaryOptimizer_of_kkt] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
