import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthTernaryOptimality
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Identifiability of finite Poisson mixtures

Count probabilities give all polynomial moments of the mixing weights
multiplied by the Poisson exponential factor. Interpolating at any single
support point isolates its weight.
-/

open Finset Polynomial
open scoped BigOperators
open InfoTheory
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The count rows at a finite set of distinct intensities are linearly
independent. -/
theorem finite_poisson_rows_independent (s : Finset ℝ) (c : ℝ → ℝ)
    (hzero : ∀ n : ℕ, ∑ x ∈ s, c x * poissonPmf x n = 0) :
    ∀ x ∈ s, c x = 0 := by
  classical
  let w (x : ℝ) := c x * Real.exp (-x)
  have hmoment (n : ℕ) : ∑ x ∈ s, w x * x ^ n = 0 := by
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have he (x : ℝ) : c x * poissonPmf x n = (w x * x ^ n) / (n.factorial : ℝ) := by
      unfold poissonPmf w
      ring
    have hh := hzero n
    simp_rw [he, ← Finset.sum_div] at hh
    exact (div_eq_zero_iff.mp hh).resolve_right hf
  have hpoly (P : ℝ[X]) : ∑ x ∈ s, w x * P.eval x = 0 := by
    simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro n _
    calc
      (∑ x ∈ s, w x * (P.coeff n * x ^ n)) = ∑ x ∈ s, P.coeff n * (w x * x ^ n) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = 0 := by rw [← Finset.mul_sum, hmoment, mul_zero]
  intro z hz
  let P : ℝ[X] := ∏ x ∈ s.erase z, (X - C x)
  have heval (x : ℝ) : P.eval x = ∏ y ∈ s.erase z, (x - y) := by
    simp [P, eval_prod]
  have hsingle : (∑ x ∈ s, w x * P.eval x) = w z * P.eval z := by
    apply Finset.sum_eq_single_of_mem z hz
    intro x hx hxz
    rw [heval, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hxz, hx⟩) (sub_self x), mul_zero]
  have hP : P.eval z ≠ 0 := by
    rw [heval]
    exact Finset.prod_ne_zero_iff.mpr fun x hx => sub_ne_zero.mpr (Finset.ne_of_mem_erase hx).symm
  have hz' : w z = 0 := by
    have hh := hpoly P
    rw [hsingle] at hh
    exact (mul_eq_zero.mp hh).resolve_right hP
  exact (mul_eq_zero.mp hz').resolve_right (Real.exp_ne_zero _)

/-- Two finite optimizers of the same peak-only channel have the same
output law. Equality in the divergence decomposition forces equality
at every output count. -/
theorem ShamaiOptimizer.optQ_eq {lam A : ℝ} (hlam : 0 < lam)
    (opt ref : ShamaiOptimizer lam A) : opt.optQ = ref.optQ := by
  let x (i : Fin opt.k) := opt.pts i + lam
  let v (i : Fin ref.k) := ref.pts i + lam
  let j : Fin ref.k := ⟨0, ref.hk⟩
  have hx (i : Fin opt.k) : 0 ≤ x i := add_nonneg (opt.pts_mem i).1 hlam.le
  have hv (i : Fin ref.k) : 0 ≤ v i := add_nonneg (ref.pts_mem i).1 hlam.le
  have hvj : 0 < v j := add_pos_of_nonneg_of_pos (ref.pts_mem j).1 hlam
  let P := mixLaw opt.w (poissonRows x hx)
  let Q := mixLaw ref.w (poissonRows v hv)
  have hP : P.pmf = opt.optQ := by
    funext y
    simp only [P, mixLaw, poissonRows, poissonLaw, x, ShamaiOptimizer.optQ, outputPmf,
      poissonPmf_eq_poissonTrans_zero]
  have hQ : Q.pmf = ref.optQ := by
    funext y
    simp only [Q, mixLaw, poissonRows, poissonLaw, v, ShamaiOptimizer.optQ, outputPmf,
      poissonPmf_eq_poissonTrans_zero]
  have hpos (y : ℕ) : 0 < Q.pmf y := by
    unfold Q mixLaw
    exact (mul_pos (ref.w_pos j) (by
      simpa only [poissonRows, poissonLaw, ← poissonPmf_eq_poissonTrans_zero] using
        poissonPmf_pos hvj y)).trans_le
      (Finset.single_le_sum (fun i _ => mul_nonneg (ref.w.nonneg i)
        ((poissonRows v hv i).nonneg y)) (Finset.mem_univ j))
  have hlog : Summable (fun y => P.pmf y * Real.log (Q.pmf y)) := by
    unfold P mixLaw
    simp only [Finset.sum_mul]
    apply summable_sum
    intro i _
    simpa only [mul_assoc, Q, poissonRows, poissonLaw] using
      (poissonOutput_crossEntropy_summable v hv ref.w j (ref.w_pos j) hvj (hx i)).mul_left (opt.w.pmf i)
  have hs := relativeTerm_summable P Q hlog
  have hd := dtpcMINats_eq_avg_poissonKL_sub_outputPmf hlam opt.pts (fun i => (opt.pts_mem i).1)
    opt.w ref.pts (fun i => (ref.pts_mem i).1) ref.w j (ref.w_pos j)
  change dtpcMINats lam opt.pts opt.w =
    (∑ i : Fin opt.k, opt.w.pmf i * poissonKL (opt.pts i + lam) ref.optQ) -
      countableRelativeEntropy opt.optQ ref.optQ at hd
  rw [opt.achieves] at hd
  have hsum : (∑ i : Fin opt.k, opt.w.pmf i * poissonKL (opt.pts i + lam) ref.optQ) ≤
      dtpcCapNats lam A A := by
    calc
      _ ≤ ∑ i : Fin opt.k, opt.w.pmf i * dtpcCapNats lam A A :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (ref.kkt_le (opt.pts i) (opt.pts_mem i).1 (opt.pts_mem i).2) (opt.w.nonneg i)
      _ = _ := by rw [← Finset.sum_mul, opt.w.sum_one, one_mul]
  have hnn (y : ℕ) : 0 ≤ relativeTerm (P.pmf y) (Q.pmf y) := relativeTerm_nonneg (P.nonneg y) (hpos y)
  have hz : (∑' y, relativeTerm (P.pmf y) (Q.pmf y)) = 0 := by
    rw [hP, hQ]
    exact le_antisymm (by change countableRelativeEntropy _ _ ≤ 0; linarith only [hd, hsum])
      (hP ▸ hQ ▸ tsum_nonneg hnn)
  rw [← hP, ← hQ]
  funext y
  have hz' := hs.sum_le_tsum ({y} : Finset ℕ) (fun j _ => hnn j)
  rw [Finset.sum_singleton, hz] at hz'
  have hsq := (sq_sqrt_sub_le_relativeTerm (P.nonneg y) (hpos y)).trans hz'
  have he := sub_eq_zero.mp ((sq_nonpos_iff _).mp hsq)
  rw [← Real.sq_sqrt (P.nonneg y), ← Real.sq_sqrt (Q.nonneg y), he]

/-- The weight assigned to any point is the same for every finite
peak-only optimizer. -/
theorem ShamaiOptimizer.weightAt_eq {lam A : ℝ} (hlam : 0 < lam)
    (opt ref : ShamaiOptimizer lam A) (z : ℝ) :
    (∑ i : Fin opt.k, if opt.pts i = z then opt.w.pmf i else 0) =
      ∑ i : Fin ref.k, if ref.pts i = z then ref.w.pmf i else 0 := by
  classical
  let s := (Finset.univ.image fun i : Fin opt.k => opt.pts i + lam) ∪
    (Finset.univ.image fun i : Fin ref.k => ref.pts i + lam)
  let w₁ (x : ℝ) := ∑ i : Fin opt.k, if opt.pts i + lam = x then opt.w.pmf i else 0
  let w₂ (x : ℝ) := ∑ i : Fin ref.k, if ref.pts i + lam = x then ref.w.pmf i else 0
  have hmem₁ (i : Fin opt.k) : opt.pts i + lam ∈ s :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hmem₂ (i : Fin ref.k) : ref.pts i + lam ∈ s :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hs {k : ℕ} (pts : Fin k → ℝ) (w : ProbDist (Fin k))
      (hmem : ∀ i, pts i + lam ∈ s) (n : ℕ) :
      (∑ x ∈ s, (∑ i : Fin k, if pts i + lam = x then w.pmf i else 0) * poissonPmf x n) =
        outputPmf lam pts w n := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    unfold outputPmf
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single_of_mem (pts i + lam) (hmem i)]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
  have hout : ∀ n, ∑ x ∈ s, (w₁ x - w₂ x) * poissonPmf x n = 0 := by
    intro n
    have h := congrFun (opt.optQ_eq hlam ref) n
    change outputPmf lam opt.pts opt.w n = outputPmf lam ref.pts ref.w n at h
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [hs opt.pts opt.w hmem₁ n, hs ref.pts ref.w hmem₂ n, h, sub_self]
  have hm : w₁ (z + lam) = w₂ (z + lam) := by
    by_cases hz : z + lam ∈ s
    · exact sub_eq_zero.mp (finite_poisson_rows_independent s (fun x => w₁ x - w₂ x) hout _ hz)
    · have h1 (i : Fin opt.k) : opt.pts i + lam ≠ z + lam :=
        fun h => hz (h ▸ hmem₁ i)
      have h2 (i : Fin ref.k) : ref.pts i + lam ≠ z + lam :=
        fun h => hz (h ▸ hmem₂ i)
      simp [w₁, w₂, h1, h2]
  simpa only [w₁, w₂, add_right_cancel_iff] using hm

/-- An atom of one finite optimizer occurs with the same weight in every
other finite optimizer of that channel. -/
theorem ShamaiOptimizer.atom_weight_eq {lam A : ℝ} (hlam : 0 < lam)
    (opt ref : ShamaiOptimizer lam A) (j : Fin ref.k) :
    ∃ i, opt.pts i = ref.pts j ∧ opt.w.pmf i = ref.w.pmf j := by
  classical
  have h := ShamaiOptimizer.weightAt_eq hlam opt ref (ref.pts j)
  have hsingleRef : (∑ i : Fin ref.k, if ref.pts i = ref.pts j then ref.w.pmf i else 0)
      = ref.w.pmf j := by
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp
    · intro i _ hij
      have hji : ref.pts i ≠ ref.pts j := fun eq => hij (ref.pts_inj eq)
      simp only [ite_eq_right hji]
  rw [hsingleRef] at h
  have hi : ∃ i, opt.pts i = ref.pts j := by
    by_contra! hn
    simp only [ite_eq_right (hn _), Finset.sum_const_zero] at h
    exact (ref.w_pos j).ne' h.symm
  obtain ⟨i, hj⟩ := hi
  refine ⟨i, hj, ?_⟩
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at h
  · rwa [ite_eq_left hj] at h
  · intro k _ hki
    have hkp : opt.pts k ≠ ref.pts j := fun eq => hki (opt.pts_inj (eq.trans hj.symm))
    simp only [ite_eq_right hkp]

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  for thm in [``InfoTheory.PaperProofs.PoissonChannelSupportBounds.finite_poisson_rows_independent,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.ShamaiOptimizer.optQ_eq,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.ShamaiOptimizer.weightAt_eq,
      ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.ShamaiOptimizer.atom_weight_eq] do
    let axioms ← Lean.collectAxioms thm
    let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
    unless unexpected.isEmpty do
      throwError "{thm} depends on non-standard axioms: {unexpected}"
