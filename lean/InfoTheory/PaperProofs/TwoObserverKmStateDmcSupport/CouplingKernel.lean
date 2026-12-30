import InfoTheory.PaperProofs.ShearerGibbsStabilitySupport.Transport

/-! One-step coupling with an untouched side variable. The conditional kernel
and its finite row sums specialize the private construction of
ShearerGibbsStabilitySupport.Transport. -/
noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
namespace Coupling
open InfoTheory.Bridge InfoTheory.Known.Operational ShearerGibbsStability
variable {S T : Type*} [Fintype S] [Fintype T]

theorem mean_maxCoupling_mismatch (P Q : ProbDist S) :
    mean (maxCoupling P Q) (fun x => mismatch x.1 x.2) = tvDistance P Q := by
  classical
  rw [← maxCoupling_estErrorProb P Q]
  unfold mean mismatch estErrorProb
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x.1 = x.2 <;> simp [h, eq_comm]

noncomputable def headCoupling (P : ProbDist (S × T)) (t : T) :
    ProbDist (S × S) :=
  maxCoupling (conditionalRow P t) P.fst

noncomputable def headKernel (P : ProbDist (S × T)) : DMC (T × T) (S × S) where
  trans t s := (headCoupling P t.1).pmf s
  nonneg t s := (headCoupling P t.1).nonneg s
  sum_one t := (headCoupling P t.1).sum_one

def interleave : ((T × T) × (S × S)) ≃ ((S × T) × (S × T)) where
  toFun z := ((z.2.1, z.1.1), (z.2.2, z.1.2))
  invFun z := ((z.1.2, z.2.2), (z.1.1, z.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Attach a maximal coupling of the head coordinates to a coupling of the tails. -/
noncomputable def liftCoupling (P : ProbDist (S × T)) (R : ProbDist (T × T)) :
    ProbDist ((S × T) × (S × T)) :=
  ((headKernel P).joint R).map interleave

theorem liftCoupling_pmf (P : ProbDist (S × T)) (R : ProbDist (T × T)) (x y : S × T) :
    (liftCoupling P R).pmf (x, y) = R.pmf (x.2, y.2) * (headCoupling P x.2).pmf (x.1, y.1) :=
  map_equiv_pmf _ _ _

theorem liftCoupling_fst (P : ProbDist (S × T)) (R : ProbDist (T × T))
    (hR : R.fst = P.snd) : (liftCoupling P R).fst = P := by
  refine probDist_eq_of_pmf fun x => ?_
  change (∑ y, (liftCoupling P R).pmf (x, y)) = P.pmf x
  simp_rw [liftCoupling_pmf]
  rw [Fintype.sum_prod_type_right]
  simp_rw [← Finset.mul_sum]
  change (∑ y : T, R.pmf (x.2, y) * (headCoupling P x.2).fst.pmf x.1) = _
  rw [← Finset.sum_mul]
  change R.fst.pmf x.2 * (headCoupling P x.2).fst.pmf x.1 = _
  rw [hR, headCoupling, maxCoupling_fst]
  exact conditionalRow_mul P x.2 x.1

theorem liftCoupling_snd (P : ProbDist (S × T)) (R : ProbDist (T × T)) :
    (liftCoupling P R).snd = P.fst.prod R.snd := by
  refine probDist_eq_of_pmf fun y => ?_
  change (∑ x, (liftCoupling P R).pmf (x, y)) = P.fst.pmf y.1 * R.snd.pmf y.2
  simp_rw [liftCoupling_pmf]
  rw [Fintype.sum_prod_type_right]
  simp_rw [← Finset.mul_sum]
  change (∑ x : T, R.pmf (x, y.2) * (headCoupling P x).snd.pmf y.1) = _
  simp_rw [headCoupling, maxCoupling_snd, ← Finset.sum_mul]
  exact mul_comm _ _

theorem liftCoupling_mean (P : ProbDist (S × T)) (R : ProbDist (T × T))
    (d : T × T → ℝ) (hR : R.fst = P.snd) :
    mean (liftCoupling P R) (fun z => mismatch z.1.1 z.2.1 + d (z.1.2, z.2.2)) =
      (∑ t, P.snd.pmf t * tvDistance (conditionalRow P t) P.fst) + mean R d := by
  rw [liftCoupling, mean_map]
  change (∑ z : (T × T) × (S × S), R.pmf z.1 * (headCoupling P z.1.1).pmf z.2 *
    (mismatch z.2.1 z.2.2 + d z.1)) = _
  rw [Fintype.sum_prod_type]
  have hf (t : T × T) :
      (∑ s : S × S, R.pmf t * (headCoupling P t.1).pmf s *
        (mismatch s.1 s.2 + d t)) =
        R.pmf t * (tvDistance (conditionalRow P t.1) P.fst + d t) := by
    simp_rw [mul_assoc, ← Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, (headCoupling P t.1).sum_one, one_mul]
    rw [show (∑ s, (headCoupling P t.1).pmf s * mismatch s.1 s.2) =
      tvDistance (conditionalRow P t.1) P.fst from mean_maxCoupling_mismatch _ _]
    ring
  simp_rw [hf, mul_add, Finset.sum_add_distrib]
  congr 1
  change mean R ((fun t => tvDistance (conditionalRow P t) P.fst) ∘ Prod.fst) = _
  rw [← mean_map, map_fst_eq_fst, hR]
  rfl

theorem mean_conditional_tv_le (P : ProbDist (S × T)) :
    (∑ t, P.snd.pmf t * tvDistance (conditionalRow P t) P.fst) ≤
      Real.sqrt (Real.log 2 * mutualInfo P / 2) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let f := fun t => if P.snd.pmf t = 0 then 0
    else Real.log 2 * klDivergence (conditionalRow P t) P.fst / 2
  have hpin (t : T) (ht : P.snd.pmf t ≠ 0) :=
    pinsker_inequality (conditionalRow P t) P.fst (conditionalRow_absCont_fst P t ht)
  have hf (t : T) : 0 ≤ f t := by
    by_cases ht : P.snd.pmf t = 0
    · simp [f, ht]
    · simp only [f, ite_eq_right ht]
      linarith only [hpin t ht, sq_nonneg (tvDistance (conditionalRow P t) P.fst)]
  have hm : mean P.snd f = Real.log 2 * mutualInfo P / 2 := by
    rw [← conditionalRow_kl_to_marginal]
    unfold mean
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : P.snd.pmf t = 0
    · simp [f, ht]
    · simp only [f, ite_eq_right ht]
      ring
  rw [← hm]
  refine le_trans ?_ (mean_sqrt_le P.snd f hf)
  apply Finset.sum_le_sum
  intro t _
  by_cases ht : P.snd.pmf t = 0
  · simp [ht]
  · apply mul_le_mul_of_nonneg_left _ (P.snd.nonneg t)
    apply (Real.le_sqrt (tvDistance_nonneg _ _) (hf t)).mpr
    simp only [f, ite_eq_right ht]
    linarith only [hpin t ht]

theorem sqrt_join (k a b : ℝ) (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a + Real.sqrt (k * b) ≤ Real.sqrt ((k + 1) * (a + b)) := by
  rw [Real.sqrt_mul hk]
  have h : 0 ≤ (Real.sqrt k * Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  nlinarith only [h, Real.sq_sqrt hk, Real.sq_sqrt ha, Real.sq_sqrt hb,
    congrArg (· * a) (Real.sq_sqrt hk), congrArg (· * b) (Real.sq_sqrt hk),
    congrArg (· * (Real.sqrt a ^ 2)) (Real.sq_sqrt hk),
    congrArg (· * (Real.sqrt b ^ 2)) (Real.sq_sqrt hk),
    congrArg (k * ·) (Real.sq_sqrt ha), congrArg (k * ·) (Real.sq_sqrt hb)]

theorem lift_fixed (P : ProbDist (S × T)) (R : ProbDist (T × T))
    {B : Type*} (f : T → B) (hr : ∀ x y, R.pmf (x,y) ≠ 0 → f x = f y)
    (x y : S × T) (h : (liftCoupling P R).pmf (x,y) ≠ 0) : f x.2 = f y.2 := by
  rw [liftCoupling_pmf] at h
  exact hr _ _ (left_ne_zero_of_mul h)

end Coupling

open Lean in
run_cmd do
  for n in #[``Coupling.liftCoupling_mean, ``Coupling.lift_fixed, ``Coupling.mean_conditional_tv_le, ``Coupling.sqrt_join] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
