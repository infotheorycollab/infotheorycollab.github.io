import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.DivergenceBinary
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Pinsker

/-! Binary mutual information as a continuous coefficient times covariance squared. -/
noncomputable section
open Real InfoTheory.Bridge
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Divergence

theorem mi_lower (P : ProbDist (Bool × Bool)) :
    8 / log 2 * (cov P)^2 ≤ mutualInfo P := by
  have h := pinsker_inequality P _ (absCont_prod_marginals P)
  rw [tv_eq_cov, ← mutualInfo_eq_klDivergence, mul_pow, sq_abs] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ logtwo]
  linarith

def factor (a b c : ℝ) :=
  coeff (a*b) c + coeff (a*(1-b)) (-c) + coeff ((1-a)*b) (-c) + coeff ((1-a)*(1-b)) c

theorem mi_shape (P : ProbDist (Bool × Bool))
    (ha : 0 < P.fst.pmf true) (ha' : P.fst.pmf true < 1)
    (hb : 0 < P.snd.pmf true) (hb' : P.snd.pmf true < 1) :
    mutualInfo P = factor (P.fst.pmf true) (P.snd.pmf true) (cov P) * (cov P)^2 := by
  let a := P.fst.pmf true
  let b := P.snd.pmf true
  let c := cov P
  have hf := P.fst.sum_one
  have hg := P.snd.sum_one
  rw [Fintype.sum_bool] at hf hg
  have he : P.fst.pmf false = 1-a := by unfold a; linarith
  have hk : P.snd.pmf false = 1-b := by unfold b; linarith
  have htt : P.pmf (true,true) = a*b + c := by unfold c cov a b; ring
  have htf : P.pmf (true,false) = a*(1-b) + (-c) := by
    have : a = P.pmf (true,true) + P.pmf (true,false) := by simp only [a, ProbDist.fst, Fintype.sum_bool]
    linarith
  have hft : P.pmf (false,true) = (1-a)*b + (-c) := by
    have : b = P.pmf (true,true) + P.pmf (false,true) := by simp only [b, ProbDist.snd, Fintype.sum_bool]
    linarith
  have hff : P.pmf (false,false) = (1-a)*(1-b) + c := by
    simp only [ProbDist.fst, Fintype.sum_bool] at he
    linarith
  rw [mutualInfo_eq_klDivergence, kl_sum]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ProbDist.prod, he, hk, htt, htf, hft, hff]
  have h1 : 0 < 1-a := sub_pos.mpr ha'
  have h2 : 0 < 1-b := sub_pos.mpr hb'
  rw [coeff_identity (mul_pos ha hb), coeff_identity (mul_pos ha h2),
    coeff_identity (mul_pos h1 hb), coeff_identity (mul_pos h1 h2)]
  unfold factor
  dsimp only [a,b,c]
  ring

theorem mi_local {q ε : ℝ} (hq : 0 < q) (hq' : q < 1) (hε : 0 < ε) :
    ∃ δ > 0, ∀ P : ProbDist (Bool × Bool), |P.fst.pmf true - q| < δ →
      |P.snd.pmf true - q| < δ → |cov P| < δ →
      |mutualInfo P - 1/(2*log 2*q^2*(1-q)^2)*(cov P)^2| ≤ ε*(cov P)^2 := by
  let F (x : ℝ × ℝ × ℝ) := factor x.1 x.2.1 x.2.2
  let t : ℝ × ℝ × ℝ := (q,q,0)
  have hq1 : 0 < 1-q := sub_pos.mpr hq'
  have hc : ContinuousAt F t := by
    unfold F factor
    refine ContinuousAt.add (ContinuousAt.add (ContinuousAt.add ?_ ?_) ?_) ?_ <;>
      apply coeff_cont <;> first | fun_prop | simp [t] <;> positivity
  have hz : F t = 1/(2*log 2*q^2*(1-q)^2) := by
    simp only [F, t, factor, coeff, neg_zero, zero_div, shape_zero]
    have := logtwo
    field_simp
    ring
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨min δ (min q (1-q)), by positivity, fun P ha hb he => ?_⟩
  simp only [lt_min_iff] at ha hb he
  have hh := h (x := (P.fst.pmf true, P.snd.pmf true, cov P))
    (by simp only [t, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero]; exact ⟨ha.1,hb.1,he.1⟩)
  rw [Real.dist_eq, hz] at hh
  rw [mi_shape P (by linarith [(abs_lt.mp ha.2.1).1]) (by linarith [(abs_lt.mp ha.2.2).2])
    (by linarith [(abs_lt.mp hb.2.1).1]) (by linarith [(abs_lt.mp hb.2.2).2]),
    ← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (cov P))]
  exact mul_le_mul_of_nonneg_right hh.le (sq_nonneg _)

run_cmd do
  for result in [``mi_lower, ``mi_shape, ``mi_local] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Divergence
