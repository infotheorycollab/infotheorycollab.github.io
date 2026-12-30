import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Quarter

/-! A quadratic sandwich after the entropy substitution determines the
leading cubic coefficient without asymptotic inverse differentiation. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set Filter Topology MeasureTheory

lemma slope_bounds {t : ℝ} (ht : t ∈ Ioc (0:ℝ) (1/2)) :
    4*(1/2-t)/log 2 ≤ slope t ∧ slope t ≤ (1-2*t)/t/log 2 := by
  have h₀ := ht.1
  have h₁ : 0 < 1-t := by linarith [ht.2]
  constructor <;> apply div_le_div_of_nonneg_right _ ln2.le
  · let x := 1-2*t
    have hx : 0 ≤ x := by dsimp [x];linarith [ht.2]
    have hs := hasSum_log_sub_log_of_abs_lt_one
      (show |x| < 1 by rw [abs_of_nonneg hx];unfold x;linarith)
    have hh := sum_le_hasSum ({0} : Finset ℕ) (fun n _ => by positivity) hs
    rw [show 1+x = 2*(1-t) by unfold x;ring,show 1-x = 2*t by unfold x;ring,
      log_mul (by norm_num) h₁.ne',log_mul (by norm_num) h₀.ne'] at hh
    norm_num [x] at hh
    linarith
  · rw [← log_div h₁.ne' h₀.ne']
    refine (log_le_sub_one_of_pos (div_pos h₁ h₀)).trans_eq ?_
    field_simp
    ring

def arch (p t : ℝ) := (t-p)*(1/2-t)

lemma arch_area {p : ℝ} (hp : p ≤ 1/2) :
    (∫ t in p..(1/2), arch p t) = (1/2-p)^3/6 := by
  let g (t : ℝ) := (1/2-p)*(t-p)^2/2-(t-p)^3/3
  have hd (t : ℝ) (_ : t ∈ uIcc p (1/2)) : HasDerivAt g (arch p t) t := by
    have h := (hasDerivAt_id' t).sub_const p
    convert (((h.pow 2).const_mul (1/2-p)).div_const 2).sub
      ((h.pow 3).div_const 3) using 1 <;> simp [arch,g] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((show Continuous (arch p) by unfold arch;fun_prop).intervalIntegrable _ _)]
  unfold g
  ring

theorem BZ_sandwich {p : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) :
    4*(1/2-p)^3/(3*log 2) ≤ BZ p ∧ BZ p ≤ (1/2-p)^3/(3*p^2*log 2) := by
  rw [BZ_substitution hp]
  have hg : ContinuousOn (fun t => (1-p/t)*slope t) (Icc p (1/2)) :=
    (continuousOn_const.sub (continuousOn_const.div continuousOn_id
      fun x (ht : x ∈ Icc p (1/2)) => (hp.1.trans_le ht.1).ne')).mul (slope_cont hp)
  have hi : IntervalIntegrable (fun t => (1-p/t)*slope t) volume p (1/2) :=
    hg.intervalIntegrable_of_Icc hp.2.le
  have ha : IntervalIntegrable (arch p) volume p (1/2) :=
    (show Continuous (arch p) by unfold arch;fun_prop).intervalIntegrable _ _
  constructor
  · refine le_trans ?_ (intervalIntegral.integral_mono_on hp.2.le (ha.const_mul (8/log 2)) hi ?_)
    · rw [intervalIntegral.integral_const_mul,arch_area hp.2.le]
      exact le_of_eq (by ring)
    intro t ht
    have ht₀ := hp.1.trans_le ht.1
    have hu := slope_bounds (show t ∈ Ioc (0:ℝ) (1/2) from ⟨ht₀,ht.2⟩)
    have hl : 2*(t-p) ≤ 1-p/t := by
      rw [le_sub_comm,div_le_iff₀ ht₀]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]
    have ht' := mul_le_mul hl hu.1 (div_nonneg (by linarith [ht.2]) ln2.le)
      (by linarith [ht.1] : 0 ≤ 1-p/t)
    unfold arch
    exact (le_of_eq (by ring)).trans ht'
  · refine le_trans (intervalIntegral.integral_mono_on hp.2.le hi
      (ha.const_mul (2/(p^2*log 2))) ?_) ?_
    · intro t ht
      have ht₀ := hp.1.trans_le ht.1
      have hu := slope_bounds (show t ∈ Ioc (0:ℝ) (1/2) from ⟨ht₀,ht.2⟩)
      have hq := mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr ((div_le_one ht₀).mpr ht.1))
      have hn : 0 ≤ arch p t := mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
      have hv := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (show (0:ℝ) ≤ 2 by norm_num)
          (mul_pos (sq_pos_of_pos hp.1) ln2)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.1.le ht.1 2) ln2.le)) hn
      refine hq.trans (le_trans (le_of_eq ?_) hv)
      unfold arch
      field_simp [ln2.ne']
    rw [intervalIntegral.integral_const_mul,arch_area hp.2.le]
    exact le_of_eq (by ring)

open Lean in
run_cmd do
  for n in #[``slope_bounds, ``arch, ``arch_area, ``BZ_sandwich] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
