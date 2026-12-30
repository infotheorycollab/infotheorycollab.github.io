import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KeylessBook
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.WeightShortfall

/-! Theorem 2(2). Truncation loss on a constant-weight word. In the
zero-variance case only the support of the true word matters. -/
open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n w M : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]


theorem keylessRows_sum (W : DMC Bool Z) (S : ShellWord n w) (f : ProbDist Z → ℝ)
    (hf : f (dmcRow W false) = 0) :
    ∑ i, f (keylessRows W S i) = (w:ℝ) * f (dmcRow W true) := by
  have h (i : Fin n) : f (keylessRows W S i) =
      if i ∈ S.val then f (dmcRow W true) else 0 := by
    by_cases hi : i ∈ S.val <;> simp [keylessRows,hi,hf]
  simp_rw [h]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
    (mem_powersetCard.mp S.property).2]

theorem keylessRows_mean (W : DMC Bool Z) (S : ShellWord n w)
    (hW : ∀ z, 0 < W.trans false z) :
    ∑ i, trueRowMean (dmcRow W false) (keylessRows W S i) =
      (w:ℝ) * klNats (dmcRow W true) (dmcRow W false) := by
  rw [keylessRows_sum W S (trueRowMean (dmcRow W false)) (by
    unfold trueRowMean
    exact sum_eq_zero fun z _ => by rw [trueRowLog,div_self (show (dmcRow W false).pmf z ≠ 0 from (hW z).ne'),log_one,mul_zero])]
  exact congrArg ((w:ℝ) * ·) (trueRowMean_kl _ _)

theorem keylessDeleted_zero (W : DMC Bool Z) (S : ShellWord n w)
    (hW : ∀ z, 0 < W.trans false z) (hv : binaryVariance W = 0) {T : ℝ}
    (hT : (w:ℝ) * klNats (dmcRow W true) (dmcRow W false) ≤ T) :
    multiDeletedMass (dmcRow W false) (keylessRows W S) T = 0 := by
  let Q := dmcRow W false
  let R := keylessRows W S
  have hQ (z) : 0 < Q.pmf z := hW z
  have hlog (z) : trueRowLog Q Q z = 0 := by
    rw [trueRowLog,div_self (hQ z).ne',log_one]
  have hvar : ∑ i, trueRowVar Q (R i) = 0 := by
    have hh : trueRowVar Q Q = 0 := by simp [trueRowVar,trueRowMean,hlog]
    have hv' : trueRowVar Q (dmcRow W true) = 0 := hv
    exact (keylessRows_sum W S (trueRowVar Q) hh).trans (by rw [hv',mul_zero])
  let L := fun z : Fin n → Z => ∑ i, trueRowLog Q (R i) (z i)
  let μ := ∑ i, trueRowMean Q (R i)
  have hm : μ ≤ T := (keylessRows_mean W S hW).le.trans hT
  have hs : (∑ z, (trueWordLaw R).pmf z * (L z - μ)^2) = 0 :=
    (trueWord_moments Q R).2.trans hvar
  rw [multiDeletedMass_eq,multiTrueMiss_cdf Q R hQ,sub_eq_zero,
    ← (trueWordLaw R).sum_one]
  refine sum_congr rfl fun z _ => ?_
  split
  · rfl
  · next h =>
    have ht := (sum_eq_zero_iff_of_nonneg (s := univ)
      (f := fun y => (trueWordLaw R).pmf y * (L y - μ)^2) (fun y _ =>
      mul_nonneg ((trueWordLaw R).nonneg y) (sq_nonneg _))).mp hs z (mem_univ z)
    exact (mul_eq_zero.mp ht).resolve_right (pow_ne_zero _ (sub_ne_zero.mpr
      (hm.trans_lt (lt_of_not_ge h)).ne'))

theorem keylessDeleted_linear (W : DMC Bool Z) (hW : ∀ z, 0 < W.trans false z)
    {a : ℝ} (ha : 0 < a) :
    ∃ c > 0, ∀ (w n : ℕ) (S : ShellWord n w) (T : ℝ),
      (w:ℝ)*klNats (dmcRow W true) (dmcRow W false) + a*w ≤ T →
      multiDeletedMass (dmcRow W false) (keylessRows W S) T ≤ exp (-(c*w)) := by
  let Q := dmcRow W false
  let e := klNats (dmcRow W true) Q
  let H := fun z => |trueRowLog Q (dmcRow W true) z - trueRowMean Q (dmcRow W true)|
  let B := 1 + ∑ z, H z
  have hb : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one
    (sum_nonneg fun _ _ => abs_nonneg _)
  let t := min (1/B) (a/(2*B^2))
  have ht : 0 < t := by unfold t; positivity
  have htb : t*B ≤ 1 := (le_div_iff₀ hb).mp (min_le_left _ _)
  have ht' : (t*B)^2 ≤ t*a/2 := by
    have h : t*(2*B^2) ≤ a := (le_div_iff₀ (by positivity : 0 < 2*B^2)).mp (min_le_right _ _)
    linarith only [mul_le_mul_of_nonneg_left h ht.le]
  refine ⟨t*a/2,by positivity,?_⟩
  intro w n S T hT
  let b := fun i => if i ∈ S.val then B else 0
  have hQ (z) : 0 < Q.pmf z := hW z
  have hlog (z) : trueRowLog Q Q z = 0 := by rw [trueRowLog,div_self (hQ z).ne',log_one]
  have hb' (i z) : |trueRowLog Q (keylessRows W S i) z - trueRowMean Q (keylessRows W S i)| ≤ b i := by
    by_cases h : i ∈ S.val
    · simp only [b,keylessRows,h,decide_true,ite_true]
      exact (single_le_sum (f := H) (fun _ _ => abs_nonneg _) (mem_univ z)).trans
        (le_add_of_nonneg_left zero_le_one)
    · have h' : keylessRows W S i = Q := by simp [keylessRows,h,Q]
      simp [b,h,h',trueRowMean,hlog]
  have htb' (i) : t*b i ≤ 1 := by unfold b; split <;> simp [htb]
  have hv : (∑ i, (t*b i)^2) = (w:ℝ)*(t*B)^2 := by
    simp only [b,mul_ite,mul_zero,ite_pow,show (0:ℝ)^2 = 0 by norm_num]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
      (mem_powersetCard.mp S.property).2]
  have h := multiDeletedMass_chernoff Q (keylessRows W S) hQ b hb' ht.le htb' (T - w*e)
  have he : (∑ i, trueRowMean Q (keylessRows W S i)) = (w:ℝ)*e := keylessRows_mean W S hW
  rw [he,show (w:ℝ)*e+(T-w*e) = T by ring,hv] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  change (w:ℝ)*e + a*w ≤ T at hT
  linarith only [mul_le_mul_of_nonneg_left hT ht.le,
    mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg w)]

end
open Lean in
run_cmd do
  for decl in [``keylessRows_sum,
      ``keylessRows_mean,
      ``keylessDeleted_zero,
      ``keylessDeleted_linear] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

