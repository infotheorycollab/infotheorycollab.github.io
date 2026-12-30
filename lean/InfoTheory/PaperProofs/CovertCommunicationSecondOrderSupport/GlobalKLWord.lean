import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.EqualZeroShortfall
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiPetrov
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiTestingGaussian

/-! Theorem 3(3). Finite lower bound on the exact word likelihood-union power
from the independent-row normal approximation. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem globalKL_word (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z)
    (hv : 0 < binaryVariance W) :
    let E := klNats (dmcRow W true) (dmcRow W false)
    let V := binaryVariance W
    ∃ B > 0, ∀ {n K M : ℕ} (enc : Fin K × Fin M → Fin n → Bool)
      (d t : ℝ) (i : Fin K × Fin M),
      let w := (binaryWeight (enc i) : ℝ)
      let Q := fun j => dmcRow (W.power n) (enc j)
      let N := iidDist (dmcRow W false) n
      0 < K → 0 < M → 0 < w → log K + log M + d ≤ E*w + √(w*V)*t →
      1 - stdNormalCDF t ≤ eventMass (Q i) (likelihoodUnion Q N d) + B / √(w*V) := by
  intro E V
  let P := dmcRow W false
  obtain ⟨b,hb⟩ := trueRow_bound P (dmcRow W)
  refine ⟨30*(1+|b|),by positivity,?_⟩
  intro n K M enc d t i w Q N hK hM hpos ht
  let R := fun j => dmcRow W (enc i j)
  let S := likelihoodUnion Q N d
  have hsum (f : ProbDist Z → ℝ) (hf : f P = 0) :
      (∑ j, f (R j)) = w*f (dmcRow W true) := by
    have hh (j) : f (R j) = (if enc i j then (1:ℝ) else 0) * f (dmcRow W true) := by
      cases he : enc i j <;> simp [R,he,show f (dmcRow W false) = 0 from hf]
    simp_rw [hh,← sum_mul]
    simp only [sum_boole,w,binaryWeight,Fintype.card_subtype]
  have hz (z) : trueRowLog P P z = 0 := by
    rw [trueRowLog,div_self (show P.pmf z ≠ 0 from (hw _).ne'),log_one]
  have hm : (∑ j, trueRowMean P (R j)) = E*w := by
    rw [hsum _ (by simp [trueRowMean,hz]),trueRowMean_kl,mul_comm]
    rfl
  have hvar : (∑ j, trueRowVar P (R j)) = w*V :=
    hsum _ (by simp [trueRowVar,trueRowMean,hz])
  have hbound (j y) : |trueRowLog P (R j) y - trueRowMean P (R j)| ≤ 1+|b| :=
    (hb (enc i j) y).trans ((le_abs_self b).trans (le_add_of_nonneg_left zero_le_one))
  have hbe := (abs_le.mp (multiTrueMiss_berry (by norm_num : (0:ℝ) < 30)
    multiPetrov_independent P R hw hbound (by rw [hvar]; exact mul_pos hpos hv) t)).2
  rw [hm,hvar] at hbe
  let T := E*w + √(w*V)*t
  have he : (Fintype.card (Fin K × Fin M):ℝ) * exp d ≤ exp T := by
    refine le_trans (b := exp (log K + log M + d)) ?_ (exp_le_exp.mpr ht)
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,exp_add,exp_add,
      exp_log (Nat.cast_pos.mpr hK),exp_log (Nat.cast_pos.mpr hM)]
  have hs : 1 ≤ eventMass (Q i) S + multiTrueMiss P R T := by
    rw [eventMass,show S = univ.filter (fun z => z ∈ S) by ext; simp,sum_filter,
      multiTrueMiss,← sum_add_distrib,← (Q i).sum_one]
    refine sum_le_sum fun z _ => ?_
    by_cases h : z ∈ S
    · rw [ite_eq_left h]
      apply le_add_of_nonneg_right
      split <;> first | exact (trueWordLaw R).nonneg _ | exact le_rfl
    have hh : (Q i).pmf z ≤ exp T * N.pmf z := by
      apply le_trans _ (mul_le_mul_of_nonneg_right he (N.nonneg _))
      exact le_of_not_gt fun hu => h (mem_filter.mpr ⟨mem_univ _,i,hu⟩)
    rw [ite_eq_right h,zero_add]
    exact le_of_eq (ite_eq_left hh).symm
  change multiTrueMiss P R T - stdNormalCDF t ≤ 30*(1+|b|)/√(w*V) at hbe
  change 1 - stdNormalCDF t ≤ eventMass (Q i) S + _
  linarith only [hs,hbe]

theorem globalKL_window {c : ℝ} (hc : 0 < c) (hc' : c < 1) (L : ℝ) :
    ∀ᶠ m : ℝ in atTop, L ≤ (1-stdNormalCDF (c * √(log m))) * √m := by
  let p := gaussianPdf1D 1 0
  have hp : 0 < p := gaussianPdf1D_pos (by norm_num) _
  have ht : Tendsto (fun m : ℝ => √(log m)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (L/(p*(1-c)))),eventually_ge_atTop 1]
    with m hm h1
  let t := √(log m)
  have hpos := zero_lt_one.trans_le h1
  have ht0 : 0 ≤ t := sqrt_nonneg _
  have hpdf : gaussianPdf1D 1 t = p/√m := by
    unfold p gaussianPdf1D t
    rw [sq_sqrt (log_nonneg h1),mul_one (2:ℝ),neg_div,← log_sqrt hpos.le,exp_neg,
      exp_log (sqrt_pos.mpr hpos)]
    simp [div_eq_mul_inv]
  have hinc : gaussianPdf1D 1 t * (t-c*t) ≤ stdNormalCDF t - stdNormalCDF (c*t) :=
    (normalCDF_increment_bounds (mul_le_of_le_one_left ht0 hc'.le)
      (neg_nonpos.mpr ht0 |>.trans (mul_nonneg hc.le ht0)) le_rfl).1
  have hu : stdNormalCDF t ≤ 1 := by
    rw [← multiTesting_cdf_real]
    exact MeasureTheory.measureReal_le_one
  rw [hpdf,div_mul_eq_mul_div,div_le_iff₀ (sqrt_pos.mpr hpos)] at hinc
  have hL : L ≤ t * (p*(1-c)) := (div_le_iff₀ (mul_pos hp (sub_pos.mpr hc'))).mp hm
  change L ≤ (1-stdNormalCDF (c*t))*√m
  linarith only [hL,hinc,mul_le_mul_of_nonneg_right hu (sqrt_nonneg m)]

end
open Lean in
run_cmd do
  for decl in [``globalKL_word,
      ``globalKL_window] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
