import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedEnvelope

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


variable {m : ℕ} {p b θ : ℝ}

lemma dual_lower (A : BitSubspace m) (w : bitDual A) (hw : w ≠ 0) (hb : 0 ≤ b) :
    1 + b^bitWeight w.1 ≤ binWeightEnum (bitDual A) b := by
  let f (u : bitDual A) := b^bitWeight u.1
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({w,0} : Finset (bitDual A)))
    (f:=f) (fun i _ _ => pow_nonneg hb _)
  rw [Finset.sum_pair hw,add_comm] at h
  simpa only [binWeightEnum,f,Submodule.coe_zero,bitWeight_zero,pow_zero] using h

lemma dual_log (A : BitSubspace m) (w : bitDual A) (hw : w ≠ 0)
    (hb : b ∈ Ioo (0:ℝ) 1) (ht : b ≤ cssT (tilt θ)) :
    b^bitWeight w.1/2 ≤ log (binWeightEnum (bitDual A) (cssT (tilt θ))) := by
  have h := pow_nonneg hb.1.le (bitWeight w.1)
  have hl := pow_le_one₀ hb.1.le hb.2.le (n:=bitWeight w.1)
  refine le_trans ?_ (log_le_log (by linarith)
    ((dual_lower A w hw hb.1.le).trans (binWeightEnum_mono_z _ hb.1.le ht)))
  refine le_trans ?_ (le_log_one_add_of_nonneg h)
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg h (sub_nonneg.mpr hl)]

lemma dual_cut {x : ℝ} (hx : x ∈ Ioo (0:ℝ) (1/2)) (ht : odds x ≤ θ) :
    1-2*x ≤ cssT (tilt θ) := by
  have h : tilt θ ≤ x/(1-x) := by
    rw [← tilt_odds (Ioo_subset_Ioc_self hx)]
    exact exp_le_exp.mpr (neg_le_neg ht)
  rw [le_div_iff₀ (one_sub_pos (Ioo_subset_Ioc_self hx))] at h
  rw [cssT,le_div_iff₀ (by linarith [tilt_pos θ])]
  linarith

/-- The bound holds for every nonzero dual word, hence for a minimum one. -/
theorem dual_gap (hp : p ∈ Ioo (0:ℝ) (1/2)) :
    ∃ a b : ℝ, 0 < a ∧ b ∈ Ioo (0:ℝ) 1 ∧
      ∀ {m : ℕ} (A : BitSubspace m), 0 < m → ∀ w : bitDual A, w ≠ 0 →
        a * b^bitWeight w.1 / m ≤ c p - capacity A p := by
  obtain ⟨x,hpx,hx⟩ := exists_between hp.2
  have hx' : x ∈ Ioo (0:ℝ) (1/2) := ⟨hp.1.trans hpx,hx⟩
  let b := 1-2*x
  let a := min (c p-tangent p x) (1/(2*log 2))
  have hb : b ∈ Ioo (0:ℝ) 1 := by
    unfold b
    constructor <;> linarith [hx'.1]
  have ha : 0 < a := lt_min (sub_pos.mpr
    (tangent_strict (Ioo_subset_Ioc_self hp) (Ioo_subset_Ioc_self hx') hpx.ne'))
    (by have := ln2; positivity)
  refine ⟨a,b,ha,hb,?_⟩
  intro m A hm w hw
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  rw [le_sub_comm]
  apply cap_le
  intro t ht
  rcases le_total t (odds x) with h|h
  · have hz := (obj_tangent A hm p ht).trans
      (tangent_early hpx.le (Ioo_subset_Ioc_self hx') ht h)
    have hl : a * b^bitWeight w.1 / m ≤ a := by
      rw [div_le_iff₀ hm0]
      exact mul_le_mul_of_nonneg_left ((pow_le_one₀ hb.1.le hb.2.le).trans hm') ha.le
    have hle : a ≤ c p-tangent p x := min_le_left _ _
    linarith
  · have hf := tangent_le (Ioo_subset_Ioc_self hp) (logistic_mem ht)
    have h₁ := dual_log A w hw hb (dual_cut hx' h)
    have h₂ : a ≤ 1/(2*log 2) := min_le_right _ _
    rw [obj_dual A hm p ht]
    refine sub_le_sub hf ?_
    calc
      _ ≤ (1/(2*log 2))*b^bitWeight w.1 / m :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (pow_nonneg hb.1.le _)) hm0.le
      _ = (b^bitWeight w.1/2) / (m*log 2) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h₁ (mul_nonneg hm0.le ln2.le)

open Lean in
run_cmd do
  for n in #[``dual_lower, ``dual_log, ``dual_cut, ``dual_gap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
