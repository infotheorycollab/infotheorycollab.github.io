import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiTestingProjection

/-! Strict acceptance margins for the quantitative longitudinal test. -/
open InfoTheory InfoTheory.Bridge Real MeasureTheory Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section


theorem multiTesting_margin (s t : ℝ) {A e : ℝ} (ha : 0 ≤ A) (he : 0 < e) :
    ∃ ε > 0, ∀ᶠ q : ℝ in atTop, ∃ l a b c : ℝ,
      stdNormalCDF t + 2*(ε/q) ≤ stdNormalCDF a ∧
      stdNormalCDF b ≤ stdNormalCDF (t-s) + (A+e)/q ∧
      stdNormalCDF c + 2*(ε/q) ≤ stdNormalCDF (t-s) ∧
      ∀ σ : ℝ, |σ-1| ≤ ε/q → σ*a ≤ l ∧
        l ≤ (s-A/q) + σ*b ∧ l ≤ (s+e/q) + σ*c := by
  let r := e/8
  let K := |t| + |t-s| + 1
  let p := gaussianPdf1D 1 K
  have hp : 0 < p := gaussianPdf1D_pos (by norm_num) _
  have hr : 0 < r := by unfold r; positivity
  have hk : 0 < K := by unfold K; positivity
  let ε := min (p*r/2) (r/K)
  have hε : 0 < ε := by unfold ε; positivity
  have hε₁ : 2*ε ≤ p*r := by linarith only [show ε ≤ p*r/2 from min_le_left _ _]
  have hε₂ : ε*K ≤ r := (le_div_iff₀ hk).mp (min_le_right _ _)
  refine ⟨ε,hε,?_⟩
  filter_upwards [eventually_ge_atTop (A+e)] with q hq
  have hq' : 0 < q := by linarith
  have h1 : 0 < r/q := by positivity
  have h2 : r/q ≤ 1 := (div_le_iff₀ hq').mpr (by unfold r; linarith)
  have h3 : 0 < (A+e)/q := by positivity
  have h4 : (A+e)/q ≤ 1 := (div_le_iff₀ hq').mpr (by linarith)
  let a := t+r/q
  let b := t-s+(A+e)/q
  let c := t-s-r/q
  have ht : -K + 1 ≤ t ∧ t ≤ K-1 := by
    unfold K; constructor <;> linarith [neg_abs_le t,le_abs_self t,abs_nonneg (t-s)]
  have hs : -K + 1 ≤ t-s ∧ t-s ≤ K-1 := by
    unfold K; constructor <;> linarith [neg_abs_le (t-s),le_abs_self (t-s),abs_nonneg t]
  have ha' : |a| ≤ K := by unfold a; rw [abs_le]; constructor <;> linarith
  have hb : |b| ≤ K := by unfold b; rw [abs_le]; constructor <;> linarith
  have hc : |c| ≤ K := by unfold c; rw [abs_le]; constructor <;> linarith
  have hz : 2*(ε/q) ≤ p*(r/q) := by
    rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hε₁ hq'.le
  refine ⟨t+2*(r/q),a,b,c,?_,?_,?_,?_⟩
  · have h : p*(a-t) ≤ stdNormalCDF a - stdNormalCDF t :=
      (normalCDF_increment_bounds (K := K) (show t ≤ a by unfold a; linarith)
        (by linarith) (abs_le.mp ha').2).1
    rw [show a-t = r/q by unfold a; ring] at h
    linarith only [h,hz]
  · have h : stdNormalCDF b - stdNormalCDF (t-s) ≤ b-(t-s) :=
      (normalCDF_increment_bounds (K := K) (show t-s ≤ b by unfold b; linarith)
        (by linarith) (abs_le.mp hb).2).2
    rw [show b-(t-s) = (A+e)/q by unfold b; ring] at h
    linarith only [h]
  · have h : p*(t-s-c) ≤ stdNormalCDF (t-s) - stdNormalCDF c :=
      (normalCDF_increment_bounds (K := K) (show c ≤ t-s by unfold c; linarith)
        (abs_le.mp hc).1 (by linarith)).1
    rw [show t-s-c = r/q by unfold c; ring] at h
    linarith only [h,hz]
  intro σ hσ
  have hx (x : ℝ) (h : |x| ≤ K) : |σ*x-x| ≤ r/q := by
    rw [← sub_one_mul,abs_mul]
    refine (mul_le_mul hσ h (abs_nonneg x) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hε₂ hq'.le
  have h5 : e/q = 8*(r/q) := by unfold r; ring
  have h6 : (A+e)/q = A/q + e/q := add_div _ _ _
  obtain ⟨_,hA⟩ := abs_le.mp (hx a ha')
  obtain ⟨hB,_⟩ := abs_le.mp (hx b hb)
  obtain ⟨hC,_⟩ := abs_le.mp (hx c hc)
  unfold a at hA
  unfold b at hB
  unfold c at hC
  unfold a b c
  refine ⟨?_,?_,?_⟩ <;> linarith only [h1,h5,h6,hA,hB,hC]

end
open Lean in
run_cmd do
  for decl in [``multiTesting_margin] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

