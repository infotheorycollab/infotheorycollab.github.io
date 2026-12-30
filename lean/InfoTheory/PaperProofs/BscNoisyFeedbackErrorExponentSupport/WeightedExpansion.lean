import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.BiasPinsker

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
noncomputable section

def leadingTerm (p r c : ℝ) :=
  c*bernCost (1/2) (1-p) + c*(1-c)/2*(1-2*p)^2*r^2

theorem weighted_lower {p r c γ t : ℝ} (hp : 0 < p ∧ p < 1/2) (hr : 0 < r ∧ r ≤ 1/4)
    (hc : 0 ≤ c ∧ c ≤ 1) (hg : 0 ≤ γ ∧ γ ≤ 1)
    {x : Params} (hx : x ∈ agreeSet γ) (ht : |t| ≤ (1-γ^2)/2) :
    leadingTerm p r c - r^4 ≤ (1-c)*agreeObj p r x + c*disagreeObj p r γ t := by
  have hv : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have h₁ := mul_le_mul_of_nonneg_left
    (agree_quadratic_lower (p := p) ⟨hp.1,by linarith [hp.2]⟩ hv hx) (sub_nonneg.mpr hc.2)
  have h₂ := mul_le_mul_of_nonneg_left (disagree_quadratic_lower (p := p) hv hg ht) hc.1
  let δ := x.1-(1-p)
  let a := 1-2*p
  have ha : 0 ≤ a := by unfold a; linarith [hp.2]
  have ha' : a ≤ 1 := by unfold a; linarith [hp.1]
  have h₃ := mul_nonneg (sub_nonneg.mpr hc.2) (sq_nonneg (δ + c*a*r^2/2))
  have h₄ := mul_nonneg (mul_nonneg hc.1 (sub_nonneg.mpr hc.2)) (sq_nonneg (δ*r))
  have h₅ := sq_nonneg (γ-(1-c)*(a*r+2*δ*r))
  have h₆ : (1-c)*c^2*a^2*r^4 ≤ 1*(1:ℝ)^2*1^2*r^4 := by
    have h₀ := hc.1
    have hi := hc.2
    gcongr
    linarith
  unfold leadingTerm
  unfold δ at h₃ h₄ h₅
  unfold a at h₃ h₅ h₆
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,pow_nonneg hr.1.le 4]

theorem shifted_upper {r v z : ℝ} (hr : 0 < r ∧ r ≤ 1/4) (hv : |v| ≤ r) (hz : |z| ≤ r) :
    biasCost (v+z) v ≤ z^2/2 + 4*r^4 := by
  have h₁ : 2*r < 1 := by linarith [hr.2]
  have h₂ : |v+z| ≤ 2*r := by linarith [abs_add_le v z]
  have h₃ : |v| ≤ 2*r := by linarith [hr.1]
  refine (bias_quadratic h₁ h₂ h₃).trans ?_
  have hh : (2*r)^2 ≤ 1/2 := by nlinarith [hr.1,hr.2]
  have hb : z^2 ≤ r^2 := by nlinarith [sq_abs z,abs_nonneg z]
  rw [div_le_iff₀ (show 0 < 2*(1-(2*r)^2) by linarith)]
  linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg r),
    mul_le_mul_of_nonneg_right hh (pow_nonneg hr.1.le 4),pow_nonneg hr.1.le 4]

theorem weighted_upper {p r c : ℝ} (hp : 0 < p ∧ p < 1/2) (hr : 0 < r ∧ r ≤ 1/4)
    (hc : 0 ≤ c ∧ c ≤ 1) :
    ∃ γ ∈ Set.Ico (0:ℝ) 1, ∃ x ∈ agreeSet γ, |r| ≤ (1-γ^2)/2 ∧
      (1-c)*agreeObj p r x + c*disagreeObj p r γ r ≤ leadingTerm p r c + 4*r^4 := by
  let a := 1-2*p
  let z := c*a*r
  let γ := (1-c)*a*r
  have ha : 0 ≤ a := by unfold a; linarith [hp.2]
  have ha' : a ≤ 1 := by unfold a; linarith [hp.1]
  have h₀ := hc.1
  have h₁ := sub_nonneg.mpr hc.2
  have h₂ := hr.1
  have hz : 0 ≤ z := mul_nonneg (mul_nonneg h₀ ha) h₂.le
  have hg : 0 ≤ γ := mul_nonneg (mul_nonneg h₁ ha) h₂.le
  have hs : z+γ ≤ r := by unfold γ z; linarith [mul_le_mul_of_nonneg_right ha' h₂.le]
  have hzr : |-z| ≤ r := by rw [abs_neg,abs_of_nonneg hz]; linarith
  have hgr : |γ| ≤ r := by rw [abs_of_nonneg hg]; linarith
  have hu : 0 ≤ 1-p ∧ 1-p ≤ 1 := by constructor <;> linarith [hp.1,hp.2]
  have hA : |r+ -z| ≤ 1/2 := by rw [abs_le]; constructor <;> linarith [hr.2]
  have hB : |-r+ -z| ≤ 1/2 := by rw [abs_le]; constructor <;> linarith [hr.2]
  refine ⟨γ,⟨hg,by linarith [hr.2]⟩,(1-p,r+ -z,-r+ -z),?_,?_,?_⟩
  · refine ⟨⟨hu,abs_le.mp (by linarith : |r+ -z| ≤ 1),abs_le.mp (by linarith : |-r+ -z| ≤ 1)⟩,?_,?_⟩
    · change (1-p)*(r+ -z)+(1-(1-p))*(-r+ -z) = γ
      unfold γ z a
      ring
    · change (1-p)*|r+ -z|+(1-(1-p))*|-r+ -z| ≤ (1+γ^2)/2
      linarith only [mul_le_mul_of_nonneg_left hA hu.1,
        mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hu.2),sq_nonneg γ]
  · rw [abs_of_pos hr.1]
    nlinarith [hr.2,show γ ≤ 1/4 by linarith [hr.2]]
  · have hv := (abs_of_pos hr.1).le
    have hw : |-r| ≤ r := by simpa using hv
    have hC := mul_le_mul_of_nonneg_left (shifted_upper hr hv hzr) hu.1
    have hD := mul_le_mul_of_nonneg_left (shifted_upper hr hw hzr) (sub_nonneg.mpr hu.2)
    have hE := shifted_upper hr hv hgr
    have hF := shifted_upper hr hw hgr
    rw [add_comm r γ] at hE
    rw [add_comm (-r) γ,← sub_eq_add_neg] at hF
    have ht : agreeObj p r (1-p,r+ -z,-r+ -z) ≤ z^2/2 + 4*r^4 := by
      simp only [agreeObj,show bernCost (1-p) (1-p) = 0 by simp [bernCost]]
      linarith only [hC,hD]
    have hj : disagreeObj p r γ r ≤ bernCost (1/2) (1-p) + γ^2/2 + 4*r^4 := by
      unfold disagreeObj
      linarith only [hE,hF]
    refine (add_le_add (mul_le_mul_of_nonneg_left ht h₁) (mul_le_mul_of_nonneg_left hj h₀)).trans_eq ?_
    unfold leadingTerm γ z a
    ring
end

open Lean Elab Command in
run_cmd do
  for result in #[``weighted_lower, ``weighted_upper] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
