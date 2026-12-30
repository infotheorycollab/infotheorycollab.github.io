import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Lipschitz

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {r : ℝ}

def root4 := (2-Real.sqrt 2)/4

lemma root4_data : 146446/1000000 < root4 ∧ root4 < 146447/1000000 ∧
    4*root4^2-4*root4+1/2 = 0 := by
  unfold root4
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h := Real.sqrt_nonneg 2
  refine ⟨?_,?_,?_⟩
  · nlinarith
  · nlinarith
  · linarith

lemma highBias (h : 1/8 ≤ r) (hu : r ≤ 1/4) : offsetBias r = 1/2 - 12*r^2 := by
  obtain ⟨hd,hp,hp'⟩ := dyadic_bounds (by linarith : 0 < r) hu
  have h3 : degree r < 4 := by
    by_contra! h4
    have hh : dyadic r ≤ 1/2^4 := one_div_le_one_div_of_le (by norm_num)
      (pow_le_pow_right₀ (by norm_num) h4)
    linarith
  rcases (show degree r = 2 ∨ degree r = 3 by omega) with e|e
  · unfold dyadic at hp
    rw [e] at hp
    have hr : r = 1/4 := by linarith
    unfold offsetBias threeBias offsetMass dyadic
    rw [e,hr]; norm_num
  · unfold offsetBias threeBias offsetMass dyadic
    rw [e];ring

theorem crossOver (h : 0 < r) (hu : r ≤ 1/4) :
    (offsetBias r = D4 r ↔ r = 1/8 ∨ r = root4) ∧
    (D4 r < offsetBias r ↔ r < root4 ∧ r ≠ 1/8) ∧
    (offsetBias r < D4 r ↔ root4 < r) := by
  obtain ⟨ha,hb,he⟩ := root4_data
  by_cases hl : r < 1/8
  · have hh : D4 r < offsetBias r := by
      have hm := mass_le h hu
      have hp : 0 < 2*r*(1-2*r)*(1-8*r) := mul_pos
        (mul_pos (by linarith) (by linarith)) (by linarith)
      unfold D4 offsetBias threeBias
      linarith
    exact ⟨iff_of_false (ne_of_gt hh) (by rintro (e|e) <;> linarith),
      iff_of_true hh ⟨by linarith,ne_of_lt hl⟩,iff_of_false (not_lt_of_ge hh.le) (by linarith)⟩
  have heq : offsetBias r - D4 r = (8*r-1)*4*(root4-r)*(1-r-root4) := by
    rw [highBias (le_of_not_gt hl) hu]
    unfold D4
    linarith [congrArg (fun z => (8*r-1)*z) he]
  have hp : 0 < 1-r-root4 := by linarith
  rcases lt_or_eq_of_le (le_of_not_gt hl) with h1|h1
  · have ht : 0 < (8*r-1)*4 := by linarith
    rcases lt_trichotomy r root4 with h2|h2|h2
    · have hh := mul_pos (mul_pos ht (sub_pos.mpr h2)) hp
      have hh' : D4 r < offsetBias r := by linarith
      simp [hh'.ne',h2,h2.ne,h1.ne',hh',not_lt_of_ge hh'.le,not_lt_of_ge h2.le]; rw [← one_div];exact h1.ne'
    · have hz : offsetBias r = D4 r := by rw [h2,sub_self] at heq; rw [h2];linarith
      rw [hz];simp [h2]
    · have hh := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht (sub_neg.mpr h2)) hp
      have hh' : offsetBias r < D4 r := by linarith
      simp [hh'.ne,h2,h2.ne',h1.ne',hh',not_lt_of_ge hh'.le,not_lt_of_ge h2.le];rw [← one_div];exact h1.ne'
  · have hz : offsetBias r = D4 r := by rw [← h1] at heq ⊢; linarith
    rw [hz];simp only [← h1]; simp [show ¬root4 < 8⁻¹ by rw [← one_div]; linarith]

theorem strictImprovement (h : 0 < r) (hu : r ≤ 1/4) :
    psi r < (1-2*r)^3-r^3 := by
  apply max_lt
  · have ha := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
      (by linarith : 1/2 ≤ 1-2*r) 3
    have hb := pow_le_pow_left₀ h.le hu 2
    unfold D4
    linarith [mul_le_mul_of_nonneg_left ha h.le,mul_le_mul_of_nonneg_left hb h.le,
      show 0 ≤ r^4 by positivity]
  · unfold offsetBias threeBias offsetMass
    linarith [sq_nonneg (4*dyadic r-3*r),
      mul_pos (sq_pos_of_pos h) (by linarith : 0 < 2-3*r)]

open Lean in
run_cmd do
  for nm in #[``root4_data, ``highBias, ``crossOver, ``strictImprovement] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
