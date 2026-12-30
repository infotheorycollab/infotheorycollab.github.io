import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Choose

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {x y : ℝ}

lemma mass_le (hx : 0 < x) (hx' : x ≤ 1/4) : offsetMass x ≤ x^2 := by
  obtain ⟨_,h1,h2⟩ := dyadic_bounds hx hx'
  unfold offsetMass
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2.le)]

lemma mass_diff (hx : 0 < x) (h : x ≤ y) (hy : y ≤ 1/4) :
    0 ≤ offsetMass y - offsetMass x ∧ offsetMass y - offsetMass x ≤ 2*(y-x) := by
  obtain ⟨_,hp,hp'⟩ := dyadic_bounds hx (h.trans hy)
  have hp0 := dyadic_pos x
  obtain ⟨_,hq,_⟩ := dyadic_bounds (hx.trans_le h) hy
  by_cases he : degree x = degree y
  · have he' : dyadic y = dyadic x := by unfold dyadic; rw [he]
    unfold offsetMass
    rw [he']
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x+y-2*dyadic x by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2-3*(x+y-2*dyadic x) by linarith)]
  · have ht : degree y < degree x := lt_of_le_of_ne
      (Nat.ceil_mono (Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
        (one_div_pos.mpr (hx.trans_le h)) (one_div_le_one_div_of_le hx h))) (Ne.symm he)
    have hl : 2*dyadic x ≤ dyadic y := by
      unfold dyadic
      have hc := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show degree y + 1 ≤ degree x from ht)
      rw [pow_succ] at hc
      field_simp; linarith
    constructor
    · have ht' : x^2 ≤ dyadic y ^ 2 := pow_le_pow_left₀ hx.le (by linarith) _
      have hq' : dyadic y ^ 2 ≤ offsetMass y := by unfold offsetMass; nlinarith [sq_nonneg (y-dyadic y)]
      linarith [mass_le hx (h.trans hy)]
    · have hsq : y^2-x^2 ≤ (y-x)/2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1/2-(x+y) by linarith)]
      have hlo : x^2-offsetMass x ≤ (y-x)/2 := by
        unfold offsetMass
        nlinarith [mul_nonneg (show 0 ≤ 1/2-2*(x-dyadic x) by linarith)
          (sub_nonneg.mpr hp'.le)]
      linarith [mass_le (hx.trans_le h) hy]

lemma bias_lip (hx : 0 < x) (h : x ≤ y) (hy : y ≤ 1/4) :
    |offsetBias x - offsetBias y| ≤ 22*(y-x) := by
  have hm := mass_diff hx h hy
  unfold offsetBias threeBias
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1/2-x-y by linarith)]

lemma psi_loss (hx : 0 < x) (h : x ≤ y) (hy : y ≤ 1/4) :
    psi x ≤ psi y + 22*(y-x) := by
  unfold psi
  apply max_le
  · apply le_trans _ (add_le_add (le_max_left _ _) (le_refl _))
    have ht : 32*(x^2+x*y+y^2) ≤ 14 := by
      nlinarith [mul_self_le_mul_self hx.le h,
        mul_self_le_mul_self (hx.le.trans h) hy,mul_le_mul_of_nonneg_right h (hx.le.trans h)]
    unfold D4
    linarith [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h),
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x+y by linarith)]
  · linarith [(abs_le.mp (bias_lip hx h hy)).2,le_max_right (D4 y) (offsetBias y)]

theorem exists_interior (hy : 0 < y) (hy' : y ≤ 1/4) {s : ℝ} (h : psi y < s) :
    ∃ x : ℝ, 0 < x ∧ x < y ∧ psi x < s := by
  let a := min (y/2) ((s-psi y)/44)
  have ha : 0 < a := lt_min (by linarith) (by linarith)
  have hu : a ≤ y/2 := min_le_left _ _
  have hv : a ≤ (s-psi y)/44 := min_le_right _ _
  have hx : 0 < y-a := by linarith
  exact ⟨y-a,hx,by linarith,by linarith [psi_loss hx (by linarith) hy']⟩

open Lean in
run_cmd do
  for nm in #[``mass_le, ``mass_diff, ``bias_lip, ``psi_loss, ``exists_interior] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
