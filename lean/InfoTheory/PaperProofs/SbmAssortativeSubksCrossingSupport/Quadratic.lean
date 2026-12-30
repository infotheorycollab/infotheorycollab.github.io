import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.EdgeBounds

namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology MeasureTheory
noncomputable section

lemma discriminant {q δ t : ℝ} (hq : 3 ≤ q) (hd : 0 ≤ δ)
    (hd' : δ < 2) (he : (q+1)*(q-2)^2*δ^2 < 4*q*(q-1)) (ht : t ∈ Icc (0:ℝ) 1) :
    ((q-2)*((1+δ)+δ*(q-1)*t))^2 <
      4*(q-1)*((1+δ)*(1+q*t)+δ*(q-1)*t^2)*(q-1) := by
  let a := (1+δ)*((q-2)^2*(1+δ)-4*(q-1)^2)
  let b := 2*(q-1)*(1+δ)*((q-2)^2*δ-2*q*(q-1))
  let c := (q-1)^2*δ*((q-2)^2*δ-4*(q-1))
  have h1 : 0 < q-1 := by linarith
  have ha : a < 0 := by
    apply mul_neg_of_pos_of_neg (by positivity)
    nlinarith [mul_lt_mul_of_pos_left hd' (show 0 < (q-2)^2 by nlinarith)]
  have hb : b < 0 := by
    apply mul_neg_of_pos_of_neg (by positivity)
    nlinarith [mul_lt_mul_of_pos_left hd' (show 0 < (q-2)^2 by nlinarith)]
  have hbc : b+c < 0 := by
    have hm : (q+1)*(q-2)^2*δ^2 - 4*q*(q-1) - δ*(6*q^2-4*q-4) < 0 :=
      sub_neg.mpr ((sub_neg.mpr he).trans_le (mul_nonneg hd (by nlinarith)))
    have h := mul_neg_of_pos_of_neg h1 hm
    unfold b c
    linarith only [h]
  have ht' : 0 ≤ t := ht.1
  have hl : a + b*t + c*t^2 < 0 := by
    linarith only [ha,mul_nonpos_of_nonpos_of_nonneg hbc.le (sq_nonneg t),
      mul_nonpos_of_nonpos_of_nonneg hb.le (mul_nonneg ht' (sub_nonneg.mpr ht.2))]
  unfold a b c at hl
  linarith only [hl]

lemma quadratic_pos {q δ t : ℝ} (hq : 3 ≤ q) (hd : 0 ≤ δ)
    (hd' : δ < 2) (he : (q+1)*(q-2)^2*δ^2 < 4*q*(q-1)) (ht : t ∈ Icc (0:ℝ) 1)
    (s : ℝ) :
    0 < (q-1)*((1+δ)*(1+q*t)+δ*(q-1)*t^2)*s^2 -
      (q-2)*((1+δ)+δ*(q-1)*t)*s+(q-1) := by
  let A := (q-1)*((1+δ)*(1+q*t)+δ*(q-1)*t^2)
  let B := (q-2)*((1+δ)+δ*(q-1)*t)
  have h : B^2 < 4*A*(q-1) := by
    unfold A B
    linarith only [discriminant hq hd hd' he ht]
  have hq' : 0 < q := by linarith
  have h1 : 0 < q-1 := by linarith
  have ht' := ht.1
  have hA : 0 < A := by unfold A; positivity
  change 0 < A*s^2-B*s+(q-1)
  apply pos_of_mul_pos_right _ hA.le
  nlinarith only [h,sq_nonneg (2*A*s-B)]

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
