import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.Model

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
open Set
variable {X Y Z T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]

namespace Numeric

lemma affine_average (l : Layer Bool) (A : DMC Bool Y) (B : DMC Bool Z) (C : DMC Bool T)
    (a b c m n k d : ℝ)
    (h : ∀ P : ProbDist Bool, a*A.mutualInfo P + b*B.mutualInfo P + c*C.mutualInfo P +
      m*P.pmf true + n ≤ k*P.pmf true + d) :
    a*l.avg A + b*l.avg B + c*l.avg C + m*l.mix.pmf true + n ≤ k*l.mix.pmf true + d := by
  let w := l.weight.pmf
  have hu (f : l.U → ℝ) (r : ℝ) :
      (∑ i, w i * (r*f i)) = r * ∑ i, w i * f i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h (l.row i)) (show 0 ≤ w i from l.weight.nonneg i)
  have hw (r : ℝ) : ∑ i, w i*r = r := by
    rw [← Finset.sum_mul,show ∑ i, w i = 1 from l.weight.sum_one,one_mul]
  simp only [mul_add, Finset.sum_add_distrib,hu,hw] at hh
  exact hh

/-- Dual bound used by the asymmetric numerical separation. The three
pointwise hypotheses are univariate interval checks on the Bernoulli parameter. -/
theorem dual (A : DMC Bool Y) (B : DMC Bool Z) (C : DMC Bool T)
    (a b c s m n k d U : ℝ) (hs : 0 ≤ s) (ha : s ≤ a) (hb : s ≤ b) (hc : 0 ≤ c)
    (h₁ : ∀ P : ProbDist Bool, (a-s)*A.mutualInfo P - (b-s)*B.mutualInfo P ≤ m*P.pmf true + n)
    (h₂ : ∀ P : ProbDist Bool, s*A.mutualInfo P + (b-s)*B.mutualInfo P - c*C.mutualInfo P +
      m*P.pmf true + n ≤ k*P.pmf true + d)
    (h₃ : ∀ P : ProbDist Bool, c*C.mutualInfo P + k*P.pmf true + d ≤ U)
    (r : Rate) (hr : r ∈ supMC A B C) : a*r.1 + b*r.2.1 + c*r.2.2 ≤ U := by
  obtain ⟨_,l,h3,h2,h1,h12,_⟩ := hr
  have h (i : l.U) :
      (a-s)*(l.inner i).avg A - (b-s)*(l.inner i).avg B +
        s*A.mutualInfo (l.outer.row i) + (b-s)*B.mutualInfo (l.outer.row i) -
        c*C.mutualInfo (l.outer.row i) ≤ k*(l.outer.row i).pmf true + d := by
    have hv := affine_average (l.inner i) A B C (a-s) (-(b-s)) 0 0 0 m n
      (fun P => by simpa only [zero_mul,add_zero,neg_mul,sub_eq_add_neg] using h₁ P)
    change _ ≤ k*(l.inner i).mix.pmf true + d
    unfold Tower.outer
    dsimp only
    linarith only [hv,h₂ (l.inner i).mix]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (l.weight.nonneg i)
  have hu (f : l.U → ℝ) (v : ℝ) :
      (∑ i, l.weight.pmf i * (v*f i)) = v * ∑ i, l.weight.pmf i * f i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,hu] at hsum
  rw [← Finset.sum_mul,l.weight.sum_one,one_mul] at hsum
  change (a-s)*l.avg A - (b-s)*l.avg B + s*l.outer.avg A + (b-s)*l.outer.avg B -
    c*l.outer.avg C ≤ k*l.outer.mix.pmf true + d at hsum
  unfold Tower.middle at h2
  unfold Layer.info at h3
  linarith only [hsum,h₃ l.outer.mix,mul_le_mul_of_nonneg_left h3 hc,
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ha),mul_le_mul_of_nonneg_left h12 hs]

/-- Rigidity inside the open cone. Increasing the first weight a little leaves
the support value unchanged, so every maximizer has zero first rate. -/
theorem positive_optimum {a b c h C₂ C₃ : ℝ} {r : Rate}
    (ha : 3 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : Positive r) (h₂ : r.2.1 ≤ C₂) (h₃ : r.2.2 ≤ C₃)
    (hs₂ : b*C₂ < h) (hs₃ : c*C₃ < h)
    (he : 3*r.1 + b*r.2.1 + c*r.2.2 = h)
    (hu : a*r.1 + b*r.2.1 + c*r.2.2 ≤ h) :
    r.1 = 0 ∧ 0 < r.2.1 ∧ 0 < r.2.2 := by
  have h₀ : r.1 = 0 := by
    rcases hr.1.eq_or_lt with hz|hp
    · exact hz.symm
    linarith only [he,hu,mul_lt_mul_of_pos_right ha hp]
  rw [h₀, mul_zero,zero_add] at he
  refine ⟨h₀,lt_of_not_ge (fun ht => ?_),lt_of_not_ge (fun ht => ?_)⟩
  · linarith only [he,hs₃,mul_le_mul_of_nonneg_left h₃ hc,mul_nonpos_of_nonneg_of_nonpos hb ht]
  linarith only [he,hs₂,mul_le_mul_of_nonneg_left h₂ hb,mul_nonpos_of_nonneg_of_nonpos hc ht]

end Numeric

open Lean in
run_cmd do
  for n in #[``Numeric.dual, ``Numeric.positive_optimum] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers
end
