import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.Basic

/-! Optimizing the linear family of multicopy tests. -/
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

noncomputable def gapSq (M H : ℝ) :=
  1 / (H^2 * (Real.sqrt (M + 1/H) + Real.sqrt M)^2)

lemma gap_pos {M H : ℝ} (hm : 0 < M) (hh : 0 < H) : 0 < gapSq M H := by
  unfold gapSq; positivity

lemma gap_parameters {M H : ℝ} (hm : 3 ≤ M) (hh : 2 ≤ H) :
    ∃ q : ℝ, 0 < q ∧ 0 ≤ H*(1+q)-1-H/q ∧
      1 - M*H/q = H*(1+q) * gapSq M H := by
  have h0 : 0 < H := by linarith
  have h1 : 0 < M := by linarith
  let a := Real.sqrt (M + 1/H)
  let b := Real.sqrt M
  let g := a - b
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have ha2 : a^2 = M+1/H := Real.sq_sqrt (by positivity)
  have hb2 : b^2 = M := Real.sq_sqrt h1.le
  have hg : 0 < g := sub_pos.mpr (by nlinarith [show 0 < 1/H by positivity])
  have h2 : H * (a+b) * g = 1 := by
    unfold g
    rw [show H * (a+b) * (a-b) = H * (a^2 - b^2) by ring,ha2,hb2]
    field_simp
    <;> ring
  have h3 : gapSq M H = g^2 := by
    change 1 / (H^2 * (a+b)^2) = _
    rw [div_eq_iff (by positivity)]
    nlinarith only [congrArg (fun x : ℝ => x^2) h2]
  have h4 : H*(g^2+2*g*b) = 1 := by
    unfold g; unfold g at h2; linarith
  have h5 : 2*g*b ≤ 1 := by
    have h6 := mul_le_mul_of_nonneg_right hh (show 0 ≤ g^2+2*g*b by positivity)
    nlinarith
  have h6 : 2 ≤ b/g := by
    rw [le_div_iff₀ hg]; nlinarith
  refine ⟨b/g,by positivity,?_,?_⟩
  · have h7 : H / (b/g) ≤ H := div_le_self h0.le (by linarith)
    nlinarith
  · rw [h3,← hb2]
    field_simp
    <;> linarith

lemma gap_cz_strict {R : ℝ} (hr : 2 ≤ R) :
    1 / (8*R^3) < gapSq (2*R-1) R := by
  have hr' : 0 < R := by linarith
  have hM : 0 < 2*R-1 := by linarith
  have hh : 1/R < 1 := by rw [div_lt_iff₀ hr']; linarith
  have h1 : Real.sqrt (2*R-1+1/R) < Real.sqrt (2*R) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have h2 : Real.sqrt (2*R-1) < Real.sqrt (2*R) :=
    Real.sqrt_lt_sqrt hM.le (by linarith)
  have h3 := pow_lt_pow_left₀ (show Real.sqrt (2*R-1+1/R) + Real.sqrt (2*R-1) <
    2*Real.sqrt (2*R) by linarith) (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h3
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith only [mul_lt_mul_of_pos_left h3 (sq_pos_of_pos hr')]

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
