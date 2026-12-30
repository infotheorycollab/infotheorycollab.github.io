import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Coupling

namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance

/-- Rigidity of the product threshold, including both symmetric minimizers. -/
theorem threshold_rigidity (a b : ℝ) (h : a + b - 2*a*b ≤ Real.sqrt 2 - 1)
    (h₁ : 1 - a - b ≤ Real.sqrt 2 - 1) (h₂ : a + b - 1 ≤ Real.sqrt 2 - 1) :
    a = b ∧ (a = 1 - Real.sqrt 2 / 2 ∨ a = Real.sqrt 2 / 2) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h₃ : 0 ≤ a + b - (2 - Real.sqrt 2) := by linarith
  have h₄ : 0 ≤ Real.sqrt 2 - (a + b) := by linarith
  have he : (a - b)^2 + (a + b - (2 - Real.sqrt 2)) * (Real.sqrt 2 - (a + b)) ≤ 0 := by
    nlinarith
  have hab : a = b := by nlinarith [mul_nonneg h₃ h₄]
  have hz : (a + b - (2 - Real.sqrt 2)) * (Real.sqrt 2 - (a + b)) = 0 := by
    nlinarith [mul_nonneg h₃ h₄, sq_nonneg (a - b)]
  refine ⟨hab, ?_⟩
  rcases mul_eq_zero.mp hz with h' | h'
  · left; linarith
  · right; linarith

/-- Theorem 1(a), equality at zero covariance. The four vanishing masses
in each branch are exactly the forbidden outcomes for OR and AND respectively. -/
theorem equality_iff_or_and
    (p000 p001 p010 p011 p100 p101 p110 p111 : ℝ)
    (h000 : 0 ≤ p000) (h001 : 0 ≤ p001) (h010 : 0 ≤ p010) (h011 : 0 ≤ p011)
    (h100 : 0 ≤ p100) (h101 : 0 ≤ p101) (h110 : 0 ≤ p110) (h111 : 0 ≤ p111)
    (hsum : p000 + p001 + p010 + p011 + p100 + p101 + p110 + p111 = 1)
    (hfair : p100 + p101 + p110 + p111 = 1 / 2)
    (hc : p011 + p111 = (p010 + p011 + p110 + p111)*(p001 + p011 + p101 + p111)) :
    let a := p010 + p011 + p110 + p111
    let b := p001 + p011 + p101 + p111
    let q := 1 - 1 / Real.sqrt 2
    (p010 + p011 + p100 + p101) + (p001 + p011 + p100 + p110) = Real.sqrt 2 - 1 ↔
    (a = q ∧ b = q ∧ p001 = 0 ∧ p010 = 0 ∧ p011 = 0 ∧ p100 = 0) ∨
    (a = 1 - q ∧ b = 1 - q ∧ p011 = 0 ∧ p100 = 0 ∧ p101 = 0 ∧ p110 = 0) := by
  intro a b q
  change p011 + p111 = a*b at hc
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hq : q = 1 - Real.sqrt 2 / 2 := by
    have hp : 0 < Real.sqrt 2 := by positivity
    dsimp [q]; field_simp; nlinarith
  have ha : a = p010 + p011 + p110 + p111 := rfl
  have hb : b = p001 + p011 + p101 + p111 := rfl
  rw [hq]
  constructor
  · intro hd
    obtain ⟨hab,h⟩ := threshold_rigidity a b (by linarith) (by linarith) (by linarith)
    rw [← hab] at hc
    rcases h with h | h
    · rw [h] at hc
      left
      refine ⟨h, by linarith, ?_, ?_, ?_, ?_⟩ <;> linarith
    · rw [h] at hc
      right
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro (⟨h,k,l,m,n,o⟩ | ⟨h,k,l,m,n,o⟩) <;> linarith

run_cmd do
  for result in [``threshold_rigidity, ``equality_iff_or_and] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance
