import Mathlib.Tactic

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

/-- Conditional two-sign law with common mean m and correlation c. -/
def agreeFiber (m c : ℝ) : Prop :=
  0 ≤ (1+2*m+c)/4 ∧ 0 ≤ (1-c)/4 ∧ 0 ≤ (1-2*m+c)/4

theorem agreeFiber_iff (m c : ℝ) : agreeFiber m c ↔ 2*|m|-1 ≤ c ∧ c ≤ 1 := by
  unfold agreeFiber
  rcases le_total 0 m with h|h
  · rw [abs_of_nonneg h]
    constructor <;> intro h' <;> rcases h' with ⟨_,_⟩ <;> constructor <;> grind
  · rw [abs_of_nonpos h]
    constructor <;> intro h' <;> rcases h' with ⟨_,_⟩ <;> constructor <;> grind

/-- Eliminate the two conditional correlations, including zero-mass fibers. -/
theorem agree_correlation_exists {γ u a b : ℝ} (hγ : 0 ≤ γ ∧ γ ≤ 1)
    (hu : 0 ≤ u ∧ u ≤ 1) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    (∃ c d : ℝ, agreeFiber a c ∧ agreeFiber b d ∧ u*c + (1-u)*d = γ^2) ↔
      u*|a|+(1-u)*|b| ≤ (1+γ^2)/2 := by
  simp only [agreeFiber_iff]
  constructor
  · rintro ⟨c,d,hc,hd,he⟩
    linarith only [he, mul_le_mul_of_nonneg_left hc.1 hu.1,
      mul_le_mul_of_nonneg_left hd.1 (sub_nonneg.mpr hu.2)]
  · intro hh
    let L := u*(2*|a|-1) + (1-u)*(2*|b|-1)
    have hl : L ≤ γ^2 := by unfold L; linarith only [hh]
    have hg : γ^2 ≤ 1 := by nlinarith [hγ.1, hγ.2]
    by_cases e : γ^2 = 1
    · exact ⟨1,1,⟨by linarith, le_rfl⟩,⟨by linarith, le_rfl⟩,by linarith⟩
    have hp : 0 < 1-L := sub_pos.mpr (hl.trans_lt (hg.lt_of_ne e))
    let s := (1-γ^2)/(1-L)
    have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hg) hp.le
    have hs' : s ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
    have hm (x : ℝ) (hx : |x| ≤ 1) :
        2*|x|-1 ≤ 1-s*(1-(2*|x|-1)) ∧ 1-s*(1-(2*|x|-1)) ≤ 1 := by
      constructor <;> nlinarith [mul_nonneg hs (sub_nonneg.mpr hx),
        mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hx)]
    refine ⟨_,_,hm a ha,hm b hb,?_⟩
    have he : s*(1-L) = 1-γ^2 := div_mul_cancel₀ _ hp.ne'
    unfold L at he
    linarith only [he]

/-- The four conditional disagreement atoms after substituting
m₊ = γ+t, m₋ = γ-t and c = -γ². -/
theorem disagree_correlation_iff (γ t : ℝ) :
    (0 ≤ (1+(γ+t)-(γ-t)-γ^2)/4 ∧
     0 ≤ (1+(γ+t)+(γ-t)+γ^2)/4 ∧
     0 ≤ (1-(γ+t)-(γ-t)+γ^2)/4 ∧
     0 ≤ (1-(γ+t)+(γ-t)-γ^2)/4) ↔ |t| ≤ (1-γ^2)/2 := by
  rw [abs_le]
  constructor
  · rintro ⟨ha,_,_,hd⟩
    constructor <;> linarith
  · rintro ⟨hl,hr⟩
    refine ⟨by linarith, ?_, ?_, by linarith⟩ <;> nlinarith [sq_nonneg (1-γ), sq_nonneg (1+γ)]

/-- Every disagreement parameter gives an agreement point at u = 1/2. -/
theorem disagree_to_agree {γ t : ℝ} (hγ : 0 ≤ γ ∧ γ ≤ 1) (ht : |t| ≤ (1-γ^2)/2) :
    |γ+t| ≤ 1 ∧ |γ-t| ≤ 1 ∧ (γ+t)/2+(γ-t)/2 = γ ∧
      |γ+t|/2+|γ-t|/2 ≤ (1+γ^2)/2 := by
  obtain ⟨hl,hr⟩ := abs_le.mp ht
  have hsq := sq_nonneg (1-γ)
  have h₁ := hγ.1
  have h₂ := sq_nonneg γ
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩, abs_le.mpr ⟨by linarith,by linarith⟩, by ring, ?_⟩
  rcases le_total 0 (γ+t) with ha|ha <;> rcases le_total 0 (γ-t) with hb|hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]; linarith
  · rw [abs_of_nonneg ha, abs_of_nonpos hb]; linarith
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]; linarith
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]; linarith

open Lean Elab Command in
run_cmd do
  for result in #[``agreeFiber_iff, ``agree_correlation_exists, ``disagree_correlation_iff,
      ``disagree_to_agree] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
