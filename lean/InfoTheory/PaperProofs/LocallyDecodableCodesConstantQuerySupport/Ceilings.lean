import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Adversary
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.CeilingTools
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Hadamard

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {δ γ η θ r s : ℝ}

lemma countAbove (M : MixParams q 1 r θ) (C : Code k n) (D : RandAdaptiveDecoder k n q)
    (hn : 0 < n) (hg : 0 < γ) (hg' : γ ≤ 1) (he : 0 < η) (he' : η ≤ 1/3)
    (hr : 0 ≤ r) (hr' : r ≤ 1/4) (hd : r+3*η ≤ δ) (hs : 1/2 ≤ s)
    (hb : θ + 6*2^q*η + γ ≤ 2*s-1) :
    ((good C D δ s).card : ℝ) < cap γ η := by
  have hδ : 0 ≤ δ := by linarith
  by_cases h : 4/(γ*η^2) ≤ (n:ℝ)
  · obtain ⟨A,ha,hD,hc⟩ := prior hn C (by positivity : 0 < (γ*η^2/4)^2)
    have hsub : good C D δ s ⊆ badIndices A C η := by
      intro i hi
      by_contra hn'
      obtain ⟨hj,hq⟩ := outside_bad hn'
      obtain ⟨p,hp,hguar⟩ := (good_iff C D i hδ).mp hi
      have ht := adversary M hr hr' hn he he' C D ha (by positivity) hc hguar _ hj hd hq
      linarith [cap_large hg he hn h]
    exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card hsub)) (cap_bad C ha hn hg he hD)
  · exact lt_of_le_of_lt (Nat.cast_le.mpr (perIndex C D hδ hs))
      ((lt_of_not_ge h).trans (cap_small hg hg' he (by linarith)))

def cutoff (d : ℝ) (δ γ : ℝ) := cap γ (min (γ/d) (min δ (1/4)/3))

def threeLevel (δ : ℝ) := 1 - 2*min δ (1/4) + 3/2*(min δ (1/4))^2

/-- Theorem 1, exceptional-index bound. Tightness is hadamard_tight. -/
theorem twoQuery (C : Code k n) (D : RandAdaptiveDecoder k n 2)
    (hn : 0 < n) (hd : 0 < δ) (hg : 0 < γ) (hg' : γ ≤ 1) :
    ((good C D δ (max (1/2) (1-2*δ) + γ)).card : ℝ) < cutoff 36 δ γ := by
  let d := min δ (1/4)
  let e := min (γ/36) (d/3)
  have h1 : d ≤ δ := min_le_left _ _
  have h2 : d ≤ 1/4 := min_le_right _ _
  have h3 : e ≤ γ/36 := min_le_left _ _
  have h4 : e ≤ d/3 := min_le_right _ _
  have he : 0 < e := by unfold e d; positivity
  have hr : 0 ≤ d-3*e := by linarith
  have hr' : d-3*e < 1/4 := by linarith
  have hx : max (1/2) (1-2*δ) = 1-2*d := by
    unfold d
    rcases le_total δ (1/4) with h|h
    · rw [min_eq_left h,max_eq_right (by linarith)]
    · rw [min_eq_right h,max_eq_left (by linarith)]; norm_num
  rw [hx]
  apply countAbove (modeA (by decide : 2 ≤ 2) hr hr') C D hn hg hg' he (by linarith)
    hr hr'.le (by linarith) (by linarith)
  norm_num
  linarith

/-- Theorem 2, exceptional-index bound. -/
theorem threeQuery (C : Code k n) (D : RandAdaptiveDecoder k n 3)
    (hn : 0 < n) (hd : 0 < δ) (hg : 0 < γ) (hg' : γ ≤ 1) :
    ((good C D δ (threeLevel δ + γ)).card : ℝ) < cutoff 60 δ γ := by
  let d := min δ (1/4)
  let e := min (γ/60) (d/3)
  have h1 : d ≤ δ := min_le_left _ _
  have h2 : d ≤ 1/4 := min_le_right _ _
  have h3 : e ≤ γ/60 := min_le_left _ _
  have h4 : e ≤ d/3 := min_le_right _ _
  have he : 0 < e := by unfold e d; positivity
  have hr : 0 ≤ d-3*e := by linarith
  have hr' : d-3*e < 1/4 := by linarith
  have hs : 1/2 ≤ threeLevel δ + γ := by
    change 1/2 ≤ 1 - 2*d + 3/2*d^2 + γ
    linarith [sq_nonneg d]
  apply countAbove (modeB (by decide : 3 ≤ 3) hr hr') C D hn hg hg' he (by linarith)
    hr hr'.le (by linarith) hs
  change (1-2*(d-3*e))^2-(d-3*e)^2 + 6*2^3*e + γ ≤ 2*(1-2*d+3/2*d^2+γ)-1
  nlinarith [mul_nonneg he.le hr]

theorem threeLevel_sat (h : 1/4 ≤ δ) : threeLevel δ = 19/32 := by
  rw [threeLevel,min_eq_right h]; norm_num

open Lean in
run_cmd do
  for nm in #[``countAbove, ``twoQuery, ``threeQuery, ``threeLevel_sat] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
