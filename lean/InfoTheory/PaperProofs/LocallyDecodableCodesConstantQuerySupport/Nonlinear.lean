import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Ceilings
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Matching

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {δ ε η Δ d : ℝ}

/-- Degree-two matching overwrite bound. The empty monomial tests the bias. -/
theorem matchingBound (hk : 1 ≤ k) (hn : 1 ≤ n)
    (C : Code k n) {A : Finset (Word k)} (ha : A.Nonempty) (he : 0 < η) (he' : η < 1)
    (h : ∀ i (J : Finset (Fin n)), (J.card : ℝ) < η*n → ¬ Quiet A C i J 2 η) :
    (k : ℝ) < 128/η^4 * Real.log (4*n) + (6 * divKL A + 11) / η^2 := by
  have heq : (128/η^4 * Real.log (4*n)) =
      32 * Real.log (4*n)/((η/2)^2*η^2) := by field_simp; ring
  rw [heq]
  apply refinedCover hk hn C A ha (by positivity) (by linarith) he he'
  intro i hi S hs
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  by_contra! hc
  apply h i S (by linarith [mul_pos he hn'])
  intro U hu hc'
  by_cases hz : U.card = 0
  · rw [card_eq_zero.mp hz]; simpa [corr,monoSign] using hi
  · exact hc U (by omega) hc' hu

def theta4 (r : ℝ) := (1-2*r)^3-r^3

lemma theta4_loss (hd : d ≤ 1/4) (he : 0 ≤ η) (hr : 0 ≤ d-3*η) :
    theta4 (d-3*η) ≤ theta4 d + 18*η := by
  have hp (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/4) : 9*x^2 ≤ 8*x := by nlinarith
  have h1 := hp d (by linarith) hd
  have h2 := hp (d-3*η) hr (by linarith)
  have h3 : 9*d*(d-3*η) ≤ 4*d + 4*(d-3*η) := by nlinarith [sq_nonneg (3*η)]
  unfold theta4
  linarith only [mul_le_mul_of_nonneg_left h1 he, mul_le_mul_of_nonneg_left h2 he,
    mul_le_mul_of_nonneg_left h3 he]

lemma smallBlock (hd : 0 < Δ) (hd' : Δ ≤ 1) (he : 0 < η) (he' : η ≤ 1) :
    16/(Δ*η^2) ≤ 1536/(Δ^2*η^6) := by
  field_simp
  have h : Δ*η^4 ≤ 1 := mul_le_one₀ hd' (by positivity) (pow_le_one₀ he.le he')
  linarith

/-- High-correctness obstruction for adaptive nonlinear four-query codes. -/
theorem nonlinearFour (hk : 1 ≤ k) (hn : 1 ≤ n) (C : Code k n)
    (D : RandAdaptiveDecoder k n 4) (hd : 0 < δ) (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (h : AdaptiveLDC C D δ (1/2+ε))
    (hΔ : 0 < 2*ε-theta4 (min δ (1/4))) :
    let d := min δ (1/4)
    let Δ := 2*ε-theta4 d
    let η := min (Δ/300) (d/3)
    (k:ℝ) ≤ 128/η^4 * Real.log (4*n) + 1536/(Δ^2 * η^6) + 11/η^2 := by
  intro d Δ η
  change 0 < Δ at hΔ
  have h1 : d ≤ δ := min_le_left _ _
  have h2 : d ≤ 1/4 := min_le_right _ _
  have hd' : 0 < d := by unfold d; positivity
  have h3 : η ≤ Δ/300 := min_le_left _ _
  have h4 : η ≤ d/3 := min_le_right _ _
  have he : 0 < η := lt_min (by positivity) (by positivity)
  have hr : 0 ≤ d-3*η := by linarith
  have hr' : d-3*η < 1/4 := by linarith
  have ht : Δ ≤ 1 := by
    unfold Δ theta4
    linarith [pow_le_pow_left₀ hd'.le (by linarith : d ≤ 1-2*d) 3]
  have hn' : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  by_cases hx : 16/(Δ*η^2) ≤ (n:ℝ)
  · obtain ⟨A,ha,hD,hc⟩ := prior hn C (by positivity : 0 < (Δ*η^2/16)^2)
    have hy : (k : ℝ) < 128/η^4 * Real.log (4*n) + (6 * divKL A + 11) / η^2 := by
      apply matchingBound hk hn C ha he (by linarith)
      intro i J hj hq
      have hz := adversary (modeB (by decide : 3 ≤ 4) hr hr') hr hr'.le hn he
        (by linarith) C D ha (by positivity) hc (h i) J hj (by linarith) hq
      have ho : 2*(1/(n:ℝ)+Real.sqrt ((Δ*η^2/16)^2))/η^2 ≤ Δ/4 := by
        convert cap_large (by positivity : 0 < Δ/4) he hn (by convert hx using 1; field_simp; ring) using 1
        congr 4 <;> ring
      change 2*(1/2+ε)-1 ≤ theta4 (d-3*η) + 6*2^4*η + _ at hz
      linarith [theta4_loss h2 he.le hr, show Δ = 2*ε-theta4 d from rfl]
    have hb : 6 * divKL A / η^2 ≤ 1536/(Δ^2 * η^6) := by
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by norm_num))
        (by positivity : 0 ≤ η^2)).trans ?_
      apply le_of_eq; field_simp; ring
    rw [add_div] at hy
    linarith
  · have hi : (k:ℝ) ≤ n := Nat.cast_le.mpr (allIndices hd.le (by linarith) h)
    have hl : 0 ≤ Real.log (4*n) := Real.log_nonneg (by linarith)
    linarith [smallBlock hΔ ht he (by linarith),
      show 0 ≤ 128/η^4 * Real.log (4*n) by positivity, show 0 ≤ 11/η^2 by positivity]

open Lean in
run_cmd do
  for nm in #[``matchingBound, ``theta4_loss, ``smallBlock, ``nonlinearFour] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
