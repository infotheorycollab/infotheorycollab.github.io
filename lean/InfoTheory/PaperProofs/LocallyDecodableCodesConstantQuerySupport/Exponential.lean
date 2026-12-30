import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.LinearFour
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Nonlinear
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Lipschitz

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {δ ε : ℝ}

/-- A single pair of constants witnesses the logarithmic upper bound and
the exponential lower bound, simultaneously at all dimensions. -/
def Exponential (F : ℕ → ℕ → Prop) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ k n, 0 < k → 0 < n → F k n →
    (k:ℝ) ≤ (a+b)*Real.logb 2 (2*n) ∧
    (2*b ≤ (k:ℝ) → (2:ℝ)^((k:ℝ)/(2*a)) ≤ n)

lemma ofAffine {F : ℕ → ℕ → Prop} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ k n, 0 < k → 0 < n → F k n →
      (k:ℝ) ≤ a * Real.logb 2 n + b) : Exponential F := by
  refine ⟨a,b,ha,hb,?_⟩
  intro k n hk hn hf
  have h1 := h k n hk hn hf
  have hn' : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn0 : (0:ℝ) < n := by linarith
  constructor
  · have h2 : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) hn'
    have he : Real.logb 2 (2*n) = 1 + Real.logb 2 n := by
      rw [Real.logb,Real.log_mul (by norm_num) hn0.ne',add_div,
        div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',Real.logb]
    rw [he]
    nlinarith
  · intro hb'
    rw [← Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) hn0,
      div_le_iff₀ (by positivity)]
    linarith

theorem linearExponential (hd : 0 < δ) (he : ε ≤ 1/2)
    (hg : psi (min δ (1/4)) < 2*ε) :
    Exponential (fun k n => ∃ (g : Fin n → Message k) (D : RandAdaptiveDecoder k n 4),
      AdaptiveLDC (linearCode g) D δ (1/2+ε)) := by
  obtain ⟨r,hr,hr',hp⟩ := exists_interior (by positivity) (min_le_right _ _) hg
  let z := min δ (1/4)-r
  have hz : 0 < z := sub_pos.mpr hr'
  have hΔ := sub_pos.mpr hp
  apply ofAffine (a := 2/z) (b := 4/((2*ε-psi r)*z^2)+2/z) (by positivity) (by positivity)
  rintro k n _ hn ⟨g,D,hD⟩
  have hh := linearFour hn g D he hD hr hr' hp
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have ht : Real.logb 2 (2*n) = 1 + Real.logb 2 n := by
    rw [Real.logb,Real.log_mul (by norm_num) hn0.ne',add_div,
      div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne',Real.logb]
  rw [ht] at hh
  refine hh.trans_eq ?_
  unfold z
  ring

theorem nonlinearExponential (hd : 0 < δ) (he : 0 < ε) (he' : ε ≤ 1/2)
    (hg : 0 < 2*ε-theta4 (min δ (1/4))) :
    Exponential (fun k n => ∃ (C : Code k n) (D : RandAdaptiveDecoder k n 4),
      AdaptiveLDC C D δ (1/2+ε)) := by
  let Δ := 2*ε-theta4 (min δ (1/4))
  change 0 < Δ at hg
  let η := min (Δ/300) (min δ (1/4)/3)
  have hη : 0 < η := by unfold η; positivity
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hl' := Real.log_pos (by norm_num : (1:ℝ)<4)
  apply ofAffine (a := 128/η^4 * Real.log 2)
    (b := 128/η^4 * Real.log 4 + 1536/(Δ^2*η^6)+11/η^2) (by positivity) (by positivity)
  rintro k n hk hn ⟨C,D,hD⟩
  refine (nonlinearFour hk hn C D hd he he' hD hg).trans_eq ?_
  change 128/η^4 * Real.log (4*n) + 1536/(Δ^2*η^6) + 11/η^2 = _
  rw [Real.log_mul (by norm_num) (by positivity),Real.logb]
  field_simp <;> ring

open Lean in
run_cmd do
  for nm in #[``ofAffine, ``linearExponential, ``nonlinearExponential] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
