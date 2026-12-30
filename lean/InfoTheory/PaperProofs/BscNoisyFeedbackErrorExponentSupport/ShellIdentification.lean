import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ShellML

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section
variable {m k : ℕ}

def shellError (p q : ℝ) (x y : Word m) (g : ShellDecoder m k) :=
  ∑ X, listMass m k * ∑ w, midpointKernel p x y w *
    ∑ z, wordKernel q w z * shellMiss g X (matchEcho x z)

theorem shellError_identification (p q : ℝ) (x y : Word m) (g : ShellDecoder m k) :
    shellError p q x y g = ∑ z, idKernel (idPlus p q) (mismatch x y) z *
      ∑ X, listMass m k * shellMiss g X z := by
  have he (z : Word m) : matchEcho x (matchEcho x z) = z := (echoEquiv x).left_inv z
  unfold shellError
  simp_rw [fun X => identification_echo p q x y (fun z => shellMiss g X (matchEcho x z)),he]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun X _ => ?_
  ring

/-- The finite shell estimate in Lemma 2. Two messages are fixed, and the other
k prefix words are independent uniform words. The channel output is the echo
of a sample from the pairwise midpoint law. -/
theorem shell_identification {p q d lo hi ρ : ℝ} (hp : 0 < p ∧ p < 1/2)
    (hq : 0 ≤ q ∧ q < 1/2) (hd : 0 < d ∧ d < 1/2) (hr : 0 < ρ ∧ ρ ≤ 1)
    {x y : Word m} (hu : shell d lo hi (mismatch x y))
    {g : ShellDecoder m k} (hg : IsShellML (idPlus p q) d lo hi x y g) :
    let a := idPlus p q
    let A₀ := ccRow a d a ρ
    let A₁ := ccRow a d (1/2) ρ
    shellError p q x y g ≤ (((k:ℝ)+2)*shellFactor m d hi)^ρ *
      exp (-(m:ℝ)*(ccExponent a d ρ - max lo hi*|log (A₁/A₀)|)) := by
  have ha := idPlus_range hp hq
  have hd' : 0 < d ∧ d < 1 := ⟨hd.1,by linarith [hd.2]⟩
  intro a A₀ A₁
  rw [shellError_identification]
  refine (Finset.sum_le_sum fun z _ => shell_conditional ha hd hr hu hg z).trans ?_
  rw [← Finset.mul_sum,identification_product ha hd']
  apply mul_le_mul_of_nonneg_left _ (by unfold shellFactor; positivity)
  exact shell_row_bound (ccRow_pos ha hd' ha ρ) (ccRow_pos ha hd' (b:=1/2) (by norm_num) ρ) hu

end
open Lean Elab Command in
run_cmd do
  let axioms ← Lean.collectAxioms ``shell_identification
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do throwError "shell_identification depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
