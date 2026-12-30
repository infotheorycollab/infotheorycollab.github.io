import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.OrbitSpectrum
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.GramPower
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Measured

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.BB84
open Matrix Orbit Measured
open scoped Classical Matrix
variable {I : Type} [Fintype I]

def bit (u v i : Bool) : ℝ :=
  if u then sgn (v && i) / Real.sqrt 2 else if v=i then 1 else 0

lemma bit_inner (u v a b : Bool) :
    (∑ i, bit u v i * bit a b i) = Orbit.overlap u v a b := by
  have h : Real.sqrt 2 ≠ 0 := by positivity
  have h₂ := Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)
  cases u <;> cases a <;> cases v <;> cases b <;>
    norm_num [Fintype.sum_bool,bit,Orbit.overlap,sgn] <;>
    field_simp <;> nlinarith

def columns (g : Assignment I) : Matrix (Word I) (Word I) ℂ :=
  Matrix.of fun i u => ((∏ j, bit (u j) (g u j) (i j) : ℝ) : ℂ)

theorem matrix [DecidableEq I] (g : Assignment I) (u v : Word I) :
    ((columns g)ᴴ * columns g) u v = (Orbit.gram g u v : ℂ) := by
  have he : (∑ i : Word I, (∏ j, bit (u j) (g u j) (i j)) *
        (∏ j, bit (v j) (g v j) (i j))) = Orbit.gram g u v := by
    simp only [← Finset.prod_mul_distrib,Orbit.gram,← bit_inner]
    exact (Fintype.prod_sum (κ:=fun _ : I => Bool)
      (fun j t => bit (u j) (g u j) t * bit (v j) (g v j) t)).symm
  rw [← he]
  simp [Matrix.mul_apply,columns]

theorem unit (g : Assignment I) (u : Word I) :
    ((columns g)ᴴ * columns g) u u = 1 := by
  simp [matrix,Orbit.gram,Orbit.overlap]

lemma weighted_eq (g : Assignment I) (p : Word I → ℝ) :
    Spectral.gram (columns g) p = (Orbit.weighted g p).map Complex.ofRealHom := by
  ext i j
  simp [Spectral.gram,Spectral.powers,mul_diagonal,diagonal_mul,matrix,Orbit.weighted,
    Real.sqrt_eq_rpow]

def value (g : Assignment I) (p : Word I → ℝ) :=
  (Spectral.negS (Spectral.weighted (columns g) p) - energy p) / Real.log 2

/-- Invariance directly for the quantum mixture, via rectangular cyclicity. -/
theorem invariant_value (a : Lift I) (g : Assignment I) {p : Word I → ℝ} (hp : ∀ i, 0 ≤ p i) :
    value (act a g) (p ∘ a.base.perm.symm) = value g p := by
  have he : energy (p ∘ a.base.perm.symm) = energy p :=
    Equiv.sum_comp a.base.perm.symm (fun i => Increment.phi (p i))
  have h₀ : Spectral.entropyTerm 0 = 0 := by simp [Spectral.entropyTerm]
  rw [value,value,he,Spectral.negS,Spectral.negS,← Spectral.gram_cycle _
    (show ∀ i, 0 ≤ (p ∘ a.base.perm.symm) i from fun _ => hp _) _ h₀,
    ← Spectral.gram_cycle _ hp _ h₀,weighted_eq,weighted_eq,
    Matrix.charpoly_map,Matrix.charpoly_map,Orbit.spectrum]

open Lean in
run_cmd do
  for n in #[``bit_inner,``matrix,``unit,``weighted_eq,``invariant_value] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.BB84
end
