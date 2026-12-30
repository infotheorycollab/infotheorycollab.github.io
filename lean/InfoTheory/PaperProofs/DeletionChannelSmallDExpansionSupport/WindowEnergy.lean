import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ExpNorm
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.SampleNorm
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Action

/-! Each complete sweep of a shift register reads one overlapping window at every step. Under independent uniform endpoints each window has the same uniform law. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

open Stretch

def window (x : Word (n+n)) (i : Fin n) : Word n :=
  fun j => x ⟨i.val + 1 + j.val, by omega⟩

def sweep (v : Word n → ℂ) (x : Word (n+n)) := ∑ i : Fin n, v (window x i)

def defect (v : Word n → ℂ) (x y : Word n) := Complex.exp (sweep v (Fin.append x y)) - 1

theorem sweep_norm (v : Word n → ℂ) {p : ℝ} (hp : 1 ≤ p) :
    normP p (sweep v) ≤ n * normP p v := by
  refine (normP_sum hp univ (fun i x => v (window x i))).trans ?_
  have hh (i : Fin n) : normP p (fun x => v (window x i)) = normP p v := by
    let e (j : Fin n) : Fin (n+n) := ⟨i.val + 1 + j.val,by omega⟩
    exact coord_norm e (fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val (n+n)) h))) v p
  simp only [hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_rfl

theorem sweep_energy (v : Word n → ℂ) :
    energy (defect v) = rms (fun x => Complex.exp (sweep v x) - 1)^2 := by
  rw [energy,rms_sq,← Equiv.sum_comp (joinEquiv n n),Fintype.sum_prod_type]
  simp only [rms_sq,defect,joinEquiv,Equiv.coe_fn_mk,← sum_div,div_div]
  simp [Word,pow_add]

theorem kernel_energy (v : Word n → ℂ)
    (h : ∀ p : ℝ, 1 ≤ p → n * normP p v ≤ p/512) :
    energy (defect v) ≤ (1/32:ℝ)^2 := by
  rw [sweep_energy]
  exact pow_le_pow_left₀ (rms_nonneg _) (exp_rms _ (fun p hp =>
    (sweep_norm v hp).trans (h p hp))) 2

open Lean in
run_cmd do
  for nm in #[``sweep_norm,``sweep_energy,``kernel_energy] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
