import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Centering
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunStationary
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunDelay

/-! Local existence of stationary alternating renewal inputs for the prescribed affine law, with exponential tails and positive finite mean. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Renewal

def Source (t : ℝ) (X : StationaryLaw) :=
  ∃ p : RunLaw, ∃ μ : ℝ, Matches (affine center) t p ∧ Exponential p ∧ Residual X p μ

theorem source_zero : Source 0 fair := by
  refine ⟨fairRun,2,by simpa using affine_zero center,?_,fair_residual⟩
  refine ⟨1,1/2,one_pos,by norm_num,by norm_num,fun k => ?_⟩
  rw [fair_tail,one_mul]

theorem source_exists :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t < δ → ∃ X, Source t X := by
  obtain ⟨τ,hτ,h⟩ := affine_envelope center
  refine ⟨min τ (exp (center-1))⁻¹,lt_min hτ (by positivity),?_⟩
  intro t ht hu
  have hk : ‖(t:ℂ)‖ < τ := by simpa [abs_of_nonneg ht] using (lt_min_iff.mp hu).1
  have hb : t * exp (center-1) < 1 := by
    apply (lt_div_iff₀ (exp_pos _)).mp
    rw [one_div]
    exact (lt_min_iff.mp hu).2
  let p : RunLaw := ⟨_,fun k => mul_nonneg (fairRun.nonneg k)
    (show 0 ≤ 1 + t * centered center k by
      linarith [mul_le_mul_of_nonneg_left (score_below k) ht]),perturb_total t⟩
  have hm : Matches (affine center) t p := by
    intro k
    change _ = ((fairRun.mass k * (1+t*centered center k) : ℝ):ℂ)
    simp [affine]
  have he (k) : p.tail k ≤ (3*ρ)*ρ^k := by
    have hh := h.suffix.bound _ hk k
    rwa [suffix_real hm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p.tail_unit k).1] at hh
  have hs := Summable.of_nonneg_of_le (fun k => (p.tail_unit k).1) he
    ((summable_geometric_of_lt_one rho_pos.le rho_lt).mul_left (3*ρ))
  have hp := lt_of_lt_of_le (by rw [p.tail_zero]; exact one_pos : 0 < p.tail 0)
    (hs.le_tsum 0 fun k _ => (p.tail_unit k).1)
  obtain ⟨X,hX⟩ := p.realize (p.mean_of_tail hs.hasSum) hp
  exact ⟨X,p,_,hm,⟨3*ρ,ρ,mul_pos (by norm_num) rho_pos,rho_pos.le,rho_lt,he⟩,hX⟩

open Lean in
run_cmd do
  for nm in #[``source_zero,``source_exists] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
end
