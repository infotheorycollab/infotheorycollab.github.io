import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TightRun

/-! Control exponential growth relative to the uniform reference by any positive exponent per bit. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

structure BenchmarkFamily (W : ℂ → List Bool → ℂ) (τ c : ℝ) : Prop where
  pos : 0 < τ
  diff : ∀ w, DifferentiableOn ℂ (fun z => W z w) (region τ)
  bound : ∀ z, ‖z‖ < τ → ∀ w, ‖W z w‖ ≤ 18*exp (c*w.length)/2^w.length
  zero : W 0 = cylinders fair
  channel : ∀ d : ℝ, ∀ hd : 0 ≤ d, ∀ hu : d < 1, ∀ X, Source d X →
    W d = cylinders (X.thinned hd hu)

theorem tight_family {c : ℝ} (hc : 0 < c) :
    ∃ τ W, BenchmarkFamily W τ c := by
  let α := min ρ (exp c/2)
  have hα : 1/2 < α := lt_min (by norm_num [ρ]) (by linarith [one_lt_exp_iff.mpr hc])
  have hu : α ≤ ρ := min_le_left _ _
  obtain ⟨a,ha,h⟩ := tight_run hα hu
  have hv : Envelope benchmarkRun a ρ :=
    ⟨rho_pos.le,h.coarse.diff,fun t ht k => (h.coarse.bound t ht k).trans
      (mul_le_mul_of_nonneg_right hu (pow_nonneg rho_pos.le _))⟩
  obtain ⟨τ,ht,he,hn⟩ := hv.radius ha benchmark_zero
  have hg : SharpEnvelope benchmarkRun τ α α :=
    ⟨h.coarse.restrict he,h.lower,h.upper,fun z hz => h.bound z (hz.trans_le he)⟩
  have hh (w) := sharp_stationary hg hn w
  unfold Extends at hh
  choose f hf hb hx using hh
  refine ⟨τ,fun z w => f w z,ht,hf,?_,?_,?_⟩
  · intro z hz w
    refine (hb w z hz).trans ?_
    have hs := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h.pos.le (min_le_right ρ (exp c/2)) w.length)
      (by norm_num : (0:ℝ) ≤ 18)
    rwa [div_pow,← exp_nat_mul,mul_comm (w.length:ℝ),← mul_div_assoc] at hs
  · exact funext fun w => hx w _ _ _ _ benchmark_zero fair_residual
  rintro d hd hu' X ⟨p,μ,hp,_,hr⟩
  obtain ⟨q,ν,hq⟩ := hr.output hd hu'
  have hm : Matches benchmarkRun d q := fun k => output_real hp hr hd hu' hq k
  exact funext fun w => hx w _ _ _ _ hm hq

open Lean in
run_cmd do
  for nm in #[``tight_family] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
