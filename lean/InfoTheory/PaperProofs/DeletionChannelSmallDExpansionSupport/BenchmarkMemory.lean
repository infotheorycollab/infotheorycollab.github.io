import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.FiniteIncrement

/-! For all small nonnegative deletion probabilities, one benchmark cylinder family and a common entropy error bound work at every memory length. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Filter
open scoped Topology

theorem env_coefficient {v : ℂ → ℕ → ℂ} {τ d : ℝ} {p : RunLaw}
    (h : Envelope v τ ρ) (hd : ‖(d:ℂ)‖ < τ) (hm : Matches v d p) (k : ℕ) :
    p.mass k ≤ 18*exp (-(k:ℝ)/4) ∧ p.tail k ≤ 18*exp (-(k:ℝ)/4) := by
  have ha := h.bound d hd k
  have hb := h.suffix.bound d hd k
  rw [hm k,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p.nonneg k)] at ha
  rw [suffix_real hm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p.tail_unit k).1] at hb
  exact ⟨ha.trans (mul_le_mul (by norm_num [ρ]) (rho_decay k) (by have := rho_pos; positivity)
    (by norm_num)),hb.trans (mul_le_mul (by norm_num [ρ]) (rho_decay k)
      (by have := rho_pos; positivity) (by norm_num))⟩

theorem benchmark_memory :
    ∃ τ W, Family W τ 18 ∧ W 0 = cylinders fair ∧
      ∀ᶠ d in 𝓝[≥] (0:ℝ), ∃ hd : 0 ≤ d, ∃ hu : d < 1,
        (∃ X, Source d X) ∧ ∀ X, Source d X →
          W d = cylinders (X.thinned hd hu) ∧
          ∀ n : ℕ, |(X.thinned hd hu).H (n+1+1) - (X.thinned hd hu).H (n+1) -
            (X.thinned hd hu).rate| ≤ 304*exp (-(n:ℝ)/8) := by
  obtain ⟨τ,W,hW,h0,hw⟩ := benchmark_family
  obtain ⟨u,hu,he⟩ := output_envelope
  obtain ⟨s,hs,hX⟩ := source_exists
  refine ⟨τ,W,hW,h0,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (lt_min (lt_min hW.rad hu) (lt_min hs one_pos)))] with d hd hh
  change 0 ≤ d at hd
  obtain ⟨⟨ht,hu'⟩,hs',h1⟩ := (show d < min τ u ∧ d < min s 1 from lt_min_iff.mp hh).imp
    lt_min_iff.mp lt_min_iff.mp
  have hz : ‖(d:ℂ)‖ = d := by simp [abs_of_nonneg hd]
  refine ⟨hd,h1,hX d hd hs',?_⟩
  intro X hx
  have hm := hw d hd h1 X hx
  obtain ⟨p,μ,hp,_,hr⟩ := hx
  obtain ⟨q,ν,hq⟩ := hr.output hd h1
  have hv : Matches benchmarkRun d q := fun k => output_real hp hr hd h1 hq k
  have hb := env_coefficient he (hz.trans_lt hu') hv
  exact ⟨hm,fun n => increment_error hq (fun k => (hb k).1) (hb n).2
    (cylinder_decay hW (hz.trans_lt ht) hm)⟩

open Lean in
run_cmd do
  for nm in #[``env_coefficient,``benchmark_memory] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
