import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.JointTheorem

/-! The fair channel excess rate has a holomorphic extension to the fixed disk. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Renewal Filter
open scoped Topology

theorem fair_information {d : ℝ} (hd : 0 ≤ d) (hu : d < 1) :
    ∃ I : ℝ, Tendsto (fun n => deletionChannelMI d n (fair.dist n) / n) atTop (𝓝 I) ∧
      I - (1-binaryEntropy d) = -d + fair.A d / log 2 := by
  obtain ⟨I,hI,he⟩ := (stationary_variational hd hu).1 fair
  have hz : fairRun.divergence = 0 := by
    simp [RunLaw.divergence,fairRun]
  have hh : Residual (fair.thinned hd hu) fairRun 2 := by
    rw [fair_thinned hd hu]
    exact fair_residual
  rw [output_rate hd hu hh,hz,mul_zero,sub_zero] at he
  refine ⟨I,hI,?_⟩
  have hl : 0 < log 2 := log_pos (by norm_num)
  apply mul_right_cancel₀ hl.ne'
  rw [add_mul,div_mul_cancel₀ _ hl.ne']
  linarith

theorem fair_analytic :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (region (1/10000)) ∧
      ∀ d : ℝ, 0 ≤ d → d < 1/10000 →
      ∃ I : ℝ, Tendsto (fun n => deletionChannelMI d n (fair.dist n) / n) atTop (𝓝 I) ∧
        F d = ((I - (1-binaryEntropy d):ℝ):ℂ) := by
  obtain ⟨τ,W,hW,_,hdiff,_,_,he⟩ := joint_embedding
  refine ⟨fun z => -z + extension W (0,z) / (log 2:ℝ),?_,?_⟩
  · have hf : DifferentiableOn ℂ (fun z : ℂ => extension W (0,z)) (region (1/10000)) :=
      hdiff.comp (by fun_prop : DifferentiableOn ℂ (fun z : ℂ => ((0:ℂ),z)) _)
        (fun z hz => ⟨by simpa using hW.rad,hz⟩)
    exact differentiableOn_id.neg.add (hf.div_const _)
  · intro d hd hu
    obtain ⟨I,hI,hf⟩ := fair_information hd (by linarith : d < 1)
    refine ⟨I,hI,?_⟩
    have ht := he 0 d (by simpa using hW.rad) hd hu fair source_zero
    simp only [Complex.ofReal_zero] at ht
    rw [hf]
    simp only [ht,Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_div]

open Lean in
run_cmd do
  for nm in #[``fair_information,``fair_analytic] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
end
