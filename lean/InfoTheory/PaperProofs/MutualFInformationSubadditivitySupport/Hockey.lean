import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Character

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


def hockey (γ x : ℝ) := max (x-γ) 0 - max (1-γ) 0

theorem hockey_gen (γ : ℝ) : Generator (hockey γ) := by
  refine ⟨⟨convex_Ioi _,?_⟩,by simp [hockey]⟩
  intro x _ y _ a b ha hb hu
  simp only [smul_eq_mul,hockey]
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left (x-γ) 0) ha
  have h₂ := mul_le_mul_of_nonneg_left (le_max_left (y-γ) 0) hb
  have h₃ := mul_nonneg ha (le_max_right (x-γ) 0)
  have h₄ := mul_nonneg hb (le_max_right (y-γ) 0)
  have he := congrArg (fun t => t * max (1-γ) 0) hu
  have he' := congrArg (fun t => t * γ) hu
  rw [sub_le_iff_le_add,max_le_iff]
  constructor <;> linarith

theorem hockey_failure {γ : ℝ} (hγ : 0 < γ) : ¬Subadd (hockey γ) := by
  apply nonsmooth (hockey_gen γ) hγ
  intro hd
  obtain ⟨l,r⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt
  have hl : Tendsto (slope (hockey γ) γ) (𝓝[<] γ) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [slope_def_field,hockey,max_eq_right (sub_nonpos.mpr (le_of_lt (show x < γ from hx)))]
  have hr : Tendsto (slope (hockey γ) γ) (𝓝[>] γ) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have he : 0 < x-γ := sub_pos.mpr hx
    simp [slope_def_field,hockey,max_eq_left he.le,he.ne']
  exact zero_ne_one ((tendsto_nhds_unique hl l).trans (tendsto_nhds_unique r hr))

open Lean in
run_cmd do
  for n in #[``hockey, ``hockey_gen, ``hockey_failure] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
