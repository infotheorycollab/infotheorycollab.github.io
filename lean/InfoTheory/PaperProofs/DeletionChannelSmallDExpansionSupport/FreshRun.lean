import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GeometricFamily

/-! Holomorphic extensions of the cylinder probabilities following a forced change, built by removing one complete run at a time. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding

variable {n : ℕ}

open Renewal

def Matches (v : ℂ → ℕ → ℂ) (t : ℂ) (p : RunLaw) := ∀ k, v t k = (p.mass k:ℂ)

theorem split_word (a : Bool) (w : List Bool) :
    w = List.replicate w.length a ∨
      ∃ k : ℕ, ∃ z, w = List.replicate k a ++ ((!a)::z) := by
  induction w with
  | nil => exact Or.inl rfl
  | cons b w ih =>
    by_cases he : b = a
    · subst b
      rcases ih with h|⟨k,z,h⟩
      · left
        rw [List.length_cons,List.replicate_succ,← h]
      · exact Or.inr ⟨k+1,z,by rw [List.replicate_succ,List.cons_append,← h]⟩
    · have hh : b = !a := by cases a <;> cases b <;> simp_all
      exact Or.inr ⟨0,w,by rw [hh];rfl⟩

variable {v : ℂ → ℕ → ℂ} {τ : ℝ}

def Extends (v : ℂ → ℕ → ℂ) (τ : ℝ) (u : StationaryLaw → ℝ → ℝ) (B : ℝ) :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (region τ) ∧
    (∀ t, ‖t‖ < τ → ‖f t‖ ≤ B) ∧
    ∀ t : ℂ, ∀ p : RunLaw, ∀ X μ, Matches v t p → Residual X p μ → f t = (u X μ : ℂ)

theorem complete_extension (h : Envelope v τ ρ) (a : Bool) (w : List Bool) :
    Extends v τ (fun X μ => completeLaw X μ a w) (3*ρ^w.length) := by
  by_cases hc : w = List.replicate w.length a
  · refine ⟨fun t => suffix v t w.length,h.suffix.diff _,fun t ht =>
      (h.suffix.bound t ht _).trans ?_,?_⟩
    · exact mul_le_mul_of_nonneg_right (by linarith [rho_lt])
        (pow_nonneg rho_pos.le _)
    intro t p X μ hm hr; dsimp only
    rw [suffix_real hm]
    exact congrArg Complex.ofReal ((congrArg (completeLaw X μ a) hc).trans
      (complete_constant hr a _)).symm
  obtain ⟨k,z,hz⟩ := (split_word a w).resolve_left hc
  have hl : z.length < w.length := by rw [hz]; simp; omega
  obtain ⟨f,hf,hb,he⟩ := complete_extension h (!a) z
  refine ⟨fun t => v t k*f t,(h.diff _).mul hf,?_,?_⟩
  · intro t ht
    rw [norm_mul,hz,List.length_append,List.length_replicate,List.length_cons]
    refine (mul_le_mul (h.bound t ht k) (hb t ht) (norm_nonneg _) (by
      have := rho_pos; positivity)).trans_eq ?_
    rw [pow_add,pow_succ]
    ring
  · intro t p X μ hm hr; dsimp only
    rw [hm k,he t p X μ hm hr,hz,hr.regeneration,Complex.ofReal_mul]
termination_by w.length

open Lean in
run_cmd do
  for nm in #[``split_word,``complete_extension] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
end
