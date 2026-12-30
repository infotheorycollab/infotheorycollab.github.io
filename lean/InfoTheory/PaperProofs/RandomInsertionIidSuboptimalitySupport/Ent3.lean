import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Ent2

/-! # Chain rule, constants and disintegration. -/

noncomputable section
open scoped Classical
open Finset Real

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

variable {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}

/-- Chain rule for conditional entropy. -/
theorem cent_pair {α β γ : Type*} (F₁ : Ω → α) (F₂ : Ω → β) (G : Ω → γ) :
    cent μ (fun ω => (F₁ ω, F₂ ω)) G = cent μ F₁ G + cent μ F₂ (fun ω => (G ω, F₁ ω)) := by
  unfold cent
  have e1 : ent μ (fun ω => ((F₁ ω, F₂ ω), G ω)) = ent μ (fun ω => (F₂ ω, (G ω, F₁ ω))) :=
    ent_congr fun ω ω' => by simp only [Prod.mk.injEq]; tauto
  have e2 : ent μ (fun ω => (F₁ ω, G ω)) = ent μ (fun ω => (G ω, F₁ ω)) :=
    ent_congr fun ω ω' => by simp only [Prod.mk.injEq]; tauto
  rw [e1, e2]; ring

theorem cent_const {α β : Type*} (a : α) (G : Ω → β) : cent μ (fun _ => a) G = 0 := by
  unfold cent
  rw [ent_congr (F := fun ω => (a, G ω)) (G := G) fun ω ω' => by simp]
  ring

theorem cent_self {α : Type*} (F : Ω → α) : cent μ F F = 0 := by
  unfold cent
  rw [ent_congr (F := fun ω => (F ω, F ω)) (G := F) fun ω ω' => by simp]
  ring

theorem mass_id (μ : Ω → ℝ) (ω : Ω) : mass μ id ω = μ ω := by
  unfold mass; simp

theorem ent_const_of_sum (hμ : ∑ ω, μ ω = 1) {α : Type*} (a : α) : ent μ (fun _ => a) = 0 := by
  unfold ent mass; simp [← sum_mul, hμ]

section Disint
variable {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] {μ₁ : Ω₁ → ℝ} {μ₂ : Ω₂ → ℝ}

theorem mass_disint {β : Type*} (Ψ : Ω₁ × Ω₂ → β) (ω : Ω₁ × Ω₂) :
    mass (fun ω : Ω₁ × Ω₂ => μ₁ ω.1 * μ₂ ω.2) (fun ω => (ω.1, Ψ ω)) ω =
      μ₁ ω.1 * mass μ₂ (fun b => Ψ (ω.1, b)) ω.2 := by
  unfold mass
  rw [Fintype.sum_prod_type, mul_sum]
  rw [sum_eq_single ω.1]
  · refine sum_congr rfl fun b _ => ?_
    simp only [Prod.mk.injEq, true_and]
    split_ifs <;> simp
  · intro a _ ha
    exact sum_eq_zero fun b _ => by simp [ha]
  · simp

/-- Conditioning on the first coordinate of a product space. -/
theorem cent_disint (h₁ : ∀ a, 0 ≤ μ₁ a) (h₂ : ∀ b, 0 ≤ μ₂ b) {α β : Type*}
    (Φ : Ω₁ × Ω₂ → α) (Ψ : Ω₁ × Ω₂ → β) :
    cent (fun ω : Ω₁ × Ω₂ => μ₁ ω.1 * μ₂ ω.2) Φ (fun ω => (ω.1, Ψ ω)) =
      ∑ a, μ₁ a * cent μ₂ (fun b => Φ (a, b)) (fun b => Ψ (a, b)) := by
  have hμ : ∀ ω : Ω₁ × Ω₂, 0 ≤ μ₁ ω.1 * μ₂ ω.2 := fun ω => mul_nonneg (h₁ _) (h₂ _)
  rw [cent_eq_sum hμ]
  have e : ∀ ω : Ω₁ × Ω₂,
      mass (fun ω : Ω₁ × Ω₂ => μ₁ ω.1 * μ₂ ω.2) (fun ω => (Φ ω, (ω.1, Ψ ω))) ω =
      μ₁ ω.1 * mass μ₂ (fun b => (Φ (ω.1, b), Ψ (ω.1, b))) ω.2 := by
    intro ω
    rw [mass_congr (G := fun ω : Ω₁ × Ω₂ => (ω.1, (Φ ω, Ψ ω)))
      (fun ω ω' => by simp only [Prod.mk.injEq]; tauto)]
    exact mass_disint (fun ω => (Φ ω, Ψ ω)) ω
  simp_rw [e, mass_disint]
  rw [Fintype.sum_prod_type]
  dsimp only
  have rhs : ∀ a, μ₁ a * cent μ₂ (fun b => Φ (a, b)) (fun b => Ψ (a, b)) =
      -∑ b, μ₁ a * μ₂ b * Real.log (mass μ₂ (fun b => (Φ (a, b), Ψ (a, b))) b /
        mass μ₂ (fun b => Ψ (a, b)) b) := by
    intro a; rw [cent_eq_sum h₂, mul_neg, mul_sum]; simp_rw [mul_assoc]
  simp_rw [rhs]
  rw [sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rcases (h₁ a).lt_or_eq with hp | hz
  · rw [mul_div_mul_left _ _ hp.ne']
  · simp [← hz]

end Disint

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
