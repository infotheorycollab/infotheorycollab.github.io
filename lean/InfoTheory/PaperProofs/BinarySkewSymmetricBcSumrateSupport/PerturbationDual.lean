import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.NLetterWeighted

/-! # The independent-law lower bound for the tilted BSSC stability theorem -/

open scoped BigOperators Pointwise

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge

private def groupDualInputs {U₁ V₁ X₁ U₂ V₂ X₂ : Type*}
    (p : (U₁ × V₁ × X₁) × (U₂ × V₂ × X₂)) :
    (U₁ × U₂) × (V₁ × V₂) × (X₁ × X₂) :=
  ((p.1.1, p.2.1), (p.1.2.1, p.2.2.1), (p.1.2.2, p.2.2.2))

/-- The tilted dual objective adds on independent input and auxiliary laws. -/
theorem dualFuncG_bcProd_additive {U₁ V₁ X₁ Y₁ Z₁ U₂ V₂ X₂ Y₂ Z₂ : Type*}
    [Fintype U₁] [Fintype V₁] [Fintype X₁] [Fintype Y₁] [Fintype Z₁]
    [Fintype U₂] [Fintype V₂] [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    (T₁ : BroadcastChannel X₁ Y₁ Z₁) (T₂ : BroadcastChannel X₂ Y₂ Z₂) (α : ℝ)
    (b₁ : X₁ → ℝ) (b₂ : X₂ → ℝ)
    (P₁ : ProbDist (U₁ × V₁ × X₁)) (P₂ : ProbDist (U₂ × V₂ × X₂)) :
    dualFuncG (bcProd T₁ T₂) α (fun x => b₁ x.1 + b₂ x.2) ((P₁.prod P₂).map groupDualInputs) =
      dualFuncG T₁ α b₁ P₁ + dualFuncG T₂ α b₂ P₂ := by
  let R := (P₁.prod P₂).map groupDualInputs
  have hUntilted : dualFuncG (bcProd T₁ T₂) α (fun _ => 0) R =
      dualFuncG T₁ α (fun _ => 0) P₁ + dualFuncG T₂ α (fun _ => 0) P₂ :=
    dualFuncG_bcProd_zero_additive T₁ T₂ α P₁ P₂
  have hTilt : (∑ t, R.pmf t * (b₁ t.2.2.1 + b₂ t.2.2.2)) =
      (∑ t, P₁.pmf t * b₁ t.2.2) + ∑ t, P₂.pmf t * b₂ t.2.2 := by
    rw [show R = (P₁.prod P₂).map groupDualInputs from rfl, ← sum_pmf_mul_comp]
    rw [Fintype.sum_prod_type]
    simp only [groupDualInputs, ProbDist.prod]
    calc
      _ = ∑ t₁, ∑ t₂, ((P₁.pmf t₁ * b₁ t₁.2.2) * P₂.pmf t₂ +
          P₁.pmf t₁ * (P₂.pmf t₂ * b₂ t₂.2.2)) := by
        apply Finset.sum_congr rfl
        intro t₁ _
        apply Finset.sum_congr rfl
        intro t₂ _
        ring
      _ = _ := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, P₂.sum_one, mul_one]
        rw [← Finset.sum_mul, P₁.sum_one, one_mul]
  change dualFuncG (bcProd T₁ T₂) α (fun x => b₁ x.1 + b₂ x.2) R = _
  rw [dualFuncG_add_tilt, dualFuncG_add_tilt T₁, dualFuncG_add_tilt T₂, hUntilted, hTilt]
  ring

/-- Independent laws give the lower inequality in the tilted dual product comparison. -/
theorem dualFuncB_bcProd_superadd {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂] [Fintype Z₁] [Fintype Z₂]
    [Nonempty X₁] [Nonempty X₂] [Nonempty Y₁] [Nonempty Y₂] [Nonempty Z₁] [Nonempty Z₂]
    (T₁ : BroadcastChannel X₁ Y₁ Z₁) (T₂ : BroadcastChannel X₂ Y₂ Z₂)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (b₁ : X₁ → ℝ) (b₂ : X₂ → ℝ) :
    dualFuncB T₁ α b₁ + dualFuncB T₂ α b₂ ≤
      dualFuncB (bcProd T₁ T₂) α (fun x => b₁ x.1 + b₂ x.2) := by
  let S₁ := {v : ℝ | ∃ (kU kV : ℕ) (P : ProbDist (Fin kU × Fin kV × X₁)),
    v = dualFuncG T₁ α b₁ P}
  let S₂ := {v : ℝ | ∃ (kU kV : ℕ) (P : ProbDist (Fin kU × Fin kV × X₂)),
    v = dualFuncG T₂ α b₂ P}
  have h₁ : S₁.Nonempty := ⟨_, 1, 1, ProbDist.uniform, rfl⟩
  have h₂ : S₂.Nonempty := ⟨_, 1, 1, ProbDist.uniform, rfl⟩
  change sSup S₁ + sSup S₂ ≤ _
  rw [← csSup_add h₁ (dualFuncB_bddAbove T₁ hα₀ hα₁ b₁) h₂
    (dualFuncB_bddAbove T₂ hα₀ hα₁ b₂)]
  have hsum : (S₁ + S₂).Nonempty := by
    obtain ⟨a, ha⟩ := h₁
    obtain ⟨b, hb⟩ := h₂
    exact ⟨a + b, a, ha, b, hb, rfl⟩
  refine csSup_le hsum ?_
  rintro _ ⟨_, ⟨_, _, P₁, rfl⟩, _, ⟨_, _, P₂, rfl⟩, rfl⟩
  change dualFuncG T₁ α b₁ P₁ + dualFuncG T₂ α b₂ P₂ ≤ _
  rw [← dualFuncG_bcProd_additive T₁ T₂ α b₁ b₂ P₁ P₂]
  exact dualFuncG_le_dualFuncB (bcProd T₁ T₂) hα₀ hα₁ _ _

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  for declaration in
      [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncG_bcProd_additive,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncB_bcProd_superadd] do
    let axioms ← collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
