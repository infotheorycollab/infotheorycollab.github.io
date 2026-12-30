import Lean.Util.CollectAxioms
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CollapseConverse
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProfileBound

/-! The asynchronous ray capacity as an attained finite-dimensional objective. -/

open InfoTheory InfoTheory.Bridge Set

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-- The bottleneck of the two individual rates and the sum-rate constraint. -/
def asyncRayMinimum {A : Type*} [Min A] [Div A] [Add A]
    (f : SubsetId → A) (w₁ w₂ : A) : A :=
  min (f .s1 / w₁) (min (f .s2 / w₂) (f .s12 / (w₁ + w₂)))

/-- Largest nonnegative radius allowed by the product-law pentagon. -/
noncomputable def asyncRayObjective {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) (w₁ w₂ : ℝ) (p : ProbDist X₁) (q : ProbDist X₂) : ℝ :=
  asyncRayMinimum (fun S => macF_S W S p q) w₁ w₂

/-- A radius satisfies all three facet bounds exactly when it is below their minimum. -/
theorem le_asyncRayMinimum_iff {f : SubsetId → ℝ} {w₁ w₂ r : ℝ} (h₁ : 0 < w₁) (h₂ : 0 < w₂) :
    r ≤ asyncRayMinimum f w₁ w₂ ↔ ∀ S, r * weightSum S w₁ w₂ ≤ f S := by
  have h12 := add_pos h₁ h₂
  simp only [asyncRayMinimum, le_min_iff, le_div_iff₀ h₁, le_div_iff₀ h₂, le_div_iff₀ h12]
  constructor
  · rintro ⟨h₁', h₂', h₁₂'⟩ S
    cases S <;> assumption
  · intro h
    exact ⟨h .s1, h .s2, h .s12⟩

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-- Intersecting a product-law pentagon with a positive ray gives an interval. -/
theorem asyncRay_mem_macPentagon_iff (W : MACChannel X₁ X₂ Y)
    (p : ProbDist X₁) (q : ProbDist X₂) {w₁ w₂ r : ℝ}
    (h₁ : 0 < w₁) (h₂ : 0 < w₂) (hr : 0 ≤ r) :
    (w₁ * r, w₂ * r) ∈ macPentagon W p q ↔ r ≤ asyncRayObjective W w₁ w₂ p q := by
  rw [asyncRayObjective, le_asyncRayMinimum_iff h₁ h₂]
  change (0 ≤ w₁ * r ∧ 0 ≤ w₂ * r ∧ w₁ * r ≤ macF_S W .s1 p q ∧
    w₂ * r ≤ macF_S W .s2 p q ∧ w₁ * r + w₂ * r ≤ macF_S W .s12 p q) ↔ _
  constructor
  · rintro ⟨_, _, hf₁, hf₂, hf₁₂⟩ S
    cases S with
    | s1 => simpa only [weightSum, rateSum, mul_comm r] using hf₁
    | s2 => simpa only [weightSum, rateSum, mul_comm r] using hf₂
    | s12 =>
      change r * (w₁ + w₂) ≤ macF_S W .s12 p q
      nlinarith only [hf₁₂]
  · intro h
    refine ⟨mul_nonneg h₁.le hr, mul_nonneg h₂.le hr, ?_, ?_, ?_⟩
    · simpa only [weightSum, rateSum, mul_comm r] using h .s1
    · simpa only [weightSum, rateSum, mul_comm r] using h .s2
    · have hs := h .s12
      change r * (w₁ + w₂) ≤ macF_S W .s12 p q at hs
      nlinarith only [hs]

/-- Theorem 3(2): the asynchronous ray capacity is the attained maximum over the
    product-law simplex of the minimum of its three weighted facet bounds. -/
theorem cAsyncRay_isGreatest_objective [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) {w₁ w₂ : ℝ} (h₁ : 0 < w₁) (h₂ : 0 < w₂) :
    IsGreatest {r : ℝ | ∃ (p : ProbDist X₁) (q : ProbDist X₂),
      r = asyncRayObjective W w₁ w₂ p q} (cAsyncRay W w₁ w₂) := by
  let A := {r : ℝ | 0 ≤ r ∧ (w₁ * r, w₂ * r) ∈ cAsync W}
  have hnn (p : ProbDist X₁) (q : ProbDist X₂) : 0 ≤ asyncRayObjective W w₁ w₂ p q := by
    rw [asyncRayObjective, le_asyncRayMinimum_iff h₁ h₂]
    intro S
    rw [zero_mul]
    exact macF_S_nonneg W S p q
  have hmemObjective (p : ProbDist X₁) (q : ProbDist X₂) : asyncRayObjective W w₁ w₂ p q ∈ A := by
    refine ⟨hnn p q, ?_⟩
    simp only [cAsync, Set.mem_iUnion]
    exact ⟨p, q, (asyncRay_mem_macPentagon_iff W p q h₁ h₂ (hnn p q)).2 le_rfl⟩
  have hB : BddAbove A := by
    refine ⟨log2 (Fintype.card Y : ℝ) / w₁, ?_⟩
    rintro r ⟨_, hr⟩
    simp only [cAsync, Set.mem_iUnion] at hr
    obtain ⟨p, q, _, _, h, _, _⟩ := hr
    exact (le_div_iff₀ h₁).2 (by
      rw [mul_comm r w₁]
      exact h.trans (macF_S_le_log2_card W .s1 p q))
  have hcl : IsClosed A :=
    (isClosed_le continuous_const continuous_id).inter
      ((cAsync_isClosed W).preimage ((continuous_const.mul continuous_id).prodMk
        (continuous_const.mul continuous_id)))
  have hmax : cAsyncRay W w₁ w₂ ∈ A :=
    hcl.csSup_mem ⟨_, hmemObjective ProbDist.uniform ProbDist.uniform⟩ hB
  have hupper (p : ProbDist X₁) (q : ProbDist X₂) :
      asyncRayObjective W w₁ w₂ p q ≤ cAsyncRay W w₁ w₂ :=
    le_csSup hB (hmemObjective p q)
  have hray := hmax.2
  simp only [cAsync, Set.mem_iUnion] at hray
  obtain ⟨p, q, h⟩ := hray
  refine ⟨⟨p, q, le_antisymm ((asyncRay_mem_macPentagon_iff W p q h₁ h₂ hmax.1).1 h)
    (hupper p q)⟩, ?_⟩
  rintro _ ⟨p', q', rfl⟩
  exact hupper p' q'

/-- The objective maximum written as a supremum over all product input laws. -/
theorem cAsyncRay_eq_sup_objective [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) {w₁ w₂ : ℝ} (h₁ : 0 < w₁) (h₂ : 0 < w₂) :
    cAsyncRay W w₁ w₂ = sSup {r : ℝ | ∃ (p : ProbDist X₁) (q : ProbDist X₂),
      r = asyncRayObjective W w₁ w₂ p q} :=
  (cAsyncRay_isGreatest_objective W h₁ h₂).csSup_eq.symm

open Lean in
run_cmd do
  for decl in [``le_asyncRayMinimum_iff, ``asyncRay_mem_macPentagon_iff,
      ``cAsyncRay_isGreatest_objective, ``cAsyncRay_eq_sup_objective] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
