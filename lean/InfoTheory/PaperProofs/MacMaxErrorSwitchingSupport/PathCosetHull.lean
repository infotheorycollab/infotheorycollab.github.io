import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.SixLetterBoundary

/-! The attained sum-rate of the closed convex hull in Proposition 1(b). -/

open InfoTheory

namespace InfoTheory.PaperProofs.MacMaxErrorSwitching

/-- The single-letter rectangle union for a fixed coset scheme of the path channel. -/
noncomputable def p4CosetSchemeRegion (sc : SingleLetterCosetScheme) : Set (ℝ × ℝ) :=
  switchingRegion fun s : Fin 2 =>
    if s = 0 then Real.logb 2 (sc.K₀.index : ℝ) else Real.logb 2 (sc.K₁.index : ℝ)

/-- The closed convex hull of the single-letter coset-scheme regions. -/
noncomputable def p4CosetHull : Set (ℝ × ℝ) :=
  closure (convexHull ℝ (⋃ sc : SingleLetterCosetScheme, p4CosetSchemeRegion sc))

private def endpointMap (x : Multiplicative (ZMod 2)) : Fin 4 :=
  if x = 1 then 0 else 3

private def endpointScheme : SingleLetterCosetScheme where
  H := Multiplicative (ZMod 2)
  g := endpointMap
  K₀ := ⊥
  K₁ := ⊥
  α₀ := Fin 2
  α₁ := Fin 3
  ψ₀ := id
  ψ₁ := id
  hK₀ := by
    intro x y
    rw [QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one]
    change p4B (endpointMap x) = p4B (endpointMap y) ↔ x = y
    revert x y
    decide
  hK₁ := by
    intro x y
    rw [QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one]
    change p4C (endpointMap x) = p4C (endpointMap y) ↔ x = y
    revert x y
    decide

private theorem endpointScheme_mem : (1, 1) ∈ p4CosetSchemeRegion endpointScheme := by
  have hindex : (⊥ : Subgroup (Multiplicative (ZMod 2))).index = 2 := by
    rw [Subgroup.index_bot, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have h₀ : endpointScheme.K₀.index = 2 := hindex
  have h₁ : endpointScheme.K₁.index = 2 := hindex
  refine ⟨zero_le_one, zero_le_one, ProbDist.uniform, ?_, ?_⟩
  · unfold expectedRate
    simp only [h₀, h₁, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, ite_self, mul_one,
      ProbDist.sum_one, le_refl]
  · rw [Known.shannonEntropy_uniform, Fintype.card_fin, Nat.cast_ofNat, log2,
      div_self (Real.log_pos one_lt_two).ne']

/-- The sum-rate maximum of the closed convex hull is attained at `(1, 1)`. -/
theorem p4_cosetHull_sumRate_max :
    (1, 1) ∈ p4CosetHull ∧ ∀ p ∈ p4CosetHull, p.1 + p.2 ≤ 2 := by
  let B : Set (ℝ × ℝ) := {p | p.1 + p.2 ≤ 2}
  have hclosed : IsClosed B := isClosed_le (continuous_fst.add continuous_snd) continuous_const
  have hconvex : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    change x.1 + x.2 ≤ 2 at hx
    change y.1 + y.2 ≤ 2 at hy
    change (a * x.1 + b * y.1) + (a * x.2 + b * y.2) ≤ 2
    nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  have hunion : (⋃ sc : SingleLetterCosetScheme, p4CosetSchemeRegion sc) ⊆ B := by
    intro p hp
    obtain ⟨sc, hsc⟩ := Set.mem_iUnion.mp hp
    exact p4_single_letter_coset_sumRate_le_two sc p hsc
  refine ⟨subset_closure (subset_convexHull ℝ _ ?_), ?_⟩
  · exact Set.mem_iUnion.mpr ⟨endpointScheme, endpointScheme_mem⟩
  · exact closure_minimal (convexHull_min hunion hconvex) hclosed

run_cmd do
  for result in #[``p4_cosetHull_sumRate_max] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on non-standard axiom {ax}"

end InfoTheory.PaperProofs.MacMaxErrorSwitching
