import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.Prop1
import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.Prop2
import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.Defs

/-!
# Theorem 1 (exact local classification at inner product `1/3`)
-/

open scoped RealInnerProductSpace
open Finset

namespace InfoTheory.PaperProofs.KissingCodeHalfInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sqrt3_mul : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

theorem sqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity

/-- Rescaling by `√3` turns a `[-1,-1/3] ∪ {1/3}`-code into a code satisfying (V-hyp). -/
theorem scale_isLocalCode [DecidableEq E] {U : Finset E} (hU : IsSphCode L13 U) :
    IsLocalCode (U.image (fun u => Real.sqrt 3 • u)) := by
  constructor
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    rw [real_inner_smul_left, real_inner_smul_right, hU.ip_self hu, ← mul_assoc, sqrt3_mul]
    norm_num
  · intro v hv w hw hvw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hw
    have hne : u ≠ u' := fun h => hvw (by rw [h])
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, sqrt3_mul]
    rcases hU.2 u hu u' hu' hne with h | h
    · left; obtain ⟨h1, h2⟩ := h; constructor <;> linarith
    · right; rw [Set.mem_singleton_iff.1 h]; norm_num

theorem card_scale [DecidableEq E] (U : Finset E) :
    (U.image (fun u => Real.sqrt 3 • u)).card = U.card :=
  Finset.card_image_of_injective _ (smul_right_injective E sqrt3_ne)

/-- **Theorem 1 (bound).** Every `[-1,-1/3] ∪ {1/3}`-spherical code in an `n`-dimensional real
inner product space has at most `max(56, 4(n-1))` points. -/
theorem local_bound [DecidableEq E] [FiniteDimensional ℝ E] {U : Finset E}
    (hU : IsSphCode L13 U) : U.card ≤ max 56 (4 * (Module.finrank ℝ E - 1)) := by
  have hV := scale_isLocalCode hU
  rw [← card_scale U]
  by_cases hQ : ∃ Q, IsPosClique (U.image (fun u => Real.sqrt 3 • u)) Q ∧ 10 ≤ Q.card
  · exact (large_clique_bound hV hQ).2.trans (le_max_right _ _)
  · have hh : CliqueLe (U.image (fun u => Real.sqrt 3 • u)) 9 := by
      intro Q hQc; by_contra h; exact hQ ⟨Q, hQc, by omega⟩
    exact (small_clique hV hh).trans (le_max_left _ _)

/-- **Theorem 1 (bound and equality for `n ≥ 16`).** -/
theorem local_eq [DecidableEq E] [FiniteDimensional ℝ E] (hn : 16 ≤ Module.finrank ℝ E)
    {U : Finset E} (hU : IsSphCode L13 U) :
    U.card ≤ 4 * (Module.finrank ℝ E - 1) ∧
      (U.card = 4 * (Module.finrank ℝ E - 1) ↔
        ∃ a Y, IsAxisData a Y ∧ Y.card = Module.finrank ℝ E - 1 ∧
          U = (localExt a Y).image (fun v => (Real.sqrt 3)⁻¹ • v)) := by
  have hV := scale_isLocalCode hU
  have hb := local_bound hU
  have hmax : max 56 (4 * (Module.finrank ℝ E - 1)) = 4 * (Module.finrank ℝ E - 1) :=
    max_eq_right (by omega)
  rw [hmax] at hb
  refine ⟨hb, ?_⟩
  have hUV : U = (U.image (fun u => Real.sqrt 3 • u)).image (fun v => (Real.sqrt 3)⁻¹ • v) := by
    rw [Finset.image_image]
    conv_lhs => rw [← Finset.image_id (s := U)]
    apply Finset.image_congr
    intro u _
    simp [smul_smul, inv_mul_cancel₀ sqrt3_ne]
  constructor
  · intro hc
    have hQ : ∃ Q, IsPosClique (U.image (fun u => Real.sqrt 3 • u)) Q ∧ 10 ≤ Q.card := by
      by_contra hQ
      have hh : CliqueLe (U.image (fun u => Real.sqrt 3 • u)) 9 := by
        intro Q hQc; by_contra h; exact hQ ⟨Q, hQc, by omega⟩
      have := small_clique hV hh
      rw [card_scale] at this
      omega
    have hcV : (U.image (fun u => Real.sqrt 3 • u)).card = 4 * (Module.finrank ℝ E - 1) := by
      rw [card_scale]; exact hc
    obtain ⟨a, Y, hY, hYc, hVeq⟩ := (large_clique_eq hV hQ).1 hcV
    refine ⟨a, Y, hY, hYc, ?_⟩
    rw [← hVeq]; exact hUV
  · rintro ⟨a, Y, hY, hYc, hUeq⟩
    have : (U.image (fun u => Real.sqrt 3 • u)) = localExt a Y := by
      rw [hUeq, Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := localExt a Y)]
      apply Finset.image_congr
      intro v _
      simp [smul_smul, mul_inv_cancel₀ sqrt3_ne]
    rw [← card_scale U, this, card_localExt hY, hYc]

end InfoTheory.PaperProofs.KissingCodeHalfInnerProduct
