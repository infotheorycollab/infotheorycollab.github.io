import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.Local
import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.Shell

/-!
# Corollary 1 (contact-shell classification in `ℝ^d`)

The contact shell `N(x)` of a `[-1,0] ∪ {1/2}`-code is mapped by `y ↦ 2y - x` (which is
`√3 · π_{x,1/2}`) onto a code satisfying (V-hyp) inside `x^⊥`, a space of dimension `d - 1`.
-/

open scoped RealInnerProductSpace
open Finset Module

namespace InfoTheory.PaperProofs.KissingCodeHalfInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Theorem 1 in the scaled form (V-hyp) -/

theorem localV_bound [DecidableEq E] [FiniteDimensional ℝ E] {V : Finset E}
    (hV : IsLocalCode V) : V.card ≤ max 56 (4 * (finrank ℝ E - 1)) := by
  by_cases hQ : ∃ Q, IsPosClique V Q ∧ 10 ≤ Q.card
  · exact (large_clique_bound hV hQ).2.trans (le_max_right _ _)
  · have hh : CliqueLe V 9 := by
      intro Q hQc; by_contra h; exact hQ ⟨Q, hQc, by omega⟩
    exact (small_clique hV hh).trans (le_max_left _ _)

theorem localV_eq [DecidableEq E] [FiniteDimensional ℝ E] (hn : 16 ≤ finrank ℝ E)
    {V : Finset E} (hV : IsLocalCode V) :
    V.card ≤ 4 * (finrank ℝ E - 1) ∧
      (V.card = 4 * (finrank ℝ E - 1) ↔
        ∃ a Y, IsAxisData a Y ∧ Y.card = finrank ℝ E - 1 ∧ V = localExt a Y) := by
  have hb := localV_bound hV
  rw [max_eq_right (by omega)] at hb
  refine ⟨hb, ⟨fun hc => ?_, ?_⟩⟩
  · have hQ : ∃ Q, IsPosClique V Q ∧ 10 ≤ Q.card := by
      by_contra hQ
      have hh : CliqueLe V 9 := by
        intro Q hQc; by_contra h; exact hQ ⟨Q, hQc, by omega⟩
      have := small_clique hV hh
      omega
    exact (large_clique_eq hV hQ).1 hc
  · rintro ⟨a, Y, hY, hYc, rfl⟩; rw [card_localExt hY, hYc]

theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

theorem localExt_neg [DecidableEq E] {a v : E} {Y : Finset E} (hv : v ∈ localExt a Y) :
    -v ∈ localExt a Y := by
  obtain ⟨s, t, y, hy, rfl⟩ := mem_localExt.1 hv
  exact mem_localExt.2 ⟨!s, !t, y, hy, by rw [sgn_not, sgn_not, neg_smul, neg_smul, neg_add]⟩

/-! ### The projected contact shell -/

theorem proj_mem {x y : E} (hx1 : ⟪x, x⟫ = 1) (hy : ⟪x, y⟫ = 1 / 2) :
    (2 : ℝ) • y - x ∈ (ℝ ∙ x)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
    real_inner_smul_right, hy, hx1]
  norm_num

theorem proj_inner {x y z : E} (hx1 : ⟪x, x⟫ = 1) (hy : ⟪x, y⟫ = 1 / 2) (hz : ⟪x, z⟫ = 1 / 2) :
    ⟪(2 : ℝ) • y - x, (2 : ℝ) • z - x⟫ = 4 * ⟪y, z⟫ - 1 := by
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm x y, hy, hz, hx1]; ring

theorem proj_injective (x : E) : Function.Injective (fun y : E => (2 : ℝ) • y - x) :=
  fun _ _ h => smul_right_injective E two_ne_zero (sub_left_injective h)

theorem mem_shell [DecidableEq E] {s : ℝ} {C : Finset E} {x y : E} :
    y ∈ shell s C x ↔ y ∈ C ∧ ⟪x, y⟫ = s := Finset.mem_filter

/-- The projected shell `{2y - x : y ∈ N(x)}` is a code satisfying (V-hyp) in `x^⊥`. -/
theorem shell_local [DecidableEq E] {C : Finset E} (hC : IsSphCode (Lob (1 / 2)) C) {x : E}
    (hx : x ∈ C) :
    ∃ V : Finset (ℝ ∙ x)ᗮ, IsLocalCode V ∧ V.card = (shell (1 / 2) C x).card ∧
      (∀ v ∈ V, ∃ y ∈ shell (1 / 2) C x, (v : E) = (2 : ℝ) • y - x) ∧
      (∀ y ∈ shell (1 / 2) C x, ∃ v ∈ V, (v : E) = (2 : ℝ) • y - x) := by
  classical
  have hx1 := hC.ip_self hx
  set S := (shell (1 / 2) C x).image (fun y => (2 : ℝ) • y - x) with hS
  have hSW : ∀ u ∈ S, u ∈ (ℝ ∙ x)ᗮ := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hu
    exact proj_mem hx1 (mem_shell.1 hy).2
  refine ⟨S.subtype (· ∈ (ℝ ∙ x)ᗮ), ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro v hv
    rw [Finset.mem_subtype] at hv
    obtain ⟨y, hy, hyv⟩ := Finset.mem_image.1 hv
    rw [Submodule.coe_inner, ← hyv, proj_inner hx1 (mem_shell.1 hy).2 (mem_shell.1 hy).2,
      hC.ip_self (mem_shell.1 hy).1]
    norm_num
  · intro v hv w hw hvw
    rw [Finset.mem_subtype] at hv hw
    obtain ⟨y, hy, hyv⟩ := Finset.mem_image.1 hv
    obtain ⟨z, hz, hzw⟩ := Finset.mem_image.1 hw
    have hyz : y ≠ z := by
      intro h; apply hvw; apply Subtype.ext; rw [← hyv, ← hzw, h]
    have hcs := real_inner_mul_inner_self_le ((2 : ℝ) • y - x) ((2 : ℝ) • z - x)
    rw [proj_inner hx1 (mem_shell.1 hy).2 (mem_shell.1 hy).2,
      proj_inner hx1 (mem_shell.1 hz).2 (mem_shell.1 hz).2,
      hC.ip_self (mem_shell.1 hy).1, hC.ip_self (mem_shell.1 hz).1,
      proj_inner hx1 (mem_shell.1 hy).2 (mem_shell.1 hz).2] at hcs
    rw [Submodule.coe_inner, ← hyv, ← hzw, proj_inner hx1 (mem_shell.1 hy).2 (mem_shell.1 hz).2]
    rcases hC.2 y (mem_shell.1 hy).1 z (mem_shell.1 hz).1 hyz with ⟨h1, h2⟩ | h
    · left; constructor <;> nlinarith
    · right; rw [Set.mem_singleton_iff.1 h]; norm_num
  · rw [Finset.card_subtype, Finset.filter_true_of_mem hSW,
      Finset.card_image_of_injective _ (proj_injective x)]
  · intro v hv
    rw [Finset.mem_subtype] at hv
    obtain ⟨y, hy, hyv⟩ := Finset.mem_image.1 hv
    exact ⟨y, hy, hyv.symm⟩
  · intro y hy
    refine ⟨⟨(2 : ℝ) • y - x, hSW _ (Finset.mem_image_of_mem _ hy)⟩, ?_, rfl⟩
    rw [Finset.mem_subtype]; exact Finset.mem_image_of_mem _ hy

theorem finrank_orth_x [FiniteDimensional ℝ E] {x : E} (hx : x ≠ 0) :
    finrank ℝ (ℝ ∙ x)ᗮ = finrank ℝ E - 1 := by
  have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ x)
  rw [finrank_span_singleton hx] at h
  omega

theorem IsSphCode.ne_zero {L : Set ℝ} {C : Finset E} (hC : IsSphCode L C) {x : E} (hx : x ∈ C) :
    x ≠ 0 := by
  intro h; have := hC.1 x hx; rw [h, norm_zero] at this; norm_num at this

/-- **Corollary 1 (bound).** Every contact shell has `|N(x)| ≤ max(56, 4(d-2))`. -/
theorem shell_card_bound [DecidableEq E] [FiniteDimensional ℝ E] {C : Finset E}
    (hC : IsSphCode (Lob (1 / 2)) C) {x : E} (hx : x ∈ C) :
    (shell (1 / 2) C x).card ≤ max 56 (4 * (finrank ℝ E - 2)) := by
  classical
  obtain ⟨V, hV, hcard, -, -⟩ := shell_local hC hx
  have h := localV_bound hV
  rw [finrank_orth_x (hC.ne_zero hx), hcard] at h
  have e : finrank ℝ E - 1 - 1 = finrank ℝ E - 2 := by omega
  rwa [e] at h

/-- For `d ≥ 17`, the shell structure as a local extremal configuration in `x^⊥`. -/
theorem shell_full_local [DecidableEq E] [FiniteDimensional ℝ E] (hd : 17 ≤ finrank ℝ E)
    {C : Finset E} (hC : IsSphCode (Lob (1 / 2)) C) {x : E} (hx : x ∈ C) :
    (shell (1 / 2) C x).card ≤ 4 * (finrank ℝ E - 2) ∧
      ((shell (1 / 2) C x).card = 4 * (finrank ℝ E - 2) →
        ∃ (a : (ℝ ∙ x)ᗮ) (Y : Finset (ℝ ∙ x)ᗮ), IsAxisData a Y ∧ Y.card = finrank ℝ E - 2 ∧
          (∀ y ∈ shell (1 / 2) C x, (2 : ℝ) • y - x ∈ (localExt a Y).map (Function.Embedding.subtype _)) ∧
          (∀ v ∈ localExt a Y, ∃ y ∈ shell (1 / 2) C x, (v : E) = (2 : ℝ) • y - x)) := by
  classical
  obtain ⟨V, hV, hcard, hVin, hVout⟩ := shell_local hC hx
  have hW := finrank_orth_x (hC.ne_zero hx)
  have h := localV_eq (by omega) hV
  rw [hW, hcard] at h
  have e : finrank ℝ E - 1 - 1 = finrank ℝ E - 2 := by omega
  rw [e] at h
  refine ⟨h.1, fun hfull => ?_⟩
  obtain ⟨a, Y, hY, hYc, hVeq⟩ := h.2.1 hfull
  refine ⟨a, Y, hY, hYc, ?_, ?_⟩
  · intro y hy
    obtain ⟨v, hv, hvy⟩ := hVout y hy
    rw [Finset.mem_map]
    exact ⟨v, by rw [← hVeq]; exact hv, hvy⟩
  · intro v hv
    exact hVin v (by rw [hVeq]; exact hv)

/-- **Corollary 1 (closure).** For `d ≥ 17`, if `|N(x)| = 4(d-2)` then `y ∈ N(x)` implies
`x - y ∈ N(x)`. -/
theorem shell_closure [DecidableEq E] [FiniteDimensional ℝ E] (hd : 17 ≤ finrank ℝ E)
    {C : Finset E} (hC : IsSphCode (Lob (1 / 2)) C) {x : E} (hx : x ∈ C)
    (hfull : (shell (1 / 2) C x).card = 4 * (finrank ℝ E - 2)) {y : E}
    (hy : y ∈ shell (1 / 2) C x) : x - y ∈ shell (1 / 2) C x := by
  obtain ⟨-, hstr⟩ := shell_full_local hd hC hx
  obtain ⟨a, Y, -, -, hin, hout⟩ := hstr hfull
  have hv := hin y hy
  rw [Finset.mem_map] at hv
  obtain ⟨v, hv, hvy⟩ := hv
  obtain ⟨w, hw, hwv⟩ := hout (-v) (localExt_neg hv)
  simp only [Function.Embedding.coe_subtype] at hvy
  rw [Submodule.coe_neg, hvy] at hwv
  have : w = x - y := by
    have h2 : (2 : ℝ) • w = (2 : ℝ) • (x - y) := by
      calc (2 : ℝ) • w = ((2 : ℝ) • w - x) + x := (sub_add_cancel _ _).symm
        _ = -((2 : ℝ) • y - x) + x := by rw [hwv]
        _ = (2 : ℝ) • (x - y) := by module
    exact smul_right_injective E two_ne_zero h2
  rw [← this]; exact hw

end InfoTheory.PaperProofs.KissingCodeHalfInnerProduct
