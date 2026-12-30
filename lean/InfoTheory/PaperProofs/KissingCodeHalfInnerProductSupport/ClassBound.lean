import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.LargeClique

/-!
# Proposition 2, Step 3 and the bound `|V| ≤ 4(n-1)`
-/

open scoped RealInnerProductSpace
open Finset

namespace InfoTheory.PaperProofs.KissingCodeHalfInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem IsLocalCode.ne_of_neg {V : Finset E} (hV : IsLocalCode V) {v w : E} (hv : v ∈ V)
    (h : ⟪v, w⟫ ≤ -1) : v ≠ w := by
  intro e; rw [e] at h hv; rw [hV.norm3 hv] at h; norm_num at h

/-- Midpoint coincidence (Step 3): if a class contains two negative pairs that are not the
same pair, then the first pair has inner product `-1` and every point of the class has inner
product `1` with the common unit midpoint. -/
theorem class_axis {V S : Finset E} (hV : IsLocalCode V) (hS : S ⊆ V)
    (hmatch : ∀ v ∈ S, ∀ w ∈ S, ∀ z ∈ S, w ≠ z → ⟪v, w⟫ ≤ -1 → ⟪v, z⟫ ≤ -1 → False)
    {v₁ w₁ v₂ w₂ : E} (h1 : v₁ ∈ S) (h2 : w₁ ∈ S) (h3 : v₂ ∈ S) (h4 : w₂ ∈ S)
    (n1 : ⟪v₁, w₁⟫ ≤ -1) (n2 : ⟪v₂, w₂⟫ ≤ -1) (d1 : v₂ ≠ v₁) (d2 : v₂ ≠ w₁) :
    ∃ a : E, ⟪a, a⟫ = 1 ∧ ∀ z ∈ S, ⟪z, a⟫ = 1 := by
  have uniq : ∀ v ∈ S, ∀ w ∈ S, ∀ z ∈ S, ⟪v, w⟫ ≤ -1 → ⟪v, z⟫ ≤ -1 → w = z := by
    intro v hv w hw z hz hvw hvz
    by_contra hne; exact hmatch v hv w hw z hz hne hvw hvz
  have pos : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ ⟪x, y⟫ ≤ -1 → ⟪x, y⟫ = 1 := by
    intro x hx y hy hxy h
    rcases hV.cases (hS hx) (hS hy) hxy with h' | h'
    · exact absurd h' h
    · exact h'
  have n1' : ⟪w₁, v₁⟫ ≤ -1 := by rw [real_inner_comm]; exact n1
  have n2' : ⟪w₂, v₂⟫ ≤ -1 := by rw [real_inner_comm]; exact n2
  have e1 : w₂ ≠ v₁ := by
    intro h; rw [h] at n2'; exact d2 (uniq v₁ h1 v₂ h3 w₁ h2 n2' n1)
  have e2 : w₂ ≠ w₁ := by
    intro h; rw [h] at n2'; exact d1 (uniq w₁ h2 v₂ h3 v₁ h1 n2' n1')
  have p11 : ⟪v₁, v₂⟫ = 1 := pos v₁ h1 v₂ h3 (Ne.symm d1) (fun h => d2 (uniq v₁ h1 w₁ h2 v₂ h3 n1 h).symm)
  have p12 : ⟪v₁, w₂⟫ = 1 := pos v₁ h1 w₂ h4 (Ne.symm e1) (fun h => e2 (uniq v₁ h1 w₁ h2 w₂ h4 n1 h).symm)
  have p21 : ⟪w₁, v₂⟫ = 1 := pos w₁ h2 v₂ h3 (Ne.symm d2) (fun h => d1 (uniq w₁ h2 v₁ h1 v₂ h3 n1' h).symm)
  have p22 : ⟪w₁, w₂⟫ = 1 := pos w₁ h2 w₂ h4 (Ne.symm e2) (fun h => e1 (uniq w₁ h2 v₁ h1 w₂ h4 n1' h).symm)
  -- `‖(v₁+w₁) - (v₂+w₂)‖² ≥ 0` forces `⟪v₁,w₁⟫ = -1`
  have hn1 : ⟪v₁, w₁⟫ = -1 := by
    have h0 : 0 ≤ ⟪v₁ + w₁ - (v₂ + w₂), v₁ + w₁ - (v₂ + w₂)⟫ := real_inner_self_nonneg
    have : ⟪v₁ + w₁ - (v₂ + w₂), v₁ + w₁ - (v₂ + w₂)⟫ =
        ⟪v₁, v₁⟫ + ⟪w₁, w₁⟫ + 2 * ⟪v₁, w₁⟫ + ⟪v₂, v₂⟫ + ⟪w₂, w₂⟫ + 2 * ⟪v₂, w₂⟫
          - 2 * (⟪v₁, v₂⟫ + ⟪v₁, w₂⟫ + ⟪w₁, v₂⟫ + ⟪w₁, w₂⟫) := by
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        real_inner_comm v₁ w₁, real_inner_comm v₂ w₂, real_inner_comm v₁ v₂,
        real_inner_comm v₁ w₂, real_inner_comm w₁ v₂, real_inner_comm w₁ w₂]
      ring
    rw [this, hV.norm3 (hS h1), hV.norm3 (hS h2), hV.norm3 (hS h3), hV.norm3 (hS h4),
      p11, p12, p21, p22] at h0
    linarith
  refine ⟨(1 / 2 : ℝ) • (v₁ + w₁), ?_, ?_⟩
  · rw [real_inner_smul_left, real_inner_smul_right]
    simp only [inner_add_left, inner_add_right, real_inner_comm v₁ w₁]
    rw [hV.norm3 (hS h1), hV.norm3 (hS h2), hn1]; norm_num
  · intro z hz
    rw [real_inner_smul_right, inner_add_right]
    by_cases hz1 : z = v₁
    · rw [hz1, hV.norm3 (hS h1), hn1]; norm_num
    by_cases hz2 : z = w₁
    · rw [hz2, hV.norm3 (hS h2), real_inner_comm, hn1]; norm_num
    have a1 : ⟪z, v₁⟫ = 1 := pos z hz v₁ h1 hz1 (fun h => hz2
      (uniq v₁ h1 w₁ h2 z hz n1 (by rw [real_inner_comm]; exact h)).symm)
    have a2 : ⟪z, w₁⟫ = 1 := pos z hz w₁ h2 hz2 (fun h => hz1
      (uniq w₁ h2 v₁ h1 z hz n1' (by rw [real_inner_comm]; exact h)).symm)
    rw [a1, a2]; norm_num

/-- **Proposition 2, Step 3.** A subset `S` of a local code in which every point has at most one
negative neighbour has `|S| ≤ 2(n-1)` (for `n ≥ 4`); in the equality case `S` is a full
cap `{a ± y_j}` around a unit vector `a`. -/
theorem class_bound [DecidableEq E] [FiniteDimensional ℝ E] {V S : Finset E}
    (hV : IsLocalCode V) (hS : S ⊆ V)
    (hmatch : ∀ v ∈ S, ∀ w ∈ S, ∀ z ∈ S, w ≠ z → ⟪v, w⟫ ≤ -1 → ⟪v, z⟫ ≤ -1 → False)
    (hn : 4 ≤ Module.finrank ℝ E) :
    S.card ≤ 2 * (Module.finrank ℝ E - 1) ∧
      (S.card = 2 * (Module.finrank ℝ E - 1) →
        ∃ a : E, ⟪a, a⟫ = 1 ∧ ∃ K ⊆ S, K.card = Module.finrank ℝ E - 1 ∧
          (∀ z ∈ S, ⟪z, a⟫ = 1) ∧ (∀ k ∈ K, (2 : ℝ) • a - k ∈ S) ∧
          S = K ∪ K.image (fun k => (2 : ℝ) • a - k) ∧
          (∀ k ∈ K, ⟪k - a, k - a⟫ = 2 ∧ ⟪k - a, a⟫ = 0) ∧
          (∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → ⟪k - a, k' - a⟫ = 0)) := by
  by_cases hA : ∃ v₁ ∈ S, ∃ w₁ ∈ S, ∃ v₂ ∈ S, ∃ w₂ ∈ S,
      ⟪v₁, w₁⟫ ≤ -1 ∧ ⟪v₂, w₂⟫ ≤ -1 ∧ v₂ ≠ v₁ ∧ v₂ ≠ w₁
  · obtain ⟨v₁, h1, w₁, h2, v₂, h3, w₂, h4, n1, n2, d1, d2⟩ := hA
    obtain ⟨a, ha, hone⟩ := class_axis hV hS hmatch h1 h2 h3 h4 n1 n2 d1 d2
    obtain ⟨K, hKS, -, hSK, hcard, hK1, hK2⟩ := cap_axes hV hS ha hone
    have hKn := cap_transversal_card ha hK1 hK2
    have hD := Finset.card_filter_le K (fun k => (2 : ℝ) • a - k ∈ S)
    refine ⟨by omega, fun heq => ⟨a, ha, K, hKS, by omega, hone, ?_, ?_, hK1, hK2⟩⟩
    · have hDK : K.filter (fun k => (2 : ℝ) • a - k ∈ S) = K :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      intro k hk
      rw [← hDK] at hk
      exact (Finset.mem_filter.1 hk).2
    · have hDK : K.filter (fun k => (2 : ℝ) • a - k ∈ S) = K :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      rw [hDK] at hSK; exact hSK
  · -- at most one negative pair: `|S| ≤ n + 1 < 2(n-1)`
    have hle : S.card ≤ Module.finrank ℝ E + 1 := by
      by_cases hpair : ∃ v₁ ∈ S, ∃ w₁ ∈ S, ⟪v₁, w₁⟫ ≤ -1
      · obtain ⟨v₁, h1, w₁, h2, n1⟩ := hpair
        have hcl := card_le_finrank_equi (S.erase v₁) 3 1 (by norm_num) (by norm_num)
          (fun v hv => hV.norm3 (hS (Finset.mem_of_mem_erase hv))) (by
            intro x hx y hy hxy
            have hxS := Finset.mem_of_mem_erase hx
            have hyS := Finset.mem_of_mem_erase hy
            rcases hV.cases (hS hxS) (hS hyS) hxy with h | h
            · exfalso
              by_cases hxw : x = w₁
              · subst hxw
                exact hA ⟨v₁, h1, x, h2, y, hyS, x, hxS, n1,
                  (by rw [real_inner_comm]; exact h), Finset.ne_of_mem_erase hy, Ne.symm hxy⟩
              · exact hA ⟨v₁, h1, w₁, h2, x, hxS, y, hyS, n1, h, Finset.ne_of_mem_erase hx, hxw⟩
            · exact h)
        have := Finset.card_erase_add_one h1
        omega
      · push_neg at hpair
        exact (card_le_finrank_equi S 3 1 (by norm_num) (by norm_num)
          (fun v hv => hV.norm3 (hS hv)) (by
            intro x hx y hy hxy
            rcases hV.cases (hS hx) (hS hy) hxy with h | h
            · exact absurd h (not_le.2 (hpair x hx y hy))
            · exact h)).trans (Nat.le_succ _)
    refine ⟨by omega, fun heq => by omega⟩

/-- **Proposition 2 (bound).** If `V` satisfies (V-hyp) and contains a positive clique of size
at least `10`, then `n ≥ 10` and `|V| ≤ 4(n-1)`. -/
theorem large_clique_bound [DecidableEq E] [FiniteDimensional ℝ E] {V : Finset E}
    (hV : IsLocalCode V) (hQ : ∃ Q, IsPosClique V Q ∧ 10 ≤ Q.card) :
    10 ≤ Module.finrank ℝ E ∧ V.card ≤ 4 * (Module.finrank ℝ E - 1) := by
  obtain ⟨Q, ⟨hQV, hQ1⟩, hQc⟩ := hQ
  obtain ⟨B, hBQ, hBc⟩ := Finset.exists_subset_card_eq hQc
  have hBV : B ⊆ V := hBQ.trans hQV
  have hB1 : ∀ v ∈ B, ∀ w ∈ B, v ≠ w → ⟪v, w⟫ = 1 := fun v hv w hw h => hQ1 v (hBQ hv) w (hBQ hw) h
  have hn : 10 ≤ Module.finrank ℝ E := by
    have := card_le_finrank_equi B 3 1 (by norm_num) (by norm_num)
      (fun v hv => hV.norm3 (hBV hv)) hB1
    omega
  refine ⟨hn, ?_⟩
  have hcls : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → (cls V B σ).card ≤ 2 * (Module.finrank ℝ E - 1) := by
    intro σ hσ
    exact (class_bound hV (Finset.filter_subset _ _)
      (fun v hv w hw z hz hwz hvw hvz => no_two_neg hV hBV hB1 hBc hσ hv hw hz hwz hvw hvz)
      (by omega)).1
  have hcov : V ⊆ cls V B 1 ∪ cls V B (-1) := fun v hv =>
    Finset.mem_union.2 (mem_cls_or hV hBV hB1 hBc v hv)
  have := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have h1 := hcls 1 (Or.inl rfl)
  have h2 := hcls (-1) (Or.inr rfl)
  omega

end InfoTheory.PaperProofs.KissingCodeHalfInnerProduct
