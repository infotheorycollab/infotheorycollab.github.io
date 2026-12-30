import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.GroupLemma

/-!
# Proposition 1 (small-clique bound)

`small_clique`: if `V` satisfies (V-hyp) and its maximum positive clique size is at most `9`,
then `|V| ≤ 56`.
-/

open scoped RealInnerProductSpace
open Finset

namespace InfoTheory.PaperProofs.KissingCodeHalfInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A sign bit of `⟪v,b⟫` for points of a local code determines a lower bound `σ⟪v,b⟫ ≥ 1`. -/
theorem sign_bound {V : Finset E} (hV : IsLocalCode V) {v b : E} (hv : v ∈ V) (hb : b ∈ V)
    {β : Bool} (hβ : decide (0 < ⟪v, b⟫) = β) : 1 ≤ (if β then (1 : ℝ) else -1) * ⟪v, b⟫ := by
  cases β <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
  · rw [decide_eq_false_iff_not, not_lt] at hβ
    have hvb : v ≠ b := by
      intro h; rw [h, hV.norm3 hb] at hβ; norm_num at hβ
    rcases hV.cases hv hb hvb with h | h
    · linarith
    · rw [h] at hβ; norm_num at hβ
  · rw [decide_eq_true_iff] at hβ
    by_cases hvb : v = b
    · rw [hvb, hV.norm3 hb]; norm_num
    rcases hV.cases hv hb hvb with h | h
    · linarith
    · rw [h]

/-- The group step from sign bits. -/
theorem group_from_signs [DecidableEq E] {V : Finset E} (hV : IsLocalCode V)
    (hh : CliqueLe V 9) {b c : E} (hb : b ∈ V) (hc : c ∈ V) (hneg : ⟪b, c⟫ ≤ -1) {β : Bool}
    {W : Finset E} (hWV : W ⊆ V) (hW : 10 ≤ W.card)
    (hsg : ∀ v ∈ W, decide (0 < ⟪v, b⟫) = β ∧ decide (0 < ⟪v, c⟫) = β) : V.card ≤ 56 := by
  refine group_lemma hV hh hb hc hneg (σ := if β then (1 : ℝ) else -1) ?_ hWV hW
    (fun v hv => sign_bound hV (hWV hv) hb (hsg v hv).1)
    (fun v hv => sign_bound hV (hWV hv) hc (hsg v hv).2)
  cases β <;> simp

/-- **Proposition 1.** -/
theorem small_clique [DecidableEq E] {V : Finset E} (hV : IsLocalCode V) (hh : CliqueLe V 9) :
    V.card ≤ 56 := by
  by_contra hcon
  push_neg at hcon
  by_cases hedge : ∃ b ∈ V, ∃ c ∈ V, b ≠ c ∧ ⟪b, c⟫ ≤ -1
  swap
  · push_neg at hedge
    have : V.card ≤ 9 := hh V ⟨Finset.Subset.refl _, fun v hv w hw hne => by
      rcases hV.cases hv hw hne with h | h
      · exact absurd h (not_le.2 (hedge v hv w hw hne))
      · exact h⟩
    omega
  obtain ⟨b, hb, c, hc, hbc, hneg⟩ := hedge
  by_cases htri : ∃ x₁ ∈ V, ∃ x₂ ∈ V, ∃ x₃ ∈ V, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
      ⟪x₁, x₂⟫ ≤ -1 ∧ ⟪x₁, x₃⟫ ≤ -1 ∧ ⟪x₂, x₃⟫ ≤ -1
  swap
  · have := card_le_of_no_triangle hV hh hb hc hbc hneg
      (fun u hu v hv w hw h1 h2 h3 h4 h5 h6 => htri ⟨u, hu, v, hv, w, hw, h1, h2, h3, h4, h5, h6⟩)
    omega
  obtain ⟨x₁, h₁, x₂, h₂, x₃, h₃, -, -, -, p12, p13, p23⟩ := htri
  let sg : E → Bool × Bool × Bool := fun v =>
    (decide (0 < ⟪v, x₁⟫), decide (0 < ⟪v, x₂⟫), decide (0 < ⟪v, x₃⟫))
  set s : E := x₁ + x₂ + x₃ with hs
  have hss : ⟪s, s⟫ ≤ 3 := by
    have : ⟪s, s⟫ = ⟪x₁, x₁⟫ + ⟪x₂, x₂⟫ + ⟪x₃, x₃⟫ + 2 * ⟪x₁, x₂⟫ + 2 * ⟪x₁, x₃⟫ +
        2 * ⟪x₂, x₃⟫ := by
      simp only [hs, inner_add_left, inner_add_right, real_inner_comm x₁ x₂,
        real_inner_comm x₁ x₃, real_inner_comm x₂ x₃]; ring
    rw [this, hV.norm3 h₁, hV.norm3 h₂, hV.norm3 h₃]; linarith
  -- the two constant sign patterns contain at most one point each
  have hTT : V.filter (fun v => sg v = (true, true, true)) ⊆ {s} := by
    intro v hv
    obtain ⟨hvV, hsv⟩ := Finset.mem_filter.1 hv
    simp only [sg, Prod.mk.injEq] at hsv
    have e1 := sign_bound hV hvV h₁ hsv.1
    have e2 := sign_bound hV hvV h₂ hsv.2.1
    have e3 := sign_bound hV hvV h₃ hsv.2.2
    simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at e1 e2 e3
    have hvs : ⟪v - s, v - s⟫ ≤ 0 := by
      rw [ip_sub_sub, hV.norm3 hvV, real_inner_comm v s]
      have : ⟪v, s⟫ = ⟪v, x₁⟫ + ⟪v, x₂⟫ + ⟪v, x₃⟫ := by
        simp only [hs, inner_add_right]
      linarith
    exact Finset.mem_singleton.2 (sub_eq_zero.1 (eq_zero_of_ip_self_le hvs))
  have hFF : V.filter (fun v => sg v = (false, false, false)) ⊆ {-s} := by
    intro v hv
    obtain ⟨hvV, hsv⟩ := Finset.mem_filter.1 hv
    simp only [sg, Prod.mk.injEq] at hsv
    have e1 := sign_bound hV hvV h₁ hsv.1
    have e2 := sign_bound hV hvV h₂ hsv.2.1
    have e3 := sign_bound hV hvV h₃ hsv.2.2
    simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at e1 e2 e3
    have hvs : ⟪v - -s, v - -s⟫ ≤ 0 := by
      rw [ip_sub_sub, hV.norm3 hvV, real_inner_comm v (-s)]
      simp only [inner_neg_left, inner_neg_right, neg_neg]
      have : ⟪v, s⟫ = ⟪v, x₁⟫ + ⟪v, x₂⟫ + ⟪v, x₃⟫ := by
        simp only [hs, inner_add_right]
      linarith
    exact Finset.mem_singleton.2 (sub_eq_zero.1 (eq_zero_of_ip_self_le hvs))
  set V' := V.filter (fun v => sg v ≠ (true, true, true) ∧ sg v ≠ (false, false, false)) with hV'
  have hcov : V ⊆ V' ∪ V.filter (fun v => sg v = (true, true, true)) ∪
      V.filter (fun v => sg v = (false, false, false)) := by
    intro v hv
    simp only [hV', Finset.mem_union, Finset.mem_filter]
    tauto
  have hV'card : 55 ≤ V'.card := by
    have h1 := (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have h2 := Finset.card_le_card hTT
    have h3 := Finset.card_le_card hFF
    simp only [Finset.card_singleton] at h2 h3
    omega
  set T := (Finset.univ : Finset (Bool × Bool × Bool)).filter
    (fun y => y ≠ (true, true, true) ∧ y ≠ (false, false, false)) with hT
  have hTcard : T.card = 6 := by rw [hT]; decide
  obtain ⟨y, -, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := V') (t := T)
    (f := sg) (n := 9) (fun v hv => by
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.1 hv).2) (by rw [hTcard]; omega)
  set W := V'.filter (fun v => sg v = y) with hW
  have hWV : W ⊆ V := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hW10 : 10 ≤ W.card := hy
  obtain ⟨q1, q2, q3⟩ := y
  have hcomp : ∀ v ∈ W, decide (0 < ⟪v, x₁⟫) = q1 ∧ decide (0 < ⟪v, x₂⟫) = q2 ∧
      decide (0 < ⟪v, x₃⟫) = q3 := by
    intro v hv
    have := (Finset.mem_filter.1 hv).2
    simp only [sg, Prod.mk.injEq] at this
    exact this
  by_cases e12 : q1 = q2
  · exact absurd (group_from_signs hV hh h₁ h₂ p12 hWV hW10 (β := q1)
      (fun v hv => ⟨(hcomp v hv).1, (hcomp v hv).2.1.trans e12.symm⟩)) (by omega)
  by_cases e13 : q1 = q3
  · exact absurd (group_from_signs hV hh h₁ h₃ p13 hWV hW10 (β := q1)
      (fun v hv => ⟨(hcomp v hv).1, (hcomp v hv).2.2.trans e13.symm⟩)) (by omega)
  have e23 : q2 = q3 := by cases q1 <;> cases q2 <;> cases q3 <;> simp_all
  exact absurd (group_from_signs hV hh h₂ h₃ p23 hWV hW10 (β := q2)
    (fun v hv => ⟨(hcomp v hv).2.1, (hcomp v hv).2.2.trans e23.symm⟩)) (by omega)

end InfoTheory.PaperProofs.KissingCodeHalfInnerProduct
