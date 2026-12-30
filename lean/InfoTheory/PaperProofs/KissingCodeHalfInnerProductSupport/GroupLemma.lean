import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.SmallClique

/-!
# Proposition 1, negative-triangle case: a group of size `≥ 10`

If some negative edge `{b, c}` of `V` and sign `σ = ±1` have at least `10` points `v` with
`σ⟪v,b⟫ ≥ 1` and `σ⟪v,c⟫ ≥ 1`, and the maximum positive clique size is at most `9`, then
`|V| ≤ 56` (the Bessel argument of the paper: `|C₊| ≤ 12`, `|M| ≤ 32`, `|C₋| ≤ 12`).
-/

open scoped RealInnerProductSpace
open Finset

namespace InfoTheory.PaperProofs.KissingCodeHalfInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem group_lemma [DecidableEq E] {V : Finset E} (hV : IsLocalCode V) (hh : CliqueLe V 9)
    {b c : E} (hb : b ∈ V) (hc : c ∈ V) (hneg : ⟪b, c⟫ ≤ -1)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {W₀ : Finset E} (hWV₀ : W₀ ⊆ V) (hW₀ : 10 ≤ W₀.card)
    (hWb₀ : ∀ v ∈ W₀, 1 ≤ σ * ⟪v, b⟫) (hWc₀ : ∀ v ∈ W₀, 1 ≤ σ * ⟪v, c⟫) : V.card ≤ 56 := by
  obtain ⟨W, hWW₀, hW⟩ := Finset.exists_subset_card_eq hW₀
  have hWV : W ⊆ V := hWW₀.trans hWV₀
  have hWb : ∀ v ∈ W, 1 ≤ σ * ⟪v, b⟫ := fun v hv => hWb₀ v (hWW₀ hv)
  have hWc : ∀ v ∈ W, 1 ≤ σ * ⟪v, c⟫ := fun v hv => hWc₀ v (hWW₀ hv)
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hb3 := hV.norm3 hb
  have hc3 := hV.norm3 hc
  -- a negative pair inside `W` (since `|W| = 10 > 9 ≥ h`)
  obtain ⟨v₀, hv₀, w₀, hw₀, hvw, hvwneg⟩ :
      ∃ v₀ ∈ W, ∃ w₀ ∈ W, v₀ ≠ w₀ ∧ ⟪v₀, w₀⟫ ≤ -1 := by
    by_contra hcon
    push_neg at hcon
    have : W.card ≤ 9 := hh W ⟨hWV, fun v hv w hw hne => by
      rcases hV.cases (hWV hv) (hWV hw) hne with h | h
      · exact absurd h (not_le.2 (hcon v hv w hw hne))
      · exact h⟩
    omega
  -- `⟪b, c⟫ = -1`
  have hbc1 : ⟪b, c⟫ = -1 := by
    have h0 : 0 ≤ ⟪v₀ + w₀ - σ • (b + c), v₀ + w₀ - σ • (b + c)⟫ := real_inner_self_nonneg
    have hexp : ⟪v₀ + w₀ - σ • (b + c), v₀ + w₀ - σ • (b + c)⟫ =
        ⟪v₀, v₀⟫ + ⟪w₀, w₀⟫ + 2 * ⟪v₀, w₀⟫ + σ * σ * (⟪b, b⟫ + ⟪c, c⟫ + 2 * ⟪b, c⟫)
          - 2 * (σ * ⟪v₀, b⟫ + σ * ⟪v₀, c⟫ + σ * ⟪w₀, b⟫ + σ * ⟪w₀, c⟫) := by
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm v₀ w₀, real_inner_comm b c,
        real_inner_comm v₀ b, real_inner_comm v₀ c, real_inner_comm w₀ b, real_inner_comm w₀ c]
      ring
    rw [hexp, hσ2, hV.norm3 (hWV hv₀), hV.norm3 (hWV hw₀), hb3, hc3] at h0
    linarith [hWb v₀ hv₀, hWc v₀ hv₀, hWb w₀ hw₀, hWc w₀ hw₀]
  -- the cap direction `a = σ(b+c)/2`
  set a : E := (σ / 2) • (b + c) with ha_def
  have hva : ∀ v, ⟪v, a⟫ = σ / 2 * (⟪v, b⟫ + ⟪v, c⟫) := by
    intro v; rw [ha_def, real_inner_smul_right, inner_add_right]
  have ha : ⟪a, a⟫ = 1 := by
    rw [hva, ha_def, real_inner_smul_left, real_inner_smul_left, inner_add_left,
      inner_add_left, hb3, hc3, real_inner_comm b c, hbc1]
    linear_combination hσ2
  have hcapW : ∀ v ∈ W, 1 ≤ ⟪v, a⟫ := by
    intro v hv; rw [hva]; linarith [hWb v hv, hWc v hv]
  have hWone := cap_ip_eq_one hV hWV ha hcapW hv₀ hw₀ hvw hvwneg
  have hWbc : ∀ v ∈ W, σ * ⟪v, b⟫ = 1 ∧ σ * ⟪v, c⟫ = 1 := by
    intro v hv
    have h1 := hWone v hv; rw [hva] at h1
    have h2 := hWb v hv; have h3 := hWc v hv
    constructor <;> linarith
  obtain ⟨K, hKW, hKf, hWK, hcard, hK1, hK2⟩ := cap_axes hV hWV ha hWone
  set D := K.filter (fun k => (2 : ℝ) • a - k ∈ W) with hD
  set Q := K.filter (fun k => ¬ ((2 : ℝ) • a - k ∈ W)) with hQ
  have hDQ : D.card + Q.card = K.card := Finset.card_filter_add_card_filter_not _
  -- at least one doubled axis
  have hDne : 1 ≤ D.card := by
    obtain ⟨-, -, -, hsum⟩ := cap_neg_pair ha (hV.norm3 (hWV hv₀)) (hV.norm3 (hWV hw₀))
      (hcapW v₀ hv₀) (hcapW w₀ hw₀) hvwneg
    have hw₀' : (2 : ℝ) • a - v₀ = w₀ := by rw [← hsum]; abel
    have hv₀' : v₀ ∈ K ∪ D.image (fun k => (2 : ℝ) • a - k) := by rw [← hWK]; exact hv₀
    rcases Finset.mem_union.1 hv₀' with h | h
    · exact Finset.card_pos.2 ⟨v₀, Finset.mem_filter.2 ⟨h, by rw [hw₀']; exact hw₀⟩⟩
    · obtain ⟨k, hk, -⟩ := Finset.mem_image.1 h
      exact Finset.card_pos.2 ⟨k, hk⟩
  -- the extra axis `u₀ = b - c`
  have hu₀ : ⟪b - c, b - c⟫ = 8 := by
    rw [ip_sub_sub, hb3, hc3, real_inner_comm b c, hbc1]; norm_num
  have hu₀a : ⟪b - c, a⟫ = 0 := by
    rw [hva]; simp only [inner_sub_left]
    rw [hb3, hc3, real_inner_comm b c, hbc1]; ring
  have hu₀k : ∀ k ∈ K, ⟪b - c, k - a⟫ = 0 := by
    intro k hk
    obtain ⟨h1, h2⟩ := hWbc k (hKW hk)
    have hkbc : ⟪k, b⟫ = ⟪k, c⟫ := by
      have : σ * (σ * ⟪k, b⟫) = σ * (σ * ⟪k, c⟫) := by rw [h1, h2]
      rw [← mul_assoc, ← mul_assoc, hσ2, one_mul, one_mul] at this; exact this
    rw [inner_sub_right, hu₀a, sub_zero, inner_sub_left, real_inner_comm k b,
      real_inner_comm k c, hkbc, sub_self]
  have hba : ⟪b, a⟫ = σ := by rw [hva, hb3, hbc1]; ring
  have hca : ⟪c, a⟫ = σ := by rw [hva, hc3, real_inner_comm b c, hbc1]; ring
  -- partition of `V` along `a`
  set Cp := V.filter (fun v => 1 ≤ ⟪v, a⟫) with hCp
  set Cm := V.filter (fun v => 1 ≤ ⟪v, -a⟫) with hCm
  set M := V.filter (fun v => -1 < ⟪v, a⟫ ∧ ⟪v, a⟫ < 1) with hM
  have hcover : V ⊆ Cp ∪ Cm ∪ M := by
    intro v hv
    simp only [hCp, hCm, hM, Finset.mem_union, Finset.mem_filter, inner_neg_right]
    by_cases h1 : 1 ≤ ⟪v, a⟫
    · exact Or.inl (Or.inl ⟨hv, h1⟩)
    by_cases h2 : 1 ≤ -⟪v, a⟫
    · exact Or.inl (Or.inr ⟨hv, h2⟩)
    push_neg at h1 h2
    exact Or.inr ⟨hv, by linarith, h1⟩
  have hVcard : V.card ≤ Cp.card + Cm.card + M.card :=
    (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hna : ⟪-a, -a⟫ = 1 := by rw [inner_neg_left, inner_neg_right, neg_neg, ha]
  have hCp18 : Cp.card ≤ 18 := by
    have := cap_card_le_two_h hV (Finset.filter_subset _ _) ha
      (fun v hv => (Finset.mem_filter.1 hv).2) hh
    omega
  have hCm18 : Cm.card ≤ 18 := by
    have := cap_card_le_two_h hV (Finset.filter_subset _ _) hna
      (fun v hv => (Finset.mem_filter.1 hv).2) hh
    omega
  by_contra hcon
  push_neg at hcon
  have hMpos : 0 < M.card := by omega
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.1 hMpos
  -- analysis of a middle point
  have hanal : ∀ z ∈ M, 0 ≤ -⟪z, a⟫ ∧
      2 * (-⟪z, a⟫) ^ 2 + (1 + -⟪z, a⟫) ^ 2 + (D.card : ℝ) * (1 + -⟪z, a⟫) ^ 2 +
        (Q.card : ℝ) * (1 - -⟪z, a⟫) ^ 2 ≤ 6 ∧
      ∀ k ∈ D, ⟪z, k - a⟫ ^ 2 = (1 - ⟪z, a⟫) ^ 2 := by
    intro z hz
    obtain ⟨hzV, hz1, hz2⟩ := Finset.mem_filter.1 hz
    have hzW : ∀ w ∈ W, z ≠ w := fun w hw h => by
      have := hWone w hw; rw [← h] at this; linarith
    have hdoub : ∀ k ∈ D, ⟪z, a⟫ ≤ 0 ∧ ⟪z, k - a⟫ ^ 2 = (1 - ⟪z, a⟫) ^ 2 := by
      intro k hk
      obtain ⟨hkK, hk2⟩ := Finset.mem_filter.1 hk
      have hkW := hKW hkK
      have hx := hV.cases hzV (hWV hkW) (hzW k hkW)
      have hx' := hV.cases hzV (hWV hk2) (hzW _ hk2)
      have he : ⟪z, (2 : ℝ) • a - k⟫ = 2 * ⟪z, a⟫ - ⟪z, k⟫ := by
        rw [inner_sub_right, real_inner_smul_right]
      rw [he] at hx'
      have := doubled_axis_arith hx hx' hz1 hz2
      rw [inner_sub_right]; exact this
    obtain ⟨k₁, hk₁⟩ := Finset.card_pos.1 (by omega : 0 < D.card)
    have hy0 : ⟪z, a⟫ ≤ 0 := (hdoub k₁ hk₁).1
    have hsingle : ∀ k ∈ Q, (1 + ⟪z, a⟫) ^ 2 ≤ ⟪z, k - a⟫ ^ 2 := by
      intro k hk
      have hkW := hKW (Finset.mem_filter.1 hk).1
      rw [inner_sub_right]
      rcases hV.cases hzV (hWV hkW) (hzW k hkW) with h | h
      · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -(⟪z, k⟫ - ⟪z, a⟫) - (1 + ⟪z, a⟫))
          (by linarith : (0 : ℝ) ≤ -(⟪z, k⟫ - ⟪z, a⟫) + (1 + ⟪z, a⟫))]
      · rw [h]; nlinarith
    have hzb : z ≠ b := by
      intro h; rw [h, hba] at hz1 hz2; rcases hσ with rfl | rfl <;> linarith
    have hzc : z ≠ c := by
      intro h; rw [h, hca] at hz1 hz2; rcases hσ with rfl | rfl <;> linarith
    have hsum : ⟪z, b⟫ + ⟪z, c⟫ = 2 * σ * ⟪z, a⟫ := by
      rw [hva]; linear_combination (-(⟪z, b⟫ + ⟪z, c⟫)) * hσ2
    have hedge := edge_axis_arith hσ (hV.cases hzV hb hzb) (hV.cases hzV hc hzc) hsum hz1 hz2 hy0
    have hbes := bessel_axes_full ha hK1 hK2 hu₀ hu₀a hu₀k z
    rw [hV.norm3 hzV, inner_sub_right z b c, hedge] at hbes
    rw [← Finset.sum_filter_add_sum_filter_not K (fun k => (2 : ℝ) • a - k ∈ W)] at hbes
    have hSD : ∑ k ∈ D, ⟪z, k - a⟫ ^ 2 / 2 = D.card * ((1 - ⟪z, a⟫) ^ 2 / 2) := by
      rw [Finset.sum_congr rfl (fun k hk => by rw [(hdoub k hk).2]), Finset.sum_const,
        nsmul_eq_mul]
    have hSQ : Q.card * ((1 + ⟪z, a⟫) ^ 2 / 2) ≤ ∑ k ∈ Q, ⟪z, k - a⟫ ^ 2 / 2 := by
      have := Finset.sum_le_sum (fun k hk => div_le_div_of_nonneg_right (hsingle k hk)
        (by norm_num : (0 : ℝ) ≤ 2))
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    refine ⟨by linarith, ?_, fun k hk => (hdoub k hk).2⟩
    have e1 : (1 + -⟪z, a⟫) = 1 - ⟪z, a⟫ := by ring
    have e2 : (1 - -⟪z, a⟫) = 1 + ⟪z, a⟫ := by ring
    rw [e1, e2, neg_sq]
    rw [← hD, ← hQ] at hbes
    nlinarith
  have h2pq : 2 * D.card + Q.card = 10 := by omega
  obtain ⟨hp5, -⟩ := bessel_quadratic D.card Q.card _ h2pq hDne (hanal z₀ hz₀).1
    (hanal z₀ hz₀).2.1
  have hQ0 : Q.card = 0 := by omega
  have hK5 : K.card = 5 := by omega
  have hKD : ∀ k ∈ K, k ∈ D := by
    intro k hk
    by_contra hkD
    have : k ∈ Q := Finset.mem_filter.2 ⟨hk, fun h => hkD (Finset.mem_filter.2 ⟨hk, h⟩)⟩
    rw [Finset.card_eq_zero.1 hQ0] at this
    exact absurd this (Finset.notMem_empty k)
  have hMzero : ∀ z ∈ M, ⟪z, a⟫ = 0 ∧ ∀ k ∈ K, ⟪z, k - a⟫ = 1 ∨ ⟪z, k - a⟫ = -1 := by
    intro z hz
    obtain ⟨ht0, hineq, hD'⟩ := hanal z hz
    obtain ⟨-, ht⟩ := bessel_quadratic D.card Q.card _ h2pq hDne ht0 hineq
    have hza : ⟪z, a⟫ = 0 := by linarith
    refine ⟨hza, fun k hk => ?_⟩
    have := hD' k (hKD k hk)
    rw [hza] at this
    have h1 : (⟪z, k - a⟫ - 1) * (⟪z, k - a⟫ + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h1 with h | h
    · left; linarith
    · right; linarith
  -- `|M| ≤ 32`: sign patterns on the five doubled axes determine the point
  have hM32 : M.card ≤ 32 := by
    let f : E → (K → Bool) := fun z k => decide (0 < ⟪z, (k : E) - a⟫)
    have hinj : Set.InjOn f (M : Set E) := by
      intro z hz z' hz' hfz
      have hz := Finset.mem_coe.1 hz
      have hz' := Finset.mem_coe.1 hz'
      have heq : ∀ k ∈ K, ⟪z, k - a⟫ = ⟪z', k - a⟫ := by
        intro k hk
        have hk' := congrFun hfz ⟨k, hk⟩
        simp only [f, decide_eq_decide] at hk'
        rcases (hMzero z hz).2 k hk with h | h <;> rcases (hMzero z' hz').2 k hk with h' | h'
        · rw [h, h']
        · rw [h, h'] at hk'; norm_num at hk'
        · rw [h, h'] at hk'; norm_num at hk'
        · rw [h, h']
      have hbes := bessel_axes hK1 hK2 (z + z')
      have hterm : ∀ k ∈ K, ⟪z + z', k - a⟫ ^ 2 / 2 = 2 := by
        intro k hk
        rw [inner_add_left, ← heq k hk]
        rcases (hMzero z hz).2 k hk with h | h <;> rw [h] <;> norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hK5] at hbes
      have hexp : ⟪z + z', z + z'⟫ = ⟪z, z⟫ + 2 * ⟪z, z'⟫ + ⟪z', z'⟫ := by
        simp only [inner_add_left, inner_add_right, real_inner_comm z z']; ring
      have hzV := (Finset.mem_filter.1 hz).1
      have hzV' := (Finset.mem_filter.1 hz').1
      rw [hexp, hV.norm3 hzV, hV.norm3 hzV'] at hbes
      by_contra hne
      have := hV.le_one hzV hzV' hne
      push_cast at hbes
      linarith
    have := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hK5] at this
    simpa using this
  have hz₀a : ⟪z₀, a⟫ = 0 := (hMzero z₀ hz₀).1
  have hz₀V : z₀ ∈ V := (Finset.mem_filter.1 hz₀).1
  have hCp12 : Cp.card ≤ 12 := cap_le_twelve hV hh ha hz₀V hz₀a
  have hCm12 : Cm.card ≤ 12 := cap_le_twelve hV hh hna hz₀V (by rw [inner_neg_right, hz₀a]; simp)
  omega

end InfoTheory.PaperProofs.KissingCodeHalfInnerProduct
