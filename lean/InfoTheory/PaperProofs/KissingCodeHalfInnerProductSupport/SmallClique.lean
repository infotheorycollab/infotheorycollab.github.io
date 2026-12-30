import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.Cap

/-!
# Proposition 1 (small-clique bound)

If `V` satisfies (V-hyp) and its maximum positive clique size is at most `9`, then `|V| ≤ 56`.
The proof works in an arbitrary real inner product space.
-/

open scoped RealInnerProductSpace
open Finset

namespace InfoTheory.PaperProofs.KissingCodeHalfInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normalizing a cap direction `u` with `0 < ⟪u,u⟫ ≤ 4`. -/
theorem cap_normalize {u : E} (hu0 : 0 < ⟪u, u⟫) (hu4 : ⟪u, u⟫ ≤ 4) :
    ∃ a : E, ⟪a, a⟫ = 1 ∧ ∀ v : E, 2 ≤ ⟪v, u⟫ → 1 ≤ ⟪v, a⟫ := by
  have hpos := Real.sqrt_pos.2 hu0
  have hsq := Real.mul_self_sqrt hu0.le
  refine ⟨(Real.sqrt ⟪u, u⟫)⁻¹ • u, ?_, ?_⟩
  · rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← mul_inv, hsq,
      inv_mul_cancel₀ hu0.ne']
  · intro v hv
    rw [real_inner_smul_right]
    have hle : Real.sqrt ⟪u, u⟫ ≤ 2 := by
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← h4]; exact Real.sqrt_le_sqrt hu4
    rw [inv_mul_eq_div, le_div_iff₀ hpos]
    linarith

/-- Case of Proposition 1 with a negative edge but no negative triangle: `|V| ≤ 4h ≤ 36`. -/
theorem card_le_of_no_triangle [DecidableEq E] {V : Finset E} (hV : IsLocalCode V)
    (hh : CliqueLe V 9) {b c : E} (hb : b ∈ V) (hc : c ∈ V) (hbc : b ≠ c) (hneg : ⟪b, c⟫ ≤ -1)
    (hnt : ∀ u ∈ V, ∀ v ∈ V, ∀ w ∈ V, u ≠ v → u ≠ w → v ≠ w →
      ⟪u, v⟫ ≤ -1 → ⟪u, w⟫ ≤ -1 → ⟪v, w⟫ ≤ -1 → False) :
    V.card ≤ 36 := by
  set Nb := V.filter (fun v => v ≠ b ∧ ⟪v, b⟫ ≤ -1) with hNb
  set Nc := V.filter (fun v => v ≠ c ∧ ⟪v, c⟫ ≤ -1) with hNc
  set R := V.filter (fun v => ¬(v ≠ b ∧ ⟪v, b⟫ ≤ -1) ∧ ¬(v ≠ c ∧ ⟪v, c⟫ ≤ -1)) with hR
  have hcl : ∀ x ∈ V, IsPosClique V (V.filter (fun v => v ≠ x ∧ ⟪v, x⟫ ≤ -1)) := by
    intro x hx
    refine ⟨Finset.filter_subset _ _, fun v hv w hw hvw => ?_⟩
    simp only [Finset.mem_filter] at hv hw
    rcases hV.cases hv.1 hw.1 hvw with h | h
    · exfalso
      exact hnt x hx v hv.1 w hw.1 (Ne.symm hv.2.1) (Ne.symm hw.2.1) hvw
        (by rw [real_inner_comm]; exact hv.2.2) (by rw [real_inner_comm]; exact hw.2.2) h
    · exact h
  have hNbc : Nb.card ≤ 9 := hh _ (hcl b hb)
  have hNcc : Nc.card ≤ 9 := hh _ (hcl c hc)
  have hRc : R.card ≤ 18 := by
    rcases R.eq_empty_or_nonempty with h | ⟨v₁, hv₁⟩
    · rw [h]; simp
    have hRone : ∀ v ∈ R, ⟪v, b⟫ = 1 ∧ ⟪v, c⟫ = 1 := by
      intro v hv
      simp only [hR, Finset.mem_filter, not_and, not_le] at hv
      have hvb : v ≠ b := by
        intro h; subst h; have := hv.2.2 hbc; linarith
      have hvc : v ≠ c := by
        intro h; subst h; have := hv.2.1 (Ne.symm hbc); rw [real_inner_comm] at this; linarith
      have h1 := hv.2.1 hvb
      have h2 := hv.2.2 hvc
      refine ⟨?_, ?_⟩
      · rcases hV.cases hv.1 hb hvb with h | h
        · linarith
        · exact h
      · rcases hV.cases hv.1 hc hvc with h | h
        · linarith
        · exact h
    have hu : ∀ v ∈ R, ⟪v, b + c⟫ = 2 := by
      intro v hv; rw [inner_add_right, (hRone v hv).1, (hRone v hv).2]; norm_num
    have hu4 : ⟪b + c, b + c⟫ ≤ 4 := by
      have : ⟪b + c, b + c⟫ = ⟪b, b⟫ + 2 * ⟪b, c⟫ + ⟪c, c⟫ := by
        simp only [inner_add_left, inner_add_right, real_inner_comm b c]; ring
      rw [this, hV.norm3 hb, hV.norm3 hc]; linarith
    have hu0 : 0 < ⟪b + c, b + c⟫ := by
      apply real_inner_self_pos.2
      intro h; have := hu v₁ hv₁; rw [h, inner_zero_right] at this; norm_num at this
    obtain ⟨a, ha, hcap⟩ := cap_normalize hu0 hu4
    have := cap_card_le_two_h hV (Finset.filter_subset _ _) ha
      (fun v hv => hcap v (hu v hv).ge) hh
    omega
  have hcover : V ⊆ Nb ∪ Nc ∪ R := by
    intro v hv
    simp only [hNb, hNc, hR, Finset.mem_union, Finset.mem_filter]
    tauto
  have := (Finset.card_le_card hcover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega

/-- Arithmetic core of the Bessel step (the quadratics `Q_r` of the appendix): with `p ≥ 1`
doubled axes and `q` single axes, `2p + q = 10`, `0 ≤ t < 1`, the inequality
`2t² + (1+t)² + p(1+t)² + q(1-t)² ≤ 6` forces `p = 5` and `t = 0`. -/
theorem bessel_quadratic (p q : ℕ) (t : ℝ) (hpq : 2 * p + q = 10) (hp : 1 ≤ p) (ht0 : 0 ≤ t)
    (h : 2 * t ^ 2 + (1 + t) ^ 2 + p * (1 + t) ^ 2 + q * (1 - t) ^ 2 ≤ 6) :
    p = 5 ∧ t = 0 := by
  have hp5 : p ≤ 5 := by omega
  interval_cases p
  · have hq : q = 8 := by omega
    subst hq; push_cast at h; exfalso; nlinarith [sq_nonneg (t - 1 / 2)]
  · have hq : q = 6 := by omega
    subst hq; push_cast at h; exfalso; nlinarith [sq_nonneg (t - 3 / 11)]
  · have hq : q = 4 := by omega
    subst hq; push_cast at h; exfalso; nlinarith [sq_nonneg t]
  · have hq : q = 2 := by omega
    subst hq; push_cast at h; exfalso; nlinarith [sq_nonneg t]
  · have hq : q = 0 := by omega
    subst hq; push_cast at h
    exact ⟨rfl, le_antisymm (by nlinarith [sq_nonneg t]) ht0⟩

/-- Sign analysis on a doubled axis: if `x, 2y - x ∈ (-∞,-1] ∪ {1}` and `|y| < 1`, then
`y ≤ 0` and `(x - y)² = (1 - y)²`. -/
theorem doubled_axis_arith {x y : ℝ} (hx : x ≤ -1 ∨ x = 1) (hx' : 2 * y - x ≤ -1 ∨ 2 * y - x = 1)
    (hy1 : -1 < y) (hy2 : y < 1) : y ≤ 0 ∧ (x - y) ^ 2 = (1 - y) ^ 2 := by
  rcases hx with hx | hx <;> rcases hx' with hx' | hx'
  · exfalso; linarith
  · constructor
    · linarith
    · have : x = 2 * y - 1 := by linarith
      rw [this]; ring
  · subst hx; constructor
    · linarith
    · ring
  · exfalso; linarith

/-- Sign analysis on the edge `{b,c}`: if `x, w ∈ (-∞,-1] ∪ {1}`, `x + w = 2σy` with `σ = ±1`,
`|y| < 1` and `y ≤ 0`, then `(x - w)² = 4(1 - y)²`. -/
theorem edge_axis_arith {x w y σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hx : x ≤ -1 ∨ x = 1)
    (hw : w ≤ -1 ∨ w = 1) (hsum : x + w = 2 * σ * y) (hy1 : -1 < y) (hy2 : y < 1)
    (hy0 : y ≤ 0) : (x - w) ^ 2 = 4 * (1 - y) ^ 2 := by
  rcases hσ with rfl | rfl <;> rcases hx with hx | hx <;> rcases hw with hw | hw
  · exfalso; linarith
  · subst hw; have : x = 2 * y - 1 := by linarith
    rw [this]; ring
  · subst hx; have : w = 2 * y - 1 := by linarith
    rw [this]; ring
  · exfalso; linarith
  · exfalso; linarith
  · subst hw; have : y = 0 := by linarith
    subst this; have : x = -1 := by linarith
    rw [this]; ring
  · subst hx; have : y = 0 := by linarith
    subst this; have : w = -1 := by linarith
    rw [this]; ring
  · exfalso; linarith

/-- In a cap `⟪·,a⟫ ≥ 1` of a code with maximum positive clique size `≤ 9`, if some code point
`z₀` is orthogonal to `a`, then the cap has at most `12` points. -/
theorem cap_le_twelve [DecidableEq E] {V : Finset E} (hV : IsLocalCode V) (hh : CliqueLe V 9)
    {a : E} (ha : ⟪a, a⟫ = 1) {z₀ : E} (hz₀ : z₀ ∈ V) (hz₀a : ⟪z₀, a⟫ = 0) :
    (V.filter (fun v => 1 ≤ ⟪v, a⟫)).card ≤ 12 := by
  set S := V.filter (fun v => 1 ≤ ⟪v, a⟫) with hSdef
  have hSV : S ⊆ V := Finset.filter_subset _ _
  have hcap : ∀ v ∈ S, 1 ≤ ⟪v, a⟫ := fun v hv => (Finset.mem_filter.1 hv).2
  by_cases hpair : ∃ v₀ ∈ S, ∃ w₀ ∈ S, v₀ ≠ w₀ ∧ ⟪v₀, w₀⟫ ≤ -1
  · obtain ⟨v₀, hv₀, w₀, hw₀, hne, hneg⟩ := hpair
    have hone := cap_ip_eq_one hV hSV ha hcap hv₀ hw₀ hne hneg
    obtain ⟨K, hKS, -, -, hcard, hK1, hK2⟩ := cap_axes hV hSV ha hone
    have hb := bessel_axes hK1 hK2 z₀
    rw [hV.norm3 hz₀] at hb
    have hterm : ∀ k ∈ K, (1 : ℝ) / 2 ≤ ⟪z₀, k - a⟫ ^ 2 / 2 := by
      intro k hk
      have hkV := hSV (hKS hk)
      have hzk : z₀ ≠ k := by
        intro h; have := hone k (hKS hk); rw [← h, hz₀a] at this; norm_num at this
      rw [inner_sub_right, hz₀a, sub_zero]
      rcases hV.cases hz₀ hkV hzk with h | h
      · nlinarith
      · rw [h]; norm_num
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hK6 : (K.card : ℝ) ≤ 6 := by linarith
    have hK6' : K.card ≤ 6 := by exact_mod_cast hK6
    have := Finset.card_filter_le K (fun k => (2 : ℝ) • a - k ∈ S)
    omega
  · push_neg at hpair
    have : S.card ≤ 9 := by
      apply hh
      refine ⟨hSV, fun v hv w hw hvw => ?_⟩
      rcases hV.cases (hSV hv) (hSV hw) hvw with h | h
      · exact absurd h (not_le.2 (hpair v hv w hw hvw))
      · exact h
    omega

end InfoTheory.PaperProofs.KissingCodeHalfInnerProduct
