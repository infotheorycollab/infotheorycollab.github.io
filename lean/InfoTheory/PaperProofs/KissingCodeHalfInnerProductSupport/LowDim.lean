import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.Lift

/-!
# Theorem 3(3) (explicit bounds for `d ≤ 16`) and Theorem 4(1) (high-acute regime)
-/

open scoped RealInnerProductSpace
open Finset Module

namespace InfoTheory.PaperProofs.KissingCodeHalfInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Theorem 3(3).** For `d ≤ 16`, every `[-1,0] ∪ {1/2}`-code has `|C| ≤ ⌊121 d / 4⌋`, and
every antipodal one has `|C| ≤ 30 d`. -/
theorem low_dim_bound [DecidableEq E] [FiniteDimensional ℝ E] (hd : finrank ℝ E ≤ 16)
    {C : Finset E} (hC : IsSphCode (Lob (1 / 2)) C) :
    C.card ≤ 121 * finrank ℝ E / 4 ∧ (unpaired C = 0 → C.card ≤ 30 * finrank ℝ E) := by
  have hΔ : ∀ x ∈ C, (shell (1 / 2) C x).card ≤ 56 := by
    intro x hx
    have := shell_card_bound hC hx
    rw [max_eq_left (by omega)] at this
    exact this
  obtain ⟨h1, h2⟩ := cubic_shell_bound (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hC 56 hΔ
  constructor
  · rw [Nat.le_div_iff_mul_le (by norm_num)]
    have : (C.card : ℝ) * 4 ≤ 121 * (finrank ℝ E : ℝ) := by
      have h1' := h1; norm_num at h1'; linarith
    exact_mod_cast this
  · intro hU
    have := h2 hU
    norm_num at this
    have : (C.card : ℝ) ≤ 30 * (finrank ℝ E : ℝ) := by linarith
    exact_mod_cast this

theorem finrank_pos_of_unit [FiniteDimensional ℝ E] {x : E} (hx : x ≠ 0) :
    1 ≤ finrank ℝ E := by
  have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ x)
  rw [finrank_span_singleton hx] at h
  omega

/-- In the high-acute regime `s² > 1/2`, any two points of an `s`-shell have inner product `s`. -/
theorem high_acute_shell_pair {s : ℝ} (hs : 1 / 2 < s ^ 2) {C : Finset E}
    (hC : IsSphCode (Lob s) C) {x y z : E} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : ⟪x, y⟫ = s) (hxz : ⟪x, z⟫ = s) (hyz : y ≠ z) : ⟪y, z⟫ = s := by
  rcases hC.2 y hy z hz hyz with ⟨h1, h2⟩ | h
  · exfalso
    have h0 : 0 ≤ ⟪y + z - (2 * s) • x, y + z - (2 * s) • x⟫ := real_inner_self_nonneg
    have : ⟪y + z - (2 * s) • x, y + z - (2 * s) • x⟫ = 2 + 2 * ⟪y, z⟫ - 4 * s ^ 2 := by
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, hC.ip_self hx, hC.ip_self hy,
        hC.ip_self hz, real_inner_comm x y, real_inner_comm x z, hxy, hxz, real_inner_comm y z]
      ring
    rw [this] at h0
    linarith
  · exact h

/-- **Theorem 4(1) (high-acute regime).** For `s ∈ (1/√2, 1)`, every `[-1,0] ∪ {s}`-code in
dimension `d` has `|C| ≤ d((1+s)²/(2s) + 2s²(d-1))`. -/
theorem high_acute [DecidableEq E] [FiniteDimensional ℝ E] {s : ℝ}
    (hs1 : 1 / Real.sqrt 2 < s) (hs2 : s < 1) {C : Finset E} (hC : IsSphCode (Lob s) C) :
    (C.card : ℝ) ≤ finrank ℝ E * ((1 + s) ^ 2 / (2 * s) + 2 * s ^ 2 * (finrank ℝ E - 1)) := by
  have hrt : 0 < Real.sqrt 2 := by positivity
  have hs0 : 0 < s := lt_trans (by positivity) hs1
  have hsq : 1 / 2 < s ^ 2 := by
    have h := mul_lt_mul'' hs1 hs1 (by positivity) (by positivity)
    have e : 1 / Real.sqrt 2 * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    rw [e] at h; nlinarith
  rcases C.eq_empty_or_nonempty with hCe | ⟨x0, hx0⟩
  · rw [hCe, Finset.card_empty, Nat.cast_zero]
    rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | h0
    · rw [h0]; simp
    · have : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast h0
      have : 0 ≤ (1 + s) ^ 2 / (2 * s) := by positivity
      have : 0 ≤ 2 * s ^ 2 * ((finrank ℝ E : ℝ) - 1) := by
        apply mul_nonneg (by positivity); linarith
      apply mul_nonneg (by positivity); linarith
  have hd1 := finrank_pos_of_unit (hC.ne_zero hx0)
  have hΔ : ∀ x ∈ C, (shell s C x).card ≤ finrank ℝ E - 1 := by
    intro x hx
    have hxN : x ∉ shell s C x := by
      intro h; have := (mem_shell.1 h).2; rw [hC.ip_self hx] at this; linarith
    have hcard := card_le_finrank_equi (insert x (shell s C x)) 1 s hs0.le hs2
      (by
        intro v hv
        rcases Finset.mem_insert.1 hv with rfl | hv
        · exact hC.ip_self hx
        · exact hC.ip_self (mem_shell.1 hv).1)
      (by
        intro v hv w hw hvw
        rcases Finset.mem_insert.1 hv with rfl | hv <;> rcases Finset.mem_insert.1 hw with rfl | hw
        · exact absurd rfl hvw
        · exact (mem_shell.1 hw).2
        · rw [real_inner_comm]; exact (mem_shell.1 hv).2
        · exact high_acute_shell_pair hsq hC hx (mem_shell.1 hv).1 (mem_shell.1 hw).1
            (mem_shell.1 hv).2 (mem_shell.1 hw).2 hvw)
    rw [Finset.card_insert_of_notMem hxN] at hcard
    omega
  have h := (cubic_shell_bound hs0 hs2 hC (finrank ℝ E - 1) hΔ).1
  rw [Nat.cast_sub hd1, Nat.cast_one] at h
  exact h

/-- The comparison in Theorem 4(1): the cubic bound strictly beats the degree-two bound. -/
theorem high_acute_dominates {s d : ℝ} (hs1 : 1 / 2 < s ^ 2) (hs0 : 0 < s) (hs2 : s < 1)
    (hd : 2 ≤ d) :
    (2 + s * (1 + s) * (d - 1)) - ((1 + s) ^ 2 / (2 * s) + 2 * s ^ 2 * (d - 1)) =
        (1 - s) / (2 * s) * (2 * s ^ 2 * (d - 1) - (1 - s)) ∧
      0 < (1 - s) / (2 * s) * (2 * s ^ 2 * (d - 1) - (1 - s)) := by
  constructor
  · field_simp; ring
  · apply mul_pos
    · apply div_pos <;> linarith
    · nlinarith

end InfoTheory.PaperProofs.KissingCodeHalfInnerProduct
