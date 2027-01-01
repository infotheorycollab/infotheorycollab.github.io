import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.Basic
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.WQEnvelopeAndCZ3
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Theorem 6 (Linearly Growing `Ω(r)` Excess for `B₃` Controlled-Character Gates)

Proves all analytical parts of Theorem 6 (`thm:b3_scaling`):
- `thm_b3_lo_lower_bound`: For every `r ≥ 2`, finite abelian group `G` with character table `χ`,
  and `B₃` set `h : Fin r → G`,
  `2r - 1 + ((r - 1) / r²) * (√(5r² - 10r + 3) - √(4r² - 9r + 3))² ≤ γ_LO(U_r)`.
- `thm_b3_linear_excess_and_ratio`: Linear excess `≥ (9 - 4√5) r - C` and
  asymptotic ratio limit `= 11/2 - 2√5 ≥ 1.027864`.
- `thm_b3_cyclic_minimality`: Smallest cyclic group admitting a 3-element `B₃` set is `ZMod 13`,
  and `{0, 1, 4} ⊂ ZMod d` is `B₃` for every `d ≥ 13`.
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

section B3Combinatorics

private lemma b3_diagonal_nonneg_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (Matrix.diagonal fun i => (v i : ℂ)).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  exact Complex.zero_le_real.mpr (hv i)

/-- A `B₃` set is automatically injective. -/
lemma isB3Set_injective {G : Type*} [AddCommGroup G] {r : ℕ}
    {h : Fin r → G} (hB3 : IsB3Set h) : Function.Injective h := by
  intro i j hij
  have h3 : h i + h i + h i = h j + h i + h i := by rw [hij]
  have hm := hB3 i i i j i i h3
  have hj : j ∈ ({i, i, i} : Multiset (Fin r)) := by rw [hm]; simp
  have hji : j = i := by simpa [Multiset.mem_cons, Multiset.mem_singleton] using hj
  exact hji.symm

/-- A `B₃` set is automatically Sidon (`B₂`): `h a + h b = h c + h d` implies `{a, b} = {c, d}`. -/
lemma isB3Set_sidon {G : Type*} [AddCommGroup G] {r : ℕ}
    {h : Fin r → G} (hB3 : IsB3Set h) {a b c d : Fin r}
    (heq : h a + h b = h c + h d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h3 : h a + h b + h a = h c + h d + h a := congr_arg (· + h a) heq
  have hm := hB3 a b a c d a h3
  have hm' : ({a, b} : Multiset (Fin r)) = {c, d} := by
    have h1 : a ::ₘ ({a, b} : Multiset (Fin r)) = a ::ₘ ({c, d} : Multiset (Fin r)) := by
      have hL : a ::ₘ ({a, b} : Multiset (Fin r)) = {a, b, a} := by
        simp only [Multiset.insert_eq_cons]
        congr 1; exact Multiset.cons_swap a b 0
      have hR : a ::ₘ ({c, d} : Multiset (Fin r)) = {c, d, a} := by
        simp only [Multiset.insert_eq_cons]
        rw [Multiset.cons_swap a c]
        congr 1; exact Multiset.cons_swap a d 0
      rw [hL, hR, hm]
    exact (Multiset.cons_inj_right a).mp h1
  have ha_mem : a ∈ ({c, d} : Multiset (Fin r)) := by
    rw [← hm']; simp
  have ha_or : a = c ∨ a = d := by simpa [Multiset.mem_cons, Multiset.mem_singleton] using ha_mem
  rcases ha_or with rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    have hb : ({b} : Multiset (Fin r)) = {d} := by
      have : a ::ₘ ({b} : Multiset (Fin r)) = a ::ₘ ({d} : Multiset (Fin r)) := by
        simpa [Multiset.insert_eq_cons] using hm'
      exact (Multiset.cons_inj_right a).mp this
    exact Multiset.singleton_inj.mp hb
  · right
    refine ⟨rfl, ?_⟩
    have hb : ({b} : Multiset (Fin r)) = {c} := by
      have : a ::ₘ ({b} : Multiset (Fin r)) = a ::ₘ ({c} : Multiset (Fin r)) := by
        have hR : a ::ₘ ({c} : Multiset (Fin r)) = {c, a} := by
          simp only [Multiset.insert_eq_cons]; exact Multiset.cons_swap a c 0
        rw [hR]; simpa [Multiset.insert_eq_cons] using hm'
      exact (Multiset.cons_inj_right a).mp this
    exact Multiset.singleton_inj.mp hb

/-- Property (i) of `B₃` sets: if `h k + h q - h p = h l` then `p = k ∨ p = q`. -/
lemma isB3Set_sp_disjoint_H {G : Type*} [AddCommGroup G] {r : ℕ}
    {h : Fin r → G} (hB3 : IsB3Set h) {p q k l : Fin r}
    (heq : h k + h q - h p = h l) : p = k ∨ p = q := by
  have h2 : h k + h q = h l + h p := eq_add_of_sub_eq heq
  rcases isB3Set_sidon hB3 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · right; rfl
  · left; rfl

/-- Property (ii) of `B₃` sets (unique parent & unordered pair):
    if `h k₁ + h q₁ - h p₁ = h k₂ + h q₂ - h p₂` with `p₁ ∉ {k₁, q₁}` and `p₂ ∉ {k₂, q₂}`,
    then `p₁ = p₂` and `(k₁ = k₂ ∧ q₁ = q₂) ∨ (k₁ = q₂ ∧ q₁ = k₂)`. -/
lemma isB3Set_sp_unique {G : Type*} [AddCommGroup G] {r : ℕ}
    {h : Fin r → G} (hB3 : IsB3Set h) {p₁ q₁ k₁ p₂ q₂ k₂ : Fin r}
    (hp1k : p₁ ≠ k₁) (hp1q : p₁ ≠ q₁) (hp2k : p₂ ≠ k₂) (hp2q : p₂ ≠ q₂)
    (heq : h k₁ + h q₁ - h p₁ = h k₂ + h q₂ - h p₂) :
    p₁ = p₂ ∧ ((k₁ = k₂ ∧ q₁ = q₂) ∨ (k₁ = q₂ ∧ q₁ = k₂)) := by
  have h3 : h k₁ + h q₁ + h p₂ = h k₂ + h q₂ + h p₁ := by
    have := sub_eq_zero.mpr heq
    have h0 : (h k₁ + h q₁ + h p₂) - (h k₂ + h q₂ + h p₁) = 0 := by
      rw [← this]; abel
    exact sub_eq_zero.mp h0
  have hm := hB3 k₁ q₁ p₂ k₂ q₂ p₁ h3
  have hp1_mem : p₁ ∈ ({k₁, q₁, p₂} : Multiset (Fin r)) := by
    rw [hm]; simp
  have hp1_or : p₁ = k₁ ∨ p₁ = q₁ ∨ p₁ = p₂ := by
    simpa [Multiset.mem_cons, Multiset.mem_singleton] using hp1_mem
  have hp_eq : p₁ = p₂ := by
    rcases hp1_or with h1 | h2 | h3'
    · exact absurd h1 hp1k
    · exact absurd h2 hp1q
    · exact h3'
  subst hp_eq
  refine ⟨rfl, ?_⟩
  have h2 : h k₁ + h q₁ = h k₂ + h q₂ := add_right_cancel h3
  exact isB3Set_sidon hB3 h2

end B3Combinatorics

section B3Theorem

/-- Algebraic excess function in Theorem 6 (`eq:b3_bound`). -/
noncomputable def b3Excess (r : ℕ) : ℝ :=
  (((r : ℝ) - 1) / (r : ℝ) ^ 2) *
    (Real.sqrt (5 * (r : ℝ) ^ 2 - 10 * (r : ℝ) + 3) -
     Real.sqrt (4 * (r : ℝ) ^ 2 - 9 * (r : ℝ) + 3)) ^ 2

set_option maxHeartbeats 800000 in
/-- **Theorem 6 (Main `Ω(r)` local overhead lower bound):**
    For any `r ≥ 2`, finite abelian group `G` with character table `χ`, and `B₃` set `h : Fin r → G`,
    the controlled-character unitary `U_r = diag(χ(h_j, x))` satisfies
    `(2r - 1) + ((r - 1) / r²) (√(5r² - 10r + 3) - √(4r² - 9r + 3))² ≤ γ_LO(U_r)`. -/
theorem thm_b3_lo_lower_bound
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty G]
    {r : ℕ} (hr : 2 ≤ r)
    (χ : G → G → ℂ)
    (hχ_mul : ∀ c₁ c₂ x : G, χ (c₁ + c₂) x = χ c₁ x * χ c₂ x)
    (hχ_neg : ∀ c x : G, χ (-c) x = star (χ c x))
    (hχ_zero : ∀ x : G, χ 0 x = 1)
    (hχ_orth : ∀ c : G, (∑ x : G, χ c x) = if c = 0 then (Fintype.card G : ℂ) else 0)
    (h : Fin r → G) (hB3 : IsB3Set h) :
    (2 * (r : ℝ) - 1) + b3Excess r ≤ gammaLO (diagUnitary fun (j : Fin r) (x : G) => χ (h j) x) := by
  let d : ℕ := Fintype.card G
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hAr_pos : 0 < 4 * (r : ℝ) ^ 2 - 9 * (r : ℝ) + 3 := by nlinarith
  have hBr_pos : 0 < (r : ℝ) * ((r : ℝ) - 1) := by nlinarith
  let Ar : ℝ := 4 * (r : ℝ) ^ 2 - 9 * (r : ℝ) + 3
  let Br : ℝ := (r : ℝ) * ((r : ℝ) - 1)
  have hAB_eq : Ar + Br = 5 * (r : ℝ) ^ 2 - 10 * (r : ℝ) + 3 := by dsimp only [Ar, Br]; ring
  have hAB_pos : 0 < Ar + Br := by linarith
  let c0 : ℝ := 1 - Real.sqrt (Ar / (Ar + Br))
  have hsqrt_pos : 0 < Real.sqrt (Ar / (Ar + Br)) := Real.sqrt_pos.mpr (div_pos hAr_pos hAB_pos)
  have hsqrt_lt1 : Real.sqrt (Ar / (Ar + Br)) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one hAB_pos]; linarith
  have hc0_pos : 0 < c0 := by dsimp only [c0]; linarith
  have hc0_lt_half : c0 < 1 / 2 := by
    dsimp only [c0]
    have hgt : (1 / 2 : ℝ) < Real.sqrt (Ar / (Ar + Br)) := by
      rw [Real.lt_sqrt (by norm_num)]
      rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, div_lt_div_iff₀ (by norm_num) hAB_pos]
      dsimp only [Ar, Br]; nlinarith
    linarith
  have h1mc0_pos : 0 < 1 - c0 := by linarith
  have h1mc0_eq : 1 - c0 = Real.sqrt (Ar / (Ar + Br)) := by dsimp only [c0]; ring
  let α : ℝ := c0 / (r : ℝ)
  have hα_pos : 0 < α := div_pos hc0_pos hr_pos
  have hα_lt : α < (r : ℝ)⁻¹ := by
    dsimp only [α]; rw [div_lt_iff₀ hr_pos, inv_mul_cancel₀ (ne_of_gt hr_pos)]; linarith
  let c1r : ℝ := 4 * ((r : ℝ) - 2) * α ^ 2 / (1 - c0)
  let c0r : ℝ := 2 * ((r : ℝ) - 1) * α ^ 2 / (1 - c0)
  let δ : ℝ := (2 * α + c0r - c1r) / (2 * (r : ℝ))
  let a0 : ℝ := (r : ℝ)⁻¹ + ((r : ℝ) - 1) * δ
  let b0 : ℝ := (r : ℝ)⁻¹ - δ
  let η : ℝ := 2 * b0 - c1r
  let wb : ℝ := c1r - b0
  let w0 : ℝ := α + η
  -- Strict positivity of η, b0, a0
  have hc1r_nn : 0 ≤ c1r := by dsimp only [c1r]; positivity
  have hη_pos : 0 < η := by
    -- Express r * η = 2 - 2 c0 / r - 2 (2r² - 5r + 3) c0² / (r² (1 - c0))
    have hη_alg : (r : ℝ) * η = 2 - 2 * c0 / (r : ℝ) -
        2 * (2 * (r : ℝ) ^ 2 - 5 * (r : ℝ) + 3) * c0 ^ 2 / ((r : ℝ) ^ 2 * (1 - c0)) := by
      dsimp only [η, b0, δ, c1r, c0r, α]
      field_simp [ne_of_gt hr_pos, ne_of_gt h1mc0_pos]; ring
    suffices h : 0 < (r : ℝ) * η by nlinarith
    rw [hη_alg]
    by_cases hr2 : r = 2
    · subst hr2
      have hAr2 : Ar = 1 := by dsimp only [Ar]; norm_num
      have hBr2 : Br = 2 := by dsimp only [Br]; norm_num
      have hterm0 : (2 * ((2 : ℕ) : ℝ) ^ 2 - 5 * ((2 : ℕ) : ℝ) + 3) = 1 := by push_cast; norm_num
      have h1mc0_sq : (1 - c0) ^ 2 = 1 / 3 := by
        rw [h1mc0_eq, Real.sq_sqrt (div_nonneg (le_of_lt hAr_pos) (le_of_lt hAB_pos)), hAr2, hBr2]
        norm_num
      have hmul_pos : 0 < ((2 : ℕ) : ℝ) ^ 2 * (1 - c0) := by positivity
      have hnum : 0 < (2 - 2 * c0 / ((2 : ℕ) : ℝ) -
          2 * 1 * c0 ^ 2 / (((2 : ℕ) : ℝ) ^ 2 * (1 - c0))) * (((2 : ℕ) : ℝ) ^ 2 * (1 - c0)) := by
        have : (2 - 2 * c0 / ((2 : ℕ) : ℝ) -
            2 * 1 * c0 ^ 2 / (((2 : ℕ) : ℝ) ^ 2 * (1 - c0))) * (((2 : ℕ) : ℝ) ^ 2 * (1 - c0)) =
            8 * (1 - c0) - 4 * c0 * (1 - c0) - 2 * c0 ^ 2 := by
          field_simp [ne_of_gt h1mc0_pos]; push_cast; ring
        rw [this]
        nlinarith [h1mc0_sq]
      rw [hterm0]
      nlinarith
    · have hr_ge3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 3 ≤ r by omega)
      -- For r ≥ 3, Ar / (Ar + Br) ≥ 2/3, so 1 - c0 ≥ √(2/3) > 4/5, hence c0 < 1/5
      have hratio_ge : (2 / 3 : ℝ) ≤ Ar / (Ar + Br) := by
        rw [div_le_div_iff₀ (by norm_num) hAB_pos]
        dsimp only [Ar, Br]; nlinarith
      have h1mc0_ge : (4 / 5 : ℝ) < 1 - c0 := by
        rw [h1mc0_eq, Real.lt_sqrt (by norm_num)]
        linarith
      have hc0_lt : c0 < 1 / 5 := by linarith
      have hquad_le : 2 * (2 * (r : ℝ) ^ 2 - 5 * (r : ℝ) + 3) ≤ 4 * (r : ℝ) ^ 2 := by nlinarith
      have hfrac_le : 2 * (2 * (r : ℝ) ^ 2 - 5 * (r : ℝ) + 3) * c0 ^ 2 / ((r : ℝ) ^ 2 * (1 - c0)) ≤
          4 * c0 ^ 2 / (1 - c0) := by
        rw [div_le_div_iff₀ (by positivity) h1mc0_pos]
        have : 2 * (2 * (r : ℝ) ^ 2 - 5 * (r : ℝ) + 3) * c0 ^ 2 * (1 - c0) ≤
            4 * (r : ℝ) ^ 2 * c0 ^ 2 * (1 - c0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hquad_le (sq_nonneg c0)) (le_of_lt h1mc0_pos)
        linarith
      have h4c0 : 4 * c0 ^ 2 / (1 - c0) < 1 / 4 := by
        rw [div_lt_iff₀ h1mc0_pos]; nlinarith
      have h2c0 : 2 * c0 / (r : ℝ) < 1 := by
        rw [div_lt_iff₀ hr_pos]; nlinarith
      linarith
  have hb0_pos : 0 < b0 := by dsimp only [η] at hη_pos; linarith
  have ha0_pos : 0 < a0 := by
    have hsum : a0 + ((r : ℝ) - 1) * b0 = 1 := by
      dsimp only [a0, b0]; field_simp [ne_of_gt hr_pos]; ring
    have hδ_pos : 0 < δ := by
      dsimp only [δ, c0r, c1r, α]
      have h1 : 0 < 2 * (c0 / (r : ℝ)) + 2 * ((r : ℝ) - 1) * (c0 / (r : ℝ)) ^ 2 / (1 - c0) -
          4 * ((r : ℝ) - 2) * (c0 / (r : ℝ)) ^ 2 / (1 - c0) := by
        have hrew : 2 * (c0 / (r : ℝ)) + 2 * ((r : ℝ) - 1) * (c0 / (r : ℝ)) ^ 2 / (1 - c0) -
            4 * ((r : ℝ) - 2) * (c0 / (r : ℝ)) ^ 2 / (1 - c0) =
            2 * c0 * ((r : ℝ) * (1 - c0) - ((r : ℝ) - 3) * c0) / ((r : ℝ) ^ 2 * (1 - c0)) := by
          field_simp [ne_of_gt hr_pos, ne_of_gt h1mc0_pos]; ring
        rw [hrew]
        apply div_pos _ (by positivity)
        have : 0 < (r : ℝ) * (1 - c0) - ((r : ℝ) - 3) * c0 := by nlinarith
        exact mul_pos (by linarith) this
      exact div_pos h1 (by positivity)
    dsimp only [a0]; have : 0 ≤ ((r : ℝ) - 1) * δ := mul_nonneg (by linarith) (le_of_lt hδ_pos); linarith
  -- Helper predicates on G: membership in H and in M_sp (special modes)
  let isInH : G → Prop := fun c => ∃ l : Fin r, c = h l
  let isParent : Fin r → G → Prop := fun p c => ∃ q k : Fin r, p ≠ q ∧ p ≠ k ∧ c = h k + h q - h p
  let isSp : G → Prop := fun c => ∃ p : Fin r, isParent p c
  haveI : DecidablePred isInH := Classical.decPred _
  haveI : DecidablePred isSp := Classical.decPred _
  haveI : ∀ p, DecidablePred (isParent p) := fun _ => Classical.decPred _
  -- Disjointness of H and M_sp, and uniqueness of parent
  have hdisj : ∀ (c : G), isInH c → ¬ isSp c := by
    rintro c ⟨l, rfl⟩ ⟨p, q, k, hpq, hpk, heq⟩
    rcases isB3Set_sp_disjoint_H hB3 heq.symm with h1 | h2
    · exact hpk h1
    · exact hpq h2
  have hparent_uniq : ∀ (c : G) (p₁ p₂ : Fin r), isParent p₁ c → isParent p₂ c → p₁ = p₂ := by
    rintro c p₁ p₂ ⟨q₁, k₁, hp1q, hp1k, heq1⟩ ⟨q₂, k₂, hp2q, hp2k, heq2⟩
    exact (isB3Set_sp_unique hB3 hp1k hp1q hp2k hp2q (heq1.symm.trans heq2)).1
  -- Define q_s, w_s (unscaled by 1/d)
  let q_s : Fin r → G → ℝ := fun j c =>
    if isInH c then (if c = h j then a0 else b0)
    else if isSp c then (if isParent j c then 1 - ((r : ℝ) - 1) * α else α)
    else (r : ℝ)⁻¹
  let w_s : Fin r → G → ℝ := fun j c =>
    if isInH c then (if c = h j then a0 else wb)
    else q_s j c
  -- Unscaled QF_s, WF_s
  let QF_s : Matrix (Fin r × G) (Fin r × G) ℂ := Matrix.of fun ⟨j, c⟩ ⟨k, c'⟩ =>
    if j = k then (if c = c' then (q_s j c : ℂ) else 0)
    else (if c' = c + h k - h j then (α : ℂ) else 0)
  let WF_s : Matrix (Fin r × G) (Fin r × G) ℂ := Matrix.of fun ⟨j, c⟩ ⟨k, c'⟩ =>
    if j = k then (if c = c' then (w_s j c : ℂ) else 0)
    else (if c' = c + h k - h j then (if c = h j then (w0 : ℂ) else (α : ℂ)) else 0)
  -- Explicit PSD matrices P1_core, R1_s, R2_s
  let u0 : Fin r × G → ℂ := fun ⟨j, c⟩ => if c = h j then 1 else 0
  let vt : G → Fin r × G → ℂ := fun t ⟨j, c⟩ => if c = h j + t ∧ ¬ isInH c then 1 else 0
  let P1_core : Matrix (Fin r × G) (Fin r × G) ℂ :=
    (((2 * α + η : ℝ) : ℂ)) • ketbra u0 +
      ((2 * α : ℝ) : ℂ) • ∑ t ∈ Finset.univ.erase (0 : G), ketbra (vt t)
  let β_kq : Fin r → Fin r → ℝ := fun k q => if k = q then 2 * (1 - c0) else 1 - c0
  have hβ_pos : ∀ k q, 0 < β_kq k q := fun k q => by
    dsimp only [β_kq]; split_ifs <;> linarith
  let vR1 : Fin r → Fin r → Fin r → Fin r × G → ℂ := fun p q k ⟨j, c⟩ =>
    if j = p ∧ c = h k + h q - h p then ((Real.sqrt (β_kq k q) : ℝ) : ℂ)
    else if j = k ∧ c = h q then (((2 * α / Real.sqrt (β_kq k q) : ℝ)) : ℂ)
    else 0
  let R1_s : Matrix (Fin r × G) (Fin r × G) ℂ :=
    ∑ p : Fin r, ∑ q ∈ Finset.univ.erase p, ∑ k ∈ Finset.univ.erase p, ketbra (vR1 p q k)
  let vR2 : Fin r → Fin r → Fin r × G → ℂ := fun j k ⟨a, c⟩ =>
    if a = j ∧ c = h k then 1 else if a = k ∧ c = h j then -1 else 0
  let R2_s : Matrix (Fin r × G) (Fin r × G) ℂ :=
    (((η / 2 : ℝ) : ℂ)) • ∑ j : Fin r, ∑ k ∈ Finset.univ.erase j, ketbra (vR2 j k)
  -- Residual D1 := QF_s + WF_s - (P1_core + R1_s^{T_A}), and exact QF_s - WF_s = R2_s^{T_A}
  let D1 : Matrix (Fin r × G) (Fin r × G) ℂ := QF_s + WF_s - (P1_core + partialTransposeA R1_s)
  -- Helper: entry of partialTransposeA R2_s equals QF_s - WF_s
  have hminus_s : QF_s - WF_s = partialTransposeA R2_s := by
    ext ⟨a, c⟩ ⟨b, c'⟩
    simp only [Matrix.sub_apply, QF_s, WF_s, partialTransposeA, R2_s, Matrix.of_apply,
      Matrix.smul_apply, Matrix.sum_apply, ketbra, vecOuter, vR2, smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      by_cases hcc : c = c'
      · subst hcc
        simp only [↓reduceIte]
        by_cases hH : isInH c
        · rcases hH with ⟨l, rfl⟩
          by_cases hal : a = l
          · subst hal
            simp only [w_s, q_s, show isInH (h a) from ⟨a, rfl⟩, ↓reduceIte, sub_self]
            symm; rw [mul_eq_zero]; right
            refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k hk => ?_
            have hkj : k ≠ j := Finset.ne_of_mem_erase hk
            by_cases h1 : a = j ∧ h a = h k
            · have : a = k := isB3Set_injective hB3 h1.2
              exact absurd (h1.1.symm.trans this) hkj.symm
            · by_cases h2 : a = k ∧ h a = h j
              · have : a = j := isB3Set_injective hB3 h2.2
                exact absurd (h2.1.symm.trans this) hkj
              · simp [h1, h2]
          · simp only [w_s, q_s, show isInH (h l) from ⟨l, rfl⟩,
              show h l ≠ h a from fun heq => hal (isB3Set_injective hB3 heq).symm, ↓reduceIte]
            -- Two terms in R2_s hit (a, h l): (j=a, k=l) and (j=l, k=a)
            have hsum_R2 : (∑ j : Fin r, ∑ k ∈ Finset.univ.erase j,
                (if a = j ∧ h l = h k then (1 : ℂ) else if a = k ∧ h l = h j then -1 else 0) *
                star (if a = j ∧ h l = h k then (1 : ℂ) else if a = k ∧ h l = h j then -1 else 0)) = 2 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
              conv_lhs => arg 2; rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hal, Finset.mem_univ l⟩)]
              have ht1 : (∑ k ∈ Finset.univ.erase a,
                  (if a = a ∧ h l = h k then (1 : ℂ) else if a = k ∧ h l = h a then -1 else 0) *
                  star (if a = a ∧ h l = h k then (1 : ℂ) else if a = k ∧ h l = h a then -1 else 0)) = 1 := by
                rw [Finset.sum_eq_single l]
                · simp
                · intro k hk hkl
                  have hka : k ≠ a := Finset.ne_of_mem_erase hk
                  simp [show h l ≠ h k from fun he => hkl (isB3Set_injective hB3 he).symm, Ne.symm hka]
                · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hal, Finset.mem_univ l⟩) hnot
              have ht2 : (∑ k ∈ Finset.univ.erase l,
                  (if a = l ∧ h l = h k then (1 : ℂ) else if a = k ∧ h l = h l then -1 else 0) *
                  star (if a = l ∧ h l = h k then (1 : ℂ) else if a = k ∧ h l = h l then -1 else 0)) = 1 := by
                rw [Finset.sum_eq_single a]
                · simp [hal]
                · intro k _ hka; simp [hal, Ne.symm hka]
                · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hal, Finset.mem_univ a⟩) hnot
              have ht3 : (∑ j ∈ (Finset.univ.erase a).erase l, ∑ k ∈ Finset.univ.erase j,
                  (if a = j ∧ h l = h k then (1 : ℂ) else if a = k ∧ h l = h j then -1 else 0) *
                  star (if a = j ∧ h l = h k then (1 : ℂ) else if a = k ∧ h l = h j then -1 else 0)) = 0 := by
                refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k _ => ?_
                have hjl : j ≠ l := Finset.ne_of_mem_erase hj
                have hja : j ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
                simp [Ne.symm hja, show h l ≠ h j from fun he => hjl (isB3Set_injective hB3 he).symm]
              rw [ht1, ht2, ht3]; norm_num
            rw [hsum_R2]
            have hdiff : b0 - wb = η := by dsimp only [wb, η]; ring
            have hdiffC : (b0 : ℂ) - (wb : ℂ) = (η : ℂ) := by exact_mod_cast hdiff
            calc (b0 : ℂ) - (wb : ℂ) = (η : ℂ) := hdiffC
              _ = ((η / 2 : ℝ) : ℂ) * 2 := by push_cast; ring
        · -- c ∉ H: both sides are 0
          simp only [w_s, hH, ↓reduceIte, sub_self]
          symm; rw [mul_eq_zero]; right
          refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
          have h1 : c ≠ h k := fun he => hH ⟨k, he⟩
          have h2 : c ≠ h j := fun he => hH ⟨j, he⟩
          simp [h1, h2]
      · -- a = b, c ≠ c': both sides are 0
        simp only [hcc, ↓reduceIte, sub_self]
        symm; rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k hk => ?_
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        by_cases h1 : a = j
        · subst h1; simp [Ne.symm hkj]
          by_cases hc : c = h k
          · subst hc; simp [Ne.symm hcc]
          · simp [hc]
        · by_cases h2 : a = k
          · subst h2; simp [h1]
            by_cases hc : c = h j
            · subst hc; simp [Ne.symm hcc]
            · simp [hc]
          · simp [h1, h2]
    · -- a ≠ b: partialTransposeA swaps a and b, so vR2 j k (b, c) * star (vR2 j k (a, c'))
      simp only [hab, ↓reduceIte]
      by_cases htgt : c = h a ∧ c' = h b
      · rcases htgt with ⟨rfl, rfl⟩
        have hshift : h b = h a + h b - h a := by abel
        rw [if_pos hshift, if_pos hshift, if_pos rfl]
        have hsum_R2 : (∑ j : Fin r, ∑ k ∈ Finset.univ.erase j,
            (if b = j ∧ h a = h k then (1 : ℂ) else if b = k ∧ h a = h j then -1 else 0) *
            star (if a = j ∧ h b = h k then (1 : ℂ) else if a = k ∧ h b = h j then -1 else 0)) = -2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          conv_lhs => arg 2; rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)]
          have ht1 : (∑ k ∈ Finset.univ.erase a,
              (if b = a ∧ h a = h k then (1 : ℂ) else if b = k ∧ h a = h a then -1 else 0) *
              star (if a = a ∧ h b = h k then (1 : ℂ) else if a = k ∧ h b = h a then -1 else 0)) = -1 := by
            rw [Finset.sum_eq_single b]
            · simp [Ne.symm hab]
            · intro k _ hkb; simp [Ne.symm hab, Ne.symm hkb]
            · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩) hnot
          have ht2 : (∑ k ∈ Finset.univ.erase b,
              (if b = b ∧ h a = h k then (1 : ℂ) else if b = k ∧ h a = h b then -1 else 0) *
              star (if a = b ∧ h b = h k then (1 : ℂ) else if a = k ∧ h b = h b then -1 else 0)) = -1 := by
            rw [Finset.sum_eq_single a]
            · simp [hab]
            · intro k _ hka; simp [hab, Ne.symm hka]
            · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩) hnot
          have ht3 : (∑ j ∈ (Finset.univ.erase a).erase b, ∑ k ∈ Finset.univ.erase j,
              (if b = j ∧ h a = h k then (1 : ℂ) else if b = k ∧ h a = h j then -1 else 0) *
              star (if a = j ∧ h b = h k then (1 : ℂ) else if a = k ∧ h b = h j then -1 else 0)) = 0 := by
            refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun k _ => ?_
            have hjb : j ≠ b := Finset.ne_of_mem_erase hj
            have hja : j ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
            simp [Ne.symm hjb, Ne.symm hja, show h a ≠ h j from fun he => hja (isB3Set_injective hB3 he).symm,
              show h b ≠ h j from fun he => hjb (isB3Set_injective hB3 he).symm]
          rw [ht1, ht2, ht3]; norm_num
        rw [hsum_R2]
        have hdiff : α - w0 = -η := by dsimp only [w0]; ring
        have hdiffC : (α : ℂ) - (w0 : ℂ) = -(η : ℂ) := by exact_mod_cast hdiff
        calc (α : ℂ) - (w0 : ℂ) = -(η : ℂ) := hdiffC
          _ = ((η / 2 : ℝ) : ℂ) * (-2) := by push_cast; ring
      · -- Not a target edge: both sides are 0
        have hLHS0 : (if c' = c + h b - h a then (α : ℂ) else 0) -
            (if c' = c + h b - h a then (if c = h a then (w0 : ℂ) else (α : ℂ)) else 0) = 0 := by
          by_cases hsh : c' = c + h b - h a
          · simp only [hsh, ↓reduceIte]
            by_cases hca : c = h a
            · exfalso; apply htgt; refine ⟨hca, ?_⟩; rw [hsh, hca]; abel
            · simp [hca]
          · simp [hsh]
        rw [hLHS0]
        symm; rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k hk => ?_
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        by_cases h1 : b = j ∧ c = h k
        · rcases h1 with ⟨rfl, rfl⟩
          by_cases h2 : a = k ∧ c' = h b
          · exfalso; exact htgt ⟨by rw [h2.1], h2.2⟩
          · simp [hab, Ne.symm hab, h2]
        · by_cases h2 : b = k ∧ c = h j
          · rcases h2 with ⟨rfl, rfl⟩
            by_cases h3 : a = j ∧ c' = h b
            · exfalso; exact htgt ⟨by rw [h3.1], h3.2⟩
            · simp [hab, Ne.symm hab, h3]
          · simp [h1, h2]
  -- Helper: entry of partialTransposeA R1_s
  have hR1_diag_off : ∀ (a b : Fin r) (c c' : G),
      (a ≠ b ∨ c ≠ c') →
      (P1_core + partialTransposeA R1_s) (a, c) (b, c') = (QF_s + WF_s) (a, c) (b, c') := by
    intro a b c c' hne
    by_cases hab : a = b
    · -- a = b, c ≠ c': both sides are 0
      subst hab
      have hcc : c ≠ c' := hne.resolve_left (not_not.mpr rfl)
      simp only [Matrix.add_apply, QF_s, WF_s, Matrix.of_apply, ↓reduceIte, hcc, add_zero,
        P1_core, partialTransposeA, R1_s, Matrix.smul_apply, Matrix.sum_apply, ketbra, vecOuter,
        u0, vt, vR1, smul_eq_mul]
      have hP1_0 : (((2 * α + η : ℝ) : ℂ) * ((if c = h a then 1 else 0) * star (if c' = h a then 1 else 0)) +
          ((2 * α : ℝ) : ℂ) * ∑ t ∈ Finset.univ.erase (0 : G),
            (if c = h a + t ∧ ¬ isInH c then 1 else 0) * star (if c' = h a + t ∧ ¬ isInH c' then 1 else 0)) = 0 := by
        have h1 : (if c = h a then (1 : ℂ) else 0) * star (if c' = h a then 1 else 0) = 0 := by
          by_cases hc : c = h a
          · subst hc; simp [Ne.symm hcc]
          · simp [hc]
        have h2 : ∑ t ∈ Finset.univ.erase (0 : G),
            (if c = h a + t ∧ ¬ isInH c then (1 : ℂ) else 0) *
            star (if c' = h a + t ∧ ¬ isInH c' then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun t _ => ?_
          by_cases hc : c = h a + t
          · subst hc; simp [Ne.symm hcc]
          · simp [hc]
        rw [h1, h2, mul_zero, mul_zero, add_zero]
      have hR1_0 : (∑ p : Fin r, ∑ q ∈ Finset.univ.erase p, ∑ k ∈ Finset.univ.erase p,
          (if a = p ∧ c = h k + h q - h p then ((Real.sqrt (β_kq k q) : ℝ) : ℂ)
           else if a = k ∧ c = h q then (((2 * α / Real.sqrt (β_kq k q) : ℝ)) : ℂ) else 0) *
          star (if a = p ∧ c' = h k + h q - h p then ((Real.sqrt (β_kq k q) : ℝ) : ℂ)
           else if a = k ∧ c' = h q then (((2 * α / Real.sqrt (β_kq k q) : ℝ)) : ℂ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun k hk => ?_
        have hkp : k ≠ p := Finset.ne_of_mem_erase hk
        by_cases hap : a = p
        · subst hap
          simp only [true_and, Ne.symm hkp, false_and, ↓reduceIte]
          by_cases hc : c = h k + h q - h a
          · subst hc; simp [Ne.symm hcc]
          · simp [hc]
        · simp only [hap, false_and, ↓reduceIte]
          by_cases hak : a = k
          · subst hak
            by_cases hc : c = h q
            · subst hc; simp [Ne.symm hcc]
            · simp [hc]
          · simp [hak]
      rw [hP1_0, hR1_0, add_zero]
    · -- a ≠ b
      simp only [Matrix.add_apply, QF_s, WF_s, Matrix.of_apply, hab, ↓reduceIte,
        P1_core, partialTransposeA, R1_s, Matrix.smul_apply, Matrix.sum_apply, ketbra, vecOuter,
        u0, vt, vR1, smul_eq_mul]
      by_cases hsh : c' = c + h b - h a
      · -- On the shift clique c' = c + h b - h a
        simp only [hsh, ↓reduceIte]
        -- Note: u0 hits iff c = h a (in which case c' = h b)
        -- vt hits iff ¬ isInH c ∧ ¬ isInH c' (with t = c - h a ≠ 0)
        -- R1^{T_A} hits iff (isInH c ∧ ¬ isInH c') ∨ (¬ isInH c ∧ isInH c')
        by_cases hcH : isInH c
        · rcases hcH with ⟨q, rfl⟩
          by_cases haq : a = q
          · -- Target edge: c = h a, c' = h b
            subst haq
            have hcb : h a + h b - h a = h b := by abel
            simp only [hcb, ↓reduceIte]
            have hvt0 : ∑ t ∈ Finset.univ.erase (0 : G),
                (if h a = h a + t ∧ ¬ isInH (h a) then (1 : ℂ) else 0) *
                star (if h b = h b + t ∧ ¬ isInH (h b) then 1 else 0) = 0 :=
              Finset.sum_eq_zero fun t _ => by simp [show isInH (h a) from ⟨a, rfl⟩]
            have hR10 : (∑ p : Fin r, ∑ q ∈ Finset.univ.erase p, ∑ k ∈ Finset.univ.erase p,
                (if b = p ∧ h a = h k + h q - h p then ((Real.sqrt (β_kq k q) : ℝ) : ℂ)
                 else if b = k ∧ h a = h q then (((2 * α / Real.sqrt (β_kq k q) : ℝ)) : ℂ) else 0) *
                star (if a = p ∧ h b = h k + h q - h p then ((Real.sqrt (β_kq k q) : ℝ) : ℂ)
                 else if a = k ∧ h b = h q then (((2 * α / Real.sqrt (β_kq k q) : ℝ)) : ℂ) else 0)) = 0 := by
              refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun k hk => ?_
              have hqp : q ≠ p := Finset.ne_of_mem_erase hq
              have hkp : k ≠ p := Finset.ne_of_mem_erase hk
              have hnot1 : ¬ (h a = h k + h q - h p) := fun he => hdisj (h a) ⟨a, rfl⟩ ⟨p, q, k, hqp.symm, hkp.symm, he⟩
              have hnot2 : ¬ (h b = h k + h q - h p) := fun he => hdisj (h b) ⟨b, rfl⟩ ⟨p, q, k, hqp.symm, hkp.symm, he⟩
              simp only [hnot1, hnot2, and_false, ↓reduceIte]
              by_cases hbk : b = k
              · subst hbk; simp [hab]
              · simp [hbk]
            rw [hvt0, hR10]
            have hw : (2 * α + η : ℝ) = α + w0 := by dsimp only [w0]; ring
            simp [hw]
          · -- Type-1 (a, h q) (q ≠ a) to Type-2 (b, h q + h b - h a)
            have hne_ha : h q ≠ h a := fun he => haq (isB3Set_injective hB3 he).symm
            have hc'_notH : ¬ isInH (h q + h b - h a) := by
              intro hH
              exact hdisj (h q + h b - h a) hH ⟨a, q, b, haq, hab, by abel⟩
            have hvt0 : ∑ t ∈ Finset.univ.erase (0 : G),
                (if h q = h a + t ∧ ¬ isInH (h q) then (1 : ℂ) else 0) *
                star (if h q + h b - h a = h b + t ∧ ¬ isInH (h q + h b - h a) then 1 else 0) = 0 :=
              Finset.sum_eq_zero fun t _ => by simp [show isInH (h q) from ⟨q, rfl⟩]
            -- Exactly one (p, q', k) hits in R1^{T_A}: p = a, q' = q, k = b!
            have hR1_val : (∑ p : Fin r, ∑ q' ∈ Finset.univ.erase p, ∑ k ∈ Finset.univ.erase p,
                (if b = p ∧ h q = h k + h q' - h p then ((Real.sqrt (β_kq k q') : ℝ) : ℂ)
                 else if b = k ∧ h q = h q' then (((2 * α / Real.sqrt (β_kq k q') : ℝ)) : ℂ) else 0) *
                star (if a = p ∧ h q + h b - h a = h k + h q' - h p then ((Real.sqrt (β_kq k q') : ℝ) : ℂ)
                 else if a = k ∧ h q + h b - h a = h q' then (((2 * α / Real.sqrt (β_kq k q') : ℝ)) : ℂ) else 0)) =
                (2 * α : ℂ) := by
              rw [Finset.sum_eq_single a]
              · rw [Finset.sum_eq_single q]
                · rw [Finset.sum_eq_single b]
                  · have hnot1 : ¬ (h q = h b + h q - h a) := fun he =>
                      hdisj (h q) ⟨q, rfl⟩ ⟨a, q, b, haq, hab, he⟩
                    have heq2 : h q + h b - h a = h b + h q - h a := by abel
                    simp only [hnot1, and_false, ↓reduceIte, heq2, and_self,
                      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
                    have hsq_ne : Real.sqrt (β_kq b q) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hβ_pos b q))
                    rw [div_mul_cancel₀ _ hsq_ne]; push_cast; rfl
                  · intro k hk hkb
                    have hkp : k ≠ a := Finset.ne_of_mem_erase hk
                    have hnot1 : ¬ (h q = h k + h q - h a) := fun he =>
                      hdisj (h q) ⟨q, rfl⟩ ⟨a, q, k, haq, hkp.symm, he⟩
                    simp [hnot1, Ne.symm hkb]
                  · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩) hnot
                · intro q' hq' hq'q
                  refine Finset.sum_eq_zero fun k hk => ?_
                  have hq'a : q' ≠ a := Finset.ne_of_mem_erase hq'
                  have hka : k ≠ a := Finset.ne_of_mem_erase hk
                  have hnot1 : ¬ (h q = h k + h q' - h a) := fun he =>
                    hdisj (h q) ⟨q, rfl⟩ ⟨a, q', k, hq'a.symm, hka.symm, he⟩
                  simp [hnot1, show h q ≠ h q' from fun he => hq'q (isB3Set_injective hB3 he).symm]
                · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm haq, Finset.mem_univ q⟩) hnot
              · intro p _ hpa
                refine Finset.sum_eq_zero fun q' hq' => Finset.sum_eq_zero fun k hk => ?_
                have hq'p : q' ≠ p := Finset.ne_of_mem_erase hq'
                have hkp : k ≠ p := Finset.ne_of_mem_erase hk
                have hnot1 : ¬ (h q = h k + h q' - h p) := fun he =>
                  hdisj (h q) ⟨q, rfl⟩ ⟨p, q', k, hq'p.symm, hkp.symm, he⟩
                have hnot2 : ¬ (h q + h b - h a = h q') := fun he => hc'_notH ⟨q', he⟩
                simp [hnot1, hnot2, Ne.symm hpa]
              · intro hnot; exact absurd (Finset.mem_univ a) hnot
            simp only [hne_ha, ↓reduceIte, zero_mul, mul_zero, zero_add, hvt0, hR1_val]
            push_cast; ring
        · -- c ∉ H
          have hne_ha : c ≠ h a := fun he => hcH ⟨a, he⟩
          by_cases hc'H : isInH (c + h b - h a)
          · -- Type-2 (a, c) to Type-1 (b, h q) with c = h q + h a - h b
            rcases hc'H with ⟨q, hq_eq⟩
            have hqb : b ≠ q := by
              intro rfl
              apply hcH
              refine ⟨a, ?_⟩
              have h0 : c - h a = 0 := by
                have h1 : (c + h b - h a) - h b = 0 := sub_eq_zero.mpr hq_eq
                rw [← h1]; abel
              exact sub_eq_zero.mp h0
            have hc_eq : c = h a + h q - h b := by
              have := eq_add_of_sub_eq hq_eq
              have h0 : c - (h a + h q - h b) = 0 := by
                have h1 : (c + h b - h a) - h q = 0 := sub_eq_zero.mpr hq_eq
                rw [← h1]; abel
              exact sub_eq_zero.mp h0
            have hvt0 : ∑ t ∈ Finset.univ.erase (0 : G),
                (if c = h a + t ∧ ¬ isInH c then (1 : ℂ) else 0) *
                star (if c + h b - h a = h b + t ∧ ¬ isInH (c + h b - h a) then 1 else 0) = 0 :=
              Finset.sum_eq_zero fun t _ => by simp [hq_eq, show isInH (h q) from ⟨q, rfl⟩]
            -- Exactly one (p, q', k) hits in R1^{T_A}: p = b, q' = q, k = a!
            have hR1_val : (∑ p : Fin r, ∑ q' ∈ Finset.univ.erase p, ∑ k ∈ Finset.univ.erase p,
                (if b = p ∧ c = h k + h q' - h p then ((Real.sqrt (β_kq k q') : ℝ) : ℂ)
                 else if b = k ∧ c = h q' then (((2 * α / Real.sqrt (β_kq k q') : ℝ)) : ℂ) else 0) *
                star (if a = p ∧ c + h b - h a = h k + h q' - h p then ((Real.sqrt (β_kq k q') : ℝ) : ℂ)
                 else if a = k ∧ c + h b - h a = h q' then (((2 * α / Real.sqrt (β_kq k q') : ℝ)) : ℂ) else 0)) =
                (2 * α : ℂ) := by
              rw [Finset.sum_eq_single b]
              · rw [Finset.sum_eq_single q]
                · rw [Finset.sum_eq_single a]
                  · have hnot2 : ¬ (c + h b - h a = h a + h q - h b) := by
                      rw [hq_eq]; intro he; exact hdisj (h q) ⟨q, rfl⟩ ⟨b, q, a, hqb, Ne.symm hab, he⟩
                    rw [hq_eq, hc_eq]
                    simp only [hab, hnot2, false_and, and_false, and_self, ↓reduceIte,
                      Complex.star_def, Complex.conj_ofReal]
                    have hsq_ne : Real.sqrt (β_kq a q) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hβ_pos a q))
                    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hsq_ne]
                    push_cast; rfl
                  · intro k hk hka
                    have hkb : k ≠ b := Finset.ne_of_mem_erase hk
                    have hnot2 : ¬ (c + h b - h a = h k + h q - h b) := by
                      rw [hq_eq]; intro he; exact hdisj (h q) ⟨q, rfl⟩ ⟨b, q, k, hqb, hkb.symm, he⟩
                    simp [hab, hq_eq, hnot2, Ne.symm hka]
                  · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩) hnot
                · intro q' hq' hq'q
                  refine Finset.sum_eq_zero fun k hk => ?_
                  have hq'b : q' ≠ b := Finset.ne_of_mem_erase hq'
                  have hkb : k ≠ b := Finset.ne_of_mem_erase hk
                  have hnot2 : ¬ (c + h b - h a = h k + h q' - h b) := by
                    rw [hq_eq]; intro he; exact hdisj (h q) ⟨q, rfl⟩ ⟨b, q', k, hq'b.symm, hkb.symm, he⟩
                  simp [hab, hnot2, hq_eq, show h q ≠ h q' from fun he => hq'q (isB3Set_injective hB3 he).symm]
                · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hqb, Finset.mem_univ q⟩) hnot
              · intro p _ hpb
                refine Finset.sum_eq_zero fun q' hq' => Finset.sum_eq_zero fun k hk => ?_
                have hnot1 : ¬ (c = h q') := fun he => hcH ⟨q', he⟩
                simp [Ne.symm hpb, hnot1]
              · intro hnot; exact absurd (Finset.mem_univ b) hnot
            simp only [hne_ha, ↓reduceIte, zero_mul, mul_zero, zero_add, hvt0, hR1_val]
            push_cast; ring
          · -- Both c ∉ H and c' ∉ H: matched by vt (c - h a), and R1^{T_A} = 0
            have ht_ne0 : c - h a ≠ 0 := sub_ne_zero.mpr hne_ha
            have hvt_val : (∑ t ∈ Finset.univ.erase (0 : G),
                (if c = h a + t ∧ ¬ isInH c then (1 : ℂ) else 0) *
                star (if c + h b - h a = h b + t ∧ ¬ isInH (c + h b - h a) then 1 else 0)) = 1 := by
              rw [Finset.sum_eq_single (c - h a)]
              · have h1 : c = h a + (c - h a) := by abel
                have h2 : c + h b - h a = h b + (c - h a) := by abel
                rw [if_pos ⟨h1, hcH⟩, if_pos ⟨h2, hc'H⟩]; simp
              · intro t _ hne_t
                have hnot : c ≠ h a + t := fun he => hne_t (by rw [he]; abel)
                simp [hnot]
              · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨ht_ne0, Finset.mem_univ _⟩) hnot
            have hR1_0 : (∑ p : Fin r, ∑ q' ∈ Finset.univ.erase p, ∑ k ∈ Finset.univ.erase p,
                (if b = p ∧ c = h k + h q' - h p then ((Real.sqrt (β_kq k q') : ℝ) : ℂ)
                 else if b = k ∧ c = h q' then (((2 * α / Real.sqrt (β_kq k q') : ℝ)) : ℂ) else 0) *
                star (if a = p ∧ c + h b - h a = h k + h q' - h p then ((Real.sqrt (β_kq k q') : ℝ) : ℂ)
                 else if a = k ∧ c + h b - h a = h q' then (((2 * α / Real.sqrt (β_kq k q') : ℝ)) : ℂ) else 0)) = 0 := by
              refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q' _ => Finset.sum_eq_zero fun k _ => ?_
              have h1 : ¬ (c = h q') := fun he => hcH ⟨q', he⟩
              have h2 : ¬ (c + h b - h a = h q') := fun he => hc'H ⟨q', he⟩
              by_cases hbp : b = p
              · subst hbp; simp [hab, h1, h2]
              · simp [hbp, h1, h2]
            simp only [hne_ha, ↓reduceIte, zero_mul, mul_zero, zero_add, hvt_val, hR1_0, mul_one, add_zero]
            push_cast; ring
      · -- Off the shift clique c' ≠ c + h b - h a: both sides are 0
        simp only [hsh, ↓reduceIte, add_zero]
        have hu0 : (if c = h a then (1 : ℂ) else 0) * star (if c' = h b then 1 else 0) = 0 := by
          by_cases hc : c = h a
          · subst hc
            have hcb : c' ≠ h b := fun he => hsh (by rw [he]; abel)
            simp [hcb]
          · simp [hc]
        have hvt0 : ∑ t ∈ Finset.univ.erase (0 : G),
            (if c = h a + t ∧ ¬ isInH c then (1 : ℂ) else 0) *
            star (if c' = h b + t ∧ ¬ isInH c' then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun t _ => ?_
          by_cases hc : c = h a + t
          · have hc' : c' ≠ h b + t := fun he => hsh (by rw [hc, he]; abel)
            simp [hc']
          · simp [hc]
        have hR10 : (∑ p : Fin r, ∑ q' ∈ Finset.univ.erase p, ∑ k ∈ Finset.univ.erase p,
            (if b = p ∧ c = h k + h q' - h p then ((Real.sqrt (β_kq k q') : ℝ) : ℂ)
             else if b = k ∧ c = h q' then (((2 * α / Real.sqrt (β_kq k q') : ℝ)) : ℂ) else 0) *
            star (if a = p ∧ c' = h k + h q' - h p then ((Real.sqrt (β_kq k q') : ℝ) : ℂ)
             else if a = k ∧ c' = h q' then (((2 * α / Real.sqrt (β_kq k q') : ℝ)) : ℂ) else 0)) = 0 := by
          refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q' _ => Finset.sum_eq_zero fun k _ => ?_
          by_cases h1 : b = p ∧ c = h k + h q' - h p
          · rcases h1 with ⟨rfl, rfl⟩
            simp only [hab, false_and, ↓reduceIte]
            by_cases h2 : a = k ∧ c' = h q'
            · exfalso; apply hsh; rw [h2.1, h2.2]; abel
            · simp [h2]
          · simp only [h1, ↓reduceIte]
            by_cases h2 : b = k ∧ c = h q'
            · rcases h2 with ⟨rfl, rfl⟩
              by_cases h3 : a = p ∧ c' = h b + h q' - h p
              · exfalso; apply hsh; rw [h3.1, h3.2]; abel
              · simp [hab, Ne.symm hab, h3, false_and]
            · simp [h2]
        rw [hu0, hvt0, hR10]; simp
  -- Show D1 is diagonal with nonnegative real entries, hence PSD
  have hD1_psd : D1.PosSemidef := by
    have hdiag : D1 = Matrix.diagonal fun p : Fin r × G => ((D1 p p).re : ℂ) := by
      ext ⟨a, c⟩ ⟨b, c'⟩
      by_cases hEq : (a, c) = (b, c')
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        simp only [Matrix.diagonal_apply_eq]
        have him : (D1 (a, c) (a, c)).im = 0 := by
          simp only [D1, Matrix.sub_apply, Matrix.add_apply, QF_s, WF_s, P1_core, R1_s,
            partialTransposeA, ketbra, vecOuter, u0, vt, vR1, Matrix.of_apply,
            Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Complex.sub_im, Complex.add_im]
          have hreal_sq : ∀ z : ℂ, z.im = 0 → (z * star z).im = 0 := by
            intro z hz; simp [Complex.mul_im, Complex.star_def, hz]
          have h1 : ((if c = h a then (1 : ℂ) else 0) * star (if c = h a then 1 else 0)).im = 0 :=
            hreal_sq _ (by split_ifs <;> simp)
          have h2 : (∑ t ∈ Finset.univ.erase (0 : G),
              (if c = h a + t ∧ ¬ isInH c then (1 : ℂ) else 0) *
              star (if c = h a + t ∧ ¬ isInH c then 1 else 0)).im = 0 := by
            rw [Complex.im_sum]
            exact Finset.sum_eq_zero fun t _ => hreal_sq _ (by split_ifs <;> simp)
          have h3 : (∑ p : Fin r, ∑ q ∈ Finset.univ.erase p, ∑ k ∈ Finset.univ.erase p,
              (if a = p ∧ c = h k + h q - h p then ((Real.sqrt (β_kq k q) : ℝ) : ℂ)
               else if a = k ∧ c = h q then (((2 * α / Real.sqrt (β_kq k q) : ℝ)) : ℂ) else 0) *
              star (if a = p ∧ c = h k + h q - h p then ((Real.sqrt (β_kq k q) : ℝ) : ℂ)
               else if a = k ∧ c = h q then (((2 * α / Real.sqrt (β_kq k q) : ℝ)) : ℂ) else 0)).im = 0 := by
            rw [Complex.im_sum]
            refine Finset.sum_eq_zero fun p _ => ?_
            rw [Complex.im_sum]
            refine Finset.sum_eq_zero fun q _ => ?_
            rw [Complex.im_sum]
            exact Finset.sum_eq_zero fun k _ => hreal_sq _ (by split_ifs <;> simp)
          simp only [↓reduceIte, Complex.ofReal_im, Complex.mul_im, h1, h2, h3, mul_zero, zero_mul, add_zero, sub_zero]
        exact Complex.ext rfl (by simp [him])
      · simp only [Matrix.diagonal_apply_ne _ hEq, D1, Matrix.sub_apply]
        have hne : a ≠ b ∨ c ≠ c' := by
          by_contra hcon; push Not at hcon; exact hEq (Prod.ext hcon.1 hcon.2)
        rw [hR1_diag_off a b c c' hne, sub_self]
    rw [hdiag]
    apply b3_diagonal_nonneg_posSemidef
    rintro ⟨a, c⟩
    -- Compute (D1 (a, c) (a, c)).re in the 4 mode classes
    have hre_mul_sq : ∀ x : ℝ, (((x : ℂ) * star (x : ℂ))).re = x ^ 2 := by
      intro x; simp [Complex.star_def, sq]
    simp only [D1, Matrix.sub_apply, Matrix.add_apply, QF_s, WF_s, P1_core, R1_s,
      partialTransposeA, ketbra, vecOuter, u0, vt, vR1, Matrix.of_apply, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul, ↓reduceIte, Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    -- Helper: real part of a real times a real-valued complex number
    have hre_ofReal_mul : ∀ (s : ℝ) (z : ℂ), z.im = 0 → ((s : ℂ) * z).re = s * z.re := by
      intro s z hz; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    by_cases hH : isInH c
    · rcases hH with ⟨q, rfl⟩
      have hvt_0 : (∑ t ∈ Finset.univ.erase (0 : G),
          (if h q = h a + t ∧ ¬ isInH (h q) then (1 : ℂ) else 0) *
          star (if h q = h a + t ∧ ¬ isInH (h q) then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun t _ => by simp [show isInH (h q) from ⟨q, rfl⟩]
      rw [hvt_0, mul_zero, Complex.zero_re, add_zero]
      by_cases haq : a = q
      · -- Type-0 mode (a, h a): 2 a0 - (2 α + η + (r - 1) * 4 α² / (2 (1 - c0))) = 0
        subst q
        have hR1_t0 : (∑ p : Fin r, ∑ q' ∈ Finset.univ.erase p, ∑ k ∈ Finset.univ.erase p,
            (if a = p ∧ h a = h k + h q' - h p then ((Real.sqrt (β_kq k q') : ℝ) : ℂ)
             else if a = k ∧ h a = h q' then (((2 * α / Real.sqrt (β_kq k q') : ℝ)) : ℂ) else 0) *
            star (if a = p ∧ h a = h k + h q' - h p then ((Real.sqrt (β_kq k q') : ℝ) : ℂ)
             else if a = k ∧ h a = h q' then (((2 * α / Real.sqrt (β_kq k q') : ℝ)) : ℂ) else 0)).re =
            c0r := by
          rw [Complex.re_sum]
          have hinner : ∀ p : Fin r,
              (∑ q' ∈ Finset.univ.erase p, ∑ k ∈ Finset.univ.erase p,
                (if a = p ∧ h a = h k + h q' - h p then ((Real.sqrt (β_kq k q') : ℝ) : ℂ)
                 else if a = k ∧ h a = h q' then (((2 * α / Real.sqrt (β_kq k q') : ℝ)) : ℂ) else 0) *
                star (if a = p ∧ h a = h k + h q' - h p then ((Real.sqrt (β_kq k q') : ℝ) : ℂ)
                 else if a = k ∧ h a = h q' then (((2 * α / Real.sqrt (β_kq k q') : ℝ)) : ℂ) else 0)).re =
              if p = a then 0 else 2 * α ^ 2 / (1 - c0) := by
            intro p
            by_cases hpa : p = a
            · subst p
              simp only [↓reduceIte]
              rw [Complex.re_sum]
              refine Finset.sum_eq_zero fun q' hq' => ?_
              rw [Complex.re_sum]
              refine Finset.sum_eq_zero fun k hk => ?_
              have hq'a : q' ≠ a := Finset.ne_of_mem_erase hq'
              have hka : k ≠ a := Finset.ne_of_mem_erase hk
              have hnot : ¬ (h a = h k + h q' - h a) := fun he =>
                hdisj (h a) ⟨a, rfl⟩ ⟨a, q', k, hq'a.symm, hka.symm, he⟩
              simp [hnot, Ne.symm hka]
            · simp only [hpa, ↓reduceIte]
              rw [Finset.sum_eq_single a]
              · rw [Finset.sum_eq_single a]
                · have hnot : ¬ (a = p ∧ h a = h a + h a - h p) := fun h => hpa h.1.symm
                  simp only [hnot, ↓reduceIte, and_self, hre_mul_sq, β_kq, div_pow,
                    Real.sq_sqrt (by linarith : 0 ≤ 2 * (1 - c0))]
                  field_simp [ne_of_gt h1mc0_pos]
                · intro k _ hka; simp [Ne.symm hpa, Ne.symm hka]
                · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hpa, Finset.mem_univ a⟩) hnot
              · intro q' _ hq'a
                refine Finset.sum_eq_zero fun k _ => ?_
                simp [Ne.symm hpa, show h a ≠ h q' from fun he => hq'a (isB3Set_injective hB3 he).symm]
              · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hpa, Finset.mem_univ a⟩) hnot
          simp_rw [hinner]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          simp only [↓reduceIte, zero_add]
          have hsum_er : ∑ x ∈ Finset.univ.erase a, (if x = a then (0 : ℝ) else 2 * α ^ 2 / (1 - c0)) =
              ((r : ℝ) - 1) * (2 * α ^ 2 / (1 - c0)) := by
            have : ∑ x ∈ Finset.univ.erase a, (if x = a then (0 : ℝ) else 2 * α ^ 2 / (1 - c0)) =
                ∑ _x ∈ Finset.univ.erase a, (2 * α ^ 2 / (1 - c0)) :=
              Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
            rw [this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ r)]
            push_cast; rfl
          rw [hsum_er]; dsimp only [c0r]; ring
        rw [hR1_t0]
        simp only [q_s, w_s, show isInH (h a) from ⟨a, rfl⟩, ↓reduceIte, star_one, mul_one,
          Complex.ofReal_re]
        have heq0 : a0 + a0 - (2 * α + η + c0r) = 0 := by
          dsimp only [a0, η, b0, δ]; field_simp [ne_of_gt hr_pos]; ring
        linarith
      · -- Type-1 mode (a, h q) (a ≠ q): b0 + wb - c1r = 0
        have hne_ha : h q ≠ h a := fun he => haq (isB3Set_injective hB3 he).symm
        have hR1_t1 : (∑ p : Fin r, ∑ q' ∈ Finset.univ.erase p, ∑ k ∈ Finset.univ.erase p,
            (if a = p ∧ h q = h k + h q' - h p then ((Real.sqrt (β_kq k q') : ℝ) : ℂ)
             else if a = k ∧ h q = h q' then (((2 * α / Real.sqrt (β_kq k q') : ℝ)) : ℂ) else 0) *
            star (if a = p ∧ h q = h k + h q' - h p then ((Real.sqrt (β_kq k q') : ℝ) : ℂ)
             else if a = k ∧ h q = h q' then (((2 * α / Real.sqrt (β_kq k q') : ℝ)) : ℂ) else 0)).re =
            c1r := by
          rw [Complex.re_sum]
          have hinner : ∀ p : Fin r,
              (∑ q' ∈ Finset.univ.erase p, ∑ k ∈ Finset.univ.erase p,
                (if a = p ∧ h q = h k + h q' - h p then ((Real.sqrt (β_kq k q') : ℝ) : ℂ)
                 else if a = k ∧ h q = h q' then (((2 * α / Real.sqrt (β_kq k q') : ℝ)) : ℂ) else 0) *
                star (if a = p ∧ h q = h k + h q' - h p then ((Real.sqrt (β_kq k q') : ℝ) : ℂ)
                 else if a = k ∧ h q = h q' then (((2 * α / Real.sqrt (β_kq k q') : ℝ)) : ℂ) else 0)).re =
              if p = a ∨ p = q then 0 else 4 * α ^ 2 / (1 - c0) := by
            intro p
            by_cases hp : p = a ∨ p = q
            · simp only [hp, ↓reduceIte]
              rw [Complex.re_sum]
              refine Finset.sum_eq_zero fun q' hq' => ?_
              rw [Complex.re_sum]
              refine Finset.sum_eq_zero fun k hk => ?_
              have hq'p : q' ≠ p := Finset.ne_of_mem_erase hq'
              have hkp : k ≠ p := Finset.ne_of_mem_erase hk
              have hnot : ¬ (h q = h k + h q' - h p) := fun he =>
                hdisj (h q) ⟨q, rfl⟩ ⟨p, q', k, hq'p.symm, hkp.symm, he⟩
              rcases hp with rfl | rfl
              · simp [hnot, Ne.symm hkp]
              · simp [hnot, show h p ≠ h q' from fun he => hq'p (isB3Set_injective hB3 he).symm]
            · push Not at hp
              simp only [hp.1, hp.2, or_self, ↓reduceIte]
              rw [Finset.sum_eq_single q]
              · rw [Finset.sum_eq_single a]
                · simp only [Ne.symm hp.1, false_and, ↓reduceIte, and_self, hre_mul_sq, β_kq, haq,
                    div_pow, Real.sq_sqrt (le_of_lt h1mc0_pos)]
                  ring
                · intro k _ hka; simp [Ne.symm hp.1, Ne.symm hka]
                · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hp.1, Finset.mem_univ a⟩) hnot
              · intro q' _ hq'q
                refine Finset.sum_eq_zero fun k _ => ?_
                simp [Ne.symm hp.1, show h q ≠ h q' from fun he => hq'q (isB3Set_injective hB3 he).symm]
              · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hp.2, Finset.mem_univ q⟩) hnot
          simp_rw [hinner]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm haq, Finset.mem_univ q⟩)]
          simp only [true_or, or_true, ↓reduceIte, zero_add]
          have hsum_er : ∑ x ∈ (Finset.univ.erase a).erase q,
              (if x = a ∨ x = q then (0 : ℝ) else 4 * α ^ 2 / (1 - c0)) =
              ((r : ℝ) - 2) * (4 * α ^ 2 / (1 - c0)) := by
            have : ∑ x ∈ (Finset.univ.erase a).erase q,
                (if x = a ∨ x = q then (0 : ℝ) else 4 * α ^ 2 / (1 - c0)) =
                ∑ _x ∈ (Finset.univ.erase a).erase q, (4 * α ^ 2 / (1 - c0)) :=
              Finset.sum_congr rfl fun x hx => by
                have hxq := Finset.ne_of_mem_erase hx
                have hxa := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
                simp [hxa, hxq]
            rw [this, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm haq, Finset.mem_univ q⟩),
              Finset.card_erase_of_mem (Finset.mem_univ a),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hcast : ((r - 1 - 1 : ℕ) : ℝ) = (r : ℝ) - 2 := by
              rw [Nat.cast_sub (by omega : 1 ≤ r - 1), Nat.cast_sub (by omega : 1 ≤ r)]
              push_cast; ring
            rw [hcast]
          rw [hsum_er]; dsimp only [c1r]; ring
        rw [hR1_t1]
        simp only [q_s, w_s, show isInH (h q) from ⟨q, rfl⟩, hne_ha, ↓reduceIte, zero_mul,
          mul_zero, Complex.zero_re, zero_add]
        have heq0 : b0 + wb - c1r = 0 := by dsimp only [wb]; ring
        linarith
    · -- Type-2 mode (c ∉ H): u0 = 0, vt gives 2 α
      have hne_ha : c ≠ h a := fun he => hH ⟨a, he⟩
      have hvt_1 : (∑ t ∈ Finset.univ.erase (0 : G),
          (if c = h a + t ∧ ¬ isInH c then (1 : ℂ) else 0) *
          star (if c = h a + t ∧ ¬ isInH c then 1 else 0)) = 1 := by
        rw [Finset.sum_eq_single (c - h a)]
        · have h1 : c = h a + (c - h a) := by abel
          rw [if_pos ⟨h1, hH⟩]; simp
        · intro t _ hne_t
          have hnot : c ≠ h a + t := fun he => hne_t (by rw [he]; abel)
          simp [hnot]
        · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hne_ha, Finset.mem_univ _⟩) hnot
      rw [hvt_1]
      simp only [hne_ha, ↓reduceIte, zero_mul, mul_zero, Complex.zero_re, zero_add, mul_one,
        Complex.ofReal_re, w_s, hH]
      by_cases hsp : isSp c
      · by_cases hpar : isParent a c
        · -- Special Type-2 mode with parent p = a: R1 contributes 2 (1 - c0)
          rcases hpar with ⟨q0, k0, haq0, hak0, hc_eq⟩
          have hR1_sp : (∑ p : Fin r, ∑ q ∈ Finset.univ.erase p, ∑ k ∈ Finset.univ.erase p,
              (if a = p ∧ c = h k + h q - h p then ((Real.sqrt (β_kq k q) : ℝ) : ℂ)
               else if a = k ∧ c = h q then (((2 * α / Real.sqrt (β_kq k q) : ℝ)) : ℂ) else 0) *
              star (if a = p ∧ c = h k + h q - h p then ((Real.sqrt (β_kq k q) : ℝ) : ℂ)
               else if a = k ∧ c = h q then (((2 * α / Real.sqrt (β_kq k q) : ℝ)) : ℂ) else 0)).re =
              2 * (1 - c0) := by
            have hnotH : ∀ q : Fin r, c ≠ h q := fun q he => hH ⟨q, he⟩
            rw [Finset.sum_eq_single a]
            · by_cases hkq : k0 = q0
              · -- Single triple (a, q0, q0) with β_{q0, q0} = 2 (1 - c0)
                subst hkq
                rw [Finset.sum_eq_single k0]
                · rw [Finset.sum_eq_single k0]
                  · simp only [hc_eq, and_self, ↓reduceIte, hre_mul_sq, β_kq,
                      Real.sq_sqrt (by linarith : 0 ≤ 2 * (1 - c0))]
                  · intro k hk hkk0
                    have hka : k ≠ a := Finset.ne_of_mem_erase hk
                    have hne_c : c ≠ h k + h k0 - h a := by
                      intro he
                      have hu := (isB3Set_sp_unique hB3 hak0 haq0 hka.symm haq0 (hc_eq.symm.trans he)).2
                      rcases hu with ⟨h1, _⟩ | ⟨_, h2⟩
                      · exact hkk0 h1.symm
                      · exact hkk0 h2.symm
                    simp [hne_c, hnotH]
                  · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hak0, Finset.mem_univ k0⟩) hnot
                · intro q hq hqk0
                  refine Finset.sum_eq_zero fun k hk => ?_
                  have hqa : q ≠ a := Finset.ne_of_mem_erase hq
                  have hka : k ≠ a := Finset.ne_of_mem_erase hk
                  have hne_c : c ≠ h k + h q - h a := by
                    intro he
                    have hu := (isB3Set_sp_unique hB3 hak0 haq0 hka.symm hqa.symm (hc_eq.symm.trans he)).2
                    rcases hu with ⟨_, h2⟩ | ⟨h1, _⟩
                    · exact hqk0 h2.symm
                    · exact hqk0 h1.symm
                  simp [hne_c, hnotH]
                · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm haq0, Finset.mem_univ k0⟩) hnot
              · -- Two triples (a, q0, k0) and (a, k0, q0), each with β = 1 - c0
                rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm haq0, Finset.mem_univ q0⟩),
                    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hkq, Finset.mem_erase.mpr ⟨Ne.symm hak0, Finset.mem_univ k0⟩⟩)]
                have ht1 : (∑ k ∈ Finset.univ.erase a,
                    (if a = a ∧ c = h k + h q0 - h a then ((Real.sqrt (β_kq k q0) : ℝ) : ℂ)
                     else if a = k ∧ c = h q0 then (((2 * α / Real.sqrt (β_kq k q0) : ℝ)) : ℂ) else 0) *
                    star (if a = a ∧ c = h k + h q0 - h a then ((Real.sqrt (β_kq k q0) : ℝ) : ℂ)
                     else if a = k ∧ c = h q0 then (((2 * α / Real.sqrt (β_kq k q0) : ℝ)) : ℂ) else 0)) =
                    ((1 - c0 : ℝ) : ℂ) := by
                  rw [Finset.sum_eq_single k0]
                  · simp only [hc_eq, and_self, ↓reduceIte, β_kq, hkq, Complex.star_def,
                      Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt h1mc0_pos)]
                  · intro k hk hkk0
                    have hka : k ≠ a := Finset.ne_of_mem_erase hk
                    have hne_c : c ≠ h k + h q0 - h a := by
                      intro he
                      have hu := (isB3Set_sp_unique hB3 hak0 haq0 hka.symm haq0 (hc_eq.symm.trans he)).2
                      rcases hu with ⟨h1, _⟩ | ⟨h1, h2⟩
                      · exact hkk0 h1.symm
                      · exact hkq h1
                    simp [hne_c, hnotH]
                  · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hak0, Finset.mem_univ k0⟩) hnot
                have ht2 : (∑ k ∈ Finset.univ.erase a,
                    (if a = a ∧ c = h k + h k0 - h a then ((Real.sqrt (β_kq k k0) : ℝ) : ℂ)
                     else if a = k ∧ c = h k0 then (((2 * α / Real.sqrt (β_kq k k0) : ℝ)) : ℂ) else 0) *
                    star (if a = a ∧ c = h k + h k0 - h a then ((Real.sqrt (β_kq k k0) : ℝ) : ℂ)
                     else if a = k ∧ c = h k0 then (((2 * α / Real.sqrt (β_kq k k0) : ℝ)) : ℂ) else 0)) =
                    ((1 - c0 : ℝ) : ℂ) := by
                  rw [Finset.sum_eq_single q0]
                  · have hc_eq' : c = h q0 + h k0 - h a := by rw [hc_eq]; abel
                    simp only [hc_eq', and_self, ↓reduceIte, β_kq, Ne.symm hkq, Complex.star_def,
                      Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt h1mc0_pos)]
                  · intro k hk hkq0
                    have hka : k ≠ a := Finset.ne_of_mem_erase hk
                    have hne_c : c ≠ h k + h k0 - h a := by
                      intro he
                      have hu := (isB3Set_sp_unique hB3 hak0 haq0 hka.symm hak0 (hc_eq.symm.trans he)).2
                      rcases hu with ⟨h1, h2⟩ | ⟨_, h2⟩
                      · exact hkq h2.symm
                      · exact hkq0 h2.symm
                    simp [hne_c, hnotH]
                  · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm haq0, Finset.mem_univ q0⟩) hnot
                have ht3 : (∑ q ∈ ((Finset.univ.erase a).erase q0).erase k0, ∑ k ∈ Finset.univ.erase a,
                    (if a = a ∧ c = h k + h q - h a then ((Real.sqrt (β_kq k q) : ℝ) : ℂ)
                     else if a = k ∧ c = h q then (((2 * α / Real.sqrt (β_kq k q) : ℝ)) : ℂ) else 0) *
                    star (if a = a ∧ c = h k + h q - h a then ((Real.sqrt (β_kq k q) : ℝ) : ℂ)
                     else if a = k ∧ c = h q then (((2 * α / Real.sqrt (β_kq k q) : ℝ)) : ℂ) else 0)) = 0 := by
                  refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun k hk => ?_
                  have hqk0 := Finset.ne_of_mem_erase hq
                  have hqq0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)
                  have hqa := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
                  have hka := Finset.ne_of_mem_erase hk
                  have hne_c : c ≠ h k + h q - h a := by
                    intro he
                    have hu := (isB3Set_sp_unique hB3 hak0 haq0 hka.symm hqa.symm (hc_eq.symm.trans he)).2
                    rcases hu with ⟨_, h2⟩ | ⟨h1, _⟩
                    · exact hqq0 h2.symm
                    · exact hqk0 h1.symm
                  simp [hne_c, hnotH]
                rw [ht1, ht2, ht3, add_zero]
                simp only [Complex.add_re, Complex.ofReal_re]; ring
            · intro p _ hpa
              refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun k _ => ?_
              simp [Ne.symm hpa, hnotH]
            · intro hnot; exact absurd (Finset.mem_univ a) hnot
          rw [hR1_sp]
          simp only [q_s, hH, hsp, show isParent a c from ⟨q0, k0, haq0, hak0, hc_eq⟩, ↓reduceIte,
            Complex.ofReal_re, Complex.mul_re, Complex.one_re, Complex.one_im, mul_one, mul_zero, sub_zero]
          have heq0 : (1 - ((r : ℝ) - 1) * α) + (1 - ((r : ℝ) - 1) * α) - (2 * α + 2 * (1 - c0)) = 0 := by
            dsimp only [α]; field_simp [ne_of_gt hr_pos]; ring
          linarith
        · -- Special Type-2 mode with parent p ≠ a: R1 contributes 0, q_s = α
          have hR1_0 : (∑ p : Fin r, ∑ q ∈ Finset.univ.erase p, ∑ k ∈ Finset.univ.erase p,
              (if a = p ∧ c = h k + h q - h p then ((Real.sqrt (β_kq k q) : ℝ) : ℂ)
               else if a = k ∧ c = h q then (((2 * α / Real.sqrt (β_kq k q) : ℝ)) : ℂ) else 0) *
              star (if a = p ∧ c = h k + h q - h p then ((Real.sqrt (β_kq k q) : ℝ) : ℂ)
               else if a = k ∧ c = h q then (((2 * α / Real.sqrt (β_kq k q) : ℝ)) : ℂ) else 0)) = 0 := by
            refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun k hk => ?_
            have hnotH : c ≠ h q := fun he => hH ⟨q, he⟩
            have hnotP : ¬ (a = p ∧ c = h k + h q - h p) := by
              rintro ⟨rfl, he⟩
              exact hpar ⟨q, k, (Finset.ne_of_mem_erase hq).symm, (Finset.ne_of_mem_erase hk).symm, he⟩
            simp [hnotP, hnotH]
          rw [hR1_0, Complex.zero_re, add_zero]
          simp only [q_s, hH, hsp, hpar, ↓reduceIte, Complex.ofReal_re, Complex.mul_re, Complex.one_re,
            Complex.one_im, mul_one, mul_zero, sub_zero]; linarith
      · -- Ordinary Type-2 mode (c ∉ H ∪ M_sp): R1 contributes 0, q_s = 1/r > α
        have hR1_0 : (∑ p : Fin r, ∑ q ∈ Finset.univ.erase p, ∑ k ∈ Finset.univ.erase p,
            (if a = p ∧ c = h k + h q - h p then ((Real.sqrt (β_kq k q) : ℝ) : ℂ)
             else if a = k ∧ c = h q then (((2 * α / Real.sqrt (β_kq k q) : ℝ)) : ℂ) else 0) *
            star (if a = p ∧ c = h k + h q - h p then ((Real.sqrt (β_kq k q) : ℝ) : ℂ)
             else if a = k ∧ c = h q then (((2 * α / Real.sqrt (β_kq k q) : ℝ)) : ℂ) else 0)) = 0 := by
          refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun k hk => ?_
          have hnotH : c ≠ h q := fun he => hH ⟨q, he⟩
          have hnotP : ¬ (a = p ∧ c = h k + h q - h p) := by
            rintro ⟨rfl, he⟩
            exact hsp ⟨a, q, k, (Finset.ne_of_mem_erase hq).symm, (Finset.ne_of_mem_erase hk).symm, he⟩
          simp [hnotP, hnotH]
        rw [hR1_0, Complex.zero_re, add_zero]
        simp only [q_s, hH, hsp, ↓reduceIte, Complex.ofReal_re, Complex.mul_re, Complex.one_re,
          Complex.one_im, mul_one, mul_zero, sub_zero]; linarith
  -- Scale by 1/d and conjugate back by I_r ⊗ F_G to apply Lemma 1
  let FG : Matrix G G ℂ := Matrix.of fun x c => (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * χ c x
  let UF : Matrix (Fin r × G) (Fin r × G) ℂ := kron (1 : Matrix (Fin r) (Fin r) ℂ) FG
  let invD : ℂ := (((d : ℝ)⁻¹ : ℝ) : ℂ)
  have hinvD_nn : (0 : ℂ) ≤ invD := Complex.zero_le_real.mpr (by positivity)
  let QF : Matrix (Fin r × G) (Fin r × G) ℂ := invD • QF_s
  let WF : Matrix (Fin r × G) (Fin r × G) ℂ := invD • WF_s
  let P1F : Matrix (Fin r × G) (Fin r × G) ℂ := invD • (P1_core + D1)
  let R1F : Matrix (Fin r × G) (Fin r × G) ℂ := invD • R1_s
  let R2F : Matrix (Fin r × G) (Fin r × G) ℂ := invD • R2_s
  have hP1F_psd : P1F.PosSemidef := by
    have hcore : P1_core.PosSemidef :=
      ((ketbra_posSemidef u0).smul (Complex.zero_le_real.mpr (by linarith))).add
        ((posSemidef_sum (Finset.univ.erase (0 : G)) _ fun t _ => ketbra_posSemidef (vt t)).smul (Complex.zero_le_real.mpr (by linarith)))
    exact (hcore.add hD1_psd).smul hinvD_nn
  have hR1F_psd : R1F.PosSemidef :=
    (posSemidef_sum Finset.univ _ fun p _ => posSemidef_sum (Finset.univ.erase p) _ fun q _ =>
      posSemidef_sum (Finset.univ.erase p) _ fun k _ => ketbra_posSemidef (vR1 p q k)).smul hinvD_nn
  have hR2F_psd : R2F.PosSemidef :=
    ((posSemidef_sum Finset.univ _ fun j _ => posSemidef_sum (Finset.univ.erase j) _ fun k _ =>
      ketbra_posSemidef (vR2 j k)).smul (Complex.zero_le_real.mpr (by linarith))).smul hinvD_nn
  have hpt_smul : ∀ (s : ℂ) (M : Matrix (Fin r × G) (Fin r × G) ℂ),
      partialTransposeA (s • M) = s • partialTransposeA M := by
    intro s M; ext ⟨a, c⟩ ⟨b, c'⟩; simp [partialTransposeA]
  have hplusF : QF + WF = P1F + partialTransposeA R1F := by
    dsimp only [QF, WF, P1F, R1F]
    rw [hpt_smul, ← smul_add, ← smul_add]
    congr 1; dsimp only [D1]; abel
  have hminusF : QF - WF = 0 + partialTransposeA R2F := by
    dsimp only [QF, WF, R2F]
    rw [zero_add, hpt_smul, ← smul_sub, hminus_s]
  let W : Matrix (Fin r × G) (Fin r × G) ℂ := UF * WF * UFᴴ
  let Q : Matrix (Fin r × G) (Fin r × G) ℂ := UF * QF * UFᴴ
  let P1 : Matrix (Fin r × G) (Fin r × G) ℂ := UF * P1F * UFᴴ
  let R1 : Matrix (Fin r × G) (Fin r × G) ℂ := UF * R1F * UFᴴ
  let R2 : Matrix (Fin r × G) (Fin r × G) ℂ := UF * R2F * UFᴴ
  have hP1_psd : P1.PosSemidef := by simpa [P1] using hP1F_psd.mul_mul_conjTranspose_same UF
  have hR1_psd : R1.PosSemidef := by simpa [R1] using hR1F_psd.mul_mul_conjTranspose_same UF
  have hR2_psd : R2.PosSemidef := by simpa [R2] using hR2F_psd.mul_mul_conjTranspose_same UF
  have hplus : Q + W = P1 + partialTransposeA R1 := by
    dsimp only [Q, W, P1, R1, UF]
    rw [kron_conjTranspose, Matrix.conjTranspose_one, partialTransposeA_conj_kron_one FG R1F]
    calc kron 1 FG * QF * kron 1 FGᴴ + kron 1 FG * WF * kron 1 FGᴴ
        = kron 1 FG * (QF + WF) * kron 1 FGᴴ := by rw [Matrix.mul_add, Matrix.add_mul]
      _ = kron 1 FG * (P1F + partialTransposeA R1F) * kron 1 FGᴴ := by rw [hplusF]
      _ = kron 1 FG * P1F * kron 1 FGᴴ + kron 1 FG * partialTransposeA R1F * kron 1 FGᴴ := by
          rw [Matrix.mul_add, Matrix.add_mul]
  have hminus : Q - W = 0 + partialTransposeA R2 := by
    dsimp only [Q, W, R2, UF]
    rw [kron_conjTranspose, Matrix.conjTranspose_one, partialTransposeA_conj_kron_one FG R2F, zero_add]
    calc kron 1 FG * QF * kron 1 FGᴴ - kron 1 FG * WF * kron 1 FGᴴ
        = kron 1 FG * (QF - WF) * kron 1 FGᴴ := by rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = kron 1 FG * (0 + partialTransposeA R2F) * kron 1 FGᴴ := by rw [hminusF]
      _ = kron 1 FG * partialTransposeA R2F * kron 1 FGᴴ := by rw [zero_add]
  -- Verify Q satisfies the sub-unital bound via Lemma 1(b)
  have hQ_sub : ∀ (CA : Matrix (Fin r) (Fin r) ℂ) (CB : Matrix G G ℂ),
      CA.PosSemidef → (∀ j, (CA j j).re ≤ 1) →
      CB.PosSemidef → (∀ x, (CB x x).re ≤ 1) →
      (Q * kron CA CB).trace.re ≤ 1 := by
    intro CA CB hCA_psd hCA_sub hCB_psd hCB_sub
    have hq_nn : ∀ (j : Fin r) (c : G), 0 ≤ (d : ℝ)⁻¹ * q_s j c := by
      intro j c
      apply mul_nonneg (by positivity)
      dsimp only [q_s]
      split_ifs
      · linarith
      · linarith
      · have : ((r : ℝ) - 1) * α < 1 := by
          dsimp only [α]
          rw [mul_div_assoc', div_lt_iff₀ hr_pos]; nlinarith
        linarith
      · linarith
      · positivity
    have hq_sum : ∀ c : G, ∑ j : Fin r, (d : ℝ)⁻¹ * q_s j c ≤ (Fintype.card G : ℝ)⁻¹ := by
      intro c
      rw [← Finset.mul_sum]
      suffices h1 : ∑ j : Fin r, q_s j c = 1 by rw [h1, mul_one]
      by_cases hH : isInH c
      · rcases hH with ⟨l, rfl⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
        have h1 : q_s l (h l) = a0 := by simp [q_s, show isInH (h l) from ⟨l, rfl⟩]
        have h2 : ∑ j ∈ Finset.univ.erase l, q_s j (h l) = ((r : ℝ) - 1) * b0 := by
          have : ∑ j ∈ Finset.univ.erase l, q_s j (h l) = ∑ _j ∈ Finset.univ.erase l, b0 :=
            Finset.sum_congr rfl fun j hj => by
              simp [q_s, show isInH (h l) from ⟨l, rfl⟩,
                show h l ≠ h j from fun he => (Finset.ne_of_mem_erase hj) (isB3Set_injective hB3 he).symm]
          rw [this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ l),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ r)]
          push_cast; rfl
        rw [h1, h2]; dsimp only [a0, b0]; field_simp [ne_of_gt hr_pos]; ring
      · by_cases hsp : isSp c
        · rcases hsp with ⟨p, hp⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
          have h1 : q_s p c = 1 - ((r : ℝ) - 1) * α := by
            simp [q_s, hH, show isSp c from ⟨p, hp⟩, hp]
          have h2 : ∑ j ∈ Finset.univ.erase p, q_s j c = ((r : ℝ) - 1) * α := by
            have : ∑ j ∈ Finset.univ.erase p, q_s j c = ∑ _j ∈ Finset.univ.erase p, α :=
              Finset.sum_congr rfl fun j hj => by
                have hnot : ¬ isParent j c := fun hjp =>
                  (Finset.ne_of_mem_erase hj) (hparent_uniq c j p hjp hp)
                simp [q_s, hH, show isSp c from ⟨p, hp⟩, hnot]
            rw [this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ p),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ r)]
            push_cast; rfl
          rw [h1, h2]; ring
        · have : ∑ j : Fin r, q_s j c = ∑ _j : Fin r, (r : ℝ)⁻¹ :=
            Finset.sum_congr rfl fun j _ => by simp [q_s, hH, hsp]
          rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_inv_cancel₀ (ne_of_gt hr_pos)]
    have hlem := lem_wq_extreme_envelope (G := G) (r := r) (by omega) χ
      hχ_mul hχ_neg hχ_zero hχ_orth h (isB3Set_injective hB3)
      (fun j c => (d : ℝ)⁻¹ * q_s j c) ((d : ℝ)⁻¹ * α)
      hq_nn hq_sum (by positivity)
      (by
        rw [mul_inv, mul_comm ((r : ℝ)⁻¹)]
        exact mul_le_mul_of_nonneg_left (le_of_lt hα_lt) (by positivity))
      CA CB hCA_psd hCA_sub hCB_psd hCB_sub
    have hQF_eq : QF = Matrix.of fun ⟨j, c⟩ ⟨k, c'⟩ =>
        if j = k then (if c = c' then (((d : ℝ)⁻¹ * q_s j c : ℝ) : ℂ) else 0)
        else (if c' = c + h k - h j then (((d : ℝ)⁻¹ * α : ℝ) : ℂ) else 0) := by
      ext ⟨j, c⟩ ⟨k, c'⟩
      simp only [QF, QF_s, invD, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      split_ifs <;> simp [Complex.ofReal_mul]
    have hQeq : Q = kron (1 : Matrix (Fin r) (Fin r) ℂ) FG *
        (Matrix.of fun ⟨j, c⟩ ⟨k, c'⟩ =>
          if j = k then (if c = c' then (((d : ℝ)⁻¹ * q_s j c : ℝ) : ℂ) else 0)
          else (if c' = c + h k - h j then (((d : ℝ)⁻¹ * α : ℝ) : ℂ) else 0)) *
        kron (1 : Matrix (Fin r) (Fin r) ℂ) FGᴴ := by
      dsimp only [Q, UF]; rw [kron_conjTranspose, Matrix.conjTranspose_one, hQF_eq]
    rw [hQeq]; exact hlem
  -- Existence of a finite LO decomposition of diagUnitary (fun j x => χ (h j) x)
  have hne : ∃ (k : ℕ) (a : Fin k → ℝ)
      (M : Fin k → Matrix ((Fin r × Fin r) × (G × G)) ((Fin r × Fin r) × (G × G)) ℂ),
      (∀ i, IsSignedLO (M i)) ∧
      choiMat (diagUnitary fun (j : Fin r) (x : G) => χ (h j) x) = ∑ i, (a i : ℂ) • M i := by
    let P : Fin r → Matrix (Fin r) (Fin r) ℂ := fun j =>
      Matrix.diagonal fun a => if a = j then 1 else 0
    let V : Fin r → Matrix G G ℂ := fun j => Matrix.diagonal fun x => χ (h j) x
    have hU_eq : diagUnitary (fun (j : Fin r) (x : G) => χ (h j) x) = controlledUnitary P V := by
      ext ⟨a, x⟩ ⟨a', x'⟩
      simp only [diagUnitary, controlledUnitary, Matrix.diagonal_apply, Matrix.sum_apply,
        kron, Matrix.of_apply, P, V]
      by_cases hEq : (a, x) = (a', x')
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single a]
        · simp
        · intro j _ hja; simp [Ne.symm hja]
        · intro hnot; exact absurd (Finset.mem_univ a) hnot
      · simp only [hEq, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases ha : a = a'
        · have hx : x ≠ x' := fun hx => hEq (Prod.ext ha hx)
          simp [hx]
        · simp [ha]
    rw [hU_eq]
    exact exists_lo_decomp_of_controlled P V
      ⟨fun j => by
         ext a a'
         by_cases ha : a = a'
         · subst ha; by_cases haj : a = j <;> simp [P, haj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
         · simp [P, ha, Ne.symm ha, Matrix.conjTranspose_apply, Matrix.diagonal_apply],
       fun j k => by
         ext a a'
         simp only [P, Matrix.mul_apply, Matrix.diagonal_apply]
         by_cases hjk : j = k
         · subst hjk; simp only [↓reduceIte]
           by_cases ha : a = a'
           · subst ha
             rw [Finset.sum_eq_single a]
             · by_cases haj : a = j <;> simp [haj]
             · intro b _ hba; simp [Ne.symm hba]
             · intro hnot; exact absurd (Finset.mem_univ a) hnot
           · simp only [Matrix.diagonal_apply, ha, ↓reduceIte]
             refine Finset.sum_eq_zero fun b _ => ?_
             by_cases hab : a = b
             · subst hab; simp [ha]
             · simp [hab]
         · simp only [hjk, ↓reduceIte, Matrix.zero_apply]
           refine Finset.sum_eq_zero fun b _ => ?_
           by_cases hab : a = b
           · subst hab
             by_cases haj : a = j
             · subst haj; simp [hjk]
             · simp [haj]
           · simp [hab],
       by
         ext a a'
         simp only [P, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
         by_cases ha : a = a'
         · subst ha
           rw [Finset.sum_eq_single a]
           · simp
           · intro j _ hja; simp [Ne.symm hja]
           · intro hnot; exact absurd (Finset.mem_univ a) hnot
         · simp [ha]⟩
      (fun j => by
        ext x x'
        simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hxx : x = x'
        · subst hxx
          rw [Finset.sum_eq_single x]
          · simp only [↓reduceIte]
            rw [← hχ_neg, ← hχ_mul, neg_add_cancel, hχ_zero]
          · intro y _ hyx; simp [hyx]
          · intro hnot; exact absurd (Finset.mem_univ x) hnot
        · simp only [hxx, ↓reduceIte]
          refine Finset.sum_eq_zero fun y _ => ?_
          by_cases hyx : y = x
          · subst hyx; simp [hxx]
          · simp [hyx])
  -- Apply Lemma 1(a) and evaluate Tr(W J_{U_r}) = r a0 + r(r-1) w0 = (2r - 1) + b3Excess r
  have hlb := lem_wq_gammaLO_ge (fun (j : Fin r) (x : G) => χ (h j) x)
    W Q P1 R1 0 R2 hP1_psd hR1_psd Matrix.PosSemidef.zero hR2_psd hplus hminus hQ_sub hne
  have heval : (W * ketbra (fun p : Fin r × G => χ (h p.1) p.2)).trace.re =
      (2 * (r : ℝ) - 1) + b3Excess r := by
    let uVec : Fin r × G → ℂ := fun p => χ (h p.1) p.2
    rw [trace_mul_ketbra]
    have hUFu : UFᴴ.mulVec uVec = fun ⟨j, c⟩ =>
        if c = h j then ((Real.sqrt (d : ℝ) : ℝ) : ℂ) else 0 := by
      ext ⟨j, c⟩
      simp only [Matrix.mulVec, dotProduct, UF, kron_conjTranspose, Matrix.conjTranspose_one,
        kron, Matrix.of_apply, Matrix.one_apply, Matrix.conjTranspose_apply, FG, uVec,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, one_mul, star_mul]
        have hpull : (∑ x : G, star (χ c x) * star (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * χ (h j) x) =
            (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) * ∑ x : G, χ (h j + -c) x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hχ_mul, hχ_neg]; ring
        rw [hpull, hχ_orth]
        by_cases hc : c = h j
        · subst hc
          simp only [add_neg_cancel, ↓reduceIte]
          have hsq : ((Real.sqrt (d : ℝ))⁻¹ : ℝ) * (d : ℝ) = Real.sqrt (d : ℝ) := by
            have hne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
            rw [inv_mul_eq_iff_eq_mul₀ hne, Real.mul_self_sqrt (le_of_lt hd_pos)]
          have hcard_eq : ((Fintype.card G : ℕ) : ℂ) = ((d : ℝ) : ℂ) := by dsimp only [d]; norm_cast
          rw [hcard_eq, ← Complex.ofReal_mul, hsq]
        · have hne0 : h j + -c ≠ 0 := fun h0 =>
            hc (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)).symm
          rw [if_neg hne0, mul_zero, if_neg hc]
      · intro k _ hkj
        exact Finset.sum_eq_zero fun x _ => by simp [hkj]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    have hquad : star uVec ⬝ᵥ W.mulVec uVec = star (UFᴴ.mulVec uVec) ⬝ᵥ WF.mulVec (UFᴴ.mulVec uVec) := by
      have hstar : star uVec ᵥ* UF = star (UFᴴ.mulVec uVec) := by
        ext p
        simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
          Pi.star_apply, star_sum, star_mul, star_star, mul_comm]
      dsimp only [W]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hstar]
    rw [hquad, hUFu]
    simp only [dotProduct, Matrix.mulVec, WF, WF_s, invD, Matrix.smul_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Pi.star_apply, smul_eq_mul]
    have hsqd : (((Real.sqrt (d : ℝ) : ℝ) : ℂ)) * (((d : ℝ)⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (d : ℝ) : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have : Real.sqrt (d : ℝ) * (d : ℝ)⁻¹ * Real.sqrt (d : ℝ) = 1 := by
        rw [mul_right_comm, Real.mul_self_sqrt (le_of_lt hd_pos), mul_inv_cancel₀ (ne_of_gt hd_pos)]
      rw [this, Complex.ofReal_one]
    have hsum_val : (∑ j : Fin r, ∑ c : G,
        star (if c = h j then ((Real.sqrt (d : ℝ) : ℝ) : ℂ) else 0) *
        ∑ k : Fin r, ∑ c' : G,
          (((d : ℝ)⁻¹ : ℝ) : ℂ) *
            (if j = k then if c = c' then (w_s j c : ℂ) else 0
             else if c' = c + h k - h j then if c = h j then (w0 : ℂ) else (α : ℂ) else 0) *
          (if c' = h k then ((Real.sqrt (d : ℝ) : ℝ) : ℂ) else 0)) =
        (((r : ℝ) * a0 + (r : ℝ) * ((r : ℝ) - 1) * w0 : ℝ) : ℂ) := by
      have hinner : ∀ j : Fin r,
          (∑ c : G, star (if c = h j then ((Real.sqrt (d : ℝ) : ℝ) : ℂ) else 0) *
            ∑ k : Fin r, ∑ c' : G,
              (((d : ℝ)⁻¹ : ℝ) : ℂ) *
                (if j = k then if c = c' then (w_s j c : ℂ) else 0
                 else if c' = c + h k - h j then if c = h j then (w0 : ℂ) else (α : ℂ) else 0) *
              (if c' = h k then ((Real.sqrt (d : ℝ) : ℝ) : ℂ) else 0)) =
          ((a0 + ((r : ℝ) - 1) * w0 : ℝ) : ℂ) := by
        intro j
        rw [Finset.sum_eq_single (h j)]
        · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have hdiag_j : (∑ c' : G, (((d : ℝ)⁻¹ : ℝ) : ℂ) *
              (if j = j then if h j = c' then (w_s j (h j) : ℂ) else 0
               else if c' = h j + h j - h j then (w0 : ℂ) else 0) *
              (if c' = h j then ((Real.sqrt (d : ℝ) : ℝ) : ℂ) else 0)) =
              (((d : ℝ)⁻¹ : ℝ) : ℂ) * (a0 : ℂ) * ((Real.sqrt (d : ℝ) : ℝ) : ℂ) := by
            rw [Finset.sum_eq_single (h j)]
            · simp [w_s, show isInH (h j) from ⟨j, rfl⟩]
            · intro c' _ hc'; simp [hc']
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          have hoff_j : (∑ k ∈ Finset.univ.erase j, ∑ c' : G, (((d : ℝ)⁻¹ : ℝ) : ℂ) *
              (if j = k then if h j = c' then (w_s j (h j) : ℂ) else 0
               else if c' = h j + h k - h j then (w0 : ℂ) else 0) *
              (if c' = h k then ((Real.sqrt (d : ℝ) : ℝ) : ℂ) else 0)) =
              (((r : ℝ) - 1 : ℝ) : ℂ) * ((((d : ℝ)⁻¹ : ℝ) : ℂ) * (w0 : ℂ) * ((Real.sqrt (d : ℝ) : ℝ) : ℂ)) := by
            have hterm_k : ∀ k ∈ Finset.univ.erase j,
                (∑ c' : G, (((d : ℝ)⁻¹ : ℝ) : ℂ) *
                  (if j = k then if h j = c' then (w_s j (h j) : ℂ) else 0
                   else if c' = h j + h k - h j then (w0 : ℂ) else 0) *
                  (if c' = h k then ((Real.sqrt (d : ℝ) : ℝ) : ℂ) else 0)) =
                (((d : ℝ)⁻¹ : ℝ) : ℂ) * (w0 : ℂ) * ((Real.sqrt (d : ℝ) : ℝ) : ℂ) := by
              intro k hk
              have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
              rw [Finset.sum_eq_single (h k)]
              · have heq : h k = h j + h k - h j := by abel
                rw [if_neg hjk, if_pos heq, if_pos rfl]
              · intro c' _ hc'; simp [hc']
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            rw [Finset.sum_congr rfl hterm_k, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ r)]
            push_cast; rfl
          rw [hdiag_j, hoff_j, mul_add]
          push_cast
          have hsqd' : ((Real.sqrt (d : ℝ) : ℂ) * ((d : ℝ)⁻¹ : ℂ) * (Real.sqrt (d : ℝ) : ℂ)) = 1 := by
            simpa using hsqd
          linear_combination ((a0 : ℂ) + ((r : ℂ) - 1) * (w0 : ℂ)) * hsqd'
        · intro c _ hc; simp [hc]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [hsum_val, Complex.ofReal_re]
    -- Final algebraic identity: r * a0 + r * (r - 1) * w0 = (2r - 1) + b3Excess r
    have halg1 : (r : ℝ) * a0 + (r : ℝ) * ((r : ℝ) - 1) * w0 =
        (2 * (r : ℝ) - 1) + (((r : ℝ) - 1) / (r : ℝ) ^ 2) * (Br * c0 - Ar * c0 ^ 2 / (1 - c0)) := by
      dsimp only [a0, w0, η, b0, δ, c0r, c1r, α, Ar, Br]
      field_simp [ne_of_gt hr_pos, ne_of_gt h1mc0_pos]; ring
    have halg2 : Br * c0 - Ar * c0 ^ 2 / (1 - c0) = (Real.sqrt (Ar + Br) - Real.sqrt Ar) ^ 2 := by
      have hsq1 : (Real.sqrt (Ar + Br) - Real.sqrt Ar) ^ 2 =
          Ar + Br + Ar - 2 * Real.sqrt (Ar + Br) * Real.sqrt Ar := by
        nlinarith [Real.sq_sqrt (le_of_lt hAB_pos), Real.sq_sqrt (le_of_lt hAr_pos)]
      have h1mc0_div : 1 - c0 = Real.sqrt Ar / Real.sqrt (Ar + Br) := by
        rw [h1mc0_eq, Real.sqrt_div (le_of_lt hAr_pos) (Ar + Br)]
      have hc0_div : c0 = (Real.sqrt (Ar + Br) - Real.sqrt Ar) / Real.sqrt (Ar + Br) := by
        have hne : Real.sqrt (Ar + Br) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hAB_pos)
        rw [show c0 = 1 - (1 - c0) by ring, h1mc0_div]
        field_simp [hne]
      rw [hsq1, h1mc0_div, hc0_div]
      have hne1 : Real.sqrt (Ar + Br) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hAB_pos)
      have hne2 : Real.sqrt Ar ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hAr_pos)
      field_simp [hne1, hne2]
      nlinarith [Real.sq_sqrt (le_of_lt hAB_pos), Real.sq_sqrt (le_of_lt hAr_pos)]
    rw [halg1, halg2, hAB_eq]
    rfl
  rwa [heval] at hlb

/-- **Theorem 6 (Linear excess & asymptotic ratio):**
    1. For all `r ≥ 3`, `b3Excess r ≥ (9 - 4√5) * r - 1` (growing at least linearly in `r`).
    2. `((2r - 1) + b3Excess r) / (2r - 1) → 11/2 - 2√5 ≥ 1.027864` as `r → ∞`. -/
theorem thm_b3_linear_excess_and_ratio :
    (∀ r : ℕ, 3 ≤ r → (9 - 4 * Real.sqrt 5) * (r : ℝ) - 1 ≤ b3Excess r) ∧
    Filter.Tendsto (fun r : ℕ => ((2 * (r : ℝ) - 1) + b3Excess r) / (2 * (r : ℝ) - 1))
      Filter.atTop (nhds (11 / 2 - 2 * Real.sqrt 5)) ∧
    (1.027864 : ℝ) ≤ 11 / 2 - 2 * Real.sqrt 5 := by
  refine ⟨?_, ?_, ?_⟩
  · -- Linear excess lower bound for all r ≥ 3
    intro r hr
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
    have hA_pos : 0 < 4 * (r : ℝ) ^ 2 - 9 * (r : ℝ) + 3 := by nlinarith
    have hB_pos : 0 < 5 * (r : ℝ) ^ 2 - 10 * (r : ℝ) + 3 := by nlinarith
    -- Rationalize: √(5r² - 10r + 3) - √(4r² - 9r + 3) = (r² - r) / (√(5r²-10r+3) + √(4r²-9r+3))
    -- Note √(5r² - 10r + 3) ≤ √5 * r and √(4r² - 9r + 3) ≤ 2 * r!
    have hle5 : Real.sqrt (5 * (r : ℝ) ^ 2 - 10 * (r : ℝ) + 3) ≤ Real.sqrt 5 * (r : ℝ) := by
      have h5sq : Real.sqrt 5 * (r : ℝ) = Real.sqrt (5 * (r : ℝ) ^ 2) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (le_of_lt hr_pos)]
      rw [h5sq]
      apply Real.sqrt_le_sqrt; linarith [hr3]
    have hle4 : Real.sqrt (4 * (r : ℝ) ^ 2 - 9 * (r : ℝ) + 3) ≤ 2 * (r : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have hsum_pos : 0 < Real.sqrt (5 * (r : ℝ) ^ 2 - 10 * (r : ℝ) + 3) +
        Real.sqrt (4 * (r : ℝ) ^ 2 - 9 * (r : ℝ) + 3) :=
      add_pos (Real.sqrt_pos.mpr hB_pos) (Real.sqrt_pos.mpr hA_pos)
    have hrat : Real.sqrt (5 * (r : ℝ) ^ 2 - 10 * (r : ℝ) + 3) -
        Real.sqrt (4 * (r : ℝ) ^ 2 - 9 * (r : ℝ) + 3) =
        ((r : ℝ) ^ 2 - (r : ℝ)) /
          (Real.sqrt (5 * (r : ℝ) ^ 2 - 10 * (r : ℝ) + 3) +
           Real.sqrt (4 * (r : ℝ) ^ 2 - 9 * (r : ℝ) + 3)) := by
      rw [eq_div_iff (ne_of_gt hsum_pos)]
      nlinarith [Real.sq_sqrt (le_of_lt hB_pos), Real.sq_sqrt (le_of_lt hA_pos)]
    have hdiff_ge : ((r : ℝ) - 1) / (Real.sqrt 5 + 2) ≤
        Real.sqrt (5 * (r : ℝ) ^ 2 - 10 * (r : ℝ) + 3) -
        Real.sqrt (4 * (r : ℝ) ^ 2 - 9 * (r : ℝ) + 3) := by
      rw [hrat]
      have hden_le : Real.sqrt (5 * (r : ℝ) ^ 2 - 10 * (r : ℝ) + 3) +
          Real.sqrt (4 * (r : ℝ) ^ 2 - 9 * (r : ℝ) + 3) ≤ (Real.sqrt 5 + 2) * (r : ℝ) := by
        linarith
      rw [div_le_div_iff₀ (by positivity) hsum_pos]
      have hfac : ((r : ℝ) ^ 2 - (r : ℝ)) * (Real.sqrt 5 + 2) =
          ((r : ℝ) - 1) * ((Real.sqrt 5 + 2) * (r : ℝ)) := by ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_left hden_le (by linarith)
    have hinv_sq : (1 / (Real.sqrt 5 + 2)) ^ 2 = 9 - 4 * Real.sqrt 5 := by
      have h1 : (Real.sqrt 5 + 2) * (Real.sqrt 5 - 2) = 1 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      have h2 : 1 / (Real.sqrt 5 + 2) = Real.sqrt 5 - 2 := by
        rw [div_eq_iff (by positivity)]; linarith
      rw [h2]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    have hr1_nn : (0 : ℝ) ≤ (r : ℝ) - 1 := by linarith
    have hsq_ge : (9 - 4 * Real.sqrt 5) * ((r : ℝ) - 1) ^ 2 ≤
        (Real.sqrt (5 * (r : ℝ) ^ 2 - 10 * (r : ℝ) + 3) -
         Real.sqrt (4 * (r : ℝ) ^ 2 - 9 * (r : ℝ) + 3)) ^ 2 := by
      have h1 := pow_le_pow_left₀ (div_nonneg hr1_nn (by positivity)) hdiff_ge 2
      have h2 : (((r : ℝ) - 1) / (Real.sqrt 5 + 2)) ^ 2 = (9 - 4 * Real.sqrt 5) * ((r : ℝ) - 1) ^ 2 := by
        rw [div_eq_mul_one_div, mul_pow, hinv_sq, mul_comm]
      linarith
    have hb3_ge : (9 - 4 * Real.sqrt 5) * ((r : ℝ) - 1) ^ 3 / (r : ℝ) ^ 2 ≤ b3Excess r := by
      dsimp only [b3Excess]
      have hmul := mul_le_mul_of_nonneg_left hsq_ge (div_nonneg hr1_nn (sq_nonneg (r : ℝ)))
      have hrew : ((r : ℝ) - 1) / (r : ℝ) ^ 2 * ((9 - 4 * Real.sqrt 5) * ((r : ℝ) - 1) ^ 2) =
          (9 - 4 * Real.sqrt 5) * ((r : ℝ) - 1) ^ 3 / (r : ℝ) ^ 2 := by ring
      linarith
    have h9_pos : 0 < 9 - 4 * Real.sqrt 5 := by
      have : Real.sqrt 5 < 9 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have h9_lt : 9 - 4 * Real.sqrt 5 < 1 / 10 := by
      have : (2.23 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    have hpoly : (r : ℝ) - 3 ≤ ((r : ℝ) - 1) ^ 3 / (r : ℝ) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hr_pos)]; nlinarith
    have hlin : (9 - 4 * Real.sqrt 5) * ((r : ℝ) - 3) ≤
        (9 - 4 * Real.sqrt 5) * ((r : ℝ) - 1) ^ 3 / (r : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hpoly (le_of_lt h9_pos)
      linarith [show (9 - 4 * Real.sqrt 5) * (((r : ℝ) - 1) ^ 3 / (r : ℝ) ^ 2) =
        (9 - 4 * Real.sqrt 5) * ((r : ℝ) - 1) ^ 3 / (r : ℝ) ^ 2 by ring]
    nlinarith
  · -- Limit as r → ∞ equals 11/2 - 2√5
    have hinv : Filter.Tendsto (fun r : ℕ => ((r : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hinv2 : Filter.Tendsto (fun r : ℕ => (((r : ℝ))⁻¹) ^ 2) Filter.atTop (nhds 0) := by
      simpa using hinv.pow 2
    have h5 : Filter.Tendsto (fun r : ℕ => Real.sqrt (5 - 10 * ((r : ℝ))⁻¹ + 3 * (((r : ℝ))⁻¹) ^ 2))
        Filter.atTop (nhds (Real.sqrt 5)) := by
      have h0 : Filter.Tendsto (fun r : ℕ => 5 - 10 * ((r : ℝ))⁻¹ + 3 * (((r : ℝ))⁻¹) ^ 2)
          Filter.atTop (nhds 5) := by
        simpa using ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)).add (tendsto_const_nhds.mul hinv2))
      exact Real.continuous_sqrt.continuousAt.tendsto.comp h0
    have h4 : Filter.Tendsto (fun r : ℕ => Real.sqrt (4 - 9 * ((r : ℝ))⁻¹ + 3 * (((r : ℝ))⁻¹) ^ 2))
        Filter.atTop (nhds (Real.sqrt 4)) := by
      have h0 : Filter.Tendsto (fun r : ℕ => 4 - 9 * ((r : ℝ))⁻¹ + 3 * (((r : ℝ))⁻¹) ^ 2)
          Filter.atTop (nhds 4) := by
        simpa using ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)).add (tendsto_const_nhds.mul hinv2))
      exact Real.continuous_sqrt.continuousAt.tendsto.comp h0
    have hnum : Filter.Tendsto (fun r : ℕ => (1 - ((r : ℝ))⁻¹) *
        (Real.sqrt (5 - 10 * ((r : ℝ))⁻¹ + 3 * (((r : ℝ))⁻¹) ^ 2) -
         Real.sqrt (4 - 9 * ((r : ℝ))⁻¹ + 3 * (((r : ℝ))⁻¹) ^ 2)) ^ 2)
        Filter.atTop (nhds ((1 - 0) * (Real.sqrt 5 - Real.sqrt 4) ^ 2)) :=
      (tendsto_const_nhds.sub hinv).mul ((h5.sub h4).pow 2)
    have hden : Filter.Tendsto (fun r : ℕ => 2 - ((r : ℝ))⁻¹) Filter.atTop (nhds (2 - 0)) :=
      tendsto_const_nhds.sub hinv
    have hquot : Filter.Tendsto (fun r : ℕ => 1 + ((1 - ((r : ℝ))⁻¹) *
        (Real.sqrt (5 - 10 * ((r : ℝ))⁻¹ + 3 * (((r : ℝ))⁻¹) ^ 2) -
         Real.sqrt (4 - 9 * ((r : ℝ))⁻¹ + 3 * (((r : ℝ))⁻¹) ^ 2)) ^ 2) / (2 - ((r : ℝ))⁻¹))
        Filter.atTop (nhds (1 + ((1 - 0) * (Real.sqrt 5 - Real.sqrt 4) ^ 2) / (2 - 0))) :=
      tendsto_const_nhds.add (hnum.div hden (by norm_num))
    have hlim_eq : 1 + ((1 - (0 : ℝ)) * (Real.sqrt 5 - Real.sqrt 4) ^ 2) / (2 - 0) =
        11 / 2 - 2 * Real.sqrt 5 := by
      have h4s : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4s]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    rw [hlim_eq] at hquot
    refine hquot.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with r hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
    have h2r_ne : 2 * (r : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hsq5 : Real.sqrt (5 * (r : ℝ) ^ 2 - 10 * (r : ℝ) + 3) =
        (r : ℝ) * Real.sqrt (5 - 10 * ((r : ℝ))⁻¹ + 3 * (((r : ℝ))⁻¹) ^ 2) := by
      have h1 : 5 * (r : ℝ) ^ 2 - 10 * (r : ℝ) + 3 =
          (r : ℝ) ^ 2 * (5 - 10 * ((r : ℝ))⁻¹ + 3 * (((r : ℝ))⁻¹) ^ 2) := by
        rw [inv_pow]; field_simp [hr_ne]
      rw [h1, Real.sqrt_mul (sq_nonneg (r : ℝ)), Real.sqrt_sq (le_of_lt hr_pos)]
    have hsq4 : Real.sqrt (4 * (r : ℝ) ^ 2 - 9 * (r : ℝ) + 3) =
        (r : ℝ) * Real.sqrt (4 - 9 * ((r : ℝ))⁻¹ + 3 * (((r : ℝ))⁻¹) ^ 2) := by
      have h1 : 4 * (r : ℝ) ^ 2 - 9 * (r : ℝ) + 3 =
          (r : ℝ) ^ 2 * (4 - 9 * ((r : ℝ))⁻¹ + 3 * (((r : ℝ))⁻¹) ^ 2) := by
        rw [inv_pow]; field_simp [hr_ne]
      rw [h1, Real.sqrt_mul (sq_nonneg (r : ℝ)), Real.sqrt_sq (le_of_lt hr_pos)]
    dsimp only [b3Excess]
    rw [hsq5, hsq4]
    have h2inv_ne : 2 - ((r : ℝ))⁻¹ ≠ 0 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have : ((r : ℝ))⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hr_pos (by norm_num)]; linarith
      linarith
    generalize Real.sqrt (5 - 10 * ((r : ℝ))⁻¹ + 3 * (((r : ℝ))⁻¹) ^ 2) = s5
    generalize Real.sqrt (4 - 9 * ((r : ℝ))⁻¹ + 3 * (((r : ℝ))⁻¹) ^ 2) = s4
    have hr2_R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have h2r_inv' : (-1 + (r : ℝ) * 2) * (-1 + (r : ℝ) * 2)⁻¹ = 1 :=
      mul_inv_cancel₀ (by linarith)
    field_simp [hr_ne, h2r_ne, h2inv_ne]
    linear_combination h2r_inv'.symm
  · -- Numerical lower bound 11/2 - 2√5 ≥ 1.027864
    have h : Real.sqrt 5 < 2.236068 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith

/-- **Theorem 6 (Cyclic minimality for `r = 3`):**
    1. For every `d ≥ 13`, `H = {0, 1, 4} ⊂ ZMod d` is a `B₃` set.
    2. For every `1 ≤ d < 13`, no 3-element subset of `ZMod d` is a `B₃` set. -/
theorem thm_b3_cyclic_minimality :
    (∀ d : ℕ, 13 ≤ d → IsB3Set (G := ZMod d) ![0, 1, 4]) ∧
    (∀ d : ℕ, 1 ≤ d → d < 13 → ¬ ∃ h : Fin 3 → ZMod d, IsB3Set h) := by
  refine ⟨?_, ?_⟩
  · -- {0, 1, 4} ⊂ ZMod d is B₃ for every d ≥ 13
    intro d hd
    haveI : NeZero d := ⟨by omega⟩
    let v : Fin 3 → ℕ := ![0, 1, 4]
    have hcast : ∀ i : Fin 3, (![(0 : ZMod d), 1, 4] i) = ((v i : ℕ) : ZMod d) := by
      intro i; fin_cases i <;> simp [v]
    intro a b c a' b' c' heq
    rw [hcast a, hcast b, hcast c, hcast a', hcast b', hcast c'] at heq
    have hL : v a + v b + v c < d := by
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [v] <;> omega
    have hR : v a' + v b' + v c' < d := by
      fin_cases a' <;> fin_cases b' <;> fin_cases c' <;> simp [v] <;> omega
    have hnat : v a + v b + v c = v a' + v b' + v c' := by
      have h1 : (((v a + v b + v c : ℕ) : ZMod d)) = (((v a' + v b' + v c' : ℕ) : ZMod d)) := by
        push_cast; exact heq
      rw [← ZMod.val_natCast_of_lt hL, h1, ZMod.val_natCast_of_lt hR]
    have hdec : ∀ (a b c a' b' c' : Fin 3),
        v a + v b + v c = v a' + v b' + v c' →
        ({a, b, c} : Multiset (Fin 3)) = {a', b', c'} := by decide
    exact hdec a b c a' b' c' hnat
  · -- No 3-element B₃ set in ZMod d for 1 ≤ d < 13
    intro d hd1 hd13
    haveI : NeZero d := ⟨by omega⟩
    rintro ⟨h, hB3⟩
    have h10 : 10 ≤ d := by
      -- The 10 unordered triples from Fin 3 have distinct sums in ZMod d
      let triples : Fin 10 → Fin 3 × Fin 3 × Fin 3 :=
        ![(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 1), (0, 1, 2),
          (0, 2, 2), (1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 2, 2)]
      have hinj : Function.Injective (fun t : Fin 10 =>
          h (triples t).1 + h (triples t).2.1 + h (triples t).2.2) := by
        intro t₁ t₂ heq
        have hm := hB3 (triples t₁).1 (triples t₁).2.1 (triples t₁).2.2
          (triples t₂).1 (triples t₂).2.1 (triples t₂).2.2 heq
        fin_cases t₁ <;> fin_cases t₂ <;> first | rfl | (exfalso; revert hm; decide)
      have hcard := Fintype.card_le_of_injective _ hinj
      simpa [ZMod.card] using hcard
    -- Remaining cases: d ∈ {10, 11, 12}; translate so h 0 = 0 and check by decide!
    have hcheck : ∀ (d : ℕ) [NeZero d],
        (∀ (a b : ZMod d),
          a ≠ 0 → b ≠ 0 → a ≠ b →
          ¬ (∀ i j : Fin 10, i ≠ j →
             (![0, a, b, a + a, a + b, b + b, a + a + a, a + a + b, a + b + b, b + b + b] : Fin 10 → ZMod d) i ≠
             (![0, a, b, a + a, a + b, b + b, a + a + a, a + a + b, a + b + b, b + b + b] : Fin 10 → ZMod d) j)) →
        ¬ ∃ h : Fin 3 → ZMod d, IsB3Set h := by
      intro d _ hno ⟨h', hB3'⟩
      let a : ZMod d := h' 1 - h' 0
      let b : ZMod d := h' 2 - h' 0
      have ha0 : a ≠ 0 := sub_ne_zero.mpr (fun he => absurd (isB3Set_injective hB3' he) (by decide))
      have hb0 : b ≠ 0 := sub_ne_zero.mpr (fun he => absurd (isB3Set_injective hB3' he) (by decide))
      have hab : a ≠ b := fun he => by
        have : h' 1 = h' 2 := by linear_combination he
        exact absurd (isB3Set_injective hB3' this) (by decide)
      apply hno a b ha0 hb0 hab
      let triples : Fin 10 → Fin 3 × Fin 3 × Fin 3 :=
        ![(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 1), (0, 1, 2),
          (0, 2, 2), (1, 1, 1), (1, 1, 2), (1, 2, 2), (2, 2, 2)]
      have hdist : ∀ i j : Fin 10, i ≠ j →
          h' (triples i).1 + h' (triples i).2.1 + h' (triples i).2.2 ≠
          h' (triples j).1 + h' (triples j).2.1 + h' (triples j).2.2 := by
        intro i j hij heq
        have hm := hB3' (triples i).1 (triples i).2.1 (triples i).2.2
          (triples j).1 (triples j).2.1 (triples j).2.2 heq
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (revert hm; decide)
      let s : Fin 10 → ZMod d :=
        ![0, a, b, a + a, a + b, b + b, a + a + a, a + a + b, a + b + b, b + b + b]
      have hs_eq : ∀ i : Fin 10,
          s i = h' (triples i).1 + h' (triples i).2.1 + h' (triples i).2.2 - 3 * h' 0 := by
        intro i; fin_cases i <;> simp [s, triples, a, b] <;> ring
      intro i j hij heq
      apply hdist i j hij
      have h1 : s i = s j := heq
      rw [hs_eq i, hs_eq j] at h1
      exact sub_left_inj.mp h1
    have hcases : d = 10 ∨ d = 11 ∨ d = 12 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact hcheck 10 (by decide) ⟨h, hB3⟩
    · exact hcheck 11 (by decide) ⟨h, hB3⟩
    · exact hcheck 12 (by decide) ⟨h, hB3⟩

end B3Theorem

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
