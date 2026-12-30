import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.CitedInputs
import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.Slice

/-! Level-`d` mass of a normalized slice on its free coordinates. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.BooleanExternalIcSeparation

open InfoTheory

noncomputable section

section Reduction

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]

/-- On free coordinates the components of a normalized slice are those of its free indicator. -/
theorem esComp_normalized {B : ℕ} {P : Slice n Ω} (h : GoodSlice B P) (S : Finset n)
    (hS : Disjoint S P.J) (u : n → Ω) :
    esComp S P.normalized u =
      P.freeDensity⁻¹ * esComp (S.subtype (· ∉ P.J)) (ind P.E) (freePart P.J u) := by
  have hM : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hprod (w : n → Ω) : (∏ i ∈ S, diffKernel (u i) (w i)) =
      ∏ j ∈ S.subtype (· ∉ P.J), diffKernel (freePart P.J u j) (freePart P.J w j) := by
    have h0 := Finset.prod_subtype_eq_prod_filter (s := S) (p := (· ∉ P.J))
      (fun i => diffKernel (u i) (w i))
    rw [Finset.filter_eq_self.mpr fun i hi => Finset.disjoint_left.mp hS hi] at h0
    exact h0.symm
  have h1 := P.mean_mul_carrier (fun v =>
    ∏ j ∈ S.subtype (· ∉ P.J), diffKernel (freePart P.J u j) (v j))
  have h2 : esComp S P.normalized u = mean (fun w =>
      (∏ j ∈ S.subtype (· ∉ P.J), diffKernel (freePart P.J u j) (freePart P.J w j)) *
        ind P.carrier w) * (density P.carrier)⁻¹ := by
    rw [← mean_mul_right]
    simp only [esComp, tensorOp, prod_esKernel, hprod, Slice.normalized]
    congr 1
    funext w
    ring
  rw [h2, h1, Slice.density_carrier]
  simp only [esComp, tensorOp, prod_esKernel]
  have hp := h.freeDensity_pos.ne'
  field_simp

theorem normSq_freePart (J : Finset n) (G : ({i // i ∉ J} → Ω) → ℝ) :
    normSq (fun u : n → Ω => G (freePart J u)) = normSq G := by
  unfold normSq l2Inner
  exact mean_freePart J (fun v => G v * G v)

theorem normSq_esComp_normalized {B : ℕ} {P : Slice n Ω} (h : GoodSlice B P) (S : Finset n)
    (hS : Disjoint S P.J) :
    normSq (esComp S P.normalized) =
      (P.freeDensity⁻¹) ^ 2 * normSq (esComp (S.subtype (· ∉ P.J)) (ind P.E)) := by
  have h1 : esComp S P.normalized = fun u =>
      P.freeDensity⁻¹ * esComp (S.subtype (· ∉ P.J)) (ind P.E) (freePart P.J u) :=
    funext (esComp_normalized h S hS)
  rw [h1, normSq_smul (P.freeDensity⁻¹)
    (fun u : n → Ω => esComp (S.subtype (· ∉ P.J)) (ind P.E) (freePart P.J u)),
    normSq_freePart P.J (esComp (S.subtype (· ∉ P.J)) (ind P.E))]

/-- The free-space level-`d` mass of a normalized slice. -/
theorem level_mass_eq {B : ℕ} {P : Slice n Ω} (h : GoodSlice B P) (d : ℕ) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset n => S.card = d ∧ Disjoint S P.J),
      normSq (esComp S P.normalized)) =
    (P.freeDensity⁻¹) ^ 2 *
      ∑ S ∈ Finset.powersetCard d Finset.univ, normSq (esComp S (ind P.E)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun S => S.subtype (· ∉ P.J))
    (fun S => S.map (Function.Embedding.subtype _)) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hc, hd⟩ := (Finset.mem_filter.mp hS).2
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_subtype, Finset.filter_eq_self.mpr fun i hi => Finset.disjoint_left.mp hd hi]
    exact hc
  · intro S hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [Finset.card_map]
      exact (Finset.mem_powersetCard.mp hS).2
    · rw [Finset.disjoint_left]
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact j.2
  · intro S hS
    obtain ⟨_, hd⟩ := (Finset.mem_filter.mp hS).2
    exact Finset.subtype_map_of_mem fun i hi => Finset.disjoint_left.mp hd hi
  · intro S _
    ext j
    simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨i, hi, hij⟩
      rwa [← Subtype.ext hij]
    · exact fun hj => ⟨j, hj, rfl⟩
  · intro S hS
    exact normSq_esComp_normalized h S (Finset.mem_filter.mp hS).2.2

theorem normSq_ind {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) :
    normSq (ind A) = density A := by
  have h (a : α) : ind A a * ind A a = ind A a := by
    unfold ind
    split_ifs <;> norm_num
  simp only [normSq, l2Inner, h]
  rfl

end Reduction

/-- The constant of Lemma 3 in terms of the constants of the cited level inequality. -/
def levelConst (C b₀ : ℝ) : ℝ := max (4 * C * Real.logb b₀ 2) (b₀ ^ 4)

theorem levelConst_ge_one {C b₀ : ℝ} (hb : 1 < b₀) : 1 ≤ levelConst C b₀ :=
  le_trans (one_le_pow₀ hb.le) (le_max_right _ _)

theorem level_bound_of {C b₀ : ℝ} (hC : 0 < C) (hb : 1 < b₀) (hKLM : GlobalLevelBound C b₀)
    {n Ω : Type} [Fintype n] [DecidableEq n] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {B : ℕ} (hB : 1 ≤ B) {P : Slice n Ω} (h : GoodSlice B P) (d : ℕ) (hd : 1 ≤ d) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset n => S.card = d ∧ Disjoint S P.J),
      normSq (esComp S P.normalized)) ≤ (levelConst C b₀ * B) ^ d := by
  rw [level_mass_eq h]
  have hp := h.freeDensity_pos
  have hp1 : P.freeDensity ≤ 1 := density_le_one _
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog2 : 0 < Real.logb b₀ 2 := Real.logb_pos hb one_lt_two
  have hmean : prodMean ProbDist.uniform (ind P.E) = P.freeDensity := prodMean_uniform _
  by_cases hcase : (d : ℝ) ≤ 1 / 4 * Real.logb b₀ (1 / P.freeDensity)
  · have hk := hKLM Ω {i // i ∉ P.J} ProbDist.uniform (ind P.E) 2 d
      (fun u => by unfold ind; split_ifs <;> simp) one_lt_two hd (by rw [hmean]; exact hcase)
      (fun T _ t => by
        rw [hmean]
        unfold restrictedMean
        rw [prodMean_uniform]
        exact h.global T t)
    rw [prodMean_levelPart_uniform, hmean] at hk
    have hL0 : 0 ≤ Real.logb b₀ (1 / P.freeDensity) :=
      Real.logb_nonneg hb (by rw [one_div]; exact (one_le_inv₀ hp).mpr hp1)
    have hL : Real.logb b₀ (1 / P.freeDensity) ≤ B * Real.logb b₀ 2 := by
      rw [← Real.logb_pow]
      refine Real.logb_le_logb_of_le hb (by positivity) ?_
      rw [one_div]
      exact inv_le_of_inv_le₀ (by positivity) h.freeDensity_ge
    calc _ ≤ (P.freeDensity⁻¹) ^ 2 * (P.freeDensity ^ 2 *
          (C * 2 ^ 2 * Real.logb b₀ (1 / P.freeDensity) / d) ^ d) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ = (C * 2 ^ 2 * Real.logb b₀ (1 / P.freeDensity) / d) ^ d := by
          field_simp
      _ ≤ _ := by
          refine pow_le_pow_left₀ (by positivity) ?_ d
          calc C * 2 ^ 2 * Real.logb b₀ (1 / P.freeDensity) / d
              ≤ C * 2 ^ 2 * Real.logb b₀ (1 / P.freeDensity) :=
                div_le_self (by positivity) hd'
            _ ≤ C * 2 ^ 2 * (B * Real.logb b₀ 2) :=
                mul_le_mul_of_nonneg_left hL (by positivity)
            _ = 4 * C * Real.logb b₀ 2 * B := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hcase := not_le.mp hcase
    have hinv : P.freeDensity⁻¹ ≤ (b₀ ^ 4) ^ d := by
      have hb0 : 0 < b₀ := lt_trans one_pos hb
      have h1 : Real.logb b₀ (1 / P.freeDensity) < ((4 * d : ℕ) : ℝ) := by
        push_cast
        linarith
      rw [Real.logb_lt_iff_lt_rpow hb (by positivity), Real.rpow_natCast, one_div] at h1
      rw [← pow_mul]
      exact h1.le
    have hpars : (∑ S ∈ Finset.powersetCard d Finset.univ, normSq (esComp S (ind P.E))) ≤
        P.freeDensity := by
      change _ ≤ density P.E
      rw [← normSq_ind, parseval (ind P.E)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun S _ _ => normSq_nonneg _
    calc _ ≤ (P.freeDensity⁻¹) ^ 2 * P.freeDensity :=
          mul_le_mul_of_nonneg_left hpars (by positivity)
      _ = P.freeDensity⁻¹ := by field_simp
      _ ≤ (b₀ ^ 4) ^ d := hinv
      _ ≤ _ := by
          refine pow_le_pow_left₀ (by positivity) ?_ d
          calc b₀ ^ 4 ≤ levelConst C b₀ := le_max_right _ _
            _ ≤ _ := le_mul_of_one_le_right (zero_le_one.trans (levelConst_ge_one hb)) hB'

/-- The conclusion of Lemma 3 for a constant `C₀`: with `B = D + 16`, the free-space level-`d`
mass of every slice with the properties of Lemma 2 is at most `(C₀ B)^d`, for every finite
index set `n` and every finite nonempty alphabet `Ω`. -/
def LevelConstant (C₀ : ℝ) : Prop :=
  ∀ (n Ω : Type) [Fintype n] [DecidableEq n] [Fintype Ω] [DecidableEq Ω]
    [Nonempty Ω] (D : ℕ) (P : Slice n Ω), GoodSlice (D + 16) P → ∀ d : ℕ, 1 ≤ d →
    (∑ S ∈ Finset.univ.filter (fun S : Finset n => S.card = d ∧ Disjoint S P.J),
      normSq (esComp S P.normalized)) ≤ (C₀ * ((D + 16 : ℕ) : ℝ)) ^ d

/-- Lemma 3 (given the cited level inequality): an absolute constant bounds the free-space
level-`d` mass of every greedy piece, independently of the dimension and the alphabet. -/
theorem level_mass_bound (hKLM : GlobalLevelInequality) : ∃ C₀ : ℝ, 0 < C₀ ∧ LevelConstant C₀ := by
  obtain ⟨C, hC, b₀, hb, h⟩ := hKLM
  exact ⟨levelConst C b₀, zero_lt_one.trans_le (levelConst_ge_one hb),
    fun n Ω _ _ _ _ _ D P hP d hd => level_bound_of hC hb h (by omega) hP d hd⟩

end

end InfoTheory.PaperProofs.BooleanExternalIcSeparation
