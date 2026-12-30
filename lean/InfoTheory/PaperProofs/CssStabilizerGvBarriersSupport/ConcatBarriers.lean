import InfoTheory.PaperProofs.CssStabilizerGvBarriersSupport.GroupMoments
import Mathlib.Topology.Order.IntermediateValue

/-!
# Random Outer Concatenation Barriers for Stabilizer and CSS Codes

Formalizes Theorems 3 and 6 (`thm:stab-concat-barrier`, `thm:css-concat-barrier`) of
`css-stabilizer-gv-barriers`:
- General tilted product measure `μ_z` on a direct sum of finite blocks, Popoviciu variance
  bound `Var(W) ≤ (1/4) n_max N`, Shannon entropy upper bound `H(μ_z) ≤ log₂ |C|`, and
  Chebyshev typical-set cardinality lower bound `|𝒯| ≥ (1/2) 2^{log₂ L(z) - α N log₂ z - c η}`.
- **Theorem 3 (`thm:stab-concat-barrier`):** General-stabilizer random outer concatenation
  converse for `0 < δ ≤ 16/125` and `K / N ≥ R_QGV(δ) + ε`, proving
  `P(d(S̃) ≥ ⌊δ N⌋) ≤ (4/3) 2^{-ε N / 2} + 1 / (2^{2 ε N} - 1)`.
- **Theorem 6 (`thm:css-concat-barrier`):** CSS-GV random outer concatenation converse for
  `X/Z`-symmetric sublinear inner CSS blocks and arbitrary outer splits `m_X + m_Z = m - K`
  for `0 < δ ≤ 1/13` and `K / N ≥ R_CSS(δ) + ε`, proving
  `P(min(d_X, d_Z) ≥ ⌊δ N⌋) ≤ 2 * 2^{-ε N / 4}`.
-/

open scoped BigOperators Classical
open Real Finset

namespace InfoTheory.PaperProofs.CssStabilizerGvBarriers

/-! ### Part 1: Tilted Product Measure, Popoviciu Variance, and Typical-Set Lower Bound -/

/-- Popoviciu variance bound: for any probability distribution `p` on a finite type `ι`
and any random variable `X : ι → ℝ` with `0 ≤ X i ≤ B`, `Var(X) ≤ B^2 / 4`. -/
lemma popoviciu_variance_le {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i : ι, p i = 1) {X : ι → ℝ} {B : ℝ} (hX0 : ∀ i, 0 ≤ X i) (hXB : ∀ i, X i ≤ B) :
    ∑ i : ι, p i * (X i - ∑ j : ι, p j * X j) ^ 2 ≤ B ^ 2 / 4 := by
  set μ := ∑ j : ι, p j * X j
  have hshift : ∑ i : ι, p i * (X i - B / 2) ^ 2 =
      (∑ i : ι, p i * (X i - μ) ^ 2) + (μ - B / 2) ^ 2 := by
    have h1 : ∀ i : ι, p i * (X i - B / 2) ^ 2 =
        p i * (X i - μ) ^ 2 + 2 * (μ - B / 2) * (p i * (X i - μ)) + (μ - B / 2) ^ 2 * p i := by
      intro i; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hzero : ∑ i : ι, p i * (X i - μ) = 0 := by
      have : ∑ i : ι, p i * (X i - μ) = (∑ i : ι, p i * X i) - (∑ i : ι, p i) * μ := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [this, hp1, one_mul]; dsimp only [μ]; ring
    rw [hzero, hp1]; ring
  have hpt : ∑ i : ι, p i * (X i - B / 2) ^ 2 ≤ B ^ 2 / 4 := by
    calc ∑ i : ι, p i * (X i - B / 2) ^ 2
        ≤ ∑ i : ι, p i * (B ^ 2 / 4) := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp0 i)
          have h1 := hX0 i; have h2 := hXB i
          nlinarith
      _ = B ^ 2 / 4 := by rw [← Finset.sum_mul, hp1, one_mul]
  nlinarith [sq_nonneg (μ - B / 2)]

/-- Shannon entropy upper bound: for any probability distribution `p` on a finite type `ι`
with `p i > 0` for all `i`, `-∑ i, p i * log₂ (p i) ≤ log₂ |ι|`. -/
lemma shannon_entropy_le_logb_card {ι : Type*} [Fintype ι] [Nonempty ι] {p : ι → ℝ}
    (hp_pos : ∀ i, 0 < p i) (hp1 : ∑ i : ι, p i = 1) :
    -∑ i : ι, p i * logb 2 (p i) ≤ logb 2 (Fintype.card ι : ℝ) := by
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hln : ∑ i : ι, p i * log (1 / ((Fintype.card ι : ℝ) * p i)) ≤ 0 := by
    calc ∑ i : ι, p i * log (1 / ((Fintype.card ι : ℝ) * p i))
        ≤ ∑ i : ι, p i * (1 / ((Fintype.card ι : ℝ) * p i) - 1) := by
          refine Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by have := hp_pos i; positivity)) (hp_pos i).le
      _ = ∑ i : ι, (1 / (Fintype.card ι : ℝ) - p i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          field_simp [hcard_pos.ne', (hp_pos i).ne']
      _ = (Fintype.card ι : ℝ) * (1 / (Fintype.card ι : ℝ)) - ∑ i : ι, p i := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = 0 := by rw [hp1]; field_simp [hcard_pos.ne']; ring
  have hdiv : ∑ i : ι, p i * logb 2 (1 / ((Fintype.card ι : ℝ) * p i)) ≤ 0 := by
    have heq : ∑ i : ι, p i * logb 2 (1 / ((Fintype.card ι : ℝ) * p i)) =
        (∑ i : ι, p i * log (1 / ((Fintype.card ι : ℝ) * p i))) / log 2 := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by simp [logb, mul_div_assoc]
    rw [heq]; exact div_nonpos_of_nonpos_of_nonneg hln hlog2.le
  have hexp : ∑ i : ι, p i * logb 2 (1 / ((Fintype.card ι : ℝ) * p i)) =
      -logb 2 (Fintype.card ι : ℝ) - ∑ i : ι, p i * logb 2 (p i) := by
    have hterm : ∀ i : ι, p i * logb 2 (1 / ((Fintype.card ι : ℝ) * p i)) =
        (-logb 2 (Fintype.card ι : ℝ)) * p i - p i * logb 2 (p i) := fun i => by
      rw [logb_div one_ne_zero (by have := hp_pos i; positivity), logb_one, zero_sub,
        logb_mul hcard_pos.ne' (hp_pos i).ne']; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1, mul_one]
  linarith

/-- **General Tilted Product Typical-Set Cardinality Lemma:**
Given `M` finite blocks `ι i` with weight functions `w i : ι i → ℕ` (`w i c ≤ n i`,
unique zero-weight element `0_i` in each block), total length `N = ∑ i, n i`,
`n_max` with `∀ i, n i ≤ n_max`, total block cardinality `|Π i, ι i| = 2^B`,
target `α > 0`, and deviation `η > 0` with `(1/4) n_max N ≤ (1/2) η^2`:
there exists `z ∈ (0, 1]` and a subset `𝒯 ⊆ Π i, ι i` such that:
1. every `c ∈ 𝒯` has total weight `∑ i, w i (c i) ≤ α * N + η`, and
2. `|𝒯| ≥ (1/2) * 2^(log₂ L(z) - α * N * log₂ z - (B / (α * N)) * η)`. -/
theorem tilted_product_typical_set
    {M : ℕ} {ι : Fin M → Type*} [∀ i, Fintype (ι i)]
    (zero : ∀ i, ι i) (w : ∀ i, ι i → ℕ)
    (hw0 : ∀ i c, w i c = 0 ↔ c = zero i)
    (n : Fin M → ℕ) (hw_le : ∀ i c, w i c ≤ n i)
    {nMax : ℕ} (hnMax : ∀ i, n i ≤ nMax)
    {B : ℝ} (hcard_le : (Fintype.card (∀ i, ι i) : ℝ) ≤ (2 : ℝ) ^ B)
    (hN_pos : 0 < ∑ i : Fin M, n i)
    {α η : ℝ} (hα : 0 < α) (hη : 0 < η)
    (hcheb : (1 / 4 : ℝ) * (nMax : ℝ) * ((∑ i : Fin M, n i : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * η ^ 2) :
    let N : ℕ := ∑ i : Fin M, n i
    let W : (∀ i, ι i) → ℕ := fun c => ∑ i : Fin M, w i (c i)
    let L : ℝ → ℝ := fun z => ∑ c : (∀ i, ι i), z ^ W c
    ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧
      ∃ T : Finset (∀ i, ι i),
        (∀ c ∈ T, (W c : ℝ) ≤ α * (N : ℝ) + η) ∧
        (1 / 2 : ℝ) * (2 : ℝ) ^ (logb 2 (L z) - α * (N : ℝ) * logb 2 z - (B / (α * (N : ℝ))) * η) ≤
          (T.card : ℝ) := by
  intro N W L
  haveI : Nonempty (∀ i, ι i) := ⟨zero⟩
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  -- Tilted probability measure `μ z c = z^(W c) / L z` and mean `g z = E_z[W]`:
  have hL_ge1 : ∀ {z : ℝ}, 0 ≤ z → 1 ≤ L z := fun {z} hz => by
    have hW0 : W zero = 0 := by simp [W, (hw0 _ _).mpr rfl]
    calc (1 : ℝ) = z ^ W zero := by rw [hW0, pow_zero]
      _ ≤ ∑ c : (∀ i, ι i), z ^ W c :=
          Finset.single_le_sum (fun c _ => pow_nonneg hz _) (Finset.mem_univ zero)
  let μ : ℝ → (∀ i, ι i) → ℝ := fun z c => z ^ W c / L z
  let g : ℝ → ℝ := fun z => ∑ c : (∀ i, ι i), μ z c * (W c : ℝ)
  -- Helper: blockwise factorization of `L`, `μ`, and `Var`:
  let Li : Fin M → ℝ → ℝ := fun i z => ∑ c : ι i, z ^ w i c
  let μi : (i : Fin M) → ℝ → ι i → ℝ := fun i z c => z ^ w i c / Li i z
  have hLi_ge1 : ∀ i {z : ℝ}, 0 ≤ z → 1 ≤ Li i z := fun i {z} hz => by
    have h0 : w i (zero i) = 0 := (hw0 i (zero i)).mpr rfl
    calc (1 : ℝ) = z ^ w i (zero i) := by rw [h0, pow_zero]
      _ ≤ ∑ c : ι i, z ^ w i c := Finset.single_le_sum (fun c _ => pow_nonneg hz _) (Finset.mem_univ (zero i))
  have hL_prod : ∀ z : ℝ, L z = ∏ i : Fin M, Li i z := fun z => by
    unfold L Li W
    simp_rw [← Finset.prod_pow_eq_pow_sum]
    exact (Fintype.prod_sum (fun i c => z ^ w i c)).symm
  have hμ_prod : ∀ {z : ℝ}, 0 < z → ∀ c : (∀ i, ι i), μ z c = ∏ i : Fin M, μi i z (c i) := by
    intro z hz c
    dsimp only [μ, μi]
    rw [Finset.prod_div_distrib, ← hL_prod z]
    congr 1
    dsimp only [W]
    rw [Finset.prod_pow_eq_pow_sum]
  have hμi_sum1 : ∀ i {z : ℝ}, 0 < z → ∑ c : ι i, μi i z c = 1 := fun i {z} hz => by
    dsimp only [μi]; rw [← Finset.sum_div]; exact div_self (show Li i z ≠ 0 by linarith [hLi_ge1 i hz.le])
  have hμ_sum1 : ∀ {z : ℝ}, 0 < z → ∑ c : (∀ i, ι i), μ z c = 1 := fun {z} hz => by
    dsimp only [μ]; rw [← Finset.sum_div]; exact div_self (by linarith [hL_ge1 hz.le])
  -- Product variance `Var_z(W) = ∑ i, Var_{i, z}(w i) ≤ (1/4) * nMax * N`:
  have hvar_le : ∀ {z : ℝ}, 0 < z →
      ∑ c : (∀ i, ι i), μ z c * ((W c : ℝ) - g z) ^ 2 ≤ (1 / 4 : ℝ) * (nMax : ℝ) * (N : ℝ) := by
    intro z hz
    let mi : Fin M → ℝ := fun i => ∑ c : ι i, μi i z c * (w i c : ℝ)
    -- Product expectation of `f i (c i)`:
    have hprod_ev : ∀ (f : ∀ i, ι i → ℝ),
        ∑ c : (∀ i, ι i), μ z c * ∏ i : Fin M, f i (c i) =
        ∏ i : Fin M, ∑ b : ι i, μi i z b * f i b := by
      intro f
      simp_rw [hμ_prod hz, ← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum (fun i b => μi i z b * f i b)).symm
    -- Single-coordinate expectation:
    have hsingle_ev : ∀ (i0 : Fin M) (h : ι i0 → ℝ),
        ∑ c : (∀ i, ι i), μ z c * h (c i0) = ∑ b : ι i0, μi i0 z b * h b := by
      intro i0 h
      let f : ∀ i, ι i → ℝ := fun i b => if heq : i = i0 then h (heq ▸ b) else 1
      have hprod_f : ∀ c : (∀ i, ι i), ∏ i : Fin M, f i (c i) = h (c i0) := fun c => by
        rw [Finset.prod_eq_single i0]
        · simp [f]
        · intro i _ hi; simp [f, hi]
        · intro hab; exact absurd (Finset.mem_univ i0) hab
      simp_rw [← hprod_f, hprod_ev]
      rw [Finset.prod_eq_single i0]
      · simp [f]
      · intro i _ hi; simp [f, hi, hμi_sum1 i hz]
      · intro hab; exact absurd (Finset.mem_univ i0) hab
    -- Two-distinct-coordinate expectation:
    have hpair_ev : ∀ (i0 j0 : Fin M), i0 ≠ j0 → ∀ (h1 : ι i0 → ℝ) (h2 : ι j0 → ℝ),
        ∑ c : (∀ i, ι i), μ z c * (h1 (c i0) * h2 (c j0)) =
        (∑ b : ι i0, μi i0 z b * h1 b) * (∑ b : ι j0, μi j0 z b * h2 b) := by
      intro i0 j0 hij h1 h2
      let f : ∀ i, ι i → ℝ := fun i b =>
        if hi : i = i0 then h1 (hi ▸ b) else if hj : i = j0 then h2 (hj ▸ b) else 1
      have hprod_f : ∀ c : (∀ i, ι i), ∏ i : Fin M, f i (c i) = h1 (c i0) * h2 (c j0) := fun c => by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
        have hj_in : j0 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ hj_in]
        have hrest : ∏ i ∈ (Finset.univ.erase i0).erase j0, f i (c i) = 1 :=
          Finset.prod_eq_one fun i hi => by
            have h1' := (Finset.mem_erase.mp hi).1
            have h2' := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            simp [f, h1', h2']
        rw [hrest, mul_one]; simp [f, hij.symm]
      simp_rw [← hprod_f, hprod_ev]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
      have hj_in : j0 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ hj_in]
      have hrest : ∏ i ∈ (Finset.univ.erase i0).erase j0, ∑ b : ι i, μi i z b * f i b = 1 :=
        Finset.prod_eq_one fun i hi => by
          have h1' := (Finset.mem_erase.mp hi).1
          have h2' := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [f, h1', h2', hμi_sum1 i hz]
      rw [hrest, mul_one]; simp [f, hij.symm]
    -- `g z = ∑ i, mi i`:
    have hg_eq : g z = ∑ i : Fin M, mi i := by
      dsimp only [g, W]
      simp_rw [Nat.cast_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => hsingle_ev i (fun b => (w i b : ℝ))
    -- Expand `Var(W) = ∑ i, Var(w_i)` (cross terms vanish by independence!):
    have hvar_eq : ∑ c : (∀ i, ι i), μ z c * ((W c : ℝ) - g z) ^ 2 =
        ∑ i : Fin M, ∑ b : ι i, μi i z b * ((w i b : ℝ) - mi i) ^ 2 := by
      have hexp : ∀ c : (∀ i, ι i),
          μ z c * ((W c : ℝ) - g z) ^ 2 =
          ∑ i : Fin M, ∑ j : Fin M, μ z c * (((w i (c i) : ℝ) - mi i) * ((w j (c j) : ℝ) - mi j)) := by
        intro c
        have hsub : (W c : ℝ) - g z = ∑ i : Fin M, ((w i (c i) : ℝ) - mi i) := by
          rw [hg_eq, Finset.sum_sub_distrib]; simp [W]
        rw [hsub, sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · have hsq := hsingle_ev i (fun b => ((w i b : ℝ) - mi i) ^ 2)
        simpa [sq] using hsq
      · intro j _ hji
        rw [hpair_ev i j hji.symm (fun b => (w i b : ℝ) - mi i) (fun b => (w j b : ℝ) - mi j)]
        have hz_i : ∑ b : ι i, μi i z b * ((w i b : ℝ) - mi i) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμi_sum1 i hz, one_mul]
          dsimp only [mi]; ring
        rw [hz_i, zero_mul]
      · intro hab; exact absurd (Finset.mem_univ i) hab
    rw [hvar_eq]
    calc ∑ i : Fin M, ∑ b : ι i, μi i z b * ((w i b : ℝ) - mi i) ^ 2
        ≤ ∑ i : Fin M, (n i : ℝ) ^ 2 / 4 := by
          refine Finset.sum_le_sum fun i _ =>
            popoviciu_variance_le (fun b => by dsimp only [μi]; have := hLi_ge1 i hz.le; positivity)
              (hμi_sum1 i hz) (fun b => Nat.cast_nonneg _) (fun b => Nat.cast_le.mpr (hw_le i b))
      _ ≤ ∑ i : Fin M, (1 / 4 : ℝ) * (nMax : ℝ) * (n i : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hle : (n i : ℝ) ≤ (nMax : ℝ) := Nat.cast_le.mpr (hnMax i)
          nlinarith [Nat.cast_nonneg (α := ℝ) (n i)]
      _ = (1 / 4 : ℝ) * (nMax : ℝ) * (N : ℝ) := by
          rw [← Finset.mul_sum]; simp [N]
  -- Choose `z ∈ (0, 1]` such that `g z ≤ α * N` and `(g z = α * N ∨ z = 1)`:
  have hex_z : ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ g z ≤ α * (N : ℝ) ∧ (g z = α * (N : ℝ) ∨ z = 1) := by
    by_cases hg1 : g 1 < α * (N : ℝ)
    · exact ⟨1, zero_lt_one, le_refl 1, hg1.le, Or.inr rfl⟩
    · push_neg at hg1
      -- Show `g` is continuous on `(0, 1]` and `g z → 0` as `z → 0⁺`, so by IVT `∃ z ∈ (0, 1], g z = α * N`:
      have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
        -- Define `g` continuously on `[0, 1]` (`L z ≥ 1` on `[0, 1]`!):
        have hL_cont : Continuous L := by unfold L; fun_prop
        have hnum_cont : Continuous (fun z : ℝ => ∑ c : (∀ i, ι i), z ^ W c * (W c : ℝ)) := by fun_prop
        have hg_eq' : g = fun z => (∑ c : (∀ i, ι i), z ^ W c * (W c : ℝ)) / L z := by
          ext z; dsimp only [g, μ]; rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun c _ => by ring
        rw [hg_eq']
        exact hnum_cont.continuousOn.div hL_cont.continuousOn fun z hz => by linarith [hL_ge1 hz.1]
      have hg0 : g 0 = 0 := by
        dsimp only [g, μ]
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hWc : W c = 0
        · simp [hWc]
        · simp [zero_pow hWc]
      have hmem : α * (N : ℝ) ∈ Set.Icc (g 0) (g 1) := ⟨by rw [hg0]; positivity, hg1⟩
      obtain ⟨z, hz_mem, hgz⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hg_cont hmem
      have hz0 : 0 < z := lt_of_le_of_ne hz_mem.1 (fun h => by rw [← h, hg0] at hgz; linarith [mul_pos hα hN_real])
      exact ⟨z, hz0, hz_mem.2, hgz.le, Or.inl hgz⟩
  obtain ⟨z, hz0, hz1, hgz_le, hgz_or⟩ := hex_z
  -- Entropy bound: `0 ≤ -log₂ z ≤ B / (α * N)`:
  have hlogz_bound : 0 ≤ -logb 2 z ∧ -logb 2 z ≤ B / (α * (N : ℝ)) := by
    have hnonpos : logb 2 z ≤ 0 := logb_nonpos (by norm_num) hz0.le hz1
    refine ⟨by linarith, ?_⟩
    rcases hgz_or with hgz_eq | rfl
    · have hμ_pos : ∀ c : (∀ i, ι i), 0 < μ z c := fun c => div_pos (pow_pos hz0 _) (by linarith [hL_ge1 hz0.le])
      have hent := shannon_entropy_le_logb_card hμ_pos (hμ_sum1 hz0)
      have hlog_card : logb 2 (Fintype.card (∀ i, ι i) : ℝ) ≤ B := by
        have h1 := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (Nat.cast_pos.mpr Fintype.card_pos) hcard_le
        rwa [logb_rpow (by norm_num) (by norm_num)] at h1
      have hent_eq : -∑ c : (∀ i, ι i), μ z c * logb 2 (μ z c) = logb 2 (L z) - g z * logb 2 z := by
        have hterm : ∀ c : (∀ i, ι i), -(μ z c * logb 2 (μ z c)) =
            μ z c * logb 2 (L z) - (μ z c * (W c : ℝ)) * logb 2 z := fun c => by
          dsimp only [μ]
          rw [logb_div (pow_pos hz0 _).ne' (by linarith [hL_ge1 hz0.le]), logb_pow]; ring
        rw [← Finset.sum_neg_distrib]
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ_sum1 hz0, one_mul]; rfl
      have hL_nn : 0 ≤ logb 2 (L z) := logb_nonneg (by norm_num) (hL_ge1 hz0.le)
      rw [hent_eq, hgz_eq] at hent
      rw [le_div_iff₀ (mul_pos hα hN_real)]
      linarith
    · rw [logb_one, neg_zero]
      have hB_nn : 0 ≤ B := by
        have h1 : (1 : ℝ) ≤ (Fintype.card (∀ i, ι i) : ℝ) := by exact_mod_cast Fintype.card_pos
        have h2 := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) zero_lt_one (h1.trans hcard_le)
        rwa [logb_one, logb_rpow (by norm_num) (by norm_num)] at h2
      positivity
  -- Typical set `T = {c | |W c - g z| ≤ η}`:
  let T : Finset (∀ i, ι i) := Finset.univ.filter fun c => |(W c : ℝ) - g z| ≤ η
  refine ⟨z, hz0, hz1, T, ?_, ?_⟩
  · intro c hc
    have h1 := (abs_le.mp (Finset.mem_filter.mp hc).2).2
    linarith
  · -- Chebyshev gives `μ_z(T) ≥ 1/2`:
    have hμT_ge : (1 / 2 : ℝ) ≤ ∑ c ∈ T, μ z c := by
      have hcomp : ∑ c ∈ Finset.univ \ T, μ z c ≤ (1 / 2 : ℝ) := by
        have hmul : η ^ 2 * ∑ c ∈ Finset.univ \ T, μ z c ≤ ∑ c : (∀ i, ι i), μ z c * ((W c : ℝ) - g z) ^ 2 := by
          rw [Finset.mul_sum]
          calc ∑ c ∈ Finset.univ \ T, η ^ 2 * μ z c
              ≤ ∑ c ∈ Finset.univ \ T, μ z c * ((W c : ℝ) - g z) ^ 2 := by
                refine Finset.sum_le_sum fun c hc => ?_
                have hgt : η < |(W c : ℝ) - g z| := by
                  have hnot : c ∉ T := (Finset.mem_sdiff.mp hc).2
                  simpa [T] using hnot
                have hsq : η ^ 2 ≤ ((W c : ℝ) - g z) ^ 2 := by
                  rw [← sq_abs ((W c : ℝ) - g z)]; exact pow_le_pow_left₀ hη.le hgt.le 2
                have hμnn : 0 ≤ μ z c := div_nonneg (pow_nonneg hz0.le _) (by linarith [hL_ge1 hz0.le])
                nlinarith
            _ ≤ ∑ c : (∀ i, ι i), μ z c * ((W c : ℝ) - g z) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ =>
                  mul_nonneg (div_nonneg (pow_nonneg hz0.le _) (by linarith [hL_ge1 hz0.le])) (sq_nonneg _)
        have htot := hmul.trans (hvar_le hz0)
        nlinarith [sq_pos_of_pos hη]
      have hsum_split : (∑ c ∈ T, μ z c) + ∑ c ∈ Finset.univ \ T, μ z c = 1 := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ T), hμ_sum1 hz0]
      linarith
    -- Pointwise upper bound on `μ z c` for `c ∈ T`:
    have hμ_ub : ∀ c ∈ T,
        μ z c ≤ (2 : ℝ) ^ (-(logb 2 (L z) - α * (N : ℝ) * logb 2 z - (B / (α * (N : ℝ))) * η)) := by
      intro c hc
      have habs := abs_le.mp (Finset.mem_filter.mp hc).2
      have hlog_μ : logb 2 (μ z c) = (W c : ℝ) * logb 2 z - logb 2 (L z) := by
        dsimp only [μ]; rw [logb_div (pow_pos hz0 _).ne' (by linarith [hL_ge1 hz0.le]), logb_pow]
      have hexp_le : (W c : ℝ) * logb 2 z - logb 2 (L z) ≤
          -(logb 2 (L z) - α * (N : ℝ) * logb 2 z - (B / (α * (N : ℝ))) * η) := by
        rcases hgz_or with hgz_eq | rfl
        · -- `W c ≥ α * N - η` and `log₂ z ≤ 0`, `0 ≤ -log₂ z ≤ B / (α * N)`:
          have h1 : α * (N : ℝ) - η ≤ (W c : ℝ) := by linarith
          have h2 : (W c : ℝ) * logb 2 z ≤ (α * (N : ℝ) - η) * logb 2 z :=
            mul_le_mul_of_nonpos_right h1 (by linarith [hlogz_bound.1])
          have h3 : (-logb 2 z) * η ≤ (B / (α * (N : ℝ))) * η :=
            mul_le_mul_of_nonneg_right hlogz_bound.2 hη.le
          linarith
        · -- `z = 1`: `log₂ z = 0`, `B / (α N) * η ≥ 0`:
          rw [logb_one]
          have h3 : 0 ≤ (B / (α * (N : ℝ))) * η := mul_nonneg (hlogz_bound.1.trans hlogz_bound.2) hη.le
          linarith
      have hμ_pos : 0 < μ z c := div_pos (pow_pos hz0 _) (by linarith [hL_ge1 hz0.le])
      rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hμ_pos, hlog_μ]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    have hsum_ub : ∑ c ∈ T, μ z c ≤
        (T.card : ℝ) * (2 : ℝ) ^ (-(logb 2 (L z) - α * (N : ℝ) * logb 2 z - (B / (α * (N : ℝ))) * η)) := by
      calc ∑ c ∈ T, μ z c
          ≤ ∑ _c ∈ T, (2 : ℝ) ^ (-(logb 2 (L z) - α * (N : ℝ) * logb 2 z - (B / (α * (N : ℝ))) * η)) :=
            Finset.sum_le_sum hμ_ub
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hle := hμT_ge.trans hsum_ub
    rw [Real.rpow_neg (by norm_num)] at hle
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (logb 2 (L z) - α * (N : ℝ) * logb 2 z - (B / (α * (N : ℝ))) * η) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hmul := mul_le_mul_of_nonneg_right hle h2pos.le
    rw [mul_assoc (T.card : ℝ), inv_mul_cancel₀ h2pos.ne', mul_one] at hmul
    exact hmul

/-! ### Part 2: Second-Moment Chebyshev Bounds on `OuterStab` and `OuterCSS` -/

/-- **Second-Moment Chebyshev Bound for Random Outer Stabilizer (`OuterStab m K`):**
for `1 ≤ K ≤ m` and any nonempty `E ⊆ PauliVec m \ {0}`, the fraction of outer stabilizers
`T ∈ OuterStab m K` missing `E` (`E ∩ stabHitSet T = ∅`) is at most
`(4/3) * 2^{m - K} / |E| + 1 / (2^{2 K} - 1)` (and `0` when `K = m`). -/
theorem outerStab_miss_prob_le {m K : ℕ} (hK1 : 1 ≤ K) (hKm : K ≤ m)
    (E : Finset (PauliVec m)) (hEnz : ∀ x ∈ E, x ≠ 0) (hEne : E.Nonempty) :
    ((Finset.univ.filter fun T : OuterStab m K => ∀ x ∈ E, x ∉ stabHitSet T).card : ℝ) /
      (Fintype.card (OuterStab m K) : ℝ) ≤
    (4 / 3 : ℝ) * (2 : ℝ) ^ (m - K) / (E.card : ℝ) + 1 / ((2 : ℝ) ^ (2 * K) - 1) := by
  haveI : Nonempty (OuterStab m K) := outerStab_nonempty hKm
  have hN_pos : (0 : ℝ) < (Fintype.card (OuterStab m K) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hEne)
  have h2K_gt1 : (1 : ℝ) < (2 : ℝ) ^ (2 * K) := one_lt_pow₀ (by norm_num) (by omega)
  by_cases hKeq : K = m
  · -- When `K = m`, every `T` is `⊥`, so every `x ∈ E` is hit and the miss probability is `0`!
    subst hKeq
    have h0 : (Finset.univ.filter fun T : OuterStab K K => ∀ x ∈ E, x ∉ stabHitSet T) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro T _ hmiss
      obtain ⟨x, hxE⟩ := hEne
      have hT0 : T.1 = ⊥ := Submodule.finrank_eq_zero.mp (by simpa using T.2.2)
      have hhit : x ∈ stabHitSet T :=
        ⟨by rw [hT0]; exact SetLike.mem_coe.mpr (mem_sympDual_iff.mpr fun u hu => by
            rw [(Submodule.mem_bot (ZMod 2)).mp hu]; simp [symp, symp1]),
         by rw [hT0]; exact hEnz x hxE⟩
      exact hmiss x hxE hhit
    rw [h0, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · have hKlt : K < m := by omega
    set p := ((2 : ℝ) ^ (m + K) - (2 : ℝ) ^ (m - K)) / ((4 : ℝ) ^ m - 1)
    set q1 := ((2 : ℝ) ^ (m - K))⁻¹
    have hp_pos : 0 < p := by
      dsimp only [p]
      apply div_pos
      · have : (2 : ℝ) ^ (m - K) < (2 : ℝ) ^ (m + K) := pow_lt_pow_right₀ (by norm_num) (by omega); linarith
      · have : (1 : ℝ) < (4 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (by omega); linarith
    have hp_lb : (3 / 4 : ℝ) * ((2 : ℝ) ^ (m - K))⁻¹ ≤ p := by
      dsimp only [p]
      have h4m_gt : (1 : ℝ) < (4 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (by omega)
      rw [le_div_iff₀ (by linarith)]
      have h4m : (4 : ℝ) ^ m = (2 : ℝ) ^ (m + K) * (2 : ℝ) ^ (m - K) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega
      have h2mK : (4 : ℝ) * (2 : ℝ) ^ (m - K) ≤ (2 : ℝ) ^ (m + K) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hmul : (3 / 4 : ℝ) * ((2 : ℝ) ^ (m - K))⁻¹ * (4 : ℝ) ^ m = (3 / 4 : ℝ) * (2 : ℝ) ^ (m + K) := by
        rw [h4m]; field_simp [(by positivity : (2 : ℝ) ^ (m - K) ≠ 0)]
      have h1 : (3 / 4 : ℝ) * ((2 : ℝ) ^ (m - K))⁻¹ * ((4 : ℝ) ^ m - 1) ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ (m + K) := by
        have hpos : 0 ≤ (3 / 4 : ℝ) * ((2 : ℝ) ^ (m - K))⁻¹ := by positivity
        linarith [show (3 / 4 : ℝ) * ((2 : ℝ) ^ (m - K))⁻¹ * ((4 : ℝ) ^ m - 1) =
          (3 / 4 : ℝ) * (2 : ℝ) ^ (m + K) - (3 / 4 : ℝ) * ((2 : ℝ) ^ (m - K))⁻¹ by rw [mul_sub, mul_one, hmul]]
      linarith
    -- Random variable `X(T) = |E ∩ stabHitSet T|`:
    let X : OuterStab m K → ℝ := fun T => ((E.filter fun x => x ∈ stabHitSet T).card : ℝ)
    -- `E[X] = p * |E|`:
    have hEX : (∑ T : OuterStab m K, X T) / (Fintype.card (OuterStab m K) : ℝ) = p * (E.card : ℝ) := by
      have hnat : ∑ T : OuterStab m K, (E.filter fun x => x ∈ stabHitSet T).card =
          ∑ x ∈ E, (Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T).card := by
        simp_rw [Finset.card_filter]; exact Finset.sum_comm
      have hcast : ∑ T : OuterStab m K, X T =
          ∑ x ∈ E, ((Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T).card : ℝ) := by
        dsimp only [X]; exact_mod_cast hnat
      rw [hcast, Finset.sum_div]
      have hterm : ∀ x ∈ E,
          ((Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T).card : ℝ) /
            (Fintype.card (OuterStab m K) : ℝ) = p := by
        intro x hx
        -- Pick another `y ≠ x, y ≠ 0` to apply `sp_second_moment`:
        have hex_y : ∃ y : PauliVec m, y ≠ 0 ∧ x ≠ y := by
          have hcard : 4 ≤ Fintype.card (PauliVec m) := by
            have : Fintype.card (PauliVec m) = 4 ^ m := by simp [PauliVec, Pauli1, Fintype.card_pi, ZMod.card]
            rw [this]; calc 4 = 4 ^ 1 := (pow_one 4).symm
              _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
          have hne : ((Finset.univ.erase (0 : PauliVec m)).erase x).Nonempty := by
            apply Finset.card_pos.mp
            have h2 : (Finset.univ.erase (0 : PauliVec m)).card = Fintype.card (PauliVec m) - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
            have h3 : ((Finset.univ.erase (0 : PauliVec m)).erase x).card ≥ (Finset.univ.erase (0 : PauliVec m)).card - 1 := by
              by_cases h : x ∈ Finset.univ.erase (0 : PauliVec m)
              · rw [Finset.card_erase_of_mem h]
              · rw [Finset.erase_eq_of_notMem h]; omega
            omega
          obtain ⟨y, hy⟩ := hne
          exact ⟨y, (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1, (Finset.mem_erase.mp hy).1.symm⟩
        obtain ⟨y, hy, hxy⟩ := hex_y
        exact (sp_second_moment hK1 hKlt (hEnz x hx) hy hxy).1
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
    -- `E[X^2] ≤ p * |E| + p * q1 * |E|^2`:
    have hEX2 : (∑ T : OuterStab m K, (X T) ^ 2) / (Fintype.card (OuterStab m K) : ℝ) ≤
        p * (E.card : ℝ) + p * q1 * (E.card : ℝ) ^ 2 := by
      have hnat : ∑ T : OuterStab m K, (E.filter fun x => x ∈ stabHitSet T).card ^ 2 =
          ∑ x ∈ E, ∑ y ∈ E, (Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T ∧ y ∈ stabHitSet T).card := by
        have hsq : ∀ T : OuterStab m K, (E.filter fun x => x ∈ stabHitSet T).card ^ 2 =
            ∑ x ∈ E, ∑ y ∈ E, if x ∈ stabHitSet T ∧ y ∈ stabHitSet T then 1 else 0 := fun T => by
          rw [Finset.card_filter, sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
            by_cases hx : x ∈ stabHitSet T <;> by_cases hy : y ∈ stabHitSet T <;> simp [hx, hy]
        simp_rw [hsq, Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      have hcast : (∑ T : OuterStab m K, (X T) ^ 2) / (Fintype.card (OuterStab m K) : ℝ) =
          ∑ x ∈ E, ∑ y ∈ E, spJointProb m K x y := by
        dsimp only [X, spJointProb]
        have h1 : ∑ T : OuterStab m K, ((E.filter fun x => x ∈ stabHitSet T).card : ℝ) ^ 2 =
            ∑ x ∈ E, ∑ y ∈ E, ((Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T ∧ y ∈ stabHitSet T).card : ℝ) := by
          exact_mod_cast hnat
        rw [h1, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_div _ _ _
      rw [hcast]
      have hterm : ∀ x ∈ E, ∑ y ∈ E, spJointProb m K x y ≤ p + (E.card : ℝ) * (p * q1) := by
        intro x hx
        have hdiag : spJointProb m K x x = p := by
          have heq : spJointProb m K x x = spHitProb m K x := by
            unfold spJointProb spHitProb
            have hf : (Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T ∧ x ∈ stabHitSet T) =
                Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T := by ext T; simp
            rw [hf]
          rw [heq]
          have hex_y : ∃ y : PauliVec m, y ≠ 0 ∧ x ≠ y := by
            have hcard : 4 ≤ Fintype.card (PauliVec m) := by
              have : Fintype.card (PauliVec m) = 4 ^ m := by simp [PauliVec, Pauli1, Fintype.card_pi, ZMod.card]
              rw [this]; calc 4 = 4 ^ 1 := (pow_one 4).symm
                _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
            have hne : ((Finset.univ.erase (0 : PauliVec m)).erase x).Nonempty := by
              apply Finset.card_pos.mp
              have h2 : (Finset.univ.erase (0 : PauliVec m)).card = Fintype.card (PauliVec m) - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
              have h3 : ((Finset.univ.erase (0 : PauliVec m)).erase x).card ≥ (Finset.univ.erase (0 : PauliVec m)).card - 1 := by
                by_cases h : x ∈ Finset.univ.erase (0 : PauliVec m)
                · rw [Finset.card_erase_of_mem h]
                · rw [Finset.erase_eq_of_notMem h]; omega
              omega
            obtain ⟨y, hy⟩ := hne
            exact ⟨y, (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1, (Finset.mem_erase.mp hy).1.symm⟩
          obtain ⟨y, hy, hxy⟩ := hex_y
          exact (sp_second_moment hK1 hKlt (hEnz x hx) hy hxy).1
        have hoff : ∀ y ∈ E.erase x, spJointProb m K x y ≤ p * q1 := by
          intro y hy
          have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
          have hyE : y ∈ E := (Finset.mem_erase.mp hy).2
          have hm := sp_second_moment hK1 hKlt (hEnz x hx) (hEnz y hyE) hxy
          have hcond : spJointProb m K x y = spHitProb m K x * spCondProb m K x y := by
            unfold spCondProb; rw [mul_div_cancel₀ _ (by rw [hm.1]; exact hp_pos.ne')]
          rw [hcond, hm.1]
          apply mul_le_mul_of_nonneg_left _ hp_pos.le
          rcases zmod2_cases (symp x y) with h0 | h1
          · rw [hm.2.2.1 h0]; exact hm.2.2.2.1.le
          · rw [hm.2.1 h1]
        rw [← Finset.add_sum_erase _ _ hx, hdiag]
        have hsum_off : ∑ y ∈ E.erase x, spJointProb m K x y ≤ ((E.erase x).card : ℝ) * (p * q1) := by
          calc _ ≤ ∑ _y ∈ E.erase x, (p * q1) := Finset.sum_le_sum hoff
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        have hle_card : ((E.erase x).card : ℝ) ≤ (E.card : ℝ) := Nat.cast_le.mpr (Finset.card_erase_le)
        nlinarith [mul_nonneg hp_pos.le (by positivity : 0 ≤ q1)]
      calc ∑ x ∈ E, ∑ y ∈ E, spJointProb m K x y
          ≤ ∑ _x ∈ E, (p + (E.card : ℝ) * (p * q1)) := Finset.sum_le_sum hterm
        _ = (E.card : ℝ) * (p + (E.card : ℝ) * (p * q1)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = p * (E.card : ℝ) + p * q1 * (E.card : ℝ) ^ 2 := by ring
    -- Chebyshev: `P(X = 0) ≤ Var(X) / (E[X])^2 = (E[X^2] - (E[X])^2) / (E[X])^2`:
    set μ := p * (E.card : ℝ)
    have hμ_pos : 0 < μ := mul_pos hp_pos hE_pos
    have hcheb : ((Finset.univ.filter fun T : OuterStab m K => ∀ x ∈ E, x ∉ stabHitSet T).card : ℝ) * μ ^ 2 ≤
        ∑ T : OuterStab m K, (X T - μ) ^ 2 := by
      calc ((Finset.univ.filter fun T : OuterStab m K => ∀ x ∈ E, x ∉ stabHitSet T).card : ℝ) * μ ^ 2
          = ∑ T ∈ Finset.univ.filter (fun T : OuterStab m K => ∀ x ∈ E, x ∉ stabHitSet T), (X T - μ) ^ 2 := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun T hT => ?_
            have hX0 : X T = 0 := by
              dsimp only [X]
              have hemp : (E.filter fun x => x ∈ stabHitSet T) = ∅ :=
                Finset.filter_eq_empty_iff.mpr (Finset.mem_filter.mp hT).2
              rw [hemp, Finset.card_empty, Nat.cast_zero]
            rw [hX0, zero_sub, neg_sq]
        _ ≤ ∑ T : OuterStab m K, (X T - μ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have hvar_expand : (∑ T : OuterStab m K, (X T - μ) ^ 2) / (Fintype.card (OuterStab m K) : ℝ) =
        (∑ T : OuterStab m K, (X T) ^ 2) / (Fintype.card (OuterStab m K) : ℝ) - μ ^ 2 := by
      have h1 : ∀ T : OuterStab m K, (X T - μ) ^ 2 = (X T) ^ 2 - 2 * μ * X T + μ ^ 2 := fun T => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [add_div, sub_div, mul_div_assoc, hEX, mul_div_cancel_left₀ _ hN_pos.ne']
      dsimp only [μ]; ring
    have hprob_le : ((Finset.univ.filter fun T : OuterStab m K => ∀ x ∈ E, x ∉ stabHitSet T).card : ℝ) /
        (Fintype.card (OuterStab m K) : ℝ) ≤
        1 / μ + (q1 - p) / p := by
      have h1 : ((Finset.univ.filter fun T : OuterStab m K => ∀ x ∈ E, x ∉ stabHitSet T).card : ℝ) /
          (Fintype.card (OuterStab m K) : ℝ) * μ ^ 2 ≤
          (∑ T : OuterStab m K, (X T) ^ 2) / (Fintype.card (OuterStab m K) : ℝ) - μ ^ 2 := by
        rw [← hvar_expand, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hcheb hN_pos.le
      have h2 : (∑ T : OuterStab m K, (X T) ^ 2) / (Fintype.card (OuterStab m K) : ℝ) - μ ^ 2 ≤
          μ + μ ^ 2 * ((q1 - p) / p) := by
        have hid : p * (E.card : ℝ) + p * q1 * (E.card : ℝ) ^ 2 - μ ^ 2 = μ + μ ^ 2 * ((q1 - p) / p) := by
          dsimp only [μ]; field_simp [hp_pos.ne']; ring
        linarith
      have h3 := h1.trans h2
      rw [← le_div_iff₀ (sq_pos_of_pos hμ_pos)] at h3
      have h4 : (μ + μ ^ 2 * ((q1 - p) / p)) / μ ^ 2 = 1 / μ + (q1 - p) / p := by
        field_simp [hμ_pos.ne']
      rwa [h4] at h3
    -- Bound `1 / μ ≤ (4/3) * 2^{m-K} / |E|` and `(q1 - p) / p < 1 / (2^{2K} - 1)`:
    have h1_bound : 1 / μ ≤ (4 / 3 : ℝ) * (2 : ℝ) ^ (m - K) / (E.card : ℝ) := by
      dsimp only [μ]
      rw [div_le_div_iff₀ (mul_pos hp_pos hE_pos) hE_pos]
      have hmul := mul_le_mul_of_nonneg_right hp_lb (by positivity : 0 ≤ (4 / 3 : ℝ) * (2 : ℝ) ^ (m - K))
      have hl : (3 / 4 : ℝ) * ((2 : ℝ) ^ (m - K))⁻¹ * ((4 / 3 : ℝ) * (2 : ℝ) ^ (m - K)) = 1 := by
        field_simp [(by positivity : (2 : ℝ) ^ (m - K) ≠ 0)]
      nlinarith
    have h2_bound : (q1 - p) / p < 1 / ((2 : ℝ) ^ (2 * K) - 1) := by
      -- Pick any two distinct nonzero vectors to extract the algebraic identity from `sp_second_moment`:
      obtain ⟨x, hxE⟩ := hEne
      have hex_y : ∃ y : PauliVec m, y ≠ 0 ∧ x ≠ y := by
        have hcard : 4 ≤ Fintype.card (PauliVec m) := by
          have : Fintype.card (PauliVec m) = 4 ^ m := by simp [PauliVec, Pauli1, Fintype.card_pi, ZMod.card]
          rw [this]; calc 4 = 4 ^ 1 := (pow_one 4).symm
            _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hne : ((Finset.univ.erase (0 : PauliVec m)).erase x).Nonempty := by
          apply Finset.card_pos.mp
          have h2 : (Finset.univ.erase (0 : PauliVec m)).card = Fintype.card (PauliVec m) - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
          have h3 : ((Finset.univ.erase (0 : PauliVec m)).erase x).card ≥ (Finset.univ.erase (0 : PauliVec m)).card - 1 := by
            by_cases h : x ∈ Finset.univ.erase (0 : PauliVec m)
            · rw [Finset.card_erase_of_mem h]
            · rw [Finset.erase_eq_of_notMem h]; omega
          omega
        obtain ⟨y, hy⟩ := hne
        exact ⟨y, (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1, (Finset.mem_erase.mp hy).1.symm⟩
      obtain ⟨y, hy, hxy⟩ := hex_y
      have hm := sp_second_moment hK1 hKlt (hEnz x hxE) hy hxy
      rw [hm.2.2.2.2.1]; exact hm.2.2.2.2.2
    linarith

/-- **Second-Moment Chebyshev Bound for Random Outer CSS (`OuterCSS m mX mZ`):**
for `m ≥ 2`, `1 ≤ K ≤ m`, `mX + mZ = m - K`, and any nonempty `E ⊆ BitVector m \ {0}`:
- `P(E ∩ A_X = ∅) ≤ 1 / (p_X * |E|)` (and when `mZ ≤ mX`, `≤ 2 * 2^{(m-K)/2} / |E|`),
- identically for `A_Z` when `mX ≤ mZ`. -/
theorem outerCSS_miss_prob_le_X {m K mX mZ : ℕ} (hm2 : 2 ≤ m) (hK1 : 1 ≤ K) (hKm : K ≤ m)
    (hsplit : mX + mZ = m - K) (hmZ : mZ ≤ mX)
    (E : Finset (BitVector m)) (hEnz : ∀ x ∈ E, x ≠ 0) (hEne : E.Nonempty) :
    ((Finset.univ.filter fun P : OuterCSS m mX mZ => ∀ x ∈ E, x ∉ xHitSet P).card : ℝ) /
      (Fintype.card (OuterCSS m mX mZ) : ℝ) ≤
    2 * (2 : ℝ) ^ (((m - K : ℕ) : ℝ) / 2) / (E.card : ℝ) := by
  haveI : Nonempty (OuterCSS m mX mZ) := outerCSS_nonempty (by omega)
  have hN_pos : (0 : ℝ) < (Fintype.card (OuterCSS m mX mZ) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hEne)
  set MX : ℝ := (2 : ℝ) ^ (m - mZ) - (2 : ℝ) ^ mX
  set pX : ℝ := MX / ((2 : ℝ) ^ m - 1)
  have hpX_pos : 0 < pX := by
    dsimp only [pX, MX]
    apply div_pos
    · have : (2 : ℝ) ^ mX < (2 : ℝ) ^ (m - mZ) := pow_lt_pow_right₀ (by norm_num) (by omega); linarith
    · have : (1 : ℝ) < (2 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (by omega); linarith
  -- Lower bound `p_X > (1/2) * 2^{-(m-K)/2}`:
  have hpX_lb : (1 / 2 : ℝ) * ((2 : ℝ) ^ (((m - K : ℕ) : ℝ) / 2))⁻¹ ≤ pX := by
    dsimp only [pX, MX]
    have h2m_gt1 : (1 : ℝ) < (2 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (by omega)
    have h2mZ_le : (2 : ℝ) ^ (mZ : ℝ) ≤ (2 : ℝ) ^ (((m - K : ℕ) : ℝ) / 2) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : (2 * mZ : ℕ) ≤ m - K := by omega
      have hcast : (2 : ℝ) * (mZ : ℝ) ≤ ((m - K : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hMX_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ (m - mZ) ≤ (2 : ℝ) ^ (m - mZ) - (2 : ℝ) ^ mX := by
      have : (2 : ℝ) ^ mX * 2 ≤ (2 : ℝ) ^ (m - mZ) := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hpow_m : (2 : ℝ) ^ (m - mZ) * (2 : ℝ) ^ mZ = (2 : ℝ) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [le_div_iff₀ (by linarith)]
    have hstep1 : (1 / 2 : ℝ) * ((2 : ℝ) ^ (((m - K : ℕ) : ℝ) / 2))⁻¹ * ((2 : ℝ) ^ m - 1) ≤
        (1 / 2 : ℝ) * ((2 : ℝ) ^ (mZ : ℝ))⁻¹ * (2 : ℝ) ^ m := by
      have hinv : ((2 : ℝ) ^ (((m - K : ℕ) : ℝ) / 2))⁻¹ ≤ ((2 : ℝ) ^ (mZ : ℝ))⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) h2mZ_le
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ (mZ : ℝ))⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
      calc (1 / 2 : ℝ) * ((2 : ℝ) ^ (((m - K : ℕ) : ℝ) / 2))⁻¹ * ((2 : ℝ) ^ m - 1)
          ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ (mZ : ℝ))⁻¹ * ((2 : ℝ) ^ m - 1) := by nlinarith
        _ ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ (mZ : ℝ))⁻¹ * (2 : ℝ) ^ m := by nlinarith
    have hstep2 : (1 / 2 : ℝ) * ((2 : ℝ) ^ (mZ : ℝ))⁻¹ * (2 : ℝ) ^ m = (1 / 2 : ℝ) * (2 : ℝ) ^ (m - mZ) := by
      rw [Real.rpow_natCast, ← hpow_m]
      field_simp [(by positivity : (2 : ℝ) ^ mZ ≠ 0)]
    linarith
  -- Random variable `Y(P) = |E ∩ xHitSet P|`:
  let Y : OuterCSS m mX mZ → ℝ := fun P => ((E.filter fun x => x ∈ xHitSet P).card : ℝ)
  have hex_other : ∀ x : BitVector m, ∃ y : BitVector m, y ≠ 0 ∧ x ≠ y := fun x => by
    have hcard : 4 ≤ Fintype.card (BitVector m) := by
      have : Fintype.card (BitVector m) = 2 ^ m := by simp [BitVector, Fintype.card_pi, ZMod.card]
      rw [this]; calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
    have hne : ((Finset.univ.erase (0 : BitVector m)).erase x).Nonempty := by
      apply Finset.card_pos.mp
      have h2 : (Finset.univ.erase (0 : BitVector m)).card = Fintype.card (BitVector m) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have h3 : ((Finset.univ.erase (0 : BitVector m)).erase x).card ≥ (Finset.univ.erase (0 : BitVector m)).card - 1 := by
        by_cases h : x ∈ Finset.univ.erase (0 : BitVector m)
        · rw [Finset.card_erase_of_mem h]
        · rw [Finset.erase_eq_of_notMem h]; omega
      omega
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1, (Finset.mem_erase.mp hy).1.symm⟩
  have hEY : (∑ P : OuterCSS m mX mZ, Y P) / (Fintype.card (OuterCSS m mX mZ) : ℝ) = pX * (E.card : ℝ) := by
    have hnat : ∑ P : OuterCSS m mX mZ, (E.filter fun x => x ∈ xHitSet P).card =
        ∑ x ∈ E, (Finset.univ.filter fun P : OuterCSS m mX mZ => x ∈ xHitSet P).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    have hcast : ∑ P : OuterCSS m mX mZ, Y P =
        ∑ x ∈ E, ((Finset.univ.filter fun P : OuterCSS m mX mZ => x ∈ xHitSet P).card : ℝ) := by
      dsimp only [Y]; exact_mod_cast hnat
    rw [hcast, Finset.sum_div]
    have hterm : ∀ x ∈ E,
        ((Finset.univ.filter fun P : OuterCSS m mX mZ => x ∈ xHitSet P).card : ℝ) /
          (Fintype.card (OuterCSS m mX mZ) : ℝ) = pX := fun x hx => by
      obtain ⟨y, hy, hxy⟩ := hex_other x
      exact (gl_neg_corr hm2 hK1 hKm hsplit (hEnz x hx) hy hxy).1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hEY2 : (∑ P : OuterCSS m mX mZ, (Y P) ^ 2) / (Fintype.card (OuterCSS m mX mZ) : ℝ) ≤
      pX * (E.card : ℝ) + (pX * (E.card : ℝ)) ^ 2 := by
    have hnat : ∑ P : OuterCSS m mX mZ, (E.filter fun x => x ∈ xHitSet P).card ^ 2 =
        ∑ x ∈ E, ∑ y ∈ E, (Finset.univ.filter fun P : OuterCSS m mX mZ => x ∈ xHitSet P ∧ y ∈ xHitSet P).card := by
      have hsq : ∀ P : OuterCSS m mX mZ, (E.filter fun x => x ∈ xHitSet P).card ^ 2 =
          ∑ x ∈ E, ∑ y ∈ E, if x ∈ xHitSet P ∧ y ∈ xHitSet P then 1 else 0 := fun P => by
        rw [Finset.card_filter, sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          by_cases hx : x ∈ xHitSet P <;> by_cases hy : y ∈ xHitSet P <;> simp [hx, hy]
      simp_rw [hsq, Finset.card_filter]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    have hcast : (∑ P : OuterCSS m mX mZ, (Y P) ^ 2) / (Fintype.card (OuterCSS m mX mZ) : ℝ) =
        ∑ x ∈ E, ∑ y ∈ E, cssXJointProb m mX mZ x y := by
      dsimp only [Y, cssXJointProb]
      have h1 : ∑ P : OuterCSS m mX mZ, ((E.filter fun x => x ∈ xHitSet P).card : ℝ) ^ 2 =
          ∑ x ∈ E, ∑ y ∈ E, ((Finset.univ.filter fun P : OuterCSS m mX mZ => x ∈ xHitSet P ∧ y ∈ xHitSet P).card : ℝ) := by
        exact_mod_cast hnat
      rw [h1, Finset.sum_div]; refine Finset.sum_congr rfl fun x _ => Finset.sum_div _ _ _
    rw [hcast]
    have hterm : ∀ x ∈ E, ∑ y ∈ E, cssXJointProb m mX mZ x y ≤ pX + (E.card : ℝ) * pX ^ 2 := by
      intro x hx
      have hdiag : cssXJointProb m mX mZ x x = pX := by
        have heq : cssXJointProb m mX mZ x x = cssXHitProb m mX mZ x := by
          unfold cssXJointProb cssXHitProb
          have hf : (Finset.univ.filter fun P : OuterCSS m mX mZ => x ∈ xHitSet P ∧ x ∈ xHitSet P) =
              Finset.univ.filter fun P : OuterCSS m mX mZ => x ∈ xHitSet P := by ext P; simp
          rw [hf]
        rw [heq]; obtain ⟨y, hy, hxy⟩ := hex_other x
        exact (gl_neg_corr hm2 hK1 hKm hsplit (hEnz x hx) hy hxy).1
      have hoff : ∀ y ∈ E.erase x, cssXJointProb m mX mZ x y ≤ pX ^ 2 := fun y hy => by
        have hm := gl_neg_corr hm2 hK1 hKm hsplit (hEnz x hx) (hEnz y (Finset.mem_erase.mp hy).2)
          (Finset.mem_erase.mp hy).1.symm
        dsimp only at hm
        dsimp only [pX, MX]
        rw [← hm.1]; exact hm.2.2.1
      rw [← Finset.add_sum_erase _ _ hx, hdiag]
      have hsum_off : ∑ y ∈ E.erase x, cssXJointProb m mX mZ x y ≤ ((E.erase x).card : ℝ) * pX ^ 2 := by
        calc _ ≤ ∑ _y ∈ E.erase x, pX ^ 2 := Finset.sum_le_sum hoff
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hle_card : ((E.erase x).card : ℝ) ≤ (E.card : ℝ) := Nat.cast_le.mpr Finset.card_erase_le
      nlinarith [sq_nonneg pX]
    calc ∑ x ∈ E, ∑ y ∈ E, cssXJointProb m mX mZ x y
        ≤ ∑ _x ∈ E, (pX + (E.card : ℝ) * pX ^ 2) := Finset.sum_le_sum hterm
      _ = pX * (E.card : ℝ) + (pX * (E.card : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  set μ := pX * (E.card : ℝ)
  have hμ_pos : 0 < μ := mul_pos hpX_pos hE_pos
  have hcheb : ((Finset.univ.filter fun P : OuterCSS m mX mZ => ∀ x ∈ E, x ∉ xHitSet P).card : ℝ) * μ ^ 2 ≤
      ∑ P : OuterCSS m mX mZ, (Y P - μ) ^ 2 := by
    calc _ = ∑ P ∈ Finset.univ.filter (fun P : OuterCSS m mX mZ => ∀ x ∈ E, x ∉ xHitSet P), (Y P - μ) ^ 2 := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun P hP => ?_
          have hY0 : Y P = 0 := by
            dsimp only [Y]
            have hemp : (E.filter fun x => x ∈ xHitSet P) = ∅ :=
              Finset.filter_eq_empty_iff.mpr (Finset.mem_filter.mp hP).2
            rw [hemp, Finset.card_empty, Nat.cast_zero]
          rw [hY0, zero_sub, neg_sq]
      _ ≤ ∑ P : OuterCSS m mX mZ, (Y P - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hvar_expand : (∑ P : OuterCSS m mX mZ, (Y P - μ) ^ 2) / (Fintype.card (OuterCSS m mX mZ) : ℝ) =
      (∑ P : OuterCSS m mX mZ, (Y P) ^ 2) / (Fintype.card (OuterCSS m mX mZ) : ℝ) - μ ^ 2 := by
    have h1 : ∀ P : OuterCSS m mX mZ, (Y P - μ) ^ 2 = (Y P) ^ 2 - 2 * μ * Y P + μ ^ 2 := fun P => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [add_div, sub_div, mul_div_assoc, hEY, mul_div_cancel_left₀ _ hN_pos.ne']
    dsimp only [μ]; ring
  have hprob_le : ((Finset.univ.filter fun P : OuterCSS m mX mZ => ∀ x ∈ E, x ∉ xHitSet P).card : ℝ) /
      (Fintype.card (OuterCSS m mX mZ) : ℝ) ≤ 1 / μ := by
    have h1 : ((Finset.univ.filter fun P : OuterStab m K => True).card : ℝ) =
        ((Finset.univ.filter fun P : OuterStab m K => True).card : ℝ) := rfl
    have h2 : ((Finset.univ.filter fun P : OuterCSS m mX mZ => ∀ x ∈ E, x ∉ xHitSet P).card : ℝ) /
        (Fintype.card (OuterCSS m mX mZ) : ℝ) * μ ^ 2 ≤ μ := by
      have ha : ((Finset.univ.filter fun P : OuterCSS m mX mZ => ∀ x ∈ E, x ∉ xHitSet P).card : ℝ) /
          (Fintype.card (OuterCSS m mX mZ) : ℝ) * μ ^ 2 ≤
          (∑ P : OuterCSS m mX mZ, (Y P) ^ 2) / (Fintype.card (OuterCSS m mX mZ) : ℝ) - μ ^ 2 := by
        rw [← hvar_expand, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hcheb hN_pos.le
      linarith
    rw [← le_div_iff₀ (sq_pos_of_pos hμ_pos)] at h2
    have h3 : μ / μ ^ 2 = 1 / μ := by field_simp [hμ_pos.ne']
    rwa [h3] at h2
  have h1_bound : 1 / μ ≤ 2 * (2 : ℝ) ^ (((m - K : ℕ) : ℝ) / 2) / (E.card : ℝ) := by
    dsimp only [μ]
    rw [div_le_div_iff₀ (mul_pos hpX_pos hE_pos) hE_pos]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (((m - K : ℕ) : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have hmul := mul_le_mul_of_nonneg_right hpX_lb (by positivity : 0 ≤ 2 * (2 : ℝ) ^ (((m - K : ℕ) : ℝ) / 2))
    have hl : (1 / 2 : ℝ) * ((2 : ℝ) ^ (((m - K : ℕ) : ℝ) / 2))⁻¹ * (2 * (2 : ℝ) ^ (((m - K : ℕ) : ℝ) / 2)) = 1 := by
      field_simp [h2pos.ne']
    nlinarith
  exact hprob_le.trans h1_bound

/-! ### Part 3: Theorems 3 and 6 (`thm:stab-concat-barrier`, `thm:css-concat-barrier`) -/

/-- **Theorem 3 (`thm:stab-concat-barrier`) — General-Stabilizer Random Outer Concatenation Barrier:**
For any `0 < α < δ ≤ 16/125`, `ε > 0`, any direct sum of inner stabilizer codes `S` of total length
`N ≥ 1`, total logical qubits `m ≤ N`, outer logical qubits `1 ≤ K ≤ m` with
`K / N ≥ R_QGV(α) + (2/3) ε`, and sublinear blocklength parameter `n_max` satisfying
`η := N * (n_max / N)^(1/4)` small enough that `α N + η < ⌊δ N⌋` and
`(2 / α) η + 2 ≤ (ε / 6) N`:
the probability that a uniformly random outer `(m - K)`-dimensional isotropic subspace `T` yields
minimum distance `≥ ⌊δ N⌋` is at most `(4 / 3) * 2^{-ε N / 2} + 1 / (2^{2 K} - 1)`. -/
theorem stab_concat_barrier
    {M N m K nMax : ℕ} {ι : Fin M → Type*} [∀ i, Fintype (ι i)]
    (zero : ∀ i, ι i) (w : ∀ i, ι i → ℕ) (hw0 : ∀ i c, w i c = 0 ↔ c = zero i)
    (n : Fin M → ℕ) (hN : ∑ i : Fin M, n i = N) (hN1 : 1 ≤ N)
    (hw_le : ∀ i c, w i c ≤ n i) (hnMax : ∀ i, n i ≤ nMax)
    (e : (∀ i, ι i) ≃ PauliVec m) (he0 : e zero = 0)
    (hmN : m ≤ N) (hK1 : 1 ≤ K) (hKm : K ≤ m)
    {α δ ε : ℝ} (hα0 : 0 < α) (hαδ : α < δ) (hδ16 : δ ≤ 16 / 125) (hε : 0 < ε)
    (hGF : ∀ z : ℝ, 0 < z → z ≤ 1 →
      (m : ℝ) - logb 2 (∑ c : (∀ i, ι i), z ^ (∑ i : Fin M, w i (c i))) +
        (N : ℝ) * α * logb 2 z ≤ (N : ℝ) * rQGV α)
    (hrate : (N : ℝ) * rQGV α + (2 / 3 : ℝ) * ε * (N : ℝ) ≤ (K : ℝ))
    {η : ℝ} (hη0 : 0 < η)
    (hcheb : (1 / 4 : ℝ) * (nMax : ℝ) * (N : ℝ) ≤ (1 / 2 : ℝ) * η ^ 2)
    (hwt_lt : α * (N : ℝ) + η < (Nat.floor (δ * (N : ℝ)) : ℝ))
    (hη_small : (2 / α) * η + 2 ≤ (1 / 6 : ℝ) * ε * (N : ℝ)) :
    let W : PauliVec m → ℕ := fun x => ∑ i : Fin M, w i (e.symm x i)
    ((Finset.univ.filter fun T : OuterStab m K =>
        ∀ x ∈ stabHitSet T, Nat.floor (δ * (N : ℝ)) ≤ W x).card : ℝ) /
      (Fintype.card (OuterStab m K) : ℝ) ≤
    (4 / 3 : ℝ) * (2 : ℝ) ^ (-(ε * (N : ℝ) / 2)) + 1 / ((2 : ℝ) ^ (2 * K) - 1) := by
  intro W
  have hN_pos : 0 < ∑ i : Fin M, n i := by omega
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard_eq : (Fintype.card (∀ i, ι i) : ℝ) ≤ (2 : ℝ) ^ ((2 * m : ℕ) : ℝ) := by
    rw [Fintype.card_congr e, Real.rpow_natCast]
    have hc : Fintype.card (PauliVec m) = 2 ^ (2 * m) := by
      have : Fintype.card (PauliVec m) = 4 ^ m := by simp [PauliVec, Pauli1, Fintype.card_pi, ZMod.card]
      rw [this, show 4 = 2 ^ 2 by norm_num, ← pow_mul]
    exact_mod_cast hc.le
  -- Apply `tilted_product_typical_set` with `B = 2 m`:
  obtain ⟨z, hz0, hz1, T, hT_wt, hT_card⟩ := tilted_product_typical_set zero w hw0 n hw_le hnMax
    hcard_eq hN_pos hα0 hη0 (by rwa [hN])
  rw [hN] at hT_wt hT_card
  -- Map `T \ {zero}` into `PauliVec m \ {0}` via `e`:
  let E : Finset (PauliVec m) := (T.erase zero).image e
  have hEnz : ∀ x ∈ E, x ≠ 0 := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    intro h0; exact (Finset.mem_erase.mp hc).1 (e.injective (h0.trans he0.symm))
  -- Lower bound `|E| ≥ 2^{m - K + ε N / 2}`:
  have hlogL : (m : ℝ) - (N : ℝ) * rQGV α ≤
      logb 2 (∑ c : (∀ i, ι i), z ^ (∑ i : Fin M, w i (c i))) - α * (N : ℝ) * logb 2 z := by
    have := hGF z hz0 hz1; linarith
  have hB_le : ((2 * m : ℕ) : ℝ) / (α * (N : ℝ)) ≤ 2 / α := by
    rw [div_le_div_iff₀ (mul_pos hα0 hN_real) hα0]
    have hmN' : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hmN
    push_cast; nlinarith
  have hT_lb : (2 : ℝ) ^ ((m - K : ℕ) + ε * (N : ℝ) / 2 + 1) ≤ (T.card : ℝ) := by
    have hexp_ge : (m - K : ℕ) + ε * (N : ℝ) / 2 + 2 ≤
        logb 2 (∑ c : (∀ i, ι i), z ^ (∑ i : Fin M, w i (c i))) - α * (N : ℝ) * logb 2 z -
          (((2 * m : ℕ) : ℝ) / (α * (N : ℝ))) * η := by
      have hmK : ((m - K : ℕ) : ℝ) = (m : ℝ) - (K : ℝ) := Nat.cast_sub hKm
      have hη_le : (((2 * m : ℕ) : ℝ) / (α * (N : ℝ))) * η ≤ (2 / α) * η :=
        mul_le_mul_of_nonneg_right hB_le hη0.le
      rw [hmK]; linarith
    have hpow_le := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_ge
    have hhalf : (1 / 2 : ℝ) * (2 : ℝ) ^ (((m - K : ℕ) : ℝ) + ε * (N : ℝ) / 2 + 2) =
        (2 : ℝ) ^ (((m - K : ℕ) : ℝ) + ε * (N : ℝ) / 2 + 1) := by
      have heq : ((m - K : ℕ) : ℝ) + ε * (N : ℝ) / 2 + 2 =
          (((m - K : ℕ) : ℝ) + ε * (N : ℝ) / 2 + 1) + 1 := by ring
      rw [heq, Real.rpow_add (by norm_num), Real.rpow_one]; ring
    nlinarith
  have hE_lb : (2 : ℝ) ^ (((m - K : ℕ) : ℝ) + ε * (N : ℝ) / 2) ≤ (E.card : ℝ) := by
    have hE_card : E.card = (T.erase zero).card := Finset.card_image_of_injective _ e.injective
    have hT_ge2 : (2 : ℝ) ≤ (T.card : ℝ) := by
      have h1 : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ (((m - K : ℕ) : ℝ) + ε * (N : ℝ) / 2 + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [show (0 : ℝ) ≤ ((m - K : ℕ) : ℝ) + ε * (N : ℝ) / 2 by positivity])
      rw [Real.rpow_one] at h1; linarith
    have hE_ge : (T.card : ℝ) - 1 ≤ (E.card : ℝ) := by
      rw [hE_card]
      by_cases h0 : zero ∈ T
      · rw [Finset.card_erase_of_mem h0, Nat.cast_sub (by exact_mod_cast (show 1 ≤ T.card by
          have : (1 : ℝ) < (T.card : ℝ) := by linarith
          exact_mod_cast this.le))]; simp
      · rw [Finset.erase_eq_of_notMem h0]; linarith
    have hdouble : (2 : ℝ) ^ (((m - K : ℕ) : ℝ) + ε * (N : ℝ) / 2 + 1) =
        2 * (2 : ℝ) ^ (((m - K : ℕ) : ℝ) + ε * (N : ℝ) / 2) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (((m - K : ℕ) : ℝ) + ε * (N : ℝ) / 2) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    linarith
  have hEne : E.Nonempty := by
    apply Finset.card_pos.mp
    have hpos : (0 : ℝ) < (E.card : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hE_lb
    exact_mod_cast hpos
  -- Every `T` achieving distance `≥ ⌊δ N⌋` misses `E`:
  have hsub : (Finset.univ.filter fun T : OuterStab m K =>
        ∀ x ∈ stabHitSet T, Nat.floor (δ * (N : ℝ)) ≤ W x) ⊆
      (Finset.univ.filter fun T : OuterStab m K => ∀ x ∈ E, x ∉ stabHitSet T) := by
    intro T hT
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hxE hxHit => ?_⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hxE
    have hge := (Finset.mem_filter.mp hT).2 (e c) hxHit
    have hlt := hT_wt c (Finset.mem_erase.mp hc).2
    have hWc : W (e c) = ∑ i : Fin M, w i (c i) := by dsimp only [W]; simp
    rw [hWc] at hge
    have hge' : (Nat.floor (δ * (N : ℝ)) : ℝ) ≤ ((∑ i : Fin M, w i (c i) : ℕ) : ℝ) := Nat.cast_le.mpr hge
    linarith
  haveI : Nonempty (OuterStab m K) := outerStab_nonempty hKm
  have hN_outer_pos : (0 : ℝ) < (Fintype.card (OuterStab m K) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmono : ((Finset.univ.filter fun T : OuterStab m K =>
        ∀ x ∈ stabHitSet T, Nat.floor (δ * (N : ℝ)) ≤ W x).card : ℝ) /
      (Fintype.card (OuterStab m K) : ℝ) ≤
      ((Finset.univ.filter fun T : OuterStab m K => ∀ x ∈ E, x ∉ stabHitSet T).card : ℝ) /
      (Fintype.card (OuterStab m K) : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hN_outer_pos.le
  have hmiss := outerStab_miss_prob_le hK1 hKm E hEnz hEne
  have hdiv_le : (4 / 3 : ℝ) * (2 : ℝ) ^ (m - K) / (E.card : ℝ) ≤ (4 / 3 : ℝ) * (2 : ℝ) ^ (-(ε * (N : ℝ) / 2)) := by
    have hE_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hEne)
    rw [div_le_iff₀ hE_pos]
    have hsplit : (2 : ℝ) ^ (-(ε * (N : ℝ) / 2)) * (2 : ℝ) ^ (((m - K : ℕ) : ℝ) + ε * (N : ℝ) / 2) =
        (2 : ℝ) ^ (m - K) := by
      rw [← Real.rpow_add (by norm_num), show -(ε * (N : ℝ) / 2) + (((m - K : ℕ) : ℝ) + ε * (N : ℝ) / 2) =
        ((m - K : ℕ) : ℝ) by ring, Real.rpow_natCast]
    have hmul := mul_le_mul_of_nonneg_left hE_lb (by positivity : 0 ≤ (4 / 3 : ℝ) * (2 : ℝ) ^ (-(ε * (N : ℝ) / 2)))
    linarith [show (4 / 3 : ℝ) * (2 : ℝ) ^ (-(ε * (N : ℝ) / 2)) * (2 : ℝ) ^ (((m - K : ℕ) : ℝ) + ε * (N : ℝ) / 2) =
      (4 / 3 : ℝ) * (2 : ℝ) ^ (m - K) by rw [mul_assoc, hsplit]]
  linarith

/-- **Theorem 6 (`thm:css-concat-barrier`) — CSS-GV Random Outer Concatenation Barrier:**
For any `0 < α < δ ≤ 1/13`, `ε > 0`, any `X/Z`-symmetric direct sum of inner CSS codes of total
length `N ≥ 1`, total logical qubits `2 ≤ m ≤ N`, outer logical qubits `1 ≤ K ≤ m` with arbitrary
stabilizer split `mX + mZ = m - K` (without loss of generality `mZ ≤ mX`; by `X/Z`-symmetry the
`mX ≤ mZ` case is identical via `outerCSSSwap`), `K / N ≥ R_CSS(α) + (2/3) ε`, and sublinear
blocklength parameter `n_max` with `α N + η < ⌊δ N⌋` and `(1 / α) η + 2 ≤ (ε / 12) N`:
the probability that a uniformly random outer CSS code achieves `d_X ≥ ⌊δ N⌋` (hence
`min(d_X, d_Z) ≥ ⌊δ N⌋`) is at most `2 * 2^{-ε N / 4}`. -/
theorem css_concat_barrier
    {M N m K mX mZ nMax : ℕ} {ι : Fin M → Type*} [∀ i, Fintype (ι i)]
    (zero : ∀ i, ι i) (w : ∀ i, ι i → ℕ) (hw0 : ∀ i c, w i c = 0 ↔ c = zero i)
    (n : Fin M → ℕ) (hN : ∑ i : Fin M, n i = N) (hN1 : 1 ≤ N)
    (hw_le : ∀ i c, w i c ≤ n i) (hnMax : ∀ i, n i ≤ nMax)
    (e : (∀ i, ι i) ≃ BitVector m) (he0 : e zero = 0)
    (hm2 : 2 ≤ m) (hmN : m ≤ N) (hK1 : 1 ≤ K) (hKm : K ≤ m)
    (hsplit : mX + mZ = m - K) (hmZ : mZ ≤ mX)
    {α δ ε : ℝ} (hα0 : 0 < α) (hαδ : α < δ) (hδ13 : δ ≤ 1 / 13) (hε : 0 < ε)
    -- `X/Z`-symmetric Theorem 5 barrier (`L_X = L_Z`, so `log₂(L_X L_Z) = 2 log₂ L_X`):
    (hGF : ∀ z : ℝ, 0 < z → z ≤ 1 →
      (m : ℝ) - 2 * logb 2 (∑ c : (∀ i, ι i), z ^ (∑ i : Fin M, w i (c i))) +
        2 * (N : ℝ) * α * logb 2 z ≤ (N : ℝ) * rCSS α)
    (hrate : (N : ℝ) * rCSS α + (2 / 3 : ℝ) * ε * (N : ℝ) ≤ (K : ℝ))
    {η : ℝ} (hη0 : 0 < η)
    (hcheb : (1 / 4 : ℝ) * (nMax : ℝ) * (N : ℝ) ≤ (1 / 2 : ℝ) * η ^ 2)
    (hwt_lt : α * (N : ℝ) + η < (Nat.floor (δ * (N : ℝ)) : ℝ))
    (hη_small : (1 / α) * η + 2 ≤ (1 / 12 : ℝ) * ε * (N : ℝ)) :
    let W : BitVector m → ℕ := fun x => ∑ i : Fin M, w i (e.symm x i)
    ((Finset.univ.filter fun P : OuterCSS m mX mZ =>
        ∀ x ∈ xHitSet P, Nat.floor (δ * (N : ℝ)) ≤ W x).card : ℝ) /
      (Fintype.card (OuterCSS m mX mZ) : ℝ) ≤
    2 * (2 : ℝ) ^ (-(ε * (N : ℝ) / 4)) := by
  intro W
  have hN_pos : 0 < ∑ i : Fin M, n i := by omega
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard_eq : (Fintype.card (∀ i, ι i) : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) := by
    rw [Fintype.card_congr e, Real.rpow_natCast]
    have hc : Fintype.card (BitVector m) = 2 ^ m := by simp [BitVector, Fintype.card_pi, ZMod.card]
    exact_mod_cast hc.le
  obtain ⟨z, hz0, hz1, T, hT_wt, hT_card⟩ := tilted_product_typical_set zero w hw0 n hw_le hnMax
    hcard_eq hN_pos hα0 hη0 (by rwa [hN])
  rw [hN] at hT_wt hT_card
  let E : Finset (BitVector m) := (T.erase zero).image e
  have hEnz : ∀ x ∈ E, x ≠ 0 := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    intro h0; exact (Finset.mem_erase.mp hc).1 (e.injective (h0.trans he0.symm))
  have hlogL : ((m : ℝ) - (N : ℝ) * rCSS α) / 2 ≤
      logb 2 (∑ c : (∀ i, ι i), z ^ (∑ i : Fin M, w i (c i))) - α * (N : ℝ) * logb 2 z := by
    have := hGF z hz0 hz1; linarith
  have hB_le : (m : ℝ) / (α * (N : ℝ)) ≤ 1 / α := by
    rw [div_le_div_iff₀ (mul_pos hα0 hN_real) hα0]
    have hmN' : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hmN
    nlinarith
  have hT_lb : (2 : ℝ) ^ (((m - K : ℕ) : ℝ) / 2 + ε * (N : ℝ) / 4 + 1) ≤ (T.card : ℝ) := by
    have hexp_ge : ((m - K : ℕ) : ℝ) / 2 + ε * (N : ℝ) / 4 + 2 ≤
        logb 2 (∑ c : (∀ i, ι i), z ^ (∑ i : Fin M, w i (c i))) - α * (N : ℝ) * logb 2 z -
          ((m : ℝ) / (α * (N : ℝ))) * η := by
      have hmK : ((m - K : ℕ) : ℝ) = (m : ℝ) - (K : ℝ) := Nat.cast_sub hKm
      have hη_le : ((m : ℝ) / (α * (N : ℝ))) * η ≤ (1 / α) * η := mul_le_mul_of_nonneg_right hB_le hη0.le
      rw [hmK]; linarith
    have hpow_le := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_ge
    have hhalf : (1 / 2 : ℝ) * (2 : ℝ) ^ (((m - K : ℕ) : ℝ) / 2 + ε * (N : ℝ) / 4 + 2) =
        (2 : ℝ) ^ (((m - K : ℕ) : ℝ) / 2 + ε * (N : ℝ) / 4 + 1) := by
      have heq : ((m - K : ℕ) : ℝ) / 2 + ε * (N : ℝ) / 4 + 2 =
          (((m - K : ℕ) : ℝ) / 2 + ε * (N : ℝ) / 4 + 1) + 1 := by ring
      rw [heq, Real.rpow_add (by norm_num), Real.rpow_one]; ring
    nlinarith
  have hE_lb : (2 : ℝ) ^ (((m - K : ℕ) : ℝ) / 2 + ε * (N : ℝ) / 4) ≤ (E.card : ℝ) := by
    have hE_card : E.card = (T.erase zero).card := Finset.card_image_of_injective _ e.injective
    have hT_ge2 : (2 : ℝ) ≤ (T.card : ℝ) := by
      have h1 : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ (((m - K : ℕ) : ℝ) / 2 + ε * (N : ℝ) / 4 + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [show (0 : ℝ) ≤ ((m - K : ℕ) : ℝ) / 2 + ε * (N : ℝ) / 4 by positivity])
      rw [Real.rpow_one] at h1; linarith
    have hE_ge : (T.card : ℝ) - 1 ≤ (E.card : ℝ) := by
      rw [hE_card]
      by_cases h0 : zero ∈ T
      · rw [Finset.card_erase_of_mem h0, Nat.cast_sub (by exact_mod_cast (show 1 ≤ T.card by
          have : (1 : ℝ) < (T.card : ℝ) := by linarith
          exact_mod_cast this.le))]; simp
      · rw [Finset.erase_eq_of_notMem h0]; linarith
    have hdouble : (2 : ℝ) ^ (((m - K : ℕ) : ℝ) / 2 + ε * (N : ℝ) / 4 + 1) =
        2 * (2 : ℝ) ^ (((m - K : ℕ) : ℝ) / 2 + ε * (N : ℝ) / 4) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (((m - K : ℕ) : ℝ) / 2 + ε * (N : ℝ) / 4) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    linarith
  have hEne : E.Nonempty := by
    apply Finset.card_pos.mp
    have hpos : (0 : ℝ) < (E.card : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hE_lb
    exact_mod_cast hpos
  have hsub : (Finset.univ.filter fun P : OuterCSS m mX mZ =>
        ∀ x ∈ xHitSet P, Nat.floor (δ * (N : ℝ)) ≤ W x) ⊆
      (Finset.univ.filter fun P : OuterCSS m mX mZ => ∀ x ∈ E, x ∉ xHitSet P) := by
    intro P hP
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hxE hxHit => ?_⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hxE
    have hge := (Finset.mem_filter.mp hP).2 (e c) hxHit
    have hlt := hT_wt c (Finset.mem_erase.mp hc).2
    have hWc : W (e c) = ∑ i : Fin M, w i (c i) := by dsimp only [W]; simp
    rw [hWc] at hge
    have hge' : (Nat.floor (δ * (N : ℝ)) : ℝ) ≤ ((∑ i : Fin M, w i (c i) : ℕ) : ℝ) := Nat.cast_le.mpr hge
    linarith
  haveI : Nonempty (OuterCSS m mX mZ) := outerCSS_nonempty (by omega)
  have hN_outer_pos : (0 : ℝ) < (Fintype.card (OuterCSS m mX mZ) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmono : ((Finset.univ.filter fun P : OuterCSS m mX mZ =>
        ∀ x ∈ xHitSet P, Nat.floor (δ * (N : ℝ)) ≤ W x).card : ℝ) /
      (Fintype.card (OuterCSS m mX mZ) : ℝ) ≤
      ((Finset.univ.filter fun P : OuterCSS m mX mZ => ∀ x ∈ E, x ∉ xHitSet P).card : ℝ) /
      (Fintype.card (OuterCSS m mX mZ) : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hN_outer_pos.le
  have hmiss := outerCSS_miss_prob_le_X hm2 hK1 hKm hsplit hmZ E hEnz hEne
  have hdiv_le : 2 * (2 : ℝ) ^ (((m - K : ℕ) : ℝ) / 2) / (E.card : ℝ) ≤ 2 * (2 : ℝ) ^ (-(ε * (N : ℝ) / 4)) := by
    have hE_pos : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hEne)
    rw [div_le_iff₀ hE_pos]
    have hsplit_pow : (2 : ℝ) ^ (-(ε * (N : ℝ) / 4)) * (2 : ℝ) ^ (((m - K : ℕ) : ℝ) / 2 + ε * (N : ℝ) / 4) =
        (2 : ℝ) ^ (((m - K : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1; ring
    have hmul := mul_le_mul_of_nonneg_left hE_lb (by positivity : 0 ≤ 2 * (2 : ℝ) ^ (-(ε * (N : ℝ) / 4)))
    linarith [show 2 * (2 : ℝ) ^ (-(ε * (N : ℝ) / 4)) * (2 : ℝ) ^ (((m - K : ℕ) : ℝ) / 2 + ε * (N : ℝ) / 4) =
      2 * (2 : ℝ) ^ (((m - K : ℕ) : ℝ) / 2) by rw [mul_assoc, hsplit_pow]]
  exact (hmono.trans hmiss).trans hdiv_le

end InfoTheory.PaperProofs.CssStabilizerGvBarriers
