import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.WalshAndCollision
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.OuterCount
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyAndWalk

/-!
# Inner Code Existence, Tilt Calculus, and Binomial Tail Bounds

Formalizes:
- Exact expectations over uniform `G ∈ 𝔽₂^{k × m}`: `E[E_s(G)] = ((1+s)^m - 1) / 2^k < (QU)⁻¹`,
  uniform distribution of `aG` for `a ≠ 0`, Hoeffding and Chernoff inner-weight tail bounds,
  and existence of the deterministic inner codes for Theorem 1 (Step 1) and Theorem 3 (Step 1).
- Elementary properties of `B_δ(t)` (derivatives, strict convexity, unique minimum at `s_δ = 1 - 2δ`
  with value `-R_GV(δ)`), `r_crit(δ)` identities (eq. `const-ids`), and binomial tail bounds
  (exponential upper bound `(e n q / j₀)^{j₀}`, Chebyshev bound, and stochastic dominance).
-/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Finset BigOperators

noncomputable section

/-! ### Uniform Matrix Expectations and Inner Code Existence -/

/-- For any nonzero `v : Fin m → ZMod 2`, the number of `k × m` matrices `G` with `G *ᵥ v = 0`
    is `2^(k * (m - 1))`. -/
lemma card_matrix_mulVec_eq_zero {k m : ℕ} (v : Fin m → ZMod 2) (hv : v ≠ 0) :
    (Finset.univ.filter (fun G : Matrix (Fin k) (Fin m) (ZMod 2) => G.mulVec v = 0)).card =
      2 ^ (k * (m - 1)) := by
  classical
  have hex : ∃ j₀ : Fin m, v j₀ ≠ 0 := by
    by_contra h; push_neg at h; exact hv (funext h)
  obtain ⟨j₀, hj₀⟩ := hex
  have hvj₀ : v j₀ = 1 := (zmod2_cases (v j₀)).resolve_left hj₀
  -- Bijection with `Fin k → ({j : Fin m // j ≠ j₀} → ZMod 2)`
  have hbij : (Finset.univ.filter (fun G : Matrix (Fin k) (Fin m) (ZMod 2) => G.mulVec v = 0)).card =
      Fintype.card (Fin k → ({j : Fin m // j ≠ j₀} → ZMod 2)) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun G _ i j => G i j.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro G₁ hG₁ G₂ hG₂ heq
      have h1 : G₁.mulVec v = 0 := (Finset.mem_filter.mp hG₁).2
      have h2 : G₂.mulVec v = 0 := (Finset.mem_filter.mp hG₂).2
      ext i j
      by_cases hj : j = j₀
      · subst hj
        have e1 := congrFun h1 i
        have e2 := congrFun h2 i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at e1 e2
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hvj₀, mul_one] at e1 e2
        have hrest : ∑ r ∈ Finset.univ.erase j, G₁ i r * v r =
            ∑ r ∈ Finset.univ.erase j, G₂ i r * v r := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hne : r ≠ j := (Finset.mem_erase.mp hr).1
          rw [congrFun (congrFun heq i) ⟨r, hne⟩]
        rw [hrest] at e1
        exact add_right_cancel (e1.trans e2.symm)
      · exact congrFun (congrFun heq i) ⟨j, hj⟩
    · intro H _
      let G : Matrix (Fin k) (Fin m) (ZMod 2) := fun i j =>
        if hj : j = j₀ then ∑ r ∈ Finset.univ.erase j₀, (if hr : r = j₀ then 0 else H i ⟨r, hr⟩ * v r)
        else H i ⟨j, hj⟩
      refine ⟨G, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        ext i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hvj₀, mul_one]
        have h1 : G i j₀ = ∑ r ∈ Finset.univ.erase j₀, G i r * v r := by
          simp only [G, dite_true]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hne : r ≠ j₀ := (Finset.mem_erase.mp hr).1
          simp [hne]
        rw [h1]
        rcases zmod2_cases (∑ r ∈ Finset.univ.erase j₀, G i r * v r) with h | h <;> simp [h] <;> decide
      · ext i j
        simp [G, j.2]
  rw [hbij, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
    show Fintype.card {j : Fin m // j = j₀} = 1 from Fintype.card_unique,
    Fintype.card_fin, ZMod.card, ← pow_mul, mul_comm]

/-- For any nonzero `a : Fin k → ZMod 2` and any `y : Fin m → ZMod 2`, the number of `k × m`
    matrices `G` with `a G = y` is `2^((k - 1) * m)`. -/
lemma card_matrix_vecMul_eq {k m : ℕ} (a : Fin k → ZMod 2) (ha : a ≠ 0) (y : Fin m → ZMod 2) :
    (Finset.univ.filter (fun G : Matrix (Fin k) (Fin m) (ZMod 2) => innerEncode G a = y)).card =
      2 ^ ((k - 1) * m) := by
  classical
  have hex : ∃ i₀ : Fin k, a i₀ ≠ 0 := by
    by_contra h; push_neg at h; exact ha (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have hai₀ : a i₀ = 1 := (zmod2_cases (a i₀)).resolve_left hi₀
  have hbij : (Finset.univ.filter (fun G : Matrix (Fin k) (Fin m) (ZMod 2) => innerEncode G a = y)).card =
      Fintype.card ({i : Fin k // i ≠ i₀} → Fin m → ZMod 2) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun G _ i j => G i.1 j) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro G₁ hG₁ G₂ hG₂ heq
      have h1 : innerEncode G₁ a = y := (Finset.mem_filter.mp hG₁).2
      have h2 : innerEncode G₂ a = y := (Finset.mem_filter.mp hG₂).2
      ext i j
      by_cases hi : i = i₀
      · subst hi
        have e1 := congrFun h1 j
        have e2 := congrFun h2 j
        simp only [innerEncode, Matrix.vecMul, dotProduct] at e1 e2
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hai₀, one_mul] at e1 e2
        have hrest : ∑ r ∈ Finset.univ.erase i, a r * G₁ r j =
            ∑ r ∈ Finset.univ.erase i, a r * G₂ r j := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hne : r ≠ i := (Finset.mem_erase.mp hr).1
          rw [congrFun (congrFun heq ⟨r, hne⟩) j]
        rw [hrest] at e1
        exact add_right_cancel (e1.trans e2.symm)
      · exact congrFun (congrFun heq ⟨i, hi⟩) j
    · intro H _
      let G : Matrix (Fin k) (Fin m) (ZMod 2) := fun i j =>
        if hi : i = i₀ then y j + ∑ r ∈ Finset.univ.erase i₀, (if hr : r = i₀ then 0 else a r * H ⟨r, hr⟩ j)
        else H ⟨i, hi⟩ j
      refine ⟨G, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        ext j
        simp only [innerEncode, Matrix.vecMul, dotProduct]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hai₀, one_mul]
        have h1 : G i₀ j = y j + ∑ r ∈ Finset.univ.erase i₀, a r * G r j := by
          simp only [G, dite_true]
          congr 1
          refine Finset.sum_congr rfl fun r hr => ?_
          have hne : r ≠ i₀ := (Finset.mem_erase.mp hr).1
          simp [hne]
        rw [h1, add_assoc]
        have hadd0 : (∑ r ∈ Finset.univ.erase i₀, a r * G r j) +
            (∑ r ∈ Finset.univ.erase i₀, a r * G r j) = 0 := by
          rcases zmod2_cases (∑ r ∈ Finset.univ.erase i₀, a r * G r j) with h | h <;> simp [h] <;> decide
        rw [hadd0, add_zero]
      · ext i j
        simp [G, i.2]
  rw [hbij, Fintype.card_fun, Fintype.card_fun, Fintype.card_subtype_compl,
    show Fintype.card {i : Fin k // i = i₀} = 1 from Fintype.card_unique,
    Fintype.card_fin, Fintype.card_fin, ZMod.card, ← pow_mul, mul_comm]

/-- Expected value of `E_s(G)` under uniform `G ∈ 𝔽₂^{k × m}` equals `((1+s)^m - 1) / 2^k`. -/
lemma avg_EsVal_eq {k m : ℕ} (s : ℝ) :
    (((2 : ℝ) ^ (k * m))⁻¹) * ∑ G : Matrix (Fin k) (Fin m) (ZMod 2), EsVal G s =
      ((1 + s) ^ m - 1) / (2 : ℝ) ^ k := by
  classical
  simp only [EsVal, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ v : Fin m → ZMod 2,
      ∑ G : Matrix (Fin k) (Fin m) (ZMod 2), (if G.mulVec v = 0 ∧ v ≠ 0 then s ^ hammingWt v else 0) =
        if v ≠ 0 then (2 : ℝ) ^ (k * (m - 1)) * s ^ hammingWt v else 0 := by
    intro v
    by_cases hv : v ≠ 0
    · rw [if_pos hv]
      have hcongr : ∑ G : Matrix (Fin k) (Fin m) (ZMod 2), (if G.mulVec v = 0 ∧ v ≠ 0 then s ^ hammingWt v else 0) =
          ∑ G : Matrix (Fin k) (Fin m) (ZMod 2), (if G.mulVec v = 0 then s ^ hammingWt v else 0) :=
        Finset.sum_congr rfl fun G _ => by simp [hv]
      rw [hcongr, ← Finset.sum_filter, Finset.sum_const, card_matrix_mulVec_eq_zero v hv, nsmul_eq_mul]
      push_cast; rfl
    · simp [hv]
  simp_rw [hinner]
  -- Sum `∑_{v ≠ 0} s^{wt(v)} = (1 + s)^m - 1`
  have hsum_all : ∑ v : Fin m → ZMod 2, s ^ hammingWt v = (1 + s) ^ m := by
    have h1 : ∀ v : Fin m → ZMod 2, s ^ hammingWt v = ∏ j : Fin m, (if v j ≠ 0 then s else 1) := by
      intro v
      rw [hammingWt_eq_sum, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun j _ => by split_ifs <;> simp
    simp_rw [h1]
    rw [(Fintype.prod_sum (fun (_ : Fin m) (b : ZMod 2) => if b ≠ 0 then s else 1)).symm]
    have hbit : ∑ b : ZMod 2, (if b ≠ 0 then s else 1) = 1 + s := by
      rw [zmod2_sum]; simp
    simp only [hbit, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum_nz : ∑ v : Fin m → ZMod 2, (if v ≠ 0 then s ^ hammingWt v else 0) = (1 + s) ^ m - 1 := by
    have hsplit := (Finset.add_sum_erase Finset.univ
      (fun v : Fin m → ZMod 2 => s ^ hammingWt v) (Finset.mem_univ (0 : Fin m → ZMod 2))).symm
    rw [hammingWt_zero, pow_zero] at hsplit
    have hfilt : ∑ v : Fin m → ZMod 2, (if v ≠ 0 then s ^ hammingWt v else 0) =
        ∑ v ∈ Finset.univ.erase (0 : Fin m → ZMod 2), s ^ hammingWt v := by
      rw [← Finset.sum_filter]
      congr 1; ext v; simp
    linarith
  by_cases hm0 : m = 0
  · subst hm0
    have hsum0 : ∑ v : Fin 0 → ZMod 2,
        (if v ≠ 0 then (2 : ℝ) ^ (k * (0 - 1)) * s ^ hammingWt v else 0) = 0 :=
      Finset.sum_eq_zero fun v _ => if_neg (not_not.mpr (Subsingleton.elim v 0))
    rw [hsum0]
    simp
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hpow : (2 : ℝ) ^ (k * (m - 1)) * (2 : ℝ) ^ k = (2 : ℝ) ^ (k * m) := by
      rw [← pow_add]
      congr 1
      have : k * (m - 1) + k = k * ((m - 1) + 1) := by ring
      rw [this, Nat.sub_add_cancel hm1]
    have hfactor : ∑ v : Fin m → ZMod 2,
        (if v ≠ 0 then (2 : ℝ) ^ (k * (m - 1)) * s ^ hammingWt v else 0) =
        (2 : ℝ) ^ (k * (m - 1)) * ((1 + s) ^ m - 1) := by
      rw [← hsum_nz, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [hfactor]
    have hne1 : (2 : ℝ) ^ (k * m) ≠ 0 := by positivity
    have hne2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [hne1, hne2]
    rw [← hpow]; ring

/-- Hoeffding lower-tail bound for uniform binary vector:
    `Pr_{y ~ Unif(𝔽₂^m)}[wt(y) < m (1/2 - ε)] ≤ exp(-2 m ε²)` for `ε ≥ 0`. -/
lemma unif_bin_hoeffding_lt (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (((2 : ℝ) ^ m)⁻¹) * ((Finset.univ.filter (fun y : Fin m → ZMod 2 =>
      (hammingWt y : ℝ) < (m : ℝ) * (1 / 2 - ε))).card : ℝ) ≤
      Real.exp (-2 * (m : ℝ) * ε ^ 2) := by
  set t : ℝ := 4 * ε
  have ht : 0 ≤ t := by positivity
  -- Markov on `exp(t * (m/2 - wt(y)))`
  have hmgf : (((2 : ℝ) ^ m)⁻¹) * ∑ y : Fin m → ZMod 2,
      Real.exp (t * ((m : ℝ) / 2 - (hammingWt y : ℝ))) = (Real.cosh (t / 2)) ^ m := by
    have hterm : ∀ y : Fin m → ZMod 2,
        Real.exp (t * ((m : ℝ) / 2 - (hammingWt y : ℝ))) =
          ∏ j : Fin m, Real.exp (t * (1 / 2 - (if y j ≠ 0 then (1 : ℝ) else 0))) := by
      intro y
      rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hammingWt_eq_sum]
      push_cast
      congr 2; ring
    simp_rw [hterm]
    rw [(Fintype.prod_sum (fun (_ : Fin m) (b : ZMod 2) =>
      Real.exp (t * (1 / 2 - (if b ≠ 0 then (1 : ℝ) else 0))))).symm]
    have hbit : ∑ b : ZMod 2, Real.exp (t * (1 / 2 - (if b ≠ 0 then (1 : ℝ) else 0))) =
        2 * Real.cosh (t / 2) := by
      rw [zmod2_sum, Real.cosh_eq]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, sub_zero, one_ne_zero, not_false_eq_true]
      have h1 : t * (1 / 2) = t / 2 := by ring
      have h2 : t * (1 / 2 - 1) = -(t / 2) := by ring
      rw [h1, h2]; ring
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hbit, mul_pow]
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [h2m]
  have hcosh_pow : (Real.cosh (t / 2)) ^ m ≤ Real.exp ((m : ℝ) * (t / 2) ^ 2 / 2) := by
    calc (Real.cosh (t / 2)) ^ m
        ≤ (Real.exp ((t / 2) ^ 2 / 2)) ^ m :=
          pow_le_pow_left₀ (Real.cosh_pos _).le (cosh_le_exp_half_sq _) m
      _ = Real.exp ((m : ℝ) * (t / 2) ^ 2 / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
  set bad := Finset.univ.filter (fun y : Fin m → ZMod 2 => (hammingWt y : ℝ) < (m : ℝ) * (1 / 2 - ε))
  have hmarkov : (bad.card : ℝ) * Real.exp (t * (m : ℝ) * ε) ≤
      ∑ y : Fin m → ZMod 2, Real.exp (t * ((m : ℝ) / 2 - (hammingWt y : ℝ))) := by
    calc (bad.card : ℝ) * Real.exp (t * (m : ℝ) * ε)
        = ∑ _y ∈ bad, Real.exp (t * (m : ℝ) * ε) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ bad, Real.exp (t * ((m : ℝ) / 2 - (hammingWt y : ℝ))) := by
          apply Finset.sum_le_sum
          intro y hy
          have hlt := (Finset.mem_filter.mp hy).2
          exact Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ ∑ y : Fin m → ZMod 2, Real.exp (t * ((m : ℝ) / 2 - (hammingWt y : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)
  have hmul : (((2 : ℝ) ^ m)⁻¹) * (bad.card : ℝ) * Real.exp (t * (m : ℝ) * ε) ≤
      Real.exp ((m : ℝ) * (t / 2) ^ 2 / 2) := by
    calc (((2 : ℝ) ^ m)⁻¹) * (bad.card : ℝ) * Real.exp (t * (m : ℝ) * ε)
        = (((2 : ℝ) ^ m)⁻¹) * ((bad.card : ℝ) * Real.exp (t * (m : ℝ) * ε)) := by ring
      _ ≤ (((2 : ℝ) ^ m)⁻¹) * ∑ y : Fin m → ZMod 2, Real.exp (t * ((m : ℝ) / 2 - (hammingWt y : ℝ))) :=
          mul_le_mul_of_nonneg_left hmarkov (by positivity)
      _ = (Real.cosh (t / 2)) ^ m := hmgf
      _ ≤ Real.exp ((m : ℝ) * (t / 2) ^ 2 / 2) := hcosh_pow
  have hdiv := (le_div_iff₀ (Real.exp_pos (t * (m : ℝ) * ε))).mpr hmul
  refine le_trans hdiv ?_
  rw [← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  simp only [t]; ring_nf; exact le_rfl

/-- Chernoff lower-tail bound for uniform binary vector:
    for `δ_in ∈ (0, 1/2)`, `Pr_{y ~ Unif(𝔽₂^m)}[wt(y) < δ_in m] ≤ 2^{-m (1 - binEnt δ_in)}`. -/
lemma unif_bin_chernoff_lt (m : ℕ) {δ_in : ℝ} (h0 : 0 < δ_in) (h1 : δ_in < 1 / 2) :
    (((2 : ℝ) ^ m)⁻¹) * ((Finset.univ.filter (fun y : Fin m → ZMod 2 =>
      (hammingWt y : ℝ) < δ_in * (m : ℝ))).card : ℝ) ≤
      (2 : ℝ) ^ (-(m : ℝ) * (1 - binEnt δ_in)) := by
  set z : ℝ := δ_in / (1 - δ_in)
  have hz0 : 0 < z := div_pos h0 (by linarith)
  have hz1 : z < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hmgf : (((2 : ℝ) ^ m)⁻¹) * ∑ y : Fin m → ZMod 2, z ^ hammingWt y = ((1 + z) / 2) ^ m := by
    have hterm : ∀ y : Fin m → ZMod 2, z ^ hammingWt y = ∏ j : Fin m, (if y j ≠ 0 then z else 1) := by
      intro y
      rw [hammingWt_eq_sum, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun j _ => by split_ifs <;> simp
    simp_rw [hterm]
    rw [(Fintype.prod_sum (fun (_ : Fin m) (b : ZMod 2) => if b ≠ 0 then z else 1)).symm]
    have hbit : ∑ b : ZMod 2, (if b ≠ 0 then z else 1) = 1 + z := by rw [zmod2_sum]; simp
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hbit, div_pow]
    ring
  set bad := Finset.univ.filter (fun y : Fin m → ZMod 2 => (hammingWt y : ℝ) < δ_in * (m : ℝ))
  have hmarkov : (bad.card : ℝ) * z ^ (δ_in * (m : ℝ)) ≤ ∑ y : Fin m → ZMod 2, z ^ hammingWt y := by
    calc (bad.card : ℝ) * z ^ (δ_in * (m : ℝ))
        = ∑ _y ∈ bad, z ^ (δ_in * (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ bad, z ^ hammingWt y := by
          apply Finset.sum_le_sum
          intro y hy
          have hlt := (Finset.mem_filter.mp hy).2
          rw [← Real.rpow_natCast z (hammingWt y)]
          exact Real.rpow_le_rpow_of_exponent_ge hz0 hz1.le hlt.le
      _ ≤ ∑ y : Fin m → ZMod 2, z ^ hammingWt y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => pow_nonneg hz0.le _)
  have hdiv : (((2 : ℝ) ^ m)⁻¹) * (bad.card : ℝ) ≤ ((1 + z) / 2) ^ m / z ^ (δ_in * (m : ℝ)) := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hz0 _)]
    calc (((2 : ℝ) ^ m)⁻¹) * (bad.card : ℝ) * z ^ (δ_in * (m : ℝ))
        = (((2 : ℝ) ^ m)⁻¹) * ((bad.card : ℝ) * z ^ (δ_in * (m : ℝ))) := by ring
      _ ≤ (((2 : ℝ) ^ m)⁻¹) * ∑ y : Fin m → ZMod 2, z ^ hammingWt y :=
          mul_le_mul_of_nonneg_left hmarkov (by positivity)
      _ = ((1 + z) / 2) ^ m := hmgf
  refine le_trans hdiv ?_
  -- Exact identity: `((1 + z) / 2)^m / z^(δ_in * m) = 2^(-m * (1 - binEnt δ_in))`
  have h1z : (1 + z) / 2 = (2 * (1 - δ_in))⁻¹ := by
    simp only [z]; field_simp [(show 1 - δ_in ≠ 0 by linarith)]; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbinEnt : binEnt δ_in = -δ_in * log2 δ_in - (1 - δ_in) * log2 (1 - δ_in) := by
    simp only [binEnt, not_or.mpr ⟨not_le.mpr h0, not_le.mpr (by linarith : δ_in < 1)⟩, if_false]
  apply le_of_eq
  rw [← Real.rpow_natCast ((1 + z) / 2) m, Real.rpow_def_of_pos (by positivity),
    Real.rpow_def_of_pos hz0, ← Real.exp_sub, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  rw [h1z, Real.log_inv, Real.log_mul (by norm_num) (by linarith),
    show Real.log z = Real.log δ_in - Real.log (1 - δ_in) from Real.log_div h0.ne' (by linarith),
    hbinEnt, log2, log2]
  field_simp [hlog2_pos.ne']
  ring

/-- Symmetry of uniform binary weight distribution: `Pr[wt(y) > (1 - δ_in) m] = Pr[wt(y) < δ_in m]`. -/
lemma unif_bin_chernoff_gt (m : ℕ) {δ_in : ℝ} (h0 : 0 < δ_in) (h1 : δ_in < 1 / 2) :
    (((2 : ℝ) ^ m)⁻¹) * ((Finset.univ.filter (fun y : Fin m → ZMod 2 =>
      (1 - δ_in) * (m : ℝ) < (hammingWt y : ℝ))).card : ℝ) ≤
      (2 : ℝ) ^ (-(m : ℝ) * (1 - binEnt δ_in)) := by
  have hcard : (Finset.univ.filter (fun y : Fin m → ZMod 2 =>
        (1 - δ_in) * (m : ℝ) < (hammingWt y : ℝ))).card =
      (Finset.univ.filter (fun y : Fin m → ZMod 2 =>
        (hammingWt y : ℝ) < δ_in * (m : ℝ))).card := by
    let flip : (Fin m → ZMod 2) ≃ (Fin m → ZMod 2) :=
      { toFun := fun y j => y j + 1
        invFun := fun y j => y j + 1
        left_inv := fun y => by ext j; rcases zmod2_cases (y j) with h | h <;> simp [h] <;> decide
        right_inv := fun y => by ext j; rcases zmod2_cases (y j) with h | h <;> simp [h] <;> decide }
    have hwt_flip : ∀ y : Fin m → ZMod 2, hammingWt (flip y) = m - hammingWt y := by
      intro y
      have hcomp : Finset.univ.filter (fun j : Fin m => flip y j ≠ 0) =
          (Finset.univ.filter (fun j : Fin m => y j ≠ 0))ᶜ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, flip]
        rcases zmod2_cases (y j) with h | h <;> simp [h] <;> decide
      rw [hammingWt, hcomp, Finset.card_compl, Fintype.card_fin, hammingWt]
    refine Finset.card_bij (fun y _ => flip y) ?_ (fun _ _ _ _ h => flip.injective h) ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [hwt_flip, Nat.cast_sub (hammingWt_le y)]
      linarith
    · intro y hy
      refine ⟨flip y, ?_, flip.left_inv y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [hwt_flip, Nat.cast_sub (hammingWt_le y)]
      linarith
  rw [hcard]
  exact unif_bin_chernoff_lt m h0 h1

/-- **Existence of good low-rate inner code (Theorem 1, Step 1).** -/
theorem exists_inner_code_low_rate {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) {s : ℝ} (hs0 : 0 < s)
    (hbound : ((2 : ℝ) ^ k * UParam m s)⁻¹ + ((2 : ℝ) ^ k - 1) * Real.exp (-2 * (k : ℝ)) < 1) :
    ∃ G : Matrix (Fin k) (Fin m) (ZMod 2),
      EsVal G s ≤ ((2 : ℝ) ^ k * UParam m s)⁻¹ + ((2 : ℝ) ^ k - 1) * Real.exp (-2 * (k : ℝ)) ∧
      ∀ a : Fin k → ZMod 2, a ≠ 0 →
        (m : ℝ) * (1 / 2 - Real.sqrt ((k : ℝ) / (m : ℝ))) ≤ (hammingWt (innerEncode G a) : ℝ) := by
  classical
  set r : ℝ := (k : ℝ) / (m : ℝ)
  set Φ : Matrix (Fin k) (Fin m) (ZMod 2) → ℝ := fun G =>
    EsVal G s + ((Finset.univ.filter (fun a : Fin k → ZMod 2 =>
      a ≠ 0 ∧ (hammingWt (innerEncode G a) : ℝ) < (m : ℝ) * (1 / 2 - Real.sqrt r))).card : ℝ)
  -- Average of `Φ` over all `G` is `≤ (QU)⁻¹ + (Q - 1) exp(-2k) < 1`
  have havg_E : (((2 : ℝ) ^ (k * m))⁻¹) * ∑ G : Matrix (Fin k) (Fin m) (ZMod 2), EsVal G s ≤
      ((2 : ℝ) ^ k * UParam m s)⁻¹ := by
    rw [avg_EsVal_eq, UParam]
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h1s : (0 : ℝ) < (1 + s) ^ m := by positivity
    rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm ((1 + s) ^ m - 1)]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr h2k.le)
  have havg_bad : (((2 : ℝ) ^ (k * m))⁻¹) *
      ∑ G : Matrix (Fin k) (Fin m) (ZMod 2),
        ((Finset.univ.filter (fun a : Fin k → ZMod 2 =>
          a ≠ 0 ∧ (hammingWt (innerEncode G a) : ℝ) < (m : ℝ) * (1 / 2 - Real.sqrt r))).card : ℝ) ≤
      ((2 : ℝ) ^ k - 1) * Real.exp (-2 * (k : ℝ)) := by
    have hswap : ∑ G : Matrix (Fin k) (Fin m) (ZMod 2),
          ((Finset.univ.filter (fun a : Fin k → ZMod 2 =>
            a ≠ 0 ∧ (hammingWt (innerEncode G a) : ℝ) < (m : ℝ) * (1 / 2 - Real.sqrt r))).card : ℝ) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin k → ZMod 2 => a ≠ 0),
          ((Finset.univ.filter (fun G : Matrix (Fin k) (Fin m) (ZMod 2) =>
            (hammingWt (innerEncode G a) : ℝ) < (m : ℝ) * (1 / 2 - Real.sqrt r))).card : ℝ) := by
      simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a ≠ 0 <;> simp [ha]
    rw [hswap, Finset.mul_sum]
    have hper_a : ∀ a ∈ Finset.univ.filter (fun a : Fin k → ZMod 2 => a ≠ 0),
        (((2 : ℝ) ^ (k * m))⁻¹) *
          ((Finset.univ.filter (fun G : Matrix (Fin k) (Fin m) (ZMod 2) =>
            (hammingWt (innerEncode G a) : ℝ) < (m : ℝ) * (1 / 2 - Real.sqrt r))).card : ℝ) ≤
          Real.exp (-2 * (k : ℝ)) := by
      intro a ha
      have hane : a ≠ 0 := (Finset.mem_filter.mp ha).2
      -- Group `G` by `y = innerEncode G a`
      have hcard_eq : (Finset.univ.filter (fun G : Matrix (Fin k) (Fin m) (ZMod 2) =>
            (hammingWt (innerEncode G a) : ℝ) < (m : ℝ) * (1 / 2 - Real.sqrt r))).card =
          2 ^ ((k - 1) * m) * (Finset.univ.filter (fun y : Fin m → ZMod 2 =>
            (hammingWt y : ℝ) < (m : ℝ) * (1 / 2 - Real.sqrt r))).card := by
        have hfiber := Finset.card_eq_sum_card_fiberwise
          (f := fun G : Matrix (Fin k) (Fin m) (ZMod 2) => innerEncode G a)
          (s := Finset.univ.filter (fun G : Matrix (Fin k) (Fin m) (ZMod 2) =>
            (hammingWt (innerEncode G a) : ℝ) < (m : ℝ) * (1 / 2 - Real.sqrt r)))
          (t := Finset.univ.filter (fun y : Fin m → ZMod 2 =>
            (hammingWt y : ℝ) < (m : ℝ) * (1 / 2 - Real.sqrt r)))
          (fun G hG => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hG).2⟩)
        rw [hfiber]
        have hconst : ∀ y ∈ Finset.univ.filter (fun y : Fin m → ZMod 2 =>
            (hammingWt y : ℝ) < (m : ℝ) * (1 / 2 - Real.sqrt r)),
            ((Finset.univ.filter (fun G : Matrix (Fin k) (Fin m) (ZMod 2) =>
              (hammingWt (innerEncode G a) : ℝ) < (m : ℝ) * (1 / 2 - Real.sqrt r))).filter
              (fun G => innerEncode G a = y)).card = 2 ^ ((k - 1) * m) := by
          intro y hy
          have hfilt : (Finset.univ.filter (fun G : Matrix (Fin k) (Fin m) (ZMod 2) =>
              (hammingWt (innerEncode G a) : ℝ) < (m : ℝ) * (1 / 2 - Real.sqrt r))).filter
              (fun G => innerEncode G a = y) =
              Finset.univ.filter (fun G : Matrix (Fin k) (Fin m) (ZMod 2) => innerEncode G a = y) := by
            ext G
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ (Finset.mem_filter.mp hy).2, h⟩⟩
          rw [hfilt, card_matrix_vecMul_eq a hane y]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hcard_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hpow : (2 : ℝ) ^ ((k - 1) * m) * (2 : ℝ) ^ m = (2 : ℝ) ^ (k * m) := by
        rw [← pow_add]; congr 1
        have : (k - 1) * m + m = ((k - 1) + 1) * m := by ring
        rw [this, Nat.sub_add_cancel hk]
      have hsimp : (((2 : ℝ) ^ (k * m))⁻¹) * ((2 : ℝ) ^ ((k - 1) * m) *
          ((Finset.univ.filter (fun y : Fin m → ZMod 2 =>
            (hammingWt y : ℝ) < (m : ℝ) * (1 / 2 - Real.sqrt r))).card : ℝ)) =
          (((2 : ℝ) ^ m)⁻¹) * ((Finset.univ.filter (fun y : Fin m → ZMod 2 =>
            (hammingWt y : ℝ) < (m : ℝ) * (1 / 2 - Real.sqrt r))).card : ℝ) := by
        have hne1 : (2 : ℝ) ^ (k * m) ≠ 0 := by positivity
        have hne2 : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [hne1, hne2]
        rw [← hpow]; ring
      rw [hsimp]
      have hhoef := unif_bin_hoeffding_lt m (Real.sqrt_nonneg r)
      have hsq : (Real.sqrt r) ^ 2 = r := Real.sq_sqrt (by positivity)
      have hexp_eq : -2 * (m : ℝ) * (Real.sqrt r) ^ 2 = -2 * (k : ℝ) := by
        rw [hsq]; simp only [r]
        have hmne : (m : ℝ) ≠ 0 := by positivity
        field_simp [hmne]
      rwa [hexp_eq] at hhoef
    calc ∑ a ∈ Finset.univ.filter (fun a : Fin k → ZMod 2 => a ≠ 0),
            (((2 : ℝ) ^ (k * m))⁻¹) *
              ((Finset.univ.filter (fun G : Matrix (Fin k) (Fin m) (ZMod 2) =>
                (hammingWt (innerEncode G a) : ℝ) < (m : ℝ) * (1 / 2 - Real.sqrt r))).card : ℝ)
        ≤ ∑ _a ∈ Finset.univ.filter (fun a : Fin k → ZMod 2 => a ≠ 0), Real.exp (-2 * (k : ℝ)) :=
          Finset.sum_le_sum hper_a
      _ = ((2 : ℝ) ^ k - 1) * Real.exp (-2 * (k : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hcard : (Finset.univ.filter (fun a : Fin k → ZMod 2 => a ≠ 0)).card = 2 ^ k - 1 := by
            have h1 : Finset.univ.filter (fun a : Fin k → ZMod 2 => a ≠ 0) = Finset.univ.erase 0 := by
              ext a; simp
            rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fun, Fintype.card_fin, ZMod.card]
          rw [hcard, Nat.cast_sub (Nat.one_le_pow k 2 (by norm_num))]
          push_cast; rfl
  have havg_Φ : (((2 : ℝ) ^ (k * m))⁻¹) * ∑ G : Matrix (Fin k) (Fin m) (ZMod 2), Φ G ≤
      ((2 : ℝ) ^ k * UParam m s)⁻¹ + ((2 : ℝ) ^ k - 1) * Real.exp (-2 * (k : ℝ)) := by
    simp only [Φ, Finset.sum_add_distrib, mul_add]
    linarith
  -- Some `G` achieves `Φ G ≤ avg Φ < 1`
  have hexG : ∃ G : Matrix (Fin k) (Fin m) (ZMod 2),
      Φ G ≤ ((2 : ℝ) ^ k * UParam m s)⁻¹ + ((2 : ℝ) ^ k - 1) * Real.exp (-2 * (k : ℝ)) := by
    by_contra hall
    push_neg at hall
    have hgt : ((2 : ℝ) ^ k * UParam m s)⁻¹ + ((2 : ℝ) ^ k - 1) * Real.exp (-2 * (k : ℝ)) <
        (((2 : ℝ) ^ (k * m))⁻¹) * ∑ G : Matrix (Fin k) (Fin m) (ZMod 2), Φ G := by
      have hsum_gt : ∑ _G : Matrix (Fin k) (Fin m) (ZMod 2),
          (((2 : ℝ) ^ k * UParam m s)⁻¹ + ((2 : ℝ) ^ k - 1) * Real.exp (-2 * (k : ℝ))) <
          ∑ G : Matrix (Fin k) (Fin m) (ZMod 2), Φ G :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun G _ => hall G)
      rw [Finset.sum_const, Finset.card_univ] at hsum_gt
      have hcardM : Fintype.card (Matrix (Fin k) (Fin m) (ZMod 2)) = 2 ^ (k * m) := by
        change Fintype.card (Fin k → Fin m → ZMod 2) = 2 ^ (k * m)
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card,
          ← pow_mul, mul_comm]
      rw [hcardM, nsmul_eq_mul] at hsum_gt
      push_cast at hsum_gt
      rw [lt_inv_mul_iff₀ (by positivity)]
      exact hsum_gt
    linarith
  obtain ⟨G, hG⟩ := hexG
  have hG_lt1 : Φ G < 1 := lt_of_le_of_lt hG hbound
  have hcount0 : (Finset.univ.filter (fun a : Fin k → ZMod 2 =>
      a ≠ 0 ∧ (hammingWt (innerEncode G a) : ℝ) < (m : ℝ) * (1 / 2 - Real.sqrt r))).card = 0 := by
    have hE_nn : 0 ≤ EsVal G s := EsVal_nonneg G hs0.le
    have hlt1 : ((Finset.univ.filter (fun a : Fin k → ZMod 2 =>
        a ≠ 0 ∧ (hammingWt (innerEncode G a) : ℝ) < (m : ℝ) * (1 / 2 - Real.sqrt r))).card : ℝ) < 1 := by
      simp only [Φ] at hG_lt1; linarith
    have hlt1_nat : (Finset.univ.filter (fun a : Fin k → ZMod 2 =>
        a ≠ 0 ∧ (hammingWt (innerEncode G a) : ℝ) < (m : ℝ) * (1 / 2 - Real.sqrt r))).card < 1 := by
      exact_mod_cast hlt1
    omega
  refine ⟨G, ?_, ?_⟩
  · simp only [Φ, hcount0, Nat.cast_zero, add_zero] at hG
    exact hG
  · intro a ha
    by_contra hlt
    push_neg at hlt
    have hmem : a ∈ Finset.univ.filter (fun a : Fin k → ZMod 2 =>
        a ≠ 0 ∧ (hammingWt (innerEncode G a) : ℝ) < (m : ℝ) * (1 / 2 - Real.sqrt r)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha, hlt⟩
    rw [Finset.card_eq_zero] at hcount0
    rw [hcount0] at hmem
    exact Finset.notMem_empty a hmem

/-- **Existence of good constant-`δ` inner code (Theorem 3, Step 1).** -/
theorem exists_inner_code_const_delta {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    {s' δ_in : ℝ} (hs0 : 0 < s') (hδ0 : 0 < δ_in) (hδ1 : δ_in < 1 / 2)
    (hbad : 2 * ((2 : ℝ) ^ k - 1) * (2 : ℝ) ^ (-(m : ℝ) * (1 - binEnt δ_in)) < 1 / 2) :
    ∃ G : Matrix (Fin k) (Fin m) (ZMod 2),
      EsVal G s' < 2 * ((2 : ℝ) ^ k * UParam m s')⁻¹ ∧
      ∀ a : Fin k → ZMod 2, a ≠ 0 →
        δ_in * (m : ℝ) ≤ (hammingWt (innerEncode G a) : ℝ) ∧
        (hammingWt (innerEncode G a) : ℝ) ≤ (1 - δ_in) * (m : ℝ) := by
  classical
  set invQU : ℝ := ((2 : ℝ) ^ k * UParam m s')⁻¹
  have hinvQU_pos : 0 < invQU := by simp only [invQU, UParam]; positivity
  set Ψ : Matrix (Fin k) (Fin m) (ZMod 2) → ℝ := fun G =>
    (2 * invQU)⁻¹ * EsVal G s' +
    ((Finset.univ.filter (fun a : Fin k → ZMod 2 =>
      a ≠ 0 ∧ ((hammingWt (innerEncode G a) : ℝ) < δ_in * (m : ℝ) ∨
        (1 - δ_in) * (m : ℝ) < (hammingWt (innerEncode G a) : ℝ)))).card : ℝ)
  have havg_E : (((2 : ℝ) ^ (k * m))⁻¹) *
      ∑ G : Matrix (Fin k) (Fin m) (ZMod 2), (2 * invQU)⁻¹ * EsVal G s' < 1 / 2 := by
    rw [← Finset.mul_sum, mul_left_comm, avg_EsVal_eq]
    have hlt : ((1 + s') ^ m - 1) / (2 : ℝ) ^ k < invQU := by
      simp only [invQU, UParam]
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm ((1 + s') ^ m - 1)]
      exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr h2k)
    calc (2 * invQU)⁻¹ * (((1 + s') ^ m - 1) / (2 : ℝ) ^ k)
        < (2 * invQU)⁻¹ * invQU := mul_lt_mul_of_pos_left hlt (by positivity)
      _ = 1 / 2 := by field_simp [hinvQU_pos.ne']
  have havg_bad : (((2 : ℝ) ^ (k * m))⁻¹) *
      ∑ G : Matrix (Fin k) (Fin m) (ZMod 2),
        ((Finset.univ.filter (fun a : Fin k → ZMod 2 =>
          a ≠ 0 ∧ ((hammingWt (innerEncode G a) : ℝ) < δ_in * (m : ℝ) ∨
            (1 - δ_in) * (m : ℝ) < (hammingWt (innerEncode G a) : ℝ)))).card : ℝ) ≤
      2 * ((2 : ℝ) ^ k - 1) * (2 : ℝ) ^ (-(m : ℝ) * (1 - binEnt δ_in)) := by
    have hswap : ∑ G : Matrix (Fin k) (Fin m) (ZMod 2),
          ((Finset.univ.filter (fun a : Fin k → ZMod 2 =>
            a ≠ 0 ∧ ((hammingWt (innerEncode G a) : ℝ) < δ_in * (m : ℝ) ∨
              (1 - δ_in) * (m : ℝ) < (hammingWt (innerEncode G a) : ℝ)))).card : ℝ) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin k → ZMod 2 => a ≠ 0),
          ((Finset.univ.filter (fun G : Matrix (Fin k) (Fin m) (ZMod 2) =>
            (hammingWt (innerEncode G a) : ℝ) < δ_in * (m : ℝ) ∨
              (1 - δ_in) * (m : ℝ) < (hammingWt (innerEncode G a) : ℝ))).card : ℝ) := by
      simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a ≠ 0 <;> simp [ha]
    rw [hswap, Finset.mul_sum]
    have hper_a : ∀ a ∈ Finset.univ.filter (fun a : Fin k → ZMod 2 => a ≠ 0),
        (((2 : ℝ) ^ (k * m))⁻¹) *
          ((Finset.univ.filter (fun G : Matrix (Fin k) (Fin m) (ZMod 2) =>
            (hammingWt (innerEncode G a) : ℝ) < δ_in * (m : ℝ) ∨
              (1 - δ_in) * (m : ℝ) < (hammingWt (innerEncode G a) : ℝ))).card : ℝ) ≤
          2 * (2 : ℝ) ^ (-(m : ℝ) * (1 - binEnt δ_in)) := by
      intro a ha
      have hane : a ≠ 0 := (Finset.mem_filter.mp ha).2
      have hcard_eq : (Finset.univ.filter (fun G : Matrix (Fin k) (Fin m) (ZMod 2) =>
            (hammingWt (innerEncode G a) : ℝ) < δ_in * (m : ℝ) ∨
              (1 - δ_in) * (m : ℝ) < (hammingWt (innerEncode G a) : ℝ))).card =
          2 ^ ((k - 1) * m) * (Finset.univ.filter (fun y : Fin m → ZMod 2 =>
            (hammingWt y : ℝ) < δ_in * (m : ℝ) ∨
              (1 - δ_in) * (m : ℝ) < (hammingWt y : ℝ))).card := by
        have hfiber := Finset.card_eq_sum_card_fiberwise
          (f := fun G : Matrix (Fin k) (Fin m) (ZMod 2) => innerEncode G a)
          (s := Finset.univ.filter (fun G : Matrix (Fin k) (Fin m) (ZMod 2) =>
            (hammingWt (innerEncode G a) : ℝ) < δ_in * (m : ℝ) ∨
              (1 - δ_in) * (m : ℝ) < (hammingWt (innerEncode G a) : ℝ)))
          (t := Finset.univ.filter (fun y : Fin m → ZMod 2 =>
            (hammingWt y : ℝ) < δ_in * (m : ℝ) ∨
              (1 - δ_in) * (m : ℝ) < (hammingWt y : ℝ)))
          (fun G hG => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hG).2⟩)
        rw [hfiber]
        have hconst : ∀ y ∈ Finset.univ.filter (fun y : Fin m → ZMod 2 =>
            (hammingWt y : ℝ) < δ_in * (m : ℝ) ∨
              (1 - δ_in) * (m : ℝ) < (hammingWt y : ℝ)),
            ((Finset.univ.filter (fun G : Matrix (Fin k) (Fin m) (ZMod 2) =>
              (hammingWt (innerEncode G a) : ℝ) < δ_in * (m : ℝ) ∨
                (1 - δ_in) * (m : ℝ) < (hammingWt (innerEncode G a) : ℝ))).filter
              (fun G => innerEncode G a = y)).card = 2 ^ ((k - 1) * m) := by
          intro y hy
          have hfilt : (Finset.univ.filter (fun G : Matrix (Fin k) (Fin m) (ZMod 2) =>
              (hammingWt (innerEncode G a) : ℝ) < δ_in * (m : ℝ) ∨
                (1 - δ_in) * (m : ℝ) < (hammingWt (innerEncode G a) : ℝ))).filter
              (fun G => innerEncode G a = y) =
              Finset.univ.filter (fun G : Matrix (Fin k) (Fin m) (ZMod 2) => innerEncode G a = y) := by
            ext G
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ (Finset.mem_filter.mp hy).2, h⟩⟩
          rw [hfilt, card_matrix_vecMul_eq a hane y]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hcard_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hpow : (2 : ℝ) ^ ((k - 1) * m) * (2 : ℝ) ^ m = (2 : ℝ) ^ (k * m) := by
        rw [← pow_add]; congr 1
        have : (k - 1) * m + m = ((k - 1) + 1) * m := by ring
        rw [this, Nat.sub_add_cancel hk]
      have hsimp : (((2 : ℝ) ^ (k * m))⁻¹) * ((2 : ℝ) ^ ((k - 1) * m) *
          ((Finset.univ.filter (fun y : Fin m → ZMod 2 =>
            (hammingWt y : ℝ) < δ_in * (m : ℝ) ∨
              (1 - δ_in) * (m : ℝ) < (hammingWt y : ℝ))).card : ℝ)) =
          (((2 : ℝ) ^ m)⁻¹) * ((Finset.univ.filter (fun y : Fin m → ZMod 2 =>
            (hammingWt y : ℝ) < δ_in * (m : ℝ) ∨
              (1 - δ_in) * (m : ℝ) < (hammingWt y : ℝ))).card : ℝ) := by
        have hne1 : (2 : ℝ) ^ (k * m) ≠ 0 := by positivity
        have hne2 : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [hne1, hne2]
        rw [← hpow]; ring
      rw [hsimp]
      have hunion_le : ((Finset.univ.filter (fun y : Fin m → ZMod 2 =>
            (hammingWt y : ℝ) < δ_in * (m : ℝ) ∨
              (1 - δ_in) * (m : ℝ) < (hammingWt y : ℝ))).card : ℝ) ≤
          ((Finset.univ.filter (fun y : Fin m → ZMod 2 =>
            (hammingWt y : ℝ) < δ_in * (m : ℝ))).card : ℝ) +
          ((Finset.univ.filter (fun y : Fin m → ZMod 2 =>
            (1 - δ_in) * (m : ℝ) < (hammingWt y : ℝ))).card : ℝ) := by
        have hsub : Finset.univ.filter (fun y : Fin m → ZMod 2 =>
            (hammingWt y : ℝ) < δ_in * (m : ℝ) ∨
              (1 - δ_in) * (m : ℝ) < (hammingWt y : ℝ)) ⊆
          (Finset.univ.filter (fun y : Fin m → ZMod 2 => (hammingWt y : ℝ) < δ_in * (m : ℝ))) ∪
          (Finset.univ.filter (fun y : Fin m → ZMod 2 => (1 - δ_in) * (m : ℝ) < (hammingWt y : ℝ))) := by
          intro y hy; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hy ⊢; exact hy
        have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        exact_mod_cast hle
      have h1 := unif_bin_chernoff_lt m hδ0 hδ1
      have h2 := unif_bin_chernoff_gt m hδ0 hδ1
      calc (((2 : ℝ) ^ m)⁻¹) * ((Finset.univ.filter (fun y : Fin m → ZMod 2 =>
              (hammingWt y : ℝ) < δ_in * (m : ℝ) ∨
                (1 - δ_in) * (m : ℝ) < (hammingWt y : ℝ))).card : ℝ)
          ≤ (((2 : ℝ) ^ m)⁻¹) * (((Finset.univ.filter (fun y : Fin m → ZMod 2 =>
              (hammingWt y : ℝ) < δ_in * (m : ℝ))).card : ℝ) +
            ((Finset.univ.filter (fun y : Fin m → ZMod 2 =>
              (1 - δ_in) * (m : ℝ) < (hammingWt y : ℝ))).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hunion_le (by positivity)
        _ ≤ 2 * (2 : ℝ) ^ (-(m : ℝ) * (1 - binEnt δ_in)) := by rw [mul_add]; linarith
    calc ∑ a ∈ Finset.univ.filter (fun a : Fin k → ZMod 2 => a ≠ 0), _
        ≤ ∑ _a ∈ Finset.univ.filter (fun a : Fin k → ZMod 2 => a ≠ 0),
            (2 * (2 : ℝ) ^ (-(m : ℝ) * (1 - binEnt δ_in))) := Finset.sum_le_sum hper_a
      _ = 2 * ((2 : ℝ) ^ k - 1) * (2 : ℝ) ^ (-(m : ℝ) * (1 - binEnt δ_in)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.filter (fun a : Fin k → ZMod 2 => a ≠ 0)).card = 2 ^ k - 1 := by
            have h1 : Finset.univ.filter (fun a : Fin k → ZMod 2 => a ≠ 0) = Finset.univ.erase 0 := by
              ext a; simp
            rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fun, Fintype.card_fin, ZMod.card]
          rw [hcard, Nat.cast_sub (Nat.one_le_pow k 2 (by norm_num))]
          push_cast; ring
  have havg_lt1 : (((2 : ℝ) ^ (k * m))⁻¹) * ∑ G : Matrix (Fin k) (Fin m) (ZMod 2), Ψ G < 1 := by
    simp only [Ψ, Finset.sum_add_distrib, mul_add]
    linarith
  have hexG : ∃ G : Matrix (Fin k) (Fin m) (ZMod 2), Ψ G < 1 := by
    by_contra hall
    push_neg at hall
    have hge : 1 ≤ (((2 : ℝ) ^ (k * m))⁻¹) * ∑ G : Matrix (Fin k) (Fin m) (ZMod 2), Ψ G := by
      have hsum_ge : ∑ _G : Matrix (Fin k) (Fin m) (ZMod 2), (1 : ℝ) ≤
          ∑ G : Matrix (Fin k) (Fin m) (ZMod 2), Ψ G :=
        Finset.sum_le_sum fun G _ => hall G
      rw [Finset.sum_const, Finset.card_univ] at hsum_ge
      have hcardM : Fintype.card (Matrix (Fin k) (Fin m) (ZMod 2)) = 2 ^ (k * m) := by
        change Fintype.card (Fin k → Fin m → ZMod 2) = 2 ^ (k * m)
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card,
          ← pow_mul, mul_comm]
      rw [hcardM, nsmul_eq_mul, mul_one] at hsum_ge
      push_cast at hsum_ge
      rw [le_inv_mul_iff₀ (by positivity)]
      linarith
    linarith
  obtain ⟨G, hG⟩ := hexG
  have hcount0 : (Finset.univ.filter (fun a : Fin k → ZMod 2 =>
      a ≠ 0 ∧ ((hammingWt (innerEncode G a) : ℝ) < δ_in * (m : ℝ) ∨
        (1 - δ_in) * (m : ℝ) < (hammingWt (innerEncode G a) : ℝ)))).card = 0 := by
    have hE_nn : 0 ≤ (2 * invQU)⁻¹ * EsVal G s' := mul_nonneg (by positivity) (EsVal_nonneg G hs0.le)
    have hlt1 : ((Finset.univ.filter (fun a : Fin k → ZMod 2 =>
        a ≠ 0 ∧ ((hammingWt (innerEncode G a) : ℝ) < δ_in * (m : ℝ) ∨
          (1 - δ_in) * (m : ℝ) < (hammingWt (innerEncode G a) : ℝ)))).card : ℝ) < 1 := by
      simp only [Ψ] at hG; linarith
    have hlt1_nat : (Finset.univ.filter (fun a : Fin k → ZMod 2 =>
        a ≠ 0 ∧ ((hammingWt (innerEncode G a) : ℝ) < δ_in * (m : ℝ) ∨
          (1 - δ_in) * (m : ℝ) < (hammingWt (innerEncode G a) : ℝ)))).card < 1 := by
      exact_mod_cast hlt1
    omega
  refine ⟨G, ?_, ?_⟩
  · simp only [Ψ, hcount0, Nat.cast_zero, add_zero] at hG
    rwa [inv_mul_lt_iff₀ (by positivity), mul_one] at hG
  · intro a ha
    have hnot : a ∉ Finset.univ.filter (fun a : Fin k → ZMod 2 =>
        a ≠ 0 ∧ ((hammingWt (innerEncode G a) : ℝ) < δ_in * (m : ℝ) ∨
          (1 - δ_in) * (m : ℝ) < (hammingWt (innerEncode G a) : ℝ))) := by
      rw [Finset.card_eq_zero] at hcount0
      rw [hcount0]; exact Finset.notMem_empty a
    rw [Finset.mem_filter] at hnot
    have hnot2 : ¬ ((hammingWt (innerEncode G a) : ℝ) < δ_in * (m : ℝ) ∨
        (1 - δ_in) * (m : ℝ) < (hammingWt (innerEncode G a) : ℝ)) :=
      fun h => hnot ⟨Finset.mem_univ a, ha, h⟩
    rw [not_or, not_lt, not_lt] at hnot2
    exact hnot2

/-! ### Tilt Calculus (`B_δ(t)`, `r_crit(δ)`) and Binomial Tail Bounds -/

/-- Exact minimum value: `B_δ(1 - 2δ) = -R_GV(δ)`. -/
lemma Bdelta_at_opt {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    Bdelta δ (1 - 2 * δ) = -RGV δ := by
  have hbinEnt : binEnt δ = -δ * log2 δ - (1 - δ) * log2 (1 - δ) := by
    simp only [binEnt, not_or.mpr ⟨not_le.mpr h0, not_le.mpr (by linarith : δ < 1)⟩, if_false]
  rw [Bdelta, RGV, hbinEnt]
  have h1p : 1 + (1 - 2 * δ) = 2 * (1 - δ) := by ring
  have h1m : 1 - (1 - 2 * δ) = 2 * δ := by ring
  rw [h1p, h1m]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2a : log2 (2 * (1 - δ)) = 1 + log2 (1 - δ) := by
    rw [log2, log2, Real.log_mul (by norm_num) (by linarith), add_div, div_self hlog2_pos.ne']
  have h2b : log2 (2 * δ) = 1 + log2 δ := by
    rw [log2, log2, Real.log_mul (by norm_num) h0.ne', add_div, div_self hlog2_pos.ne']
  rw [h2a, h2b]
  ring

/-- Quadratic lower bound on `B_δ(t) - B_δ(s_δ)` from `B_δ''(t) ≥ (1 - s_δ²) / ln 2` (eq. `B-second`). -/
lemma Bdelta_sub_opt_ge {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - (1 - 2 * δ) ^ 2) / (2 * Real.log 2) * (t - (1 - 2 * δ)) ^ 2 ≤
      Bdelta δ t - Bdelta δ (1 - 2 * δ) := by
  set s := 1 - 2 * δ
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Define `g(u) = Bdelta δ u - Bdelta δ s - ((1 - s^2) / (2 ln 2)) * (u - s)^2`
  -- `g'(u) = ((u - s) / ((1 - u^2) ln 2)) - ((1 - s^2) / ln 2) * (u - s)`
  -- Wait: for `u ∈ [0, 1)`, `1 / (1 - u^2) ≥ 1 ≥ 1 - s^2`, so `g'(u)` has the SAME sign as `u - s`!
  -- That is: `g'(u) ≥ 0` on `[s, 1)` and `g'(u) ≤ 0` on `[0, s]`, and `g(s) = 0`, so `g(t) ≥ 0`!
  -- ZERO second-derivative Taylor theorem needed — just `monotoneOn` and `antitoneOn`!
  let g : ℝ → ℝ := fun u =>
    Bdelta δ u - Bdelta δ s - (1 - s ^ 2) / (2 * Real.log 2) * (u - s) ^ 2
  have hderiv : ∀ u ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt g ((u - s) * (1 / (1 - u ^ 2) - (1 - s ^ 2)) / Real.log 2) u := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hu1 : u < 1 := hu.2
    have h1p : 0 < 1 + u := by linarith
    have h1m : 0 < 1 - u := by linarith
    have hB : HasDerivAt (Bdelta δ) ((u - s) / ((1 - u ^ 2) * Real.log 2)) u := by
      have hd1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + u)) u :=
        ((hasDerivAt_id u).const_add 1).log h1p.ne'
      have hd2 : HasDerivAt (fun x => Real.log (1 - x)) ((-1) / (1 - u)) u :=
        ((hasDerivAt_id u).const_sub 1).log h1m.ne'
      have hdB : HasDerivAt (Bdelta δ)
          (-(1 - δ) * ((1 / (1 + u)) / Real.log 2) - δ * (((-1) / (1 - u)) / Real.log 2)) u :=
        ((hd1.div_const (Real.log 2)).const_mul (-(1 - δ))).sub
          ((hd2.div_const (Real.log 2)).const_mul δ)
      convert hdB using 1
      have h1u2 : 1 - u ^ 2 ≠ 0 := by nlinarith
      field_simp [h1p.ne', h1m.ne', h1u2, hlog2.ne']
      simp only [s]; ring
    have hq : HasDerivAt (fun x => (1 - s ^ 2) / (2 * Real.log 2) * (x - s) ^ 2)
        ((1 - s ^ 2) / Real.log 2 * (u - s)) u := by
      have h1 : HasDerivAt (fun x => (x - s) ^ 2) (2 * (u - s)) u := by
        have h := ((hasDerivAt_id u).sub_const s).mul ((hasDerivAt_id u).sub_const s)
        have hfn : (fun x => (x - s) ^ 2) = fun x => (id x - s) * (id x - s) := by ext x; simp [sq]
        rw [hfn]
        convert h using 1
        simp only [id_eq]; ring
      convert h1.const_mul ((1 - s ^ 2) / (2 * Real.log 2)) using 1
      ring
    have hsub := (hB.sub_const (Bdelta δ s)).sub hq
    convert hsub using 1
    have h1u2 : 1 - u ^ 2 ≠ 0 := by nlinarith
    field_simp [h1u2, hlog2.ne']
  have hgs : g s = 0 := by simp [g]
  have hge0 : 0 ≤ g t := by
    by_cases hts : s ≤ t
    · have hmono : MonotoneOn g (Set.Icc s t) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc s t)
        · exact fun u hu => (hderiv u ⟨le_trans hs0.le hu.1, lt_of_le_of_lt hu.2 ht1⟩).continuousAt.continuousWithinAt
        · exact fun u hu => (hderiv u ⟨le_trans hs0.le (interior_subset hu).1,
            lt_of_le_of_lt (interior_subset hu).2 ht1⟩).differentiableAt.differentiableWithinAt
        · intro u hu
          have hu' := interior_subset hu
          rw [(hderiv u ⟨le_trans hs0.le hu'.1, lt_of_le_of_lt hu'.2 ht1⟩).deriv]
          have hu1 : u < 1 := lt_of_le_of_lt hu'.2 ht1
          have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [le_trans hs0.le hu'.1]
          have h1u2_le : 1 - u ^ 2 ≤ 1 := by nlinarith
          have hinv_ge : 1 ≤ 1 / (1 - u ^ 2) := (one_le_div h1u2).mpr h1u2_le
          have hdiff : 0 ≤ 1 / (1 - u ^ 2) - (1 - s ^ 2) := by nlinarith
          exact div_nonneg (mul_nonneg (by linarith [hu'.1]) hdiff) hlog2.le
      rw [← hgs]
      exact hmono ⟨le_rfl, hts⟩ ⟨hts, le_rfl⟩ hts
    · push_neg at hts
      have hanti : AntitoneOn g (Set.Icc t s) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc t s)
        · exact fun u hu => (hderiv u ⟨le_trans ht0 hu.1, lt_of_le_of_lt hu.2 hs1⟩).continuousAt.continuousWithinAt
        · exact fun u hu => (hderiv u ⟨le_trans ht0 (interior_subset hu).1,
            lt_of_le_of_lt (interior_subset hu).2 hs1⟩).differentiableAt.differentiableWithinAt
        · intro u hu
          have hu' := interior_subset hu
          rw [(hderiv u ⟨le_trans ht0 hu'.1, lt_of_le_of_lt hu'.2 hs1⟩).deriv]
          have hu1 : u < 1 := lt_of_le_of_lt hu'.2 hs1
          have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [le_trans ht0 hu'.1]
          have h1u2_le : 1 - u ^ 2 ≤ 1 := by nlinarith
          have hinv_ge : 1 ≤ 1 / (1 - u ^ 2) := (one_le_div h1u2).mpr h1u2_le
          have hdiff : 0 ≤ 1 / (1 - u ^ 2) - (1 - s ^ 2) := by nlinarith
          have hnum : (u - s) * (1 / (1 - u ^ 2) - (1 - s ^ 2)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith [hu'.2]) hdiff
          exact div_nonpos_of_nonpos_of_nonneg hnum hlog2.le
      rw [← hgs]
      exact hanti ⟨le_rfl, hts.le⟩ ⟨hts.le, le_rfl⟩ hts.le
  simp only [g] at hge0
  linarith

/-- Elementary identities (eq. `const-ids`): `r_crit(δ) - R_GV(δ) = δ log₂((1-δ)/δ) > 0`
    and `(1 - 2δ) r_crit(δ) - R_GV(δ) = -δ log₂(4δ(1-δ)) > 0`. -/
lemma rCrit_identities {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    rCrit δ - RGV δ = δ * log2 ((1 - δ) / δ) ∧
    0 < rCrit δ - RGV δ ∧
    (1 - 2 * δ) * rCrit δ - RGV δ = -δ * log2 (4 * δ * (1 - δ)) ∧
    0 < (1 - 2 * δ) * rCrit δ - RGV δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbinEnt : binEnt δ = -δ * log2 δ - (1 - δ) * log2 (1 - δ) := by
    simp only [binEnt, not_or.mpr ⟨not_le.mpr h0, not_le.mpr (by linarith : δ < 1)⟩, if_false]
  have hid1 : rCrit δ - RGV δ = δ * log2 ((1 - δ) / δ) := by
    rw [rCrit, RGV, hbinEnt]
    conv_rhs => rw [log2, Real.log_div (by linarith) h0.ne']
    simp only [log2]; ring
  have hpos1 : 0 < rCrit δ - RGV δ := by
    rw [hid1]
    apply mul_pos h0
    rw [log2]
    exact div_pos (Real.log_pos (by rw [one_lt_div h0]; linarith)) hlog2
  have hid2 : (1 - 2 * δ) * rCrit δ - RGV δ = -δ * log2 (4 * δ * (1 - δ)) := by
    rw [rCrit, RGV, hbinEnt]
    have h4 : log2 (4 * δ * (1 - δ)) = 2 + log2 δ + log2 (1 - δ) := by
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      rw [log2, Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) h0.ne',
        hlog4]
      simp only [log2]; field_simp [hlog2.ne']
    rw [h4]; ring
  have hpos2 : 0 < (1 - 2 * δ) * rCrit δ - RGV δ := by
    rw [hid2]
    have hlt1 : 4 * δ * (1 - δ) < 1 := by nlinarith
    have hpos4 : 0 < 4 * δ * (1 - δ) := by nlinarith
    have hlog_neg : Real.log (4 * δ * (1 - δ)) < 0 := Real.log_neg hpos4 hlt1
    have hlog2_neg : log2 (4 * δ * (1 - δ)) < 0 := div_neg_of_neg_of_pos hlog_neg hlog2
    nlinarith
  exact ⟨hid1, hpos1, hid2, hpos2⟩

/-- Binomial upper tail bound: for `q ∈ (0, 1)` and `1 ≤ j₀ ≤ n`,
    `Pr[Bin(n, q) ≥ j₀] ≤ (e * n * q / j₀)^{j₀}`. -/
lemma binTailGe_le_pow {n j₀ : ℕ} (hj₀ : 1 ≤ j₀) (hjn : j₀ ≤ n)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    binTailGe n q j₀ ≤ (Real.exp 1 * (n : ℝ) * q / (j₀ : ℝ)) ^ j₀ := by
  -- Use `binTailGe n q j₀ ≤ ∑_{j=j₀}^n C(n, j) q^j`? Wait: for `s ≥ 1`, Markov with `s^J`:
  -- `Pr[J ≥ j₀] ≤ s^{-j₀} (1 - q + s q)^n ≤ s^{-j₀} exp(n q (s - 1))`.
  -- Wait: if `j₀ ≤ n q`, then `e n q / j₀ ≥ e > 1`, so RHS > 1 ≥ LHS trivially!
  -- If `n q < j₀`, set `s = j₀ / (n q) > 1`:
  -- `s^{-j₀} (1 + (s - 1) q)^n ≤ s^{-j₀} exp(n q (s - 1)) = (n q / j₀)^{j₀} exp(j₀ - n q) ≤ (e n q / j₀)^{j₀}`!
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    positivity
  have hj₀_pos : (0 : ℝ) < (j₀ : ℝ) := by positivity
  by_cases htriv : (j₀ : ℝ) ≤ (n : ℝ) * q
  · -- RHS ≥ e^{j₀} ≥ 1 ≥ binTailGe n q j₀
    have hle1 : binTailGe n q j₀ ≤ 1 := by
      rw [binTailGe, ← sum_binProb_eq_one n q]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (Nat.zero_le j₀))
        (fun j _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0.le _)) (pow_nonneg (by linarith) _))
    have hbase : 1 ≤ Real.exp 1 * (n : ℝ) * q / (j₀ : ℝ) := by
      rw [one_le_div hj₀_pos]
      have he : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    exact le_trans hle1 (one_le_pow₀ hbase)
  · push_neg at htriv
    set s : ℝ := (j₀ : ℝ) / ((n : ℝ) * q)
    have hs1 : 1 < s := (one_lt_div (mul_pos hn_pos hq0)).mpr htriv
    -- Markov with `s^j`: `binTailGe n q j₀ * s^{j₀} ≤ ∑_{j=0}^n C(n,j) (sq)^j (1-q)^{n-j} = (1 - q + sq)^n`
    have hmarkov : binTailGe n q j₀ * s ^ j₀ ≤ (1 - q + s * q) ^ n := by
      rw [binTailGe, Finset.sum_mul]
      calc ∑ j ∈ Finset.Icc j₀ n, binProb n q j * s ^ j₀
          ≤ ∑ j ∈ Finset.Icc j₀ n, binProb n q j * s ^ j := by
            apply Finset.sum_le_sum
            intro j hj
            have hjj : j₀ ≤ j := (Finset.mem_Icc.mp hj).1
            have hp_nn : 0 ≤ binProb n q j :=
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0.le _)) (pow_nonneg (by linarith) _)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs1.le hjj) hp_nn
        _ ≤ ∑ j ∈ Finset.Icc 0 n, binProb n q j * s ^ j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (Nat.zero_le j₀))
              (fun j _ _ => mul_nonneg
                (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0.le _)) (pow_nonneg (by linarith) _))
                (pow_nonneg (by linarith) _))
        _ = (1 - q + s * q) ^ n := by
            have h := (add_pow (s * q) (1 - q) n).symm
            rw [add_comm (s * q) (1 - q)] at h
            rw [← h]
            have hIcc : Finset.Icc 0 n = Finset.range (n + 1) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_range]; omega
            rw [hIcc]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [binProb, mul_pow]; ring
    have h1q : 1 - q + s * q ≤ Real.exp ((s - 1) * q) := by
      have := Real.add_one_le_exp ((s - 1) * q)
      linarith
    have hexp_n : (1 - q + s * q) ^ n ≤ Real.exp ((j₀ : ℝ)) := by
      calc (1 - q + s * q) ^ n
          ≤ (Real.exp ((s - 1) * q)) ^ n :=
            pow_le_pow_left₀ (by nlinarith) h1q n
        _ = Real.exp ((n : ℝ) * ((s - 1) * q)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (j₀ : ℝ) := by
            apply Real.exp_le_exp.mpr
            have hns : (n : ℝ) * (s * q) = (j₀ : ℝ) := by
              simp only [s]; field_simp [hn_pos.ne', hq0.ne']
            nlinarith
    have hdiv : binTailGe n q j₀ ≤ Real.exp (j₀ : ℝ) / s ^ j₀ := by
      rw [le_div_iff₀ (pow_pos (by linarith) j₀)]
      exact le_trans hmarkov hexp_n
    refine le_trans hdiv (le_of_eq ?_)
    have hexp_pow : Real.exp (j₀ : ℝ) = (Real.exp 1) ^ j₀ := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hexp_pow, ← div_pow]
    congr 1
    simp only [s]
    field_simp [hn_pos.ne', hq0.ne', hj₀_pos.ne']

/-- Stochastic dominance of binomial tails: if `0 ≤ p₁ ≤ p₂ ≤ 1`, then
    `binTailLe n p₂ j₁ ≤ binTailLe n p₁ j₁`. -/
lemma binTailLe_antitone_p (n j₁ : ℕ) {p₁ p₂ : ℝ} (h0 : 0 ≤ p₁) (h12 : p₁ ≤ p₂) (h2 : p₂ ≤ 1) :
    binTailLe n p₂ j₁ ≤ binTailLe n p₁ j₁ := by
  -- Proof by induction on `n` using Pascal's identity:
  -- `binTailLe (n+1) p j₁ = (1 - p) * binTailLe n p j₁ + p * binTailLe n p (j₁ - 1)` (for `j₁ ≥ 1`)
  -- and `binTailLe (n+1) p 0 = (1 - p)^(n+1)`.
  -- Even cleaner: prove `binTailLe n p j₁` is antitone in `p` via induction on `n` for ALL `j₁`!
  induction n generalizing j₁ with
  | zero =>
    have h0val : ∀ p : ℝ, binTailLe 0 p j₁ = 1 := by
      intro p
      rw [binTailLe, Finset.sum_eq_single 0]
      · simp [binProb]
      · intro j _ hj0
        simp [binProb, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj0)]
      · intro h0; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j₁⟩) h0
    rw [h0val p₂, h0val p₁]
  | succ n ih =>
    -- First show `binTailLe n p j₁ ≤ binTailLe n p (j₁ + 1)`
    have hmono_j : ∀ (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ k, binTailLe n p k ≤ binTailLe n p (k + 1) := by
      intro p hp0 hp1 k
      rw [binTailLe, binTailLe]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.le_succ k))
        (fun j _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)) (pow_nonneg (by linarith) _))
    cases j₁ with
    | zero =>
      simp only [binTailLe, Finset.Icc_self, Finset.sum_singleton, binProb, Nat.choose_zero_right,
        Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
      exact pow_le_pow_left₀ (by linarith) (by linarith) (n + 1)
    | succ k =>
      -- Pascal recursion: `binTailLe (n + 1) p (k + 1) = (1 - p) * binTailLe n p (k + 1) + p * binTailLe n p k`
      have hrec : ∀ p : ℝ, binTailLe (n + 1) p (k + 1) =
          (1 - p) * binTailLe n p (k + 1) + p * binTailLe n p k := by
        intro p
        have hsplit : Finset.Icc 0 (k + 1) = insert 0 (Finset.Icc 1 (k + 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [binTailLe, hsplit, Finset.sum_insert (by simp)]
        have hshift : ∑ j ∈ Finset.Icc 1 (k + 1), binProb (n + 1) p j =
            ∑ j ∈ Finset.Icc 0 k, binProb (n + 1) p (j + 1) := by
          refine Finset.sum_nbij (fun j => j - 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
          · intro a ha b hb h; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_Icc] at hj
            exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
          · intro j hj; simp only [Finset.mem_Icc] at hj; congr 1; omega
        rw [hshift]
        have hpascal : ∀ j ∈ Finset.Icc 0 k,
            binProb (n + 1) p (j + 1) =
              p * binProb n p j + (1 - p) * binProb n p (j + 1) := by
          intro j _
          by_cases hjn : j ≤ n
          · by_cases hjn1 : j + 1 ≤ n
            · simp only [binProb, Nat.choose_succ_succ, Nat.cast_add]
              have hs1 : n + 1 - (j + 1) = n - j := by omega
              have hs2 : n - j = (n - (j + 1)) + 1 := by omega
              rw [hs1, pow_succ, hs2, pow_succ]
              ring
            · have hjeq : j = n := by omega
              subst hjeq
              simp only [binProb, Nat.choose_self, Nat.choose_succ_self,
                Nat.sub_self, pow_zero, mul_one, Nat.cast_one, Nat.cast_zero, zero_mul,
                pow_succ]
              ring
          · have hgt1 : n < j := by omega
            have hgt2 : n < j + 1 := by omega
            have hgt3 : n + 1 < j + 1 := by omega
            simp [binProb, Nat.choose_eq_zero_of_lt hgt1, Nat.choose_eq_zero_of_lt hgt2,
              Nat.choose_eq_zero_of_lt hgt3]
        rw [Finset.sum_congr rfl hpascal, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have h0term : binProb (n + 1) p 0 = (1 - p) * binProb n p 0 := by
          simp [binProb, pow_succ]; ring
        have hshift2 : ∑ j ∈ Finset.Icc 0 k, binProb n p (j + 1) =
            ∑ j ∈ Finset.Icc 1 (k + 1), binProb n p j := by
          refine Finset.sum_nbij (fun j => j + 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
          · intro a _ b _ h; dsimp only at h; omega
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_Icc] at hj
            exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
          · intro _ _; rfl
        rw [h0term, hshift2]
        have hcomb : (1 - p) * binProb n p 0 + (1 - p) * ∑ j ∈ Finset.Icc 1 (k + 1), binProb n p j =
            (1 - p) * binTailLe n p (k + 1) := by
          rw [← mul_add, binTailLe, hsplit, Finset.sum_insert (by simp)]
        have htailk : ∑ j ∈ Finset.Icc 0 k, binProb n p j = binTailLe n p k := rfl
        rw [htailk]
        linarith
      rw [hrec p₂, hrec p₁]
      have ih1 := ih (k + 1)
      have ih2 := ih k
      have hm := hmono_j p₂ (le_trans h0 h12) h2 k
      -- `(1-p₂) A₂ + p₂ B₂ ≤ (1-p₁) A₂ + p₁ B₂ ≤ (1-p₁) A₁ + p₁ B₁` since `B₂ ≤ A₂` and `p₁ ≤ p₂`!
      nlinarith

end

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation
