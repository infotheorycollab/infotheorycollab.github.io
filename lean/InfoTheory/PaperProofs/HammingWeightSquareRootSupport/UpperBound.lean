import InfoTheory.PaperProofs.HammingWeightSquareRootSupport.StaggeredPartitions
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Theorem 2: Square-Root Redundancy Upper Bound

Proves Theorem 2 (`thm:upper`) of `paper/hamming-weight-square-root/main.tex` from
Lemma 1 (`PeriodSeparation.lean`) and Lemma 2 (`StaggeredPartitions.lean`), conditional on
the cited Brent–Osborn–Smith Hadamard order gap theorem (`HadamardGapInput`):

For every `ε > 0`, there exists `R₀ > 0` such that for all positive integers `k, t, T` with
`t / T ≥ R₀`,
`r_T(k, t) ≤ 4t - (2 √2 - ε) √(t T)`,
uniformly over `k`.
-/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.HammingWeightSquareRoot

/-! ### 1. Exponential Moment Bound `cosh u ≤ exp(u^2 / 2)` -/

/-- Elementary inequality `(e^u + e^{-u}) / 2 ≤ exp(u^2 / 2)` for all `u ∈ ℝ`. -/
lemma cosh_le_exp_half_sq (u : ℝ) :
    (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) := by
  -- Reduce to `u ≥ 0` by evenness.
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x → (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) by
    rcases le_total 0 u with hu | hu
    · exact hnonneg u hu
    · have h := hnonneg (-u) (by linarith)
      simpa [add_comm] using h
  intro x hx
  -- Step 1: `k(t) = t * (e^t + e^{-t}) - (e^t - e^{-t}) ≥ 0` for `t ≥ 0`.
  let k : ℝ → ℝ := fun t => t * (Real.exp t + Real.exp (-t)) - (Real.exp t - Real.exp (-t))
  have hk_deriv : ∀ t : ℝ, HasDerivAt k (t * (Real.exp t - Real.exp (-t))) t := by
    intro t
    have he1 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    have he2 : HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-t)) t := by
      have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      have heq : (fun y => Real.exp (-y)) = Real.exp ∘ Neg.neg := rfl
      rw [heq]; convert h using 1; ring
    have hsum : HasDerivAt (fun y => Real.exp y + Real.exp (-y)) (Real.exp t - Real.exp (-t)) t := by
      convert he1.add he2 using 1
    have hdiff : HasDerivAt (fun y => Real.exp y - Real.exp (-y)) (Real.exp t + Real.exp (-t)) t := by
      convert he1.sub he2 using 1
      ring
    have hprod := (hasDerivAt_id t).mul hsum
    have hfun : k = (id * fun y => Real.exp y + Real.exp (-y)) - (fun y => Real.exp y - Real.exp (-y)) := by
      funext y; simp [k]
    rw [hfun]
    convert hprod.sub hdiff using 1
    simp
  have hk_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ k t := by
    intro t ht
    have hmono : MonotoneOn k (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun y _ => (hk_deriv y).continuousAt.continuousWithinAt
      · exact fun y _ => (hk_deriv y).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Ici] at hy
        have hy0 : 0 < y := hy
        rw [(hk_deriv y).deriv]
        have hle : Real.exp (-y) ≤ Real.exp y := Real.exp_le_exp.mpr (by linarith)
        exact mul_nonneg (le_of_lt hy0) (sub_nonneg.mpr hle)
    have hk0 : k 0 = 0 := by simp [k]
    rw [← hk0]
    exact hmono (Set.mem_Ici.mpr le_rfl) ht ht
  -- Step 2: `φ(t) = t^2 / 2 - log((e^t + e^{-t}) / 2)` has derivative `k(t) / (e^t + e^{-t}) ≥ 0`.
  let c : ℝ → ℝ := fun t => (Real.exp t + Real.exp (-t)) / 2
  have hc_pos : ∀ t : ℝ, 0 < c t := fun t => by
    dsimp [c]; positivity
  let φ : ℝ → ℝ := fun t => t ^ 2 / 2 - Real.log (c t)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (k t / (Real.exp t + Real.exp (-t))) t := by
    intro t
    have h1 : HasDerivAt (fun y => y ^ 2 / 2) t t := by
      have := (hasDerivAt_pow 2 t).div_const 2
      convert this using 1; ring
    have he1 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    have he2 : HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-t)) t := by
      have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      have heq : (fun y => Real.exp (-y)) = Real.exp ∘ Neg.neg := rfl
      rw [heq]; convert h using 1; ring
    have hc_deriv : HasDerivAt c ((Real.exp t - Real.exp (-t)) / 2) t := by
      have hsum : HasDerivAt (fun y => Real.exp y + Real.exp (-y)) (Real.exp t - Real.exp (-t)) t := by
        convert he1.add he2 using 1
      exact hsum.div_const 2
    have hlog := hc_deriv.log (ne_of_gt (hc_pos t))
    convert h1.sub hlog using 1
    have hpos : Real.exp t + Real.exp (-t) ≠ 0 := ne_of_gt (by positivity)
    dsimp [c, k]
    field_simp [hpos]
  have hφ_mono : MonotoneOn φ (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y _ => (hφ_deriv y).continuousAt.continuousWithinAt
    · exact fun y _ => (hφ_deriv y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hφ_deriv y).deriv]
      exact div_nonneg (hk_nonneg y (le_of_lt hy)) (by positivity)
  have hφ0 : φ 0 = 0 := by simp [φ, c]
  have hφx : 0 ≤ φ x := by
    rw [← hφ0]; exact hφ_mono (Set.mem_Ici.mpr le_rfl) hx hx
  have hlog_le : Real.log (c x) ≤ x ^ 2 / 2 := by dsimp [φ] at hφx; linarith
  calc c x = Real.exp (Real.log (c x)) := (Real.exp_log (hc_pos x)).symm
    _ ≤ Real.exp (x ^ 2 / 2) := Real.exp_le_exp.mpr hlog_le

/-! ### 2. Probabilistic Existence of Low-Correlation Suffix Strings -/

/-- Sign encoding of a bit: `false ↦ +1`, `true ↦ -1`. -/
def boolSign (b : Bool) : ℤ := if b then -1 else 1

lemma boolSign_sq (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> simp [boolSign]

lemma boolSign_eq_iff (a b : Bool) : boolSign a * boolSign b = if a = b then 1 else -1 := by
  cases a <;> cases b <;> simp [boolSign]

/-- Relation between Hamming distance and sign inner product for length-`r` binary strings:
    `2 * d(u, v) = r - ∑_i boolSign(u i) * boolSign(v i)`. -/
lemma two_mul_hammingDist_eq_sub_dot {r : ℕ} (u v : Fin r → Bool) :
    (2 * hammingDist u v : ℤ) = (r : ℤ) - ∑ i : Fin r, boolSign (u i) * boolSign (v i) := by
  have hterm : ∀ i : Fin r,
      (1 : ℤ) - boolSign (u i) * boolSign (v i) = if u i ≠ v i then 2 else 0 := by
    intro i; cases u i <;> cases v i <;> simp [boolSign]
  have hsum : (r : ℤ) - ∑ i : Fin r, boolSign (u i) * boolSign (v i) =
      ∑ i : Fin r, (if u i ≠ v i then (2 : ℤ) else 0) := by
    have hr : (r : ℤ) = ∑ _i : Fin r, (1 : ℤ) := by simp
    conv_lhs => rw [hr, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => hterm i)
  rw [hsum]
  rw [hammingDist, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  by_cases h : u i ≠ v i <;> simp [h]

/-- Existence of `M` binary strings of length `H` whose pairwise sign inner products
    are all at most `b`, whenever `M^2 * exp(-b^2 / (2 H)) < 1`. -/
theorem exists_suffix_strings {M H b : ℕ} (hH : 0 < H) (hb : 0 < b)
    (hcond : (M : ℝ) ^ 2 * Real.exp (-((b : ℝ) ^ 2 / (2 * (H : ℝ)))) < 1) :
    ∃ s : Fin M → (Fin H → Bool),
      ∀ r₁ r₂ : Fin M, r₁ ≠ r₂ →
        ∑ h : Fin H, boolSign (s r₁ h) * boolSign (s r₂ h) ≤ (b : ℤ) := by
  let Ω := Fin M → (Fin H → Bool)
  let u : ℝ := (b : ℝ) / (H : ℝ)
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hu_pos : 0 < u := div_pos hb_pos hH_pos
  -- Moment generating function for a fixed `x : Fin H → Bool` summed over `y : Fin H → Bool`:
  have hmgf_single : ∀ x : Fin H → Bool,
      ∑ y : Fin H → Bool,
        Real.exp (u * ((∑ h : Fin H, boolSign (x h) * boolSign (y h) : ℤ) : ℝ)) =
      (Real.exp u + Real.exp (-u)) ^ H := by
    intro x
    have hexp_prod : ∀ y : Fin H → Bool,
        Real.exp (u * ((∑ h : Fin H, boolSign (x h) * boolSign (y h) : ℤ) : ℝ)) =
        ∏ h : Fin H, Real.exp (u * ((boolSign (x h) * boolSign (y h) : ℤ) : ℝ)) := by
      intro y
      rw [Int.cast_sum, Finset.mul_sum, Real.exp_sum]
    simp_rw [hexp_prod]
    have hps := Fintype.prod_sum
      (fun (h : Fin H) (bit : Bool) => Real.exp (u * ((boolSign (x h) * boolSign bit : ℤ) : ℝ)))
    rw [← hps]
    have hbit : ∀ h : Fin H,
        (∑ bit : Bool, Real.exp (u * ((boolSign (x h) * boolSign bit : ℤ) : ℝ))) =
        Real.exp u + Real.exp (-u) := by
      intro h
      rw [Fintype.sum_bool]
      cases x h <;> simp [boolSign, add_comm]
    simp_rw [hbit]
    simp
  -- Bad event for an ordered pair `(r₁, r₂)` with `r₁ ≠ r₂`.
  let Bad : Fin M → Fin M → Finset Ω := fun r₁ r₂ =>
    Finset.univ.filter (fun ω : Ω =>
      (b : ℤ) < ∑ h : Fin H, boolSign (ω r₁ h) * boolSign (ω r₂ h))
  -- Bound `(Bad r₁ r₂).card ≤ exp(-b^2 / (2 H)) * Fintype.card Ω`.
  have hbad_card : ∀ r₁ r₂ : Fin M, r₁ ≠ r₂ →
      ((Bad r₁ r₂).card : ℝ) ≤
        Real.exp (-((b : ℝ) ^ 2 / (2 * (H : ℝ)))) * (Fintype.card Ω : ℝ) := by
    intro r₁ r₂ hne
    -- Equivalence splitting `Ω` into coordinate `r₂` and all other coordinates `{r // r ≠ r₂}`.
    let e : Ω ≃ (Fin H → Bool) × ({ r : Fin M // r ≠ r₂ } → (Fin H → Bool)) :=
      { toFun := fun ω => (ω r₂, fun r => ω r.val)
        invFun := fun p r => if h : r = r₂ then p.1 else p.2 ⟨r, h⟩
        left_inv := fun ω => by funext r; by_cases h : r = r₂ <;> simp [h]
        right_inv := fun p => by
          apply Prod.ext
          · simp
          · funext r; simp [r.property] }
    -- Sum `exp(u * dot)` over all `ω : Ω`.
    have hsum_all :
        ∑ ω : Ω, Real.exp (u * ((∑ h : Fin H, boolSign (ω r₁ h) * boolSign (ω r₂ h) : ℤ) : ℝ)) =
        ((Real.exp u + Real.exp (-u)) / 2) ^ H * (Fintype.card Ω : ℝ) := by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hinner : ∀ rest : { r : Fin M // r ≠ r₂ } → (Fin H → Bool),
          ∑ y : Fin H → Bool,
            Real.exp (u * ((∑ h : Fin H, boolSign (e.symm (y, rest) r₁ h) *
              boolSign (e.symm (y, rest) r₂ h) : ℤ) : ℝ)) =
          (Real.exp u + Real.exp (-u)) ^ H := by
        intro rest
        have h1 : ∀ y : Fin H → Bool, e.symm (y, rest) r₁ = rest ⟨r₁, hne⟩ := fun y => by
          dsimp [e]; rw [dif_neg hne]
        have h2 : ∀ y : Fin H → Bool, e.symm (y, rest) r₂ = y := fun y => by
          dsimp [e]; rw [dif_pos rfl]
        simp_rw [h1, h2]
        exact hmgf_single (rest ⟨r₁, hne⟩)
      rw [Finset.sum_comm]
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard_eq : Fintype.card Ω =
          Fintype.card (Fin H → Bool) * Fintype.card ({ r : Fin M // r ≠ r₂ } → (Fin H → Bool)) := by
        rw [Fintype.card_congr e, Fintype.card_prod]
      have hcard_H : (Fintype.card (Fin H → Bool) : ℝ) = 2 ^ H := by
        simp [Fintype.card_fun]
      rw [hcard_eq, Nat.cast_mul, hcard_H]
      have hpow : ((Real.exp u + Real.exp (-u)) / 2) ^ H * 2 ^ H =
          (Real.exp u + Real.exp (-u)) ^ H := by
        rw [div_pow, div_mul_cancel₀ _ (by positivity)]
      rw [← mul_assoc, hpow, mul_comm]
    -- Apply Markov inequality on `Bad r₁ r₂`.
    have hmarkov : ((Bad r₁ r₂).card : ℝ) * Real.exp (u * (b : ℝ)) ≤
        ∑ ω : Ω, Real.exp (u * ((∑ h : Fin H, boolSign (ω r₁ h) * boolSign (ω r₂ h) : ℤ) : ℝ)) := by
      calc ((Bad r₁ r₂).card : ℝ) * Real.exp (u * (b : ℝ))
          = ∑ _ω ∈ Bad r₁ r₂, Real.exp (u * (b : ℝ)) := by simp
        _ ≤ ∑ ω ∈ Bad r₁ r₂,
              Real.exp (u * ((∑ h : Fin H, boolSign (ω r₁ h) * boolSign (ω r₂ h) : ℤ) : ℝ)) := by
            apply Finset.sum_le_sum; intro ω hω
            have hgt : (b : ℤ) < ∑ h : Fin H, boolSign (ω r₁ h) * boolSign (ω r₂ h) :=
              (Finset.mem_filter.mp hω).2
            have hgt_r : (b : ℝ) < ((∑ h : Fin H, boolSign (ω r₁ h) * boolSign (ω r₂ h) : ℤ) : ℝ) := by
              exact_mod_cast hgt
            exact Real.exp_le_exp.mpr (by nlinarith)
        _ ≤ ∑ ω : Ω,
              Real.exp (u * ((∑ h : Fin H, boolSign (ω r₁ h) * boolSign (ω r₂ h) : ℤ) : ℝ)) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => le_of_lt (Real.exp_pos _))
    -- Use `cosh_le_exp_half_sq`.
    have hcosh : ((Real.exp u + Real.exp (-u)) / 2) ^ H ≤ Real.exp ((H : ℝ) * (u ^ 2 / 2)) := by
      calc ((Real.exp u + Real.exp (-u)) / 2) ^ H
          ≤ (Real.exp (u ^ 2 / 2)) ^ H :=
            pow_le_pow_left₀ (by positivity) (cosh_le_exp_half_sq u) H
        _ = Real.exp ((H : ℝ) * (u ^ 2 / 2)) := (Real.exp_nat_mul _ H).symm
    have hle : ((Bad r₁ r₂).card : ℝ) * Real.exp (u * (b : ℝ)) ≤
        Real.exp ((H : ℝ) * (u ^ 2 / 2)) * (Fintype.card Ω : ℝ) := by
      rw [hsum_all] at hmarkov
      exact le_trans hmarkov (mul_le_mul_of_nonneg_right hcosh (Nat.cast_nonneg _))
    -- Divide by `exp(u * b)` and simplify `(H * u^2 / 2) - u * b = -b^2 / (2 * H)`.
    have hdiv : ((Bad r₁ r₂).card : ℝ) ≤
        Real.exp ((H : ℝ) * (u ^ 2 / 2) - u * (b : ℝ)) * (Fintype.card Ω : ℝ) := by
      have h1 := (le_div_iff₀ (Real.exp_pos (u * (b : ℝ)))).mpr hle
      rw [mul_div_right_comm, ← Real.exp_sub] at h1
      exact h1
    have hexp_eq : (H : ℝ) * (u ^ 2 / 2) - u * (b : ℝ) = -((b : ℝ) ^ 2 / (2 * (H : ℝ))) := by
      dsimp [u]; field_simp [ne_of_gt hH_pos]; ring
    rwa [hexp_eq] at hdiv
  -- Union bound over all ordered pairs `(r₁, r₂)` with `r₁ ≠ r₂`.
  let pairs := (Finset.univ : Finset (Fin M × Fin M)).filter (fun p => p.1 ≠ p.2)
  let U : Finset Ω := pairs.biUnion (fun p => Bad p.1 p.2)
  have hU_lt : (U.card : ℝ) < (Fintype.card Ω : ℝ) := by
    have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hU_le : (U.card : ℝ) ≤ ∑ p ∈ pairs, ((Bad p.1 p.2).card : ℝ) := by
      have := Finset.card_biUnion_le (s := pairs) (t := fun p => Bad p.1 p.2)
      exact_mod_cast this
    have hpairs_le : (pairs.card : ℝ) ≤ (M : ℝ) ^ 2 := by
      have h1 : pairs.card ≤ (Finset.univ : Finset (Fin M × Fin M)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : (Finset.univ : Finset (Fin M × Fin M)).card = M * M := by simp
      have : (pairs.card : ℝ) ≤ ((M * M : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      push_cast at this; nlinarith
    calc (U.card : ℝ)
        ≤ ∑ p ∈ pairs, ((Bad p.1 p.2).card : ℝ) := hU_le
      _ ≤ ∑ _p ∈ pairs, (Real.exp (-((b : ℝ) ^ 2 / (2 * (H : ℝ)))) * (Fintype.card Ω : ℝ)) := by
          apply Finset.sum_le_sum; intro p hp
          exact hbad_card p.1 p.2 (Finset.mem_filter.mp hp).2
      _ = (pairs.card : ℝ) * (Real.exp (-((b : ℝ) ^ 2 / (2 * (H : ℝ)))) * (Fintype.card Ω : ℝ)) := by
          simp
      _ ≤ (M : ℝ) ^ 2 * (Real.exp (-((b : ℝ) ^ 2 / (2 * (H : ℝ)))) * (Fintype.card Ω : ℝ)) := by
          apply mul_le_mul_of_nonneg_right hpairs_le (by positivity)
      _ = ((M : ℝ) ^ 2 * Real.exp (-((b : ℝ) ^ 2 / (2 * (H : ℝ))))) * (Fintype.card Ω : ℝ) := by ring
      _ < 1 * (Fintype.card Ω : ℝ) := mul_lt_mul_of_pos_right hcond hcard_pos
      _ = (Fintype.card Ω : ℝ) := one_mul _
  -- Hence `U ≠ Finset.univ`, so there exists `ω ∉ U`.
  have hU_ne : U ≠ Finset.univ := by
    intro heq
    rw [heq, Finset.card_univ] at hU_lt
    exact lt_irrefl _ hU_lt
  have hex : ∃ ω : Ω, ω ∉ U := by
    by_contra hall
    push_neg at hall
    apply hU_ne
    ext ω; simp [hall ω]
  rcases hex with ⟨ω, hω⟩
  refine ⟨ω, fun r₁ r₂ hne => ?_⟩
  by_contra hgt
  push_neg at hgt
  apply hω
  exact Finset.mem_biUnion.mpr ⟨(r₁, r₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩

/-! ### 3. Exact-Weight Parity Sequence (`T = 1`) Satisfying Equation (2) -/

set_option maxHeartbeats 800000 in
/-- Exact-weight (`T = 1`) existence: for every `ε > 0`, for all sufficiently large `t`,
    there exists `r ≤ 4t - (2 √2 - ε) √t` and an infinite sequence `p : ℕ → (Fin r → Bool)`
    satisfying `d(p i, p (i + j)) ≥ 2t + 1 - j` for all `i ≥ 0` and `1 ≤ j ≤ 2t`. -/
theorem exists_exact_weight_sequence (gap : HadamardGapInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₁ : ℕ, 1 ≤ T₁ ∧ ∀ t : ℕ, T₁ ≤ t →
      ∃ r : ℕ, (r : ℝ) ≤ 4 * (t : ℝ) - (2 * Real.sqrt 2 - ε) * Real.sqrt (t : ℝ) ∧
        ∃ p : ℕ → (Fin r → Bool),
          ∀ i j : ℕ, 1 ≤ j → j ≤ 2 * t → 2 * t + 1 - j ≤ hammingDist (p i) (p (i + j)) := by
  obtain ⟨T₀, hT₀3, hquant⟩ := lemma1_quantitative gap
  -- Asymptotic thresholds for:
  -- (a) `H ≤ t^(2/3)` so `(2t+1)^2 * exp(-b^2 / (2H)) < 1`;
  -- (b) `D ≥ (2 √2 - ε/2) √t` and `2 + b ≤ (ε/2) √t`.
  -- From `lemma1_mKmin_asymp` and `lemma1_L_asymp`, get `T_asymp` where:
  --   `m K_* / √t > 2 √2 - ε/4` and `L / √(2t) > 1 - ε / (16 √2)`.
  have h1 := Metric.tendsto_atTop.mp (lemma1_mKmin_asymp gap) (ε / 4) (by linarith)
  obtain ⟨Ta, hTa⟩ := h1
  have h2 := Metric.tendsto_atTop.mp (lemma1_L_asymp gap) (ε / (16 * Real.sqrt 2)) (by positivity)
  obtain ⟨Tb, hTb⟩ := h2
  -- Power thresholds for `H ≤ t^(2/3)`, `(2t+1)^2 * exp(-t^(2/15)/2) < 1`, and `2 + b ≤ (ε/2) √t`.
  obtain ⟨Yc, _, hYc⟩ := exists_rpow_ge (p := (1 : ℝ) / 10) (by norm_num) (10 / ε + 10)
  obtain ⟨Yd, _, hYd⟩ := exists_rpow_ge (p := (1 : ℝ) / 15) (by norm_num) 200
  obtain ⟨Ye, _, hYe⟩ := exists_rpow_ge (p := (1 : ℝ) / 48) (by norm_num) (40000 * (1 + gap.C) + 100)
  obtain ⟨Yf, _, hYf⟩ := exists_rpow_ge (p := (1 : ℝ) / 2) (by norm_num) (100 / ε + 100)
  let Y := max (max Yc Yd) (max (max Ye Yf) (Real.exp (64 / ε)))
  let T₁ := max (max T₀ (max Ta Tb)) (max (Nat.ceil Y) 100)
  refine ⟨T₁, by omega, fun t ht => ?_⟩
  have htT₀ : T₀ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have htTa : Ta ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) ht)
  have htTb : Tb ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) ht)
  have htY : Y ≤ (t : ℝ) := le_trans (Nat.le_ceil Y)
    (by exact_mod_cast (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht)))
  have ht100 : 100 ≤ t := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
  have ht3 : 3 ≤ t := le_trans hT₀3 htT₀
  obtain ⟨hm2, hL_ord, hK_ord, _, hK_bounds, _, ⟨hxK_nonneg, hxK_le⟩,
    hL_half, hL_le, hx_pow, _, hsep, h2L_le_Pmin⟩ := hquant t htT₀
  obtain ⟨_, hm_log, _, hm_pow⟩ := numPartitions_bounds ht3
  let m := numPartitions t
  let L := blockL t
  let K : Fin m → ℕ := fun i => blockK t i.val
  let K_star := blockKMin t
  let D := targetSaving m L K_star
  let b := Nat.ceil ((t : ℝ) ^ ((2 : ℝ) / 5))
  let n₀ := (L - 1) * ∑ i : Fin m, K i
  have hm_pos : 0 < m := by omega
  have hL_pos : 0 < L := hL_ord.1
  have hK_pos : ∀ i : Fin m, 0 < K i := fun i => (hK_ord i.val i.isLt).1
  have hK_ge : ∀ i : Fin m, K_star ≤ K i := fun i => (hK_bounds i.val i.isLt).1
  have hK_le_x : ∀ i : Fin m, (K i : ℝ) ≤ targetX t := fun i => (hK_bounds i.val i.isLt).2
  have hb_pos : 0 < b := by
    have : (0 : ℝ) < (t : ℝ) ^ ((2 : ℝ) / 5) := Real.rpow_pos_of_pos ht_pos _
    exact Nat.ceil_pos.mpr this
  -- Extract Hadamard matrices `V` (order `L`) and `U i` (order `K i`).
  rcases hL_ord with ⟨_, V, hV⟩
  have hU_ex : ∀ i : Fin m, ∃ U : Fin (K i) → Fin (K i) → ℤ, IsHadamardMatrix U :=
    fun i => (hK_ord i.val i.isLt).2
  choose U hU using hU_ex
  -- Verify `D ≤ L * K_*` (since `D ≤ 2 * L ≤ P_min = L * K_*`).
  have hD_le_2L_r : (D : ℝ) ≤ 2 * (L : ℝ) := by
    have hmin_nonneg : 0 ≤ min (((m - 1) * K_star : ℕ) : ℝ) (2 * (L : ℝ) * (1 - 1 / (m : ℝ))) := by
      apply le_min (Nat.cast_nonneg _)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hdiv : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hm1 (by positivity)
      nlinarith
    have h1 : (D : ℝ) ≤ 2 * (L : ℝ) * (1 - 1 / (m : ℝ)) :=
      le_trans (Nat.floor_le hmin_nonneg) (min_le_right _ _)
    have hdiv0 : 0 ≤ 1 / (m : ℝ) := by positivity
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    nlinarith
  have hD_le_2L : D ≤ 2 * L := by exact_mod_cast hD_le_2L_r
  have hD_le_Pmin : D ≤ L * K_star := le_trans hD_le_2L h2L_le_Pmin
  -- Verify `n₀ + D < 4 * t` so `H = 4 * t + 2 - D + b - n₀ > 0` and `n₀ + H = 4 * t + 2 - D + b`.
  have hL_sumK_le : L * ∑ i : Fin m, K i ≤ 4 * t := by
    have h1 : (L : ℝ) * (∑ i : Fin m, (K i : ℝ)) ≤ 4 * (t : ℝ) := by
      calc (L : ℝ) * ∑ i : Fin m, (K i : ℝ)
          ≤ (L : ℝ) * ∑ _i : Fin m, targetX t :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hK_le_x i)) (Nat.cast_nonneg L)
        _ = (L : ℝ) * ((m : ℝ) * targetX t) := by simp
        _ = 4 * (t : ℝ) := by
            dsimp only [m, L]; unfold targetX
            field_simp [ne_of_gt (Nat.cast_pos (α := ℝ).mpr hm_pos),
              ne_of_gt (Nat.cast_pos (α := ℝ).mpr hL_pos)]
    exact_mod_cast (by push_cast at h1 ⊢; exact h1 : ((L * ∑ i : Fin m, K i : ℕ) : ℝ) ≤ (4 * t : ℕ))
  have hD_le_sumK : D ≤ ∑ i : Fin m, K i := by
    have hD_le_mK_r : (D : ℝ) ≤ ((m - 1) * K_star : ℕ) := by
      have hmin_nonneg : 0 ≤ min (((m - 1) * K_star : ℕ) : ℝ) (2 * (L : ℝ) * (1 - 1 / (m : ℝ))) := by
        apply le_min (Nat.cast_nonneg _)
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        have hdiv : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hm1 (by positivity)
        nlinarith
      exact le_trans (Nat.floor_le hmin_nonneg) (min_le_left _ _)
    have hD_le_mK : D ≤ (m - 1) * K_star := by exact_mod_cast hD_le_mK_r
    have hsum_ge : m * K_star ≤ ∑ i : Fin m, K i := by
      calc m * K_star = ∑ _i : Fin m, K_star := by simp
        _ ≤ ∑ i : Fin m, K i := Finset.sum_le_sum (fun i _ => hK_ge i)
    have : (m - 1) * K_star ≤ m * K_star := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    omega
  have hn0_add_D_le : n₀ + D ≤ 4 * t := by
    have hn0_eq : n₀ + ∑ i : Fin m, K i = L * ∑ i : Fin m, K i := by
      dsimp [n₀]
      have : (L - 1) + 1 = L := by omega
      calc (L - 1) * ∑ i : Fin m, K i + ∑ i : Fin m, K i
          = ((L - 1) + 1) * ∑ i : Fin m, K i := by ring
        _ = L * ∑ i : Fin m, K i := by rw [this]
    omega
  let H : ℕ := 4 * t + 2 - D + b - n₀
  have hH_pos : 0 < H := by omega
  have htotal_len : n₀ + H = 4 * t + 2 - D + b := by omega
  -- Upper bound `H ≤ t^(2/3)` (using `H ≤ 2 + b + m L (x - K_*) + m x`).
  have hH_le : (H : ℝ) ≤ (t : ℝ) ^ ((2 : ℝ) / 3) := by
    have hH_raw : (H : ℝ) ≤ 2 + (b : ℝ) + (m : ℝ) * (L : ℝ) * (targetX t - (K_star : ℝ)) +
        (m : ℝ) * targetX t := by
      have h1 : (H : ℝ) + (n₀ : ℝ) + (D : ℝ) = 4 * (t : ℝ) + 2 + (b : ℝ) := by
        have : H + n₀ + D = 4 * t + 2 + b := by omega
        exact_mod_cast this
      have hn0_r : (n₀ : ℝ) = ((L : ℝ) - 1) * ∑ i : Fin m, (K i : ℝ) := by
        dsimp [n₀]
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_sum]; simp
      have hsumK_ge : (m : ℝ) * (K_star : ℝ) ≤ ∑ i : Fin m, (K i : ℝ) := by
        have : m * K_star ≤ ∑ i : Fin m, K i := by
          calc m * K_star = ∑ _i : Fin m, K_star := by simp
            _ ≤ ∑ i : Fin m, K i := Finset.sum_le_sum (fun i _ => hK_ge i)
        have hcast : ((m * K_star : ℕ) : ℝ) ≤ ((∑ i : Fin m, K i : ℕ) : ℝ) := Nat.cast_le.mpr this
        push_cast at hcast; exact hcast
      have hsumK_le : ∑ i : Fin m, (K i : ℝ) ≤ (m : ℝ) * targetX t := by
        calc ∑ i : Fin m, (K i : ℝ) ≤ ∑ _i : Fin m, targetX t :=
              Finset.sum_le_sum (fun i _ => hK_le_x i)
          _ = (m : ℝ) * targetX t := by simp
      have hmLx : (m : ℝ) * (L : ℝ) * targetX t = 4 * (t : ℝ) := by
        dsimp only [m, L]; unfold targetX
        field_simp [ne_of_gt (Nat.cast_pos (α := ℝ).mpr hm_pos),
          ne_of_gt (Nat.cast_pos (α := ℝ).mpr hL_pos)]
      have hD_nonneg : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
      nlinarith
    -- Bound each term by `(1/4) t^(2/3)` using `t ≥ Ye`.
    have ht_Ye : Ye ≤ (t : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) htY)
    have hYe_t := hYe (t : ℝ) ht_Ye
    have hb_le : (b : ℝ) ≤ (t : ℝ) ^ ((2 : ℝ) / 5) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have h25_le_23 : (t : ℝ) ^ ((2 : ℝ) / 5) ≤ (t : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le ht_ge1 (by norm_num)
    -- `m * x = 4 t / L ≤ 8 √(t/2) ≤ 8 √t`.
    have hmx_le : (m : ℝ) * targetX t ≤ 8 * (t : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : (m : ℝ) * targetX t = 4 * (t : ℝ) / (L : ℝ) := by
        dsimp only [m, L]; unfold targetX
        field_simp [ne_of_gt (Nat.cast_pos (α := ℝ).mpr hm_pos),
          ne_of_gt (Nat.cast_pos (α := ℝ).mpr hL_pos)]
      rw [h1, div_le_iff₀ (Nat.cast_pos (α := ℝ).mpr hL_pos)]
      have hsqrt2 : Real.sqrt (2 * (t : ℝ)) = Real.sqrt 2 * (t : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [Real.sqrt_mul (by norm_num) (t : ℝ), Real.sqrt_eq_rpow (t : ℝ)]
      have hsq2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hL_ge : (1 / 2 : ℝ) * (t : ℝ) ^ ((1 : ℝ) / 2) ≤ (L : ℝ) := by
        rw [hsqrt2] at hL_half
        nlinarith [Real.rpow_pos_of_pos ht_pos ((1 : ℝ) / 2)]
      have hpow_half : (t : ℝ) ^ ((1 : ℝ) / 2) * (t : ℝ) ^ ((1 : ℝ) / 2) = (t : ℝ) := by
        rw [← Real.rpow_add ht_pos]; norm_num
      have h4t : 4 * (t : ℝ) = 8 * (t : ℝ) ^ ((1 : ℝ) / 2) * ((1 / 2 : ℝ) * (t : ℝ) ^ ((1 : ℝ) / 2)) := by
        calc 4 * (t : ℝ) = 4 * ((t : ℝ) ^ ((1 : ℝ) / 2) * (t : ℝ) ^ ((1 : ℝ) / 2)) := by rw [hpow_half]
          _ = 8 * (t : ℝ) ^ ((1 : ℝ) / 2) * ((1 / 2 : ℝ) * (t : ℝ) ^ ((1 : ℝ) / 2)) := by ring
      rw [h4t]
      exact mul_le_mul_of_nonneg_left hL_ge (by positivity)
    -- `x^(1/4) ≤ (8 * t^(1/2))^(1/4) ≤ 2 * t^(1/8)`.
    have hx_pos : 0 < targetX t := by
      have : 0 < (1 : ℝ) / 10 * (t : ℝ) ^ ((7 : ℝ) / 16) := by positivity
      linarith
    have hx14_le : (targetX t) ^ ((1 : ℝ) / 4) ≤ 2 * (t : ℝ) ^ ((1 : ℝ) / 8) := by
      have hx_le : targetX t ≤ 8 * (t : ℝ) ^ ((1 : ℝ) / 2) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        nlinarith
      have h1 := Real.rpow_le_rpow (le_of_lt hx_pos) hx_le (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (le_of_lt ht_pos)] at h1
      norm_num at h1
      have h8 : (8 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
        have h2 : (8 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ) := by norm_num
        have h3 := Real.rpow_le_rpow (by norm_num) h2 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
        rw [← Real.rpow_mul (by norm_num)] at h3; norm_num at h3; exact h3
      have : 0 ≤ (t : ℝ) ^ ((1 : ℝ) / 8) := by positivity
      nlinarith
    -- Bound `m ≤ 97 * t^(1/96)` so `m^2 ≤ 9409 * t^(1/48)` and `5/8 + 1/48 = 31/48`.
    have hm_96 : (m : ℝ) ≤ 97 * (t : ℝ) ^ ((1 : ℝ) / 96) := by
      have hlog := log_le_rpow_div_self ht_pos (show (0 : ℝ) < 1 / 96 by norm_num)
      have hceil : (m : ℝ) ≤ Real.log (t : ℝ) + 1 := (numPartitions_bounds ht3).2.2.1
      have hpow1 : (1 : ℝ) ≤ (t : ℝ) ^ ((1 : ℝ) / 96) := Real.one_le_rpow ht_ge1 (by norm_num)
      linarith
    have hm2_48 : (m : ℝ) ^ 2 ≤ 9409 * (t : ℝ) ^ ((1 : ℝ) / 48) := by
      have hsq : (m : ℝ) ^ 2 ≤ (97 * (t : ℝ) ^ ((1 : ℝ) / 96)) ^ 2 := by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith
      have hr : ((t : ℝ) ^ ((1 : ℝ) / 96)) ^ 2 = (t : ℝ) ^ ((1 : ℝ) / 48) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht_pos)]; norm_num
      rw [mul_pow, hr] at hsq
      linarith
    have hL_le_2 : (L : ℝ) ≤ 2 * (t : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsqrt2 : Real.sqrt (2 * (t : ℝ)) = Real.sqrt 2 * (t : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [Real.sqrt_mul (by norm_num) (t : ℝ), Real.sqrt_eq_rpow (t : ℝ)]
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      have : 0 ≤ (t : ℝ) ^ ((1 : ℝ) / 2) := by positivity
      linarith [hL_le, mul_le_mul_of_nonneg_right hsq2 this]
    have hterm_main : (m : ℝ) * (L : ℝ) * (targetX t - (K_star : ℝ)) ≤
        37636 * (1 + gap.C) * (t : ℝ) ^ ((31 : ℝ) / 48) := by
      have hC : 0 < gap.C := gap.hC
      have h1 : (m : ℝ) * (L : ℝ) * (targetX t - (K_star : ℝ)) ≤
          (1 + gap.C) * ((m : ℝ) ^ 2 * (L : ℝ) * (targetX t) ^ ((1 : ℝ) / 4)) := by
        have hpos_mL : 0 ≤ (m : ℝ) * (L : ℝ) := by positivity
        have h2 := mul_le_mul_of_nonneg_left hxK_le hpos_mL
        linarith
      have hprod : (m : ℝ) ^ 2 * (L : ℝ) * (targetX t) ^ ((1 : ℝ) / 4) ≤
          (9409 * (t : ℝ) ^ ((1 : ℝ) / 48)) * (2 * (t : ℝ) ^ ((1 : ℝ) / 2)) * (2 * (t : ℝ) ^ ((1 : ℝ) / 8)) := by
        have h12 : (m : ℝ) ^ 2 * (L : ℝ) ≤ (9409 * (t : ℝ) ^ ((1 : ℝ) / 48)) * (2 * (t : ℝ) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul hm2_48 hL_le_2 (Nat.cast_nonneg L) (by positivity)
        exact mul_le_mul h12 hx14_le (Real.rpow_nonneg (le_of_lt hx_pos) _) (by positivity)
      have hpow_comb : (t : ℝ) ^ ((1 : ℝ) / 48) * (t : ℝ) ^ ((1 : ℝ) / 2) * (t : ℝ) ^ ((1 : ℝ) / 8) =
          (t : ℝ) ^ ((31 : ℝ) / 48) := by
        rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; norm_num
      have hprod2 : (m : ℝ) ^ 2 * (L : ℝ) * (targetX t) ^ ((1 : ℝ) / 4) ≤
          37636 * (t : ℝ) ^ ((31 : ℝ) / 48) := by
        calc (m : ℝ) ^ 2 * (L : ℝ) * (targetX t) ^ ((1 : ℝ) / 4)
            ≤ (9409 * (t : ℝ) ^ ((1 : ℝ) / 48)) * (2 * (t : ℝ) ^ ((1 : ℝ) / 2)) * (2 * (t : ℝ) ^ ((1 : ℝ) / 8)) := hprod
          _ = 37636 * ((t : ℝ) ^ ((1 : ℝ) / 48) * (t : ℝ) ^ ((1 : ℝ) / 2) * (t : ℝ) ^ ((1 : ℝ) / 8)) := by ring
          _ = 37636 * (t : ℝ) ^ ((31 : ℝ) / 48) := by rw [hpow_comb]
      calc (m : ℝ) * (L : ℝ) * (targetX t - (K_star : ℝ))
          ≤ (1 + gap.C) * ((m : ℝ) ^ 2 * (L : ℝ) * (targetX t) ^ ((1 : ℝ) / 4)) := h1
        _ ≤ (1 + gap.C) * (37636 * (t : ℝ) ^ ((31 : ℝ) / 48)) :=
            mul_le_mul_of_nonneg_left hprod2 (by linarith)
        _ = 37636 * (1 + gap.C) * (t : ℝ) ^ ((31 : ℝ) / 48) := by ring
    have hpow_31 : (1 : ℝ) ≤ (t : ℝ) ^ ((31 : ℝ) / 48) := Real.one_le_rpow ht_ge1 (by norm_num)
    have hpow_25 : (t : ℝ) ^ ((2 : ℝ) / 5) ≤ (t : ℝ) ^ ((31 : ℝ) / 48) :=
      Real.rpow_le_rpow_of_exponent_le ht_ge1 (by norm_num)
    have hpow_12 : (t : ℝ) ^ ((1 : ℝ) / 2) ≤ (t : ℝ) ^ ((31 : ℝ) / 48) :=
      Real.rpow_le_rpow_of_exponent_le ht_ge1 (by norm_num)
    have hpow_split : (t : ℝ) ^ ((31 : ℝ) / 48) * (t : ℝ) ^ ((1 : ℝ) / 48) = (t : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add ht_pos]; norm_num
    have hsum_coeff : (H : ℝ) ≤ (40000 * (1 + gap.C) + 100) * (t : ℝ) ^ ((31 : ℝ) / 48) := by
      have hC : 0 < gap.C := gap.hC
      have h31_pos : 0 < (t : ℝ) ^ ((31 : ℝ) / 48) := Real.rpow_pos_of_pos ht_pos _
      have hconst_le : 37636 * (1 + gap.C) + 12 ≤ 40000 * (1 + gap.C) + 100 := by linarith
      have hmul := mul_le_mul_of_nonneg_right hconst_le (le_of_lt h31_pos)
      linarith
    calc (H : ℝ) ≤ (40000 * (1 + gap.C) + 100) * (t : ℝ) ^ ((31 : ℝ) / 48) := hsum_coeff
      _ ≤ (t : ℝ) ^ ((1 : ℝ) / 48) * (t : ℝ) ^ ((31 : ℝ) / 48) :=
          mul_le_mul_of_nonneg_right hYe_t (by positivity)
      _ = (t : ℝ) ^ ((2 : ℝ) / 3) := by rw [mul_comm, hpow_split]
  -- Apply `exists_suffix_strings` with `M = 2 * t + 1`, `H`, `b`.
  have hsuff_cond : ((2 * t + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-((b : ℝ) ^ 2 / (2 * (H : ℝ)))) < 1 := by
    have hb_ge : (t : ℝ) ^ ((2 : ℝ) / 5) ≤ (b : ℝ) := Nat.le_ceil _
    have hb2_ge : (t : ℝ) ^ ((4 : ℝ) / 5) ≤ (b : ℝ) ^ 2 := by
      have hsq : ((t : ℝ) ^ ((2 : ℝ) / 5)) ^ 2 ≤ (b : ℝ) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt (Real.rpow_pos_of_pos ht_pos _)) hb_ge 2
      have hr : ((t : ℝ) ^ ((2 : ℝ) / 5)) ^ 2 = (t : ℝ) ^ ((4 : ℝ) / 5) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ht_pos)]; norm_num
      linarith
    have hratio : (t : ℝ) ^ ((2 : ℝ) / 15) / 2 ≤ (b : ℝ) ^ 2 / (2 * (H : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hpow_comb : (t : ℝ) ^ ((2 : ℝ) / 15) * (t : ℝ) ^ ((2 : ℝ) / 3) = (t : ℝ) ^ ((4 : ℝ) / 5) := by
        rw [← Real.rpow_add ht_pos]; norm_num
      calc (t : ℝ) ^ ((2 : ℝ) / 15) * (2 * (H : ℝ))
          ≤ (t : ℝ) ^ ((2 : ℝ) / 15) * (2 * (t : ℝ) ^ ((2 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (Real.rpow_pos_of_pos ht_pos _))
        _ = 2 * ((t : ℝ) ^ ((2 : ℝ) / 15) * (t : ℝ) ^ ((2 : ℝ) / 3)) := by ring
        _ = 2 * (t : ℝ) ^ ((4 : ℝ) / 5) := by rw [hpow_comb]
        _ ≤ (b : ℝ) ^ 2 * 2 := by linarith
    -- Show `2 * ln(2t + 1) < t^(2/15) / 2`.
    have h2t1_pos : (0 : ℝ) < ((2 * t + 1 : ℕ) : ℝ) := by positivity
    have h2t1_le : ((2 * t + 1 : ℕ) : ℝ) ≤ 3 * (t : ℝ) := by
      push_cast; linarith
    have hlog_bound : Real.log ((2 * t + 1 : ℕ) : ℝ) ≤ 15 * (3 * (t : ℝ)) ^ ((1 : ℝ) / 15) := by
      have h1 : Real.log ((2 * t + 1 : ℕ) : ℝ) ≤ Real.log (3 * (t : ℝ)) :=
        Real.log_le_log h2t1_pos h2t1_le
      have h2 := log_le_rpow_div_self (show (0 : ℝ) < 3 * (t : ℝ) by positivity) (show (0 : ℝ) < 1 / 15 by norm_num)
      linarith
    have h3_15 : (3 : ℝ) ^ ((1 : ℝ) / 15) ≤ 2 := by
      have h1 : (3 : ℝ) ≤ (2 : ℝ) ^ (15 : ℝ) := by norm_num
      have h2 := Real.rpow_le_rpow (by norm_num) h1 (show (0 : ℝ) ≤ 1 / 15 by norm_num)
      rw [← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; exact h2
    have hlog_lt : 2 * Real.log ((2 * t + 1 : ℕ) : ℝ) < (t : ℝ) ^ ((2 : ℝ) / 15) / 2 := by
      have ht_Yd : Yd ≤ (t : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) htY
      have hYd_t : 200 ≤ (t : ℝ) ^ ((1 : ℝ) / 15) := hYd (t : ℝ) ht_Yd
      have hpow_sq : (t : ℝ) ^ ((1 : ℝ) / 15) * (t : ℝ) ^ ((1 : ℝ) / 15) = (t : ℝ) ^ ((2 : ℝ) / 15) := by
        rw [← Real.rpow_add ht_pos]; norm_num
      have h3t : (3 * (t : ℝ)) ^ ((1 : ℝ) / 15) ≤ 2 * (t : ℝ) ^ ((1 : ℝ) / 15) := by
        rw [Real.mul_rpow (by norm_num) (le_of_lt ht_pos)]
        exact mul_le_mul_of_nonneg_right h3_15 (le_of_lt (Real.rpow_pos_of_pos ht_pos _))
      have h15_pos : 0 < (t : ℝ) ^ ((1 : ℝ) / 15) := Real.rpow_pos_of_pos ht_pos _
      calc 2 * Real.log ((2 * t + 1 : ℕ) : ℝ)
          ≤ 30 * (3 * (t : ℝ)) ^ ((1 : ℝ) / 15) := by linarith
        _ ≤ 60 * (t : ℝ) ^ ((1 : ℝ) / 15) := by linarith
        _ < 100 * (t : ℝ) ^ ((1 : ℝ) / 15) := by linarith
        _ ≤ ((t : ℝ) ^ ((1 : ℝ) / 15) / 2) * (t : ℝ) ^ ((1 : ℝ) / 15) :=
            mul_le_mul_of_nonneg_right (by linarith) (le_of_lt h15_pos)
        _ = (t : ℝ) ^ ((2 : ℝ) / 15) / 2 := by rw [div_mul_eq_mul_div, hpow_sq]
    have hM2_eq : ((2 * t + 1 : ℕ) : ℝ) ^ 2 = Real.exp (2 * Real.log ((2 * t + 1 : ℕ) : ℝ)) := by
      have hcomm : 2 * Real.log ((2 * t + 1 : ℕ) : ℝ) = Real.log ((2 * t + 1 : ℕ) : ℝ) * (2 : ℕ) := by
        push_cast; ring
      rw [hcomm, Real.exp_mul, Real.exp_log h2t1_pos, Real.rpow_natCast]
    rw [hM2_eq, ← Real.exp_add]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨suff, hsuff⟩ := exists_suffix_strings (M := 2 * t + 1) (H := H) (b := b) hH_pos hb_pos hsuff_cond
  -- Build the concatenated sign vector of length `r = n₀ + H` as a `Bool` string via a `Fintype` equiv.
  let BlockIdx := Σ i : Fin m, Fin (K i) × Fin (L - 1)
  have hcard_block : Fintype.card BlockIdx = n₀ := by
    simp only [BlockIdx, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    dsimp [n₀]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  let r : ℕ := n₀ + H
  let e : BlockIdx ⊕ Fin H ≃ Fin r :=
    (Fintype.equivFin (BlockIdx ⊕ Fin H)).trans
      (finCongr (by rw [Fintype.card_sum, hcard_block, Fintype.card_fin]))
  -- Define the parity string `p (z : ℕ) : Fin r → Bool`!
  let p : ℕ → (Fin r → Bool) := fun z idx =>
    match e.symm idx with
    | Sum.inl ⟨i, q⟩ =>
        decide (partitionVec (hK_pos i) hL_pos (U i) V (staggeredOffset m L i.val) (z : ℤ) q = -1)
    | Sum.inr h =>
        suff ⟨z % (2 * t + 1), Nat.mod_lt z (by omega)⟩ h
  -- Verify `boolSign (p z (e (Sum.inl ⟨i, q⟩))) = partitionVec ...`.
  have hsign_main : ∀ z : ℕ, ∀ i : Fin m, ∀ q : Fin (K i) × Fin (L - 1),
      boolSign (p z (e (Sum.inl ⟨i, q⟩))) =
        partitionVec (hK_pos i) hL_pos (U i) V (staggeredOffset m L i.val) (z : ℤ) q := by
    intro z i q
    dsimp [p]
    rw [Equiv.symm_apply_apply]
    rcases partitionVec_sign (hK_pos i) hL_pos (hU i) hV (staggeredOffset m L i.val) (z : ℤ) q with h1 | h1
    · simp [h1, boolSign]
    · simp [h1, boolSign]
  have hsign_suff : ∀ z : ℕ, ∀ h : Fin H,
      boolSign (p z (e (Sum.inr h))) =
        boolSign (suff ⟨z % (2 * t + 1), Nat.mod_lt z (by omega)⟩ h) := by
    intro z h
    dsimp [p]
    rw [Equiv.symm_apply_apply]
  -- Verify the distance requirement (eq. (2)): `d(p i, p (i + j)) ≥ 2t + 1 - j` for `1 ≤ j ≤ 2t`.
  have hdist_req : ∀ z j : ℕ, 1 ≤ j → j ≤ 2 * t →
      2 * t + 1 - j ≤ hammingDist (p z) (p (z + j)) := by
    intro z j hj1 hj2t
    have hdot_split :
        ∑ idx : Fin r, boolSign (p z idx) * boolSign (p (z + j) idx) =
        staggeredDot hL_pos hK_pos U V (z : ℤ) j +
        ∑ h : Fin H,
          boolSign (suff ⟨z % (2 * t + 1), Nat.mod_lt z (by omega)⟩ h) *
          boolSign (suff ⟨(z + j) % (2 * t + 1), Nat.mod_lt (z + j) (by omega)⟩ h) := by
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      congr 1
      · simp only [BlockIdx, Fintype.sum_sigma]
        unfold staggeredDot
        apply Finset.sum_congr rfl; intro i _
        unfold partitionDot
        apply Finset.sum_congr rfl; intro q _
        rw [hsign_main z i q, hsign_main (z + j) i q]
        push_cast; rfl
      · apply Finset.sum_congr rfl; intro h _
        rw [hsign_suff z h, hsign_suff (z + j) h]
    -- Main block inner product bound from Lemma 2:
    have hmain_le : staggeredDot hL_pos hK_pos U V (z : ℤ) j ≤ 2 * (j : ℤ) - (D : ℤ) := by
      apply lemma2_inner_product_bound hm2 hL_pos hK_pos hK_ge U hU V hV _ hD_le_Pmin (z : ℤ) j hj1 hj2t
      intro j' hj'1 hj'2t i₁ i₂ hd₁ hd₂
      exact Fin.ext (hsep j' hj'1 hj'2t i₁.val i₁.isLt i₂.val i₂.isLt hd₁ hd₂)
    -- Suffix inner product bound (since `1 ≤ j ≤ 2t`, `z % (2t+1) ≠ (z + j) % (2t+1)`):
    have hmod_ne : (⟨z % (2 * t + 1), Nat.mod_lt z (by omega)⟩ : Fin (2 * t + 1)) ≠
        ⟨(z + j) % (2 * t + 1), Nat.mod_lt (z + j) (by omega)⟩ := by
      intro heq
      have hval : z % (2 * t + 1) = (z + j) % (2 * t + 1) := congrArg Fin.val heq
      have hmod_j : j % (2 * t + 1) = j := Nat.mod_eq_of_lt (by omega)
      have h1 : (z + j) % (2 * t + 1) = (z % (2 * t + 1) + j) % (2 * t + 1) := by
        rw [Nat.add_mod, hmod_j]
      have hlt1 : z % (2 * t + 1) < 2 * t + 1 := Nat.mod_lt z (by omega)
      by_cases hsum : z % (2 * t + 1) + j < 2 * t + 1
      · rw [Nat.mod_eq_of_lt hsum] at h1; omega
      · have hsub : (z % (2 * t + 1) + j) % (2 * t + 1) = z % (2 * t + 1) + j - (2 * t + 1) := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at h1; omega
    have hsuff_le := hsuff _ _ hmod_ne
    have h2d := two_mul_hammingDist_eq_sub_dot (p z) (p (z + j))
    rw [hdot_split] at h2d
    have hr_z : (r : ℤ) = 4 * (t : ℤ) + 2 - (D : ℤ) + (b : ℤ) := by
      have h1 : r = 4 * t + 2 - D + b := htotal_len
      have hD_le_4t : D ≤ 4 * t + 2 := by omega
      omega
    omega
  -- Finally, bound `r = 4t + 2 - D + b ≤ 4t - (2 √2 - ε) √t`.
  refine ⟨r, ?_, p, hdist_req⟩
  -- Step A: `(m - 1) * K_* ≥ (2 √2 - ε/2) √t` and `2 L (1 - 1/m) ≥ (2 √2 - ε/2) √t`.
  have hD_ge : (2 * Real.sqrt 2 - ε / 2) * Real.sqrt (t : ℝ) - 1 ≤ (D : ℝ) := by
    have hfloor_ge : min (((m - 1) * K_star : ℕ) : ℝ) (2 * (L : ℝ) * (1 - 1 / (m : ℝ))) - 1 ≤ (D : ℝ) := by
      dsimp only [D]; unfold targetSaving
      exact le_of_lt (Nat.sub_one_lt_floor _)
    have hmin_ge : (2 * Real.sqrt 2 - ε / 2) * Real.sqrt (t : ℝ) ≤
        min (((m - 1) * K_star : ℕ) : ℝ) (2 * (L : ℝ) * (1 - 1 / (m : ℝ))) := by
      have hm_ge_exp : 64 / ε ≤ (m : ℝ) := by
        have ht_exp : Real.exp (64 / ε) ≤ (t : ℝ) :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) htY)
        have hlog_ge : 64 / ε ≤ Real.log (t : ℝ) := (Real.le_log_iff_exp_le ht_pos).mpr ht_exp
        linarith
      have hsqrt_pos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht_pos
      have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have h1m_le : 1 / (m : ℝ) ≤ ε / 64 := by
        rw [div_le_div_iff₀ hm_pos_r (by norm_num)]
        have := (div_le_iff₀ hε).mp hm_ge_exp
        linarith
      apply le_min
      · -- From `hTa`: `|m * K_* / √t - 2 √2| < ε / 4`, and `K_* ≤ 8 √t / m ≤ (ε / 8) √t`.
        have hdist_a := hTa t htTa
        rw [Real.dist_eq, abs_lt] at hdist_a
        have hmK_ge : (2 * Real.sqrt 2 - ε / 4) * Real.sqrt (t : ℝ) ≤ (m : ℝ) * (K_star : ℝ) := by
          have := (lt_div_iff₀ hsqrt_pos).mp (by linarith : 2 * Real.sqrt 2 - ε / 4 <
            ((m : ℝ) * (K_star : ℝ)) / Real.sqrt (t : ℝ))
          linarith
        have hKstar_le : (K_star : ℝ) ≤ (ε / 8) * Real.sqrt (t : ℝ) := by
          have h1 : (m : ℝ) * (K_star : ℝ) ≤ (m : ℝ) * targetX t :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hm_pos_r)
          have h2 : (m : ℝ) * targetX t ≤ 8 * Real.sqrt (t : ℝ) := by
            have h3 : (m : ℝ) * targetX t = 4 * (t : ℝ) / (L : ℝ) := by
              dsimp only [m, L]; unfold targetX
              field_simp [ne_of_gt hm_pos_r, ne_of_gt (Nat.cast_pos (α := ℝ).mpr hL_pos)]
            rw [h3, div_le_iff₀ (Nat.cast_pos (α := ℝ).mpr hL_pos)]
            have hsqrt2 : Real.sqrt (2 * (t : ℝ)) = Real.sqrt 2 * Real.sqrt (t : ℝ) :=
              Real.sqrt_mul (by norm_num) (t : ℝ)
            have hsq2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
              rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
            have hL_ge : (1 / 2 : ℝ) * Real.sqrt (t : ℝ) ≤ (L : ℝ) := by
              rw [hsqrt2] at hL_half
              have h1' : Real.sqrt (t : ℝ) ≤ Real.sqrt 2 * Real.sqrt (t : ℝ) := by
                simpa using mul_le_mul_of_nonneg_right hsq2_ge1 (le_of_lt hsqrt_pos)
              linarith
            have hsqt : Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ) = (t : ℝ) := Real.mul_self_sqrt (le_of_lt ht_pos)
            have h4t : 4 * (t : ℝ) = 8 * Real.sqrt (t : ℝ) * ((1 / 2 : ℝ) * Real.sqrt (t : ℝ)) := by
              calc 4 * (t : ℝ) = 4 * (Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ)) := by rw [hsqt]
                _ = 8 * Real.sqrt (t : ℝ) * ((1 / 2 : ℝ) * Real.sqrt (t : ℝ)) := by ring
            rw [h4t]
            exact mul_le_mul_of_nonneg_left hL_ge (by positivity)
          have hK_div : (K_star : ℝ) ≤ 8 * Real.sqrt (t : ℝ) / (m : ℝ) :=
            (le_div_iff₀' hm_pos_r).mpr (by linarith)
          have hmul : 8 * Real.sqrt (t : ℝ) / (m : ℝ) = 8 * Real.sqrt (t : ℝ) * (1 / (m : ℝ)) := by ring
          rw [hmul] at hK_div
          have hprod := mul_le_mul_of_nonneg_left h1m_le (show 0 ≤ 8 * Real.sqrt (t : ℝ) by positivity)
          linarith
        have hcast : (((m - 1) * K_star : ℕ) : ℝ) = (m : ℝ) * (K_star : ℝ) - (K_star : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; ring
        rw [hcast]; linarith
      · -- From `hTb`: `|L / √(2t) - 1| < ε / (16 √2)`, and `2 L / m ≤ (ε / 16) √t`.
        have hdist_b := hTb t htTb
        rw [Real.dist_eq, abs_lt] at hdist_b
        have hsqrt2t : Real.sqrt (2 * (t : ℝ)) = Real.sqrt 2 * Real.sqrt (t : ℝ) :=
          Real.sqrt_mul (by norm_num) (t : ℝ)
        have hsqrt2t_pos : 0 < Real.sqrt (2 * (t : ℝ)) := Real.sqrt_pos.mpr (by positivity)
        have hL_ge : (1 - ε / (16 * Real.sqrt 2)) * Real.sqrt (2 * (t : ℝ)) ≤ (L : ℝ) := by
          have := (lt_div_iff₀ hsqrt2t_pos).mp (by linarith : 1 - ε / (16 * Real.sqrt 2) <
            (L : ℝ) / Real.sqrt (2 * (t : ℝ)))
          linarith
        have h2L_ge : (2 * Real.sqrt 2 - ε / 8) * Real.sqrt (t : ℝ) ≤ 2 * (L : ℝ) := by
          rw [hsqrt2t] at hL_ge
          have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
          have hid : 2 * ((1 - ε / (16 * Real.sqrt 2)) * (Real.sqrt 2 * Real.sqrt (t : ℝ))) =
              (2 * Real.sqrt 2 - ε / 8) * Real.sqrt (t : ℝ) := by
            field_simp [hsq2_ne]; ring
          linarith
        have h2L_div_m : 2 * (L : ℝ) * (1 / (m : ℝ)) ≤ (ε / 16) * Real.sqrt (t : ℝ) := by
          have hL_le2 : 2 * (L : ℝ) ≤ 4 * Real.sqrt (t : ℝ) := by
            rw [hsqrt2t] at hL_le
            have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
            have h1' := mul_le_mul_of_nonneg_right hsq2 (le_of_lt hsqrt_pos)
            linarith
          calc 2 * (L : ℝ) * (1 / (m : ℝ))
              ≤ (4 * Real.sqrt (t : ℝ)) * (ε / 64) :=
                mul_le_mul hL_le2 h1m_le (by positivity) (by positivity)
            _ = (ε / 16) * Real.sqrt (t : ℝ) := by ring
        linarith
    linarith
  have h2b_le : (2 : ℝ) + (b : ℝ) + 1 ≤ (ε / 2) * Real.sqrt (t : ℝ) := by
    have ht_Yc : Yc ≤ (t : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) htY
    have hYc_t := hYc (t : ℝ) ht_Yc
    have hb_le : (b : ℝ) ≤ (t : ℝ) ^ ((2 : ℝ) / 5) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hpow_split : (t : ℝ) ^ ((2 : ℝ) / 5) * (t : ℝ) ^ ((1 : ℝ) / 10) = Real.sqrt (t : ℝ) := by
      rw [← Real.rpow_add ht_pos, Real.sqrt_eq_rpow]; norm_num
    have h25_ge1 : (1 : ℝ) ≤ (t : ℝ) ^ ((2 : ℝ) / 5) := Real.one_le_rpow ht_ge1 (by norm_num)
    have h10_gt : 10 / ε < (t : ℝ) ^ ((1 : ℝ) / 10) := by linarith
    have h10_mul : 10 < ε * (t : ℝ) ^ ((1 : ℝ) / 10) := by
      have := (div_lt_iff₀ hε).mp h10_gt
      linarith
    have hstep : 5 * (t : ℝ) ^ ((2 : ℝ) / 5) ≤ (ε / 2) * Real.sqrt (t : ℝ) := by
      rw [← hpow_split]
      have h1' := mul_le_mul_of_nonneg_left (show (5 : ℝ) ≤ (ε / 2) * (t : ℝ) ^ ((1 : ℝ) / 10) by linarith)
        (le_of_lt (Real.rpow_pos_of_pos ht_pos ((2 : ℝ) / 5)))
      linarith
    linarith
  have hr_eq : (r : ℝ) = 4 * (t : ℝ) + 2 - (D : ℝ) + (b : ℝ) := by
    have h1 : r = 4 * t + 2 - D + b := htotal_len
    have hD_le : D ≤ 4 * t + 2 := by omega
    rw [h1, Nat.cast_add, Nat.cast_sub hD_le]; push_cast; ring
  linarith

/-! ### 4. Theorem 2 (`thm:upper`): General-`T` Redundancy Upper Bound -/

/-- Repeating a length-`r'` binary string `T` times multiplies Hamming distance by `T`. -/
private def repeatBits (T r' : ℕ) (x : Fin r' → Bool) : Fin (T * r') → Bool :=
  match r', x with
  | 0, _ => fun _ => false
  | r'' + 1, x => fun idx => x ⟨idx.val % (r'' + 1), Nat.mod_lt _ (Nat.succ_pos r'')⟩

private lemma hammingDist_repeatBits (T r' : ℕ) (x y : Fin r' → Bool) :
    hammingDist (repeatBits T r' x) (repeatBits T r' y) = T * hammingDist x y := by
  cases r' with
  | zero =>
    simp [repeatBits, hammingDist]
  | succ r'' =>
    let eT : Fin (T * (r'' + 1)) ≃ Fin T × Fin (r'' + 1) :=
      { toFun := fun idx => (⟨idx.val / (r'' + 1), Nat.div_lt_of_lt_mul (by linarith [idx.isLt])⟩,
          ⟨idx.val % (r'' + 1), Nat.mod_lt _ (Nat.succ_pos r'')⟩)
        invFun := fun q => ⟨q.1.val * (r'' + 1) + q.2.val, by
          have h1 : q.1.val + 1 ≤ T := q.1.isLt
          have h2 : q.2.val < r'' + 1 := q.2.isLt
          nlinarith⟩
        left_inv := fun idx => by ext; simp [Nat.div_add_mod']
        right_inv := fun q => by
          ext
          · simp only [Fin.val_mk]
            rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos r''), Nat.div_eq_of_lt q.2.isLt, add_zero]
          · simp only [Fin.val_mk]
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.2.isLt] }
    unfold hammingDist
    rw [Finset.card_filter, Finset.card_filter]
    rw [← Equiv.sum_comp eT.symm, Fintype.sum_prod_type]
    have hmod : ∀ (a : Fin T) (b : Fin (r'' + 1)),
        repeatBits T (r'' + 1) x (eT.symm (a, b)) = x b := by
      intro a b; dsimp [repeatBits, eT]
      have hm : (a.val * (r'' + 1) + b.val) % (r'' + 1) = b.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
      congr 1; exact Fin.ext hm
    have hmody : ∀ (a : Fin T) (b : Fin (r'' + 1)),
        repeatBits T (r'' + 1) y (eT.symm (a, b)) = y b := by
      intro a b; dsimp [repeatBits, eT]
      have hm : (a.val * (r'' + 1) + b.val) % (r'' + 1) = b.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
      congr 1; exact Fin.ext hm
    simp_rw [hmod, hmody]
    simp [Finset.sum_const]

/-- **Theorem 2 (`thm:upper`):** For every `ε > 0`, there exists `R₀ > 0` such that for all
    positive integers `k, t, T` with `t / T ≥ R₀`,
    `r_T(k, t) ≤ 4t - (2 √2 - ε) √(t T)`,
    uniformly over `k`. -/
theorem theorem2_upper_bound (gap : HadamardGapInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ k t T : ℕ, 0 < t → 0 < T → R₀ ≤ (t : ℝ) / (T : ℝ) →
      (minRedundancy k t T : ℝ) ≤
        4 * (t : ℝ) - (2 * Real.sqrt 2 - ε) * Real.sqrt ((t : ℝ) * (T : ℝ)) := by
  let ε' : ℝ := min ε 1
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le_1 : ε' ≤ 1 := min_le_right _ _
  obtain ⟨T₁, hT₁, hexact⟩ := exists_exact_weight_sequence gap (ε := ε' / 2) (by linarith)
  let R₀ : ℝ := max (T₁ : ℝ) ((8 / ε') ^ 2 + 1)
  refine ⟨R₀, by positivity, fun k t T ht hT hratio => ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  -- Set `t' = ⌈t / T⌉ = (t + T - 1) / T`.
  let t' : ℕ := (t + T - 1) / T
  have ht_le_Tt' : t ≤ T * t' := by
    dsimp [t']
    have hdiv := Nat.div_add_mod (t + T - 1) T
    have hmod := Nat.mod_lt (t + T - 1) hT
    omega
  have ht'_ge_ratio : (t : ℝ) / (T : ℝ) ≤ (t' : ℝ) := by
    rw [div_le_iff₀ hT_pos]
    have h1 : t ≤ t' * T := by rw [mul_comm]; exact ht_le_Tt'
    exact_mod_cast h1
  have ht'_le_ratio : (t' : ℝ) ≤ (t : ℝ) / (T : ℝ) + 1 := by
    have h1 : t' * T ≤ t + T - 1 := by
      dsimp [t']; rw [mul_comm]; exact Nat.mul_div_le (t + T - 1) T
    have h2 : (t' : ℝ) * (T : ℝ) ≤ (t : ℝ) + (T : ℝ) := by
      have : t' * T ≤ t + T := by omega
      exact_mod_cast this
    have := (le_div_iff₀ hT_pos).mpr h2
    have hdiv : ((t : ℝ) + (T : ℝ)) / (T : ℝ) = (t : ℝ) / (T : ℝ) + 1 := by
      field_simp [ne_of_gt hT_pos]
    linarith
  have ht'_ge_T1 : T₁ ≤ t' := by
    have h1 : (T₁ : ℝ) ≤ (t' : ℝ) := le_trans (le_trans (le_max_left _ _) hratio) ht'_ge_ratio
    exact_mod_cast h1
  -- Get the exact-weight parity sequence `p` of length `r'` for radius `t'`.
  obtain ⟨r', hr'_le, p, hp⟩ := hexact t' ht'_ge_T1
  -- Repeat `p (binnedWt T u)` exactly `T` times to get a length-`T * r'` encoder for `Δ_T`.
  let enc : (Fin k → Bool) → (Fin (T * r') → Bool) := fun u => repeatBits T r' (p (binnedWt T u))
  have hvalid : IsValidFCC k t T (T * r') enc := by
    rw [isValidFCC_iff_totalDist]
    intro u v hne
    have hsys := hammingDist_ge_of_binnedWt_ne hT u v hne
    let j := natDist (binnedWt T u) (binnedWt T v)
    have hj1 : 1 ≤ j := by
      dsimp [j, natDist]; omega
    by_cases hj_le : j ≤ 2 * t'
    · -- Parity distance is `T * hammingDist (p (Δ_T u)) (p (Δ_T v)) ≥ T * (2t' + 1 - j)`.
      have hpar_one : 2 * t' + 1 - j ≤ hammingDist (p (binnedWt T u)) (p (binnedWt T v)) := by
        rcases le_total (binnedWt T u) (binnedWt T v) with hle | hle
        · have hj_eq : binnedWt T u + j = binnedWt T v := by
            dsimp [j]; rw [natDist_eq_sub_of_le hle]; omega
          rw [← hj_eq]; exact hp (binnedWt T u) j hj1 hj_le
        · have hj_eq : binnedWt T v + j = binnedWt T u := by
            dsimp [j]; rw [natDist_eq_sub_of_le_right hle]; omega
          rw [hammingDist_comm, ← hj_eq]; exact hp (binnedWt T v) j hj1 hj_le
      have hpar_T : T * hammingDist (p (binnedWt T u)) (p (binnedWt T v)) =
          hammingDist (enc u) (enc v) :=
        (hammingDist_repeatBits T r' (p (binnedWt T u)) (p (binnedWt T v))).symm
      have hmul : T * (2 * t' + 1 - j) ≤ hammingDist (enc u) (enc v) := by
        rw [← hpar_T]; exact Nat.mul_le_mul_left T hpar_one
      have hsum_id : T * (j - 1) + T * (2 * t' + 1 - j) = T * (2 * t') := by
        rw [← Nat.mul_add]; congr 1; omega
      have h2t : 2 * t ≤ T * (2 * t') := by
        have : T * (2 * t') = 2 * (T * t') := by ring
        omega
      change T * (j - 1) + 1 ≤ hammingDist u v at hsys
      omega
    · -- `j > 2 * t'`, so `j - 1 ≥ 2 * t'` and systematic distance alone is `≥ 2 * T * t' + 1 ≥ 2 * t + 1`.
      have hge : 2 * t' ≤ j - 1 := by omega
      have hmul : T * (2 * t') ≤ T * (j - 1) := Nat.mul_le_mul_left T hge
      have h2t : 2 * t ≤ T * (2 * t') := by
        have : T * (2 * t') = 2 * (T * t') := by ring
        omega
      change T * (j - 1) + 1 ≤ hammingDist u v at hsys
      omega
  -- Conclude `minRedundancy k t T ≤ T * r'` and bound `T * r'`.
  have hmin_le : (minRedundancy k t T : ℝ) ≤ (T : ℝ) * (r' : ℝ) := by
    have := minRedundancy_le enc hvalid
    exact_mod_cast this
  have hsqrt_ge : Real.sqrt ((t : ℝ) / (T : ℝ)) ≤ Real.sqrt (t' : ℝ) :=
    Real.sqrt_le_sqrt ht'_ge_ratio
  have hT_sqrt : (T : ℝ) * Real.sqrt ((t : ℝ) / (T : ℝ)) = Real.sqrt ((t : ℝ) * (T : ℝ)) := by
    calc (T : ℝ) * Real.sqrt ((t : ℝ) / (T : ℝ))
        = Real.sqrt ((T : ℝ) ^ 2) * Real.sqrt ((t : ℝ) / (T : ℝ)) := by rw [Real.sqrt_sq (le_of_lt hT_pos)]
      _ = Real.sqrt ((T : ℝ) ^ 2 * ((t : ℝ) / (T : ℝ))) := (Real.sqrt_mul (sq_nonneg (T : ℝ)) _).symm
      _ = Real.sqrt ((t : ℝ) * (T : ℝ)) := by congr 1; field_simp [ne_of_gt hT_pos]
  have h4T_le : 4 * (T : ℝ) ≤ (ε' / 2) * Real.sqrt ((t : ℝ) * (T : ℝ)) := by
    rw [← hT_sqrt]
    have h8 : 8 / ε' ≤ Real.sqrt ((t : ℝ) / (T : ℝ)) := by
      have hsq : (8 / ε') ^ 2 ≤ (t : ℝ) / (T : ℝ) := by
        have := le_trans (le_max_right (T₁ : ℝ) ((8 / ε') ^ 2 + 1)) hratio
        linarith
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact hsq
    have h4 : 4 ≤ (ε' / 2) * Real.sqrt ((t : ℝ) / (T : ℝ)) := by
      have := (div_le_iff₀ hε').mp h8
      linarith
    nlinarith
  have hcoeff_nonneg : 0 ≤ 2 * Real.sqrt 2 - ε' / 2 := by
    have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  calc (minRedundancy k t T : ℝ)
      ≤ (T : ℝ) * (r' : ℝ) := hmin_le
    _ ≤ (T : ℝ) * (4 * (t' : ℝ) - (2 * Real.sqrt 2 - ε' / 2) * Real.sqrt (t' : ℝ)) :=
        mul_le_mul_of_nonneg_left hr'_le (le_of_lt hT_pos)
    _ ≤ (T : ℝ) * (4 * ((t : ℝ) / (T : ℝ) + 1) - (2 * Real.sqrt 2 - ε' / 2) * Real.sqrt ((t : ℝ) / (T : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hT_pos)
        nlinarith [ht'_le_ratio, hsqrt_ge, hcoeff_nonneg]
    _ = 4 * (t : ℝ) + 4 * (T : ℝ) - (2 * Real.sqrt 2 - ε' / 2) * Real.sqrt ((t : ℝ) * (T : ℝ)) := by
        have hTne : (T : ℝ) ≠ 0 := ne_of_gt hT_pos
        rw [← hT_sqrt]; field_simp [hTne]
    _ ≤ 4 * (t : ℝ) - (2 * Real.sqrt 2 - ε') * Real.sqrt ((t : ℝ) * (T : ℝ)) := by linarith
    _ ≤ 4 * (t : ℝ) - (2 * Real.sqrt 2 - ε) * Real.sqrt ((t : ℝ) * (T : ℝ)) := by
        have : 0 ≤ Real.sqrt ((t : ℝ) * (T : ℝ)) := Real.sqrt_nonneg _
        nlinarith

end InfoTheory.PaperProofs.HammingWeightSquareRoot

