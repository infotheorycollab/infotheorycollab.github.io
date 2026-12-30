import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.HeteroFinnerInjective
import Mathlib.Analysis.Convex.Deriv

/-!
# Full Proof of Lemma 1: Heterogeneous-Exponent Nonconstancy Bound (`lem:hetero-finner`)

Proves `lemma1_hetero_finner` in full generality for an arbitrary finite family `ℱ` of signed
nonconstancy tests on independent fair bits:
1. Monotonicity and concavity of `φ(x) = -ln((1 + e^{-x})/2)` and its perspective `(a, u) ↦ a φ(u / a)`.
2. Concavity of the iterated recursion `u_{k-1}(a_1, ..., a_k)` on `{a | ∀ i, 0 < a i}`.
3. Step-vertex lower bound `u_{k-1}(v^{(t)}) ≥ (λ_k / k) ∑_i v^{(t)}_i` for all `0 ≤ t ≤ k`,
   combining `heteroStep_exact_exp` (from `HeteroFinnerInjective.lean`) with simplex convex
   combination decomposition to obtain `u_{k-1}(a) ≥ (λ_k / k) ∑_i a_i` on the simplex `S_k`.
4. Finite Boolean-cube variable-by-variable Hölder recursion (via weighted AM-GM), single-test
   mixed-norm evaluation, padding with private fair bits, and the final bound
   `P[all tests in ℱ succeed] ≤ p_k^{v / k}`.
-/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-! ### Part 1: Properties of `heteroPhi` and perspective concavity -/

theorem heteroPhi_pos {x : ℝ} (hx : 0 < x) : 0 < heteroPhi x := by
  unfold heteroPhi
  rw [neg_pos]
  apply Real.log_neg (by positivity)
  have hlt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

theorem heteroPhi_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ heteroPhi x := by
  unfold heteroPhi
  rw [neg_nonneg]
  apply Real.log_nonpos (by positivity)
  have hle : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

theorem hasDerivAt_heteroPhi (x : ℝ) :
    HasDerivAt heteroPhi (1 / (Real.exp x + 1)) x := by
  unfold heteroPhi
  have h1 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-x)) x := by
    simpa only [Pi.neg_apply, id_eq, mul_neg, mul_one] using (hasDerivAt_id x).neg.exp
  have h2 : HasDerivAt (fun u : ℝ => (1 + Real.exp (-u)) / 2) (-Real.exp (-x) / 2) x := by
    convert (h1.const_add 1).div_const 2 using 1
  have hpos : (0 : ℝ) < (1 + Real.exp (-x)) / 2 := by positivity
  have h3 := (h2.log hpos.ne').neg
  convert h3 using 1
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hneg : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  rw [hneg]
  field_simp [hexp_pos.ne']

theorem monotone_heteroPhi : Monotone heteroPhi := by
  apply monotone_of_deriv_nonneg (fun x => (hasDerivAt_heteroPhi x).differentiableAt)
  intro x
  rw [(hasDerivAt_heteroPhi x).deriv]
  positivity

theorem concaveOn_heteroPhi : ConcaveOn ℝ Set.univ heteroPhi := by
  apply Antitone.concaveOn_univ_of_deriv (fun x => (hasDerivAt_heteroPhi x).differentiableAt)
  intro x y hxy
  rw [(hasDerivAt_heteroPhi x).deriv, (hasDerivAt_heteroPhi y).deriv]
  exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.exp_le_exp.mpr hxy])

/-- Perspective concavity of `(a, u) ↦ a * heteroPhi (u / a)` for `a₁, a₂ > 0`. -/
theorem perspective_heteroPhi_concave {a₁ a₂ u₁ u₂ θ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    θ * (a₁ * heteroPhi (u₁ / a₁)) + (1 - θ) * (a₂ * heteroPhi (u₂ / a₂)) ≤
      (θ * a₁ + (1 - θ) * a₂) * heteroPhi ((θ * u₁ + (1 - θ) * u₂) / (θ * a₁ + (1 - θ) * a₂)) := by
  set a := θ * a₁ + (1 - θ) * a₂
  have ha : 0 < a := by
    by_cases hθ : θ = 0
    · subst hθ; simpa [a] using ha₂
    · have hθp : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθ)
      nlinarith
  set w₁ := θ * a₁ / a
  set w₂ := (1 - θ) * a₂ / a
  have hw₁ : 0 ≤ w₁ := by positivity
  have hw₂ : 0 ≤ w₂ := by positivity
  have hwsum : w₁ + w₂ = 1 := by
    change θ * a₁ / a + (1 - θ) * a₂ / a = 1
    rw [← add_div]
    exact div_self ha.ne'
  have hcomb : w₁ * (u₁ / a₁) + w₂ * (u₂ / a₂) = (θ * u₁ + (1 - θ) * u₂) / a := by
    dsimp [w₁, w₂]
    field_simp [ha.ne', ha₁.ne', ha₂.ne']
  have hconc := concaveOn_heteroPhi.2 (Set.mem_univ (u₁ / a₁)) (Set.mem_univ (u₂ / a₂)) hw₁ hw₂ hwsum
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcomb] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc ha.le
  refine le_trans ?_ hmul
  have hlhs : a * (w₁ * heteroPhi (u₁ / a₁) + w₂ * heteroPhi (u₂ / a₂)) =
      θ * (a₁ * heteroPhi (u₁ / a₁)) + (1 - θ) * (a₂ * heteroPhi (u₂ / a₂)) := by
    dsimp [w₁, w₂]
    field_simp [ha.ne']
  linarith

/-! ### Part 2: Iterated recursion `heteroU`, concavity, and simplex lower bound -/

/-- Iterated recursion `u_{j+1}` on `(a_0, ..., a_j)` (corresponding to `u_1 = a_1 ln 2`,
    `u_r = a_r φ(u_{r-1} / a_r)`). -/
def heteroURec : (m : ℕ) → (Fin (m + 1) → ℝ) → ℝ
  | 0, a => a 0 * Real.log 2
  | m + 1, a =>
      a (Fin.last (m + 1)) *
        heteroPhi (heteroURec m (fun i => a i.castSucc) / a (Fin.last (m + 1)))

/-- `heteroURec m a > 0` whenever all coordinates `a i > 0`. -/
theorem heteroURec_pos : ∀ (m : ℕ) (a : Fin (m + 1) → ℝ), (∀ i, 0 < a i) → 0 < heteroURec m a
  | 0, a, ha => mul_pos (ha 0) (Real.log_pos one_lt_two)
  | m + 1, a, ha => by
    unfold heteroURec
    apply mul_pos (ha _)
    apply heteroPhi_pos
    exact div_pos (heteroURec_pos m (fun i => a i.castSucc) (fun i => ha _)) (ha _)

/-- `heteroURec m` is concave on the positive orthant `{a | ∀ i, 0 < a i}`. -/
theorem concaveOn_heteroURec (m : ℕ) :
    ConcaveOn ℝ { a : Fin (m + 1) → ℝ | ∀ i, 0 < a i } (heteroURec m) := by
  have hconv (j : ℕ) : Convex ℝ { a : Fin (j + 1) → ℝ | ∀ i, 0 < a i } := by
    intro a ha b hb x y hx hy hxy i
    by_cases hx0 : x = 0
    · subst hx0; simp only [zero_add] at hxy; subst hxy; simpa using hb i
    · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have := ha i; have := hb i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
  induction m with
  | zero =>
    refine ⟨hconv _, ?_⟩
    intro a _ b _ x y _ _ _
    simp only [heteroURec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  | succ m ih =>
    refine ⟨hconv _, ?_⟩
    intro a ha b hb x y hx hy hxy
    have hy_eq : y = 1 - x := by linarith
    subst hy_eq
    have hrec_conc : x * heteroURec m (fun i => a i.castSucc) +
        (1 - x) * heteroURec m (fun i => b i.castSucc) ≤
        heteroURec m (fun i => (x • a + (1 - x) • b) i.castSucc) := by
      have h := ih.2 (fun i => ha i.castSucc) (fun i => hb i.castSucc) hx hy hxy
      change x * heteroURec m (fun i => a i.castSucc) +
        (1 - x) * heteroURec m (fun i => b i.castSucc) ≤
        heteroURec m ((x • fun i : Fin (m + 1) => a i.castSucc) +
          (1 - x) • fun i : Fin (m + 1) => b i.castSucc)
      simpa only [smul_eq_mul] using h
    have hlast_pos : 0 < x * a (Fin.last (m + 1)) + (1 - x) * b (Fin.last (m + 1)) := by
      have := hconv _ ha hb hx hy hxy (Fin.last (m + 1))
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
    have hpersp := perspective_heteroPhi_concave (ha (Fin.last (m + 1))) (hb (Fin.last (m + 1)))
      (u₁ := heteroURec m (fun i => a i.castSucc))
      (u₂ := heteroURec m (fun i => b i.castSucc)) hx (by linarith)
    have hmono : heteroPhi ((x * heteroURec m (fun i => a i.castSucc) +
          (1 - x) * heteroURec m (fun i => b i.castSucc)) /
          (x * a (Fin.last (m + 1)) + (1 - x) * b (Fin.last (m + 1)))) ≤
        heteroPhi (heteroURec m (fun i => (x • a + (1 - x) • b) i.castSucc) /
          (x * a (Fin.last (m + 1)) + (1 - x) * b (Fin.last (m + 1)))) :=
      monotone_heteroPhi (div_le_div_of_nonneg_right hrec_conc hlast_pos.le)
    have hstep := mul_le_mul_of_nonneg_left hmono hlast_pos.le
    simpa [heteroURec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hpersp.trans hstep

/-- For `k ≥ 2`, `heteroU k a` is `u_{k-1}(a_0, ..., a_{k-2})`. -/
def heteroU (k : ℕ) (hk : 2 ≤ k) (a : Fin k → ℝ) : ℝ :=
  heteroURec (k - 2) (fun i : Fin (k - 2 + 1) => a ⟨i.1, by omega⟩)

/-- Step vertex `v^{(t)} ∈ S_k`: `t` ones followed by `k - t` copies of `1 / k`. -/
def stepVertex (k t : ℕ) : Fin k → ℝ :=
  fun i => if i.1 < t then 1 else 1 / (k : ℝ)

/-- Exact evaluation of `heteroURec` on a constant vector `(c, ..., c)`:
    `exp(-heteroURec m (fun _ => c) / c) = 1 - 2^{-(m + 1)}`. -/
theorem exp_neg_heteroURec_const (m : ℕ) {c : ℝ} (hc : 0 < c) :
    Real.exp (-(heteroURec m (fun _ => c) / c)) = 1 - (2 : ℝ) ^ (-(m + 1 : ℤ)) := by
  induction m with
  | zero =>
    simp only [heteroURec]
    rw [mul_div_cancel_left₀ _ hc.ne', Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  | succ m ih =>
    simp only [heteroURec]
    rw [mul_div_cancel_left₀ _ hc.ne']
    unfold heteroPhi
    rw [neg_neg, Real.exp_log (by positivity), ih]
    have hpow : (2 : ℝ) ^ (-(m + 1 : ℤ)) / 2 =
        (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℤ) + 1)) := by
      rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ (by norm_num)]
      congr 1 <;> omega
    rw [← hpow]
    ring

/-- Exact evaluation of `heteroURec` on a step vector `(1, ..., 1, c, ..., c)` with `t` ones
    followed by `c`'s (`1 ≤ t ≤ m`, `0 < c`):
    `exp(-heteroURec m a / c) = 1 - 2^{t - (m + 1)} * (1 - (1 - 2^{-t})^{1/c})`. -/
theorem exp_neg_heteroURec_step (m t : ℕ) (ht1 : 1 ≤ t) (htm : t ≤ m) {c : ℝ} (hc : 0 < c) :
    let a : Fin (m + 1) → ℝ := fun i => if i.1 < t then 1 else c
    Real.exp (-(heteroURec m a / c)) =
      1 - (2 : ℝ) ^ ((t : ℤ) - (m + 1 : ℤ)) * (1 - (1 - (2 : ℝ) ^ (-(t : ℤ))) ^ (1 / c)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    intro a
    have hlast : a (Fin.last (m + 1)) = c := by
      dsimp [a, Fin.last]; rw [if_neg (by omega)]
    have hprev_eq : (fun i : Fin (m + 1) => a i.castSucc) = (fun i : Fin (m + 1) => if i.1 < t then 1 else c) := rfl
    simp only [heteroURec, hlast, hprev_eq]
    rw [mul_div_cancel_left₀ _ hc.ne']
    unfold heteroPhi
    rw [neg_neg, Real.exp_log (by positivity)]
    by_cases htm_eq : t = m + 1
    · -- Base case: all `m + 1` previous entries are `1`, so `heteroURec m (fun _ => 1) = -ln(1 - 2^{-t})`.
      have hconst : (fun i : Fin (m + 1) => if i.1 < t then (1 : ℝ) else c) = fun _ => 1 := by
        ext i; rw [if_pos (by omega)]
      rw [hconst]
      have h1 := exp_neg_heteroURec_const m zero_lt_one
      rw [div_one] at h1
      have hexp : Real.exp (-(heteroURec m (fun _ => 1) / c)) =
          (Real.exp (-(heteroURec m (fun _ => 1)))) ^ (1 / c) := by
        rw [← Real.exp_mul]; congr 1; ring
      rw [hexp, h1]
      have he : (t : ℤ) - (((m + 1 : ℕ) : ℤ) + 1) = -1 := by omega
      have h2 : -(m + 1 : ℤ) = -(t : ℤ) := by omega
      rw [he, h2]
      norm_num <;> ring
    · -- Inductive step: `t ≤ m`.
      have htm' : t ≤ m := by omega
      have hprev := ih htm'
      rw [hprev]
      have hpow : (2 : ℝ) ^ ((t : ℤ) - (m + 1 : ℤ)) / 2 =
          (2 : ℝ) ^ ((t : ℤ) - (((m + 1 : ℕ) : ℤ) + 1)) := by
        rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ (by norm_num)]
        congr 1 <;> omega
      rw [← hpow]
      ring

/-- Step-vector inequality for `heteroU`: for every `k ≥ 2` and `0 ≤ t ≤ k`,
    `heteroU k hk (stepVertex k t) ≥ (lambdaK k / k) * ∑ i, stepVertex k t i`. -/
theorem heteroU_stepVertex {k t : ℕ} (hk : 2 ≤ k) (ht : t ≤ k) :
    (lambdaK k / (k : ℝ)) * ∑ i : Fin k, stepVertex k t i ≤
      heteroU k hk (stepVertex k t) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hsum : ∑ i : Fin k, stepVertex k t i = (t : ℝ) + ((k - t : ℕ) : ℝ) / (k : ℝ) := by
    unfold stepVertex
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
      mul_one_div]
    have hc1 : (Finset.univ.filter (fun i : Fin k => i.1 < t)).card = t := by
      have hbij : (Finset.univ.filter (fun i : Fin k => i.1 < t)).card = (Finset.univ : Finset (Fin t)).card := by
        refine Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (congrArg (fun j : Fin t => j.1) h))
          (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      rw [hbij, Finset.card_fin]
    have hc2 : (Finset.univ.filter (fun i : Fin k => ¬ i.1 < t)).card = k - t := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
        (p := fun i : Fin k => i.1 < t)
      rw [Finset.card_univ, Fintype.card_fin, hc1] at htot
      omega
    rw [hc1, hc2]
  rw [hsum]
  by_cases ht0 : t = 0
  · subst ht0
    have hconst : (fun i : Fin (k - 2 + 1) => stepVertex k 0 ⟨i.1, by omega⟩) = fun _ => 1 / (k : ℝ) := by
      ext i; simp [stepVertex]
    unfold heteroU
    rw [hconst]
    have h := exp_neg_heteroURec_const (k - 2) (by positivity : (0 : ℝ) < 1 / (k : ℝ))
    have he : -((k - 2 : ℕ) + 1 : ℤ) = 1 - (k : ℤ) := by omega
    rw [he] at h
    have hlog := congrArg Real.log h
    rw [Real.log_exp] at hlog
    have hu : heteroURec (k - 2) (fun _ => 1 / (k : ℝ)) = lambdaK k / (k : ℝ) := by
      unfold lambdaK pkParam
      have hdiv : heteroURec (k - 2) (fun _ => 1 / (k : ℝ)) / (1 / (k : ℝ)) =
          (k : ℝ) * heteroURec (k - 2) (fun _ => 1 / (k : ℝ)) := by field_simp [hkpos.ne']
      rw [hdiv] at hlog
      have : (k : ℝ) * heteroURec (k - 2) (fun _ => 1 / (k : ℝ)) = -Real.log (1 - (2 : ℝ) ^ (1 - (k : ℤ))) := by linarith
      field_simp [hkpos.ne']
      linarith
    rw [hu, Nat.sub_zero, Nat.cast_zero, zero_add, div_self hkpos.ne', mul_one]
  · by_cases htk : t ≥ k - 1
    · -- `t = k - 1` or `t = k`: all first `k - 1` entries are `1`, so `heteroU = lambdaK k`!
      have hconst : (fun i : Fin (k - 2 + 1) => stepVertex k t ⟨i.1, by omega⟩) = fun _ => 1 := by
        ext i; simp only [stepVertex]; rw [if_pos (by omega)]
      unfold heteroU
      rw [hconst]
      have h := exp_neg_heteroURec_const (k - 2) zero_lt_one
      have he : -((k - 2 : ℕ) + 1 : ℤ) = 1 - (k : ℤ) := by omega
      rw [div_one, he] at h
      have hlog := congrArg Real.log h
      rw [Real.log_exp] at hlog
      have hu : heteroURec (k - 2) (fun _ => 1) = lambdaK k := by unfold lambdaK pkParam; linarith
      rw [hu]
      have hlam_pos : 0 < lambdaK k := by
        unfold lambdaK; rw [neg_pos]; exact Real.log_neg (pkParam_pos hk) (pkParam_lt_one hk)
      have hsum_le : (t : ℝ) + ((k - t : ℕ) : ℝ) / (k : ℝ) ≤ (k : ℝ) := by
        have h1 : ((k - t : ℕ) : ℝ) / (k : ℝ) ≤ ((k - t : ℕ) : ℝ) :=
          div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (show 1 ≤ k by omega))
        have h2 : (t : ℝ) + ((k - t : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Nat.add_sub_of_le ht
        linarith
      calc (lambdaK k / (k : ℝ)) * ((t : ℝ) + ((k - t : ℕ) : ℝ) / (k : ℝ))
          ≤ (lambdaK k / (k : ℝ)) * (k : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = lambdaK k := div_mul_cancel₀ _ hkpos.ne'
    · -- `1 ≤ t ≤ k - 2`: use `exp_neg_heteroURec_step` + `heteroStep_exact_exp`!
      have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
      have htk2 : t + 2 ≤ k := by omega
      have hstep := exp_neg_heteroURec_step (k - 2) t ht1 (by omega) (by positivity : (0 : ℝ) < 1 / (k : ℝ))
      have hvec : (fun i : Fin (k - 2 + 1) => stepVertex k t ⟨i.1, by omega⟩) =
          (fun i : Fin (k - 2 + 1) => if i.1 < t then 1 else 1 / (k : ℝ)) := rfl
      unfold heteroU
      rw [hvec]
      have h1div : (1 : ℝ) / (1 / (k : ℝ)) = (k : ℝ) := by field_simp [hkpos.ne']
      have he : (t : ℤ) - ((k - 2 : ℕ) + 1 : ℤ) = 1 - (k : ℤ) + (t : ℤ) := by omega
      rw [h1div, he, Real.rpow_natCast] at hstep
      have hexact := heteroStep_exact_exp ht1 htk2
      have hle : Real.exp (-(heteroURec (k - 2) (fun i => if i.1 < t then 1 else 1 / (k : ℝ)) / (1 / (k : ℝ)))) ≤
          (pkParam k) ^ (1 + (t : ℝ) - (t : ℝ) / (k : ℝ)) := hstep.le.trans hexact
      have hlog := Real.log_le_log (Real.exp_pos _) hle
      rw [Real.log_exp, Real.log_rpow (pkParam_pos hk)] at hlog
      have hdiv : heteroURec (k - 2) (fun i => if i.1 < t then 1 else 1 / (k : ℝ)) / (1 / (k : ℝ)) =
          (k : ℝ) * heteroURec (k - 2) (fun i => if i.1 < t then 1 else 1 / (k : ℝ)) := by
        field_simp [hkpos.ne']
      rw [hdiv] at hlog
      have hsum_eq : (t : ℝ) + ((k - t : ℕ) : ℝ) / (k : ℝ) = 1 + (t : ℝ) - (t : ℝ) / (k : ℝ) := by
        rw [Nat.cast_sub ht]; field_simp [hkpos.ne']; ring
      rw [hsum_eq]
      unfold lambdaK
      rw [div_mul_eq_mul_div, div_le_iff₀ hkpos]
      linarith

/-- **Simplex Linear Lower Bound for `heteroU`:**
    For every `k ≥ 2` and every `a : Fin k → ℝ` in the simplex
    `1 ≥ a 0 ≥ a 1 ≥ ... ≥ a (k - 1) ≥ 1 / k`,
    `(lambdaK k / k) * ∑ i, a i ≤ heteroU k hk a`. -/
theorem heteroU_ge_linear {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℝ)
    (ha_le1 : ∀ i, a i ≤ 1) (ha_ge : ∀ i, 1 / (k : ℝ) ≤ a i)
    (ha_anti : Antitone a) :
    (lambdaK k / (k : ℝ)) * ∑ i : Fin k, a i ≤ heteroU k hk a := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hden_pos : 0 < 1 - 1 / (k : ℝ) := by
    rw [sub_pos, div_lt_one hkpos]; exact_mod_cast (show 1 < k by omega)
  -- Explicit convex combination weights `w : Fin (k + 1) → ℝ`:
  -- `w 0 = (1 - a 0) / (1 - 1/k)`, `w t = (a (t-1) - a t) / (1 - 1/k)` (`1 ≤ t ≤ k-1`),
  -- `w k = (a (k-1) - 1/k) / (1 - 1/k)`.
  let b : ℕ → ℝ := fun t =>
    if t = 0 then 1
    else if ht : t ≤ k then a ⟨t - 1, by omega⟩
    else 1 / (k : ℝ)
  let w : Fin (k + 1) → ℝ := fun t => (b t.1 - b (t.1 + 1)) / (1 - 1 / (k : ℝ))
  have hw_nn : ∀ t : Fin (k + 1), 0 ≤ w t := by
    intro ⟨t, ht⟩
    apply div_nonneg _ hden_pos.le
    dsimp [b]
    by_cases ht0 : t = 0
    · subst ht0; simp only [ite_true, zero_add, show 1 ≤ k by omega, dite_true]
      linarith [ha_le1 ⟨0, by omega⟩]
    · by_cases htk : t < k
      · simp only [ht0, ite_false, show t ≤ k by omega, show t + 1 ≤ k by omega, dite_true]
        have hle : (⟨t - 1, by omega⟩ : Fin k) ≤ ⟨t, by omega⟩ := by
          change t - 1 ≤ t; omega
        linarith [ha_anti hle]
      · have hteq : t = k := by omega
        subst t
        simp only [ht0, ite_false, le_refl, dite_true, show ¬ k + 1 ≤ k by omega, dite_false]
        linarith [ha_ge ⟨k - 1, by omega⟩]
  -- Telescoping helper: `∑ t ∈ Finset.range m, (b t - b (t + 1)) = b 0 - b m`.
  have htele : ∀ m : ℕ, ∑ t ∈ Finset.range m, (b t - b (t + 1)) = b 0 - b m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hw_sum : ∑ t : Fin (k + 1), w t = 1 := by
    dsimp [w]
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun t => b t - b (t + 1)), htele (k + 1)]
    have hb0 : b 0 = 1 := by simp [b]
    have hbk1 : b (k + 1) = 1 / (k : ℝ) := by
      simp [b, show k + 1 ≠ 0 by omega, show ¬ k + 1 ≤ k by omega]
    rw [hb0, hbk1, div_self hden_pos.ne']
  -- Convex combination identity: `∑ t : Fin (k + 1), w t • stepVertex k t.1 = a`.
  have hcomb : ∑ t : Fin (k + 1), w t • stepVertex k t.1 = a := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsplit : ∀ t : Fin (k + 1),
        w t * stepVertex k t.1 i = w t * (1 / (k : ℝ)) +
          (if i.1 < t.1 then w t * (1 - 1 / (k : ℝ)) else 0) := by
      intro t; unfold stepVertex; split_ifs <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul]
    have htail : ∑ t : Fin (k + 1), (if i.1 < t.1 then w t * (1 - 1 / (k : ℝ)) else 0) =
        ∑ t ∈ Finset.Ico (i.1 + 1) (k + 1), (b t - b (t + 1)) := by
      rw [Fin.sum_univ_eq_sum_range (fun t => if i.1 < t then ((b t - b (t + 1)) / (1 - 1 / (k : ℝ))) * (1 - 1 / (k : ℝ)) else 0)]
      have h1 : ∀ t : ℕ, (if i.1 < t then ((b t - b (t + 1)) / (1 - 1 / (k : ℝ))) * (1 - 1 / (k : ℝ)) else 0) =
          (if i.1 < t then b t - b (t + 1) else 0) := fun t => by
        split_ifs
        · exact div_mul_cancel₀ _ hden_pos.ne'
        · rfl
      simp_rw [h1, ← Finset.sum_filter]
      apply Finset.sum_congr
      · ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      · intros; rfl
    rw [htail]
    have htele2 : ∑ t ∈ Finset.Ico (i.1 + 1) (k + 1), (b t - b (t + 1)) = b (i.1 + 1) - b (k + 1) := by
      have h := Finset.sum_range_add_sum_Ico (fun t => b t - b (t + 1)) (show i.1 + 1 ≤ k + 1 by omega)
      rw [htele (i.1 + 1), htele (k + 1)] at h
      linarith
    rw [htele2]
    have hbi : b (i.1 + 1) = a i := by
      simp [b, show i.1 + 1 ≤ k by omega]
    have hbk1 : b (k + 1) = 1 / (k : ℝ) := by
      simp [b, show k + 1 ≠ 0 by omega, show ¬ k + 1 ≤ k by omega]
    rw [hbi, hbk1]; ring
  -- Apply Jensen (`ConcaveOn.le_map_sum`) to `heteroURec (k - 2)`!
  let proj : (Fin k → ℝ) → (Fin (k - 2 + 1) → ℝ) := fun v j => v ⟨j.1, by omega⟩
  have hproj_comb : ∑ t : Fin (k + 1), w t • proj (stepVertex k t.1) = proj a := by
    ext j
    have := congrFun hcomb ⟨j.1, by omega⟩
    simpa [proj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hpos_v : ∀ t : Fin (k + 1), proj (stepVertex k t.1) ∈ { v : Fin (k - 2 + 1) → ℝ | ∀ j, 0 < v j } := by
    intro t j; dsimp [proj, stepVertex]; split_ifs <;> positivity
  have hjensen := (concaveOn_heteroURec (k - 2)).le_map_sum (t := Finset.univ)
    (fun t _ => hw_nn t) hw_sum (fun t _ => hpos_v t)
  rw [hproj_comb] at hjensen
  have hstep_sum : (lambdaK k / (k : ℝ)) * ∑ i : Fin k, a i ≤
      ∑ t : Fin (k + 1), w t * heteroU k hk (stepVertex k t.1) := by
    have hlin : ∑ i : Fin k, a i = ∑ t : Fin (k + 1), w t * ∑ i : Fin k, stepVertex k t.1 i := by
      conv_lhs => rw [← hcomb]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro t _
      rw [Finset.mul_sum]
    rw [hlin, Finset.mul_sum]
    apply Finset.sum_le_sum; intro t _
    have h1 := heteroU_stepVertex hk (Nat.le_of_lt_succ t.2)
    have h2 : (lambdaK k / (k : ℝ)) * (w t * ∑ i : Fin k, stepVertex k t.1 i) =
        w t * ((lambdaK k / (k : ℝ)) * ∑ i : Fin k, stepVertex k t.1 i) := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (hw_nn t)
  exact hstep_sum.trans (by simpa [heteroU, proj, smul_eq_mul] using hjensen)

/-! ### Part 3: Finite Boolean-cube variable-by-variable Hölder recursion (Finner) -/

/-- Uniform expectation on the finite Boolean cube `X → Bool`. -/
def boolExpect (X : Type*) [Fintype X] (f : (X → Bool) → ℝ) : ℝ :=
  (∑ ω : X → Bool, f ω) / (2 : ℝ) ^ (Fintype.card X)

/-- Uniform probability of an event on `X → Bool`. -/
def boolProb (X : Type*) [Fintype X] (P : (X → Bool) → Prop) : ℝ :=
  boolExpect X (fun ω => if P ω then 1 else 0)

/-- Single-bit Finner/Hölder inequality via weighted AM-GM:
    For `d = A.card ≥ 1` nonnegative pairs `(u i, v i)` (`i ∈ A`),
    `(1/2) (∏_{i ∈ A} u i + ∏_{i ∈ A} v i) ≤ ∏_{i ∈ A} ((1/2) (u i ^ d + v i ^ d)) ^ (1 / d)`. -/
theorem one_bit_holder {ι : Type*} (A : Finset ι) (hA : A.Nonempty)
    (u v : ι → ℝ) (hu : ∀ i ∈ A, 0 ≤ u i) (hv : ∀ i ∈ A, 0 ≤ v i) :
    let d := A.card
    (1 / 2 : ℝ) * (∏ i ∈ A, u i + ∏ i ∈ A, v i) ≤
      ∏ i ∈ A, ((1 / 2 : ℝ) * (u i ^ d + v i ^ d)) ^ ((1 : ℝ) / (d : ℝ)) := by
  intro d
  have hd : 1 ≤ d := hA.card_pos
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let N : ι → ℝ := fun i => ((1 / 2 : ℝ) * (u i ^ d + v i ^ d)) ^ ((1 : ℝ) / (d : ℝ))
  have hN_nn : ∀ i ∈ A, 0 ≤ N i := fun i hi =>
    Real.rpow_nonneg (by positivity [hu i hi, hv i hi]) _
  by_cases hzero : ∃ i ∈ A, N i = 0
  · obtain ⟨i₀, hi₀, hNi₀⟩ := hzero
    have hsum0 : (1 / 2 : ℝ) * (u i₀ ^ d + v i₀ ^ d) = 0 := by
      by_contra hne
      have hpos : 0 < (1 / 2 : ℝ) * (u i₀ ^ d + v i₀ ^ d) :=
        lt_of_le_of_ne (by positivity [hu i₀ hi₀, hv i₀ hi₀]) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos _).ne' hNi₀
    have hu0 : u i₀ = 0 := by
      have h1 : u i₀ ^ d = 0 := by nlinarith [pow_nonneg (hu i₀ hi₀) d, pow_nonneg (hv i₀ hi₀) d]
      exact eq_zero_of_pow_eq_zero h1
    have hv0 : v i₀ = 0 := by
      have h1 : v i₀ ^ d = 0 := by nlinarith [pow_nonneg (hu i₀ hi₀) d, pow_nonneg (hv i₀ hi₀) d]
      exact eq_zero_of_pow_eq_zero h1
    rw [Finset.prod_eq_zero hi₀ hu0, Finset.prod_eq_zero hi₀ hv0, add_zero, mul_zero]
    exact Finset.prod_nonneg hN_nn
  · push_neg at hzero
    have hN_pos : ∀ i ∈ A, 0 < N i := fun i hi => lt_of_le_of_ne (hN_nn i hi) (Ne.symm (hzero i hi))
    have hprodN_pos : 0 < ∏ i ∈ A, N i := Finset.prod_pos hN_pos
    have hN_pow : ∀ i ∈ A, (N i) ^ d = (1 / 2 : ℝ) * (u i ^ d + v i ^ d) := by
      intro i hi
      dsimp [N]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity [hu i hi, hv i hi]),
        one_div_mul_cancel hdR.ne', Real.rpow_one]
    -- Apply weighted AM-GM (`Real.geom_mean_le_arith_mean_weighted`) to `(u i / N i)^d` and `(v i / N i)^d`.
    have hw_sum : ∑ _i ∈ A, (1 : ℝ) / (d : ℝ) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hdR.ne']
    have ham_u : ∏ i ∈ A, (u i / N i) ≤ ∑ i ∈ A, (1 / (d : ℝ)) * (u i / N i) ^ d := by
      have h := Real.geom_mean_le_arith_mean_weighted A (fun _ => (1 : ℝ) / (d : ℝ))
        (fun i => (u i / N i) ^ d) (fun _ _ => by positivity) hw_sum
        (fun i hi => pow_nonneg (div_nonneg (hu i hi) (hN_pos i hi).le) d)
      refine le_trans (le_of_eq ?_) h
      apply Finset.prod_congr rfl; intro i hi
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (hu i hi) (hN_pos i hi).le),
        mul_one_div_cancel hdR.ne', Real.rpow_one]
    have ham_v : ∏ i ∈ A, (v i / N i) ≤ ∑ i ∈ A, (1 / (d : ℝ)) * (v i / N i) ^ d := by
      have h := Real.geom_mean_le_arith_mean_weighted A (fun _ => (1 : ℝ) / (d : ℝ))
        (fun i => (v i / N i) ^ d) (fun _ _ => by positivity) hw_sum
        (fun i hi => pow_nonneg (div_nonneg (hv i hi) (hN_pos i hi).le) d)
      refine le_trans (le_of_eq ?_) h
      apply Finset.prod_congr rfl; intro i hi
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (hv i hi) (hN_pos i hi).le),
        mul_one_div_cancel hdR.ne', Real.rpow_one]
    have havg : (1 / 2 : ℝ) * (∏ i ∈ A, (u i / N i) + ∏ i ∈ A, (v i / N i)) ≤ 1 := by
      calc (1 / 2 : ℝ) * (∏ i ∈ A, (u i / N i) + ∏ i ∈ A, (v i / N i))
          ≤ (1 / 2 : ℝ) * ((∑ i ∈ A, (1 / (d : ℝ)) * (u i / N i) ^ d) +
              (∑ i ∈ A, (1 / (d : ℝ)) * (v i / N i) ^ d)) := by linarith
        _ = ∑ i ∈ A, (1 / (d : ℝ)) * ((1 / 2 : ℝ) * (u i ^ d + v i ^ d) / (N i) ^ d) := by
              rw [← Finset.sum_add_distrib, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro i hi
              rw [div_pow, div_pow]; ring
        _ = ∑ i ∈ A, (1 / (d : ℝ)) * 1 := by
              apply Finset.sum_congr rfl; intro i hi
              rw [← hN_pow i hi, div_self (pow_pos (hN_pos i hi) d).ne']
        _ = 1 := by simpa only [mul_one] using hw_sum
    have hmul := mul_le_mul_of_nonneg_right havg hprodN_pos.le
    rw [one_mul, mul_assoc, add_mul, Finset.prod_div_distrib, Finset.prod_div_distrib,
      div_mul_cancel₀ _ hprodN_pos.ne', div_mul_cancel₀ _ hprodN_pos.ne'] at hmul
    exact hmul

/-- Conditional `L^d` norm of a function `g : (X → Bool) → ℝ` over a single coordinate `x : X`. -/
def bitLpNorm {X : Type*} (x : X) (d : ℕ) (g : (X → Bool) → ℝ) : (X → Bool) → ℝ :=
  fun ω =>
    if d = 0 then g ω
    else ((1 / 2 : ℝ) * (g (Function.update ω x false) ^ d + g (Function.update ω x true) ^ d)) ^
      ((1 : ℝ) / (d : ℝ))

/-- Iterated conditional mixed norm of `g` integrating out a list of coordinates `l` with
    exponents `d : X → ℕ`. -/
def iterBitNorm {X : Type*} (d : X → ℕ) : List X → ((X → Bool) → ℝ) → (X → Bool) → ℝ
  | [], g => g
  | x :: xs, g => iterBitNorm d xs (bitLpNorm x (d x) g)

theorem bitLpNorm_nonneg {X : Type*} (x : X) (d : ℕ) {g : (X → Bool) → ℝ}
    (hg : ∀ ω, 0 ≤ g ω) (ω : X → Bool) : 0 ≤ bitLpNorm x d g ω := by
  unfold bitLpNorm
  split_ifs
  · exact hg ω
  · exact Real.rpow_nonneg (by positivity [hg (Function.update ω x false), hg (Function.update ω x true)]) _

theorem iterBitNorm_nonneg {X : Type*} (d : X → ℕ) :
    ∀ (l : List X) {g : (X → Bool) → ℝ}, (∀ ω, 0 ≤ g ω) → ∀ ω, 0 ≤ iterBitNorm d l g ω
  | [], _, hg, ω => hg ω
  | x :: xs, _, hg, ω => iterBitNorm_nonneg d xs (bitLpNorm_nonneg x (d x) hg) ω

/-- If `g` does not depend on coordinate `x`, then `bitLpNorm x d g = g` (for `g ≥ 0`). -/
theorem bitLpNorm_indep {X : Type*} {x : X} (d : ℕ) {g : (X → Bool) → ℝ}
    (hg : ∀ ω, 0 ≤ g ω) (hindep : ∀ ω b, g (Function.update ω x b) = g ω) :
    bitLpNorm x d g = g := by
  funext ω
  unfold bitLpNorm
  split_ifs with hd
  · rfl
  · rw [hindep ω false, hindep ω true]
    have h2 : (1 / 2 : ℝ) * (g ω ^ d + g ω ^ d) = g ω ^ d := by ring
    rw [h2, ← Real.rpow_natCast, ← Real.rpow_mul (hg ω),
      mul_one_div_cancel (by exact_mod_cast hd), Real.rpow_one]

/-- `bitLpNorm x d g` never depends on coordinate `x` (when `d ≠ 0`). -/
theorem bitLpNorm_const_at {X : Type*} (x : X) {d : ℕ} (hd : d ≠ 0) (g : (X → Bool) → ℝ)
    (ω : X → Bool) (b : Bool) :
    bitLpNorm x d g (Function.update ω x b) = bitLpNorm x d g ω := by
  simp [bitLpNorm, hd, Function.update_idem]

/-- `bitLpNorm x d g` preserves independence from any coordinate `y ≠ x`. -/
theorem bitLpNorm_preserves_indep {X : Type*} {x y : X} (hxy : y ≠ x) (d : ℕ)
    {g : (X → Bool) → ℝ} (hindep : ∀ ω b, g (Function.update ω y b) = g ω)
    (ω : X → Bool) (b : Bool) :
    bitLpNorm x d g (Function.update ω y b) = bitLpNorm x d g ω := by
  unfold bitLpNorm
  split_ifs
  · exact hindep ω b
  · rw [Function.update_comm hxy, hindep _ b, Function.update_comm hxy, hindep _ b]

/-- Conditional expectation over a single bit `x : X`: `(1/2)(f(ω[x:=false]) + f(ω[x:=true]))`. -/
def bitAvg {X : Type*} (x : X) (f : (X → Bool) → ℝ) (ω : X → Bool) : ℝ :=
  (1 / 2 : ℝ) * (f (Function.update ω x false) + f (Function.update ω x true))

/-- Iterated expectation over a list of bits `l`. -/
def iterBitAvg {X : Type*} : List X → ((X → Bool) → ℝ) → (X → Bool) → ℝ
  | [], f => f
  | x :: xs, f => iterBitAvg xs (bitAvg x f)

theorem bitAvg_mono {X : Type*} (x : X) {f g : (X → Bool) → ℝ} (h : ∀ ω, f ω ≤ g ω) (ω : X → Bool) :
    bitAvg x f ω ≤ bitAvg x g ω := by
  unfold bitAvg; linarith [h (Function.update ω x false), h (Function.update ω x true)]

theorem iterBitAvg_mono {X : Type*} :
    ∀ (l : List X) {f g : (X → Bool) → ℝ}, (∀ ω, f ω ≤ g ω) → ∀ ω, iterBitAvg l f ω ≤ iterBitAvg l g ω
  | [], _, _, h, ω => h ω
  | x :: xs, _, _, h, ω => iterBitAvg_mono xs (bitAvg_mono x h) ω

/-- `boolExpect X f` is invariant under replacing `f` by `bitAvg x f`. -/
theorem boolExpect_bitAvg {X : Type*} [Fintype X] (x : X) (f : (X → Bool) → ℝ) :
    boolExpect X (bitAvg x f) = boolExpect X f := by
  unfold boolExpect bitAvg
  congr 1
  -- Flip coordinate `x` is an involution on `X → Bool`!
  let flip : (X → Bool) → (X → Bool) := fun ω => Function.update ω x (!ω x)
  have hflip_inv : Function.Involutive flip := by
    intro ω; ext y; by_cases hy : y = x
    · subst hy; simp [flip]
    · simp [flip, hy]
  have hsum_flip : ∑ ω : X → Bool, f (flip ω) = ∑ ω : X → Bool, f ω :=
    Equiv.sum_comp (Function.Involutive.toPerm flip hflip_inv) f
  have hpoint : ∀ ω : X → Bool,
      f (Function.update ω x false) + f (Function.update ω x true) = f ω + f (flip ω) := by
    intro ω
    cases hx : ω x
    · have h1 : Function.update ω x false = ω := by
        ext y; by_cases hy : y = x
        · subst hy; simp [hx]
        · simp [hy]
      have h2 : flip ω = Function.update ω x true := by
        ext y; by_cases hy : y = x
        · subst hy; simp [flip, hx]
        · simp [flip, hy]
      rw [h1, h2]
    · have h1 : Function.update ω x true = ω := by
        ext y; by_cases hy : y = x
        · subst hy; simp [hx]
        · simp [hy]
      have h2 : flip ω = Function.update ω x false := by
        ext y; by_cases hy : y = x
        · subst hy; simp [flip, hx]
        · simp [flip, hy]
      rw [h1, h2, add_comm]
  simp_rw [hpoint, ← Finset.mul_sum, Finset.sum_add_distrib, hsum_flip]
  ring

theorem boolExpect_iterBitAvg {X : Type*} [Fintype X] :
    ∀ (l : List X) (f : (X → Bool) → ℝ), boolExpect X (iterBitAvg l f) = boolExpect X f
  | [], _ => rfl
  | x :: xs, f => (boolExpect_iterBitAvg xs (bitAvg x f)).trans (boolExpect_bitAvg x f)

/-- **Iterated Finner Hölder Inequality on `X → Bool`:**
    Integrating out any list of bits `l` from `∏ i, g i ω` with multiplicity `d x = |{i : x ∈ S i}|`
    is bounded by `∏ i, iterBitNorm d l (g i) ω`. -/
theorem iterBitAvg_prod_le_prod_iterBitNorm {X ι : Type*} [Fintype ι]
    (S : ι → Finset X) (l : List X) (g : ι → (X → Bool) → ℝ)
    (hnn : ∀ i ω, 0 ≤ g i ω)
    (hdep : ∀ i x, x ∉ S i → ∀ ω b, g i (Function.update ω x b) = g i ω) :
    let d : X → ℕ := fun x => (Finset.univ.filter (fun i : ι => x ∈ S i)).card
    ∀ ω, iterBitAvg l (fun ω' => ∏ i : ι, g i ω') ω ≤ ∏ i : ι, iterBitNorm d l (g i) ω := by
  intro d
  induction l generalizing g with
  | nil => intro ω; exact le_rfl
  | cons x xs ih =>
    intro ω
    -- Step 1: `bitAvg x (∏ i, g i) ≤ ∏ i, bitLpNorm x (d x) (g i)` pointwise!
    have hstep : ∀ ω', bitAvg x (fun ω'' => ∏ i : ι, g i ω'') ω' ≤
        ∏ i : ι, bitLpNorm x (d x) (g i) ω' := by
      intro ω'
      let A : Finset ι := Finset.univ.filter (fun i : ι => x ∈ S i)
      have hAc : ∀ i ∈ Aᶜ, ∀ b, g i (Function.update ω' x b) = g i ω' := by
        intro i hi b
        have hnot : x ∉ S i := by simpa [A] using hi
        exact hdep i x hnot ω' b
      have hprod_split : ∀ b, ∏ i : ι, g i (Function.update ω' x b) =
          (∏ i ∈ A, g i (Function.update ω' x b)) * (∏ i ∈ Aᶜ, g i ω') := by
        intro b
        rw [← Finset.prod_mul_prod_compl A]
        congr 1
        exact Finset.prod_congr rfl (fun i hi => hAc i hi b)
      have hnorm_split : ∏ i : ι, bitLpNorm x (d x) (g i) ω' =
          (∏ i ∈ A, bitLpNorm x (d x) (g i) ω') * (∏ i ∈ Aᶜ, g i ω') := by
        rw [← Finset.prod_mul_prod_compl A]
        congr 1
        apply Finset.prod_congr rfl; intro i hi
        have hnot : x ∉ S i := by simpa [A] using hi
        exact congrFun (bitLpNorm_indep (d x) (hnn i) (hdep i x hnot)) ω'
      unfold bitAvg
      dsimp only
      rw [hprod_split false, hprod_split true, ← add_mul, ← mul_assoc, hnorm_split]
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun i _ => hnn i ω')
      by_cases hA : A.Nonempty
      · have hdx : d x = A.card := rfl
        have hCard_ne : A.card ≠ 0 := hA.card_pos.ne'
        have h1 := one_bit_holder A hA
          (fun i => g i (Function.update ω' x false))
          (fun i => g i (Function.update ω' x true))
          (fun i _ => hnn i _) (fun i _ => hnn i _)
        refine h1.trans_eq ?_
        apply Finset.prod_congr rfl; intro i _
        simp only [bitLpNorm, hdx, if_neg hCard_ne]
      · rw [Finset.not_nonempty_iff_eq_empty] at hA
        norm_num [hA]
    -- Step 2: apply `iterBitAvg_mono` and IH to `g' i := bitLpNorm x (d x) (g i)`!
    have hnn' : ∀ i ω', 0 ≤ bitLpNorm x (d x) (g i) ω' := fun i => bitLpNorm_nonneg x (d x) (hnn i)
    have hdep' : ∀ i y, y ∉ S i → ∀ ω' b,
        bitLpNorm x (d x) (g i) (Function.update ω' y b) = bitLpNorm x (d x) (g i) ω' := by
      intro i y hy ω' b
      by_cases hyx : y = x
      · subst x
        rw [bitLpNorm_indep (d y) (hnn i) (hdep i y hy)]
        exact hdep i y hy ω' b
      · exact bitLpNorm_preserves_indep hyx (d x) (hdep i y hy) ω' b
    exact (iterBitAvg_mono xs hstep ω).trans (ih (fun i => bitLpNorm x (d x) (g i)) hnn' hdep' ω)

/-! ### Part 4: Single padded nonconstancy test evaluation and Lemma 1 -/

/-- A signed bit test `T : Finset (X × Bool)` succeeds on `ω : X → Bool` iff the signed bits
    `ω s.1 == s.2` are not all equal (i.e., both `true` and `false` occur). -/
def nonconstTest {X : Type*} (T : Finset (X × Bool)) (ω : X → Bool) : Prop :=
  (∃ s ∈ T, ω s.1 = s.2) ∧ (∃ s ∈ T, ω s.1 ≠ s.2)

/-- A test is automatic if some bit appears with both signs in `T`. -/
def isAutomaticTest {X : Type*} (T : Finset (X × Bool)) : Prop :=
  ∃ x : X, (x, true) ∈ T ∧ (x, false) ∈ T

theorem nonconstTest_of_isAutomatic {X : Type*} {T : Finset (X × Bool)}
    (h : isAutomaticTest T) (ω : X → Bool) : nonconstTest T ω := by
  obtain ⟨x, ht, hf⟩ := h
  cases hx : ω x
  · exact ⟨⟨(x, false), hf, hx⟩, ⟨(x, true), ht, by simp [hx]⟩⟩
  · exact ⟨⟨(x, true), ht, hx⟩, ⟨(x, false), hf, by simp [hx]⟩⟩

/-- Indicator of a nonconstancy test on a finite list of `k` distinct signed bits:
    after integrating out the first `j + 1` bits (`j < k - 1`) with exponents `d_0, ..., d_j ≥ 1`,
    the conditional mixed norm is `1` if the remaining bits are nonconstant, and
    `exp(-heteroURec j (fun i => 1 / d_i))` if the remaining bits are constant! -/
theorem single_test_iterBitNorm {X : Type*} (d : X → ℕ)
    (k : ℕ) (hk : 2 ≤ k) (xs : Fin k → X) (hxs_inj : Function.Injective xs)
    (sgn : Fin k → Bool) (hd_pos : ∀ i : Fin k, 1 ≤ d (xs i)) :
    let g0 : (X → Bool) → ℝ := fun ω =>
      if (∃ i : Fin k, ω (xs i) = sgn i) ∧ (∃ i : Fin k, ω (xs i) ≠ sgn i) then 1 else 0
    let a : Fin k → ℝ := fun i => 1 / (d (xs i) : ℝ)
    ∀ ω, iterBitNorm d (List.ofFn xs) g0 ω = Real.exp (-heteroU k hk a) := by
  intro g0 a
  -- Helper: prove by induction on `m ≤ k - 2` that after integrating `xs 0, ..., xs m`,
  -- the function equals `1` if `{xs (m+1), ..., xs (k-1)}` is nonconstant, and
  -- `exp(-heteroURec m (fun i => a i))` if they are all equal!
  have hprefix : ∀ (m : ℕ) (hm : m ≤ k - 2) (ω : X → Bool),
      iterBitNorm d (List.ofFn (fun i : Fin (m + 1) => xs ⟨i.1, by omega⟩)) g0 ω =
        if (∃ i : Fin k, m + 1 ≤ i.1 ∧ ω (xs i) = sgn i) ∧
           (∃ i : Fin k, m + 1 ≤ i.1 ∧ ω (xs i) ≠ sgn i)
        then 1
        else Real.exp (-heteroURec m (fun i => a ⟨i.1, by omega⟩)) := by
    intro m
    induction m with
    | zero =>
      intro hm ω
      have hlist : List.ofFn (fun i : Fin 1 => xs ⟨i.1, by omega⟩) = [xs ⟨0, by omega⟩] := by
        simp [List.ofFn_succ]
      rw [hlist]
      simp only [iterBitNorm, bitLpNorm]
      have hd0 : d (xs ⟨0, by omega⟩) ≠ 0 := (Nat.ne_of_gt (hd_pos ⟨0, by omega⟩))
      rw [if_neg hd0]
      have hother_eq : ∀ (b : Bool) (i : Fin k), 1 ≤ i.1 →
          Function.update ω (xs ⟨0, by omega⟩) b (xs i) = ω (xs i) := by
        intro b i hi
        exact Function.update_of_ne (fun heq => by have := hxs_inj heq; simp only [Fin.ext_iff] at this; omega) _ _
      split_ifs with hnc
      · -- Remaining coordinates `i ≥ 1` are already nonconstant -> `g0 = 1` for both `false` and `true`!
        have hg_one : ∀ b : Bool, g0 (Function.update ω (xs ⟨0, by omega⟩) b) = 1 := by
          intro b; dsimp [g0]; rw [if_pos]
          rcases hnc with ⟨⟨i₁, hi₁, h1⟩, ⟨i₂, hi₂, h2⟩⟩
          exact ⟨⟨i₁, by rwa [hother_eq b i₁ hi₁]⟩, ⟨i₂, by rwa [hother_eq b i₂ hi₂]⟩⟩
        rw [hg_one false, hg_one true]
        norm_num
      · -- Remaining coordinates `i ≥ 1` are constant (and nonempty since `k ≥ 2`):
        -- one value of `b` makes `g0 = 1`, the other makes `g0 = 0`!
        have hi1 : (⟨1, by omega⟩ : Fin k).1 ≥ 1 := le_rfl
        have hconst : ∀ i : Fin k, 1 ≤ i.1 →
            (ω (xs i) = sgn i ↔ ω (xs ⟨1, by omega⟩) = sgn ⟨1, by omega⟩) := by
          intro i hi
          by_cases h1 : ω (xs ⟨1, by omega⟩) = sgn ⟨1, by omega⟩
          · simp only [h1, iff_true]
            by_contra hne
            exact hnc ⟨⟨⟨1, by omega⟩, le_rfl, h1⟩, ⟨i, hi, hne⟩⟩
          · simp only [h1, iff_false]
            intro heq
            exact hnc ⟨⟨i, hi, heq⟩, ⟨⟨1, by omega⟩, le_rfl, h1⟩⟩
        have hsum1 : g0 (Function.update ω (xs ⟨0, by omega⟩) false) ^ d (xs ⟨0, by omega⟩) +
            g0 (Function.update ω (xs ⟨0, by omega⟩) true) ^ d (xs ⟨0, by omega⟩) = 1 := by
          by_cases h1 : ω (xs ⟨1, by omega⟩) = sgn ⟨1, by omega⟩
          · -- All `i ≥ 1` have `ω (xs i) = sgn i`; so `g0 = 1` iff `b ≠ sgn 0`!
            have hval : ∀ b : Bool, g0 (Function.update ω (xs ⟨0, by omega⟩) b) =
                if b ≠ sgn ⟨0, by omega⟩ then 1 else 0 := by
              intro b; dsimp [g0]
              by_cases hb : b ≠ sgn ⟨0, by omega⟩
              · rw [if_pos hb, if_pos]
                refine ⟨⟨⟨1, by omega⟩, by rwa [hother_eq b _ le_rfl]⟩, ⟨⟨0, by omega⟩, by simpa using hb⟩⟩
              · push_neg at hb
                rw [if_neg (not_not.mpr hb), if_neg]
                rintro ⟨_, ⟨i, hi⟩⟩
                by_cases hi0 : i.1 = 0
                · have : i = ⟨0, by omega⟩ := Fin.ext hi0
                  rw [this] at hi
                  simp [hb] at hi
                · have hge : 1 ≤ i.1 := by omega
                  rw [hother_eq b i hge] at hi
                  exact hi ((hconst i hge).mpr h1)
            rw [hval false, hval true]
            cases sgn ⟨0, by omega⟩ <;> simp [zero_pow hd0]
          · -- All `i ≥ 1` have `ω (xs i) ≠ sgn i`; so `g0 = 1` iff `b = sgn 0`!
            have hval : ∀ b : Bool, g0 (Function.update ω (xs ⟨0, by omega⟩) b) =
                if b = sgn ⟨0, by omega⟩ then 1 else 0 := by
              intro b; dsimp [g0]
              by_cases hb : b = sgn ⟨0, by omega⟩
              · rw [if_pos hb, if_pos]
                refine ⟨⟨⟨0, by omega⟩, by simpa using hb⟩, ⟨⟨1, by omega⟩, by rwa [hother_eq b _ le_rfl]⟩⟩
              · rw [if_neg hb, if_neg]
                rintro ⟨⟨i, hi⟩, _⟩
                by_cases hi0 : i.1 = 0
                · have : i = ⟨0, by omega⟩ := Fin.ext hi0
                  rw [this] at hi
                  simp [hb] at hi
                · have hge : 1 ≤ i.1 := by omega
                  rw [hother_eq b i hge] at hi
                  exact h1 ((hconst i hge).mp hi)
            rw [hval false, hval true]
            cases sgn ⟨0, by omega⟩ <;> simp [zero_pow hd0]
        rw [hsum1, mul_one]
        simp only [heteroURec, a]
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv]
        congr 1
        simp [Fin.val_zero, mul_comm]
    | succ m ih =>
      intro hm ω
      have hlist : List.ofFn (fun i : Fin (m + 1 + 1) => xs ⟨i.1, by omega⟩) =
          List.ofFn (fun i : Fin (m + 1) => xs ⟨i.1, by omega⟩) ++ [xs ⟨m + 1, by omega⟩] := by
        rw [List.ofFn_succ', List.concat_eq_append]
        rfl
      -- Wait: `iterBitNorm d (l₁ ++ [x]) g = bitLpNorm x (d x) (iterBitNorm d l₁ g)`!
      have happend : ∀ (l₁ : List X) (x : X) (g : (X → Bool) → ℝ),
          iterBitNorm d (l₁ ++ [x]) g = bitLpNorm x (d x) (iterBitNorm d l₁ g) := by
        intro l₁; induction l₁ with
        | nil => intro x g; rfl
        | cons y ys ihl => intro x g; exact ihl x (bitLpNorm y (d y) g)
      rw [hlist, happend]
      simp only [bitLpNorm]
      have hd_ne : d (xs ⟨m + 1, by omega⟩) ≠ 0 := Nat.ne_of_gt (hd_pos ⟨m + 1, by omega⟩)
      rw [if_neg hd_ne]
      have hih_f := ih (by omega) (Function.update ω (xs ⟨m + 1, by omega⟩) false)
      have hih_t := ih (by omega) (Function.update ω (xs ⟨m + 1, by omega⟩) true)
      rw [hih_f, hih_t]
      have hother_eq : ∀ (b : Bool) (i : Fin k), m + 2 ≤ i.1 →
          Function.update ω (xs ⟨m + 1, by omega⟩) b (xs i) = ω (xs i) := by
        intro b i hi
        exact Function.update_of_ne (fun heq => by have := hxs_inj heq; simp only [Fin.ext_iff] at this; omega) _ _
      by_cases hnc : (∃ i : Fin k, m + 2 ≤ i.1 ∧ ω (xs i) = sgn i) ∧
          (∃ i : Fin k, m + 2 ≤ i.1 ∧ ω (xs i) ≠ sgn i)
      · -- Remaining `i ≥ m + 2` are nonconstant -> both branches evaluate to `1`!
        have hbranch : ∀ b : Bool,
            (∃ i : Fin k, m + 1 ≤ i.1 ∧ Function.update ω (xs ⟨m + 1, by omega⟩) b (xs i) = sgn i) ∧
            (∃ i : Fin k, m + 1 ≤ i.1 ∧ Function.update ω (xs ⟨m + 1, by omega⟩) b (xs i) ≠ sgn i) := by
          intro b
          rcases hnc with ⟨⟨i₁, hi₁, h1⟩, ⟨i₂, hi₂, h2⟩⟩
          exact ⟨⟨i₁, by omega, by rwa [hother_eq b i₁ hi₁]⟩, ⟨i₂, by omega, by rwa [hother_eq b i₂ hi₂]⟩⟩
        rw [if_pos (hbranch false), if_pos (hbranch true), if_pos hnc]
        norm_num
      · -- Remaining `i ≥ m + 2` are constant (nonempty since `m + 2 ≤ k - 1 < k`):
        -- one value of `b` gives `1`, the other gives `exp(-u_m)`!
        have hconst : ∀ i : Fin k, m + 2 ≤ i.1 →
            (ω (xs i) = sgn i ↔ ω (xs ⟨m + 2, by omega⟩) = sgn ⟨m + 2, by omega⟩) := by
          intro i hi
          by_cases h1 : ω (xs ⟨m + 2, by omega⟩) = sgn ⟨m + 2, by omega⟩
          · simp only [h1, iff_true]
            by_contra hne
            exact hnc ⟨⟨⟨m + 2, by omega⟩, le_rfl, h1⟩, ⟨i, hi, hne⟩⟩
          · simp only [h1, iff_false]
            intro heq
            exact hnc ⟨⟨i, hi, heq⟩, ⟨⟨m + 2, by omega⟩, le_rfl, h1⟩⟩
        set u := heteroURec m (fun i => a ⟨i.1, by omega⟩)
        have hsum_val :
            (if (∃ i : Fin k, m + 1 ≤ i.1 ∧ Function.update ω (xs ⟨m + 1, by omega⟩) false (xs i) = sgn i) ∧
                (∃ i : Fin k, m + 1 ≤ i.1 ∧ Function.update ω (xs ⟨m + 1, by omega⟩) false (xs i) ≠ sgn i)
             then (1 : ℝ) else Real.exp (-u)) ^ d (xs ⟨m + 1, by omega⟩) +
            (if (∃ i : Fin k, m + 1 ≤ i.1 ∧ Function.update ω (xs ⟨m + 1, by omega⟩) true (xs i) = sgn i) ∧
                (∃ i : Fin k, m + 1 ≤ i.1 ∧ Function.update ω (xs ⟨m + 1, by omega⟩) true (xs i) ≠ sgn i)
             then (1 : ℝ) else Real.exp (-u)) ^ d (xs ⟨m + 1, by omega⟩) =
            1 + Real.exp (-(u / a ⟨m + 1, by omega⟩)) := by
          have hexp_pow : Real.exp (-u) ^ d (xs ⟨m + 1, by omega⟩) =
              Real.exp (-(u / a ⟨m + 1, by omega⟩)) := by
            rw [← Real.exp_nat_mul]; congr 1
            dsimp [a]
            field_simp [show (d (xs ⟨m + 1, by omega⟩) : ℝ) ≠ 0 by exact_mod_cast hd_ne] <;> ring
          by_cases h1 : ω (xs ⟨m + 2, by omega⟩) = sgn ⟨m + 2, by omega⟩
          · have hiff : ∀ b : Bool,
                ((∃ i : Fin k, m + 1 ≤ i.1 ∧ Function.update ω (xs ⟨m + 1, by omega⟩) b (xs i) = sgn i) ∧
                 (∃ i : Fin k, m + 1 ≤ i.1 ∧ Function.update ω (xs ⟨m + 1, by omega⟩) b (xs i) ≠ sgn i)) ↔
                b ≠ sgn ⟨m + 1, by omega⟩ := by
              intro b; constructor
              · rintro ⟨_, ⟨i, hi, hne⟩⟩
                by_cases him : i.1 = m + 1
                · have : i = ⟨m + 1, by omega⟩ := Fin.ext him
                  rw [this] at hne
                  simpa using hne
                · have hge : m + 2 ≤ i.1 := by omega
                  rw [hother_eq b i hge] at hne
                  exact absurd ((hconst i hge).mpr h1) hne
              · intro hb
                exact ⟨⟨⟨m + 2, by omega⟩, Nat.le_succ (m + 1), by rwa [hother_eq b ⟨m + 2, by omega⟩ le_rfl]⟩,
                  ⟨⟨m + 1, by omega⟩, le_rfl, by simpa using hb⟩⟩
            simp_rw [hiff]
            cases sgn ⟨m + 1, by omega⟩ <;> simp [hexp_pow, add_comm]
          · have hiff : ∀ b : Bool,
                ((∃ i : Fin k, m + 1 ≤ i.1 ∧ Function.update ω (xs ⟨m + 1, by omega⟩) b (xs i) = sgn i) ∧
                 (∃ i : Fin k, m + 1 ≤ i.1 ∧ Function.update ω (xs ⟨m + 1, by omega⟩) b (xs i) ≠ sgn i)) ↔
                b = sgn ⟨m + 1, by omega⟩ := by
              intro b; constructor
              · rintro ⟨⟨i, hi, heq⟩, _⟩
                by_cases him : i.1 = m + 1
                · have : i = ⟨m + 1, by omega⟩ := Fin.ext him
                  rw [this] at heq
                  simpa using heq
                · have hge : m + 2 ≤ i.1 := by omega
                  rw [hother_eq b i hge] at heq
                  exact absurd ((hconst i hge).mp heq) h1
              · intro hb
                exact ⟨⟨⟨m + 1, by omega⟩, le_rfl, by simpa using hb⟩,
                  ⟨⟨m + 2, by omega⟩, Nat.le_succ (m + 1), by rwa [hother_eq b ⟨m + 2, by omega⟩ le_rfl]⟩⟩
            simp_rw [hiff]
            cases sgn ⟨m + 1, by omega⟩ <;> simp [hexp_pow, add_comm]
        rw [hsum_val, if_neg hnc]
        simp only [heteroURec, heteroPhi]
        have hpos : 0 < (1 / 2 : ℝ) * (1 + Real.exp (-(u / a ⟨m + 1, by omega⟩))) := by positivity
        rw [Real.rpow_def_of_pos hpos]
        congr 1
        have h1 : (1 / 2 : ℝ) * (1 + Real.exp (-(u / a ⟨m + 1, by omega⟩))) =
            (1 + Real.exp (-(u / a ⟨m + 1, by omega⟩))) / 2 := by ring
        rw [h1]
        dsimp [a, Fin.last]
        ring
  -- Now finish the last coordinate `xs (k - 1)`: after `k - 1` coordinates, only 1 coordinate remains,
  -- so it can NEVER be nonconstant (it is constant!), so the function is identically `exp(-u_{k-1})`,
  -- and integrating the last coordinate leaves the constant unchanged!
  intro ω
  have hlist_full : List.ofFn xs =
      List.ofFn (fun i : Fin (k - 2 + 1) => xs ⟨i.1, by omega⟩) ++ [xs ⟨k - 1, by omega⟩] := by
    have hk_eq : k = (k - 2 + 1) + 1 := by omega
    -- Compare lengths and elements using `List.ext_getElem`.
    apply List.ext_getElem
    · simp; omega
    · intro n h1 h2
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
      split_ifs with hlt
      · simp
      · have hn : n = k - 1 := by simp only [List.length_ofFn] at h1; omega
        have hn2 : n - (k - 2 + 1) = 0 := by omega
        simp [hn, hn2]
  have happend : ∀ (l₁ : List X) (x : X) (g : (X → Bool) → ℝ),
      iterBitNorm d (l₁ ++ [x]) g = bitLpNorm x (d x) (iterBitNorm d l₁ g) := by
    intro l₁; induction l₁ with
    | nil => intro x g; rfl
    | cons y ys ihl => intro x g; exact ihl x (bitLpNorm y (d y) g)
  rw [hlist_full, happend]
  have hconst_fn : iterBitNorm d (List.ofFn (fun i : Fin (k - 2 + 1) => xs ⟨i.1, by omega⟩)) g0 =
      fun _ => Real.exp (-heteroU k hk a) := by
    funext ω'
    rw [hprefix (k - 2) le_rfl ω', if_neg]
    · rfl
    · rintro ⟨⟨i₁, hi₁, h1⟩, ⟨i₂, hi₂, h2⟩⟩
      have heq : i₁ = i₂ := Fin.ext (by omega)
      subst heq; exact h2 h1
  rw [hconst_fn]
  have hind := bitLpNorm_indep (x := xs ⟨k - 1, by omega⟩) (d (xs ⟨k - 1, by omega⟩))
    (g := fun _ => Real.exp (-heteroU k hk a)) (fun _ => (Real.exp_pos _).le) (fun _ _ => rfl)
  exact congrFun hind ω

set_option maxHeartbeats 650000 in
/-- **Lemma 1 (Heterogeneous-Exponent Nonconstancy Bound, `lem:hetero-finner`):**
    Fix `k ≥ 2` and let `T : ι → Finset (X × Bool)` be a finite family of signed-bit tests on
    independent fair bits `X`, where each test has at most `k` signed bits and each bit `x : X`
    appears in at most `k` tests. Let `ι_rem` be the set of non-automatic tests and `v` be the
    number of distinct bits appearing in `ι_rem`. Then
    `P[∀ t, nonconstTest (T t)] ≤ p_k^{v / k}`. -/
theorem lemma1_hetero_finner {X ι : Type*} [Fintype X] [Fintype ι]
    {k : ℕ} (hk : 2 ≤ k) (T : ι → Finset (X × Bool))
    (hcard : ∀ t : ι, (T t).card ≤ k)
    (hdeg : ∀ x : X, (Finset.univ.filter (fun t : ι => ∃ b : Bool, (x, b) ∈ T t)).card ≤ k) :
    let rem : Finset ι := Finset.univ.filter (fun t => ¬ isAutomaticTest (T t))
    let usedBits : Finset X := Finset.univ.filter (fun x => ∃ t ∈ rem, ∃ b : Bool, (x, b) ∈ T t)
    boolProb X (fun ω => ∀ t : ι, nonconstTest (T t) ω) ≤
      (pkParam k) ^ ((usedBits.card : ℝ) / (k : ℝ)) := by
  intro rem usedBits
  -- Step 1: Extend the bit space `X` to `Y := X ⊕ (rem × Fin k)` by adding fresh private
  -- padding bits for each non-automatic test `t ∈ rem`!
  let Y := X ⊕ (rem × Fin k)
  letI : DecidableEq Y := Classical.decEq Y
  let ind (A : Prop) : ℝ := @ite ℝ A (Classical.propDecidable A) 1 0
  -- Project `Y → Bool` to `X → Bool`: `boolProb X P = boolProb Y (P ∘ Sum.inl)`.
  have hprob_lift : boolProb X (fun ω => ∀ t : ι, nonconstTest (T t) ω) =
      boolProb Y (fun ω : Y → Bool => ∀ t : ι, nonconstTest (T t) (fun x => ω (Sum.inl x))) := by
    unfold boolProb boolExpect
    change (∑ ω : X → Bool, ind (∀ t : ι, nonconstTest (T t) ω)) / (2 : ℝ) ^ Fintype.card X =
      (∑ ω : Y → Bool, ind (∀ t : ι, nonconstTest (T t) (fun x => ω (Sum.inl x)))) /
        (2 : ℝ) ^ Fintype.card Y
    -- Partition `Y → Bool` as `(X → Bool) × ((rem × Fin k) → Bool)`.
    let e : (Y → Bool) ≃ (X → Bool) × ((rem × Fin k) → Bool) := Equiv.sumArrowEquivProdArrow X (rem × Fin k) Bool
    have hsum : ∑ ω : Y → Bool, ind (∀ t : ι, nonconstTest (T t) (fun x => ω (Sum.inl x))) =
        (∑ ω₁ : X → Bool, ind (∀ t : ι, nonconstTest (T t) ω₁)) *
        (2 : ℝ) ^ (Fintype.card (rem × Fin k)) := by
      rw [← Equiv.sum_comp e.symm]
      simp only [Fintype.sum_prod_type]
      have hconst : ∀ ω₁ : X → Bool,
          ∑ _ω₂ : (rem × Fin k) → Bool,
            ind (∀ t : ι, nonconstTest (T t) (fun x => e.symm (ω₁, _ω₂) (Sum.inl x))) =
          ind (∀ t : ι, nonconstTest (T t) ω₁) *
            (2 : ℝ) ^ (Fintype.card (rem × Fin k)) := by
        intro ω₁
        have hproj (ω₂ : (rem × Fin k) → Bool) : (fun x => e.symm (ω₁, ω₂) (Sum.inl x)) = ω₁ :=
          funext (Equiv.sumArrowEquivProdArrow_symm_apply_inl ω₁ ω₂)
        simp only [hproj, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
      simp_rw [hconst, ← Finset.sum_mul]
    have hYcard : Fintype.card Y = Fintype.card X + Fintype.card (rem × Fin k) := Fintype.card_sum
    rw [hsum, hYcard, pow_add]
    have hpos : (2 : ℝ) ^ Fintype.card (rem × Fin k) ≠ 0 := by positivity
    field_simp [hpos]
  rw [hprob_lift]
  -- Step 2: For each `t ∈ rem`, construct a padded `k`-tuple of distinct bits `padX t : Fin k → Y`
  -- and signs `padSgn t : Fin k → Bool` whose first `|(T t)|` entries are the distinct signed bits
  -- of `T t` (in `Sum.inl`), and the remaining `k - |(T t)|` entries are private padding bits
  -- `Sum.inr (t, j)` with sign `false`!
  have hT_nodup : ∀ t : rem, ∀ x b₁ b₂, (x, b₁) ∈ T t.1 → (x, b₂) ∈ T t.1 → b₁ = b₂ := by
    intro t x b₁ b₂ h1 h2
    by_contra hne
    have hauto : isAutomaticTest (T t.1) := by
      cases b₁ <;> cases b₂
      · exact (hne rfl).elim
      · exact ⟨x, h2, h1⟩
      · exact ⟨x, h1, h2⟩
      · exact (hne rfl).elim
    exact (Finset.mem_filter.mp t.2).2 hauto
  have hex_pad : ∀ t : rem, ∃ (xs : Fin k → Y) (sgn : Fin k → Bool),
      Function.Injective xs ∧
      (∀ s ∈ T t.1, ∃ i : Fin k, xs i = Sum.inl s.1 ∧ sgn i = s.2) ∧
      (∀ i : Fin k, (∃ x : X, xs i = Sum.inl x ∧ (x, sgn i) ∈ T t.1) ∨
        (∃ j : Fin k, xs i = Sum.inr (t, j))) := by
    intro t
    let m := (T t.1).card
    have hm : m ≤ k := hcard t.1
    let eT : Fin m ≃ T t.1 := (Fintype.equivFinOfCardEq (Fintype.card_coe (T t.1))).symm
    let xs : Fin k → Y := fun i =>
      if hi : i.1 < m then Sum.inl (eT ⟨i.1, hi⟩).1.1
      else Sum.inr (t, i)
    let sgn : Fin k → Bool := fun i =>
      if hi : i.1 < m then (eT ⟨i.1, hi⟩).1.2
      else false
    refine ⟨xs, sgn, ?_, ?_, ?_⟩
    · intro i₁ i₂ h
      by_cases h1 : i₁.1 < m <;> by_cases h2 : i₂.1 < m
      · simp only [xs, h1, h2, dite_true] at h
        have hinl : (eT ⟨i₁.1, h1⟩).1.1 = (eT ⟨i₂.1, h2⟩).1.1 := Sum.inl.inj h
        have hbs : (eT ⟨i₁.1, h1⟩).1.2 = (eT ⟨i₂.1, h2⟩).1.2 :=
          hT_nodup t _ _ _ (eT ⟨i₁.1, h1⟩).2 (hinl ▸ (eT ⟨i₂.1, h2⟩).2)
        have hpair : (eT ⟨i₁.1, h1⟩).1 = (eT ⟨i₂.1, h2⟩).1 := Prod.ext hinl hbs
        have hfin : (⟨i₁.1, h1⟩ : Fin m) = ⟨i₂.1, h2⟩ := eT.injective (Subtype.ext hpair)
        exact Fin.ext (congrArg (fun i : Fin m => i.1) hfin)
      · simp [xs, h1, h2] at h
      · simp [xs, h1, h2] at h
      · simp only [xs, h1, h2, dite_false] at h
        exact (Prod.mk.inj (Sum.inr.inj h)).2
    · intro s hs
      let j := eT.symm ⟨s, hs⟩
      refine ⟨⟨j.1, by omega⟩, ?_, ?_⟩
      · change (if h : j.1 < m then Sum.inl (eT ⟨j.1, h⟩).1.1 else _) = _
        rw [dif_pos j.2]
        simp [j]
      · change (if h : j.1 < m then (eT ⟨j.1, h⟩).1.2 else false) = _
        rw [dif_pos j.2]
        simp [j]
    · intro i
      dsimp [xs, sgn]
      split_ifs with hi
      · left; exact ⟨(eT ⟨i.1, hi⟩).1.1, rfl, (eT ⟨i.1, hi⟩).2⟩
      · right; exact ⟨i, rfl⟩
  choose padX padSgn hpadInj hpadCov hpadMem using hex_pad
  -- Step 3: Enlarging the event: if every original test succeeds, every padded test succeeds!
  let g : rem → (Y → Bool) → ℝ := fun t ω =>
    if (∃ i : Fin k, ω (padX t i) = padSgn t i) ∧ (∃ i : Fin k, ω (padX t i) ≠ padSgn t i)
    then 1 else 0
  have hle_prod : ∀ ω : Y → Bool,
      ind (∀ t : ι, nonconstTest (T t) (fun x => ω (Sum.inl x))) ≤
      ∏ t : rem, g t ω := by
    intro ω
    unfold ind
    split_ifs with hall
    · have hone : ∀ t : rem, g t ω = 1 := by
        intro t; dsimp [g]; rw [if_pos]
        rcases hall t.1 with ⟨⟨s₁, hs₁, h1⟩, ⟨s₂, hs₂, h2⟩⟩
        obtain ⟨i₁, hi₁x, hi₁s⟩ := hpadCov t s₁ hs₁
        obtain ⟨i₂, hi₂x, hi₂s⟩ := hpadCov t s₂ hs₂
        exact ⟨⟨i₁, by rw [hi₁x, hi₁s]; exact h1⟩, ⟨i₂, by rw [hi₂x, hi₂s]; exact h2⟩⟩
      simp [hone]
    · exact Finset.prod_nonneg fun t _ => by dsimp [g]; split_ifs <;> norm_num
  -- Step 4: Sort all bits of `Y` in order of nondecreasing multiplicity `d y`!
  let S : rem → Finset Y := fun t => Finset.univ.image (padX t)
  let d : Y → ℕ := fun y => (Finset.univ.filter (fun t : rem => y ∈ S t)).card
  have hd_le_k : ∀ y : Y, d y ≤ k := by
    intro y
    cases y with
    | inl x =>
      have hsub : (Finset.univ.filter (fun t : rem => Sum.inl x ∈ S t)).card ≤
          (Finset.univ.filter (fun t : ι => ∃ b : Bool, (x, b) ∈ T t)).card := by
        refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
        intro t ht
        have hmem : Sum.inl x ∈ S t := (Finset.mem_filter.mp ht).2
        rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
        rcases hpadMem t i with ⟨x', hx', hTmem⟩ | ⟨j, hj⟩
        · rw [hx'] at hi; have := Sum.inl.inj hi; subst this
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨padSgn t i, hTmem⟩⟩
        · rw [hj] at hi; exact absurd hi (by simp)
      exact hsub.trans (hdeg x)
    | inr p =>
      rcases p with ⟨t₀, j₀⟩
      have hle1 : d (Sum.inr (t₀, j₀)) ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro t₁ ht₁ t₂ ht₂
        rcases Finset.mem_image.mp (Finset.mem_filter.mp ht₁).2 with ⟨i₁, _, hi₁⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp ht₂).2 with ⟨i₂, _, hi₂⟩
        rcases hpadMem t₁ i₁ with ⟨_, hx, _⟩ | ⟨_, hj₁⟩
        · rw [hx] at hi₁; exact absurd hi₁ (by simp)
        · rcases hpadMem t₂ i₂ with ⟨_, hx, _⟩ | ⟨_, hj₂⟩
          · rw [hx] at hi₂; exact absurd hi₂ (by simp)
          · rw [hj₁] at hi₁; rw [hj₂] at hi₂
            exact (Prod.mk.inj (Sum.inr.inj hi₁)).1.trans (Prod.mk.inj (Sum.inr.inj hi₂)).1.symm
      omega
  -- Construct a sorted list `allY` of all elements of `Y` with `allY.Nodup` and sorted by `d`.
  let sortedY : List Y := (Finset.univ : Finset Y).toList.mergeSort (fun y₁ y₂ => decide (d y₁ ≤ d y₂))
  have hsorted_perm : sortedY.Perm (Finset.univ : Finset Y).toList :=
    List.mergeSort_perm _ _
  have hsorted_nodup : sortedY.Nodup := hsorted_perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hsorted_mem : ∀ y : Y, y ∈ sortedY := fun y =>
    hsorted_perm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ y))
  have hsorted_pw : sortedY.Pairwise (fun y₁ y₂ => d y₁ ≤ d y₂) := by
    have hpw := List.pairwise_mergeSort (l := (Finset.univ : Finset Y).toList)
      (le := fun y₁ y₂ => decide (d y₁ ≤ d y₂))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (fun a b => by
        rcases le_total (d a) (d b) with h | h
        · simp [h]
        · simp [h])
    exact hpw.imp (fun h => of_decide_eq_true h)
  -- Step 5: Apply `iterBitAvg_prod_le_prod_iterBitNorm` with `sortedY`!
  have hnn_g : ∀ t ω, 0 ≤ g t ω := fun t ω => by dsimp [g]; split_ifs <;> norm_num
  have hdep_g : ∀ t y, y ∉ S t → ∀ ω b,
      g t (@Function.update Y (fun _ => Bool) (Classical.decEq Y) ω y b) = g t ω := by
    intro t y hy ω b
    dsimp [g]
    have hne : ∀ i : Fin k, padX t i ≠ y := fun i heq => hy (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq⟩)
    have hs (i : Fin k) : @Function.update Y (fun _ => Bool) (Classical.decEq Y) ω y b (padX t i) =
        ω (padX t i) := @Function.update_of_ne Y (fun _ => Bool) (Classical.decEq Y) _ _ (hne i) _ _
    simp only [hs]
  have hprob_le : boolProb Y (fun ω => ∀ t : ι, nonconstTest (T t) (fun x => ω (Sum.inl x))) ≤
      boolExpect Y (fun ω => ∏ t : rem, iterBitNorm d sortedY (g t) ω) := by
    unfold boolProb
    rw [← boolExpect_iterBitAvg sortedY]
    unfold boolExpect
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum; intro ω _
    exact (iterBitAvg_mono sortedY hle_prod ω).trans
      (iterBitAvg_prod_le_prod_iterBitNorm S sortedY g hnn_g hdep_g ω)
  -- Step 6: For each `t : rem`, `iterBitNorm d sortedY (g t) ω` equals `iterBitNorm d (sortedY.filter (· ∈ S t)) (g t) ω`,
  -- which equals `exp(-heteroU k hk a_t) ≤ p_k^{(1/k) ∑_{i : Fin k} 1 / d (padX t i)}`!
  have hfilter_norm : ∀ (t : rem) (l : List Y) (f : (Y → Bool) → ℝ),
      (∀ ω, 0 ≤ f ω) →
      (∀ y, y ∉ S t → ∀ ω b, f (@Function.update Y (fun _ => Bool) (Classical.decEq Y) ω y b) = f ω) →
      iterBitNorm d l f = iterBitNorm d (l.filter (fun y => decide (y ∈ S t))) f := by
    intro t l
    induction l with
    | nil => intros; rfl
    | cons y ys ih =>
      intro f hfnn hfdep
      by_cases hy : y ∈ S t
      · simp only [List.filter_cons, decide_eq_true_eq, hy, ite_true, iterBitNorm]
        apply ih
        · exact bitLpNorm_nonneg y (d y) hfnn
        · intro z hz ω b
          by_cases hzy : z = y
          · subst hzy; exact absurd hy hz
          · exact bitLpNorm_preserves_indep hzy (d y) (hfdep z hz) ω b
      · simp only [List.filter_cons, decide_eq_true_eq, hy, ite_false, iterBitNorm]
        rw [bitLpNorm_indep (d y) hfnn (hfdep y hy)]
        exact ih f hfnn hfdep
  have hsingle_bound : ∀ (t : rem) (ω : Y → Bool),
      iterBitNorm d sortedY (g t) ω ≤
        (pkParam k) ^ ((1 / (k : ℝ)) * ∑ i : Fin k, (1 : ℝ) / (d (padX t i) : ℝ)) := by
    intro t ω
    rw [hfilter_norm t sortedY (g t) (hnn_g t) (hdep_g t)]
    set lt := sortedY.filter (fun y => decide (y ∈ S t))
    have hlt_nodup : lt.Nodup := hsorted_nodup.filter _
    have hlt_mem : ∀ y, y ∈ lt ↔ y ∈ S t := fun y => by
      simp [lt, hsorted_mem y]
    have hlt_len : lt.length = k := by
      have h1 : lt.toFinset = S t := by ext y; simp [hlt_mem]
      rw [← List.toFinset_card_of_nodup hlt_nodup, h1, Finset.card_image_of_injective _ (hpadInj t),
        Finset.card_univ, Fintype.card_fin]
    have hlt_pw : lt.Pairwise (fun y₁ y₂ => d y₁ ≤ d y₂) := hsorted_pw.filter _
    -- Build the reordered tuple `xs' : Fin k → Y` from `lt`!
    let xs' : Fin k → Y := fun i => lt.get (i.cast hlt_len.symm)
    have hxs'_list : List.ofFn xs' = lt := by
      apply List.ext_getElem
      · simp [hlt_len]
      · intro n h1 h2; simp [xs']
    have hxs'_inj : Function.Injective xs' := by
      intro i₁ i₂ heq
      have h1 := (List.nodup_iff_injective_get.mp hlt_nodup) heq
      exact Fin.ext (congrArg (fun j : Fin lt.length => j.1) h1)
    have hxs'_mem : ∀ i : Fin k, xs' i ∈ S t := fun i => (hlt_mem _).mp (List.get_mem lt _)
    -- Map each `i : Fin k` to the unique `σ i : Fin k` with `padX t (σ i) = xs' i`.
    have hex_σ : ∀ i : Fin k, ∃ j : Fin k, padX t j = xs' i := fun i => by
      rcases Finset.mem_image.mp (hxs'_mem i) with ⟨j, _, hj⟩; exact ⟨j, hj⟩
    choose σ hσ using hex_σ
    have hσ_inj : Function.Injective σ := fun i₁ i₂ heq =>
      hxs'_inj (by rw [← hσ i₁, ← hσ i₂, heq])
    have hσ_bij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσ_inj
    let eσ : Fin k ≃ Fin k := Equiv.ofBijective σ hσ_bij
    -- `g t` equals the nonconstancy test on `(xs', padSgn t ∘ σ)`!
    have hg_eq : g t = fun ω' =>
        if (∃ i : Fin k, ω' (xs' i) = padSgn t (σ i)) ∧ (∃ i : Fin k, ω' (xs' i) ≠ padSgn t (σ i))
        then 1 else 0 := by
      funext ω'; dsimp [g]; congr 1; apply propext
      constructor
      · rintro ⟨⟨j₁, h1⟩, ⟨j₂, h2⟩⟩
        refine ⟨⟨eσ.symm j₁, ?_⟩, ⟨eσ.symm j₂, ?_⟩⟩
        · rw [← hσ]
          change ω' (padX t (eσ (eσ.symm j₁))) = padSgn t (eσ (eσ.symm j₁))
          rwa [Equiv.apply_symm_apply]
        · rw [← hσ]
          change ω' (padX t (eσ (eσ.symm j₂))) ≠ padSgn t (eσ (eσ.symm j₂))
          rwa [Equiv.apply_symm_apply]
      · rintro ⟨⟨i₁, h1⟩, ⟨i₂, h2⟩⟩
        exact ⟨⟨σ i₁, by rwa [hσ i₁]⟩, ⟨σ i₂, by rwa [hσ i₂]⟩⟩
    have hd_pos' : ∀ i : Fin k, 1 ≤ d (xs' i) := fun i =>
      Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxs'_mem i⟩⟩
    rw [← hxs'_list, hg_eq, single_test_iterBitNorm d k hk xs' hxs'_inj (fun i => padSgn t (σ i)) hd_pos' ω]
    -- Apply `heteroU_ge_linear` to `a' i := 1 / d (xs' i)`!
    let a' : Fin k → ℝ := fun i => 1 / (d (xs' i) : ℝ)
    have ha'_le1 : ∀ i, a' i ≤ 1 := fun i =>
      div_le_one_of_le₀ (by exact_mod_cast hd_pos' i) (Nat.cast_nonneg _)
    have ha'_ge : ∀ i, 1 / (k : ℝ) ≤ a' i := fun i =>
      one_div_le_one_div_of_le (by exact_mod_cast hd_pos' i) (by exact_mod_cast hd_le_k (xs' i))
    have ha'_anti : Antitone a' := by
      intro i₁ i₂ hle
      by_cases heq : i₁ = i₂
      · subst heq; exact le_rfl
      · have hlt : i₁.1 < i₂.1 := lt_of_le_of_ne hle (Fin.val_ne_of_ne heq)
        have hd_le : d (xs' i₁) ≤ d (xs' i₂) :=
          List.pairwise_iff_get.mp hlt_pw (i₁.cast hlt_len.symm) (i₂.cast hlt_len.symm) hlt
        exact one_div_le_one_div_of_le (by exact_mod_cast hd_pos' i₁) (by exact_mod_cast hd_le)
    have hu_ge := heteroU_ge_linear hk a' ha'_le1 ha'_ge ha'_anti
    have hsum_eq : ∑ i : Fin k, a' i = ∑ i : Fin k, (1 : ℝ) / (d (padX t i) : ℝ) := by
      calc
        _ = ∑ i : Fin k, (1 : ℝ) / (d (padX t (eσ i)) : ℝ) := by
          apply Finset.sum_congr rfl
          intro i _
          change (1 : ℝ) / (d (xs' i) : ℝ) = (1 : ℝ) / (d (padX t (σ i)) : ℝ)
          rw [hσ]
        _ = _ := Equiv.sum_comp eσ (fun j => (1 : ℝ) / (d (padX t j) : ℝ))
    rw [hsum_eq] at hu_ge
    rw [Real.rpow_def_of_pos (pkParam_pos hk)]
    apply Real.exp_le_exp.mpr
    calc
      -heteroU k hk a' ≤ -(lambdaK k / (k : ℝ) * ∑ i : Fin k, (1 : ℝ) / (d (padX t i) : ℝ)) :=
        neg_le_neg hu_ge
      _ = _ := by unfold lambdaK; ring
  -- Step 7: Multiply over `t : rem`, sum the exponents, and drop private padding bits!
  have hprod_bound : ∀ ω : Y → Bool,
      ∏ t : rem, iterBitNorm d sortedY (g t) ω ≤
      (pkParam k) ^ ((usedBits.card : ℝ) / (k : ℝ)) := by
    intro ω
    calc ∏ t : rem, iterBitNorm d sortedY (g t) ω
        ≤ ∏ t : rem, (pkParam k) ^ ((1 / (k : ℝ)) * ∑ i : Fin k, (1 : ℝ) / (d (padX t i) : ℝ)) :=
          Finset.prod_le_prod₀ (fun t _ => iterBitNorm_nonneg d sortedY (hnn_g t) ω)
            (fun t _ => hsingle_bound t ω)
      _ = (pkParam k) ^ (∑ t : rem, (1 / (k : ℝ)) * ∑ i : Fin k, (1 : ℝ) / (d (padX t i) : ℝ)) := by
          rw [Real.rpow_sum_of_pos (pkParam_pos hk)]
      _ ≤ (pkParam k) ^ ((usedBits.card : ℝ) / (k : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_ge (pkParam_pos hk) (pkParam_lt_one hk).le
          rw [← Finset.mul_sum, one_div_mul_eq_div]
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
          -- Double count: `∑ t : rem, ∑ i : Fin k, 1 / d (padX t i) = ∑ y ∈ activeY, 1 ≥ usedBits.card`!
          have hinner : ∀ t : rem, ∑ i : Fin k, (1 : ℝ) / (d (padX t i) : ℝ) =
              ∑ y ∈ S t, (1 : ℝ) / (d y : ℝ) := fun t =>
            (Finset.sum_image (f := fun y => (1 : ℝ) / (d y : ℝ)) (fun _ _ _ _ h => hpadInj t h)).symm
          simp_rw [hinner]
          have hswap : ∑ t : rem, ∑ y ∈ S t, (1 : ℝ) / (d y : ℝ) =
              ∑ y : Y, ((Finset.univ.filter (fun t : rem => y ∈ S t)).card : ℝ) * ((1 : ℝ) / (d y : ℝ)) := by
            have h1 : ∀ t : rem, ∑ y ∈ S t, (1 : ℝ) / (d y : ℝ) =
                ∑ y : Y, if y ∈ S t then (1 : ℝ) / (d y : ℝ) else 0 := fun t => by
              rw [← Finset.sum_filter]
              congr 1; ext y; simp
            simp_rw [h1]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro y _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rw [hswap]
          have hused_le : (usedBits.card : ℝ) =
              ∑ x ∈ usedBits, ((d (Sum.inl x) : ℝ) * ((1 : ℝ) / (d (Sum.inl x) : ℝ))) := by
            have h1 : ∀ x ∈ usedBits, (d (Sum.inl x) : ℝ) * ((1 : ℝ) / (d (Sum.inl x) : ℝ)) = 1 := by
              intro x hx
              rcases (Finset.mem_filter.mp hx).2 with ⟨t, htrem, b, hb⟩
              obtain ⟨i, hix, _⟩ := hpadCov ⟨t, htrem⟩ (x, b) hb
              have hmem : Sum.inl x ∈ S ⟨t, htrem⟩ := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hix⟩
              have hdpos : 0 < d (Sum.inl x) :=
                Finset.card_pos.mpr ⟨⟨t, htrem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
              exact mul_one_div_cancel (by exact_mod_cast hdpos.ne')
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hused_le]
          have hinj_sum : ∑ x ∈ usedBits, (d (Sum.inl x) : ℝ) * ((1 : ℝ) / (d (Sum.inl x) : ℝ)) =
              ∑ y ∈ usedBits.image Sum.inl, (d y : ℝ) * ((1 : ℝ) / (d y : ℝ)) :=
            (Finset.sum_image (f := fun y : Y => (d y : ℝ) * ((1 : ℝ) / (d y : ℝ)))
              (fun _ _ _ _ h => Sum.inl.inj h)).symm
          rw [hinj_sum]
          exact Finset.sum_le_univ_sum_of_nonneg (fun y => by positivity)
  have hconst_expect : boolExpect Y (fun _ => (pkParam k) ^ ((usedBits.card : ℝ) / (k : ℝ))) =
      (pkParam k) ^ ((usedBits.card : ℝ) / (k : ℝ)) := by
    unfold boolExpect
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]
  calc boolProb Y (fun ω => ∀ t : ι, nonconstTest (T t) (fun x => ω (Sum.inl x)))
      ≤ boolExpect Y (fun ω => ∏ t : rem, iterBitNorm d sortedY (g t) ω) := hprob_le
    _ ≤ boolExpect Y (fun _ => (pkParam k) ^ ((usedBits.card : ℝ) / (k : ℝ))) := by
        unfold boolExpect
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact Finset.sum_le_sum (fun ω _ => hprod_bound ω)
    _ = (pkParam k) ^ ((usedBits.card : ℝ) / (k : ℝ)) := hconst_expect

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
