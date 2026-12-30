import InfoTheory.PaperProofs.DmcReliabilityLimitDistanceSupport.PairEnergyThm

/-!
# Proposition 1: the exact triple-overlap constant of `BSC(p)`

For `0 < p < 1/2`, with `b(p) = -log₂(2√(p(1-p)))` and
`φ_p(u) = -log₂(p^u (1-p)^{1-u} + p^{1-u} (1-p)^u)`, the largest constant `a` with
`∑ min(P₁,P₂,P₃) ≤ (w₁₂ w₁₃ w₂₃)^a` for all `n ≥ 1` and all binary triples is
`a(BSC(p)) = φ_p(1/3) / (2 b(p))`, and `1/3 < a(BSC(p)) < 4/9`.

Proof outline (all elementary):
* validity: the tilt `u = (1/3,1/3,1/3)` gives `∑ min ≤ Z^ℓ` with
  `Z = p^{1/3}(1-p)^{2/3} + p^{2/3}(1-p)^{1/3}` and `ℓ` the number of non-constant
  coordinates, while AM-GM gives `w_{ij} ≥ ρ^{d_{ij}}`, `ρ = 2√(p(1-p))`, and
  `d₁₂ + d₁₃ + d₂₃ = 2ℓ`;
* bounds: with `α = p^{1/3}`, `β = (1-p)^{1/3}` the two inequalities are the polynomial
  identities `4(α³+β³) - (α+β)³ = 3(α+β)(α-β)²` and
  `Z⁹ - 256 α¹²β¹²(α³+β³) = α⁹β⁹(α+β)(α-β)⁴((α+β)⁴ + 8αβ(α+β)² + 48α²β²)`;
* sharpness: for the triple `1^m0^m0^m, 0^m1^m0^m, 0^m0^m1^m`, restricting the output sum
  to equal block weights and applying the power-mean inequality over the `m+1` weights gives
  `∑ min ≥ Z^{3m}/(m+1)²`, while `w_{ij} ≤ ρ^{2m}`.
-/

open scoped BigOperators
open Filter Topology Set

namespace InfoTheory.PaperProofs.DmcReliabilityLimitDistance

open InfoTheory

/-- `b(p) = -log₂(2√(p(1-p)))`. -/
noncomputable def bBSC (p : ℝ) : ℝ := -Real.logb 2 (2 * Real.sqrt (p * (1 - p)))

/-- `φ_p(u) = -log₂(p^u (1-p)^{1-u} + p^{1-u} (1-p)^u)`. -/
noncomputable def phiBSC (p u : ℝ) : ℝ :=
  -Real.logb 2 (p ^ u * (1 - p) ^ (1 - u) + p ^ (1 - u) * (1 - p) ^ u)

/-- `a(BSC(p)) = φ_p(1/3) / (2 b(p))`. -/
noncomputable def aBSC (p : ℝ) : ℝ := phiBSC p (1 / 3) / (2 * bBSC p)

/-- The binary symmetric channel `BSC(p)` (Core `bsc`). -/
noncomputable abbrev bscW (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1 / 2) : DMC Bool Bool :=
  bsc p hp0.le (by linarith)

lemma cube_rpow {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

section Fixed

variable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
include hp0 hp1

lemma bscW_pos : (bscW p hp0 hp1).IsPositive := by
  intro x y; show 0 < (if x = y then 1 - p else p); split_ifs <;> linarith

lemma bscW_tt : (bscW p hp0 hp1).trans true true = 1 - p := by simp [bsc]
lemma bscW_tf : (bscW p hp0 hp1).trans true false = p := by simp [bsc]
lemma bscW_ft : (bscW p hp0 hp1).trans false true = p := by simp [bsc]
lemma bscW_ff : (bscW p hp0 hp1).trans false false = 1 - p := by simp [bsc]

lemma alpha_pos : 0 < p ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hp0 _
lemma beta_pos : 0 < (1 - p) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
lemma alpha_lt_beta : p ^ (1 / 3 : ℝ) < (1 - p) ^ (1 / 3 : ℝ) :=
  Real.rpow_lt_rpow hp0.le (by linarith) (by norm_num)

/-- `p^{1/3}(1-p)^{2/3} + p^{2/3}(1-p)^{1/3} = αβ² + α²β`. -/
lemma Z_eq : p ^ (1 / 3 : ℝ) * (1 - p) ^ (1 - 1 / 3 : ℝ) + p ^ (1 - 1 / 3 : ℝ) * (1 - p) ^ (1 / 3 : ℝ)
    = p ^ (1 / 3 : ℝ) * ((1 - p) ^ (1 / 3 : ℝ)) ^ 2 + (p ^ (1 / 3 : ℝ)) ^ 2 * (1 - p) ^ (1 / 3 : ℝ) := by
  have h23 : (1 - 1 / 3 : ℝ) = (1 / 3) * 2 := by norm_num
  rw [h23, Real.rpow_mul hp0.le, Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 - p), Real.rpow_two,
    Real.rpow_two]

lemma rho_sq : (2 * Real.sqrt (p * (1 - p))) ^ 2 =
    4 * (p ^ (1 / 3 : ℝ)) ^ 3 * ((1 - p) ^ (1 / 3 : ℝ)) ^ 3 := by
  rw [mul_pow, Real.sq_sqrt (by nlinarith), cube_rpow hp0.le, cube_rpow (by linarith)]; ring

lemma rho_pos : 0 < 2 * Real.sqrt (p * (1 - p)) := by
  have : 0 < p * (1 - p) := by nlinarith
  exact mul_pos two_pos (Real.sqrt_pos.mpr this)

lemma rho_lt_one : 2 * Real.sqrt (p * (1 - p)) < 1 := by
  have h := rho_sq hp0 hp1
  rw [cube_rpow hp0.le, cube_rpow (by linarith)] at h
  have h0 := rho_pos hp0 hp1
  nlinarith

/-- `a(BSC(p)) = ln Z / (2 ln ρ)`. -/
lemma aBSC_eq : aBSC p = Real.log (p ^ (1 / 3 : ℝ) * ((1 - p) ^ (1 / 3 : ℝ)) ^ 2 +
      (p ^ (1 / 3 : ℝ)) ^ 2 * (1 - p) ^ (1 / 3 : ℝ)) /
    (2 * Real.log (2 * Real.sqrt (p * (1 - p)))) := by
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlr : Real.log (2 * Real.sqrt (p * (1 - p))) ≠ 0 :=
    (Real.log_neg (rho_pos hp0 hp1) (rho_lt_one hp0 hp1)).ne
  unfold aBSC phiBSC bBSC
  rw [Z_eq hp0 hp1]
  simp only [Real.logb]
  field_simp

/-- `1/3 < a(BSC(p)) < 4/9`. -/
theorem aBSC_bounds : 1 / 3 < aBSC p ∧ aBSC p < 4 / 9 := by
  set α := p ^ (1 / 3 : ℝ) with hα
  set β := (1 - p) ^ (1 / 3 : ℝ) with hβ
  have hα0 : 0 < α := alpha_pos hp0 hp1
  have hβ0 : 0 < β := beta_pos hp0 hp1
  have hαβ : α < β := alpha_lt_beta hp0 hp1
  have hα3 : α ^ 3 = p := cube_rpow hp0.le
  have hβ3 : β ^ 3 = 1 - p := cube_rpow (by linarith)
  have hsum : α ^ 3 + β ^ 3 = 1 := by rw [hα3, hβ3]; ring
  set ρ := 2 * Real.sqrt (p * (1 - p)) with hρ
  have hρ0 : 0 < ρ := rho_pos hp0 hp1
  have hρ1 : ρ < 1 := rho_lt_one hp0 hp1
  have hρ2 : ρ ^ 2 = 4 * α ^ 3 * β ^ 3 := rho_sq hp0 hp1
  set Z := α * β ^ 2 + α ^ 2 * β with hZ
  have hZ0 : 0 < Z := add_pos (mul_pos hα0 (pow_pos hβ0 2)) (mul_pos (pow_pos hα0 2) hβ0)
  have hL : 2 * Real.log ρ < 0 := by linarith [Real.log_neg hρ0 hρ1]
  rw [aBSC_eq hp0 hp1, ← hα, ← hβ, ← hZ, ← hρ]
  have hsq : 0 < (α - β) ^ 2 := by
    have h : 0 < β - α := by linarith
    nlinarith [mul_pos h h]
  have hab : 0 < α * β := mul_pos hα0 hβ0
  have hapb : 0 < α + β := add_pos hα0 hβ0
  constructor
  · -- `Z³ < ρ²`
    have key : 4 * α ^ 3 * β ^ 3 * (α ^ 3 + β ^ 3) - Z ^ 3 =
        3 * (α * β) ^ 3 * (α + β) * (α - β) ^ 2 := by rw [hZ]; ring
    have hlt : Z ^ 3 < ρ ^ 2 := by
      rw [hρ2]
      rw [hsum, mul_one] at key
      have : 0 < 3 * (α * β) ^ 3 * (α + β) * (α - β) ^ 2 :=
        mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hab 3)) hapb) hsq
      linarith
    have hlog := Real.log_lt_log (pow_pos hZ0 3) hlt
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [lt_div_iff_of_neg hL]
    push_cast at hlog
    linarith
  · -- `ρ⁸ < Z⁹`
    have key : Z ^ 9 - 256 * α ^ 12 * β ^ 12 * (α ^ 3 + β ^ 3) =
        α ^ 9 * β ^ 9 * (α + β) * ((α - β) ^ 2) ^ 2 *
          ((α + β) ^ 4 + 8 * (α * β) * (α + β) ^ 2 + 48 * (α * β) ^ 2) := by rw [hZ]; ring
    have hlt : ρ ^ 8 < Z ^ 9 := by
      have h8 : ρ ^ 8 = 256 * α ^ 12 * β ^ 12 * (α ^ 3 + β ^ 3) := by
        rw [hsum, show ρ ^ 8 = (ρ ^ 2) ^ 4 by ring, hρ2]; ring
      rw [h8]
      have hlast : 0 < (α + β) ^ 4 + 8 * (α * β) * (α + β) ^ 2 + 48 * (α * β) ^ 2 :=
        add_pos (add_pos (pow_pos hapb 4) (mul_pos (mul_pos (by norm_num) hab) (pow_pos hapb 2)))
          (mul_pos (by norm_num) (pow_pos hab 2))
      have : 0 < α ^ 9 * β ^ 9 * (α + β) * ((α - β) ^ 2) ^ 2 *
          ((α + β) ^ 4 + 8 * (α * β) * (α + β) ^ 2 + 48 * (α * β) ^ 2) :=
        mul_pos (mul_pos (mul_pos (mul_pos (pow_pos hα0 9) (pow_pos hβ0 9)) hapb)
          (pow_pos hsq 2)) hlast
      linarith
    have hlog := Real.log_lt_log (pow_pos hρ0 8) hlt
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [div_lt_iff_of_neg hL]
    push_cast at hlog
    linarith

/-! ### Validity -/

lemma Phi_bsc (a b c : Bool) :
    Phi (bscW p hp0 hp1) (a, b, c) (fun _ => (1 / 3 : ℝ)) =
      if a = b ∧ b = c then 1 else
        p ^ (1 / 3 : ℝ) * ((1 - p) ^ (1 / 3 : ℝ)) ^ 2 + (p ^ (1 / 3 : ℝ)) ^ 2 * (1 - p) ^ (1 / 3 : ℝ) := by
  have hα3 : (p ^ (1 / 3 : ℝ)) ^ 3 = p := cube_rpow hp0.le
  have hβ3 : ((1 - p) ^ (1 / 3 : ℝ)) ^ 3 = 1 - p := cube_rpow (by linarith)
  unfold Phi
  rw [Fintype.sum_bool]
  cases a <;> cases b <;> cases c <;>
    simp only [bscW_tt hp0 hp1, bscW_tf hp0 hp1, bscW_ft hp0 hp1, bscW_ff hp0 hp1,
      Bool.true_eq_false, Bool.false_eq_true, eq_self_iff_true, and_true, true_and, and_false,
      false_and, if_true, if_false, and_self] <;>
    first
    | ring1
    | linear_combination hα3 + hβ3

/-- AM-GM for the Chernoff function of two distinct binary rows. -/
lemma Zs_bsc_ge (a b : Bool) (hab : a ≠ b) (s : ℝ) :
    2 * Real.sqrt (p * (1 - p)) ≤ Zs (bscW p hp0 hp1) a b s := by
  have key : ∀ A B : ℝ, 0 < A → 0 < B →
      2 * Real.sqrt (A * B) ≤ A ^ s * B ^ (1 - s) + B ^ s * A ^ (1 - s) := by
    intro A B hA hB
    set X := A ^ s * B ^ (1 - s)
    set Y := B ^ s * A ^ (1 - s)
    have hX : 0 ≤ X := mul_nonneg (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hB.le _)
    have hY : 0 ≤ Y := mul_nonneg (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hA.le _)
    have hXY : X * Y = A * B := by
      have e1 : A ^ s * A ^ (1 - s) = A := by
        rw [← Real.rpow_add hA]; simp
      have e2 : B ^ (1 - s) * B ^ s = B := by
        rw [← Real.rpow_add hB]; simp
      calc X * Y = (A ^ s * A ^ (1 - s)) * (B ^ (1 - s) * B ^ s) := by ring
        _ = A * B := by rw [e1, e2]
    rw [← hXY, Real.sqrt_mul hX]
    have h1 := Real.sq_sqrt hX
    have h2 := Real.sq_sqrt hY
    nlinarith [sq_nonneg (Real.sqrt X - Real.sqrt Y)]
  unfold Zs
  rw [Fintype.sum_bool]
  cases a <;> cases b
  · exact absurd rfl hab
  · simp only [bscW_tt hp0 hp1, bscW_tf hp0 hp1, bscW_ft hp0 hp1, bscW_ff hp0 hp1]
    have := key p (1 - p) hp0 (by linarith)
    linarith
  · simp only [bscW_tt hp0 hp1, bscW_tf hp0 hp1, bscW_ft hp0 hp1, bscW_ff hp0 hp1]
    have := key (1 - p) p (by linarith) hp0
    rw [mul_comm (1 - p) p] at this
    linarith
  · exact absurd rfl hab

/-- `w(u, v) ≥ ρ^{d_H(u,v)}`. -/
lemma chernoffCoeff_bsc_ge {n : ℕ} (u v : Fin n → Bool) :
    (2 * Real.sqrt (p * (1 - p))) ^ (Finset.univ.filter (fun h => ¬ (u h = v h))).card ≤
      chernoffCoeff (bscW p hp0 hp1) u v := by
  have hW := bscW_pos hp0 hp1
  have hρ0 := rho_pos hp0 hp1
  unfold chernoffCoeff
  refine le_csInf ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩ ?_
  rintro _ ⟨s, -, rfl⟩
  rw [chernoffFun_eq_prod]
  have hprod : (2 * Real.sqrt (p * (1 - p))) ^ (Finset.univ.filter (fun h => ¬ (u h = v h))).card
      = ∏ h, (if u h = v h then 1 else 2 * Real.sqrt (p * (1 - p))) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  rw [hprod]
  refine Finset.prod_le_prod₀ (fun h _ => by split_ifs; exacts [zero_le_one, hρ0.le]) fun h _ => ?_
  split_ifs with hh
  · rw [hh, Zs_self _ hW]
  · exact Zs_bsc_ge hp0 hp1 _ _ hh s

omit hp0 hp1 in
lemma count_identity {n : ℕ} (x₁ x₂ x₃ : Fin n → Bool) :
    (Finset.univ.filter (fun h => ¬ (x₁ h = x₂ h))).card +
      (Finset.univ.filter (fun h => ¬ (x₁ h = x₃ h))).card +
      (Finset.univ.filter (fun h => ¬ (x₂ h = x₃ h))).card =
    2 * (Finset.univ.filter (fun h => ¬ (x₁ h = x₂ h ∧ x₂ h = x₃ h))).card := by
  have key : ∀ a b c : Bool, ((if ¬ a = b then 1 else 0) + (if ¬ a = c then 1 else 0) +
      (if ¬ b = c then 1 else 0) : ℕ) = 2 * (if ¬ (a = b ∧ b = c) then 1 else 0) := by decide
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => key _ _ _

/-- **Proposition 1, validity**: the triple-gain inequality holds with `a = a(BSC(p))`. -/
theorem bsc_valid {n : ℕ} (x₁ x₂ x₃ : Fin n → Bool) :
    overlap3 (bscW p hp0 hp1) x₁ x₂ x₃ ≤
      (chernoffCoeff (bscW p hp0 hp1) x₁ x₂ * chernoffCoeff (bscW p hp0 hp1) x₁ x₃ *
        chernoffCoeff (bscW p hp0 hp1) x₂ x₃) ^ aBSC p := by
  have hW := bscW_pos hp0 hp1
  set ρ := 2 * Real.sqrt (p * (1 - p)) with hρ
  have hρ0 : 0 < ρ := rho_pos hp0 hp1
  have hρ1 : ρ < 1 := rho_lt_one hp0 hp1
  set Z := p ^ (1 / 3 : ℝ) * ((1 - p) ^ (1 / 3 : ℝ)) ^ 2 + (p ^ (1 / 3 : ℝ)) ^ 2 * (1 - p) ^ (1 / 3 : ℝ)
    with hZ
  have hZ0 : 0 < Z := add_pos (mul_pos (alpha_pos hp0 hp1) (pow_pos (beta_pos hp0 hp1) 2))
    (mul_pos (pow_pos (alpha_pos hp0 hp1) 2) (beta_pos hp0 hp1))
  have ha := aBSC_bounds hp0 hp1
  set ℓ := (Finset.univ.filter (fun h => ¬ (x₁ h = x₂ h ∧ x₂ h = x₃ h))).card
  -- step 1: tilt `(1/3,1/3,1/3)`
  have hu : (fun _ : Fin 3 => (1 / 3 : ℝ)) ∈ stdSimplex ℝ (Fin 3) :=
    ⟨fun _ => by norm_num, by rw [Fin.sum_univ_three]; norm_num⟩
  have h1 := overlap3_le_prod (bscW p hp0 hp1) hW x₁ x₂ x₃ hu
  have hprod : ∏ h, Phi (bscW p hp0 hp1) (tripleAt x₁ x₂ x₃ h) (fun _ => (1 / 3 : ℝ)) = Z ^ ℓ := by
    simp only [tripleAt, Phi_bsc hp0 hp1]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  rw [hprod] at h1
  -- step 2: `Z^ℓ = (ρ^{2ℓ})^a`
  have hZpow : ((ρ ^ (2 * ℓ) : ℝ)) ^ aBSC p = Z ^ ℓ := by
    have hlr : Real.log ρ ≠ 0 := (Real.log_neg hρ0 hρ1).ne
    rw [aBSC_eq hp0 hp1, ← hZ, ← hρ, ← Real.rpow_natCast, ← Real.rpow_mul hρ0.le, Real.rpow_def_of_pos hρ0]
    have e : Real.log ρ * (((2 * ℓ : ℕ) : ℝ) * (Real.log Z / (2 * Real.log ρ))) =
        (ℓ : ℝ) * Real.log Z := by
      push_cast; field_simp
    rw [e, Real.exp_nat_mul, Real.exp_log hZ0]
  -- step 3: `ρ^{2ℓ} ≤ w₁₂ w₁₃ w₂₃`
  have hw : (ρ ^ (2 * ℓ) : ℝ) ≤ chernoffCoeff (bscW p hp0 hp1) x₁ x₂ *
      chernoffCoeff (bscW p hp0 hp1) x₁ x₃ * chernoffCoeff (bscW p hp0 hp1) x₂ x₃ := by
    rw [← count_identity, pow_add, pow_add]
    have g12 := chernoffCoeff_bsc_ge hp0 hp1 x₁ x₂
    have g13 := chernoffCoeff_bsc_ge hp0 hp1 x₁ x₃
    have g23 := chernoffCoeff_bsc_ge hp0 hp1 x₂ x₃
    have p12 : 0 ≤ ρ ^ (Finset.univ.filter (fun h => ¬ (x₁ h = x₂ h))).card := pow_nonneg hρ0.le _
    have p13 : 0 ≤ ρ ^ (Finset.univ.filter (fun h => ¬ (x₁ h = x₃ h))).card := pow_nonneg hρ0.le _
    have p23 : 0 ≤ ρ ^ (Finset.univ.filter (fun h => ¬ (x₂ h = x₃ h))).card := pow_nonneg hρ0.le _
    exact mul_le_mul (mul_le_mul g12 g13 p13 (p12.trans g12)) g23 p23
      (mul_nonneg (p12.trans g12) (p13.trans g13))
  calc overlap3 (bscW p hp0 hp1) x₁ x₂ x₃ ≤ Z ^ ℓ := h1
    _ = ((ρ ^ (2 * ℓ) : ℝ)) ^ aBSC p := hZpow.symm
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hρ0.le _) hw (by linarith)

/-! ### Sharpness -/

omit hp0 hp1 in
/-- Block coordinates: `Fin 3 × Fin m ≃ Fin (3m)`. -/
def blockEquiv (m : ℕ) : Fin 3 × Fin m ≃ Fin (3 * m) := finProdFinEquiv

omit hp0 hp1 in
/-- The block triple `x_i = 1` exactly on block `i`. -/
def blockWord (m : ℕ) (i : Fin 3) : Fin (3 * m) → Bool :=
  fun h => decide (((blockEquiv m).symm h).1 = i)

omit hp0 hp1 in
/-- Output words of length `3m` as triples of length-`m` blocks. -/
def blockOut (m : ℕ) : (Fin 3 → Fin m → Bool) ≃ (Fin (3 * m) → Bool) :=
  (Equiv.curry (Fin 3) (Fin m) Bool).symm.trans ((blockEquiv m).arrowCongr (Equiv.refl Bool))

omit hp0 hp1 in
lemma blockOut_apply (m : ℕ) (Y : Fin 3 → Fin m → Bool) (h : Fin (3 * m)) :
    blockOut m Y h = Y ((blockEquiv m).symm h).1 ((blockEquiv m).symm h).2 := rfl

omit hp0 hp1 in
/-- Products over `Fin (3m)` split into blocks. -/
lemma prod_block {m : ℕ} (F : Fin (3 * m) → ℝ) :
    ∏ h, F h = ∏ j : Fin 3, ∏ l : Fin m, F (blockEquiv m (j, l)) := by
  rw [← Equiv.prod_comp (blockEquiv m), Fintype.prod_prod_type]

omit hp0 hp1 in
/-- Block weight. -/
def wt {m : ℕ} (z : Fin m → Bool) : ℕ := (Finset.univ.filter (fun l => z l = true)).card

omit hp0 hp1 in
lemma wt_le {m : ℕ} (z : Fin m → Bool) : wt z ≤ m := by
  unfold wt
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])

omit hp0 hp1 in
lemma prod_bool_ite {m : ℕ} (z : Fin m → Bool) (A B : ℝ) :
    ∏ l, (if z l = true then A else B) = A ^ wt z * B ^ (m - wt z) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun l => z l = true)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have h' : (Finset.univ.filter (fun l => ¬ z l = true)).card = m - wt z := by
    unfold wt; omega
  rw [h']; rfl

lemma law_block {m : ℕ} (i : Fin 3) (Y : Fin 3 → Fin m → Bool) :
    law (bscW p hp0 hp1) (blockWord m i) (blockOut m Y) =
      ∏ j : Fin 3, ∏ l : Fin m, (bscW p hp0 hp1).trans (decide (j = i)) (Y j l) := by
  show (∏ h : Fin (3 * m), (bscW p hp0 hp1).trans (blockWord m i h) (blockOut m Y h)) = _
  rw [prod_block]
  simp only [blockWord, blockOut_apply, Equiv.symm_apply_apply]

lemma prod_true {m : ℕ} (z : Fin m → Bool) :
    ∏ l, (bscW p hp0 hp1).trans true (z l) = (1 - p) ^ wt z * p ^ (m - wt z) := by
  rw [← prod_bool_ite]
  refine Finset.prod_congr rfl fun l _ => ?_
  cases z l <;> simp [bsc]

lemma prod_false {m : ℕ} (z : Fin m → Bool) :
    ∏ l, (bscW p hp0 hp1).trans false (z l) = p ^ wt z * (1 - p) ^ (m - wt z) := by
  rw [← prod_bool_ite]
  refine Finset.prod_congr rfl fun l _ => ?_
  cases z l <;> simp [bsc]

/-- `∑ min(P₁,P₂,P₃) ≥ Z^{3m} / (m+1)²` for the block triple. -/
lemma overlap3_block_ge (m : ℕ) :
    (p ^ (1 / 3 : ℝ) * ((1 - p) ^ (1 / 3 : ℝ)) ^ 2 + (p ^ (1 / 3 : ℝ)) ^ 2 * (1 - p) ^ (1 / 3 : ℝ))
        ^ (3 * m) / ((m : ℝ) + 1) ^ 2 ≤
      overlap3 (bscW p hp0 hp1) (blockWord m 0) (blockWord m 1) (blockWord m 2) := by
  set α := p ^ (1 / 3 : ℝ) with hα
  set β := (1 - p) ^ (1 / 3 : ℝ) with hβ
  have hα0 : 0 < α := alpha_pos hp0 hp1
  have hβ0 : 0 < β := beta_pos hp0 hp1
  have hα3 : α ^ 3 = p := cube_rpow hp0.le
  have hβ3 : β ^ 3 = 1 - p := cube_rpow (by linarith)
  -- block Chernoff weights
  let τ : (Fin m → Bool) → ℝ := fun z => ∏ l, (if z l = true then α ^ 2 * β else α * β ^ 2)
  have hτ : ∀ z, τ z = (α ^ 2 * β) ^ wt z * (α * β ^ 2) ^ (m - wt z) := fun z => prod_bool_ite z _ _
  have hτ0 : ∀ z, 0 ≤ τ z := fun z => by
    rw [hτ]
    exact mul_nonneg (pow_nonneg (mul_pos (pow_pos hα0 2) hβ0).le _)
      (pow_nonneg (mul_pos hα0 (pow_pos hβ0 2)).le _)
  let S : ℕ → ℝ := fun k => ∑ z : Fin m → Bool, if wt z = k then τ z else 0
  have hS0 : ∀ k, 0 ≤ S k := fun k =>
    Finset.sum_nonneg fun z _ => by split_ifs; exacts [hτ0 z, le_rfl]
  -- total mass
  have hSsum : ∑ k ∈ Finset.range (m + 1), S k = (α * β ^ 2 + α ^ 2 * β) ^ m := by
    simp only [S]
    rw [Finset.sum_comm]
    have : ∀ z : Fin m → Bool, ∑ k ∈ Finset.range (m + 1), (if wt z = k then τ z else 0) = τ z :=
      fun z => by
        rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le (wt_le z)))]
    rw [Finset.sum_congr rfl fun z _ => this z]
    simp only [τ]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b = true then α ^ 2 * β else α * β ^ 2),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.sum_bool]
    simp only [Bool.false_eq_true, eq_self_iff_true, if_true, if_false]
    ring
  -- lower bound function
  let Lf : (Fin 3 → Fin m → Bool) → ℝ := fun Y => ∑ k ∈ Finset.range (m + 1),
    ∏ j : Fin 3, (if wt (Y j) = k then τ (Y j) else 0)
  have hLsum : ∑ Y, Lf Y = ∑ k ∈ Finset.range (m + 1), S k ^ 3 := by
    simp only [Lf]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Fintype.prod_sum (fun (_ : Fin 3) (z : Fin m → Bool) => if wt z = k then τ z else 0),
      Fin.prod_const]
  have hLle : ∀ Y, Lf Y ≤ min (min (law (bscW p hp0 hp1) (blockWord m 0) (blockOut m Y))
      (law (bscW p hp0 hp1) (blockWord m 1) (blockOut m Y)))
      (law (bscW p hp0 hp1) (blockWord m 2) (blockOut m Y)) := by
    intro Y
    simp only [Lf]
    by_cases hc : wt (Y 0) = wt (Y 1) ∧ wt (Y 1) = wt (Y 2)
    · obtain ⟨h01, h12⟩ := hc
      have hw1 : wt (Y 1) = wt (Y 0) := h01.symm
      have hw2 : wt (Y 2) = wt (Y 0) := (h01.trans h12).symm
      have hsum : ∑ k' ∈ Finset.range (m + 1),
          ∏ j : Fin 3, (if wt (Y j) = k' then τ (Y j) else 0) = τ (Y 0) * τ (Y 1) * τ (Y 2) := by
        rw [Finset.sum_eq_single_of_mem (wt (Y 0))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (wt_le _)))]
        · rw [Fin.prod_univ_three, if_pos rfl, if_pos hw1, if_pos hw2]
        · intro k' _ hk'
          rw [Fin.prod_univ_three, if_neg (fun h => hk' h.symm), zero_mul, zero_mul]
      rw [hsum]
      have d00 : decide ((0 : Fin 3) = 0) = true := by decide
      have d10 : decide ((1 : Fin 3) = 0) = false := by decide
      have d20 : decide ((2 : Fin 3) = 0) = false := by decide
      have d01 : decide ((0 : Fin 3) = 1) = false := by decide
      have d11 : decide ((1 : Fin 3) = 1) = true := by decide
      have d21 : decide ((2 : Fin 3) = 1) = false := by decide
      have d02 : decide ((0 : Fin 3) = 2) = false := by decide
      have d12 : decide ((1 : Fin 3) = 2) = false := by decide
      have d22 : decide ((2 : Fin 3) = 2) = true := by decide
      have e0 : law (bscW p hp0 hp1) (blockWord m 0) (blockOut m Y) =
          ((1 - p) ^ wt (Y 0) * p ^ (m - wt (Y 0))) * (p ^ wt (Y 0) * (1 - p) ^ (m - wt (Y 0))) *
          (p ^ wt (Y 0) * (1 - p) ^ (m - wt (Y 0))) := by
        rw [law_block, Fin.prod_univ_three]
        rw [d00, d10, d20]
        rw [prod_true hp0 hp1, prod_false hp0 hp1, prod_false hp0 hp1, hw1, hw2]
      have e1 : law (bscW p hp0 hp1) (blockWord m 1) (blockOut m Y) =
          (p ^ wt (Y 0) * (1 - p) ^ (m - wt (Y 0))) * ((1 - p) ^ wt (Y 0) * p ^ (m - wt (Y 0))) *
          (p ^ wt (Y 0) * (1 - p) ^ (m - wt (Y 0))) := by
        rw [law_block, Fin.prod_univ_three]
        rw [d01, d11, d21]
        rw [prod_false hp0 hp1, prod_true hp0 hp1, prod_false hp0 hp1, hw1, hw2]
      have e2 : law (bscW p hp0 hp1) (blockWord m 2) (blockOut m Y) =
          (p ^ wt (Y 0) * (1 - p) ^ (m - wt (Y 0))) * (p ^ wt (Y 0) * (1 - p) ^ (m - wt (Y 0))) *
          ((1 - p) ^ wt (Y 0) * p ^ (m - wt (Y 0))) := by
        rw [law_block, Fin.prod_univ_three]
        rw [d02, d12, d22]
        rw [prod_false hp0 hp1, prod_false hp0 hp1, prod_true hp0 hp1, hw1, hw2]
      have hτk : τ (Y 0) * τ (Y 1) * τ (Y 2) = ((1 - p) ^ wt (Y 0) * p ^ (m - wt (Y 0))) *
          (p ^ wt (Y 0) * (1 - p) ^ (m - wt (Y 0))) * (p ^ wt (Y 0) * (1 - p) ^ (m - wt (Y 0))) := by
        rw [hτ, hτ, hτ, hw1, hw2, ← hβ3, ← hα3]
        ring
      rw [e0, e1, e2, hτk]
      exact le_min (le_min le_rfl (le_of_eq (by ring))) (le_of_eq (by ring))
    · have hzero : ∑ k' ∈ Finset.range (m + 1),
          ∏ j : Fin 3, (if wt (Y j) = k' then τ (Y j) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k' _ => ?_
        rw [Fin.prod_univ_three]
        split_ifs with g0 g1 g2
        · exact absurd ⟨g0.trans g1.symm, g1.trans g2.symm⟩ hc
        all_goals simp
      rw [hzero]
      exact le_min (le_min (law_nonneg _ _ _) (law_nonneg _ _ _)) (law_nonneg _ _ _)
  -- assemble
  have hcard : ((Finset.range (m + 1)).card : ℝ) = (m : ℝ) + 1 := by
    rw [Finset.card_range]; push_cast; ring
  have hjensen := pow_sum_div_card_le_sum_pow (s := Finset.range (m + 1)) (f := S)
    (fun k _ => hS0 k) 2
  rw [hSsum, hcard] at hjensen
  unfold overlap3
  rw [← Equiv.sum_comp (blockOut m)]
  calc (α * β ^ 2 + α ^ 2 * β) ^ (3 * m) / ((m : ℝ) + 1) ^ 2
      = ((α * β ^ 2 + α ^ 2 * β) ^ m) ^ (2 + 1) / ((m : ℝ) + 1) ^ 2 := by ring
    _ ≤ ∑ k ∈ Finset.range (m + 1), S k ^ (2 + 1) := hjensen
    _ = ∑ Y, Lf Y := hLsum.symm
    _ ≤ _ := Finset.sum_le_sum fun Y _ => hLle Y

lemma Zs_bsc_half_ne (a b : Bool) (hab : a ≠ b) :
    Zs (bscW p hp0 hp1) a b (1 / 2) = 2 * Real.sqrt (p * (1 - p)) := by
  have hsq : Real.sqrt (p * (1 - p)) = p ^ (1 / 2 : ℝ) * (1 - p) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul hp0.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have h12 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  unfold Zs
  rw [Fintype.sum_bool, hsq, h12]
  cases a <;> cases b
  · exact absurd rfl hab
  · simp only [bscW_tt hp0 hp1, bscW_tf hp0 hp1, bscW_ft hp0 hp1, bscW_ff hp0 hp1]; ring
  · simp only [bscW_tt hp0 hp1, bscW_tf hp0 hp1, bscW_ft hp0 hp1, bscW_ff hp0 hp1]; ring
  · exact absurd rfl hab

/-- `w(x_i, x_j) ≤ ρ^{2m}` for the block triple. -/
lemma chernoffCoeff_block_le (m : ℕ) (i j : Fin 3) (hij : i ≠ j) :
    chernoffCoeff (bscW p hp0 hp1) (blockWord m i) (blockWord m j) ≤
      (2 * Real.sqrt (p * (1 - p))) ^ (2 * m) := by
  have hW := bscW_pos hp0 hp1
  refine (chernoffCoeff_le _ hW _ _ (s := 1 / 2) ⟨by norm_num, by norm_num⟩).trans_eq ?_
  rw [chernoffFun_eq_prod, prod_block]
  simp only [blockWord, Equiv.symm_apply_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hZ : ∀ j' : Fin 3, Zs (bscW p hp0 hp1) (decide (j' = i)) (decide (j' = j)) (1 / 2) =
      if j' = i ∨ j' = j then 2 * Real.sqrt (p * (1 - p)) else 1 := by
    intro j'
    by_cases hi : j' = i
    · subst hi
      rw [if_pos (Or.inl rfl), Zs_bsc_half_ne hp0 hp1]
      simp [hij]
    · by_cases hj : j' = j
      · subst hj
        rw [if_pos (Or.inr rfl), Zs_bsc_half_ne hp0 hp1]
        simp [hi]
      · rw [if_neg (by tauto)]
        simp only [hi, hj, decide_false]
        exact Zs_self _ hW _ _
  simp only [hZ]
  rw [Fin.prod_univ_three]
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> ring

/-- **Proposition 1** (exact triple-overlap constant of `BSC(p)`, `0 < p < 1/2`):
`a(BSC(p)) = φ_p(1/3)/(2b(p))` is the largest `a` such that the triple-gain inequality holds for
every `n ≥ 1` and every binary triple, and `1/3 < a(BSC(p)) < 4/9`. -/
theorem bsc_triple_constant :
    IsGreatest {a : ℝ | ∀ n : ℕ, 1 ≤ n → ∀ x₁ x₂ x₃ : Fin n → Bool,
        overlap3 (bscW p hp0 hp1) x₁ x₂ x₃ ≤
          (chernoffCoeff (bscW p hp0 hp1) x₁ x₂ * chernoffCoeff (bscW p hp0 hp1) x₁ x₃ *
            chernoffCoeff (bscW p hp0 hp1) x₂ x₃) ^ a} (aBSC p) ∧
      1 / 3 < aBSC p ∧ aBSC p < 4 / 9 := by
  refine ⟨⟨fun n _ x₁ x₂ x₃ => bsc_valid hp0 hp1 x₁ x₂ x₃, ?_⟩, aBSC_bounds hp0 hp1⟩
  intro a ha
  by_contra hlt
  push Not at hlt
  have hW := bscW_pos hp0 hp1
  have hb := aBSC_bounds hp0 hp1
  have ha0 : 0 < a := by linarith
  set ρ := 2 * Real.sqrt (p * (1 - p)) with hρ
  have hρ0 : 0 < ρ := rho_pos hp0 hp1
  have hρ1 : ρ < 1 := rho_lt_one hp0 hp1
  set Z := p ^ (1 / 3 : ℝ) * ((1 - p) ^ (1 / 3 : ℝ)) ^ 2 + (p ^ (1 / 3 : ℝ)) ^ 2 * (1 - p) ^ (1 / 3 : ℝ)
    with hZ
  have hZ0 : 0 < Z := add_pos (mul_pos (alpha_pos hp0 hp1) (pow_pos (beta_pos hp0 hp1) 2))
    (mul_pos (pow_pos (alpha_pos hp0 hp1) 2) (beta_pos hp0 hp1))
  have hLρ : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hlogZ : Real.log Z = 2 * aBSC p * Real.log ρ := by
    have hlr := hLρ.ne
    rw [aBSC_eq hp0 hp1, ← hZ, ← hρ]; field_simp
  -- for every `m ≥ 1`: `m δ ≤ 2 ln(m+1)` with `δ > 0`
  set δ := 6 * (-Real.log ρ) * (a - aBSC p) with hδ
  have hδ0 : 0 < δ := by
    have h1 : 0 < -Real.log ρ := by linarith
    have h2 : 0 < a - aBSC p := by linarith
    exact mul_pos (mul_pos (by norm_num) h1) h2
  have hm : ∀ m : ℕ, 1 ≤ m → (m : ℝ) * δ ≤ 2 * Real.log ((m : ℝ) + 1) := by
    intro m hm1
    have hlow : Z ^ (3 * m) / ((m : ℝ) + 1) ^ 2 ≤
        overlap3 (bscW p hp0 hp1) (blockWord m 0) (blockWord m 1) (blockWord m 2) :=
      overlap3_block_ge hp0 hp1 m
    have hup := ha (3 * m) (by omega) (blockWord m 0) (blockWord m 1) (blockWord m 2)
    have w01 := chernoffCoeff_block_le hp0 hp1 m 0 1 (by decide)
    have w02 := chernoffCoeff_block_le hp0 hp1 m 0 2 (by decide)
    have w12 := chernoffCoeff_block_le hp0 hp1 m 1 2 (by decide)
    have c01 := (chernoffCoeff_pos _ hW (blockWord m 0) (blockWord m 1)).le
    have c02 := (chernoffCoeff_pos _ hW (blockWord m 0) (blockWord m 2)).le
    have c12 := (chernoffCoeff_pos _ hW (blockWord m 1) (blockWord m 2)).le
    have hprod : chernoffCoeff (bscW p hp0 hp1) (blockWord m 0) (blockWord m 1) *
        chernoffCoeff (bscW p hp0 hp1) (blockWord m 0) (blockWord m 2) *
        chernoffCoeff (bscW p hp0 hp1) (blockWord m 1) (blockWord m 2) ≤
        ρ ^ (2 * m) * ρ ^ (2 * m) * ρ ^ (2 * m) :=
      mul_le_mul (mul_le_mul w01 w02 c02 (c01.trans w01)) w12 c12
        (mul_nonneg (pow_nonneg hρ0.le _) (pow_nonneg hρ0.le _))
    have hup2 := hup.trans (Real.rpow_le_rpow (mul_nonneg (mul_nonneg c01 c02) c12) hprod ha0.le)
    have hchain := hlow.trans hup2
    have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hρm : 0 < ρ ^ (2 * m) := pow_pos hρ0 _
    have hpos : 0 < Z ^ (3 * m) / ((m : ℝ) + 1) ^ 2 := div_pos (pow_pos hZ0 _) (pow_pos hm0 2)
    have hlog := Real.log_le_log hpos hchain
    rw [Real.log_div (pow_pos hZ0 _).ne' (pow_pos hm0 2).ne', Real.log_pow, Real.log_pow,
      Real.log_rpow (mul_pos (mul_pos hρm hρm) hρm), Real.log_mul (mul_pos hρm hρm).ne' hρm.ne',
      Real.log_mul hρm.ne' hρm.ne', Real.log_pow, hlogZ] at hlog
    push_cast at hlog
    rw [hδ]
    nlinarith
  -- contradiction for large `m`
  obtain ⟨m, hm1, hbig⟩ : ∃ m : ℕ, 1 ≤ m ∧ 8 / δ ^ 2 < m :=
    ⟨⌈8 / δ ^ 2⌉₊ + 1, by omega, by
      have := Nat.le_ceil (8 / δ ^ 2); push_cast; linarith⟩
  have h1 := hm m hm1
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hx : 0 ≤ (m : ℝ) * δ / 2 := by have := mul_pos hmpos hδ0; linarith
  have hexp := Real.quadratic_le_exp_of_nonneg hx
  have hq : (m : ℝ) + 1 < Real.exp ((m : ℝ) * δ / 2) := by
    have : (m : ℝ) < (m : ℝ) * δ / 2 + ((m : ℝ) * δ / 2) ^ 2 / 2 := by
      have h8 : 8 < (m : ℝ) * δ ^ 2 := by
        rw [div_lt_iff₀ (pow_pos hδ0 2)] at hbig; linarith
      have h9 : 8 * (m : ℝ) < (m : ℝ) * ((m : ℝ) * δ ^ 2) := by
        have := mul_lt_mul_of_pos_left h8 hmpos; linarith
      nlinarith
    linarith
  have hl := (Real.log_lt_iff_lt_exp (by linarith)).mpr hq
  linarith

end Fixed

end InfoTheory.PaperProofs.DmcReliabilityLimitDistance
