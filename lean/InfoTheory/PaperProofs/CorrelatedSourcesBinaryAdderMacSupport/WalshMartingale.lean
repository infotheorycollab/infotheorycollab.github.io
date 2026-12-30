import InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMacSupport.PairedFanoSqueeze

/-!
# Walsh–Fourier Projection (Lemma 3) and Martingale Orthonormalization (Lemma 4)

Proves:
- Walsh–Fourier basis orthogonality, inversion, Parseval, and DSBS cross-moments on `Fin k → Bool`.
- **Lemma 3 (`lem:walsh`)**: `walsh_corr_bound` (`d_i ≤ 1`, `E[Y_i R_j] = √(1+r) M_{ij}`,
  `s_i ≤ r d_i + (E[Y_i])² / 2 + r²`).
- Chain rule for KL divergence against the product reference measure `ν^n`.
- Martingale orthonormalization `Z_i` on `(Fin k → Bool × Bool) × (Fin n → Bool)`.
- **Lemma 4 (`lem:martingale`)**: `martingale_orthonormal`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.CorrelatedSourcesOverMac

namespace InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMac

/-! ### 1. Walsh–Fourier Analysis on `Fin k → Bool` -/

/-- Walsh character `χ_S(u) = ∏_{j ∈ S} sign(u_j)`. -/
def walshChar {k : ℕ} (S : Finset (Fin k)) (u : Fin k → Bool) : ℝ :=
  ∏ j ∈ S, sign (u j)

/-- Walsh–Fourier coefficient `f̂(S) = 2^{-k} ∑_u f(u) χ_S(u)`. -/
noncomputable def walshCoeff {k : ℕ} (f : (Fin k → Bool) → ℝ) (S : Finset (Fin k)) : ℝ :=
  (1 / (2 : ℝ) ^ k) * ∑ u : Fin k → Bool, f u * walshChar S u

lemma walshChar_empty {k : ℕ} (u : Fin k → Bool) : walshChar ∅ u = 1 := by
  simp [walshChar]

lemma walshChar_singleton {k : ℕ} (j : Fin k) (u : Fin k → Bool) :
    walshChar {j} u = sign (u j) := by
  simp [walshChar]

lemma walshChar_mul {k : ℕ} (S T : Finset (Fin k)) (u : Fin k → Bool) :
    walshChar S u * walshChar T u = walshChar (symmDiff S T) u := by
  classical
  unfold walshChar
  have h1 : ∀ A : Finset (Fin k), ∏ j ∈ A, sign (u j) =
      ∏ j : Fin k, if j ∈ A then sign (u j) else 1 := fun A => by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1; ext j; simp
  rw [h1 S, h1 T, h1 (symmDiff S T), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hS : j ∈ S <;> by_cases hT : j ∈ T
  · simp [hS, hT, Finset.mem_symmDiff, sign_mul_sign]
  · simp [hS, hT, Finset.mem_symmDiff]
  · simp [hS, hT, Finset.mem_symmDiff]
  · simp [hS, hT, Finset.mem_symmDiff]

lemma sum_walshChar {k : ℕ} (S : Finset (Fin k)) :
    ∑ u : Fin k → Bool, walshChar S u = if S = ∅ then (2 : ℝ) ^ k else 0 := by
  classical
  by_cases hS : S = ∅
  · subst hS
    simp [walshChar_empty, Fintype.card_fun, Fintype.card_bool]
  · rw [if_neg hS]
    obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    let flip : (Fin k → Bool) ≃ (Fin k → Bool) :=
      { toFun := fun u => Function.update u j₀ (!(u j₀))
        invFun := fun u => Function.update u j₀ (!(u j₀))
        left_inv := fun u => by ext j; by_cases hj : j = j₀ <;> simp [hj]
        right_inv := fun u => by ext j; by_cases hj : j = j₀ <;> simp [hj] }
    have hneg : ∀ u : Fin k → Bool, walshChar S (flip u) = -walshChar S u := by
      intro u
      unfold walshChar
      rw [← Finset.mul_prod_erase _ _ hj₀, ← Finset.mul_prod_erase _ _ hj₀]
      have h1 : sign (flip u j₀) = -sign (u j₀) := by simp [flip, sign_neg_bool]
      have h2 : ∏ j ∈ S.erase j₀, sign (flip u j) = ∏ j ∈ S.erase j₀, sign (u j) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        simp [flip, Finset.ne_of_mem_erase hj]
      rw [h1, h2]; ring
    have hsum_eq : ∑ u : Fin k → Bool, walshChar S u =
        ∑ u : Fin k → Bool, walshChar S (flip u) := (Fintype.sum_equiv flip _ _ (fun _ => rfl)).symm
    simp_rw [hneg, Finset.sum_neg_distrib] at hsum_eq
    linarith

lemma sum_walshChar_mul {k : ℕ} (S T : Finset (Fin k)) :
    ∑ u : Fin k → Bool, walshChar S u * walshChar T u = if S = T then (2 : ℝ) ^ k else 0 := by
  classical
  simp_rw [walshChar_mul, sum_walshChar]
  have hiff : symmDiff S T = ∅ ↔ S = T := by
    rw [← Finset.bot_eq_empty, symmDiff_eq_bot]
  simp [hiff]

lemma walsh_expansion {k : ℕ} (f : (Fin k → Bool) → ℝ) (u : Fin k → Bool) :
    f u = ∑ S : Finset (Fin k), walshCoeff f S * walshChar S u := by
  classical
  unfold walshCoeff
  have hre : (∑ S : Finset (Fin k), (1 / (2 : ℝ) ^ k * ∑ v : Fin k → Bool, f v * walshChar S v) * walshChar S u) =
      (1 / (2 : ℝ) ^ k) * ∑ v : Fin k → Bool, ∑ S : Finset (Fin k),
        f v * (walshChar S v * walshChar S u) := by
    symm
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hre]
  have hinner : ∀ v : Fin k → Bool,
      ∑ S : Finset (Fin k), f v * (walshChar S v * walshChar S u) =
      if v = u then (2 : ℝ) ^ k * f u else 0 := by
    intro v
    rw [← Finset.mul_sum]
    have hprod : ∑ S : Finset (Fin k), walshChar S v * walshChar S u =
        ∏ j : Fin k, (1 + sign (v j) * sign (u j)) := by
      have hterm : ∀ S : Finset (Fin k), walshChar S v * walshChar S u =
          ∏ j ∈ S, (sign (v j) * sign (u j)) := fun S => by
        unfold walshChar; rw [Finset.prod_mul_distrib]
      simp_rw [hterm]
      rw [Finset.prod_one_add, Finset.powerset_univ]
    rw [hprod]
    by_cases hvu : v = u
    · subst hvu
      simp only [↓reduceIte, sign_mul_sign]
      have : (∏ _j : Fin k, (1 + 1 : ℝ)) = (2 : ℝ) ^ k := by
        have h2 : (1 + 1 : ℝ) = 2 := by norm_num
        simp_rw [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [this]; ring
    · rw [if_neg hvu]
      have hex : ∃ j : Fin k, v j ≠ u j := by
        by_contra hall; push_neg at hall; exact hvu (funext hall)
      obtain ⟨j, hj⟩ := hex
      have hzero : (1 : ℝ) + sign (v j) * sign (u j) = 0 := by
        rw [sign_mul_sign, if_neg hj]; ring
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hzero, mul_zero]
  simp_rw [hinner]
  rw [Finset.sum_eq_single u]
  · simp only [↓reduceIte]
    have h2 : ((2 : ℝ) ^ k) ≠ 0 := by positivity
    field_simp [h2]
  · intro v _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma walsh_parseval {k : ℕ} (f : (Fin k → Bool) → ℝ) :
    (1 / (2 : ℝ) ^ k) * ∑ u : Fin k → Bool, (f u) ^ 2 =
      ∑ S : Finset (Fin k), (walshCoeff f S) ^ 2 := by
  classical
  have h1 : ∀ u : Fin k → Bool, (f u) ^ 2 =
      ∑ S : Finset (Fin k), ∑ T : Finset (Fin k),
        walshCoeff f S * walshCoeff f T * (walshChar S u * walshChar T u) := by
    intro u
    conv_lhs => rw [sq, walsh_expansion f u]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hswap : ∀ S : Finset (Fin k),
      (∑ u : Fin k → Bool, ∑ T : Finset (Fin k),
        walshCoeff f S * walshCoeff f T * (walshChar S u * walshChar T u)) =
      (2 : ℝ) ^ k * (walshCoeff f S) ^ 2 := by
    intro S
    rw [Finset.sum_comm]
    have hinner : ∀ T : Finset (Fin k),
        ∑ u : Fin k → Bool, walshCoeff f S * walshCoeff f T * (walshChar S u * walshChar T u) =
        if S = T then (2 : ℝ) ^ k * (walshCoeff f S) ^ 2 else 0 := by
      intro T
      rw [← Finset.mul_sum, sum_walshChar_mul]
      split_ifs with h
      · subst h; ring
      · ring
    simp_rw [hinner]
    rw [Finset.sum_eq_single S]
    · simp
    · intro T _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hswap, ← Finset.mul_sum]
  have h2 : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  field_simp [h2]

lemma dsbsPow_walsh_cross {r : ℝ} (hr0 : -1 ≤ r) (hr1 : r ≤ 1) {k : ℕ}
    (S T : Finset (Fin k)) :
    expect (iidDist (dsbs r hr0 hr1) k)
      (fun uv => walshChar S (fun j => (uv j).1) * walshChar T (fun j => (uv j).2)) =
    if S = T then r ^ S.card else 0 := by
  classical
  unfold expect iidDist walshChar
  have hfactor : ∀ uv : Fin k → Bool × Bool,
      (∏ j : Fin k, (dsbs r hr0 hr1).pmf (uv j)) *
        ((∏ j ∈ S, sign (uv j).1) * (∏ j ∈ T, sign (uv j).2)) =
      ∏ j : Fin k, (dsbs r hr0 hr1).pmf (uv j) *
        ((if j ∈ S then sign (uv j).1 else 1) * (if j ∈ T then sign (uv j).2 else 1)) := by
    intro uv
    have hS : ∏ j ∈ S, sign (uv j).1 = ∏ j : Fin k, if j ∈ S then sign (uv j).1 else 1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]; congr 1; ext j; simp
    have hT : ∏ j ∈ T, sign (uv j).2 = ∏ j : Fin k, if j ∈ T then sign (uv j).2 else 1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]; congr 1; ext j; simp
    rw [hS, hT, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun j (x : Bool × Bool) => (dsbs r hr0 hr1).pmf x *
    ((if j ∈ S then sign x.1 else 1) * (if j ∈ T then sign x.2 else 1)))]
  have hcoord : ∀ j : Fin k,
      (∑ x : Bool × Bool, (dsbs r hr0 hr1).pmf x *
        ((if j ∈ S then sign x.1 else 1) * (if j ∈ T then sign x.2 else 1))) =
      if j ∈ S ∧ j ∈ T then r else if j ∉ S ∧ j ∉ T then 1 else 0 := by
    intro j
    rw [Fintype.sum_prod_type]
    by_cases hS : j ∈ S <;> by_cases hT : j ∈ T <;>
      simp [hS, hT, dsbs, sign] <;> ring
  simp_rw [hcoord]
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte, and_self]
    rw [Finset.prod_ite, Finset.prod_const]
    have hones : (∏ x ∈ Finset.univ.filter (fun j : Fin k => j ∉ S),
        if x ∉ S then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun x hx => by simp [(Finset.mem_filter.mp hx).2]
    rw [hones, mul_one]
    congr 2; ext j; simp
  · rw [if_neg hST]
    have hex : ∃ j : Fin k, ¬ (j ∈ S ∧ j ∈ T) ∧ ¬ (j ∉ S ∧ j ∉ T) := by
      by_contra hall; push_neg at hall
      apply hST; ext j
      have hj := hall j
      tauto
    obtain ⟨j, h1, h2⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h1, h2])

lemma dsbsPow_marginal_fst {r : ℝ} (hr0 : -1 ≤ r) (hr1 : r ≤ 1) {k : ℕ}
    (f : (Fin k → Bool) → ℝ) :
    expect (iidDist (dsbs r hr0 hr1) k) (fun uv => f (fun j => (uv j).1)) =
      (1 / (2 : ℝ) ^ k) * ∑ u : Fin k → Bool, f u := by
  unfold expect iidDist
  let e : (Fin k → Bool × Bool) ≃ (Fin k → Bool) × (Fin k → Bool) :=
    { toFun := fun uv => (fun j => (uv j).1, fun j => (uv j).2)
      invFun := fun p j => (p.1 j, p.2 j)
      left_inv := fun uv => by ext j <;> rfl
      right_inv := fun ⟨u, v⟩ => by ext j <;> rfl }
  rw [sum_equiv_symm e, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [e, Equiv.coe_fn_symm_mk, ← Finset.sum_mul]
  rw [← Fintype.prod_sum (fun j (v : Bool) => (dsbs r hr0 hr1).pmf (u j, v))]
  have h1 : ∀ j : Fin k, ∑ v : Bool, (dsbs r hr0 hr1).pmf (u j, v) = 1 / 2 := fun j => by
    rw [Fintype.sum_bool]; cases u j <;> simp [dsbs, sign] <;> ring
  simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [one_div_pow]

lemma dsbsPow_marginal_snd {r : ℝ} (hr0 : -1 ≤ r) (hr1 : r ≤ 1) {k : ℕ}
    (g : (Fin k → Bool) → ℝ) :
    expect (iidDist (dsbs r hr0 hr1) k) (fun uv => g (fun j => (uv j).2)) =
      (1 / (2 : ℝ) ^ k) * ∑ v : Fin k → Bool, g v := by
  unfold expect iidDist
  let e : (Fin k → Bool × Bool) ≃ (Fin k → Bool) × (Fin k → Bool) :=
    { toFun := fun uv => (fun j => (uv j).1, fun j => (uv j).2)
      invFun := fun p j => (p.1 j, p.2 j)
      left_inv := fun uv => by ext j <;> rfl
      right_inv := fun ⟨u, v⟩ => by ext j <;> rfl }
  rw [sum_equiv_symm e, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [e, Equiv.coe_fn_symm_mk, ← Finset.sum_mul]
  rw [← Fintype.prod_sum (fun j (u : Bool) => (dsbs r hr0 hr1).pmf (u, v j))]
  have h1 : ∀ j : Fin k, ∑ u : Bool, (dsbs r hr0 hr1).pmf (u, v j) = 1 / 2 := fun j => by
    rw [Fintype.sum_bool]; cases v j <;> simp [dsbs, sign] <;> ring
  simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [one_div_pow]

/-! ### 2. Lemma 3 (`lem:walsh`): Walsh–Fourier Correlation Bound -/

/-- Normalized source-sum variable `R_j(u, v) = (sign u_j + sign v_j) / √(2(1+r))`. -/
noncomputable def R_var (r : ℝ) {k : ℕ} (j : Fin k) (uv : Fin k → Bool × Bool) : ℝ :=
  (sign (uv j).1 + sign (uv j).2) / Real.sqrt (2 * (1 + r))

/-- Degree-one projection matrix `M_{ij} = (E[f_i U_j] + E[g_i V_j]) / 2`. -/
noncomputable def M_mat {r : ℝ} (hr0 : -1 ≤ r) (hr1 : r ≤ 1) {k n : ℕ}
    (enc₁ enc₂ : (Fin k → Bool) → Fin n → Bool) (i : Fin n) (j : Fin k) : ℝ :=
  (expect (iidDist (dsbs r hr0 hr1) k) (fun uv => sign (enc₁ (fun m => (uv m).1) i) * sign (uv j).1) +
   expect (iidDist (dsbs r hr0 hr1) k) (fun uv => sign (enc₂ (fun m => (uv m).2) i) * sign (uv j).2)) / 2

/-- Row energy `d_i = ∑_j M_{ij}^2`. -/
noncomputable def d_energy {r : ℝ} (hr0 : -1 ≤ r) (hr1 : r ≤ 1) {k n : ℕ}
    (enc₁ enc₂ : (Fin k → Bool) → Fin n → Bool) (i : Fin n) : ℝ :=
  ∑ j : Fin k, (M_mat hr0 hr1 enc₁ enc₂ i j) ^ 2

lemma R_var_orthonormal {r : ℝ} (hr0 : -1 < r) (hr1 : r ≤ 1) {k : ℕ} (j₁ j₂ : Fin k) :
    expect (iidDist (dsbs r (le_of_lt hr0) hr1) k) (fun uv => R_var r j₁ uv * R_var r j₂ uv) =
      if j₁ = j₂ then 1 else 0 := by
  have hpos : 0 < 2 * (1 + r) := by linarith
  have hsq : Real.sqrt (2 * (1 + r)) ^ 2 = 2 * (1 + r) := Real.sq_sqrt (le_of_lt hpos)
  unfold R_var
  have hmul : ∀ uv : Fin k → Bool × Bool,
      (sign (uv j₁).1 + sign (uv j₁).2) / Real.sqrt (2 * (1 + r)) *
        ((sign (uv j₂).1 + sign (uv j₂).2) / Real.sqrt (2 * (1 + r))) =
      (1 / (2 * (1 + r))) *
        (walshChar {j₁} (fun m => (uv m).1) * walshChar {j₂} (fun m => (uv m).1) +
         walshChar {j₁} (fun m => (uv m).1) * walshChar {j₂} (fun m => (uv m).2) +
         walshChar {j₂} (fun m => (uv m).1) * walshChar {j₁} (fun m => (uv m).2) +
         walshChar {j₁} (fun m => (uv m).2) * walshChar {j₂} (fun m => (uv m).2)) := by
    intro uv
    simp only [walshChar_singleton]
    have hne : Real.sqrt (2 * (1 + r)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    calc (sign (uv j₁).1 + sign (uv j₁).2) / Real.sqrt (2 * (1 + r)) *
            ((sign (uv j₂).1 + sign (uv j₂).2) / Real.sqrt (2 * (1 + r)))
        = (sign (uv j₁).1 + sign (uv j₁).2) * (sign (uv j₂).1 + sign (uv j₂).2) /
            Real.sqrt (2 * (1 + r)) ^ 2 := by ring
      _ = _ := by rw [hsq]; ring
  simp_rw [hmul]
  rw [expect_smul, expect_add, expect_add, expect_add]
  have hUU : expect (iidDist (dsbs r (le_of_lt hr0) hr1) k)
      (fun uv => walshChar {j₁} (fun m => (uv m).1) * walshChar {j₂} (fun m => (uv m).1)) =
      if j₁ = j₂ then 1 else 0 := by
    rw [dsbsPow_marginal_fst (f := fun u => walshChar {j₁} u * walshChar {j₂} u), sum_walshChar_mul]
    have h2 : ((2 : ℝ) ^ k) ≠ 0 := by positivity
    by_cases h : j₁ = j₂ <;> simp [h, Finset.singleton_inj, h2]
  have hVV : expect (iidDist (dsbs r (le_of_lt hr0) hr1) k)
      (fun uv => walshChar {j₁} (fun m => (uv m).2) * walshChar {j₂} (fun m => (uv m).2)) =
      if j₁ = j₂ then 1 else 0 := by
    rw [dsbsPow_marginal_snd (g := fun v => walshChar {j₁} v * walshChar {j₂} v), sum_walshChar_mul]
    have h2 : ((2 : ℝ) ^ k) ≠ 0 := by positivity
    by_cases h : j₁ = j₂ <;> simp [h, Finset.singleton_inj, h2]
  have hUV1 := dsbsPow_walsh_cross (le_of_lt hr0) hr1 {j₁} {j₂}
  have hUV2 := dsbsPow_walsh_cross (le_of_lt hr0) hr1 {j₂} {j₁}
  rw [hUU, hVV, hUV1, hUV2]
  by_cases h : j₁ = j₂
  · subst h; simp [Finset.card_singleton]
    have h1r : 1 + r ≠ 0 := ne_of_gt (by linarith)
    field_simp [h1r]; ring
  · have hne' : j₂ ≠ j₁ := Ne.symm h
    simp [h, hne', Finset.singleton_inj]

/-- **Lemma 3 (`lem:walsh`)**: Walsh–Fourier correlation bound. -/
theorem walsh_corr_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {k n : ℕ}
    (enc₁ enc₂ : (Fin k → Bool) → Fin n → Bool) (i : Fin n) :
    let P_src := iidDist (dsbs r (by linarith) hr1) k
    let f_i : (Fin k → Bool) → ℝ := fun u => sign (enc₁ u i)
    let g_i : (Fin k → Bool) → ℝ := fun v => sign (enc₂ v i)
    let Y_i : (Fin k → Bool × Bool) → ℝ := fun uv => yVal (codeOutputMap enc₁ enc₂ uv i)
    let s_i : ℝ := expect P_src (fun uv => f_i (fun m => (uv m).1) * g_i (fun m => (uv m).2))
    d_energy (by linarith) hr1 enc₁ enc₂ i ≤ 1 ∧
    (∀ j : Fin k, expect P_src (fun uv => Y_i uv * R_var r j uv) =
      Real.sqrt (1 + r) * M_mat (by linarith) hr1 enc₁ enc₂ i j) ∧
    s_i ≤ r * d_energy (by linarith) hr1 enc₁ enc₂ i + (expect P_src Y_i) ^ 2 / 2 + r ^ 2 := by
  classical
  dsimp only
  set P_src := iidDist (dsbs r (by linarith) hr1) k
  set f_i : (Fin k → Bool) → ℝ := fun u => sign (enc₁ u i)
  set g_i : (Fin k → Bool) → ℝ := fun v => sign (enc₂ v i)
  set Y_i : (Fin k → Bool × Bool) → ℝ := fun uv => yVal (codeOutputMap enc₁ enc₂ uv i)
  set s_i : ℝ := expect P_src (fun uv => f_i (fun m => (uv m).1) * g_i (fun m => (uv m).2))
  -- Identify degree-1 Walsh coefficients with `E[f_i U_j]` and `E[g_i V_j]`:
  have hf_deg1 : ∀ j : Fin k, walshCoeff f_i {j} =
      expect P_src (fun uv => f_i (fun m => (uv m).1) * sign (uv j).1) := fun j => by
    rw [dsbsPow_marginal_fst (f := fun u => f_i u * sign (u j))]
    unfold walshCoeff; simp_rw [walshChar_singleton]
  have hg_deg1 : ∀ j : Fin k, walshCoeff g_i {j} =
      expect P_src (fun uv => g_i (fun m => (uv m).2) * sign (uv j).2) := fun j => by
    rw [dsbsPow_marginal_snd (g := fun v => g_i v * sign (v j))]
    unfold walshCoeff; simp_rw [walshChar_singleton]
  have hM_eq : ∀ j : Fin k, M_mat (by linarith) hr1 enc₁ enc₂ i j =
      (walshCoeff f_i {j} + walshCoeff g_i {j}) / 2 := fun j => by
    unfold M_mat; rw [hf_deg1 j, hg_deg1 j]
  have hf_parseval : ∑ S : Finset (Fin k), (walshCoeff f_i S) ^ 2 = 1 := by
    rw [← walsh_parseval f_i]
    have hsq : ∀ u, (f_i u) ^ 2 = 1 := fun u => sign_sq _
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : ((2 : ℝ) ^ k) ≠ 0 := by positivity
    field_simp [h2]
  have hg_parseval : ∑ S : Finset (Fin k), (walshCoeff g_i S) ^ 2 = 1 := by
    rw [← walsh_parseval g_i]
    have hsq : ∀ v, (g_i v) ^ 2 = 1 := fun v => sign_sq _
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : ((2 : ℝ) ^ k) ≠ 0 := by positivity
    field_simp [h2]
  -- Part 1: `d_i ≤ 1`
  have hd_le : d_energy (by linarith) hr1 enc₁ enc₂ i ≤ 1 := by
    unfold d_energy
    simp_rw [hM_eq]
    have hconv : ∀ j : Fin k, ((walshCoeff f_i {j} + walshCoeff g_i {j}) / 2) ^ 2 ≤
        ((walshCoeff f_i {j}) ^ 2 + (walshCoeff g_i {j}) ^ 2) / 2 := fun j => by
      nlinarith [sq_nonneg (walshCoeff f_i {j} - walshCoeff g_i {j})]
    refine le_trans (Finset.sum_le_sum fun j _ => hconv j) ?_
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    have hsub_f : ∑ j : Fin k, (walshCoeff f_i {j}) ^ 2 ≤ ∑ S : Finset (Fin k), (walshCoeff f_i S) ^ 2 := by
      have hinj : Function.Injective (fun j : Fin k => ({j} : Finset (Fin k))) :=
        fun a b h => Finset.singleton_inj.mp h
      rw [← Finset.sum_image (f := fun S => (walshCoeff f_i S) ^ 2) (fun a _ b _ h => hinj h)]
      exact Finset.sum_le_univ_sum_of_nonneg (fun S => sq_nonneg _)
    have hsub_g : ∑ j : Fin k, (walshCoeff g_i {j}) ^ 2 ≤ ∑ S : Finset (Fin k), (walshCoeff g_i S) ^ 2 := by
      have hinj : Function.Injective (fun j : Fin k => ({j} : Finset (Fin k))) :=
        fun a b h => Finset.singleton_inj.mp h
      rw [← Finset.sum_image (f := fun S => (walshCoeff g_i S) ^ 2) (fun a _ b _ h => hinj h)]
      exact Finset.sum_le_univ_sum_of_nonneg (fun S => sq_nonneg _)
    linarith [hf_parseval, hg_parseval]
  -- Part 2: `E[Y_i R_j] = √(1+r) M_{ij}`
  have hYR : ∀ j : Fin k, expect P_src (fun uv => Y_i uv * R_var r j uv) =
      Real.sqrt (1 + r) * M_mat (by linarith) hr1 enc₁ enc₂ i j := by
    intro j
    have hYi_eq : ∀ uv, Y_i uv = (f_i (fun m => (uv m).1) + g_i (fun m => (uv m).2)) / Real.sqrt 2 :=
      fun uv => yVal_addFin3 _ _
    -- Cross moments: `E[f_i V_j] = r * E[f_i U_j]` and `E[g_i U_j] = r * E[g_i V_j]`:
    have hfV : expect P_src (fun uv => f_i (fun m => (uv m).1) * sign (uv j).2) =
        r * walshCoeff f_i {j} := by
      have hexp : ∀ uv : Fin k → Bool × Bool,
          f_i (fun m => (uv m).1) * sign (uv j).2 =
          ∑ S : Finset (Fin k), walshCoeff f_i S *
            (walshChar S (fun m => (uv m).1) * walshChar {j} (fun m => (uv m).2)) := by
        intro uv
        rw [walsh_expansion f_i (fun m => (uv m).1), Finset.sum_mul, walshChar_singleton]
        refine Finset.sum_congr rfl fun S _ => by ring
      simp_rw [hexp]
      unfold expect
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ S : Finset (Fin k),
          ∑ uv : Fin k → Bool × Bool, P_src.pmf uv *
            (walshCoeff f_i S * (walshChar S (fun m => (uv m).1) * walshChar {j} (fun m => (uv m).2))) =
          if S = {j} then r * walshCoeff f_i {j} else 0 := by
        intro S
        have hpull : (∑ uv : Fin k → Bool × Bool, P_src.pmf uv *
            (walshCoeff f_i S * (walshChar S (fun m => (uv m).1) * walshChar {j} (fun m => (uv m).2)))) =
            walshCoeff f_i S * expect P_src (fun uv => walshChar S (fun m => (uv m).1) *
              walshChar {j} (fun m => (uv m).2)) := by
          unfold expect; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun uv _ => by ring
        rw [hpull, dsbsPow_walsh_cross (by linarith) hr1 S {j}]
        split_ifs with h
        · subst h; simp [mul_comm]
        · ring
      simp_rw [hterm]
      rw [Finset.sum_eq_single {j}]
      · simp
      · intro S _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hgU : expect P_src (fun uv => g_i (fun m => (uv m).2) * sign (uv j).1) =
        r * walshCoeff g_i {j} := by
      have hexp : ∀ uv : Fin k → Bool × Bool,
          g_i (fun m => (uv m).2) * sign (uv j).1 =
          ∑ T : Finset (Fin k), walshCoeff g_i T *
            (walshChar {j} (fun m => (uv m).1) * walshChar T (fun m => (uv m).2)) := by
        intro uv
        rw [walsh_expansion g_i (fun m => (uv m).2), Finset.sum_mul, walshChar_singleton]
        refine Finset.sum_congr rfl fun T _ => by ring
      simp_rw [hexp]
      unfold expect
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ T : Finset (Fin k),
          ∑ uv : Fin k → Bool × Bool, P_src.pmf uv *
            (walshCoeff g_i T * (walshChar {j} (fun m => (uv m).1) * walshChar T (fun m => (uv m).2))) =
          if {j} = T then r * walshCoeff g_i {j} else 0 := by
        intro T
        have hpull : (∑ uv : Fin k → Bool × Bool, P_src.pmf uv *
            (walshCoeff g_i T * (walshChar {j} (fun m => (uv m).1) * walshChar T (fun m => (uv m).2)))) =
            walshCoeff g_i T * expect P_src (fun uv => walshChar {j} (fun m => (uv m).1) *
              walshChar T (fun m => (uv m).2)) := by
          unfold expect; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun uv _ => by ring
        rw [hpull, dsbsPow_walsh_cross (by linarith) hr1 {j} T]
        split_ifs with h
        · subst h; simp [mul_comm]
        · ring
      simp_rw [hterm]
      rw [Finset.sum_eq_single {j}]
      · simp
      · intro T _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hden : Real.sqrt 2 * Real.sqrt (2 * (1 + r)) = 2 * Real.sqrt (1 + r) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
    have hprod_eq : ∀ uv, Y_i uv * R_var r j uv =
        (1 / (2 * Real.sqrt (1 + r))) *
          (f_i (fun m => (uv m).1) * sign (uv j).1 + f_i (fun m => (uv m).1) * sign (uv j).2 +
           g_i (fun m => (uv m).2) * sign (uv j).1 + g_i (fun m => (uv m).2) * sign (uv j).2) := by
      intro uv
      rw [hYi_eq uv]
      unfold R_var
      calc (f_i (fun m => (uv m).1) + g_i (fun m => (uv m).2)) / Real.sqrt 2 *
              ((sign (uv j).1 + sign (uv j).2) / Real.sqrt (2 * (1 + r)))
          = ((f_i (fun m => (uv m).1) + g_i (fun m => (uv m).2)) * (sign (uv j).1 + sign (uv j).2)) /
              (Real.sqrt 2 * Real.sqrt (2 * (1 + r))) := by ring
        _ = _ := by rw [hden]; ring
    simp_rw [hprod_eq]
    rw [expect_smul, expect_add, expect_add, expect_add, ← hf_deg1 j, hfV, hgU, ← hg_deg1 j, hM_eq j]
    have h1r : 0 < 1 + r := by linarith
    have hne : Real.sqrt (1 + r) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1r)
    field_simp [hne]
    rw [Real.sq_sqrt (le_of_lt h1r)]
    ring
  -- Part 3: `s_i ≤ r * d_i + (E[Y_i])² / 2 + r²`
  have hs_le : s_i ≤ r * d_energy (by linarith) hr1 enc₁ enc₂ i + (expect P_src Y_i) ^ 2 / 2 + r ^ 2 := by
    have hs_walsh : s_i = ∑ S : Finset (Fin k), r ^ S.card * walshCoeff f_i S * walshCoeff g_i S := by
      unfold s_i
      have hexp : ∀ uv : Fin k → Bool × Bool,
          f_i (fun m => (uv m).1) * g_i (fun m => (uv m).2) =
          ∑ S : Finset (Fin k), ∑ T : Finset (Fin k),
            walshCoeff f_i S * walshCoeff g_i T *
              (walshChar S (fun m => (uv m).1) * walshChar T (fun m => (uv m).2)) := by
        intro uv
        rw [walsh_expansion f_i (fun m => (uv m).1), walsh_expansion g_i (fun m => (uv m).2),
          Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => by ring
      simp_rw [hexp]
      unfold expect
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_comm]
      have hterm : ∀ T : Finset (Fin k),
          ∑ uv : Fin k → Bool × Bool, P_src.pmf uv *
            (walshCoeff f_i S * walshCoeff g_i T *
              (walshChar S (fun m => (uv m).1) * walshChar T (fun m => (uv m).2))) =
          if S = T then r ^ S.card * walshCoeff f_i S * walshCoeff g_i S else 0 := by
        intro T
        have hpull : (∑ uv : Fin k → Bool × Bool, P_src.pmf uv *
            (walshCoeff f_i S * walshCoeff g_i T *
              (walshChar S (fun m => (uv m).1) * walshChar T (fun m => (uv m).2)))) =
            walshCoeff f_i S * walshCoeff g_i T *
              expect P_src (fun uv => walshChar S (fun m => (uv m).1) *
                walshChar T (fun m => (uv m).2)) := by
          unfold expect; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun uv _ => by ring
        rw [hpull, dsbsPow_walsh_cross (by linarith) hr1 S T]
        split_ifs with h
        · subst h; ring
        · ring
      simp_rw [hterm]
      rw [Finset.sum_eq_single S]
      · simp
      · intro T _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hs_walsh]
    -- Split sum over `S` into `S.card = 0`, `S.card = 1`, `S.card ≥ 2`:
    let S0 : Finset (Finset (Fin k)) := {∅}
    let S1 : Finset (Finset (Fin k)) := Finset.univ.image (fun j : Fin k => ({j} : Finset (Fin k)))
    let S2 : Finset (Finset (Fin k)) := Finset.univ.filter (fun S : Finset (Fin k) => 2 ≤ S.card)
    have hsplit : ∑ S : Finset (Fin k), r ^ S.card * walshCoeff f_i S * walshCoeff g_i S =
        walshCoeff f_i ∅ * walshCoeff g_i ∅ +
        r * (∑ j : Fin k, walshCoeff f_i {j} * walshCoeff g_i {j}) +
        ∑ S ∈ S2, r ^ S.card * walshCoeff f_i S * walshCoeff g_i S := by
      have hdisj01 : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]; intro S h0 h1
        simp only [S0, Finset.mem_singleton] at h0
        simp only [S1, Finset.mem_image, Finset.mem_univ, true_and] at h1
        obtain ⟨j, hj⟩ := h1
        exact Finset.singleton_ne_empty j (hj.trans h0)
      have hdisj012 : Disjoint (S0 ∪ S1) S2 := by
        rw [Finset.disjoint_left]; intro S h01 h2
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at h2
        simp only [Finset.mem_union, S0, S1, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_univ, true_and] at h01
        rcases h01 with rfl | ⟨j, rfl⟩ <;> simp at h2
      have hunion : (S0 ∪ S1) ∪ S2 = Finset.univ := by
        ext S
        simp only [Finset.mem_union, S0, S1, S2, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases h0 : S.card = 0
        · left; left; exact Finset.card_eq_zero.mp h0
        · by_cases h1 : S.card = 1
          · left; right
            obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
            exact ⟨j, rfl⟩
          · right; omega
      rw [← hunion, Finset.sum_union hdisj012, Finset.sum_union hdisj01]
      congr 1; congr 1
      · simp [S0]
      · unfold S1
        rw [Finset.sum_image (fun a _ b _ h => Finset.singleton_inj.mp h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp; ring
    rw [hsplit]
    -- Bound degree-0 term: `f̂(∅) ĝ(∅) ≤ (E[Y_i])² / 2`
    have hdeg0 : walshCoeff f_i ∅ * walshCoeff g_i ∅ ≤ (expect P_src Y_i) ^ 2 / 2 := by
      have hf0 : walshCoeff f_i ∅ = expect P_src (fun uv => f_i (fun m => (uv m).1)) := by
        rw [dsbsPow_marginal_fst]; unfold walshCoeff; simp [walshChar_empty]
      have hg0 : walshCoeff g_i ∅ = expect P_src (fun uv => g_i (fun m => (uv m).2)) := by
        rw [dsbsPow_marginal_snd]; unfold walshCoeff; simp [walshChar_empty]
      have hEY : expect P_src Y_i = (walshCoeff f_i ∅ + walshCoeff g_i ∅) / Real.sqrt 2 := by
        have hYi_eq : ∀ uv, Y_i uv = (1 / Real.sqrt 2) *
            (f_i (fun m => (uv m).1) + g_i (fun m => (uv m).2)) := fun uv => by
          rw [show Y_i uv = (f_i (fun m => (uv m).1) + g_i (fun m => (uv m).2)) / Real.sqrt 2 from
            yVal_addFin3 _ _]; ring
        rw [show Y_i = fun uv => (1 / Real.sqrt 2) *
            (f_i (fun m => (uv m).1) + g_i (fun m => (uv m).2)) from funext hYi_eq]
        rw [expect_smul, expect_add, ← hf0, ← hg0]; ring
      rw [hEY, div_pow, Real.sq_sqrt (by norm_num)]
      nlinarith [sq_nonneg (walshCoeff f_i ∅ - walshCoeff g_i ∅)]
    -- Bound degree-1 term: `r ∑ f̂({j}) ĝ({j}) ≤ r * d_i`
    have hdeg1 : r * (∑ j : Fin k, walshCoeff f_i {j} * walshCoeff g_i {j}) ≤
        r * d_energy (by linarith) hr1 enc₁ enc₂ i := by
      refine mul_le_mul_of_nonneg_left ?_ hr0
      unfold d_energy; simp_rw [hM_eq]
      refine Finset.sum_le_sum fun j _ => ?_
      nlinarith [sq_nonneg (walshCoeff f_i {j} - walshCoeff g_i {j})]
    -- Bound degree ≥ 2 term: `≤ r²`
    have hdeg2 : ∑ S ∈ S2, r ^ S.card * walshCoeff f_i S * walshCoeff g_i S ≤ r ^ 2 := by
      have hterm : ∀ S ∈ S2, r ^ S.card * walshCoeff f_i S * walshCoeff g_i S ≤
          r ^ 2 * (((walshCoeff f_i S) ^ 2 + (walshCoeff g_i S) ^ 2) / 2) := by
        intro S hS
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        have hr_pow : r ^ S.card ≤ r ^ 2 := pow_le_pow_of_le_one hr0 hr1 hS
        have hab : walshCoeff f_i S * walshCoeff g_i S ≤
            ((walshCoeff f_i S) ^ 2 + (walshCoeff g_i S) ^ 2) / 2 := by
          nlinarith [sq_nonneg (walshCoeff f_i S - walshCoeff g_i S)]
        have h1 : |walshCoeff f_i S * walshCoeff g_i S| ≤
            ((walshCoeff f_i S) ^ 2 + (walshCoeff g_i S) ^ 2) / 2 := by
          rw [abs_le]; constructor
          · nlinarith [sq_nonneg (walshCoeff f_i S + walshCoeff g_i S)]
          · exact hab
        have hnn : 0 ≤ r ^ S.card := pow_nonneg hr0 _
        calc r ^ S.card * walshCoeff f_i S * walshCoeff g_i S
            = r ^ S.card * (walshCoeff f_i S * walshCoeff g_i S) := by ring
          _ ≤ r ^ S.card * |walshCoeff f_i S * walshCoeff g_i S| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hnn
          _ ≤ r ^ 2 * |walshCoeff f_i S * walshCoeff g_i S| :=
              mul_le_mul_of_nonneg_right hr_pow (abs_nonneg _)
          _ ≤ r ^ 2 * (((walshCoeff f_i S) ^ 2 + (walshCoeff g_i S) ^ 2) / 2) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg r)
      refine le_trans (Finset.sum_le_sum hterm) ?_
      rw [← Finset.mul_sum]
      have hsum_le : ∑ S ∈ S2, ((walshCoeff f_i S) ^ 2 + (walshCoeff g_i S) ^ 2) / 2 ≤ 1 := by
        calc ∑ S ∈ S2, ((walshCoeff f_i S) ^ 2 + (walshCoeff g_i S) ^ 2) / 2
            ≤ ∑ S : Finset (Fin k), ((walshCoeff f_i S) ^ 2 + (walshCoeff g_i S) ^ 2) / 2 :=
              Finset.sum_le_univ_sum_of_nonneg (fun S => by positivity)
          _ = (∑ S, (walshCoeff f_i S) ^ 2 + ∑ S, (walshCoeff g_i S) ^ 2) / 2 := by
              rw [← Finset.sum_div, Finset.sum_add_distrib]
          _ = 1 := by rw [hf_parseval, hg_parseval]; norm_num
      nlinarith [sq_nonneg r]
    linarith
  exact ⟨hd_le, hYR, hs_le⟩

/-! ### 3. KL Divergence Chain Rule Against Product Measure `ν^n` -/

/-- Prefix of a length-`n` vector up to index `i : Fin n`. -/
def vecPrefix {α : Type*} {n : ℕ} (i : Fin n) (y : Fin n → α) : Fin i.1 → α :=
  fun m => y ⟨m.1, lt_trans m.2 i.2⟩

/-- Conditional distribution of `Y_i` given `Y^{<i} = h` (defaulting to `ν` on zero-mass histories). -/
noncomputable def condSlotDist {n : ℕ} (P_Yn : ProbDist (Fin n → Fin 3))
    (i : Fin n) (h : Fin i.1 → Fin 3) : ProbDist (Fin 3) := by
  classical
  let P_pref := P_Yn.map (vecPrefix i)
  let P_joint := P_Yn.map (fun y => (vecPrefix i y, y i))
  exact if hp : 0 < P_pref.pmf h then
    { pmf := fun a => P_joint.pmf (h, a) / P_pref.pmf h
      nonneg := fun a => div_nonneg (P_joint.nonneg (h, a)) (le_of_lt hp)
      sum_one := by
        rw [← Finset.sum_div]
        have hsum : ∑ a : Fin 3, P_joint.pmf (h, a) = P_pref.pmf h := by
          unfold P_joint P_pref ProbDist.map; dsimp only
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_eq_single (y i)]
          · simp
          · intro a _ hne; simp [hne.symm]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        rw [hsum, div_self (ne_of_gt hp)] }
  else nu

/-- Chain rule for KL divergence against the product reference measure `ν^n`:
    `D₂(P_{Y^n} ‖ ν^n) = ∑_i E_{Y^n}[D₂(P_i(Y^{<i}) ‖ ν)]`. -/
lemma klDivergence_nuPow_chain_rule {n : ℕ} (P_Yn : ProbDist (Fin n → Fin 3)) :
    klDivergence P_Yn (iidDist nu n) =
      ∑ i : Fin n, expect P_Yn (fun y => klDivergence (condSlotDist P_Yn i (vecPrefix i y)) nu) := by
  classical
  -- Both sides equal `∑_y P_Yn(y) * (∑_i log2 (P_i(y_i | y^{<i}) / ν(y_i)))`!
  -- Because `∏_i P_i(y_i | y^{<i}) = P_Yn(y)` whenever `P_Yn(y) > 0`!
  have hpref_pos : ∀ (y : Fin n → Fin 3) (i : Fin n), 0 < P_Yn.pmf y →
      0 < (P_Yn.map (vecPrefix i)).pmf (vecPrefix i y) := fun y i hy => by
    have hle : P_Yn.pmf y ≤ (P_Yn.map (vecPrefix i)).pmf (vecPrefix i y) := by
      unfold ProbDist.map; dsimp only
      refine le_trans ?_ (Finset.single_le_sum
        (fun y' _ => by split_ifs <;> [exact P_Yn.nonneg _; exact le_rfl]) (Finset.mem_univ y))
      simp
    exact lt_of_lt_of_le hy hle
  have hjoint_pos : ∀ (y : Fin n → Fin 3) (i : Fin n), 0 < P_Yn.pmf y →
      0 < (P_Yn.map (fun z => (vecPrefix i z, z i))).pmf (vecPrefix i y, y i) := fun y i hy => by
    have hle : P_Yn.pmf y ≤ (P_Yn.map (fun z => (vecPrefix i z, z i))).pmf (vecPrefix i y, y i) := by
      unfold ProbDist.map; dsimp only
      refine le_trans ?_ (Finset.single_le_sum
        (fun y' _ => by split_ifs <;> [exact P_Yn.nonneg _; exact le_rfl]) (Finset.mem_univ y))
      simp
    exact lt_of_lt_of_le hy hle
  -- Telescoping product: for `P_Yn.pmf y > 0`, `∏_i (condSlotDist P_Yn i (vecPrefix i y)).pmf (y i) = P_Yn.pmf y`:
  have htelescope : ∀ y : Fin n → Fin 3, 0 < P_Yn.pmf y →
      (∏ i : Fin n, (condSlotDist P_Yn i (vecPrefix i y)).pmf (y i)) = P_Yn.pmf y := by
    intro y hy
    -- Define `p_m := Prob(Y^{<m} = y^{<m})` for `m ≤ n`:
    let prefProb : ∀ m : ℕ, m ≤ n → ℝ := fun m hm =>
      ∑ y' : Fin n → Fin 3, if (∀ j : Fin m, y' ⟨j.1, lt_of_lt_of_le j.2 hm⟩ = y ⟨j.1, lt_of_lt_of_le j.2 hm⟩)
        then P_Yn.pmf y' else 0
    have hp_pos : ∀ (m : ℕ) (hm : m ≤ n), 0 < prefProb m hm := fun m hm => by
      have hle : P_Yn.pmf y ≤ prefProb m hm := by
        simpa using Finset.single_le_sum (f := fun y' : Fin n → Fin 3 =>
            if (∀ j : Fin m, y' ⟨j.1, lt_of_lt_of_le j.2 hm⟩ = y ⟨j.1, lt_of_lt_of_le j.2 hm⟩)
              then P_Yn.pmf y' else 0)
          (fun y' _ => by split_ifs <;> [exact P_Yn.nonneg _; exact le_rfl]) (Finset.mem_univ y)
      exact lt_of_lt_of_le hy hle
    have hfactor_eq : ∀ i : Fin n,
        (condSlotDist P_Yn i (vecPrefix i y)).pmf (y i) =
        prefProb (i.1 + 1) i.2 / prefProb i.1 (le_of_lt i.2) := by
      intro i
      unfold condSlotDist
      dsimp only
      rw [dif_pos (hpref_pos y i hy)]
      refine congrArg₂ (· / ·) ?_ ?_
      · unfold ProbDist.map prefProb; dsimp only
        refine Finset.sum_congr rfl fun y' _ => ?_
        have hiff : (vecPrefix i y', y' i) = (vecPrefix i y, y i) ↔
            ∀ j : Fin (i.1 + 1), y' ⟨j.1, lt_of_lt_of_le j.2 i.2⟩ = y ⟨j.1, lt_of_lt_of_le j.2 i.2⟩ := by
          constructor
          · intro h j
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.2) with hj | hj
            · have := congr_fun (Prod.mk.inj h).1 ⟨j.1, hj⟩
              simpa [vecPrefix] using this
            · have : (⟨j.1, lt_of_lt_of_le j.2 i.2⟩ : Fin n) = i := Fin.ext hj
              rw [this]; exact (Prod.mk.inj h).2
          · intro h
            refine Prod.ext (funext fun j => ?_) ?_
            · exact h ⟨j.1, Nat.lt_succ_of_lt j.2⟩
            · exact h ⟨i.1, Nat.lt_succ_self i.1⟩
        simp only [hiff]
      · unfold ProbDist.map prefProb; dsimp only
        refine Finset.sum_congr rfl fun y' _ => ?_
        have hiff : vecPrefix i y' = vecPrefix i y ↔
            ∀ j : Fin i.1, y' ⟨j.1, lt_of_lt_of_le j.2 (le_of_lt i.2)⟩ = y ⟨j.1, lt_of_lt_of_le j.2 (le_of_lt i.2)⟩ := by
          constructor
          · intro h j; exact congr_fun h j
          · intro h; exact funext h
        simp only [hiff]
    simp_rw [hfactor_eq]
    -- Induction on `m ≤ n`: `∏_{i < m} prefProb (i+1) / prefProb i = prefProb m`:
    have hind : ∀ (m : ℕ) (hm : m ≤ n),
        (∏ j : Fin m, prefProb (j.1 + 1) (lt_of_lt_of_le j.2 hm) /
          prefProb j.1 (le_trans (le_of_lt j.2) hm)) = prefProb m hm := by
      intro m
      induction m with
      | zero =>
        intro hm
        simp [prefProb, P_Yn.sum_one]
      | succ m ih =>
        intro hm
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hm)]
        have hpos_m : prefProb m (Nat.le_of_succ_le hm) ≠ 0 :=
          ne_of_gt (hp_pos m (Nat.le_of_succ_le hm))
        field_simp [hpos_m]
    have hfull := hind n le_rfl
    have hpn : prefProb n le_rfl = P_Yn.pmf y := by
      unfold prefProb
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hne
        have : ¬ ∀ j : Fin n, y' j = y j := fun h => hne (funext h)
        simp [this]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    rw [hfull, hpn]
  -- Now rewrite RHS by grouping `y` with the same `(vecPrefix i y, y i)`:
  have hrhs_term : ∀ i : Fin n,
      expect P_Yn (fun y => klDivergence (condSlotDist P_Yn i (vecPrefix i y)) nu) =
      ∑ y : Fin n → Fin 3, if P_Yn.pmf y ≤ 0 then 0
        else P_Yn.pmf y * log2 ((condSlotDist P_Yn i (vecPrefix i y)).pmf (y i) / nu.pmf (y i)) := by
    intro i
    -- Group LHS by `h : Fin i.1 → Fin 3` and `a : Fin 3`:
    let P_pref := P_Yn.map (vecPrefix i)
    let P_joint := P_Yn.map (fun y => (vecPrefix i y, y i))
    have hlhs : expect P_Yn (fun y => klDivergence (condSlotDist P_Yn i (vecPrefix i y)) nu) =
        ∑ h : Fin i.1 → Fin 3, P_pref.pmf h * klDivergence (condSlotDist P_Yn i h) nu := by
      rw [← expect_map P_Yn (vecPrefix i) (fun h => klDivergence (condSlotDist P_Yn i h) nu)]
      rfl
    rw [hlhs]
    have hgroup : ∀ h : Fin i.1 → Fin 3,
        P_pref.pmf h * klDivergence (condSlotDist P_Yn i h) nu =
        ∑ a : Fin 3, if P_joint.pmf (h, a) ≤ 0 then 0
          else P_joint.pmf (h, a) * log2 ((condSlotDist P_Yn i h).pmf a / nu.pmf a) := by
      intro h
      unfold klDivergence
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hp : 0 < P_pref.pmf h
      · have hpmf : (condSlotDist P_Yn i h).pmf a = P_joint.pmf (h, a) / P_pref.pmf h := by
          unfold condSlotDist; dsimp only; rw [dif_pos hp]
        by_cases hja : P_joint.pmf (h, a) ≤ 0
        · have hja0 : P_joint.pmf (h, a) = 0 := le_antisymm hja (P_joint.nonneg (h, a))
          have hcond0 : (condSlotDist P_Yn i h).pmf a ≤ 0 := by rw [hpmf, hja0, zero_div]
          simp [hja, hcond0]
        · have hjapos : 0 < P_joint.pmf (h, a) := lt_of_not_ge hja
          have hcondpos : 0 < (condSlotDist P_Yn i h).pmf a := by rw [hpmf]; exact div_pos hjapos hp
          simp only [hja, not_le.mpr hcondpos, ↓reduceIte]
          rw [hpmf]
          field_simp [ne_of_gt hp]
      · have hp0 : P_pref.pmf h = 0 := le_antisymm (le_of_not_gt hp) (P_pref.nonneg h)
        have hja0 : P_joint.pmf (h, a) = 0 := by
          have hle : P_joint.pmf (h, a) ≤ P_pref.pmf h := by
            unfold P_joint P_pref ProbDist.map; dsimp only
            refine Finset.sum_le_sum fun y _ => ?_
            by_cases h1 : vecPrefix i y = h <;> by_cases h2 : y i = a <;>
              simp [h1, h2, P_Yn.nonneg y]
          linarith [P_joint.nonneg (h, a)]
        simp [hp0, hja0]
    simp_rw [hgroup]
    rw [← Fintype.sum_prod_type (fun p : (Fin i.1 → Fin 3) × Fin 3 =>
      if P_joint.pmf p ≤ 0 then 0
      else P_joint.pmf p * log2 ((condSlotDist P_Yn i p.1).pmf p.2 / nu.pmf p.2))]
    -- Expand `P_joint.pmf (h, a)` back into `∑_y P_Yn.pmf y`:
    have hreexp : (∑ p : (Fin i.1 → Fin 3) × Fin 3,
        if P_joint.pmf p ≤ 0 then 0
        else P_joint.pmf p * log2 ((condSlotDist P_Yn i p.1).pmf p.2 / nu.pmf p.2)) =
        ∑ y : Fin n → Fin 3, if P_Yn.pmf y ≤ 0 then 0
        else P_Yn.pmf y * log2 ((condSlotDist P_Yn i (vecPrefix i y)).pmf (y i) / nu.pmf (y i)) := by
      have h1 : ∀ p : (Fin i.1 → Fin 3) × Fin 3,
          (if P_joint.pmf p ≤ 0 then 0
           else P_joint.pmf p * log2 ((condSlotDist P_Yn i p.1).pmf p.2 / nu.pmf p.2)) =
          ∑ y : Fin n → Fin 3, if (vecPrefix i y, y i) = p then
            (if P_Yn.pmf y ≤ 0 then 0
             else P_Yn.pmf y * log2 ((condSlotDist P_Yn i p.1).pmf p.2 / nu.pmf p.2))
          else 0 := by
        intro p
        by_cases hjp : P_joint.pmf p ≤ 0
        · rw [if_pos hjp]
          have hjp0 : P_joint.pmf p = 0 := le_antisymm hjp (P_joint.nonneg p)
          symm; refine Finset.sum_eq_zero fun y _ => ?_
          split_ifs with h1 h2
          · rfl
          · exfalso
            have hypos : 0 < P_Yn.pmf y := lt_of_not_ge h2
            have hle : P_Yn.pmf y ≤ P_joint.pmf p := by
              unfold P_joint ProbDist.map; dsimp only
              refine le_trans ?_ (Finset.single_le_sum
                (fun y' _ => by split_ifs <;> [exact P_Yn.nonneg _; exact le_rfl]) (Finset.mem_univ y))
              simp [h1]
            linarith
          · rfl
        · rw [if_neg hjp]
          have hsum_y : P_joint.pmf p = ∑ y : Fin n → Fin 3,
              if (vecPrefix i y, y i) = p then (if P_Yn.pmf y ≤ 0 then 0 else P_Yn.pmf y) else 0 := by
            unfold P_joint ProbDist.map; dsimp only
            refine Finset.sum_congr rfl fun y _ => ?_
            split_ifs with h1 h2
            · exact le_antisymm h2 (P_Yn.nonneg y)
            · rfl
            · rfl
          rw [hsum_y, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single (vecPrefix i y, y i)]
      · simp
      · intro p _ hne; simp [Ne.symm hne]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    exact hreexp
  simp_rw [hrhs_term]
  rw [Finset.sum_comm]
  unfold klDivergence
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : P_Yn.pmf y ≤ 0
  · simp [hy]
  · have hypos : 0 < P_Yn.pmf y := lt_of_not_ge hy
    simp only [hy, ↓reduceIte, ← Finset.mul_sum]
    congr 1
    have hlog_sum : ∑ i : Fin n, log2 ((condSlotDist P_Yn i (vecPrefix i y)).pmf (y i) / nu.pmf (y i)) =
        log2 (∏ i : Fin n, ((condSlotDist P_Yn i (vecPrefix i y)).pmf (y i) / nu.pmf (y i))) := by
      unfold log2
      rw [← Finset.sum_div, Real.log_prod]
      intro i _
      have hcond_pos : 0 < (condSlotDist P_Yn i (vecPrefix i y)).pmf (y i) := by
        unfold condSlotDist; dsimp only; rw [dif_pos (hpref_pos y i hypos)]
        exact div_pos (hjoint_pos y i hypos) (hpref_pos y i hypos)
      exact ne_of_gt (div_pos hcond_pos (nu_pos (y i)))
    rw [hlog_sum, Finset.prod_div_distrib, htelescope y hypos]
    rfl

/-! ### 4. Martingale Orthonormalization (Lemma 4, `lem:martingale`) -/

/-- Enlarged probability space `Ω := (Fin k → Bool × Bool) × (Fin n → Bool)` with independent
    fair signs `ξ^n` for martingale orthonormalization. -/
noncomputable def martSpace {r : ℝ} (hr0 : -1 ≤ r) (hr1 : r ≤ 1) (k n : ℕ) :
    ProbDist ((Fin k → Bool × Bool) × (Fin n → Bool)) :=
  (iidDist (dsbs r hr0 hr1) k).prod (iidDist ProbDist.uniform n)

/-- Conditional mean `μ_i(h)` of `Y_i` given `Y^{<i} = h`. -/
noncomputable def condMean {n : ℕ} (P_Yn : ProbDist (Fin n → Fin 3))
    (i : Fin n) (h : Fin i.1 → Fin 3) : ℝ :=
  expect (condSlotDist P_Yn i h) yVal

/-- Conditional standard deviation `σ_i(h)` of `Y_i` given `Y^{<i} = h`. -/
noncomputable def condStd {n : ℕ} (P_Yn : ProbDist (Fin n → Fin 3))
    (i : Fin n) (h : Fin i.1 → Fin 3) : ℝ :=
  Real.sqrt (expect (condSlotDist P_Yn i h) (fun a => (yVal a - condMean P_Yn i h) ^ 2))

/-- Martingale orthonormalized output `Z_i(ω)` on `Ω = (Fin k → Bool × Bool) × (Fin n → Bool)`. -/
noncomputable def Z_var {r : ℝ} (hr0 : -1 ≤ r) (hr1 : r ≤ 1) {k n : ℕ}
    (enc₁ enc₂ : (Fin k → Bool) → Fin n → Bool) (i : Fin n)
    (ω : (Fin k → Bool × Bool) × (Fin n → Bool)) : ℝ :=
  let P_Yn := (iidDist (dsbs r hr0 hr1) k).map (codeOutputMap enc₁ enc₂)
  let y := codeOutputMap enc₁ enc₂ ω.1
  let h := vecPrefix i y
  let μ := condMean P_Yn i h
  let σ := condStd P_Yn i h
  if 0 < σ then (yVal (y i) - μ) / σ else sign (ω.2 i)

/-- Cross-covariance matrix `B_{ij} = E[Z_i R_j]`. -/
noncomputable def B_mat {r : ℝ} (hr0 : -1 ≤ r) (hr1 : r ≤ 1) {k n : ℕ}
    (enc₁ enc₂ : (Fin k → Bool) → Fin n → Bool) (i : Fin n) (j : Fin k) : ℝ :=
  expect (martSpace hr0 hr1 k n) (fun ω => Z_var hr0 hr1 enc₁ enc₂ i ω * R_var r j ω.1)

/-- Elementary single-slot TV bounds for any distribution `p` on `Fin 3` vs `ν`:
    `μ² ≤ 8 TV(p, ν)²` and `μ² + (σ - 1)² ≤ 44 TV(p, ν)²`. -/
lemma slot_tv_moment_bounds (p : ProbDist (Fin 3)) :
    let μ := expect p yVal
    let v := expect p (fun a => (yVal a - μ) ^ 2)
    let σ := Real.sqrt v
    μ ^ 2 ≤ 8 * (tvDistance p nu) ^ 2 ∧
    μ ^ 2 + (σ - 1) ^ 2 ≤ 44 * (tvDistance p nu) ^ 2 := by
  dsimp only
  set μ := expect p yVal
  set v := expect p (fun a => (yVal a - μ) ^ 2)
  set σ := Real.sqrt v
  set tv := tvDistance p nu
  have htv_eq : tv = (1 / 2 : ℝ) * (|p.pmf 0 - 1 / 4| + |p.pmf 1 - 1 / 2| + |p.pmf 2 - 1 / 4|) := by
    unfold tv tvDistance nu; rw [Fin.sum_univ_three]
  have hμ_eq : μ = Real.sqrt 2 * (p.pmf 2 - p.pmf 0) := by
    unfold μ expect yVal; rw [Fin.sum_univ_three]; ring
  have hμ_abs : |μ| ≤ 2 * Real.sqrt 2 * tv := by
    rw [hμ_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    have h1 : |p.pmf 2 - p.pmf 0| = |(p.pmf 2 - 1 / 4) - (p.pmf 0 - 1 / 4)| := by ring_nf
    have h2 : |p.pmf 2 - p.pmf 0| ≤ |p.pmf 2 - 1 / 4| + |p.pmf 0 - 1 / 4| := by
      rw [h1]; exact abs_sub _ _
    have h3 : |p.pmf 2 - p.pmf 0| ≤ 2 * tv := by rw [htv_eq]; linarith [abs_nonneg (p.pmf 1 - 1 / 2)]
    nlinarith [Real.sqrt_nonneg 2]
  have hμ2_le : μ ^ 2 ≤ 8 * tv ^ 2 := by
    have h1 : μ ^ 2 = |μ| ^ 2 := (sq_abs μ).symm
    rw [h1]
    have h2 : (2 * Real.sqrt 2 * tv) ^ 2 = 8 * tv ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [← h2]
    exact pow_le_pow_left₀ (abs_nonneg μ) hμ_abs 2
  have hμ_le_sqrt2 : |μ| ≤ Real.sqrt 2 := by
    rw [hμ_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    have hsum : p.pmf 0 + p.pmf 1 + p.pmf 2 = 1 := by
      have := p.sum_one; rw [Fin.sum_univ_three] at this; exact this
    have h1 : |p.pmf 2 - p.pmf 0| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [p.nonneg 0, p.nonneg 1, p.nonneg 2]
    nlinarith [Real.sqrt_nonneg 2]
  have hμ2_le_4tv : μ ^ 2 ≤ 4 * tv := by
    have h1 : μ ^ 2 = |μ| * |μ| := by rw [← sq, sq_abs]
    rw [h1]
    have h2 : |μ| * |μ| ≤ Real.sqrt 2 * (2 * Real.sqrt 2 * tv) :=
      mul_le_mul hμ_le_sqrt2 hμ_abs (abs_nonneg μ) (Real.sqrt_nonneg 2)
    have h3 : Real.sqrt 2 * (2 * Real.sqrt 2 * tv) = 4 * tv := by
      have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    linarith
  have hEy2 : expect p (fun a => (yVal a) ^ 2) - 1 = 2 * (1 / 2 - p.pmf 1) := by
    unfold expect yVal
    rw [Fin.sum_univ_three]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsum : p.pmf 0 + p.pmf 1 + p.pmf 2 = 1 := by
      have := p.sum_one; rw [Fin.sum_univ_three] at this; exact this
    simp only [yVal, neg_sq, hsq]
    linarith
  have hv_eq : v = expect p (fun a => (yVal a) ^ 2) - μ ^ 2 := by
    have h1 : (fun a => (yVal a - μ) ^ 2) = fun a => (yVal a) ^ 2 - (2 * μ) * yVal a + μ ^ 2 := by
      funext a; ring
    unfold v
    rw [h1, expect_add, expect_sub, expect_smul, expect_const]
    ring
  have hv_nn : 0 ≤ v := expect_nonneg p (fun _ => sq_nonneg _)
  have hσ2 : σ ^ 2 = v := Real.sq_sqrt hv_nn
  have hσ_abs : |σ - 1| ≤ |v - 1| := by
    have hden : 1 ≤ σ + 1 := by linarith [Real.sqrt_nonneg v]
    have hfac : |v - 1| = |σ - 1| * (σ + 1) := by
      rw [← hσ2, show σ ^ 2 - 1 = (σ - 1) * (σ + 1) by ring, abs_mul,
        abs_of_pos (by linarith : 0 < σ + 1)]
    nlinarith [abs_nonneg (σ - 1)]
  have hv1_abs : |v - 1| ≤ 6 * tv := by
    have h1 : v - 1 = (expect p (fun a => (yVal a) ^ 2) - 1) - μ ^ 2 := by linarith
    rw [h1, hEy2]
    have h2 : |2 * (1 / 2 - p.pmf 1)| ≤ 2 * tv := by
      have hsum : p.pmf 0 + p.pmf 1 + p.pmf 2 = 1 := by
        have := p.sum_one; rw [Fin.sum_univ_three] at this; exact this
      have hbal : p.pmf 1 - 1 / 2 = -((p.pmf 0 - 1 / 4) + (p.pmf 2 - 1 / 4)) := by linarith
      have habs : |p.pmf 1 - 1 / 2| ≤ |p.pmf 0 - 1 / 4| + |p.pmf 2 - 1 / 4| := by
        rw [hbal, abs_neg]; exact abs_add_le _ _
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm, htv_eq]
      linarith
    have h3 : |2 * (1 / 2 - p.pmf 1) - μ ^ 2| ≤ |2 * (1 / 2 - p.pmf 1)| + |μ ^ 2| := abs_sub _ _
    rw [abs_of_nonneg (sq_nonneg μ)] at h3
    linarith
  have hσ2_le : (σ - 1) ^ 2 ≤ 36 * tv ^ 2 := by
    have h1 : |σ - 1| ≤ 6 * tv := le_trans hσ_abs hv1_abs
    have h2 : (σ - 1) ^ 2 = |σ - 1| ^ 2 := (sq_abs _).symm
    rw [h2, show 36 * tv ^ 2 = (6 * tv) ^ 2 by ring]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  exact ⟨hμ2_le, by linarith⟩

/-- Helper: Bessel's inequality for any finite orthonormal family `{e_i}` in `L²(P)`. -/
lemma bessel_finite {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] (P : ProbDist Ω)
    (e : ι → Ω → ℝ) (horth : ∀ i j, expect P (fun ω => e i ω * e j ω) = if i = j then 1 else 0)
    (f : Ω → ℝ) :
    ∑ i : ι, (expect P (fun ω => f ω * e i ω)) ^ 2 ≤ expect P (fun ω => (f ω) ^ 2) := by
  let c : ι → ℝ := fun i => expect P (fun ω => f ω * e i ω)
  have hnn : 0 ≤ expect P (fun ω => (f ω - ∑ i : ι, c i * e i ω) ^ 2) :=
    expect_nonneg P (fun _ => sq_nonneg _)
  have hexp : expect P (fun ω => (f ω - ∑ i : ι, c i * e i ω) ^ 2) =
      expect P (fun ω => (f ω) ^ 2) - ∑ i : ι, (c i) ^ 2 := by
    have h1 : ∀ ω, (f ω - ∑ i : ι, c i * e i ω) ^ 2 =
        (f ω) ^ 2 - 2 * ∑ i : ι, c i * (f ω * e i ω) +
        ∑ i : ι, ∑ j : ι, c i * c j * (e i ω * e j ω) := by
      intro ω
      rw [sub_sq, show (∑ i : ι, c i * e i ω) ^ 2 = (∑ i : ι, c i * e i ω) * (∑ j : ι, c j * e j ω) from sq _,
        Finset.sum_mul_sum]
      congr 1; congr 1
      · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    rw [expect_add, expect_sub, expect_smul]
    have hsum1 : expect P (fun ω => ∑ i : ι, c i * (f ω * e i ω)) = ∑ i : ι, (c i) ^ 2 := by
      unfold expect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (∑ ω : Ω, P.pmf ω * (c i * (f ω * e i ω))) = c i * expect P (fun ω => f ω * e i ω) := by
        unfold expect; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
      rw [this]; dsimp only [c]; ring
    have hsum2 : expect P (fun ω => ∑ i : ι, ∑ j : ι, c i * c j * (e i ω * e j ω)) =
        ∑ i : ι, (c i) ^ 2 := by
      unfold expect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      have hinner : ∀ j : ι,
          ∑ ω : Ω, P.pmf ω * (c i * c j * (e i ω * e j ω)) =
          if i = j then (c i) ^ 2 else 0 := by
        intro j
        have : (∑ ω : Ω, P.pmf ω * (c i * c j * (e i ω * e j ω))) =
            c i * c j * expect P (fun ω => e i ω * e j ω) := by
          unfold expect; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
        rw [this, horth i j]
        split_ifs with h
        · subst h; ring
        · ring
      simp_rw [hinner]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hne; simp [Ne.symm hne]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    rw [hsum1, hsum2]; ring
  linarith

/-- Orthonormality of `{Z_i}` in `L²(martSpace)`. -/
lemma Z_var_orthonormal {r : ℝ} (hr0 : -1 ≤ r) (hr1 : r ≤ 1) {k n : ℕ}
    (enc₁ enc₂ : (Fin k → Bool) → Fin n → Bool) (i₁ i₂ : Fin n) :
    expect (martSpace hr0 hr1 k n) (fun ω => Z_var hr0 hr1 enc₁ enc₂ i₁ ω * Z_var hr0 hr1 enc₁ enc₂ i₂ ω) =
      if i₁ = i₂ then 1 else 0 := by
  classical
  set P_src := iidDist (dsbs r hr0 hr1) k
  set P_Yn := P_src.map (codeOutputMap enc₁ enc₂)
  set P_xi := iidDist (ProbDist.uniform : ProbDist Bool) n
  -- Helper: conditional expectation of `Z_i` given `(Y^{<i}, ξ^{<i})` is `0`, and of `Z_i²` is `1`.
  -- For `i₁ = i₂ = i`:
  by_cases heq : i₁ = i₂
  · subst heq
    rw [if_pos rfl]
    -- `E[Z_i²] = E_{Y^n, ξ^n}[Z_i²]`:
    have hfactor : expect (martSpace hr0 hr1 k n) (fun ω => (Z_var hr0 hr1 enc₁ enc₂ i₁ ω) ^ 2) =
        expect P_Yn (fun y =>
          let h := vecPrefix i₁ y
          if 0 < condStd P_Yn i₁ h then ((yVal (y i₁) - condMean P_Yn i₁ h) / condStd P_Yn i₁ h) ^ 2
          else 1) := by
      unfold expect martSpace ProbDist.prod
      rw [Fintype.sum_prod_type]
      have h1 : ∀ uv : Fin k → Bool × Bool,
          (∑ ξ : Fin n → Bool, P_src.pmf uv * P_xi.pmf ξ * (Z_var hr0 hr1 enc₁ enc₂ i₁ (uv, ξ)) ^ 2) =
          P_src.pmf uv * (let y := codeOutputMap enc₁ enc₂ uv; let h := vecPrefix i₁ y;
            if 0 < condStd P_Yn i₁ h then ((yVal (y i₁) - condMean P_Yn i₁ h) / condStd P_Yn i₁ h) ^ 2
            else 1) := by
        intro uv
        dsimp only [Z_var]
        split_ifs with hσ
        · change (∑ ξ : Fin n → Bool, P_src.pmf uv * P_xi.pmf ξ *
              ((yVal (codeOutputMap enc₁ enc₂ uv i₁) - condMean P_Yn i₁ (vecPrefix i₁ (codeOutputMap enc₁ enc₂ uv))) /
                condStd P_Yn i₁ (vecPrefix i₁ (codeOutputMap enc₁ enc₂ uv))) ^ 2) = _
          have : ∀ ξ : Fin n → Bool, P_src.pmf uv * P_xi.pmf ξ *
              ((yVal (codeOutputMap enc₁ enc₂ uv i₁) - condMean P_Yn i₁ (vecPrefix i₁ (codeOutputMap enc₁ enc₂ uv))) /
                condStd P_Yn i₁ (vecPrefix i₁ (codeOutputMap enc₁ enc₂ uv))) ^ 2 =
              P_xi.pmf ξ * (P_src.pmf uv *
              ((yVal (codeOutputMap enc₁ enc₂ uv i₁) - condMean P_Yn i₁ (vecPrefix i₁ (codeOutputMap enc₁ enc₂ uv))) /
                condStd P_Yn i₁ (vecPrefix i₁ (codeOutputMap enc₁ enc₂ uv))) ^ 2) := fun _ => by ring
          simp_rw [this, ← Finset.sum_mul, P_xi.sum_one, one_mul]
        · simp_rw [sign_sq, mul_one, ← Finset.mul_sum, P_xi.sum_one, mul_one]
      change (∑ uv : Fin k → Bool × Bool, ∑ ξ : Fin n → Bool,
        P_src.pmf uv * P_xi.pmf ξ * (Z_var hr0 hr1 enc₁ enc₂ i₁ (uv, ξ)) ^ 2) = _
      simp_rw [h1]
      change expect P_src (fun uv =>
        if 0 < condStd P_Yn i₁ (vecPrefix i₁ (codeOutputMap enc₁ enc₂ uv)) then
          ((yVal (codeOutputMap enc₁ enc₂ uv i₁) - condMean P_Yn i₁ (vecPrefix i₁ (codeOutputMap enc₁ enc₂ uv))) /
            condStd P_Yn i₁ (vecPrefix i₁ (codeOutputMap enc₁ enc₂ uv))) ^ 2 else 1) = _
      rw [← expect_map P_src (codeOutputMap enc₁ enc₂)
        (fun y => if 0 < condStd P_Yn i₁ (vecPrefix i₁ y) then
          ((yVal (y i₁) - condMean P_Yn i₁ (vecPrefix i₁ y)) / condStd P_Yn i₁ (vecPrefix i₁ y)) ^ 2 else 1)]
      rfl
    have hsq_eq : (fun ω => Z_var hr0 hr1 enc₁ enc₂ i₁ ω * Z_var hr0 hr1 enc₁ enc₂ i₁ ω) =
        fun ω => (Z_var hr0 hr1 enc₁ enc₂ i₁ ω) ^ 2 := funext fun ω => (sq _).symm
    rw [hsq_eq, hfactor]
    -- Group by `h = vecPrefix i₁ y`:
    let P_pref := P_Yn.map (vecPrefix i₁)
    let P_joint := P_Yn.map (fun y => (vecPrefix i₁ y, y i₁))
    rw [← expect_map P_Yn (fun y => (vecPrefix i₁ y, y i₁))
      (fun p => if 0 < condStd P_Yn i₁ p.1 then ((yVal p.2 - condMean P_Yn i₁ p.1) / condStd P_Yn i₁ p.1) ^ 2 else 1)]
    unfold expect
    rw [Fintype.sum_prod_type]
    have hinner : ∀ h : Fin i₁.1 → Fin 3,
        (∑ a : Fin 3, P_joint.pmf (h, a) *
          (if 0 < condStd P_Yn i₁ h then ((yVal a - condMean P_Yn i₁ h) / condStd P_Yn i₁ h) ^ 2 else 1)) =
        P_pref.pmf h := by
      intro h
      have hsum_j : ∑ a : Fin 3, P_joint.pmf (h, a) = P_pref.pmf h := by
        unfold P_joint P_pref ProbDist.map; dsimp only
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single (y i₁)]
        · simp
        · intro a _ hne; simp [hne.symm]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      by_cases hσ : 0 < condStd P_Yn i₁ h
      · simp only [hσ, ↓reduceIte]
        by_cases hp : 0 < P_pref.pmf h
        · have hv_eq : expect (condSlotDist P_Yn i₁ h) (fun a => (yVal a - condMean P_Yn i₁ h) ^ 2) =
              (condStd P_Yn i₁ h) ^ 2 := by
            unfold condStd
            exact (Real.sq_sqrt (expect_nonneg _ (fun _ => sq_nonneg _))).symm
          have hcond_pmf : ∀ a : Fin 3, P_joint.pmf (h, a) =
              P_pref.pmf h * (condSlotDist P_Yn i₁ h).pmf a := fun a => by
            unfold condSlotDist; dsimp only [P_pref, P_joint] at hp ⊢; rw [dif_pos hp]; field_simp [ne_of_gt hp]
          simp_rw [hcond_pmf, div_pow]
          have hpull : (∑ a : Fin 3, P_pref.pmf h * (condSlotDist P_Yn i₁ h).pmf a *
              ((yVal a - condMean P_Yn i₁ h) ^ 2 / condStd P_Yn i₁ h ^ 2)) =
              P_pref.pmf h * (expect (condSlotDist P_Yn i₁ h) (fun a => (yVal a - condMean P_Yn i₁ h) ^ 2) /
                condStd P_Yn i₁ h ^ 2) := by
            unfold expect; rw [Finset.sum_div, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
          rw [hpull, hv_eq, div_self (ne_of_gt (sq_pos_of_pos hσ)), mul_one]
        · have hp0 : P_pref.pmf h = 0 := le_antisymm (le_of_not_gt hp) (P_pref.nonneg h)
          have hja0 : ∀ a : Fin 3, P_joint.pmf (h, a) = 0 := fun a => by
            have hle : P_joint.pmf (h, a) ≤ P_pref.pmf h := by
              rw [← hsum_j]; exact Finset.single_le_sum (fun x _ => P_joint.nonneg (h, x)) (Finset.mem_univ a)
            linarith [P_joint.nonneg (h, a)]
          simp [hp0, hja0]
      · simp only [hσ, ↓reduceIte, mul_one, hsum_j]
    change (∑ h : Fin i₁.1 → Fin 3, ∑ a : Fin 3, P_joint.pmf (h, a) *
      (if 0 < condStd P_Yn i₁ h then ((yVal a - condMean P_Yn i₁ h) / condStd P_Yn i₁ h) ^ 2 else 1)) = 1
    simp_rw [hinner]
    exact P_pref.sum_one
  · -- Case `i₁ ≠ i₂`: WLOG `i₁ < i₂` (by commutativity of multiplication).
    rw [if_neg heq]
    suffices hlt : ∀ (a b : Fin n), a.1 < b.1 →
        expect (martSpace hr0 hr1 k n) (fun ω => Z_var hr0 hr1 enc₁ enc₂ a ω * Z_var hr0 hr1 enc₁ enc₂ b ω) = 0 by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne heq) with h | h
      · exact hlt i₁ i₂ h
      · have hcomm : (fun ω => Z_var hr0 hr1 enc₁ enc₂ i₁ ω * Z_var hr0 hr1 enc₁ enc₂ i₂ ω) =
            fun ω => Z_var hr0 hr1 enc₁ enc₂ i₂ ω * Z_var hr0 hr1 enc₁ enc₂ i₁ ω :=
          funext fun ω => mul_comm _ _
        rw [hcomm]; exact hlt i₂ i₁ h
    intro a b hab
    have hne_ab : a ≠ b := fun h => by rw [h] at hab; exact lt_irrefl _ hab
    -- First sum over `ξ`: note `Z_a` only depends on `(Y^{≤a}, ξ_a)` (and `a < b`),
    -- while `Z_b` depends on `(Y^{≤b}, ξ_b)`.
    -- If `σ_b(Y^{<b}) = 0`, `Z_b = sign(ξ_b)` has mean `0` independently of `(Y^n, ξ_a)`!
    -- If `σ_b(Y^{<b}) > 0`, `Z_b = (Y_b - μ_b)/σ_b` has conditional mean `0` given `Y^{<b}`, while `Z_a` is a function of `(Y^{<b}, ξ_a)`!
    -- Let's evaluate the `ξ`-sum first:
    -- For fixed `y`, `E_ξ[Z_a(uv, ξ) * Z_b(uv, ξ)]`:
    -- If `σ_b(y^{<b}) = 0`: `E_ξ[Z_a(uv, ξ) * sign(ξ_b)] = E_ξ[Z_a(uv, ξ)] * E_ξ[sign(ξ_b)] = 0`!
    -- If `σ_b(y^{<b}) > 0`: `Z_b` doesn't depend on `ξ`, and `E_ξ[Z_a(uv, ξ)]` depends ONLY on `y^{<b}` (since `a < b`)!
    have hxi_sum : ∀ uv : Fin k → Bool × Bool,
        (∑ ξ : Fin n → Bool, P_xi.pmf ξ * (Z_var hr0 hr1 enc₁ enc₂ a (uv, ξ) * Z_var hr0 hr1 enc₁ enc₂ b (uv, ξ))) =
        (let y := codeOutputMap enc₁ enc₂ uv
         let ha := vecPrefix a y
         let hb := vecPrefix b y
         if 0 < condStd P_Yn b hb then
           (if 0 < condStd P_Yn a ha then (yVal (y a) - condMean P_Yn a ha) / condStd P_Yn a ha else 0) *
           ((yVal (y b) - condMean P_Yn b hb) / condStd P_Yn b hb)
         else 0) := by
      intro uv
      dsimp only [Z_var]
      set y := codeOutputMap enc₁ enc₂ uv
      set ha := vecPrefix a y
      set hb := vecPrefix b y
      have hsign_zero : ∀ idx : Fin n, expect P_xi (fun ξ => sign (ξ idx)) = 0 := fun idx => by
        unfold expect P_xi iidDist ProbDist.uniform
        let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
          { toFun := fun ξ => Function.update ξ idx (!(ξ idx))
            invFun := fun ξ => Function.update ξ idx (!(ξ idx))
            left_inv := fun ξ => by ext j; by_cases hj : j = idx <;> simp [hj]
            right_inv := fun ξ => by ext j; by_cases hj : j = idx <;> simp [hj] }
        have hsum_eq : (∑ ξ : Fin n → Bool, (∏ _j : Fin n, (1 : ℝ) / (Fintype.card Bool : ℝ)) * sign (ξ idx)) =
            ∑ ξ : Fin n → Bool, (∏ _j : Fin n, (1 : ℝ) / (Fintype.card Bool : ℝ)) * sign (flip ξ idx) :=
          (Fintype.sum_equiv flip _ _ (fun _ => rfl)).symm
        have hneg : ∀ ξ : Fin n → Bool,
            (∏ _j : Fin n, (1 : ℝ) / (Fintype.card Bool : ℝ)) * sign (flip ξ idx) =
            -((∏ _j : Fin n, (1 : ℝ) / (Fintype.card Bool : ℝ)) * sign (ξ idx)) := fun ξ => by
          simp [flip, sign_neg_bool]
        simp_rw [hneg, Finset.sum_neg_distrib] at hsum_eq
        linarith
      have hsign_pair_zero : expect P_xi (fun ξ => sign (ξ a) * sign (ξ b)) = 0 := by
        unfold expect P_xi iidDist ProbDist.uniform
        let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
          { toFun := fun ξ => Function.update ξ b (!(ξ b))
            invFun := fun ξ => Function.update ξ b (!(ξ b))
            left_inv := fun ξ => by ext j; by_cases hj : j = b <;> simp [hj]
            right_inv := fun ξ => by ext j; by_cases hj : j = b <;> simp [hj] }
        have hsum_eq : (∑ ξ : Fin n → Bool, (∏ _j : Fin n, (1 : ℝ) / (Fintype.card Bool : ℝ)) * (sign (ξ a) * sign (ξ b))) =
            ∑ ξ : Fin n → Bool, (∏ _j : Fin n, (1 : ℝ) / (Fintype.card Bool : ℝ)) * (sign (flip ξ a) * sign (flip ξ b)) :=
          (Fintype.sum_equiv flip _ _ (fun _ => rfl)).symm
        have hneg : ∀ ξ : Fin n → Bool,
            (∏ _j : Fin n, (1 : ℝ) / (Fintype.card Bool : ℝ)) * (sign (flip ξ a) * sign (flip ξ b)) =
            -((∏ _j : Fin n, (1 : ℝ) / (Fintype.card Bool : ℝ)) * (sign (ξ a) * sign (ξ b))) := fun ξ => by
          simp [flip, hne_ab, sign_neg_bool]
        simp_rw [hneg, Finset.sum_neg_distrib] at hsum_eq
        linarith
      split_ifs with hσa hσb
      · rw [← Finset.sum_mul, P_xi.sum_one, one_mul]
      · have : (∑ ξ : Fin n → Bool, P_xi.pmf ξ * (((yVal (y a) - condMean P_Yn a ha) / condStd P_Yn a ha) * sign (ξ b))) =
            ((yVal (y a) - condMean P_Yn a ha) / condStd P_Yn a ha) * expect P_xi (fun ξ => sign (ξ b)) := by
          unfold expect; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ => by ring
        rw [this, hsign_zero b, mul_zero]
      · have : (∑ ξ : Fin n → Bool, P_xi.pmf ξ * (sign (ξ a) * ((yVal (y b) - condMean P_Yn b hb) / condStd P_Yn b hb))) =
            expect P_xi (fun ξ => sign (ξ a)) * ((yVal (y b) - condMean P_Yn b hb) / condStd P_Yn b hb) := by
          unfold expect; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ξ _ => by ring
        rw [this, hsign_zero a, zero_mul]
      · exact hsign_pair_zero
    -- Now sum over `uv` and push forward to `(vecPrefix b y, y b)`:
    unfold expect martSpace ProbDist.prod
    rw [Fintype.sum_prod_type]
    have hpull : ∀ uv : Fin k → Bool × Bool,
        ∑ ξ : Fin n → Bool, P_src.pmf uv * P_xi.pmf ξ *
          (Z_var hr0 hr1 enc₁ enc₂ a (uv, ξ) * Z_var hr0 hr1 enc₁ enc₂ b (uv, ξ)) =
        P_src.pmf uv * ∑ ξ : Fin n → Bool, P_xi.pmf ξ *
          (Z_var hr0 hr1 enc₁ enc₂ a (uv, ξ) * Z_var hr0 hr1 enc₁ enc₂ b (uv, ξ)) := fun uv => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ => by ring
    change (∑ uv : Fin k → Bool × Bool, ∑ ξ : Fin n → Bool,
      P_src.pmf uv * P_xi.pmf ξ * (Z_var hr0 hr1 enc₁ enc₂ a (uv, ξ) * Z_var hr0 hr1 enc₁ enc₂ b (uv, ξ))) = 0
    simp_rw [hpull, hxi_sum]
    -- Define `g(hb)` (function of `hb : Fin b.1 → Fin 3` only, since `a.1 < b.1`):
    let g : (Fin b.1 → Fin 3) → ℝ := fun hb =>
      let ha : Fin a.1 → Fin 3 := fun m => hb ⟨m.1, lt_trans m.2 hab⟩
      if 0 < condStd P_Yn a ha then (yVal (hb ⟨a.1, hab⟩) - condMean P_Yn a ha) / condStd P_Yn a ha else 0
    have hg_eq : ∀ y : Fin n → Fin 3,
        (if 0 < condStd P_Yn a (vecPrefix a y) then
          (yVal (y a) - condMean P_Yn a (vecPrefix a y)) / condStd P_Yn a (vecPrefix a y) else 0) =
        g (vecPrefix b y) := fun y => rfl
    change expect P_src (fun uv =>
        let y := codeOutputMap enc₁ enc₂ uv
        if 0 < condStd P_Yn b (vecPrefix b y) then
          g (vecPrefix b y) * ((yVal (y b) - condMean P_Yn b (vecPrefix b y)) / condStd P_Yn b (vecPrefix b y))
        else 0) = 0
    rw [← expect_map P_src (codeOutputMap enc₁ enc₂)
      (fun y => if 0 < condStd P_Yn b (vecPrefix b y) then
        g (vecPrefix b y) * ((yVal (y b) - condMean P_Yn b (vecPrefix b y)) / condStd P_Yn b (vecPrefix b y))
        else 0)]
    let P_pref := P_Yn.map (vecPrefix b)
    let P_joint := P_Yn.map (fun y => (vecPrefix b y, y b))
    rw [← expect_map P_Yn (fun y => (vecPrefix b y, y b))
      (fun p => if 0 < condStd P_Yn b p.1 then
        g p.1 * ((yVal p.2 - condMean P_Yn b p.1) / condStd P_Yn b p.1) else 0)]
    unfold expect
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun hb _ => ?_
    by_cases hσb : 0 < condStd P_Yn b hb
    · simp only [hσb, ↓reduceIte]
      change (∑ c : Fin 3, P_joint.pmf (hb, c) * (g hb * ((yVal c - condMean P_Yn b hb) / condStd P_Yn b hb))) = 0
      by_cases hp : 0 < P_pref.pmf hb
      · have hcond_pmf : ∀ c : Fin 3, P_joint.pmf (hb, c) =
            P_pref.pmf hb * (condSlotDist P_Yn b hb).pmf c := fun c => by
          unfold condSlotDist; dsimp only [P_pref, P_joint] at hp ⊢; rw [dif_pos hp]; field_simp [ne_of_gt hp]
        simp_rw [hcond_pmf]
        have hpull2 : (∑ c : Fin 3, P_pref.pmf hb * (condSlotDist P_Yn b hb).pmf c *
            (g hb * ((yVal c - condMean P_Yn b hb) / condStd P_Yn b hb))) =
            P_pref.pmf hb * g hb / condStd P_Yn b hb *
              expect (condSlotDist P_Yn b hb) (fun c => yVal c - condMean P_Yn b hb) := by
          unfold expect; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
        rw [hpull2, expect_sub, expect_const]
        unfold condMean; ring
      · have hp0 : P_pref.pmf hb = 0 := le_antisymm (le_of_not_gt hp) (P_pref.nonneg hb)
        have hsum_j : ∑ c : Fin 3, P_joint.pmf (hb, c) = P_pref.pmf hb := by
          unfold P_joint P_pref ProbDist.map; dsimp only
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_eq_single (y b)]
          · simp
          · intro c _ hne; simp [hne.symm]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        have hja0 : ∀ c : Fin 3, P_joint.pmf (hb, c) = 0 := fun c => by
          have hle : P_joint.pmf (hb, c) ≤ P_pref.pmf hb := by
            rw [← hsum_j]; exact Finset.single_le_sum (fun x _ => P_joint.nonneg (hb, x)) (Finset.mem_univ c)
          linarith [P_joint.nonneg (hb, c)]
        simp [hja0]
    · simp [hσb]

set_option maxHeartbeats 800000 in
/-- **Lemma 4 (`lem:martingale`)**: Martingale orthonormalization and contraction approximation. -/
theorem martingale_orthonormal {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 20) {k n : ℕ} (hn : 0 < n)
    (enc₁ enc₂ : (Fin k → Bool) → Fin n → Bool)
    (dec : (Fin n → Fin 3) → (Fin k → Bool) × (Fin k → Bool))
    (hx_lo : x0 r - r ^ 3 ≤ (k : ℝ) / (n : ℝ))
    (heps : 1 / (n : ℝ) + 2 * ((k : ℝ) / (n : ℝ)) *
      jsccError (dsbs r (by linarith [hr0]) (by linarith [hr1])) bac k n enc₁ enc₂ dec ≤ r ^ 3) :
    let P_src := iidDist (dsbs r (by linarith [hr0]) (by linarith [hr1])) k
    let P_Yn := P_src.map (codeOutputMap enc₁ enc₂)
    let P_Ω := martSpace (by linarith [hr0] : -1 ≤ r) (by linarith [hr1] : r ≤ 1) k n
    let B := B_mat (by linarith [hr0] : -1 ≤ r) (by linarith [hr1] : r ≤ 1) enc₁ enc₂
    let M := M_mat (by linarith [hr0] : -1 ≤ r) (by linarith [hr1] : r ≤ 1) enc₁ enc₂
    let d := d_energy (by linarith [hr0] : -1 ≤ r) (by linarith [hr1] : r ≤ 1) enc₁ enc₂
    -- 1. Orthonormality of Z and contraction property of B:
    (∀ i₁ i₂ : Fin n, expect P_Ω (fun ω => Z_var (by linarith [hr0] : -1 ≤ r) (by linarith [hr1] : r ≤ 1) enc₁ enc₂ i₁ ω *
        Z_var (by linarith [hr0] : -1 ≤ r) (by linarith [hr1] : r ≤ 1) enc₁ enc₂ i₂ ω) = if i₁ = i₂ then 1 else 0) ∧
    (∀ v : Fin k → ℝ, ∑ i : Fin n, (∑ j : Fin k, B i j * v j) ^ 2 ≤ ∑ j : Fin k, (v j) ^ 2) ∧
    (∀ u : Fin n → ℝ, ∑ j : Fin k, (∑ i : Fin n, B i j * u i) ^ 2 ≤ ∑ i : Fin n, (u i) ^ 2) ∧
    -- 2. TV and mean bounds (30):
    (∑ i : Fin n, expect P_Yn (fun y => (tvDistance (condSlotDist P_Yn i (vecPrefix i y)) nu) ^ 2) ≤
      K_TV_const * (n : ℝ) * r ^ 2) ∧
    (∑ i : Fin n, (expect P_src (fun uv => yVal (codeOutputMap enc₁ enc₂ uv i))) ^ 2 ≤
      8 * K_TV_const * (n : ℝ) * r ^ 2) ∧
    -- 3. L2 approximation and Frobenius matrix bound (31):
    (∑ i : Fin n, expect P_Ω (fun ω => (yVal (codeOutputMap enc₁ enc₂ ω.1 i) -
        Z_var (by linarith [hr0] : -1 ≤ r) (by linarith [hr1] : r ≤ 1) enc₁ enc₂ i ω) ^ 2) ≤ 44 * K_TV_const * (n : ℝ) * r ^ 2) ∧
    (∑ i : Fin n, ∑ j : Fin k, (B i j - M i j) ^ 2 ≤ K_BM_const ^ 2 * (n : ℝ) * r ^ 2) ∧
    -- 4. Row-energy sum bounds (32):
    ((k : ℝ) - K_d_lo_const * (n : ℝ) * r ≤ ∑ i : Fin n, d i ∧
     ∑ i : Fin n, d i ≤ (k : ℝ) + 2 * K_BM_const * (n : ℝ) * r) ∧
    -- 5. Reconstruction error (33):
    (∑ j : Fin k, expect P_Ω (fun ω => (R_var r j ω.1 -
        ∑ i : Fin n, B i j * Z_var (by linarith [hr0] : -1 ≤ r) (by linarith [hr1] : r ≤ 1) enc₁ enc₂ i ω) ^ 2) =
      (k : ℝ) - ∑ i : Fin n, ∑ j : Fin k, (B i j) ^ 2 ∧
     (k : ℝ) - ∑ i : Fin n, ∑ j : Fin k, (B i j) ^ 2 ≤ K_B_const * (n : ℝ) * r) := by
  classical
  dsimp only
  have hr_m1 : -1 ≤ r := by linarith
  have hr_lt1 : r < 1 := by linarith
  have hr_le1 : r ≤ 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set P_src := iidDist (dsbs r hr_m1 hr_le1) k
  set P_Yn := P_src.map (codeOutputMap enc₁ enc₂)
  set P_Ω := martSpace hr_m1 hr_le1 k n
  set B := B_mat hr_m1 hr_le1 enc₁ enc₂
  set M := M_mat hr_m1 hr_le1 enc₁ enc₂
  set d := d_energy hr_m1 hr_le1 enc₁ enc₂
  -- Extract squeezing bounds from Lemma 2:
  have hsq := paired_fano_squeeze hr0 hr_lt1 hn enc₁ enc₂ dec
  obtain ⟨hx_cap, _, _, _, hsbar_abs, hKL_le⟩ := hsq.2.2.2.2 hr1 hx_lo heps
  -- Orthonormality of `Z_i` and `R_j` on `P_Ω`:
  have hZ_orth := Z_var_orthonormal hr_m1 hr_le1 enc₁ enc₂
  have hR_orth : ∀ j₁ j₂ : Fin k,
      expect P_Ω (fun ω => R_var r j₁ ω.1 * R_var r j₂ ω.1) = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    have h1 : expect P_Ω (fun ω => R_var r j₁ ω.1 * R_var r j₂ ω.1) =
        expect P_src (fun uv => R_var r j₁ uv * R_var r j₂ uv) := by
      unfold expect P_Ω martSpace ProbDist.prod
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun uv _ => ?_
      have : ∀ ξ : Fin n → Bool, (iidDist (dsbs r hr_m1 hr_le1) k).pmf uv * (iidDist (ProbDist.uniform : ProbDist Bool) n).pmf ξ *
          (R_var r j₁ uv * R_var r j₂ uv) =
          (iidDist (ProbDist.uniform : ProbDist Bool) n).pmf ξ *
            ((iidDist (dsbs r hr_m1 hr_le1) k).pmf uv * (R_var r j₁ uv * R_var r j₂ uv)) := fun _ => by ring
      simp_rw [this, ← Finset.sum_mul, (iidDist (ProbDist.uniform : ProbDist Bool) n).sum_one, one_mul]
      rfl
    rw [h1]
    exact R_var_orthonormal (by linarith) hr_le1 j₁ j₂
  -- Contraction properties of `B`:
  have hB_contr : ∀ v : Fin k → ℝ,
      ∑ i : Fin n, (∑ j : Fin k, B i j * v j) ^ 2 ≤ ∑ j : Fin k, (v j) ^ 2 := by
    intro v
    let f : (Fin k → Bool × Bool) × (Fin n → Bool) → ℝ := fun ω => ∑ j : Fin k, v j * R_var r j ω.1
    have hcoeff : ∀ i : Fin n, expect P_Ω (fun ω => f ω * Z_var hr_m1 hr_le1 enc₁ enc₂ i ω) =
        ∑ j : Fin k, B i j * v j := by
      intro i
      unfold f B B_mat expect
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun ω _ => by ring
    have hnorm : expect P_Ω (fun ω => (f ω) ^ 2) = ∑ j : Fin k, (v j) ^ 2 := by
      unfold f
      have hexp : ∀ ω : (Fin k → Bool × Bool) × (Fin n → Bool), (∑ j : Fin k, v j * R_var r j ω.1) ^ 2 =
          ∑ j₁ : Fin k, ∑ j₂ : Fin k, v j₁ * v j₂ * (R_var r j₁ ω.1 * R_var r j₂ ω.1) := fun ω => by
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring
      simp_rw [hexp]
      unfold expect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.sum_comm]
      have hterm : ∀ j₂ : Fin k,
          ∑ ω, P_Ω.pmf ω * (v j₁ * v j₂ * (R_var r j₁ ω.1 * R_var r j₂ ω.1)) =
          if j₁ = j₂ then (v j₁) ^ 2 else 0 := fun j₂ => by
        have hpull : (∑ ω, P_Ω.pmf ω * (v j₁ * v j₂ * (R_var r j₁ ω.1 * R_var r j₂ ω.1))) =
            v j₁ * v j₂ * expect P_Ω (fun ω => R_var r j₁ ω.1 * R_var r j₂ ω.1) := by
          unfold expect; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
        rw [hpull, hR_orth j₁ j₂]; split_ifs with h <;> [subst h; skip] <;> ring
      simp_rw [hterm]
      rw [Finset.sum_eq_single j₁]
      · simp
      · intro j₂ _ hne; simp [Ne.symm hne]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    have hbess := bessel_finite P_Ω (Z_var hr_m1 hr_le1 enc₁ enc₂) hZ_orth f
    simp_rw [hcoeff] at hbess
    linarith [hbess, hnorm]
  have hBt_contr : ∀ u : Fin n → ℝ,
      ∑ j : Fin k, (∑ i : Fin n, B i j * u i) ^ 2 ≤ ∑ i : Fin n, (u i) ^ 2 := by
    intro u
    let f : (Fin k → Bool × Bool) × (Fin n → Bool) → ℝ :=
      fun ω => ∑ i : Fin n, u i * Z_var hr_m1 hr_le1 enc₁ enc₂ i ω
    have hcoeff : ∀ j : Fin k, expect P_Ω (fun ω => f ω * R_var r j ω.1) =
        ∑ i : Fin n, B i j * u i := by
      intro j
      unfold f B B_mat expect
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun ω _ => by ring
    have hnorm : expect P_Ω (fun ω => (f ω) ^ 2) = ∑ i : Fin n, (u i) ^ 2 := by
      unfold f
      have hexp : ∀ ω : (Fin k → Bool × Bool) × (Fin n → Bool), (∑ i : Fin n, u i * Z_var hr_m1 hr_le1 enc₁ enc₂ i ω) ^ 2 =
          ∑ i₁ : Fin n, ∑ i₂ : Fin n, u i₁ * u i₂ *
            (Z_var hr_m1 hr_le1 enc₁ enc₂ i₁ ω * Z_var hr_m1 hr_le1 enc₁ enc₂ i₂ ω) := fun ω => by
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => by ring
      simp_rw [hexp]
      unfold expect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_comm]
      have hterm : ∀ i₂ : Fin n,
          ∑ ω, P_Ω.pmf ω * (u i₁ * u i₂ *
            (Z_var hr_m1 hr_le1 enc₁ enc₂ i₁ ω * Z_var hr_m1 hr_le1 enc₁ enc₂ i₂ ω)) =
          if i₁ = i₂ then (u i₁) ^ 2 else 0 := fun i₂ => by
        have hpull : (∑ ω, P_Ω.pmf ω * (u i₁ * u i₂ *
            (Z_var hr_m1 hr_le1 enc₁ enc₂ i₁ ω * Z_var hr_m1 hr_le1 enc₁ enc₂ i₂ ω))) =
            u i₁ * u i₂ * expect P_Ω (fun ω =>
              Z_var hr_m1 hr_le1 enc₁ enc₂ i₁ ω * Z_var hr_m1 hr_le1 enc₁ enc₂ i₂ ω) := by
          unfold expect; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
        rw [hpull, hZ_orth i₁ i₂]; split_ifs with h <;> [subst h; skip] <;> ring
      simp_rw [hterm]
      rw [Finset.sum_eq_single i₁]
      · simp
      · intro i₂ _ hne; simp [Ne.symm hne]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    have hbess := bessel_finite P_Ω (fun j ω => R_var r j ω.1) hR_orth f
    simp_rw [hcoeff] at hbess
    linarith [hbess, hnorm]
  -- 2. TV bound via KL chain rule + Pinsker:
  have hTV_sum : ∑ i : Fin n, expect P_Yn (fun y => (tvDistance (condSlotDist P_Yn i (vecPrefix i y)) nu) ^ 2) ≤
      K_TV_const * (n : ℝ) * r ^ 2 := by
    have hstep : ∀ i : Fin n,
        expect P_Yn (fun y => (tvDistance (condSlotDist P_Yn i (vecPrefix i y)) nu) ^ 2) ≤
        (Real.log 2 / 2) * expect P_Yn (fun y => klDivergence (condSlotDist P_Yn i (vecPrefix i y)) nu) := by
      intro i
      rw [← expect_smul]
      refine expect_mono P_Yn fun y => ?_
      have hp := pinsker_inequality (condSlotDist P_Yn i (vecPrefix i y)) nu (absCont_nu _)
      linarith
    refine le_trans (Finset.sum_le_sum fun i _ => hstep i) ?_
    rw [← Finset.mul_sum, ← klDivergence_nuPow_chain_rule P_Yn]
    have hKL_n : klDivergence P_Yn (iidDist nu n) ≤ K_KL_const * r ^ 2 * (n : ℝ) := by
      rwa [div_le_iff₀ hn_pos] at hKL_le
    unfold K_TV_const
    nlinarith [log2_pos]
  -- Mean bound `(E[Y_i])² ≤ E[μ_i²] ≤ 8 E[TV_i²]`:
  have hmean_sum : ∑ i : Fin n, (expect P_src (fun uv => yVal (codeOutputMap enc₁ enc₂ uv i))) ^ 2 ≤
      8 * K_TV_const * (n : ℝ) * r ^ 2 := by
    have hslot : ∀ i : Fin n,
        (expect P_src (fun uv => yVal (codeOutputMap enc₁ enc₂ uv i))) ^ 2 ≤
        8 * expect P_Yn (fun y => (tvDistance (condSlotDist P_Yn i (vecPrefix i y)) nu) ^ 2) := by
      intro i
      -- `E[Y_i] = E[condMean P_Yn i (vecPrefix i Y)]`:
      have hEY_eq : expect P_src (fun uv => yVal (codeOutputMap enc₁ enc₂ uv i)) =
          expect P_Yn (fun y => condMean P_Yn i (vecPrefix i y)) := by
        rw [← expect_map P_src (codeOutputMap enc₁ enc₂) (fun y => yVal (y i))]
        let P_pref := P_Yn.map (vecPrefix i)
        let P_joint := P_Yn.map (fun y => (vecPrefix i y, y i))
        rw [← expect_map P_Yn (fun y => (vecPrefix i y, y i)) (fun p => yVal p.2),
            ← expect_map P_Yn (vecPrefix i) (fun h => condMean P_Yn i h)]
        unfold expect
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun h _ => ?_
        change (∑ a : Fin 3, P_joint.pmf (h, a) * yVal a) = P_pref.pmf h * condMean P_Yn i h
        by_cases hp : 0 < P_pref.pmf h
        · have hcond_pmf : ∀ a : Fin 3, P_joint.pmf (h, a) =
              P_pref.pmf h * (condSlotDist P_Yn i h).pmf a := fun a => by
            unfold condSlotDist; dsimp only [P_pref, P_joint] at hp ⊢; rw [dif_pos hp]; field_simp [ne_of_gt hp]
          simp_rw [hcond_pmf]
          unfold condMean expect
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        · have hp0 : P_pref.pmf h = 0 := le_antisymm (le_of_not_gt hp) (P_pref.nonneg h)
          have hsum_j : ∑ a : Fin 3, P_joint.pmf (h, a) = P_pref.pmf h := by
            unfold P_joint P_pref ProbDist.map; dsimp only
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_eq_single (y i)]
            · simp
            · intro a _ hne; simp [Ne.symm hne]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          have hja0 : ∀ a : Fin 3, P_joint.pmf (h, a) = 0 := fun a => by
            have hle : P_joint.pmf (h, a) ≤ P_pref.pmf h := by
              rw [← hsum_j]; exact Finset.single_le_sum (fun x _ => P_joint.nonneg (h, x)) (Finset.mem_univ a)
            linarith [P_joint.nonneg (h, a)]
          simp [hp0, hja0]
      rw [hEY_eq]
      refine le_trans (expect_sq_ge_sq_expect P_Yn (fun y => condMean P_Yn i (vecPrefix i y))) ?_
      rw [← expect_smul]
      exact expect_mono P_Yn (fun y => (slot_tv_moment_bounds (condSlotDist P_Yn i (vecPrefix i y))).1)
    refine le_trans (Finset.sum_le_sum fun i _ => hslot i) ?_
    rw [← Finset.mul_sum]
    linarith [hTV_sum]
  -- 3. `∑_i E[(Y_i - Z_i)²] ≤ 44 K_TV n r²`:
  have hYZ_sum : ∑ i : Fin n, expect P_Ω (fun ω => (yVal (codeOutputMap enc₁ enc₂ ω.1 i) -
      Z_var hr_m1 hr_le1 enc₁ enc₂ i ω) ^ 2) ≤ 44 * K_TV_const * (n : ℝ) * r ^ 2 := by
    have hslot : ∀ i : Fin n,
        expect P_Ω (fun ω => (yVal (codeOutputMap enc₁ enc₂ ω.1 i) -
          Z_var hr_m1 hr_le1 enc₁ enc₂ i ω) ^ 2) ≤
        44 * expect P_Yn (fun y => (tvDistance (condSlotDist P_Yn i (vecPrefix i y)) nu) ^ 2) := by
      intro i
      -- Evaluate `E[(Y_i - Z_i)² | Y^{<i} = h] = μ_i² + (σ_i - 1)²`:
      set P_xi := iidDist (ProbDist.uniform : ProbDist Bool) n
      have hxi_eval : ∀ uv : Fin k → Bool × Bool,
          (∑ ξ : Fin n → Bool, P_xi.pmf ξ * (yVal (codeOutputMap enc₁ enc₂ uv i) -
            Z_var hr_m1 hr_le1 enc₁ enc₂ i (uv, ξ)) ^ 2) =
          (let y := codeOutputMap enc₁ enc₂ uv
           let h := vecPrefix i y
           let μ := condMean P_Yn i h
           let σ := condStd P_Yn i h
           if 0 < σ then (yVal (y i) - (yVal (y i) - μ) / σ) ^ 2
           else (yVal (y i)) ^ 2 + 1) := by
        intro uv
        dsimp only [Z_var]
        split_ifs with hσ
        · rw [← Finset.sum_mul, P_xi.sum_one, one_mul]
        · have hsign0 : expect P_xi (fun ξ => sign (ξ i)) = 0 := by
            unfold expect P_xi iidDist ProbDist.uniform
            let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
              { toFun := fun ξ => Function.update ξ i (!(ξ i))
                invFun := fun ξ => Function.update ξ i (!(ξ i))
                left_inv := fun ξ => by ext j; by_cases hj : j = i <;> simp [hj]
                right_inv := fun ξ => by ext j; by_cases hj : j = i <;> simp [hj] }
            have hsum_eq : (∑ ξ : Fin n → Bool, (∏ _j : Fin n, (1 : ℝ) / (Fintype.card Bool : ℝ)) * sign (ξ i)) =
                ∑ ξ : Fin n → Bool, (∏ _j : Fin n, (1 : ℝ) / (Fintype.card Bool : ℝ)) * sign (flip ξ i) :=
              (Fintype.sum_equiv flip _ _ (fun _ => rfl)).symm
            have hneg : ∀ ξ : Fin n → Bool,
                (∏ _j : Fin n, (1 : ℝ) / (Fintype.card Bool : ℝ)) * sign (flip ξ i) =
                -((∏ _j : Fin n, (1 : ℝ) / (Fintype.card Bool : ℝ)) * sign (ξ i)) := fun ξ => by
              simp [flip, sign_neg_bool]
            simp_rw [hneg, Finset.sum_neg_distrib] at hsum_eq
            linarith
          have hexp : ∀ ξ : Fin n → Bool,
              P_xi.pmf ξ * (yVal (codeOutputMap enc₁ enc₂ uv i) - sign (ξ i)) ^ 2 =
              P_xi.pmf ξ * ((yVal (codeOutputMap enc₁ enc₂ uv i)) ^ 2 + 1) -
              2 * yVal (codeOutputMap enc₁ enc₂ uv i) * (P_xi.pmf ξ * sign (ξ i)) := fun ξ => by
            rw [sub_sq, sign_sq]; ring
          simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, P_xi.sum_one,
            one_mul]
          change (yVal (codeOutputMap enc₁ enc₂ uv i) ^ 2 + 1) -
            2 * yVal (codeOutputMap enc₁ enc₂ uv i) * expect P_xi (fun ξ => sign (ξ i)) = _
          rw [hsign0]; ring
      have h1 : expect P_Ω (fun ω => (yVal (codeOutputMap enc₁ enc₂ ω.1 i) -
            Z_var hr_m1 hr_le1 enc₁ enc₂ i ω) ^ 2) =
          expect P_Yn (fun y =>
            let h := vecPrefix i y
            (condMean P_Yn i h) ^ 2 + (condStd P_Yn i h - 1) ^ 2) := by
        unfold expect P_Ω martSpace ProbDist.prod
        rw [Fintype.sum_prod_type]
        have hpull : ∀ uv : Fin k → Bool × Bool,
            ∑ ξ : Fin n → Bool, P_src.pmf uv * P_xi.pmf ξ *
              (yVal (codeOutputMap enc₁ enc₂ uv i) - Z_var hr_m1 hr_le1 enc₁ enc₂ i (uv, ξ)) ^ 2 =
            P_src.pmf uv * ∑ ξ : Fin n → Bool, P_xi.pmf ξ *
              (yVal (codeOutputMap enc₁ enc₂ uv i) - Z_var hr_m1 hr_le1 enc₁ enc₂ i (uv, ξ)) ^ 2 :=
          fun uv => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ξ _ => by ring
        change (∑ uv : Fin k → Bool × Bool, ∑ ξ : Fin n → Bool,
          P_src.pmf uv * P_xi.pmf ξ *
            (yVal (codeOutputMap enc₁ enc₂ uv i) - Z_var hr_m1 hr_le1 enc₁ enc₂ i (uv, ξ)) ^ 2) = _
        simp_rw [hpull, hxi_eval]
        change expect P_src (fun uv =>
          let y := codeOutputMap enc₁ enc₂ uv
          let h := vecPrefix i y
          if 0 < condStd P_Yn i h then (yVal (y i) - (yVal (y i) - condMean P_Yn i h) / condStd P_Yn i h) ^ 2
          else (yVal (y i)) ^ 2 + 1) = _
        rw [← expect_map P_src (codeOutputMap enc₁ enc₂)
          (fun y => if 0 < condStd P_Yn i (vecPrefix i y) then
            (yVal (y i) - (yVal (y i) - condMean P_Yn i (vecPrefix i y)) / condStd P_Yn i (vecPrefix i y)) ^ 2
            else (yVal (y i)) ^ 2 + 1)]
        let P_pref := P_Yn.map (vecPrefix i)
        let P_joint := P_Yn.map (fun y => (vecPrefix i y, y i))
        change _ = expect P_Yn (fun y => (condMean P_Yn i (vecPrefix i y)) ^ 2 + (condStd P_Yn i (vecPrefix i y) - 1) ^ 2)
        rw [← expect_map P_Yn (fun y => (vecPrefix i y, y i))
          (fun p => if 0 < condStd P_Yn i p.1 then
            (yVal p.2 - (yVal p.2 - condMean P_Yn i p.1) / condStd P_Yn i p.1) ^ 2
            else (yVal p.2) ^ 2 + 1),
          ← expect_map P_Yn (vecPrefix i) (fun h => (condMean P_Yn i h) ^ 2 + (condStd P_Yn i h - 1) ^ 2)]
        unfold expect
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun h _ => ?_
        change (∑ a : Fin 3, P_joint.pmf (h, a) *
          (if 0 < condStd P_Yn i h then (yVal a - (yVal a - condMean P_Yn i h) / condStd P_Yn i h) ^ 2
           else (yVal a) ^ 2 + 1)) = P_pref.pmf h * ((condMean P_Yn i h) ^ 2 + (condStd P_Yn i h - 1) ^ 2)
        by_cases hp : 0 < P_pref.pmf h
        · have hcond_pmf : ∀ a : Fin 3, P_joint.pmf (h, a) =
              P_pref.pmf h * (condSlotDist P_Yn i h).pmf a := fun a => by
            unfold condSlotDist; dsimp only [P_pref, P_joint] at hp ⊢; rw [dif_pos hp]; field_simp [ne_of_gt hp]
          simp_rw [hcond_pmf]
          set q := condSlotDist P_Yn i h
          set μ := condMean P_Yn i h
          set σ := condStd P_Yn i h
          have hv_eq : expect q (fun a => (yVal a - μ) ^ 2) = σ ^ 2 :=
            (Real.sq_sqrt (expect_nonneg _ (fun _ => sq_nonneg _))).symm
          have hmean0 : expect q (fun a => yVal a - μ) = 0 := by
            rw [expect_sub, expect_const]; unfold μ condMean; ring
          by_cases hσ : 0 < σ
          · simp only [hσ, ↓reduceIte]
            have hident : ∀ a : Fin 3,
                (yVal a - (yVal a - μ) / σ) ^ 2 =
                μ ^ 2 + (2 * μ * (σ - 1) / σ) * (yVal a - μ) +
                ((σ - 1) / σ) ^ 2 * (yVal a - μ) ^ 2 := fun a => by
              have hne : σ ≠ 0 := ne_of_gt hσ
              field_simp [hne]; ring
            have hpull2 : (∑ a : Fin 3, P_pref.pmf h * q.pmf a * (yVal a - (yVal a - μ) / σ) ^ 2) =
                P_pref.pmf h * expect q (fun a => (yVal a - (yVal a - μ) / σ) ^ 2) := by
              unfold expect; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
            rw [hpull2]
            simp_rw [hident]
            rw [expect_add, expect_add, expect_const, expect_smul, expect_smul, hmean0, hv_eq]
            have hne : σ ≠ 0 := ne_of_gt hσ
            field_simp [hne]; ring
          · simp only [hσ, ↓reduceIte]
            have hσ0 : σ = 0 := le_antisymm (le_of_not_gt hσ) (Real.sqrt_nonneg _)
            have hv0 : expect q (fun a => (yVal a - μ) ^ 2) = 0 := by rw [hv_eq, hσ0]; ring
            have hEy2 : expect q (fun a => (yVal a) ^ 2) = μ ^ 2 := by
              have h2 : (fun a => (yVal a - μ) ^ 2) = fun a => (yVal a) ^ 2 - (2 * μ) * yVal a + μ ^ 2 :=
                funext fun a => by ring
              rw [h2, expect_add, expect_sub, expect_smul, expect_const] at hv0
              change expect q (fun a => yVal a ^ 2) - 2 * μ * μ + μ ^ 2 = 0 at hv0
              linarith
            have hpull2 : (∑ a : Fin 3, P_pref.pmf h * q.pmf a * (yVal a ^ 2 + 1)) =
                P_pref.pmf h * (expect q (fun a => yVal a ^ 2) + 1) := by
              have h1 : (∑ a : Fin 3, P_pref.pmf h * q.pmf a * (yVal a ^ 2 + 1)) =
                  P_pref.pmf h * (∑ a : Fin 3, q.pmf a * yVal a ^ 2 + ∑ a : Fin 3, q.pmf a) := by
                rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun a _ => by ring
              rw [h1, q.sum_one]; rfl
            rw [hpull2, hEy2, hσ0]; ring
        · have hp0 : P_pref.pmf h = 0 := le_antisymm (le_of_not_gt hp) (P_pref.nonneg h)
          have hsum_j : ∑ a : Fin 3, P_joint.pmf (h, a) = P_pref.pmf h := by
            unfold P_joint P_pref ProbDist.map; dsimp only
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_eq_single (y i)]
            · simp
            · intro a _ hne; simp [Ne.symm hne]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          have hja0 : ∀ a : Fin 3, P_joint.pmf (h, a) = 0 := fun a => by
            have hle : P_joint.pmf (h, a) ≤ P_pref.pmf h := by
              rw [← hsum_j]; exact Finset.single_le_sum (fun x _ => P_joint.nonneg (h, x)) (Finset.mem_univ a)
            linarith [P_joint.nonneg (h, a)]
          simp [hp0, hja0]
      rw [h1, ← expect_smul]
      exact expect_mono P_Yn (fun y => (slot_tv_moment_bounds (condSlotDist P_Yn i (vecPrefix i y))).2)
    refine le_trans (Finset.sum_le_sum fun i _ => hslot i) ?_
    rw [← Finset.mul_sum]
    linarith [hTV_sum]
  -- 4. Frobenius bound `‖B - M‖_F² ≤ K_BM² n r²`:
  have hBM_frob : ∑ i : Fin n, ∑ j : Fin k, (B i j - M i j) ^ 2 ≤ K_BM_const ^ 2 * (n : ℝ) * r ^ 2 := by
    have hdiff_row : ∀ i : Fin n,
        ∑ j : Fin k, (B i j - Real.sqrt (1 + r) * M i j) ^ 2 ≤
        expect P_Ω (fun ω => (Z_var hr_m1 hr_le1 enc₁ enc₂ i ω - yVal (codeOutputMap enc₁ enc₂ ω.1 i)) ^ 2) := by
      intro i
      have hcoeff : ∀ j : Fin k,
          B i j - Real.sqrt (1 + r) * M i j =
          expect P_Ω (fun ω => (Z_var hr_m1 hr_le1 enc₁ enc₂ i ω - yVal (codeOutputMap enc₁ enc₂ ω.1 i)) *
            R_var r j ω.1) := by
        intro j
        have hYR := (walsh_corr_bound (le_of_lt hr0) hr_le1 enc₁ enc₂ i).2.1 j
        have hYR_Ω : expect P_Ω (fun ω => yVal (codeOutputMap enc₁ enc₂ ω.1 i) * R_var r j ω.1) =
            Real.sqrt (1 + r) * M i j := by
          have h1 : expect P_Ω (fun ω => yVal (codeOutputMap enc₁ enc₂ ω.1 i) * R_var r j ω.1) =
              expect P_src (fun uv => yVal (codeOutputMap enc₁ enc₂ uv i) * R_var r j uv) := by
            unfold expect P_Ω martSpace ProbDist.prod
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun uv _ => ?_
            have : ∀ ξ : Fin n → Bool, (iidDist (dsbs r hr_m1 hr_le1) k).pmf uv * (iidDist (ProbDist.uniform : ProbDist Bool) n).pmf ξ *
                (yVal (codeOutputMap enc₁ enc₂ uv i) * R_var r j uv) =
                (iidDist (ProbDist.uniform : ProbDist Bool) n).pmf ξ *
                  ((iidDist (dsbs r hr_m1 hr_le1) k).pmf uv * (yVal (codeOutputMap enc₁ enc₂ uv i) * R_var r j uv)) := fun _ => by ring
            simp_rw [this, ← Finset.sum_mul, (iidDist (ProbDist.uniform : ProbDist Bool) n).sum_one, one_mul]
            rfl
          rw [h1]; exact hYR
        rw [← hYR_Ω]
        unfold B B_mat
        rw [← expect_sub]
        refine Finset.sum_congr rfl fun ω _ => by ring
      simp_rw [hcoeff]
      exact bessel_finite P_Ω (fun j ω => R_var r j ω.1) hR_orth
        (fun ω => Z_var hr_m1 hr_le1 enc₁ enc₂ i ω - yVal (codeOutputMap enc₁ enc₂ ω.1 i))
    have hB_sqrtM : ∑ i : Fin n, ∑ j : Fin k, (B i j - Real.sqrt (1 + r) * M i j) ^ 2 ≤
        44 * K_TV_const * (n : ℝ) * r ^ 2 := by
      refine le_trans (Finset.sum_le_sum fun i _ => hdiff_row i) ?_
      have hsymm : ∀ i ω, (Z_var hr_m1 hr_le1 enc₁ enc₂ i ω - yVal (codeOutputMap enc₁ enc₂ ω.1 i)) ^ 2 =
          (yVal (codeOutputMap enc₁ enc₂ ω.1 i) - Z_var hr_m1 hr_le1 enc₁ enc₂ i ω) ^ 2 := fun _ _ => by ring
      simp_rw [hsymm]
      exact hYZ_sum
    have hsqrt_bound : (Real.sqrt (1 + r) - 1) ^ 2 ≤ r ^ 2 / 4 := by
      have h0 : 0 ≤ Real.sqrt (1 + r) - 1 := by
        have : 1 ≤ Real.sqrt (1 + r) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
        linarith
      have hle : Real.sqrt (1 + r) - 1 ≤ r / 2 := by
        have : Real.sqrt (1 + r) ≤ 1 + r / 2 := by
          rw [Real.sqrt_le_iff]; constructor <;> nlinarith
        linarith
      have hsq := pow_le_pow_left₀ h0 hle 2
      linarith [show (r / 2) ^ 2 = r ^ 2 / 4 by ring]
    have hM_frob : ∑ i : Fin n, ∑ j : Fin k, (M i j) ^ 2 ≤ (n : ℝ) := by
      calc ∑ i : Fin n, ∑ j : Fin k, (M i j) ^ 2
          = ∑ i : Fin n, d i := rfl
        _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
            (walsh_corr_bound (le_of_lt hr0) hr_le1 enc₁ enc₂ i).1
        _ = (n : ℝ) := by simp
    have htri : ∑ i : Fin n, ∑ j : Fin k, (B i j - M i j) ^ 2 ≤
        2 * (∑ i : Fin n, ∑ j : Fin k, (B i j - Real.sqrt (1 + r) * M i j) ^ 2) +
        2 * ((Real.sqrt (1 + r) - 1) ^ 2 * ∑ i : Fin n, ∑ j : Fin k, (M i j) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 : B i j - M i j = (B i j - Real.sqrt (1 + r) * M i j) + (Real.sqrt (1 + r) - 1) * M i j := by ring
      rw [h1]
      nlinarith [sq_nonneg ((B i j - Real.sqrt (1 + r) * M i j) - (Real.sqrt (1 + r) - 1) * M i j)]
    have hKBM_sq : K_BM_const ^ 2 = 2 * (44 * K_TV_const + 1 / 4) := by
      unfold K_BM_const
      exact Real.sq_sqrt (by linarith [K_TV_pos])
    rw [hKBM_sq]
    have h2nd : (Real.sqrt (1 + r) - 1) ^ 2 * ∑ i : Fin n, ∑ j : Fin k, (M i j) ^ 2 ≤
        (r ^ 2 / 4) * (n : ℝ) :=
      mul_le_mul hsqrt_bound hM_frob (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by positivity)
    linarith
  -- 5. Row-energy sum bounds (32):
  have hd_lo : (k : ℝ) - K_d_lo_const * (n : ℝ) * r ≤ ∑ i : Fin n, d i := by
    have hwalsh_sum : ∑ i : Fin n,
        expect P_src (fun uv => sign (enc₁ (fun m => (uv m).1) i) * sign (enc₂ (fun m => (uv m).2) i)) ≤
        r * (∑ i : Fin n, d i) +
        (1 / 2) * (∑ i : Fin n, (expect P_src (fun uv => yVal (codeOutputMap enc₁ enc₂ uv i))) ^ 2) +
        (n : ℝ) * r ^ 2 := by
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        (walsh_corr_bound (le_of_lt hr0) hr_le1 enc₁ enc₂ i).2.2
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      linarith
    have hsbar_lo : (k : ℝ) * r - K_s_const * (n : ℝ) * r ^ 2 ≤
        ∑ i : Fin n, expect P_src (fun uv => sign (enc₁ (fun m => (uv m).1) i) *
          sign (enc₂ (fun m => (uv m).2) i)) := by
      have h1 := (abs_le.mp hsbar_abs).1
      -- `-(K_s * r^2) ≤ (∑ s_i) / n - (k / n) * r`
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hn_pos)
      have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp [hne] at hmul
      linarith
    unfold K_d_lo_const
    have hstep : r * ((k : ℝ) - (K_s_const + 4 * K_TV_const + 1) * (n : ℝ) * r) ≤
        r * (∑ i : Fin n, d i) := by nlinarith [hmean_sum]
    exact le_of_mul_le_mul_left hstep hr0
  -- Frobenius norm comparison `|‖B‖_F² - ‖M‖_F²| ≤ 2 K_BM n r`:
  have hB_frob_le_k : ∑ i : Fin n, ∑ j : Fin k, (B i j) ^ 2 ≤ (k : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ j : Fin k, ∑ i : Fin n, (B i j) ^ 2
        ≤ ∑ _j : Fin k, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h := hB_contr (fun j' => if j' = j then 1 else 0)
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
          have h1 : (∑ j' : Fin k, (if j' = j then (1 : ℝ) else 0) ^ 2) = 1 := by
            rw [Finset.sum_eq_single j] <;> simp
          linarith
      _ = (k : ℝ) := by simp
  have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by
    have : (k : ℝ) / (n : ℝ) ≤ 4 / 5 := hx_cap
    rw [div_le_iff₀ hn_pos] at this; linarith
  have hM_frob_le_n : ∑ i : Fin n, ∑ j : Fin k, (M i j) ^ 2 ≤ (n : ℝ) := by
    calc ∑ i : Fin n, ∑ j : Fin k, (M i j) ^ 2 = ∑ i : Fin n, d i := rfl
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
          (walsh_corr_bound (le_of_lt hr0) hr_le1 enc₁ enc₂ i).1
      _ = (n : ℝ) := by simp
  have hfrob_diff : |(∑ i : Fin n, ∑ j : Fin k, (B i j) ^ 2) - (∑ i : Fin n, ∑ j : Fin k, (M i j) ^ 2)| ≤
      2 * K_BM_const * (n : ℝ) * r := by
    set nB := Real.sqrt (∑ i : Fin n, ∑ j : Fin k, (B i j) ^ 2)
    set nM := Real.sqrt (∑ i : Fin n, ∑ j : Fin k, (M i j) ^ 2)
    set nBM := Real.sqrt (∑ i : Fin n, ∑ j : Fin k, (B i j - M i j) ^ 2)
    have hnB_le : nB ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (le_trans hB_frob_le_k hk_le_n)
    have hnM_le : nM ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hM_frob_le_n
    have hnBM_le : nBM ≤ K_BM_const * Real.sqrt (n : ℝ) * r := by
      have hKBM_nn : 0 ≤ K_BM_const := Real.sqrt_nonneg _
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have : (K_BM_const * Real.sqrt (n : ℝ) * r) ^ 2 = K_BM_const ^ 2 * (n : ℝ) * r ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
      rw [this]; exact hBM_frob
    -- Cauchy-Schwarz: `|∑ (B^2 - M^2)| = |∑ (B - M)(B + M)| ≤ ‖B - M‖_F * ‖B + M‖_F ≤ ‖B - M‖_F * (‖B‖_F + ‖M‖_F)`
    have hcs : ((∑ i : Fin n, ∑ j : Fin k, (B i j) ^ 2) - (∑ i : Fin n, ∑ j : Fin k, (M i j) ^ 2)) ^ 2 ≤
        (∑ i : Fin n, ∑ j : Fin k, (B i j - M i j) ^ 2) *
        (∑ i : Fin n, ∑ j : Fin k, (B i j + M i j) ^ 2) := by
      have hsub : (∑ i : Fin n, ∑ j : Fin k, (B i j) ^ 2) - (∑ i : Fin n, ∑ j : Fin k, (M i j) ^ 2) =
          ∑ p : Fin n × Fin k, (B p.1 p.2 - M p.1 p.2) * (B p.1 p.2 + M p.1 p.2) := by
        rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsub]
      have hcs' := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin k))
        (fun p : Fin n × Fin k => B p.1 p.2 - M p.1 p.2)
        (fun p : Fin n × Fin k => B p.1 p.2 + M p.1 p.2)
      simpa [Fintype.sum_prod_type] using hcs'
    have hBpM : ∑ i : Fin n, ∑ j : Fin k, (B i j + M i j) ^ 2 ≤ 4 * (n : ℝ) := by
      have h1 : ∀ i j, (B i j + M i j) ^ 2 ≤ 2 * (B i j) ^ 2 + 2 * (M i j) ^ 2 := fun i j => by
        nlinarith [sq_nonneg (B i j - M i j)]
      calc ∑ i : Fin n, ∑ j : Fin k, (B i j + M i j) ^ 2
          ≤ ∑ i : Fin n, ∑ j : Fin k, (2 * (B i j) ^ 2 + 2 * (M i j) ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
        _ = 2 * (∑ i : Fin n, ∑ j : Fin k, (B i j) ^ 2) + 2 * (∑ i : Fin n, ∑ j : Fin k, (M i j) ^ 2) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ 4 * (n : ℝ) := by linarith [hB_frob_le_k, hk_le_n, hM_frob_le_n]
    have hsq_bound : ((∑ i : Fin n, ∑ j : Fin k, (B i j) ^ 2) - (∑ i : Fin n, ∑ j : Fin k, (M i j) ^ 2)) ^ 2 ≤
        (2 * K_BM_const * (n : ℝ) * r) ^ 2 := by
      calc _ ≤ (K_BM_const ^ 2 * (n : ℝ) * r ^ 2) * (4 * (n : ℝ)) :=
            le_trans hcs (mul_le_mul hBM_frob hBpM
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (by positivity))
        _ = (2 * K_BM_const * (n : ℝ) * r) ^ 2 := by ring
    have hKBM_nn : 0 ≤ K_BM_const := Real.sqrt_nonneg _
    have hnn : 0 ≤ 2 * K_BM_const * (n : ℝ) * r := by positivity
    exact abs_le_of_sq_le_sq hsq_bound hnn
  have hd_hi : ∑ i : Fin n, d i ≤ (k : ℝ) + 2 * K_BM_const * (n : ℝ) * r := by
    have h1 := (abs_le.mp hfrob_diff).1
    change -(2 * K_BM_const * (n : ℝ) * r) ≤ (∑ i : Fin n, ∑ j : Fin k, (B i j) ^ 2) - ∑ i : Fin n, d i at h1
    linarith [hB_frob_le_k]
  -- 6. Reconstruction error `E[‖R - B^T Z‖²] = k - ‖B‖_F² ≤ K_B n r`:
  have hrecon_eq : ∑ j : Fin k, expect P_Ω (fun ω => (R_var r j ω.1 -
      ∑ i : Fin n, B i j * Z_var hr_m1 hr_le1 enc₁ enc₂ i ω) ^ 2) =
      (k : ℝ) - ∑ i : Fin n, ∑ j : Fin k, (B i j) ^ 2 := by
    have hterm : ∀ j : Fin k,
        expect P_Ω (fun ω => (R_var r j ω.1 - ∑ i : Fin n, B i j * Z_var hr_m1 hr_le1 enc₁ enc₂ i ω) ^ 2) =
        1 - ∑ i : Fin n, (B i j) ^ 2 := by
      intro j
      have hexp : ∀ ω, (R_var r j ω.1 - ∑ i : Fin n, B i j * Z_var hr_m1 hr_le1 enc₁ enc₂ i ω) ^ 2 =
          (R_var r j ω.1) ^ 2 - 2 * ∑ i : Fin n, B i j * (Z_var hr_m1 hr_le1 enc₁ enc₂ i ω * R_var r j ω.1) +
          ∑ i₁ : Fin n, ∑ i₂ : Fin n, B i₁ j * B i₂ j *
            (Z_var hr_m1 hr_le1 enc₁ enc₂ i₁ ω * Z_var hr_m1 hr_le1 enc₁ enc₂ i₂ ω) := fun ω => by
        rw [sub_sq, show (∑ i : Fin n, B i j * Z_var hr_m1 hr_le1 enc₁ enc₂ i ω) ^ 2 =
          (∑ i₁ : Fin n, B i₁ j * Z_var hr_m1 hr_le1 enc₁ enc₂ i₁ ω) *
          (∑ i₂ : Fin n, B i₂ j * Z_var hr_m1 hr_le1 enc₁ enc₂ i₂ ω) from sq _, Finset.sum_mul_sum]
        congr 1; congr 1
        · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        · refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => by ring
      simp_rw [hexp]
      rw [expect_add, expect_sub, expect_smul]
      have h1 : expect P_Ω (fun ω => (R_var r j ω.1) ^ 2) = 1 := by
        simpa [sq] using hR_orth j j
      have h2 : expect P_Ω (fun ω => ∑ i : Fin n, B i j * (Z_var hr_m1 hr_le1 enc₁ enc₂ i ω * R_var r j ω.1)) =
          ∑ i : Fin n, (B i j) ^ 2 := by
        unfold expect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hpull : (∑ ω, P_Ω.pmf ω * (B i j * (Z_var hr_m1 hr_le1 enc₁ enc₂ i ω * R_var r j ω.1))) =
            B i j * B i j := by
          unfold B B_mat expect; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
        rw [hpull, sq]
      have h3 : expect P_Ω (fun ω => ∑ i₁ : Fin n, ∑ i₂ : Fin n, B i₁ j * B i₂ j *
            (Z_var hr_m1 hr_le1 enc₁ enc₂ i₁ ω * Z_var hr_m1 hr_le1 enc₁ enc₂ i₂ ω)) =
          ∑ i : Fin n, (B i j) ^ 2 := by
        unfold expect; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_comm]
        have hi2 : ∀ i₂ : Fin n,
            ∑ ω, P_Ω.pmf ω * (B i₁ j * B i₂ j *
              (Z_var hr_m1 hr_le1 enc₁ enc₂ i₁ ω * Z_var hr_m1 hr_le1 enc₁ enc₂ i₂ ω)) =
            if i₁ = i₂ then (B i₁ j) ^ 2 else 0 := fun i₂ => by
          have hpull : (∑ ω, P_Ω.pmf ω * (B i₁ j * B i₂ j *
              (Z_var hr_m1 hr_le1 enc₁ enc₂ i₁ ω * Z_var hr_m1 hr_le1 enc₁ enc₂ i₂ ω))) =
              B i₁ j * B i₂ j * expect P_Ω (fun ω =>
                Z_var hr_m1 hr_le1 enc₁ enc₂ i₁ ω * Z_var hr_m1 hr_le1 enc₁ enc₂ i₂ ω) := by
            unfold expect; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
          rw [hpull, hZ_orth i₁ i₂]; split_ifs with h <;> [subst h; skip] <;> ring
        simp_rw [hi2]
        rw [Finset.sum_eq_single i₁]
        · simp
        · intro i₂ _ hne; simp [Ne.symm hne]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      rw [h1, h2, h3]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    rw [Finset.sum_comm]
  have hrecon_le : (k : ℝ) - ∑ i : Fin n, ∑ j : Fin k, (B i j) ^ 2 ≤ K_B_const * (n : ℝ) * r := by
    have h1 := (abs_le.mp hfrob_diff).2
    change (∑ i : Fin n, ∑ j : Fin k, (B i j) ^ 2) - ∑ i : Fin n, d i ≤ 2 * K_BM_const * (n : ℝ) * r at h1
    have h2 := (abs_le.mp hfrob_diff).1
    change -(2 * K_BM_const * (n : ℝ) * r) ≤ (∑ i : Fin n, ∑ j : Fin k, (B i j) ^ 2) - ∑ i : Fin n, d i at h2
    unfold K_B_const
    linarith [hd_lo]
  exact ⟨hZ_orth, hB_contr, hBt_contr, hTV_sum, hmean_sum, hYZ_sum, hBM_frob, ⟨hd_lo, hd_hi⟩,
    ⟨hrecon_eq, hrecon_le⟩⟩

end InfoTheory.PaperProofs.CorrelatedSourcesBinaryAdderMac
