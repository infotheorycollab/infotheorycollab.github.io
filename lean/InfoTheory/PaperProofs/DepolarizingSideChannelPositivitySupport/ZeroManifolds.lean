import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.ClosedBkm
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Module 3a: Universal Zero Manifolds and Second Variation (Proposition 1)

Formalizes **Proposition 1 (`prop:zero-manifolds`)** of `depolarizing-side-channel-positivity`:
1. **Product manifold (`isStrictlyPos_kronecker`, `bkmMetric_kronecker_right`)**:
   For `τ ≻ 0` on `R`, `ν ≻ 0` with `Tr(ν) = 1` on `B`, and Hermitian `H` on `R`,
   `J_BKM(H ⊗ ν ‖ τ ⊗ ν) = J_BKM(H ‖ τ)`, independent of `ν` (hence of the channel `M`).
2. **Commuting manifold (`bkmMetric_commuting`)**:
   For `S0 ≻ 0` and Hermitian `L` commuting with `S0`, `J_BKM(L S0 ‖ S0) = Re Tr(L^2 S0)`.
3. **Exact second variation (`bkmSecondVar`, `resolvent_neumann_second`,
   `integral_Ioi_prod_inv_eq_divDiff_log`)**:
   The second-order coefficient `c_2` (Eq. (17)), the exact Neumann expansion identity up to
   second order, and the divided-difference integral identity
   `∫_0^∞ ∏_{j=1}^k (λ_j + t)⁻¹ dt = (-1)^k [λ_1,…,λ_k] ln` for `k ≥ 2`.
-/

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

noncomputable section

private lemma continuousOn_finset_prod' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x => ∏ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (h1.mul h2).congr fun x _ => by simp [Finset.prod_insert ha]

private lemma integrableOn_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    IntegrableOn (fun x => ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integrableOn_zero
  | insert a s ha ih =>
    have h1 := (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact h1.congr (Eventually.of_forall fun x => by simp [Finset.sum_insert ha])

private lemma setIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    ∫ x in S, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in S, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, IntegrableOn (f i) S := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : IntegrableOn (fun x => ∑ i ∈ s, f i x) S := integrableOn_finset_sum' s hfs
    simp only [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add hfa hsum, ih hfs]

/-! ### Section 1: Divided-Difference Integral Identity -/

/-- Recursive divided difference `[lam_0, …, lam_{k-1}] ln` for positive points `lam : Fin k → ℝ`. -/
def logDivDiff : {k : ℕ} → (Fin k → ℝ) → ℝ
  | 0, _ => 0
  | 1, lam => Real.log (lam 0)
  | k + 2, lam =>
    if lam 0 = lam ⟨k + 1, Nat.lt_succ_self _⟩ then
      (-1 : ℝ) ^ (k + 2) * ∫ t in Set.Ioi (0 : ℝ), (∏ j : Fin (k + 2), (lam j + t))⁻¹
    else
      (logDivDiff (fun i : Fin (k + 1) => lam i.succ) -
       logDivDiff (fun i : Fin (k + 1) => lam i.castSucc)) /
        (lam ⟨k + 1, Nat.lt_succ_self _⟩ - lam 0)

/-- Base case `k = 2`: `∫_0^∞ ((a + t)(b + t))⁻¹ dt = (-1)^2 [a, b] ln`. -/
lemma integral_Ioi_prod_inv_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Set.Ioi (0 : ℝ), ((a + t) * (b + t))⁻¹ =
      (-1 : ℝ) ^ 2 * logDivDiff ![a, b] := by
  have h1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  rw [h1, one_mul, logDivDiff]
  have h0 : (![a, b] : Fin 2 → ℝ) 0 = a := rfl
  have h2 : (![a, b] : Fin 2 → ℝ) ⟨1, Nat.lt_succ_self 1⟩ = b := rfl
  rw [h0, h2]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, h1, one_mul]
    congr 1; ext t; simp [Fin.prod_univ_two]
  · simp only [hab, ↓reduceIte, logDivDiff, Fin.succ_zero_eq_one, Fin.castSucc_zero,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [integral_Ioi_inv_mul_eq_inv_logMean ha hb, logMean_eq_div_log_div ha hb hab, Real.log_div ha.ne' hb.ne']
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
    field_simp [hba, hab']
    ring

/-- Integrability of `∏_{j : Fin (k + 2)} (lam j + t)⁻¹` on `(0, ∞)` whenever all `lam j > 0`. -/
lemma integrableOn_Ioi_prod_inv {k : ℕ} {lam : Fin (k + 2) → ℝ} (hlam : ∀ j, 0 < lam j) :
    IntegrableOn (fun t : ℝ => (∏ j : Fin (k + 2), (lam j + t))⁻¹) (Set.Ioi 0) := by
  obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty lam
  set m : ℝ := lam j0
  have hm_pos : 0 < m := hlam j0
  have hm_le : ∀ j, m ≤ lam j := fun j => by
    change m ≤ lam j; rw [← hj0]; exact Finset.inf'_le _ (Finset.mem_univ j)
  have hdom := (integrableOn_Ioi_inv_mul hm_pos hm_pos).const_mul (m⁻¹ ^ k)
  refine hdom.mono' ?_ ?_
  · have hcont : ContinuousOn (fun t : ℝ => (∏ j : Fin (k + 2), (lam j + t))⁻¹) (Set.Ioi 0) := by
      refine ContinuousOn.inv₀ ?_ fun t ht => ?_
      · refine Continuous.continuousOn ?_
        have hfp : ∀ (s : Finset (Fin (k + 2))), Continuous (fun t : ℝ => ∏ j ∈ s, (lam j + t)) := fun s => by
          induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert a s ha ih =>
            have h1 : Continuous (fun t : ℝ => lam a + t) := continuous_const.add continuous_id
            simp_rw [Finset.prod_insert ha]
            exact h1.mul ih
        exact hfp Finset.univ
      · exact (Finset.prod_pos (s := Finset.univ) fun j _ => add_pos (hlam j) (Set.mem_Ioi.mp ht)).ne'
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hprod_pos : 0 < ∏ j : Fin (k + 2), (lam j + t) :=
      Finset.prod_pos fun j _ => by linarith [hlam j]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hprod_pos.le)]
    have hprod_ge : (m + t) ^ (k + 2) ≤ ∏ j : Fin (k + 2), (lam j + t) := by
      have hfp_le : ∀ s : Finset (Fin (k + 2)), ∏ _j ∈ s, (m + t) ≤ ∏ j ∈ s, (lam j + t) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (add_le_add (hm_le a) le_rfl) ih
            (Finset.prod_nonneg fun _ _ => add_nonneg hm_pos.le ht0.le)
            (add_nonneg (hlam a).le ht0.le)
      calc (m + t) ^ (k + 2)
          = ∏ _j : Fin (k + 2), (m + t) := by simp [Finset.prod_const, Finset.card_univ]
        _ ≤ ∏ j : Fin (k + 2), (lam j + t) := hfp_le Finset.univ
    have hmt_ge : m ^ k * ((m + t) * (m + t)) ≤ (m + t) ^ (k + 2) := by
      have h1 : m ^ k ≤ (m + t) ^ k := pow_le_pow_left₀ hm_pos.le (by linarith) k
      have h2 : (m + t) ^ (k + 2) = (m + t) ^ k * ((m + t) * (m + t)) := by ring
      rw [h2]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hinv : (∏ j : Fin (k + 2), (lam j + t))⁻¹ ≤ (m ^ k * ((m + t) * (m + t)))⁻¹ :=
      inv_anti₀ (by positivity) (le_trans hmt_ge hprod_ge)
    calc (∏ j : Fin (k + 2), (lam j + t))⁻¹
        ≤ (m ^ k * ((m + t) * (m + t)))⁻¹ := hinv
      _ = m⁻¹ ^ k * ((m + t) * (m + t))⁻¹ := by rw [mul_inv, inv_pow]

/-- **Proposition 1 (divided-difference identity for all `k ≥ 2`)**:
`∫_0^∞ ∏_{j : Fin (k + 2)} (lam_j + t)⁻¹ dt = (-1)^(k + 2) * logDivDiff lam`. -/
theorem integral_Ioi_prod_inv_eq_divDiff_log :
    ∀ {k : ℕ} {lam : Fin (k + 2) → ℝ}, (∀ j, 0 < lam j) →
      ∫ t in Set.Ioi (0 : ℝ), (∏ j : Fin (k + 2), (lam j + t))⁻¹ =
        (-1 : ℝ) ^ (k + 2) * logDivDiff lam
  | 0, lam, hlam => by
    have hpair : lam = ![lam 0, lam 1] := by
      ext i; fin_cases i <;> rfl
    have h01 : (fun t : ℝ => (∏ j : Fin 2, (lam j + t))⁻¹) = fun t => ((lam 0 + t) * (lam 1 + t))⁻¹ := by
      ext t; simp [Fin.prod_univ_two]
    rw [h01, integral_Ioi_prod_inv_two (hlam 0) (hlam 1), ← hpair]
  | k + 1, lam, hlam => by
    set a := lam 0
    set b := lam ⟨k + 2, Nat.lt_succ_self _⟩
    by_cases hab : a = b
    · conv_rhs => rw [logDivDiff]
      simp only [show lam 0 = lam ⟨k + 2, Nat.lt_succ_self _⟩ from hab, ↓reduceIte]
      rw [← mul_assoc, ← pow_add, show (k + 1 + 2) + (k + 1 + 2) = 2 * (k + 3) by ring,
          pow_mul, neg_one_sq, one_pow, one_mul]
    · conv_rhs => rw [logDivDiff]
      simp only [show ¬(lam 0 = lam ⟨k + 2, Nat.lt_succ_self _⟩) from hab, ↓reduceIte]
      have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      have hsplit : ∀ t ∈ Set.Ioi (0 : ℝ),
          (∏ j : Fin (k + 3), (lam j + t))⁻¹ =
            (b - a)⁻¹ * ((∏ i : Fin (k + 2), (lam i.castSucc + t))⁻¹ -
                         (∏ i : Fin (k + 2), (lam i.succ + t))⁻¹) := fun t ht => by
        have ht0 : 0 < t := Set.mem_Ioi.mp ht
        have h1 : ∏ j : Fin (k + 3), (lam j + t) =
            (∏ i : Fin (k + 2), (lam i.castSucc + t)) * (b + t) := by
          rw [Fin.prod_univ_castSucc]; rfl
        have h2 : ∏ j : Fin (k + 3), (lam j + t) =
            (a + t) * (∏ i : Fin (k + 2), (lam i.succ + t)) :=
          Fin.prod_univ_succ fun j => lam j + t
        have hp1 : ∏ i : Fin (k + 2), (lam i.castSucc + t) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => (by linarith [hlam i.castSucc])
        have hp2 : ∏ i : Fin (k + 2), (lam i.succ + t) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => (by linarith [hlam i.succ])
        have ha_ne : a + t ≠ 0 := by linarith [hlam 0]
        have hb_ne : b + t ≠ 0 := by linarith [hlam ⟨k + 2, Nat.lt_succ_self _⟩]
        have hmid : (∏ i : Fin (k + 2), (lam i.castSucc + t)) * (b + t) =
            (a + t) * (∏ i : Fin (k + 2), (lam i.succ + t)) := by rw [← h1, h2]
        rw [h1]
        field_simp [hba, hp1, hp2, ha_ne, hb_ne]
        linear_combination hmid
      rw [setIntegral_congr_fun measurableSet_Ioi hsplit, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_sub
            (integrableOn_Ioi_prod_inv fun i => hlam i.castSucc)
            (integrableOn_Ioi_prod_inv fun i => hlam i.succ),
          integral_Ioi_prod_inv_eq_divDiff_log (fun i => hlam i.castSucc),
          integral_Ioi_prod_inv_eq_divDiff_log (fun i => hlam i.succ)]
      have hpow : (-1 : ℝ) ^ (k + 1 + 2) = -((-1 : ℝ) ^ (k + 2)) := by
        rw [show k + 1 + 2 = (k + 2) + 1 by ring, pow_succ]; ring
      have hb_eq : lam ⟨k + 1 + 1, Nat.lt_succ_self _⟩ = b := by congr 1
      have ha_eq : lam 0 = a := rfl
      rw [hpow, hb_eq, ha_eq]
      field_simp [hba]
      ring

/-! ### Section 2: Commuting Manifold (Proposition 1, Part 2) -/

/-- Elementary integral `∫_0^∞ x / (x + t)^2 dt = 1` for `x > 0`. -/
lemma integral_Ioi_mul_inv_sq {x : ℝ} (hx : 0 < x) :
    ∫ t in Set.Ioi (0 : ℝ), x * ((x + t) * (x + t))⁻¹ = 1 := by
  rw [MeasureTheory.integral_const_mul, integral_Ioi_inv_mul_eq_inv_logMean hx hx, logMean_self]
  exact mul_inv_cancel₀ hx.ne'

/-- Elementary integral `∫_0^∞ x^2 / (x + t)^3 dt = 1 / 2` for `x > 0`. -/
lemma integral_Ioi_sq_mul_inv_cube {x : ℝ} (hx : 0 < x) :
    ∫ t in Set.Ioi (0 : ℝ), x ^ 2 * ((x + t) ^ 3)⁻¹ = 1 / 2 := by
  have hprod : (fun t : ℝ => ((x + t) ^ 3)⁻¹) =
      fun t => (∏ _j : Fin 3, (x + t))⁻¹ := by
    ext t; simp
  have hint : IntegrableOn (fun t : ℝ => ((x + t) ^ 3)⁻¹) (Set.Ioi 0) := by
    rw [hprod]; exact integrableOn_Ioi_prod_inv (k := 1) (lam := fun _ => x) (fun _ => hx)
  have hval : ∫ t in Set.Ioi (0 : ℝ), ((x + t) ^ 3)⁻¹ = (2 * x ^ 2)⁻¹ := by
    have hftc : ∀ R : ℝ, 0 ≤ R →
        ∫ t in (0 : ℝ)..R, ((x + t) ^ 3)⁻¹ = (2 * x ^ 2)⁻¹ - (2 * (x + R) ^ 2)⁻¹ := fun R hR => by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt (fun u : ℝ => -(2 * (x + u) ^ 2)⁻¹) (((x + t) ^ 3)⁻¹) t := fun t ht => by
        rw [Set.uIcc_of_le hR] at ht
        have hpos : 0 < x + t := by linarith [ht.1]
        have hlin : HasDerivAt (fun u : ℝ => x + u) 1 t := (hasDerivAt_id t).const_add x
        have hsq : HasDerivAt (fun u : ℝ => 2 * (x + u) ^ 2) (4 * (x + t)) t := by
          have hm := (hlin.mul hlin).const_mul (2 : ℝ)
          convert hm using 1
          · funext u; simp [Pi.mul_apply]; ring
          · ring
        have hinv := (hsq.inv (by positivity)).neg
        convert hinv using 1
        field_simp [hpos.ne']; ring
      have hcont : ContinuousOn (fun t : ℝ => ((x + t) ^ 3)⁻¹) (Set.Icc 0 R) :=
        ContinuousOn.inv₀ ((continuousOn_const.add continuousOn_id).pow 3)
          fun t ht => pow_ne_zero 3 (add_pos_of_pos_of_nonneg hx ht.1).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable_of_Icc (μ := volume) hR)]
      ring
    have htend1 : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, ((x + t) ^ 3)⁻¹) atTop
        (𝓝 (∫ t in Set.Ioi (0 : ℝ), ((x + t) ^ 3)⁻¹)) :=
      MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
    have htend2 : Tendsto (fun R : ℝ => (2 * x ^ 2)⁻¹ - (2 * (x + R) ^ 2)⁻¹) atTop
        (𝓝 ((2 * x ^ 2)⁻¹ - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have h1 : Tendsto (fun R : ℝ => 2 * (x + R) ^ 2) atTop atTop := by
        have hlin : Tendsto (fun R : ℝ => x + R) atTop atTop :=
          tendsto_atTop_add_const_left atTop x tendsto_id
        have hsq : Tendsto (fun R : ℝ => (x + R) ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
        exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hsq
      exact tendsto_inv_atTop_zero.comp h1
    have heq : (fun R : ℝ => ∫ t in (0 : ℝ)..R, ((x + t) ^ 3)⁻¹) =ᶠ[atTop]
        fun R : ℝ => (2 * x ^ 2)⁻¹ - (2 * (x + R) ^ 2)⁻¹ := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR using hftc R hR
    have hlim := tendsto_nhds_unique (htend1.congr' heq) htend2
    linarith
  rw [MeasureTheory.integral_const_mul, hval]
  field_simp [hx.ne']

/-- **Proposition 1, Part 2 (Commuting Manifold, zeroth order)**:
If `S0 ≻ 0`, `L` is Hermitian, and `L * S0 = S0 * L`, then
`J_BKM(L S0 ‖ S0) = Re Tr(L^2 S0)`. -/
theorem bkmMetric_commuting {I : Type*} [Fintype I] [DecidableEq I]
    {S0 L : Matrix I I ℂ} (hS0 : IsStrictlyPos S0) (hLH : L.IsHermitian)
    (hcomm : L * S0 = S0 * L) :
    bkmMetric (L * S0) S0 = (L * L * S0).trace.re := by
  have hH := hS0.1.1
  have hLS0_H : (L * S0).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hLH.eq, hH.eq, hcomm]
  rw [bkmMetric_eq_resolvent_integral hLS0_H hS0]
  have hL_res : ∀ t : ℝ, 0 ≤ t → L * posResolvent S0 t = posResolvent S0 t * L := fun t ht => by
    have hcomm_t : (S0 + (t : ℂ) • 1) * L = L * (S0 + (t : ℂ) • 1) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hcomm]
    calc L * posResolvent S0 t
        = (posResolvent S0 t * (S0 + (t : ℂ) • 1)) * (L * posResolvent S0 t) := by
            rw [posResolvent_mul_left hS0 ht, Matrix.one_mul]
      _ = posResolvent S0 t * (((S0 + (t : ℂ) • 1) * L) * posResolvent S0 t) := by
            simp only [Matrix.mul_assoc]
      _ = posResolvent S0 t * (L * ((S0 + (t : ℂ) • 1) * posResolvent S0 t)) := by
            rw [hcomm_t]; simp only [Matrix.mul_assoc]
      _ = posResolvent S0 t * L := by
            rw [posResolvent_mul_right hS0 ht, Matrix.mul_one]
  generalize hUdef : (hH.eigenvectorUnitary : Matrix I I ℂ) = U
  have hUU : Uᴴ * U = 1 := by rw [← hUdef]; exact Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hS0_diag : S0 = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    rw [← hUdef]; exact hH.spectral_theorem
  have hS0_res : ∀ t : ℝ, 0 ≤ t →
      posResolvent S0 t = U * Matrix.diagonal (fun i => (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) * Uᴴ := fun t ht => by
    refine posResolvent_eq_of_mul_right hS0 ht ?_
    have hUU' : U * Uᴴ = 1 := by rw [← hUdef]; exact Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    have ht1 : (t : ℂ) • (1 : Matrix I I ℂ) = U * Matrix.diagonal (fun _ : I => (t : ℂ)) * Uᴴ := by
      have hd : Matrix.diagonal (fun _ : I => (t : ℂ)) = (t : ℂ) • (1 : Matrix I I ℂ) := by
        ext p q; by_cases h : p = q <;> simp [h]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU']
    have hadd_S0 : S0 + (t : ℂ) • (1 : Matrix I I ℂ) =
        U * Matrix.diagonal (fun i => ((hH.eigenvalues i + t : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => arg 1; rw [hS0_diag]
      rw [ht1, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext p q; by_cases h : p = q <;> simp [h]
    rw [hadd_S0]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have hdiag1 : Matrix.diagonal (fun i => ((hH.eigenvalues i + t : ℝ) : ℂ) * (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) = 1 := by
      rw [← Matrix.diagonal_one]; congr 1; ext i
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith [hS0.2 i]), Complex.ofReal_one]
    rw [hdiag1, Matrix.one_mul, hUU']
  have htr : ∀ t ∈ Set.Ioi (0 : ℝ),
      (L * S0 * posResolvent S0 t * (L * S0) * posResolvent S0 t).trace.re =
        ∑ i : I, ((Uᴴ * (L * L) * U) i i).re *
          (hH.eigenvalues i ^ 2 * ((hH.eigenvalues i + t) * (hH.eigenvalues i + t))⁻¹) := fun t ht => by
    have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
    have hprod_eq : L * S0 * posResolvent S0 t * (L * S0) * posResolvent S0 t =
        (L * L) * (S0 * posResolvent S0 t * S0 * posResolvent S0 t) := by
      have h1 : S0 * posResolvent S0 t * L = L * (S0 * posResolvent S0 t) := by
        rw [Matrix.mul_assoc, ← hL_res t ht0, ← Matrix.mul_assoc, ← hcomm, Matrix.mul_assoc]
      calc L * S0 * posResolvent S0 t * (L * S0) * posResolvent S0 t
          = L * (S0 * posResolvent S0 t * L) * S0 * posResolvent S0 t := by simp only [Matrix.mul_assoc]
        _ = L * (L * (S0 * posResolvent S0 t)) * S0 * posResolvent S0 t := by rw [h1]
        _ = (L * L) * (S0 * posResolvent S0 t * S0 * posResolvent S0 t) := by simp only [Matrix.mul_assoc]
    rw [hprod_eq, hS0_res t ht0]
    have hdiag :
        S0 * (U * Matrix.diagonal (fun i => (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) * Uᴴ) *
        S0 * (U * Matrix.diagonal (fun i => (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) * Uᴴ) =
        U * Matrix.diagonal (fun i =>
          ((hH.eigenvalues i ^ 2 * ((hH.eigenvalues i + t) * (hH.eigenvalues i + t))⁻¹ : ℝ) : ℂ)) * Uᴴ := by
      have hS0_pair : S0 * (U * Matrix.diagonal (fun i => (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) * Uᴴ) =
          U * Matrix.diagonal (fun i => ((hH.eigenvalues i * (hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) * Uᴴ := by
        conv_lhs => arg 1; rw [hS0_diag]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul,
            ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
        congr 2; ext i; push_cast; ring
      calc S0 * (U * Matrix.diagonal (fun i => (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) * Uᴴ) *
            S0 * (U * Matrix.diagonal (fun i => (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) * Uᴴ)
          = (S0 * (U * Matrix.diagonal (fun i => (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) * Uᴴ)) *
            (S0 * (U * Matrix.diagonal (fun i => (((hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) * Uᴴ)) := by
              simp only [Matrix.mul_assoc]
        _ = (U * Matrix.diagonal (fun i => ((hH.eigenvalues i * (hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i => ((hH.eigenvalues i * (hH.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) * Uᴴ) := by
              rw [hS0_pair]
        _ = _ := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul,
                  ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
              congr 2; congr 1; ext i; rw [← Complex.ofReal_mul]; congr 1; rw [mul_inv]; ring
    have htr_cyc : (L * L * (U * Matrix.diagonal (fun i =>
          ((hH.eigenvalues i ^ 2 * ((hH.eigenvalues i + t) * (hH.eigenvalues i + t))⁻¹ : ℝ) : ℂ)) * Uᴴ)).trace =
        (Uᴴ * (L * L) * U * Matrix.diagonal (fun i =>
          ((hH.eigenvalues i ^ 2 * ((hH.eigenvalues i + t) * (hH.eigenvalues i + t))⁻¹ : ℝ) : ℂ))).trace := by
      rw [← Matrix.mul_assoc (L * L), Matrix.trace_mul_comm]
      congr 1; simp only [Matrix.mul_assoc]
    rw [hdiag, htr_cyc]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi htr,
      setIntegral_finset_sum _ fun i _ =>
        ((integrableOn_Ioi_inv_mul (hS0.2 i) (hS0.2 i)).const_mul _).const_mul _]
  have hsum : ∀ i : I,
      ∫ t in Set.Ioi (0 : ℝ), ((Uᴴ * (L * L) * U) i i).re *
          (hH.eigenvalues i ^ 2 * ((hH.eigenvalues i + t) * (hH.eigenvalues i + t))⁻¹) =
        ((Uᴴ * (L * L) * U) i i).re * hH.eigenvalues i := fun i => by
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        integral_Ioi_inv_mul_eq_inv_logMean (hS0.2 i) (hS0.2 i), logMean_self]
    have hne : hH.eigenvalues i ≠ 0 := (hS0.2 i).ne'
    field_simp [hne]
  simp_rw [hsum]
  have htr_rhs : (L * L * S0).trace = (Uᴴ * (L * L) * U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))).trace := by
    have h1 := congrArg (fun M => (L * L * M).trace) hS0_diag
    rw [h1, ← Matrix.mul_assoc (L * L), Matrix.trace_mul_comm]
    congr 1; simp only [Matrix.mul_assoc]
  rw [htr_rhs]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-! ### Section 3: Product Manifold (Proposition 1, Part 1) -/

private lemma one_kron_one {I J : Type*} [DecidableEq I] [DecidableEq J] :
    ((1 : Matrix I I ℂ) ⊗ₖ (1 : Matrix J J ℂ)) = (1 : Matrix (I × J) (I × J) ℂ) := by
  ext ⟨i1, j1⟩ ⟨i2, j2⟩
  by_cases hi : i1 = i2 <;> by_cases hj : j1 = j2 <;>
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hi, hj, Prod.mk.injEq]

private lemma conjTranspose_kron {I J : Type*} (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨i1, j1⟩ ⟨i2, j2⟩
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']

/-- Strict positivity of Kronecker product `τ ⊗ₖ ν` for `τ ≻ 0` and `ν ≻ 0`. -/
lemma isStrictlyPos_kronecker {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {τ : Matrix I I ℂ} {ν : Matrix J J ℂ} (hτ : IsStrictlyPos τ) (hν : IsStrictlyPos ν) :
    IsStrictlyPos (τ ⊗ₖ ν) := by
  have hHτ := hτ.1.1
  have hHν := hν.1.1
  generalize hUτ : (hHτ.eigenvectorUnitary : Matrix I I ℂ) = Uτ
  generalize hUν : (hHν.eigenvectorUnitary : Matrix J J ℂ) = Uν
  have hUτ_mem : Uτ ∈ Matrix.unitaryGroup I ℂ := by rw [← hUτ]; exact hHτ.eigenvectorUnitary.2
  have hUν_mem : Uν ∈ Matrix.unitaryGroup J ℂ := by rw [← hUν]; exact hHν.eigenvectorUnitary.2
  have hU_mem : (Uτ ⊗ₖ Uν) * (Uτ ⊗ₖ Uν)ᴴ = 1 := by
    have h1 : Uτ * Uτᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hUτ_mem
    have h2 : Uν * Uνᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hUν_mem
    rw [conjTranspose_kron, ← Matrix.mul_kronecker_mul, h1, h2, one_kron_one]
  have hτ_diag : τ = Uτ * Matrix.diagonal (fun i => (hHτ.eigenvalues i : ℂ)) * Uτᴴ := by
    rw [← hUτ]; exact hHτ.spectral_theorem
  have hν_diag : ν = Uν * Matrix.diagonal (fun j => (hHν.eigenvalues j : ℂ)) * Uνᴴ := by
    rw [← hUν]; exact hHν.spectral_theorem
  set D : Matrix (I × J) (I × J) ℂ :=
    Matrix.diagonal (fun p : I × J => ((hHτ.eigenvalues p.1 * hHν.eigenvalues p.2 : ℝ) : ℂ))
  have hD_pos : IsStrictlyPos D := by
    have hHD : D.IsHermitian := by
      ext p q; by_cases h : p = q <;> simp [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply, h, eq_comm]
    have hquad : ∀ w : I × J → ℂ,
        star w ⬝ᵥ D.mulVec w =
          ((∑ p : I × J, (hHτ.eigenvalues p.1 * hHν.eigenvalues p.2) * ‖w p‖ ^ 2 : ℝ) : ℂ) := fun w => by
      rw [Complex.ofReal_sum]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, D]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h1 : star (w p) * (((hHτ.eigenvalues p.1 * hHν.eigenvalues p.2 : ℝ) : ℂ) * w p) =
          ((hHτ.eigenvalues p.1 * hHν.eigenvalues p.2 : ℝ) : ℂ) * (w p * (starRingEnd ℂ) (w p)) := by
        simp [Complex.star_def]; ring
      rw [h1, Complex.mul_conj, ← Complex.ofReal_mul, Complex.normSq_eq_norm_sq]
    have hpsd : D.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hHD, fun w => ?_⟩
      rw [hquad w, Complex.le_def]
      simp only [Complex.zero_re, Complex.ofReal_re, Complex.zero_im, Complex.ofReal_im, and_true]
      exact Finset.sum_nonneg fun p _ => mul_nonneg (mul_pos (hτ.2 p.1) (hν.2 p.2)).le (sq_nonneg _)
    refine ⟨hpsd, fun k => ?_⟩
    let w : I × J → ℂ := fun p => (hHD.eigenvectorUnitary : Matrix (I × J) (I × J) ℂ) p k
    have hw_norm : star w ⬝ᵥ w = 1 := eigenvec_norm_one hHD k
    have hsum : ∑ p : I × J, ‖w p‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hw_norm
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at hre
      have hn : ∀ p, (star (w p) * w p).re = ‖w p‖ ^ 2 := fun p => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simp_rw [hn] at hre; exact hre
    have hq : (star w ⬝ᵥ D.mulVec w).re = hHD.eigenvalues k := by
      rw [eigenvec_mulVec hHD k, dotProduct_smul, hw_norm, smul_eq_mul, mul_one, Complex.ofReal_re]
    change 0 < hHD.eigenvalues k
    rw [← hq, hquad w, Complex.ofReal_re]
    have hne : ∃ p : I × J, ‖w p‖ ^ 2 ≠ 0 := by
      by_contra hall; push Not at hall
      have : ∑ p : I × J, ‖w p‖ ^ 2 = 0 := Finset.sum_eq_zero fun p _ => hall p
      linarith
    obtain ⟨p0, hp0⟩ := hne
    exact Finset.sum_pos' (fun p _ => mul_nonneg (mul_pos (hτ.2 p.1) (hν.2 p.2)).le (sq_nonneg _))
      ⟨p0, Finset.mem_univ p0, mul_pos (mul_pos (hτ.2 p0.1) (hν.2 p0.2)) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hp0))⟩
  have hkron_eq : τ ⊗ₖ ν = (Uτ ⊗ₖ Uν) * D * (Uτ ⊗ₖ Uν)ᴴ := by
    have hD_kron : D = Matrix.diagonal (fun i => (hHτ.eigenvalues i : ℂ)) ⊗ₖ
        Matrix.diagonal (fun j => (hHν.eigenvalues j : ℂ)) := by
      ext ⟨i1, j1⟩ ⟨i2, j2⟩
      by_cases hi : i1 = i2 <;> by_cases hj : j1 = j2 <;>
        simp [D, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, hi, hj, Prod.mk.injEq]
    rw [conjTranspose_kron, hD_kron, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← hτ_diag, ← hν_diag]
  rw [hkron_eq]
  exact isStrictlyPos_unitary_conj hD_pos hU_mem

/-- **Proposition 1, Part 1 (Product Manifold, zeroth order)**:
For `τ ≻ 0` on `R`, `ν ≻ 0` with `Tr(ν) = 1` on `B`, and Hermitian `H` on `R`,
`J_BKM(H ⊗ ν ‖ τ ⊗ ν) = J_BKM(H ‖ τ)`, independent of `ν` (hence independent of the channel `M`). -/
theorem bkmMetric_kronecker_right {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {H τ : Matrix I I ℂ} {ν : Matrix J J ℂ}
    (hHH : H.IsHermitian) (hτ : IsStrictlyPos τ) (hν : IsStrictlyPos ν) (hν_tr : ν.trace = 1) :
    bkmMetric (H ⊗ₖ ν) (τ ⊗ₖ ν) = bkmMetric H τ := by
  have hHτ := hτ.1.1
  have hHν := hν.1.1
  have hHkron : (H ⊗ₖ ν).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_kron, hHH.eq, hHν.eq]
  have hτν : IsStrictlyPos (τ ⊗ₖ ν) := isStrictlyPos_kronecker hτ hν
  rw [bkmMetric_eq_resolvent_integral hHkron hτν, bkmMetric_eq_resolvent_integral hHH hτ]
  generalize hUτ : (hHτ.eigenvectorUnitary : Matrix I I ℂ) = Uτ
  generalize hUν : (hHν.eigenvectorUnitary : Matrix J J ℂ) = Uν
  have hUτ_mem : Uτ ∈ Matrix.unitaryGroup I ℂ := by rw [← hUτ]; exact hHτ.eigenvectorUnitary.2
  have hUν_mem : Uν ∈ Matrix.unitaryGroup J ℂ := by rw [← hUν]; exact hHν.eigenvectorUnitary.2
  have hUτ1 : Uτᴴ * Uτ = 1 := Matrix.mem_unitaryGroup_iff'.mp hUτ_mem
  have hUτ2 : Uτ * Uτᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hUτ_mem
  have hUν1 : Uνᴴ * Uν = 1 := Matrix.mem_unitaryGroup_iff'.mp hUν_mem
  have hUν2 : Uν * Uνᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hUν_mem
  have hτ_diag : τ = Uτ * Matrix.diagonal (fun i => (hHτ.eigenvalues i : ℂ)) * Uτᴴ := by
    rw [← hUτ]; exact hHτ.spectral_theorem
  have hν_diag : ν = Uν * Matrix.diagonal (fun j => (hHν.eigenvalues j : ℂ)) * Uνᴴ := by
    rw [← hUν]; exact hHν.spectral_theorem
  have hres_kron : ∀ t : ℝ, 0 ≤ t →
      posResolvent (τ ⊗ₖ ν) t =
        (Uτ ⊗ₖ Uν) *
          Matrix.diagonal (fun p : I × J => (((hHτ.eigenvalues p.1 * hHν.eigenvalues p.2 + t)⁻¹ : ℝ) : ℂ)) *
        (Uτ ⊗ₖ Uν)ᴴ := fun t ht => by
    refine posResolvent_eq_of_mul_right hτν ht ?_
    have hkron_eq : τ ⊗ₖ ν = (Uτ ⊗ₖ Uν) *
        Matrix.diagonal (fun p : I × J => ((hHτ.eigenvalues p.1 * hHν.eigenvalues p.2 : ℝ) : ℂ)) *
        (Uτ ⊗ₖ Uν)ᴴ := by
      have hD_kron : Matrix.diagonal (fun p : I × J => ((hHτ.eigenvalues p.1 * hHν.eigenvalues p.2 : ℝ) : ℂ)) =
          Matrix.diagonal (fun i => (hHτ.eigenvalues i : ℂ)) ⊗ₖ
          Matrix.diagonal (fun j => (hHν.eigenvalues j : ℂ)) := by
        ext ⟨i1, j1⟩ ⟨i2, j2⟩
        by_cases hi : i1 = i2 <;> by_cases hj : j1 = j2 <;>
          simp [Matrix.kroneckerMap_apply, hi, hj, Prod.mk.injEq]
      rw [conjTranspose_kron, hD_kron, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          ← hτ_diag, ← hν_diag]
    have hU1 : (Uτ ⊗ₖ Uν)ᴴ * (Uτ ⊗ₖ Uν) = 1 := by
      rw [conjTranspose_kron, ← Matrix.mul_kronecker_mul, hUτ1, hUν1, one_kron_one]
    have hU2 : (Uτ ⊗ₖ Uν) * (Uτ ⊗ₖ Uν)ᴴ = 1 := by
      rw [conjTranspose_kron, ← Matrix.mul_kronecker_mul, hUτ2, hUν2, one_kron_one]
    rw [hkron_eq]
    have hadd : (Uτ ⊗ₖ Uν) *
          Matrix.diagonal (fun p : I × J => ((hHτ.eigenvalues p.1 * hHν.eigenvalues p.2 : ℝ) : ℂ)) *
          (Uτ ⊗ₖ Uν)ᴴ + (t : ℂ) • (1 : Matrix (I × J) (I × J) ℂ) =
        (Uτ ⊗ₖ Uν) *
          Matrix.diagonal (fun p : I × J => ((hHτ.eigenvalues p.1 * hHν.eigenvalues p.2 + t : ℝ) : ℂ)) *
          (Uτ ⊗ₖ Uν)ᴴ := by
      have ht1 : (t : ℂ) • (1 : Matrix (I × J) (I × J) ℂ) =
          (Uτ ⊗ₖ Uν) * Matrix.diagonal (fun _ : I × J => (t : ℂ)) * (Uτ ⊗ₖ Uν)ᴴ := by
        have hd : Matrix.diagonal (fun _ : I × J => (t : ℂ)) = (t : ℂ) • (1 : Matrix (I × J) (I × J) ℂ) := by
          ext p q; by_cases h : p = q <;> simp [h]
        rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU2]
      rw [ht1, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext p q; by_cases h : p = q <;> simp [h]
    rw [hadd]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Uτ ⊗ₖ Uν)ᴴ (Uτ ⊗ₖ Uν), hU1, Matrix.one_mul]
    rw [← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have hdiag1 : Matrix.diagonal (fun p : I × J =>
        ((hHτ.eigenvalues p.1 * hHν.eigenvalues p.2 + t : ℝ) : ℂ) *
        (((hHτ.eigenvalues p.1 * hHν.eigenvalues p.2 + t)⁻¹ : ℝ) : ℂ)) = 1 := by
      rw [← Matrix.diagonal_one]; congr 1; ext p
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by nlinarith [hτ.2 p.1, hν.2 p.2]), Complex.ofReal_one]
    rw [hdiag1, Matrix.one_mul, hU2]
  set H' : Matrix I I ℂ := Uτᴴ * H * Uτ
  have hH'_H : H'.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hHH.eq, ← Matrix.mul_assoc]
  have htr_kron : ∀ t ∈ Set.Ioi (0 : ℝ),
      ((H ⊗ₖ ν) * posResolvent (τ ⊗ₖ ν) t * (H ⊗ₖ ν) * posResolvent (τ ⊗ₖ ν) t).trace.re =
        ∑ i1 : I, ∑ i2 : I, ∑ j : J,
          ‖H' i1 i2‖ ^ 2 * hHν.eigenvalues j ^ 2 *
            ((hHτ.eigenvalues i1 * hHν.eigenvalues j + t) *
             (hHτ.eigenvalues i2 * hHν.eigenvalues j + t))⁻¹ := fun t ht => by
    have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
    rw [hres_kron t ht0]
    set D : Matrix (I × J) (I × J) ℂ :=
      Matrix.diagonal (fun p : I × J => (((hHτ.eigenvalues p.1 * hHν.eigenvalues p.2 + t)⁻¹ : ℝ) : ℂ))
    have hconj : (Uτ ⊗ₖ Uν)ᴴ * (H ⊗ₖ ν) * (Uτ ⊗ₖ Uν) = H' ⊗ₖ Matrix.diagonal (fun j => (hHν.eigenvalues j : ℂ)) := by
      rw [conjTranspose_kron, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      congr 1
      have hν_conj : Uνᴴ * ν * Uν = Matrix.diagonal (fun j => (hHν.eigenvalues j : ℂ)) := by
        conv_lhs => rw [hν_diag]
        simp only [Matrix.mul_assoc, hUν1, Matrix.mul_one]
        rw [← Matrix.mul_assoc Uνᴴ Uν, hUν1, Matrix.one_mul]
      exact hν_conj
    have hcyc : ((H ⊗ₖ ν) * ((Uτ ⊗ₖ Uν) * D * (Uτ ⊗ₖ Uν)ᴴ) * (H ⊗ₖ ν) * ((Uτ ⊗ₖ Uν) * D * (Uτ ⊗ₖ Uν)ᴴ)).trace =
        (((H' ⊗ₖ Matrix.diagonal (fun j => (hHν.eigenvalues j : ℂ))) * D) *
         ((H' ⊗ₖ Matrix.diagonal (fun j => (hHν.eigenvalues j : ℂ))) * D)).trace := by
      have h1 := Matrix.trace_mul_comm
        ((H ⊗ₖ ν) * ((Uτ ⊗ₖ Uν) * D * (Uτ ⊗ₖ Uν)ᴴ) * (H ⊗ₖ ν) * ((Uτ ⊗ₖ Uν) * D)) (Uτ ⊗ₖ Uν)ᴴ
      simp only [Matrix.mul_assoc] at h1 ⊢
      rw [h1]
      have hL : (Uτ ⊗ₖ Uν)ᴴ * ((H ⊗ₖ ν) * ((Uτ ⊗ₖ Uν) * (D * ((Uτ ⊗ₖ Uν)ᴴ * ((H ⊗ₖ ν) * ((Uτ ⊗ₖ Uν) * D)))))) =
          (((Uτ ⊗ₖ Uν)ᴴ * (H ⊗ₖ ν) * (Uτ ⊗ₖ Uν)) * D) * (((Uτ ⊗ₖ Uν)ᴴ * (H ⊗ₖ ν) * (Uτ ⊗ₖ Uν)) * D) := by
        simp only [Matrix.mul_assoc]
      rw [hL, hconj]; simp only [Matrix.mul_assoc]
    have htr_sq : ∀ (A : Matrix (I × J) (I × J) ℂ),
        (A * A).trace.re = ∑ i1 : I, ∑ i2 : I, ∑ j : J, ∑ j2 : J, (A (i1, j) (i2, j2) * A (i2, j2) (i1, j)).re := fun A => by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Complex.re_sum]
      refine Finset.sum_congr rfl fun i1 _ => ?_
      rw [Finset.sum_comm]
    rw [hcyc, htr_sq]
    refine Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun i2 _ => Finset.sum_congr rfl fun j _ => ?_
    have hdiag_eval : ∀ (a b : I) (c d : J),
        ((H' ⊗ₖ Matrix.diagonal (fun k => (hHν.eigenvalues k : ℂ))) * D) (a, c) (b, d) =
          if c = d then H' a b * (hHν.eigenvalues c : ℂ) *
            (((hHτ.eigenvalues b * hHν.eigenvalues c + t)⁻¹ : ℝ) : ℂ) else 0 := fun a b c d => by
      simp only [D, Matrix.mul_diagonal, Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
      by_cases hcd : c = d
      · subst hcd; simp
      · simp [hcd]
    simp_rw [hdiag_eval]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      have hstar : H' i2 i1 = star (H' i1 i2) := (congrFun (congrFun hH'_H.eq i2) i1).symm
      rw [hstar]
      have hnorm : H' i1 i2 * star (H' i1 i2) = ((‖H' i1 i2‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hrew : H' i1 i2 * (hHν.eigenvalues j : ℂ) * (((hHτ.eigenvalues i2 * hHν.eigenvalues j + t)⁻¹ : ℝ) : ℂ) *
          (star (H' i1 i2) * (hHν.eigenvalues j : ℂ) * (((hHτ.eigenvalues i1 * hHν.eigenvalues j + t)⁻¹ : ℝ) : ℂ)) =
          ((‖H' i1 i2‖ ^ 2 * hHν.eigenvalues j ^ 2 *
            ((hHτ.eigenvalues i1 * hHν.eigenvalues j + t) * (hHτ.eigenvalues i2 * hHν.eigenvalues j + t))⁻¹ : ℝ) : ℂ) := by
        have : H' i1 i2 * (hHν.eigenvalues j : ℂ) * (((hHτ.eigenvalues i2 * hHν.eigenvalues j + t)⁻¹ : ℝ) : ℂ) *
            (star (H' i1 i2) * (hHν.eigenvalues j : ℂ) * (((hHτ.eigenvalues i1 * hHν.eigenvalues j + t)⁻¹ : ℝ) : ℂ)) =
            (H' i1 i2 * star (H' i1 i2)) * ((hHν.eigenvalues j : ℂ) ^ 2 *
            ((((hHτ.eigenvalues i1 * hHν.eigenvalues j + t)⁻¹ : ℝ) : ℂ) *
             (((hHτ.eigenvalues i2 * hHν.eigenvalues j + t)⁻¹ : ℝ) : ℂ))) := by ring
        rw [this, hnorm, mul_inv]; push_cast; ring
      rw [hrew, Complex.ofReal_re]
    · intro j2 _ hj2; simp [Ne.symm hj2]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have htr_base : ∀ t ∈ Set.Ioi (0 : ℝ),
      (H * posResolvent τ t * H * posResolvent τ t).trace.re =
        ∑ i1 : I, ∑ i2 : I, ‖H' i1 i2‖ ^ 2 * ((hHτ.eigenvalues i1 + t) * (hHτ.eigenvalues i2 + t))⁻¹ := fun t ht => by
    have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
    have hres_τ : posResolvent τ t = Uτ * Matrix.diagonal (fun i => (((hHτ.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) * Uτᴴ := by
      refine posResolvent_eq_of_mul_right hτ ht0 ?_
      have ht1 : (t : ℂ) • (1 : Matrix I I ℂ) = Uτ * Matrix.diagonal (fun _ : I => (t : ℂ)) * Uτᴴ := by
        have hd : Matrix.diagonal (fun _ : I => (t : ℂ)) = (t : ℂ) • (1 : Matrix I I ℂ) := by
          ext p q; by_cases h : p = q <;> simp [h]
        rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUτ2]
      have hadd_τ : τ + (t : ℂ) • (1 : Matrix I I ℂ) =
          Uτ * Matrix.diagonal (fun i => ((hHτ.eigenvalues i + t : ℝ) : ℂ)) * Uτᴴ := by
        conv_lhs => arg 1; rw [hτ_diag]
        rw [ht1, ← Matrix.add_mul, ← Matrix.mul_add]
        congr 2; ext p q; by_cases h : p = q <;> simp [h]
      rw [hadd_τ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uτᴴ Uτ, hUτ1, Matrix.one_mul,
          ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      have hdiag1 : Matrix.diagonal (fun i => ((hHτ.eigenvalues i + t : ℝ) : ℂ) * (((hHτ.eigenvalues i + t)⁻¹ : ℝ) : ℂ)) = 1 := by
        rw [← Matrix.diagonal_one]; congr 1; ext i
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by linarith [hτ.2 i]), Complex.ofReal_one]
      rw [hdiag1, Matrix.one_mul, hUτ2]
    rw [hres_τ]
    set Dτ : Matrix I I ℂ := Matrix.diagonal (fun i => (((hHτ.eigenvalues i + t)⁻¹ : ℝ) : ℂ))
    have hcyc : (H * (Uτ * Dτ * Uτᴴ) * H * (Uτ * Dτ * Uτᴴ)).trace = ((H' * Dτ) * (H' * Dτ)).trace := by
      have h1 := Matrix.trace_mul_comm (H * (Uτ * Dτ * Uτᴴ) * H * (Uτ * Dτ)) Uτᴴ
      simp only [Matrix.mul_assoc] at h1 ⊢
      rw [h1]
      simp only [H', Matrix.mul_assoc]
    have htr_sq_I : ∀ (A : Matrix I I ℂ), (A * A).trace.re = ∑ i1 : I, ∑ i2 : I, (A i1 i2 * A i2 i1).re := fun A => by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    rw [hcyc, htr_sq_I]
    refine Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun i2 _ => ?_
    have hhd : ∀ a b : I, (H' * Dτ) a b = H' a b * (((hHτ.eigenvalues b + t)⁻¹ : ℝ) : ℂ) := fun a b => by
      simp [Dτ, Matrix.mul_diagonal]
    rw [hhd i1 i2, hhd i2 i1]
    have hstar : H' i2 i1 = star (H' i1 i2) := (congrFun (congrFun hH'_H.eq i2) i1).symm
    rw [hstar]
    have hnorm : H' i1 i2 * star (H' i1 i2) = ((‖H' i1 i2‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hrew : H' i1 i2 * (((hHτ.eigenvalues i2 + t)⁻¹ : ℝ) : ℂ) *
        (star (H' i1 i2) * (((hHτ.eigenvalues i1 + t)⁻¹ : ℝ) : ℂ)) =
        ((‖H' i1 i2‖ ^ 2 * ((hHτ.eigenvalues i1 + t) * (hHτ.eigenvalues i2 + t))⁻¹ : ℝ) : ℂ) := by
      have : H' i1 i2 * (((hHτ.eigenvalues i2 + t)⁻¹ : ℝ) : ℂ) *
          (star (H' i1 i2) * (((hHτ.eigenvalues i1 + t)⁻¹ : ℝ) : ℂ)) =
          (H' i1 i2 * star (H' i1 i2)) *
          ((((hHτ.eigenvalues i1 + t)⁻¹ : ℝ) : ℂ) * (((hHτ.eigenvalues i2 + t)⁻¹ : ℝ) : ℂ)) := by ring
      rw [this, hnorm, mul_inv]; push_cast; ring
    rw [hrew, Complex.ofReal_re]
  rw [setIntegral_congr_fun measurableSet_Ioi htr_kron,
      setIntegral_congr_fun measurableSet_Ioi htr_base]
  rw [setIntegral_finset_sum _ fun i1 _ =>
        integrableOn_finset_sum' _ fun i2 _ =>
          integrableOn_finset_sum' _ fun j _ =>
            (integrableOn_Ioi_inv_mul (mul_pos (hτ.2 i1) (hν.2 j)) (mul_pos (hτ.2 i2) (hν.2 j))).const_mul _,
      setIntegral_finset_sum _ fun i1 _ =>
        integrableOn_finset_sum' _ fun i2 _ =>
          (integrableOn_Ioi_inv_mul (hτ.2 i1) (hτ.2 i2)).const_mul _]
  refine Finset.sum_congr rfl fun i1 _ => ?_
  rw [setIntegral_finset_sum _ fun i2 _ =>
        integrableOn_finset_sum' _ fun j _ =>
          (integrableOn_Ioi_inv_mul (mul_pos (hτ.2 i1) (hν.2 j)) (mul_pos (hτ.2 i2) (hν.2 j))).const_mul _,
      setIntegral_finset_sum _ fun i2 _ =>
        (integrableOn_Ioi_inv_mul (hτ.2 i1) (hτ.2 i2)).const_mul _]
  refine Finset.sum_congr rfl fun i2 _ => ?_
  rw [setIntegral_finset_sum _ fun j _ =>
        (integrableOn_Ioi_inv_mul (mul_pos (hτ.2 i1) (hν.2 j)) (mul_pos (hτ.2 i2) (hν.2 j))).const_mul _,
      MeasureTheory.integral_const_mul, integral_Ioi_inv_mul_eq_inv_logMean (hτ.2 i1) (hτ.2 i2)]
  have hsum_ν : ∑ j : J, hHν.eigenvalues j = 1 := by
    have htr_eq : ν.trace = ∑ j : J, (hHν.eigenvalues j : ℂ) := by
      have h1 := congrArg Matrix.trace hν_diag
      rw [h1, Matrix.trace_mul_cycle, hUν1, Matrix.one_mul]
      simp [Matrix.trace, Matrix.diag]
    have hre := congrArg Complex.re (hν_tr.symm.trans htr_eq)
    simpa [Complex.re_sum] using hre.symm
  have hterm : ∀ j : J,
      ∫ t in Set.Ioi (0 : ℝ), ‖H' i1 i2‖ ^ 2 * hHν.eigenvalues j ^ 2 *
          ((hHτ.eigenvalues i1 * hHν.eigenvalues j + t) *
           (hHτ.eigenvalues i2 * hHν.eigenvalues j + t))⁻¹ =
        hHν.eigenvalues j * (‖H' i1 i2‖ ^ 2 * (logMean (hHτ.eigenvalues i1) (hHτ.eigenvalues i2))⁻¹) := fun j => by
    rw [MeasureTheory.integral_const_mul,
        integral_Ioi_inv_mul_eq_inv_logMean (mul_pos (hτ.2 i1) (hν.2 j)) (mul_pos (hτ.2 i2) (hν.2 j))]
    have hLscale : logMean (hHτ.eigenvalues i1 * hHν.eigenvalues j) (hHτ.eigenvalues i2 * hHν.eigenvalues j) =
        hHν.eigenvalues j * logMean (hHτ.eigenvalues i1) (hHτ.eigenvalues i2) := by
      rw [mul_comm (hHτ.eigenvalues i1), mul_comm (hHτ.eigenvalues i2)]
      exact logMean_mul_left (hν.2 j) (hτ.2 i1) (hτ.2 i2)
    rw [hLscale, mul_inv]
    have hne : hHν.eigenvalues j ≠ 0 := (hν.2 j).ne'
    field_simp [hne]
  simp_rw [hterm]
  rw [← Finset.sum_mul, hsum_ν, one_mul]

/-! ### Section 4: Exact Second-Order Variation Coefficient `c_2` (Eq. (17)) -/

/-- Exact second-order BKM variation coefficient `c_2` of Proposition 1, Part 3 (Eq. (17)):
`∫_0^∞ Re Tr[Y G Y G + 2 X G X G S G S G + X G S G X G S G - 2 Y G S G X G - 2 Y G X G S G] dt`
where `G(t) = (S0 + t I)⁻¹`. -/
def bkmSecondVar {I : Type*} [Fintype I] [DecidableEq I]
    (S0 X S Y : Matrix I I ℂ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ),
    let G := posResolvent S0 t
    (Y * G * Y * G +
     (2 : ℂ) • (X * G * X * G * S * G * S * G) +
     X * G * S * G * X * G * S * G -
     (2 : ℂ) • (Y * G * S * G * X * G) -
     (2 : ℂ) • (Y * G * X * G * S * G)).trace.re

/-- Exact algebraic resolvent identity up to second order:
for `A = S0 + t I` and `R = A⁻¹`, if `(A + ε S) * R_ε = 1`, then
`R_ε = R - ε R S R + ε^2 R S R S R - ε^3 R S R S R S R_ε`. -/
lemma resolvent_neumann_second {I : Type*} [Fintype I] [DecidableEq I]
    {A R S Rε : Matrix I I ℂ} {ε : ℝ}
    (hRA : R * A = 1) (hARε : (A + (ε : ℂ) • S) * Rε = 1) :
    Rε = R - (ε : ℂ) • (R * S * R) + ((ε : ℂ) ^ 2) • (R * S * R * S * R) -
      ((ε : ℂ) ^ 3) • (R * S * R * S * R * S * Rε) := by
  have h1 : Rε = R - (ε : ℂ) • (R * S * Rε) := by
    have hmul : R * ((A + (ε : ℂ) • S) * Rε) = R := by rw [hARε, Matrix.mul_one]
    rw [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc R A, hRA, Matrix.one_mul,
        Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc] at hmul
    exact eq_sub_of_add_eq hmul
  conv_lhs => rw [h1]
  conv_lhs => arg 2; arg 2; rw [h1]
  conv_lhs => arg 2; arg 2; arg 2; arg 2; rw [h1]
  have h2 : (ε : ℂ) ^ 2 = (ε : ℂ) * (ε : ℂ) := sq _
  have h3 : (ε : ℂ) ^ 3 = (ε : ℂ) * ((ε : ℂ) * (ε : ℂ)) := by ring
  rw [h2, h3]
  simp only [Matrix.mul_sub, Matrix.mul_smul, smul_sub, smul_smul, Matrix.mul_assoc]
  module

end

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
