import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.ChristoffelDarboux
import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.KrawtchoukPeeling
import Mathlib.Analysis.SpecificLimits.Basic
import Lean.Util.CollectAxioms

/-! The real Krawtchouk polynomial and its affine Jacobi representation. -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Finset Polynomial Set Filter
open scoped Topology

private lemma realChoose_mul_factorial (x : ℝ) (k : ℕ) :
    (k.factorial : ℝ) * realChoose x k = ∏ i ∈ Finset.range k, (x - (i : ℝ)) := by
  induction k with
  | zero => simp [realChoose]
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, realChoose, Finset.prod_range_succ, ← ih]
    field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]

private lemma choosePoly_eval_eq_realChoose (x : ℝ) (k : ℕ) :
    (GilbertVarshamovStoppedSieve.choosePoly k).eval x = realChoose x k := by
  unfold GilbertVarshamovStoppedSieve.choosePoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [← realChoose_mul_factorial]
  field_simp [Nat.factorial_ne_zero]

/-- The polynomial representation evaluates to the Delsarte Krawtchouk function at every real input. -/
theorem krawtchoukPoly_eval_eq (n k : ℕ) (x : ℝ) :
    (GilbertVarshamovStoppedSieve.krawtchoukPoly n k).eval x = krawtchouk n k x := by
  unfold GilbertVarshamovStoppedSieve.krawtchoukPoly krawtchouk
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_X, choosePoly_eval_eq_realChoose]

/-- The three-term recurrence holds for the Delsarte polynomial on all of `ℝ`. -/
theorem krawtchouk_three_term_real {n k : ℕ} (hk : k < n) (x : ℝ) :
    ((n : ℝ) - 2 * x) * krawtchouk n k x =
      ((k : ℝ) + 1) * krawtchouk n (k + 1) x +
        if k = 0 then 0 else ((n - k + 1 : ℕ) : ℝ) * krawtchouk n (k - 1) x := by
  have h := congrArg (Polynomial.eval x) (GilbertVarshamovStoppedSieve.krawtchouk_three_term n k hk)
  by_cases h0 : k = 0 <;>
    simpa only [h0, ite_true, ite_false, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X, krawtchoukPoly_eval_eq,
      Nat.cast_add, Nat.cast_one] using h

/-- The smallest root of the actual real `K_(p+1)` used in the Delsarte program. -/
def krawtchoukSmallestRoot (n p : ℕ) : ℝ := GilbertVarshamovStoppedSieve.krawtchoukMinRoot n p

/-- The root is attained and is no larger than any real root of the same polynomial. -/
theorem krawtchoukSmallestRoot_isLeast {n p : ℕ} (hp : p < n) :
    IsLeast {x : ℝ | krawtchouk n (p + 1) x = 0} (krawtchoukSmallestRoot n p) := by
  obtain ⟨hroot, hleast⟩ := GilbertVarshamovStoppedSieve.krawtchoukMinRoot_is_smallest_root n p hp
  refine ⟨?_, ?_⟩
  · simpa only [Set.mem_ofPred_eq, krawtchoukSmallestRoot, krawtchoukPoly_eval_eq] using hroot
  · intro x hx
    apply hleast x
    rw [krawtchoukPoly_eval_eq]
    exact hx

private lemma jacobiEntry_affine (n p : ℕ) (i j : Fin (p + 1)) :
    GilbertVarshamovStoppedSieve.krawtchoukJacobi n p i j =
      (if i = j then (n : ℝ) / 2 else 0) - jacobiEntry n (p + 1) i j / 2 := by
  by_cases h : i = j
  · subst j
    simp [GilbertVarshamovStoppedSieve.krawtchoukJacobi, jacobiEntry]
  · simp only [GilbertVarshamovStoppedSieve.krawtchoukJacobi, jacobiEntry, jacobiSubdiag, ite_eq_right h]
    split_ifs <;> ring

private lemma smallestRoot_shifted_eigenvector (n p : ℕ) :
    ∃ v : Fin (p + 1) → ℝ, (∃ j, v j ≠ 0) ∧
      (GilbertVarshamovStoppedSieve.krawtchoukJacobi n p).mulVec v = krawtchoukSmallestRoot n p • v := by
  let H := GilbertVarshamovStoppedSieve.krawtchoukJacobi_isHermitian n p
  have hmem : krawtchoukSmallestRoot n p ∈ (Finset.univ : Finset (Fin (p + 1))).image H.eigenvalues :=
    Finset.min'_mem _ (Finset.Nonempty.image Finset.univ_nonempty H.eigenvalues)
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
  let v : Fin (p + 1) → ℝ := ⇑(H.eigenvectorBasis i)
  refine ⟨v, ?_, ?_⟩
  · by_contra! hz
    have hv_zero : v = 0 := funext hz
    have hnorm : ‖H.eigenvectorBasis i‖ = 1 := H.eigenvectorBasis.orthonormal.1 i
    have hzero : ‖H.eigenvectorBasis i‖ = 0 := by
      rw [norm_eq_zero]
      exact WithLp.ofLp_injective _ hv_zero
    linarith
  · rw [← hi]
    exact H.mulVec_eigenvectorBasis i

/-- The least root corresponds to an eigenvector of the unshifted Jacobi matrix. -/
theorem krawtchoukSmallestRoot_jacobi_eigenvector (n p : ℕ) :
    ∃ v : Fin (p + 1) → ℝ, (∃ j, v j ≠ 0) ∧
      ∀ i : Fin (p + 1), ∑ j : Fin (p + 1), jacobiEntry n (p + 1) i j * v j =
        ((n : ℝ) - 2 * krawtchoukSmallestRoot n p) * v i := by
  obtain ⟨v, hv, hmatrix⟩ := smallestRoot_shifted_eigenvector n p
  refine ⟨v, hv, fun i => ?_⟩
  have hrow := congrFun hmatrix i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, jacobiEntry_affine] at hrow
  simp_rw [sub_mul, div_mul_eq_mul_div] at hrow
  rw [Finset.sum_sub_distrib, ← Finset.sum_div] at hrow
  have hdiag : (∑ j : Fin (p + 1), (if i = j then (n : ℝ) / 2 else 0) * v j) =
      (n : ℝ) / 2 * v i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  rw [hdiag] at hrow
  linarith

/-- The exact Gershgorin lower bound at degree `t + 1`. -/
theorem krawtchoukSmallestRoot_ge_gershgorin {n t : ℕ} (ht : 1 ≤ t) (h2t : 2 * t ≤ n) :
    (n : ℝ) / 2 - Real.sqrt ((t : ℝ) * ((n - t + 1 : ℕ) : ℝ)) ≤ krawtchoukSmallestRoot n t := by
  obtain ⟨v, hv, hrow⟩ := krawtchoukSmallestRoot_jacobi_eigenvector n t
  have h := (gershgorin_tridiagonal_bound ht h2t hv hrow).2
  linarith


private lemma krawtchouk_no_common_consecutive_zero {n : ℕ} (p : ℕ) (hp : p < n) (x : ℝ) :
    ¬ (krawtchouk n p x = 0 ∧ krawtchouk n (p + 1) x = 0) := by
  induction p with
  | zero => simp [krawtchouk, realChoose]
  | succ p ih =>
    rintro ⟨h₀, h₁⟩
    have h := krawtchouk_three_term_real hp x
    rw [h₀, h₁, ite_eq_right (Nat.succ_ne_zero p), mul_zero, mul_zero, zero_add] at h
    have hpos : 0 < (((n - (p + 1) + 1 : ℕ)) : ℝ) := by positivity
    have hz := (mul_eq_zero.mp h.symm).resolve_left hpos.ne'
    exact (ih (by omega)) ⟨hz, h₀⟩

private lemma jacobi_shifted_castSucc (n p : ℕ) (i j : Fin (p + 1)) :
    GilbertVarshamovStoppedSieve.krawtchoukJacobi n (p + 1) i.castSucc j.castSucc =
      GilbertVarshamovStoppedSieve.krawtchoukJacobi n p i j := by
  simp only [GilbertVarshamovStoppedSieve.krawtchoukJacobi, Fin.castSucc_inj, Fin.val_castSucc]

private lemma krawtchoukSmallestRoot_step_le (n p : ℕ) :
    krawtchoukSmallestRoot n (p + 1) ≤ krawtchoukSmallestRoot n p := by
  let J := GilbertVarshamovStoppedSieve.krawtchoukJacobi n p
  let J' := GilbertVarshamovStoppedSieve.krawtchoukJacobi n (p + 1)
  obtain ⟨v, ⟨j, hj⟩, hv⟩ := smallestRoot_shifted_eigenvector n p
  let u : Fin (p + 2) → ℝ := Fin.snoc v 0
  have hdot : u ⬝ᵥ u = v ⬝ᵥ v := by
    unfold dotProduct
    rw [Fin.sum_univ_castSucc]
    simp [u]
  have hrow (i : Fin (p + 1)) : J'.mulVec u i.castSucc = J.mulVec v i := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_castSucc]
    simp [J, J', u, jacobi_shifted_castSucc]
  have hquad : u ⬝ᵥ (J'.mulVec u) = v ⬝ᵥ (J.mulVec v) := by
    unfold dotProduct
    rw [Fin.sum_univ_castSucc]
    simp only [u, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
    exact Finset.sum_congr rfl (fun i _ => by rw [hrow i])
  have hpos : 0 < v ⬝ᵥ v := by
    refine (mul_self_pos.mpr hj).trans_le ?_
    exact Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg (v i)) (mem_univ j)
  have hray := GilbertVarshamovStoppedSieve.krawtchouk_rayleigh_le n (p + 1) u
  change krawtchoukSmallestRoot n (p + 1) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (J'.mulVec u) at hray
  change J.mulVec v = krawtchoukSmallestRoot n p • v at hv
  rw [hdot, hquad, hv, dotProduct_smul, smul_eq_mul] at hray
  exact le_of_mul_le_mul_right hray hpos

/-- Consecutive smallest roots are strictly ordered throughout the finite degree range. -/
theorem krawtchoukSmallestRoot_step_lt {n p : ℕ} (hp : p + 1 < n) :
    krawtchoukSmallestRoot n (p + 1) < krawtchoukSmallestRoot n p := by
  apply lt_of_le_of_ne (krawtchoukSmallestRoot_step_le n p)
  intro heq
  have h₀ : krawtchouk n (p + 1) (krawtchoukSmallestRoot n p) = 0 :=
    (krawtchoukSmallestRoot_isLeast (by omega : p < n)).1
  have h₁ : krawtchouk n ((p + 1) + 1) (krawtchoukSmallestRoot n (p + 1)) = 0 :=
    (krawtchoukSmallestRoot_isLeast hp).1
  rw [heq] at h₁
  exact krawtchouk_no_common_consecutive_zero (p + 1) hp _ ⟨h₀, h₁⟩

/-- The three printed inequalities for the attained smallest roots at the two consecutive degrees. -/
theorem krawtchouk_tridiagonal_root_bracket {τ δ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1 / 2)
    (hδ : 1 / 2 - Real.sqrt (τ * (1 - τ)) < δ) :
    ∀ᶠ n : ℕ in atTop,
      let t := ⌊τ * (n : ℝ)⌋₊
      let xNext := krawtchoukSmallestRoot n t
      let xCurrent := krawtchoukSmallestRoot n (t - 1)
      IsLeast {x : ℝ | krawtchouk n (t + 1) x = 0} xNext ∧
      IsLeast {x : ℝ | krawtchouk n t x = 0} xCurrent ∧
      (n : ℝ) / 2 - Real.sqrt ((t : ℝ) * ((n - t + 1 : ℕ) : ℝ)) ≤ xNext ∧
      xNext < xCurrent ∧ xCurrent < δ * (n : ℝ) := by
  let t (n : ℕ) := ⌊τ * (n : ℝ)⌋₊
  let p (n : ℕ) := t n - 1
  have htTop : Tendsto t atTop atTop := tendsto_nat_floor_mul_atTop τ hτ₀
  have hpTop : Tendsto p atTop atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [tendsto_atTop.1 htTop (j + 1)] with n hn
    dsimp [p]
    omega
  have h2t (n : ℕ) : 2 * t n ≤ n := by
    have hfloor : (t n : ℝ) ≤ τ * (n : ℝ) := Nat.floor_le (mul_nonneg hτ₀.le (Nat.cast_nonneg n))
    have hb := mul_le_mul_of_nonneg_right hτ₁.le (Nat.cast_nonneg n)
    have hcast : (2 : ℝ) * (t n : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast hcast
  let q (n : ℕ) := (p n : ℝ) / (n : ℝ)
  have htRatio : Tendsto (fun n : ℕ => (t n : ℝ) / (n : ℝ)) atTop (𝓝 τ) :=
    (tendsto_nat_floor_mul_div_atTop hτ₀.le).comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hq : Tendsto q atTop (𝓝 τ) := by
    have h := htRatio.sub hinv
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [tendsto_atTop.1 htTop 1] with n ht
    change (t n : ℝ) / (n : ℝ) - (n : ℝ)⁻¹ = ((t n - 1 : ℕ) : ℝ) / (n : ℝ)
    rw [Nat.cast_sub ht, Nat.cast_one, sub_div, one_div]
  have hpSqrt : Tendsto (fun n : ℕ => Real.sqrt (p n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hpTop)
  have hInvSqrt : Tendsto (fun n : ℕ => 2 / Real.sqrt (p n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hpSqrt).const_mul (2 : ℝ)
  let bound (n : ℕ) := 1 / 2 - (1 - 2 / Real.sqrt (p n : ℝ)) * Real.sqrt (q n * (1 - q n))
  have hOne : Tendsto (fun n : ℕ => 1 - 2 / Real.sqrt (p n : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hInvSqrt
  have hRoot : Tendsto (fun n : ℕ => Real.sqrt (q n * (1 - q n))) atTop (𝓝 (Real.sqrt (τ * (1 - τ)))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp (hq.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hq))
  have hBound : Tendsto bound atTop (𝓝 (1 / 2 - Real.sqrt (τ * (1 - τ)))) := by
    simpa only [one_mul] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (hOne.mul hRoot)
  filter_upwards [tendsto_atTop.1 htTop 2, hBound.eventually_lt_const hδ] with n ht hbn
  have hnt := h2t n
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp1 : 1 ≤ p n := by dsimp [p]; omega
  have hp2 : 2 * p n + 1 ≤ n := by dsimp [p]; omega
  have hpN : p n ≤ n := by omega
  have hpSucc : p n + 1 = t n := by dsimp [p]; omega
  have htN : t n < n := by omega
  have hSqrt : Real.sqrt ((p n : ℝ) * ((n - p n : ℕ) : ℝ)) / (n : ℝ) =
      Real.sqrt (q n * (1 - q n)) := by
    calc
      _ = Real.sqrt (((p n : ℝ) * ((n - p n : ℕ) : ℝ)) / (n : ℝ) ^ 2) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq hn.le]
      _ = _ := by
        congr 1
        rw [Nat.cast_sub hpN]
        unfold q
        field_simp [hn.ne']
  have hray := GilbertVarshamovStoppedSieve.krawtchouk_rayleigh_sqrt n (p n) hp1 hp2
  change krawtchoukSmallestRoot n (p n) ≤
    (n : ℝ) / 2 - (1 - 2 / Real.sqrt (p n : ℝ)) * Real.sqrt ((p n : ℝ) * ((n - p n : ℕ) : ℝ)) at hray
  have hnormalized := div_le_div_of_nonneg_right hray hn.le
  have hhalf : (n : ℝ) / 2 / (n : ℝ) = 1 / 2 := by field_simp [hn.ne']
  rw [sub_div, hhalf, mul_div_assoc, hSqrt] at hnormalized
  change krawtchoukSmallestRoot n (p n) / (n : ℝ) ≤ bound n at hnormalized
  have hUpper : krawtchoukSmallestRoot n (p n) < δ * (n : ℝ) :=
    (div_lt_iff₀ hn).mp (hnormalized.trans_lt hbn)
  change IsLeast {x : ℝ | krawtchouk n (t n + 1) x = 0} (krawtchoukSmallestRoot n (t n)) ∧
    IsLeast {x : ℝ | krawtchouk n (t n) x = 0} (krawtchoukSmallestRoot n (p n)) ∧
    (n : ℝ) / 2 - Real.sqrt ((t n : ℝ) * ((n - t n + 1 : ℕ) : ℝ)) ≤ krawtchoukSmallestRoot n (t n) ∧
    krawtchoukSmallestRoot n (t n) < krawtchoukSmallestRoot n (p n) ∧
    krawtchoukSmallestRoot n (p n) < δ * (n : ℝ)
  refine ⟨krawtchoukSmallestRoot_isLeast htN, ?_, krawtchoukSmallestRoot_ge_gershgorin (by omega) (h2t n),
    ?_, hUpper⟩
  · rw [← hpSucc]
    exact krawtchoukSmallestRoot_isLeast (by omega)
  · rw [← hpSucc]
    exact krawtchoukSmallestRoot_step_lt (by omega)


end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in [``krawtchoukPoly_eval_eq, ``krawtchouk_three_term_real, ``krawtchoukSmallestRoot_isLeast,
      ``krawtchoukSmallestRoot_jacobi_eigenvector, ``krawtchoukSmallestRoot_ge_gershgorin,
      ``krawtchoukSmallestRoot_step_lt, ``krawtchouk_tridiagonal_root_bracket] do
    let axs ← collectAxioms decl
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
