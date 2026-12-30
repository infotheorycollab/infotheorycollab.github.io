import InfoTheory.PaperProofs.DmInterferenceChannelBoundsSupport.HybridBound
import InfoTheory.Solutions.DmInterferenceChannelCapacitySupport.ProductMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# L² Midpoint Upper Bound on User-1 Mutual Information (Lemma 3, `lem:mi-upper`)

Proves eq. (11) of the paper:
for independent `T^k ~ PT` on `{0, 1}^k` and `S^k ~ P` on `E^k`, with `Y^k` generated via
`⨂_{i=1}^k A_{T_i}(· | S_i)`,
  `I(T^k; Y^k) * ln 2 ≤ (θ² / (8 (1 - d)^k)) ∑_{J ≠ ∅} |J|² w_J ρ^{2|J|}`.
-/

open Set InfoTheory InfoTheory.Solutions.DmInterferenceChannelCapacitySupport
open scoped BigOperators

namespace InfoTheory.PaperProofs.DmInterferenceChannelBounds

/-! ### 1. Strong-convexity Taylor upper bound for `ψ(x) = x log x` on `[c, ∞)` -/

theorem mul_log_taylor_le {c x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    x * Real.log x - y * Real.log y - (Real.log y + 1) * (x - y) ≤
      (x - y) ^ 2 / (2 * c) := by
  let h : ℝ → ℝ := fun t =>
    (t - y) ^ 2 / (2 * c) - (t * Real.log t - y * Real.log y - (Real.log y + 1) * (t - y))
  let h' : ℝ → ℝ := fun t => (t - y) / c - (Real.log t - Real.log y)
  let h'' : ℝ → ℝ := fun t => 1 / c - 1 / t
  have hh_deriv : ∀ t, c ≤ t → HasDerivAt h (h' t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hc ht
    have hd1 : HasDerivAt (fun u : ℝ => (u - y) ^ 2 / (2 * c)) ((t - y) / c) t := by
      have hsub : HasDerivAt (fun u : ℝ => u - y) 1 t := (hasDerivAt_id t).sub_const y
      have hsq : HasDerivAt (fun u : ℝ => (u - y) ^ 2) (2 * (t - y)) t := by
        have hm := hsub.mul hsub
        convert hm using 1
        · funext u; dsimp [Pi.mul_apply]; ring
        · ring
      convert hsq.div_const (2 * c) using 1
      field_simp [hc.ne']
    have hd2 : HasDerivAt (fun u : ℝ => u * Real.log u) (Real.log t + 1) t := by
      have := (hasDerivAt_id t).mul (Real.hasDerivAt_log ht_pos.ne')
      convert this using 1
      · funext u; rfl
      · simp only [id_eq]; field_simp [ht_pos.ne']
    have hd3 : HasDerivAt (fun u : ℝ => (Real.log y + 1) * (u - y)) (Real.log y + 1) t := by
      simpa using ((hasDerivAt_id t).sub_const y).const_mul (Real.log y + 1)
    convert hd1.sub ((hd2.sub_const (y * Real.log y)).sub hd3) using 1
    dsimp [h']; ring
  have hh'_deriv : ∀ t, c ≤ t → HasDerivAt h' (h'' t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hc ht
    have hd1 : HasDerivAt (fun u : ℝ => (u - y) / c) (1 / c) t := by
      simpa using ((hasDerivAt_id t).sub_const y).div_const c
    have hd2 : HasDerivAt (fun u : ℝ => Real.log u - Real.log y) (1 / t) t := by
      simpa [one_div] using (Real.hasDerivAt_log ht_pos.ne').sub_const (Real.log y)
    exact hd1.sub hd2
  have hh''_nonneg : ∀ t, c ≤ t → 0 ≤ h'' t := fun t ht => by
    dsimp [h'']
    have : 1 / t ≤ 1 / c := one_div_le_one_div_of_le hc ht
    linarith
  have hhy : h y = 0 := by simp [h]
  have hh'y : h' y = 0 := by simp [h']
  suffices hnonneg : 0 ≤ h x by dsimp [h] at hnonneg; linarith
  rcases le_total y x with hyx | hxy
  · -- x ≥ y ≥ c: h' is increasing on [y, x], so h' ≥ 0, hence h is increasing on [y, x].
    have hmono' : MonotoneOn h' (Icc y x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc y x)
        (fun t ht => (hh'_deriv t (hy.trans ht.1)).continuousAt.continuousWithinAt)
        (fun t ht => (hh'_deriv t (hy.trans (interior_subset ht).1)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hh'_deriv t (hy.trans (interior_subset ht).1)).deriv]
          exact hh''_nonneg t (hy.trans (interior_subset ht).1))
    have hmono : MonotoneOn h (Icc y x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc y x)
        (fun t ht => (hh_deriv t (hy.trans ht.1)).continuousAt.continuousWithinAt)
        (fun t ht => (hh_deriv t (hy.trans (interior_subset ht).1)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hh_deriv t (hy.trans (interior_subset ht).1)).deriv]
          have := hmono' ⟨le_rfl, hyx⟩ (interior_subset ht) (interior_subset ht).1
          linarith [hh'y])
    have := hmono ⟨le_rfl, hyx⟩ ⟨hyx, le_rfl⟩ hyx
    linarith [hhy]
  · -- c ≤ x ≤ y: h' is increasing on [x, y], so h' ≤ h' y = 0, hence h is antitone on [x, y].
    have hmono' : MonotoneOn h' (Icc x y) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc x y)
        (fun t ht => (hh'_deriv t (hx.trans ht.1)).continuousAt.continuousWithinAt)
        (fun t ht => (hh'_deriv t (hx.trans (interior_subset ht).1)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hh'_deriv t (hx.trans (interior_subset ht).1)).deriv]
          exact hh''_nonneg t (hx.trans (interior_subset ht).1))
    have hanti : AntitoneOn h (Icc x y) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc x y)
        (fun t ht => (hh_deriv t (hx.trans ht.1)).continuousAt.continuousWithinAt)
        (fun t ht => (hh_deriv t (hx.trans (interior_subset ht).1)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hh_deriv t (hx.trans (interior_subset ht).1)).deriv]
          have := hmono' (interior_subset ht) ⟨hxy, le_rfl⟩ (interior_subset ht).2
          linarith [hh'y])
    have := hanti ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
    linarith [hhy]

/-! ### 2. Rotation matrices and tensor operator-norm telescoping -/

/-- `2 × 2` rotation matrix entries `rotMat φ a b` satisfying
    `coord2 a (rot2 φ v) = ∑ b, rotMat φ a b * coord2 b v`. -/
noncomputable def rotMat (φ : ℝ) : Bool → Bool → ℝ
  | false, false => Real.cos φ
  | false, true => -Real.sin φ
  | true, false => Real.sin φ
  | true, true => Real.cos φ

theorem coord2_rot2_eq_sum (φ : ℝ) (a : Bool) (v : ℝ × ℝ) :
    coord2 a (rot2 φ v) = ∑ b : Bool, rotMat φ a b * coord2 b v := by
  cases a <;> simp [coord2, rot2, rotMat, Fintype.sum_bool] <;> ring

theorem rotMat_isometry (φ : ℝ) (v : Bool → ℝ) :
    ∑ a : Bool, (∑ b : Bool, rotMat φ a b * v b) ^ 2 = ∑ b : Bool, v b ^ 2 := by
  have h := rot2_normSq φ (v false, v true)
  simp only [normSq2, rot2, Fintype.sum_bool, rotMat] at h ⊢
  linarith

theorem rotMat_diff_le {θ : ℝ} (hθ : 0 ≤ θ) (t : Bool) (v : Bool → ℝ) :
    ∑ a : Bool, (∑ b : Bool, (rotMat (if t then θ else 0) a b - rotMat (θ / 2) a b) * v b) ^ 2 ≤
      (θ / 2) ^ 2 * ∑ b : Bool, v b ^ 2 := by
  -- Both t = false and t = true give squared norm 2 * (1 - cos (θ / 2)) * ‖v‖²
  -- = (2 * sin (θ / 4))² * ‖v‖² ≤ (θ / 2)² * ‖v‖².
  have htrig : 2 * (1 - Real.cos (θ / 2)) = (2 * Real.sin (θ / 4)) ^ 2 := by
    have hcos : Real.cos (θ / 2) = 1 - 2 * Real.sin (θ / 4) ^ 2 := by
      have := Real.cos_two_mul' (θ / 4)
      have hsc := Real.sin_sq_add_cos_sq (θ / 4)
      have hhalf : 2 * (θ / 4) = θ / 2 := by ring
      rw [hhalf] at this
      linarith
    linarith
  have hsin : (2 * Real.sin (θ / 4)) ^ 2 ≤ (θ / 2) ^ 2 := by
    have h1 : |Real.sin (θ / 4)| ≤ θ / 4 :=
      (Real.abs_sin_le_abs).trans_eq (abs_of_nonneg (by linarith))
    have h2 : Real.sin (θ / 4) ^ 2 ≤ (θ / 4) ^ 2 := by
      nlinarith [sq_abs (Real.sin (θ / 4)), abs_nonneg (Real.sin (θ / 4))]
    linarith
  have hnorm : ∑ a : Bool,
      (∑ b : Bool, (rotMat (if t then θ else 0) a b - rotMat (θ / 2) a b) * v b) ^ 2 =
      2 * (1 - Real.cos (θ / 2)) * ∑ b : Bool, v b ^ 2 := by
    cases t
    · simp only [Bool.false_eq_true, ↓reduceIte, Fintype.sum_bool, rotMat,
        Real.cos_zero, Real.sin_zero]
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      nlinarith [sq_nonneg (v false), sq_nonneg (v true)]
    · simp only [↓reduceIte, Fintype.sum_bool, rotMat]
      have hsc1 := Real.sin_sq_add_cos_sq θ
      have hsc2 := Real.sin_sq_add_cos_sq (θ / 2)
      have hdiff : Real.cos θ * Real.cos (θ / 2) + Real.sin θ * Real.sin (θ / 2) =
          Real.cos (θ / 2) := by
        rw [← Real.cos_sub]
        congr 1; ring
      nlinarith [sq_nonneg (v false), sq_nonneg (v true)]
  rw [hnorm, htrig]
  exact mul_le_mul_of_nonneg_right hsin (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Applying a `2 × 2` matrix `L` to coordinate `i₀` of a tensor `M : (ι → Bool) → ℝ`. -/
def applySite {ι : Type*} [DecidableEq ι] (i₀ : ι) (L : Bool → Bool → ℝ)
    (M : (ι → Bool) → ℝ) : (ι → Bool) → ℝ :=
  fun α => ∑ b : Bool, L (α i₀) b * M (Function.update α i₀ b)

/-- Single-site operator norm bound on tensors. -/
theorem applySite_normSq_le {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (L : Bool → Bool → ℝ) {C : ℝ}
    (hL : ∀ v : Bool → ℝ, ∑ a : Bool, (∑ b : Bool, L a b * v b) ^ 2 ≤ C * ∑ b : Bool, v b ^ 2)
    (M : (ι → Bool) → ℝ) :
    ∑ α : ι → Bool, applySite i₀ L M α ^ 2 ≤ C * ∑ β : ι → Bool, M β ^ 2 := by
  let e : (Bool × ({ j : ι // j ≠ i₀ } → Bool)) ≃ (ι → Bool) :=
    { toFun := fun ⟨a, f⟩ j => if h : j = i₀ then a else f ⟨j, h⟩
      invFun := fun α => (α i₀, fun j => α j.1)
      left_inv := fun ⟨a, f⟩ => by
        apply Prod.ext
        · simp
        · funext ⟨j, hj⟩; simp [hj]
      right_inv := fun α => by
        funext j; by_cases h : j = i₀ <;> simp [h] }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), ← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ => ?_
  have h1 : ∀ a : Bool, applySite i₀ L M (e (a, f)) =
      ∑ b : Bool, L a b * M (e (b, f)) := by
    intro a
    unfold applySite
    have he0 : e (a, f) i₀ = a := by simp [e]
    rw [he0]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 2
    funext j
    by_cases h : j = i₀
    · subst h; simp [e]
    · simp [e, h]
  simp_rw [h1]
  exact hL (fun b => M (e (b, f)))

/-- Tensor product of `n` `2 × 2` matrices `L : Fin n → Bool → Bool → ℝ` applied to
    `M : (Fin n → Bool) → ℝ`. -/
def applyTensor {n : ℕ} (L : Fin n → Bool → Bool → ℝ) (M : (Fin n → Bool) → ℝ) :
    (Fin n → Bool) → ℝ :=
  fun α => ∑ β : Fin n → Bool, (∏ i : Fin n, L i (α i) (β i)) * M β

/-- Updating one site in `applyTensor` factors as `applySite` after `applyTensor` with identity
    at that site. -/
theorem applyTensor_factor_site {n : ℕ} (L : Fin n → Bool → Bool → ℝ) (i₀ : Fin n)
    (M : (Fin n → Bool) → ℝ) :
    applyTensor L M = applySite i₀ (L i₀)
      (applyTensor (fun i a b => if i = i₀ then (if a = b then 1 else 0) else L i a b) M) := by
  funext α
  unfold applyTensor applySite
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_eq_single (β i₀)]
  · rw [← mul_assoc]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    simp only [↓reduceIte, Function.update_self, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
    simp [hne, Function.update_of_ne hne]
  · intro b _ hb
    have hprod_zero :
        (∏ i : Fin n, (if i = i₀ then (if Function.update α i₀ b i = β i then (1 : ℝ) else 0)
          else L i (Function.update α i₀ b i) (β i))) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [hb]
    rw [hprod_zero, zero_mul, mul_zero]
  · simp

/-- Operator norm bound for a tensor product of `n` `2 × 2` matrices:
    `‖(⨂_i L_i) M‖² ≤ (∏_i C_i) ‖M‖²`. -/
theorem applyTensor_normSq_le {n : ℕ} (L : Fin n → Bool → Bool → ℝ) (C : Fin n → ℝ)
    (hC : ∀ i, 0 ≤ C i)
    (hL : ∀ i (v : Bool → ℝ), ∑ a : Bool, (∑ b : Bool, L i a b * v b) ^ 2 ≤ C i * ∑ b : Bool, v b ^ 2)
    (M : (Fin n → Bool) → ℝ) :
    ∑ α : Fin n → Bool, applyTensor L M α ^ 2 ≤ (∏ i : Fin n, C i) * ∑ β : Fin n → Bool, M β ^ 2 := by
  induction n with
  | zero =>
    have h1 : ∀ α : Fin 0 → Bool, applyTensor L M α = M α := fun α => by
      unfold applyTensor
      rw [Fintype.sum_unique, Fin.prod_univ_zero, one_mul]
      exact congrArg M (Subsingleton.elim _ _)
    simp only [h1, Fin.prod_univ_zero, one_mul]; exact le_rfl
  | succ n ih =>
    -- Factor out site 0 using applyTensor_factor_site.
    rw [applyTensor_factor_site L 0 M]
    have hstep0 := applySite_normSq_le 0 (L 0) (hL 0)
      (applyTensor (fun i a b => if i = 0 then (if a = b then 1 else 0) else L i a b) M)
    refine hstep0.trans ?_
    rw [Fin.prod_univ_succ, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hC 0)
    -- Split Fin (n + 1) → Bool into Bool × (Fin n → Bool) and apply ih for each fixed coordinate 0.
    let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun ⟨a, f⟩ => Fin.cons a f
        invFun := fun α => (α 0, fun i => α i.succ)
        left_inv := fun ⟨a, f⟩ => by ext <;> simp
        right_inv := fun α => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), ← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have hslice (f : Fin n → Bool) :
        applyTensor (fun i a b => if i = 0 then (if a = b then 1 else 0) else L i a b) M (e (a, f)) =
        applyTensor (fun i => L i.succ) (fun g => M (e (a, g))) f := by
      unfold applyTensor
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun g _ => ?_
        congr 1
        rw [Fin.prod_univ_succ]
        simp [e]
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun g _ => ?_
        have h0 : (∏ i : Fin (n + 1),
            (if i = 0 then (if e (a, f) i = e (a', g) i then (1 : ℝ) else 0)
            else L i (e (a, f) i) (e (a', g) i))) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ 0) ?_
          simp [e, Ne.symm ha']
        rw [h0, zero_mul]
      · simp
    simp_rw [hslice]
    exact ih (fun i => L i.succ) (fun i => C i.succ) (fun i => hC i.succ)
      (fun i => hL i.succ) (fun g => M (e (a, g)))

private theorem sum_range_sub_succ (F : ℕ → ℝ) (n : ℕ) :
    F n - F 0 = ∑ r ∈ Finset.range n, (F (r + 1) - F r) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring

/-- **Rotation-tensor telescoping bound**:
    `‖(⨂_{i : Fin n} R_{t_i θ} - ⨂_{i : Fin n} R_{θ/2}) M‖² ≤ (n θ / 2)² ‖M‖²`. -/
theorem tensor_rotation_diff_normSq_le {n : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    (t : Fin n → Bool) (M : (Fin n → Bool) → ℝ) :
    ∑ α : Fin n → Bool,
      (applyTensor (fun i => rotMat (if t i then θ else 0)) M α -
       applyTensor (fun _ => rotMat (θ / 2)) M α) ^ 2 ≤
      ((n : ℝ) * θ / 2) ^ 2 * ∑ β : Fin n → Bool, M β ^ 2 := by
  -- Hybrid tensor operator T_r applying R_{t_i θ} on i < r and R_{θ/2} on i ≥ r.
  let T (r : ℕ) : (Fin n → Bool) → ℝ :=
    applyTensor (fun i => rotMat (if i.1 < r then (if t i then θ else 0) else θ / 2)) M
  have hTn : T n = applyTensor (fun i => rotMat (if t i then θ else 0)) M :=
    congrArg (fun L => applyTensor L M) (by funext i a b; simp [i.isLt])
  have hT0 : T 0 = applyTensor (fun _ => rotMat (θ / 2)) M :=
    congrArg (fun L => applyTensor L M) (by funext i a b; simp)
  have htele (α : Fin n → Bool) :
      applyTensor (fun i => rotMat (if t i then θ else 0)) M α -
      applyTensor (fun _ => rotMat (θ / 2)) M α =
      ∑ r : Fin n, (T (r.1 + 1) α - T r.1 α) := by
    rw [← hTn, ← hT0, Fin.sum_univ_eq_sum_range (fun r => T (r + 1) α - T r α) n]
    exact sum_range_sub_succ (fun r => T r α) n
  have hstep (r : Fin n) :
      ∑ α : Fin n → Bool, (T (r.1 + 1) α - T r.1 α) ^ 2 ≤
        (θ / 2) ^ 2 * ∑ β : Fin n → Bool, M β ^ 2 := by
    have hdiff_eq (α : Fin n → Bool) :
        T (r.1 + 1) α - T r.1 α =
        applyTensor
          (fun i a b =>
            if i = r then rotMat (if t r then θ else 0) a b - rotMat (θ / 2) a b
            else rotMat (if i.1 < r.1 then (if t i then θ else 0) else θ / 2) a b) M α := by
      unfold T applyTensor
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← sub_mul]
      congr 1
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
      have hrest1 :
          ∏ i ∈ Finset.univ.erase r,
            rotMat (if i.1 < r.1 + 1 then (if t i then θ else 0) else θ / 2) (α i) (β i) =
          ∏ i ∈ Finset.univ.erase r,
            rotMat (if i.1 < r.1 then (if t i then θ else 0) else θ / 2) (α i) (β i) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i.1 ≠ r.1 := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
        have hlt : (i.1 < r.1 + 1) ↔ (i.1 < r.1) := by omega
        simp [hlt]
      have hrest2 :
          ∏ i ∈ Finset.univ.erase r,
            (if i = r then rotMat (if t r then θ else 0) (α i) (β i) - rotMat (θ / 2) (α i) (β i)
             else rotMat (if i.1 < r.1 then (if t i then θ else 0) else θ / 2) (α i) (β i)) =
          ∏ i ∈ Finset.univ.erase r,
            rotMat (if i.1 < r.1 then (if t i then θ else 0) else θ / 2) (α i) (β i) := by
        refine Finset.prod_congr rfl fun i hi => by rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
      rw [hrest1, hrest2]
      simp only [Nat.lt_succ_self, ↓reduceIte, lt_irrefl]
      ring
    simp_rw [hdiff_eq]
    have hbound := applyTensor_normSq_le
      (fun i a b =>
        if i = r then rotMat (if t r then θ else 0) a b - rotMat (θ / 2) a b
        else rotMat (if i.1 < r.1 then (if t i then θ else 0) else θ / 2) a b)
      (fun i => if i = r then (θ / 2) ^ 2 else 1)
      (fun i => by split_ifs <;> positivity)
      (fun i v => by
        by_cases hir : i = r
        · subst hir; simp only [↓reduceIte]; exact rotMat_diff_le hθ (t i) v
        · simp only [hir, ↓reduceIte, one_mul]; exact (rotMat_isometry _ v).le)
      M
    have hprodC : (∏ i : Fin n, if i = r then (θ / 2) ^ 2 else (1 : ℝ)) = (θ / 2) ^ 2 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
      simp only [↓reduceIte]
      have h1 : ∏ i ∈ Finset.univ.erase r, (if i = r then (θ / 2) ^ 2 else (1 : ℝ)) = 1 :=
        Finset.prod_eq_one fun i hi => by rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
      rw [h1, mul_one]
    rwa [hprodC] at hbound
  -- Apply Cauchy-Schwarz: (∑_{r : Fin n} a_r)² ≤ n * ∑ r, a_r².
  calc ∑ α : Fin n → Bool,
        (applyTensor (fun i => rotMat (if t i then θ else 0)) M α -
         applyTensor (fun _ => rotMat (θ / 2)) M α) ^ 2
      = ∑ α : Fin n → Bool, (∑ r : Fin n, (T (r.1 + 1) α - T r.1 α)) ^ 2 := by
        refine Finset.sum_congr rfl fun α _ => by rw [htele α]
    _ ≤ ∑ α : Fin n → Bool, (n : ℝ) * ∑ r : Fin n, (T (r.1 + 1) α - T r.1 α) ^ 2 := by
        refine Finset.sum_le_sum fun α _ => ?_
        let a : Fin n → ℝ := fun r => T (r.1 + 1) α - T r.1 α
        have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 :=
          Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
        have hexp : ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 =
            2 * ((n : ℝ) * ∑ i : Fin n, a i ^ 2 - (∑ i : Fin n, a i) ^ 2) := by
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hcross : ∑ i : Fin n, ∑ j : Fin n, 2 * a i * a j = 2 * (∑ i : Fin n, a i) ^ 2 := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hcross, ← Finset.mul_sum]
          ring
        linarith
    _ = (n : ℝ) * ∑ r : Fin n, ∑ α : Fin n → Bool, (T (r.1 + 1) α - T r.1 α) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (n : ℝ) * ∑ _r : Fin n, ((θ / 2) ^ 2 * ∑ β : Fin n → Bool, M β ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
        exact Finset.sum_le_sum fun r _ => hstep r
    _ = ((n : ℝ) * θ / 2) ^ 2 * ∑ β : Fin n → Bool, M β ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ### 3. Joint distribution of `(T^k, Y^k)` and Lemma 3 (`lem:mi-upper`) -/

/-- Joint distribution of `(T^k, Y^k)` when `T^k ~ PT` and `S^k ~ P` are independent
    and `Y^k` is generated via `⨂_{i=1}^k A_{T_i}(· | S_i)`. -/
noncomputable def jointTY (K : ℕ) (hK : 2 ≤ K) (k : ℕ)
    (PT : ProbDist (Fin k → Bool)) (P : ProbDist (Fin k → AxisSym)) :
    ProbDist ((Fin k → Bool) × (Fin k → AxisSym)) where
  pmf := fun ty => PT.pmf ty.1 * (pushAPow K hK k ty.1 P).pmf ty.2
  nonneg := fun ty => mul_nonneg (PT.nonneg ty.1) ((pushAPow K hK k ty.1 P).nonneg ty.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (pushAPow K hK k _ P).sum_one, mul_one, PT.sum_one]

/-- **Lemma 3 (`lem:mi-upper`)**: `L²` midpoint upper bound on `I(T^k; Y^k)` (eq. (11)).
    For every `K ≥ 2`, `k ≥ 1`, independent `T^k ~ PT` on `{0, 1}^k` and `S^k ~ P` on `E^k`,
      `I(T^k; Y^k) * ln 2 ≤ (θ² / (8 (1 - d)^k)) ∑_{J ≠ ∅} |J|² w_J ρ^{2|J|}`. -/
theorem lem_mi_upper {K : ℕ} (hK : 2 ≤ K) {k : ℕ}
    (PT : ProbDist (Fin k → Bool)) (P : ProbDist (Fin k → AxisSym)) :
    mutualInfo (jointTY K hK k PT P) * Real.log 2 ≤
      (paramD K) ^ 2 / (8 * (1 - paramD K) ^ k) *
        ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin k) => J.Nonempty),
          ((J.card : ℝ) ^ 2) * momentEnergy K P J * ((paramRho K) ^ 2) ^ J.card := by
  let d := paramD K
  let ρ := paramRho K
  have hd_pos : 0 < d := paramD_pos hK
  have hd_lt1 : d < 1 := by linarith [paramD_le hK]
  have h1md_pos : 0 < 1 - d := sub_pos.mpr hd_lt1
  have hc_pos : 0 < (1 - d) ^ k := pow_pos h1md_pos k
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Define likelihood ratios f_t(y) = (pushAPow t P)(y) / u^{⊗ k}(y) and f̄(y) = E_T[f_T(y)].
  let ft (t : Fin k → Bool) (y : Fin k → AxisSym) : ℝ :=
    (pushAPow K hK k t P).pmf y / (unifEPow k).pmf y
  let fbar (y : Fin k → AxisSym) : ℝ := ∑ t : Fin k → Bool, PT.pmf t * ft t y
  -- Express f_t(y) explicitly as E_P[∏_i (1 + d ρ y_i · R_{t_i θ} S_i)].
  have hft_eq (t : Fin k → Bool) (y : Fin k → AxisSym) :
      ft t y = ∑ s : Fin k → AxisSym, P.pmf s *
        ∏ i : Fin k, (1 + d * ρ * dot2 (vecE (y i)) (rot2 (rotAngle K (t i)) (vecE (s i)))) := by
    dsimp only [ft, pushAPow, DMC.joint, ProbDist.snd, channelAPow, unifEPow]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_div_assoc, ← Finset.prod_div_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [channelA_pmf, unifE_pmf]
    ring
  -- Lower bound f_t(y) ≥ (1 - d)^k and f̄(y) ≥ (1 - d)^k.
  have hft_ge (t : Fin k → Bool) (y : Fin k → AxisSym) : (1 - d) ^ k ≤ ft t y := by
    rw [hft_eq t y]
    have hsite (s : Fin k → AxisSym) (i : Fin k) :
        1 - d ≤ 1 + d * ρ * dot2 (vecE (y i)) (rot2 (rotAngle K (t i)) (vecE (s i))) := by
      have hdot : |dot2 (vecE (y i)) (rot2 (rotAngle K (t i)) (vecE (s i)))| ≤ 1 := by
        apply dot2_vecE_le_norm; rw [rot2_normSq, vecE_normSq]
      have hge : -1 ≤ dot2 (vecE (y i)) (rot2 (rotAngle K (t i)) (vecE (s i))) := (abs_le.mp hdot).1
      have hrp := paramRho_pos hK
      have hr1 := paramRho_le_one hK
      have h1' : d * ρ ≤ d := by nlinarith
      have h2' : -(d * ρ) ≤ d * ρ * dot2 (vecE (y i)) (rot2 (rotAngle K (t i)) (vecE (s i))) := by
        nlinarith [mul_pos hd_pos hrp]
      linarith
    calc (1 - d) ^ k = ∑ s : Fin k → AxisSym, P.pmf s * (1 - d) ^ k := by
          rw [← Finset.sum_mul, P.sum_one, one_mul]
      _ ≤ ∑ s : Fin k → AxisSym, P.pmf s *
            ∏ i : Fin k, (1 + d * ρ * dot2 (vecE (y i)) (rot2 (rotAngle K (t i)) (vecE (s i)))) := by
          refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg s)
          calc (1 - d) ^ k = ∏ _i : Fin k, (1 - d) := by simp
            _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => h1md_pos.le) (fun i _ => hsite s i)
  have hfbar_ge (y : Fin k → AxisSym) : (1 - d) ^ k ≤ fbar y := by
    calc (1 - d) ^ k = ∑ t : Fin k → Bool, PT.pmf t * (1 - d) ^ k := by
          rw [← Finset.sum_mul, PT.sum_one, one_mul]
      _ ≤ ∑ t : Fin k → Bool, PT.pmf t * ft t y :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hft_ge t y) (PT.nonneg t)
  -- Step 1: Rewrite I(T^k; Y^k) * ln 2 = E_T E_{u^{⊗ k}}[f_T log f_T - f̄ log f̄].
  have hmi_eq : mutualInfo (jointTY K hK k PT P) * Real.log 2 =
      ∑ t : Fin k → Bool, PT.pmf t *
        ∑ y : Fin k → AxisSym, (unifEPow k).pmf y *
          (ft t y * Real.log (ft t y) - fbar y * Real.log (fbar y)) := by
    unfold mutualInfo shannonEntropy
    dsimp only [jointTY, ProbDist.fst, ProbDist.snd]
    have hfst : (∑ t : Fin k → Bool,
        negPLogP (∑ y : Fin k → AxisSym, PT.pmf t * (pushAPow K hK k t P).pmf y)) =
        ∑ t : Fin k → Bool, negPLogP (PT.pmf t) := by
      refine Finset.sum_congr rfl fun t _ => by
        rw [← Finset.mul_sum, (pushAPow K hK k t P).sum_one, mul_one]
    rw [hfst, Fintype.sum_prod_type]
    have hft_pos (t : Fin k → Bool) (y : Fin k → AxisSym) : 0 < ft t y := lt_of_lt_of_le hc_pos (hft_ge t y)
    have hfbar_pos (y : Fin k → AxisSym) : 0 < fbar y := lt_of_lt_of_le hc_pos (hfbar_ge y)
    have hpush_eq (t : Fin k → Bool) (y : Fin k → AxisSym) :
        (pushAPow K hK k t P).pmf y = (unifEPow k).pmf y * ft t y := by
      dsimp only [ft]; rw [mul_div_cancel₀ _ (unifEPow_pos k y).ne']
    have hmarg_eq (y : Fin k → AxisSym) :
        ∑ t : Fin k → Bool, PT.pmf t * (pushAPow K hK k t P).pmf y =
          (unifEPow k).pmf y * fbar y := by
      simp_rw [hpush_eq, fbar, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    -- Expand H(T) - H(T, Y) in nats.
    have hTY_nats : ((∑ t, negPLogP (PT.pmf t)) -
        ∑ t, ∑ y, negPLogP (PT.pmf t * (pushAPow K hK k t P).pmf y)) * Real.log 2 =
        ∑ t, PT.pmf t * ∑ y, (unifEPow k).pmf y * ft t y *
          (Real.log ((unifEPow k).pmf y) + Real.log (ft t y)) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : PT.pmf t = 0
      · simp [ht, negPLogP]
      · have ht_pos : 0 < PT.pmf t := lt_of_le_of_ne (PT.nonneg t) (Ne.symm ht)
        have hterm (y : Fin k → AxisSym) :
            negPLogP (PT.pmf t * (pushAPow K hK k t P).pmf y) * Real.log 2 =
            (pushAPow K hK k t P).pmf y * (negPLogP (PT.pmf t) * Real.log 2) -
            PT.pmf t * ((unifEPow k).pmf y * ft t y *
              (Real.log ((unifEPow k).pmf y) + Real.log (ft t y))) := by
          have hp_pos : 0 < (pushAPow K hK k t P).pmf y := by
            rw [hpush_eq]; exact mul_pos (unifEPow_pos k y) (hft_pos t y)
          unfold negPLogP log2
          rw [ite_eq_right (not_le.mpr (mul_pos ht_pos hp_pos)),
              ite_eq_right (not_le.mpr ht_pos),
              Real.log_mul ht_pos.ne' hp_pos.ne', hpush_eq,
              Real.log_mul (unifEPow_pos k y).ne' (hft_pos t y).ne']
          field_simp [hlog2_pos.ne']
          ring
        rw [sub_mul, Finset.sum_mul]
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul,
          (pushAPow K hK k t P).sum_one, one_mul, ← Finset.mul_sum]
        ring
    have hY_nats : (∑ y, negPLogP (∑ t, PT.pmf t * (pushAPow K hK k t P).pmf y)) * Real.log 2 =
        -(∑ y, (unifEPow k).pmf y * fbar y *
          (Real.log ((unifEPow k).pmf y) + Real.log (fbar y))) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hmarg_eq y]
      have hpos : 0 < (unifEPow k).pmf y * fbar y := mul_pos (unifEPow_pos k y) (hfbar_pos y)
      unfold negPLogP log2
      rw [ite_eq_right (not_le.mpr hpos), Real.log_mul (unifEPow_pos k y).ne' (hfbar_pos y).ne']
      field_simp [hlog2_pos.ne']
    have hcomb : ((∑ t, negPLogP (PT.pmf t)) +
        (∑ y, negPLogP (∑ t, PT.pmf t * (pushAPow K hK k t P).pmf y)) -
        (∑ t, ∑ y, negPLogP (PT.pmf t * (pushAPow K hK k t P).pmf y))) * Real.log 2 =
        ((∑ t, negPLogP (PT.pmf t)) -
          (∑ t, ∑ y, negPLogP (PT.pmf t * (pushAPow K hK k t P).pmf y))) * Real.log 2 +
        (∑ y, negPLogP (∑ t, PT.pmf t * (pushAPow K hK k t P).pmf y)) * Real.log 2 := by ring
    rw [hcomb, hTY_nats, hY_nats]
    -- Cancel the ∑ y u(y) log u(y) * f̄(y) terms!
    have hcancel :
        (∑ t, PT.pmf t * ∑ y, (unifEPow k).pmf y * ft t y *
          (Real.log ((unifEPow k).pmf y) + Real.log (ft t y))) -
        (∑ y, (unifEPow k).pmf y * fbar y *
          (Real.log ((unifEPow k).pmf y) + Real.log (fbar y))) =
        ∑ t, PT.pmf t * ∑ y, (unifEPow k).pmf y *
          (ft t y * Real.log (ft t y) - fbar y * Real.log (fbar y)) := by
      have h1 : (∑ y, (unifEPow k).pmf y * fbar y *
            (Real.log ((unifEPow k).pmf y) + Real.log (fbar y))) =
          ∑ t, PT.pmf t * ∑ y, (unifEPow k).pmf y *
            (ft t y * Real.log ((unifEPow k).pmf y) + fbar y * Real.log (fbar y)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hpart1 : (∑ t, PT.pmf t * ((unifEPow k).pmf y * (ft t y * Real.log ((unifEPow k).pmf y)))) =
            (unifEPow k).pmf y * fbar y * Real.log ((unifEPow k).pmf y) := by
          dsimp only [fbar]; rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => by ring
        have hpart2 : (∑ t, PT.pmf t * ((unifEPow k).pmf y * (fbar y * Real.log (fbar y)))) =
            (unifEPow k).pmf y * fbar y * Real.log (fbar y) := by
          rw [← Finset.sum_mul, PT.sum_one, one_mul]; ring
        calc (unifEPow k).pmf y * fbar y * (Real.log ((unifEPow k).pmf y) + Real.log (fbar y))
            = (unifEPow k).pmf y * fbar y * Real.log ((unifEPow k).pmf y) +
              (unifEPow k).pmf y * fbar y * Real.log (fbar y) := by ring
          _ = _ := by
              rw [← hpart1, ← hpart2, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun t _ => by ring
      rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun y _ => by ring
    linarith [hcancel]
  -- Step 2: Apply strong convexity of x log x to get eq. (12).
  have hmi_l2 : mutualInfo (jointTY K hK k PT P) * Real.log 2 ≤
      1 / (2 * (1 - d) ^ k) *
        ∑ t : Fin k → Bool, PT.pmf t *
          ∑ y : Fin k → AxisSym, (unifEPow k).pmf y * (ft t y - fbar y) ^ 2 := by
    rw [hmi_eq]
    have hlin_zero :
        ∑ t : Fin k → Bool, PT.pmf t *
          ∑ y : Fin k → AxisSym, (unifEPow k).pmf y * ((Real.log (fbar y) + 1) * (ft t y - fbar y)) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun y _ => ?_
      have hfactor : ∑ t, PT.pmf t * ((unifEPow k).pmf y * ((Real.log (fbar y) + 1) * (ft t y - fbar y))) =
          (unifEPow k).pmf y * (Real.log (fbar y) + 1) * (∑ t, PT.pmf t * (ft t y - fbar y)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [hfactor]
      have hzero : ∑ t, PT.pmf t * (ft t y - fbar y) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PT.sum_one, one_mul]
        dsimp only [fbar]; ring
      rw [hzero, mul_zero]
    have hrewrite :
        (∑ t, PT.pmf t * ∑ y, (unifEPow k).pmf y * (ft t y * Real.log (ft t y) - fbar y * Real.log (fbar y))) =
        ∑ t, PT.pmf t * ∑ y, (unifEPow k).pmf y *
          (ft t y * Real.log (ft t y) - fbar y * Real.log (fbar y) -
            (Real.log (fbar y) + 1) * (ft t y - fbar y)) := by
      have hsub : (∑ t, PT.pmf t * ∑ y, (unifEPow k).pmf y *
            (ft t y * Real.log (ft t y) - fbar y * Real.log (fbar y))) -
          (∑ t, PT.pmf t * ∑ y, (unifEPow k).pmf y *
            ((Real.log (fbar y) + 1) * (ft t y - fbar y))) =
          ∑ t, PT.pmf t * ∑ y, (unifEPow k).pmf y *
            (ft t y * Real.log (ft t y) - fbar y * Real.log (fbar y) -
              (Real.log (fbar y) + 1) * (ft t y - fbar y)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun y _ => by ring
      linarith [hsub, hlin_zero]
    rw [hrewrite, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [← mul_assoc, mul_comm (1 / (2 * (1 - d) ^ k)) (PT.pmf t), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (PT.nonneg t)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have htay := mul_log_taylor_le hc_pos (hft_ge t y) (hfbar_ge y)
    have hmul := mul_le_mul_of_nonneg_left htay ((unifEPow k).nonneg y)
    linarith [show 1 / (2 * (1 - d) ^ k) * ((unifEPow k).pmf y * (ft t y - fbar y) ^ 2) =
        (unifEPow k).pmf y * ((ft t y - fbar y) ^ 2 / (2 * (1 - d) ^ k)) by ring]
  -- Step 3: Replace f̄ by the midpoint-rotation density f_*.
  let fstar (y : Fin k → AxisSym) : ℝ :=
    ∑ s : Fin k → AxisSym, P.pmf s *
      ∏ i : Fin k, (1 + d * ρ * dot2 (vecE (y i)) (rot2 (d / 2) (vecE (s i))))
  have hmid_le :
      (∑ t : Fin k → Bool, PT.pmf t *
        ∑ y : Fin k → AxisSym, (unifEPow k).pmf y * (ft t y - fbar y) ^ 2) ≤
      (∑ t : Fin k → Bool, PT.pmf t *
        ∑ y : Fin k → AxisSym, (unifEPow k).pmf y * (ft t y - fstar y) ^ 2) := by
    simp_rw [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    have hvar : ∑ t, PT.pmf t * ((unifEPow k).pmf y * (ft t y - fstar y) ^ 2) -
        ∑ t, PT.pmf t * ((unifEPow k).pmf y * (ft t y - fbar y) ^ 2) =
        (unifEPow k).pmf y * (fbar y - fstar y) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      have hterm (t : Fin k → Bool) :
          PT.pmf t * ((unifEPow k).pmf y * (ft t y - fstar y) ^ 2) -
          PT.pmf t * ((unifEPow k).pmf y * (ft t y - fbar y) ^ 2) =
          (unifEPow k).pmf y * (2 * (fbar y - fstar y) * (PT.pmf t * (ft t y - fbar y)) +
            PT.pmf t * (fbar y - fstar y) ^ 2) := by ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        PT.sum_one, one_mul]
      have hzero : ∑ t, PT.pmf t * (ft t y - fbar y) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, PT.sum_one, one_mul]
        dsimp only [fbar]; ring
      rw [hzero, mul_zero, zero_add]
    have hnn : 0 ≤ (unifEPow k).pmf y * (fbar y - fstar y) ^ 2 :=
      mul_nonneg ((unifEPow k).nonneg y) (sq_nonneg _)
    linarith
  -- Step 4: Bound ‖f_t - f_*‖²_{L²(u^{⊗ k})} uniformly in t.
  have hl2_bound (t : Fin k → Bool) :
      ∑ y : Fin k → AxisSym, (unifEPow k).pmf y * (ft t y - fstar y) ^ 2 ≤
        d ^ 2 / 4 *
          ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin k) => J.Nonempty),
            ((J.card : ℝ) ^ 2) * momentEnergy K P J * (ρ ^ 2) ^ J.card := by
    -- Expand ft t y and fstar y in the orthogonal basis ∏ i, withConstant (coord2 · (vecE ·)) (c i) (y i).
    let hBasis : Fin k → Bool → AxisSym → ℝ := fun _ b y => coord2 b (vecE y)
    let cRot (φ : Fin k → ℝ) (c : Fin k → Option Bool) : ℝ :=
      ∑ s : Fin k → AxisSym, P.pmf s *
        ∏ i : Fin k, (c i).elim 1 (fun b => d * ρ * coord2 b (rot2 (φ i) (vecE (s i))))
    have hexpand (φ : Fin k → ℝ) (y : Fin k → AxisSym) :
        (∑ s : Fin k → AxisSym, P.pmf s *
          ∏ i : Fin k, (1 + d * ρ * dot2 (vecE (y i)) (rot2 (φ i) (vecE (s i))))) =
        ∑ c : Fin k → Option Bool, cRot φ c *
          ∏ i : Fin k, withConstant (hBasis i) (c i) (y i) := by
      have hsite (i : Fin k) (s : Fin k → AxisSym) :
          1 + d * ρ * dot2 (vecE (y i)) (rot2 (φ i) (vecE (s i))) =
          ∑ b : Option Bool,
            b.elim 1 (fun a => d * ρ * coord2 a (rot2 (φ i) (vecE (s i)))) *
              withConstant (hBasis i) b (y i) := by
        rw [Fintype.sum_option, dot2_eq_sum_coord2]
        simp only [Option.elim_none, Option.elim_some, withConstant, hBasis, one_mul, Fintype.sum_bool]
        ring
      simp_rw [hsite, Fintype.prod_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp only [cRot]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.prod_mul_distrib, mul_assoc]
    have hgram (i : Fin k) (a b : Option Bool) :
        ∑ y : AxisSym, unifE.pmf y * (withConstant (hBasis i) a y * withConstant (hBasis i) b y) =
          if a = b then a.elim 1 (fun _ => (1 / 2 : ℝ)) else 0 := by
      refine withConstant_gram unifE.pmf (hBasis i) (1 / 2) unifE.sum_one ?_ ?_ a b
      · intro c; simp [unifE_pmf, hBasis, Fintype.sum_prod_type, Fintype.sum_bool, vecE]
        cases c <;> simp [coord2] <;> ring
      · intro c₁ c₂; simp [unifE_pmf, hBasis, Fintype.sum_prod_type, Fintype.sum_bool, vecE]
        cases c₁ <;> cases c₂ <;> simp [coord2] <;> ring
    have hdist_sq :
        ∑ y : Fin k → AxisSym, (unifEPow k).pmf y * (ft t y - fstar y) ^ 2 =
        ∑ c : Fin k → Option Bool,
          (cRot (fun i => rotAngle K (t i)) c - cRot (fun _ => d / 2) c) ^ 2 *
            ∏ i : Fin k, (c i).elim 1 (fun _ => (1 / 2 : ℝ)) := by
      have h1 : ∀ y, ft t y = ∑ c : Fin k → Option Bool,
          cRot (fun i => rotAngle K (t i)) c * ∏ i : Fin k, withConstant (hBasis i) (c i) (y i) :=
        fun y => (hft_eq t y).trans (hexpand _ y)
      have h2 : ∀ y, fstar y = ∑ c : Fin k → Option Bool,
          cRot (fun _ => d / 2) c * ∏ i : Fin k, withConstant (hBasis i) (c i) (y i) :=
        fun y => hexpand _ y
      simp_rw [h1, h2]
      exact product_sum_dist_sq (fun _ => unifE.pmf) (fun i => withConstant (hBasis i))
        (fun _ a => a.elim 1 (fun _ => (1 / 2 : ℝ))) hgram _ _
    rw [hdist_sq]
    -- Group by support J = { i | (c i).isSome }.
    rw [← Finset.sum_fiberwise (s := Finset.univ)
      (g := fun c : Fin k → Option Bool => Finset.univ.filter (fun i => (c i).isSome))]
    -- The J = ∅ term is 0.
    have hempty :
        ∑ c ∈ Finset.univ.filter (fun c : Fin k → Option Bool =>
            Finset.univ.filter (fun i => (c i).isSome) = ∅),
          (cRot (fun i => rotAngle K (t i)) c - cRot (fun _ => d / 2) c) ^ 2 *
            ∏ i : Fin k, (c i).elim 1 (fun _ => (1 / 2 : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      have hnone : ∀ i : Fin k, c i = none := fun i => by
        have hnot : i ∉ Finset.univ.filter (fun j => (c j).isSome) := by
          rw [(Finset.mem_filter.mp hc).2]; simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        cases h : c i with
        | none => rfl
        | some _ => simp [h] at hnot
      have heq : cRot (fun i => rotAngle K (t i)) c = cRot (fun _ => d / 2) c := by
        simp [cRot, hnone]
      simp [heq]
    have hsplit_empty :
        (∑ J : Finset (Fin k),
          ∑ c ∈ Finset.univ.filter (fun c : Fin k → Option Bool =>
              Finset.univ.filter (fun i => (c i).isSome) = J),
            (cRot (fun i => rotAngle K (t i)) c - cRot (fun _ => d / 2) c) ^ 2 *
              ∏ i : Fin k, (c i).elim 1 (fun _ => (1 / 2 : ℝ))) =
        ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin k) => J.Nonempty),
          ∑ c ∈ Finset.univ.filter (fun c : Fin k → Option Bool =>
              Finset.univ.filter (fun i => (c i).isSome) = J),
            (cRot (fun i => rotAngle K (t i)) c - cRot (fun _ => d / 2) c) ^ 2 *
              ∏ i : Fin k, (c i).elim 1 (fun _ => (1 / 2 : ℝ)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro J _ hJ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_nonempty_iff_eq_empty] at hJ
      subst hJ; exact hempty
    rw [hsplit_empty, Finset.mul_sum]
    refine Finset.sum_le_sum fun J _ => ?_
    -- Reindex the fiber over J by α : Fin J.card → Bool via eJ : Fin J.card ≃ J.
    let eJ : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
    let M : (Fin J.card → Bool) → ℝ := fun β =>
      ∑ s : Fin k → AxisSym, P.pmf s * ∏ j : Fin J.card, coord2 (β j) (vecE (s (eJ j).1))
    have hM_normSq : ∑ β : Fin J.card → Bool, M β ^ 2 = tensorMomentSq P J := by
      unfold tensorMomentSq
      let eFun : (Fin J.card → Bool) ≃ (J → Bool) := Equiv.arrowCongr eJ (Equiv.refl Bool)
      refine Fintype.sum_equiv eFun _ _ fun β => ?_
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      exact Fintype.prod_equiv eJ _ _ fun j => by simp [eFun]
    -- Identify the fiber sum with (d² ρ² / 2)^|J| * ‖(⨂ R_{t_i θ} - ⨂ R_{θ/2}) M‖².
    have hfiber_eq :
        (∑ c ∈ Finset.univ.filter (fun c : Fin k → Option Bool =>
            Finset.univ.filter (fun i => (c i).isSome) = J),
          (cRot (fun i => rotAngle K (t i)) c - cRot (fun _ => d / 2) c) ^ 2 *
            ∏ i : Fin k, (c i).elim 1 (fun _ => (1 / 2 : ℝ))) =
        (d ^ 2 * ρ ^ 2 / 2) ^ J.card *
          ∑ α : Fin J.card → Bool,
            (applyTensor (fun j => rotMat (if t (eJ j).1 then d else 0)) M α -
             applyTensor (fun _ => rotMat (d / 2)) M α) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij
        (fun c hc => fun j : Fin J.card =>
          match h : c (eJ j).1 with
          | some b => b
          | none => False.elim (by
              have hmem : (eJ j).1 ∈ Finset.univ.filter (fun i => (c i).isSome) := by
                rw [(Finset.mem_filter.mp hc).2]; exact (eJ j).2
              simp [h] at hmem))
        (fun _ _ => Finset.mem_univ _)
        ?_ ?_ ?_
      · intro c₁ hc₁ c₂ hc₂ heq
        funext i
        by_cases hi : i ∈ J
        · let j := eJ.symm ⟨i, hi⟩
          have hj : (eJ j).1 = i := congr_arg Subtype.val (eJ.apply_symm_apply ⟨i, hi⟩)
          have h1 : (c₁ i).isSome := by
            have : i ∈ Finset.univ.filter (fun l => (c₁ l).isSome) := by
              rw [(Finset.mem_filter.mp hc₁).2]; exact hi
            exact (Finset.mem_filter.mp this).2
          have h2 : (c₂ i).isSome := by
            have : i ∈ Finset.univ.filter (fun l => (c₂ l).isSome) := by
              rw [(Finset.mem_filter.mp hc₂).2]; exact hi
            exact (Finset.mem_filter.mp this).2
          have hcongr := congr_fun heq j
          rw [← hj]
          split at hcongr
          · rename_i b₁' hb₁'
            split at hcongr
            · rename_i b₂' hb₂'
              rw [hb₁', hb₂', hcongr]
            · rename_i hb₂'; rw [hj] at hb₂'; simp [hb₂'] at h2
          · rename_i hb₁'; rw [hj] at hb₁'; simp [hb₁'] at h1
        · have h1 : ¬ (c₁ i).isSome := fun hs => hi (by
            rw [← (Finset.mem_filter.mp hc₁).2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
          have h2 : ¬ (c₂ i).isSome := fun hs => hi (by
            rw [← (Finset.mem_filter.mp hc₂).2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
          cases h1' : c₁ i <;> cases h2' : c₂ i <;> simp [h1', h2'] at h1 h2 ⊢
      · intro α _
        let c : Fin k → Option Bool := fun i => if h : i ∈ J then some (α (eJ.symm ⟨i, h⟩)) else none
        refine ⟨c, ?_, ?_⟩
        · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; ext i; simp [c]
        · funext j
          have hc_eq : c (eJ j).1 = some (α j) := by
            simp [c, (eJ j).2]
          split
          · rename_i b hb; rw [hc_eq] at hb; exact Option.some.inj hb.symm
          · rename_i hb; rw [hc_eq] at hb; exact (Option.some_ne_none _ hb).elim
      · intro c hc
        set α : Fin J.card → Bool := fun j =>
          match h : c (eJ j).1 with
          | some b => b
          | none => False.elim (by
              have hmem : (eJ j).1 ∈ Finset.univ.filter (fun i => (c i).isSome) := by
                rw [(Finset.mem_filter.mp hc).2]; exact (eJ j).2
              simp [h] at hmem)
        have hhalf : (∏ i : Fin k, (c i).elim 1 (fun _ => (1 / 2 : ℝ))) = (1 / 2 : ℝ) ^ J.card := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => (c i).isSome)]
          have h1 : ∏ i ∈ Finset.univ.filter (fun i => ¬ (c i).isSome),
              (c i).elim 1 (fun _ => (1 / 2 : ℝ)) = 1 :=
            Finset.prod_eq_one fun i hi => by
              have hn := (Finset.mem_filter.mp hi).2
              cases h : c i with | none => rfl | some _ => simp [h] at hn
          have h2 : ∏ i ∈ Finset.univ.filter (fun i => (c i).isSome),
              (c i).elim 1 (fun _ => (1 / 2 : ℝ)) = (1 / 2 : ℝ) ^ J.card := by
            have hcongr : ∏ i ∈ Finset.univ.filter (fun i => (c i).isSome),
                (c i).elim 1 (fun _ => (1 / 2 : ℝ)) =
                ∏ _i ∈ Finset.univ.filter (fun i => (c i).isSome), (1 / 2 : ℝ) :=
              Finset.prod_congr rfl fun i hi => by
                have hs := (Finset.mem_filter.mp hi).2
                cases h : c i with | none => simp [h] at hs | some _ => rfl
            rw [hcongr, (Finset.mem_filter.mp hc).2, Finset.prod_const]
          rw [h1, h2, mul_one]
        have hcRot_eq (φ : Fin k → ℝ) :
            cRot φ c = (d * ρ) ^ J.card *
              applyTensor (fun j => rotMat (φ (eJ j).1)) M α := by
          unfold cRot applyTensor M
          have hinner (s : Fin k → AxisSym) :
              (∏ i : Fin k, (c i).elim 1 (fun b => d * ρ * coord2 b (rot2 (φ i) (vecE (s i))))) =
              (d * ρ) ^ J.card * ∏ j : Fin J.card, coord2 (α j) (rot2 (φ (eJ j).1) (vecE (s (eJ j).1))) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => (c i).isSome)]
            have h1 : ∏ i ∈ Finset.univ.filter (fun i => ¬ (c i).isSome),
                (c i).elim 1 (fun b => d * ρ * coord2 b (rot2 (φ i) (vecE (s i)))) = 1 :=
              Finset.prod_eq_one fun i hi => by
                have hn := (Finset.mem_filter.mp hi).2
                cases h : c i with | none => rfl | some _ => simp [h] at hn
            rw [h1, mul_one]
            have hfilt : Finset.univ.filter (fun i => (c i).isSome) = J := (Finset.mem_filter.mp hc).2
            rw [hfilt, ← Finset.prod_coe_sort J, ← Fintype.prod_equiv eJ _ _ (fun _ => rfl)]
            have hterm : ∀ j : Fin J.card,
                (c (eJ j).1).elim 1 (fun b => d * ρ * coord2 b (rot2 (φ (eJ j).1) (vecE (s (eJ j).1)))) =
                (d * ρ) * coord2 (α j) (rot2 (φ (eJ j).1) (vecE (s (eJ j).1))) := fun j => by
              dsimp only [α]
              split
              · rename_i b hb; simp [hb]
              · rename_i hb
                have hmem : (eJ j).1 ∈ Finset.univ.filter (fun i => (c i).isSome) := by
                  rw [hfilt]; exact (eJ j).2
                simp [hb] at hmem
            simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            rw [mul_pow]
          simp_rw [hinner, ← mul_assoc, mul_comm (P.pmf _) ((d * ρ) ^ J.card), mul_assoc, ← Finset.mul_sum]
          congr 1
          simp_rw [coord2_rot2_eq_sum, Fintype.prod_sum, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => ?_
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.prod_mul_distrib]; ring
        rw [hhalf, hcRot_eq (fun i => rotAngle K (t i)), hcRot_eq (fun _ => d / 2)]
        have hrot_eq : (fun j : Fin J.card => rotMat (rotAngle K (t (eJ j).1))) =
            (fun j : Fin J.card => rotMat (if t (eJ j).1 then d else 0)) := rfl
        rw [hrot_eq]
        rw [← mul_sub, mul_pow]
        have hpow_eq : ((d * ρ) ^ J.card) ^ 2 * (1 / 2 : ℝ) ^ J.card = (d ^ 2 * ρ ^ 2 / 2) ^ J.card := by
          rw [← pow_mul, mul_comm J.card 2, pow_mul, ← mul_pow]; congr 1; ring
        rw [mul_assoc, mul_comm _ ((1 / 2 : ℝ) ^ J.card), ← mul_assoc, hpow_eq]
    rw [hfiber_eq]
    have htens := tensor_rotation_diff_normSq_le hd_pos.le (fun j => t (eJ j).1) M
    rw [hM_normSq] at htens
    calc (d ^ 2 * ρ ^ 2 / 2) ^ J.card *
          ∑ α : Fin J.card → Bool,
            (applyTensor (fun j => rotMat (if t (eJ j).1 then d else 0)) M α -
             applyTensor (fun _ => rotMat (d / 2)) M α) ^ 2
        ≤ (d ^ 2 * ρ ^ 2 / 2) ^ J.card * (((J.card : ℝ) * d / 2) ^ 2 * tensorMomentSq P J) :=
          mul_le_mul_of_nonneg_left htens (pow_nonneg (by positivity) _)
      _ = d ^ 2 / 4 * ((J.card : ℝ) ^ 2 * momentEnergy K P J * (ρ ^ 2) ^ J.card) := by
          unfold momentEnergy
          have hpow : (d ^ 2 * ρ ^ 2 / 2) ^ J.card = (d ^ 2 / 2) ^ J.card * (ρ ^ 2) ^ J.card := by
            rw [← mul_pow]; congr 1; ring
          rw [hpow]; ring
  -- Combine Steps 2, 3, 4!
  calc mutualInfo (jointTY K hK k PT P) * Real.log 2
      ≤ 1 / (2 * (1 - d) ^ k) *
          ∑ t : Fin k → Bool, PT.pmf t *
            ∑ y : Fin k → AxisSym, (unifEPow k).pmf y * (ft t y - fbar y) ^ 2 := hmi_l2
    _ ≤ 1 / (2 * (1 - d) ^ k) *
          ∑ t : Fin k → Bool, PT.pmf t *
            ∑ y : Fin k → AxisSym, (unifEPow k).pmf y * (ft t y - fstar y) ^ 2 :=
        mul_le_mul_of_nonneg_left hmid_le (by positivity)
    _ ≤ 1 / (2 * (1 - d) ^ k) *
          ∑ t : Fin k → Bool, PT.pmf t *
            (d ^ 2 / 4 *
              ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin k) => J.Nonempty),
                ((J.card : ℝ) ^ 2) * momentEnergy K P J * (ρ ^ 2) ^ J.card) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hl2_bound t) (PT.nonneg t)
    _ = d ^ 2 / (8 * (1 - d) ^ k) *
          ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin k) => J.Nonempty),
            ((J.card : ℝ) ^ 2) * momentEnergy K P J * (ρ ^ 2) ^ J.card := by
        rw [← Finset.sum_mul, PT.sum_one, one_mul]
        ring

end InfoTheory.PaperProofs.DmInterferenceChannelBounds
