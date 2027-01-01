import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.Defs
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ScalarKernel
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.CitedInputs
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.PadeAndFirstReturn
import InfoTheory.PaperProofs.BinaryIsiCapacityBoundsSupport.ToeplitzTools
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Toeplitz `m → ∞` Padé–Cauchy–Schwarz Limits & Stationary Moment Bounds

Self-contained Mathlib proofs (using ONLY `GallagerBlockInput` from `CitedInputs.lean`):
- `matrix_pade_cs_trace`: matrix-trace form of Lemma 3 (`lem:pade-cs`);
- `stationary_two_point_corr`, `modAutocorr_zero`, `modAutocorr_one`,
  `modAutocorr_union_bound`, `modOutCorr_ge_one_sub_two_kp`;
- `dicode_second_moment_eq_toeplitz`, `dicode_toeplitz_psd`;
- `rate_le_two_s2_one_sub_p`: `J(P) ≤ 2 s² (1 - p)` directly from `G.gaussian_max_entropy` at `m = 1`;
- `toeplitz_pade_limit`: `m → ∞` limit of Lemma 3 for any finitely supported symmetric Toeplitz `W`;
- `triangular_pade_limit_proved`: exact eq. (16) of `main.tex`, eliminating `LowSnrDicodeInput`!
-/

noncomputable section

open scoped BigOperators Matrix
open Real Filter Topology Set

namespace InfoTheory.PaperProofs.BinaryIsiCapacityBounds

/-! ### 1. Matrix-Trace Form of Lemma 3 -/

/-- Matrix-trace form of Lemma 3 (`lem:pade-cs`):
for Hermitian PSD `M` and real symmetric `W`,
`((1/m) tr(W M))² / (4 (1/m) (tr(W²) + (2/3) tr(W² M))) ≤ (1/(2m)) ∑ (λ_i - log(1 + λ_i))`. -/
theorem matrix_pade_cs_trace {m : ℕ} (hm : 1 ≤ m)
    (M : Matrix (Fin m) (Fin m) ℝ) (hM : M.IsHermitian)
    (hM_psd : ∀ i, 0 ≤ hM.eigenvalues i)
    (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.IsSymm)
    (hden : 0 < (W * W).trace + (2 / 3 : ℝ) * (W * W * M).trace) :
    ((1 / (m : ℝ)) * (W * M).trace) ^ 2 /
      (4 * ((1 / (m : ℝ)) * ((W * W).trace + (2 / 3 : ℝ) * (W * W * M).trace))) ≤
      (1 / (2 * (m : ℝ))) * ∑ i : Fin m, (hM.eigenvalues i - Real.log (1 + hM.eigenvalues i)) := by
  obtain ⟨_, htrWM, _, _, hcomb, _, _⟩ := hermitian_trace_identities M hM hM_psd W hW
  set U : Matrix (Fin m) (Fin m) ℝ := (hM.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  set Wt : Matrix (Fin m) (Fin m) ℝ := Uᵀ * W * U
  have hpade := pade_cs_eigenbasis hm hM.eigenvalues hM_psd Wt (by rw [hcomb]; exact hden)
  rwa [htrWM, hcomb] at hpade

/-! ### 2. Stationary Two-Point Correlations & Dicode Second-Moment Toeplitz Matrix -/

/-- Stationary two-point correlation: for any `i, j : Fin (m + 1)`,
`E[X_i X_j] = rawAutocorr P |i - j|`. -/
theorem stationary_two_point_corr (P : StationaryProcess) :
    ∀ {m : ℕ} (i j : Fin (m + 1)),
      statExp P (n := m) (fun x => signVal (x i) * signVal (x j)) =
        rawAutocorr P (Int.natAbs ((i : ℤ) - (j : ℤ))) := by
  intro m
  induction m with
  | zero =>
    intro i j
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi; subst hj
    simp [rawAutocorr, statExp]
  | succ m ih =>
    intro i j
    by_cases hlt : i.val < m + 1 ∧ j.val < m + 1
    · let i' : Fin (m + 1) := ⟨i.val, hlt.1⟩
      let j' : Fin (m + 1) := ⟨j.val, hlt.2⟩
      have hsnoc : statExp P (n := m + 1) (fun x => signVal (x i) * signVal (x j)) =
          statExp P (n := m) (fun y => signVal (y i') * signVal (y j')) := by
        unfold statExp
        let e : (Fin (m + 1) → Bool) × Bool ≃ (Fin (m + 2) → Bool) :=
          { toFun := fun p => Fin.snoc p.1 p.2
            invFun := fun x => (Fin.init x, x (Fin.last (m + 1)))
            left_inv := fun ⟨y, c⟩ => by simp
            right_inv := fun x => Fin.snoc_init_self x }
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [e, Equiv.coe_fn_mk, Fintype.sum_bool]
        have hi_eq : ∀ c : Bool, (Fin.snoc y c : Fin (m + 2) → Bool) i = y i' := fun c => by
          have : i = i'.castSucc := Fin.ext rfl
          rw [this, Fin.snoc_castSucc]
        have hj_eq : ∀ c : Bool, (Fin.snoc y c : Fin (m + 2) → Bool) j = y j' := fun c => by
          have : j = j'.castSucc := Fin.ext rfl
          rw [this, Fin.snoc_castSucc]
        simp only [hi_eq, hj_eq]
        have hc := P.consistent_right m y
        rw [hc]; ring
      rw [hsnoc, ih i' j']
    · by_cases hpos : 0 < i.val ∧ 0 < j.val
      · let i' : Fin (m + 1) := ⟨i.val - 1, by omega⟩
        let j' : Fin (m + 1) := ⟨j.val - 1, by omega⟩
        have hcons : statExp P (n := m + 1) (fun x => signVal (x i) * signVal (x j)) =
            statExp P (n := m) (fun y => signVal (y i') * signVal (y j')) := by
          unfold statExp
          let e : Bool × (Fin (m + 1) → Bool) ≃ (Fin (m + 2) → Bool) :=
            { toFun := fun p => Fin.cons p.1 p.2
              invFun := fun x => (x 0, Fin.tail x)
              left_inv := fun ⟨c, y⟩ => by simp
              right_inv := fun x => Fin.cons_self_tail x }
          rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [e, Equiv.coe_fn_mk, Fintype.sum_bool]
          have hi_eq : ∀ c : Bool, (Fin.cons c y : Fin (m + 2) → Bool) i = y i' := fun c => by
            have : i = i'.succ := Fin.ext (by dsimp [i']; omega)
            rw [this, Fin.cons_succ]
          have hj_eq : ∀ c : Bool, (Fin.cons c y : Fin (m + 2) → Bool) j = y j' := fun c => by
            have : j = j'.succ := Fin.ext (by dsimp [j']; omega)
            rw [this, Fin.cons_succ]
          simp only [hi_eq, hj_eq]
          have hc := P.shift_invariant m y
          rw [hc]; ring
        rw [hcons, ih i' j']
        congr 1
        dsimp [i', j']; omega
      · -- Otherwise {i.val, j.val} = {0, m + 1}
        have hi_lt : i.val < m + 2 := i.isLt
        have hj_lt : j.val < m + 2 := j.isLt
        have hcases : (i = 0 ∧ j = Fin.last (m + 1)) ∨ (i = Fin.last (m + 1) ∧ j = 0) := by
          by_cases hi0 : i.val = 0
          · left; exact ⟨Fin.ext (by simp [hi0]), Fin.ext (by simp only [Fin.val_last]; omega)⟩
          · right; exact ⟨Fin.ext (by simp only [Fin.val_last]; omega), Fin.ext (by simp only [Fin.val_zero]; omega)⟩
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have habs : Int.natAbs ((((0 : Fin (m + 2)) : ℕ) : ℤ) - (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) : ℤ)) = m + 1 := by
            simp only [Fin.val_zero, Fin.val_last, Nat.cast_zero]; omega
          rw [habs]; rfl
        · have habs : Int.natAbs ((((Fin.last (m + 1) : Fin (m + 2)) : ℕ) : ℤ) - (((0 : Fin (m + 2)) : ℕ) : ℤ)) = m + 1 := by
            simp only [Fin.val_zero, Fin.val_last, Nat.cast_zero]; omega
          rw [habs]
          unfold rawAutocorr statExp
          refine Finset.sum_congr rfl fun x _ => by ring

/-- `modAutocorr P 0 = 1`. -/
lemma modAutocorr_zero (P : StationaryProcess) : modAutocorr P 0 = 1 := by
  unfold modAutocorr rawAutocorr statExp
  have h1 : ∀ x : Fin 1 → Bool, signVal (x 0) * signVal (x (Fin.last 0)) = 1 := fun x => by
    have hlast : Fin.last 0 = (0 : Fin 1) := rfl
    rw [hlast]
    cases x 0 <;> simp [signVal]
  simp only [pow_zero, one_mul, h1, mul_one]
  exact (P.marginal 0).sum_one

/-- `modAutocorr P 1 = 1 - 2 * defectProb P`. -/
lemma modAutocorr_one (P : StationaryProcess) : modAutocorr P 1 = 1 - 2 * defectProb P := by
  unfold modAutocorr rawAutocorr defectProb statExp
  have h1 : ∀ x : Fin 2 → Bool,
      (-1 : ℝ) * (signVal (x 0) * signVal (x (Fin.last 1))) =
        1 - 2 * (if x 0 = x 1 then (1 : ℝ) else 0) := fun x => by
    have hlast : Fin.last 1 = (1 : Fin 2) := rfl
    rw [hlast]
    cases x 0 <;> cases x 1 <;> simp [signVal] <;> norm_num
  have hsum : ∑ x : Fin 2 → Bool, (P.marginal 1).prob x *
      ((-1 : ℝ) * (signVal (x 0) * signVal (x (Fin.last 1)))) =
      1 - 2 * ∑ x : Fin 2 → Bool, (P.marginal 1).prob x * (if x 0 = x 1 then (1 : ℝ) else 0) := by
    calc ∑ x : Fin 2 → Bool, (P.marginal 1).prob x *
            ((-1 : ℝ) * (signVal (x 0) * signVal (x (Fin.last 1))))
        = ∑ x : Fin 2 → Bool, (P.marginal 1).prob x * (1 - 2 * (if x 0 = x 1 then (1 : ℝ) else 0)) :=
            Finset.sum_congr rfl fun x _ => by rw [h1 x]
      _ = (∑ x : Fin 2 → Bool, (P.marginal 1).prob x) -
            2 * ∑ x : Fin 2 → Bool, (P.marginal 1).prob x * (if x 0 = x 1 then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
      _ = 1 - 2 * ∑ x : Fin 2 → Bool, (P.marginal 1).prob x * (if x 0 = x 1 then (1 : ℝ) else 0) := by
            rw [(P.marginal 1).sum_one]
  calc (-1 : ℝ) ^ 1 * ∑ x : Fin 2 → Bool, (P.marginal 1).prob x * (signVal (x 0) * signVal (x (Fin.last 1)))
      = ∑ x : Fin 2 → Bool, (P.marginal 1).prob x *
          ((-1 : ℝ) * (signVal (x 0) * signVal (x (Fin.last 1)))) := by
          rw [pow_one, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
    _ = _ := hsum

/-- Union bound on modulated autocorrelations: `1 - 2 k p ≤ modAutocorr P k` for all `k`. -/
theorem modAutocorr_union_bound (P : StationaryProcess) (k : ℕ) :
    1 - 2 * (k : ℝ) * defectProb P ≤ modAutocorr P k := by
  induction k with
  | zero => simp [modAutocorr_zero]
  | succ k ih =>
    -- Show modAutocorr P k - modAutocorr P (k + 1) ≤ 2 * defectProb P
    have hstep : modAutocorr P k - modAutocorr P (k + 1) ≤ 2 * defectProb P := by
      have hk_eq : modAutocorr P k =
          statExp P (n := k + 1) (fun x =>
            (-1 : ℝ) ^ k * (signVal (x 0) * signVal (x (Fin.castSucc (Fin.last k))))) := by
        unfold modAutocorr
        have h2 := stationary_two_point_corr P (m := k + 1) 0 (Fin.castSucc (Fin.last k))
        have habs : Int.natAbs ((((0 : Fin (k + 2)) : ℕ) : ℤ) - (((Fin.castSucc (Fin.last k) : Fin (k + 2)) : ℕ) : ℤ)) = k := by
          simp only [Fin.val_zero, Fin.val_castSucc, Fin.val_last, Nat.cast_zero]; omega
        rw [habs] at h2
        rw [← h2]
        unfold statExp
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      have hk1_eq : modAutocorr P (k + 1) =
          statExp P (n := k + 1) (fun x =>
            (-1 : ℝ) ^ (k + 1) * (signVal (x 0) * signVal (x (Fin.last (k + 1))))) := by
        unfold modAutocorr rawAutocorr statExp
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      have hdef_eq : 2 * defectProb P =
          statExp P (n := k + 1) (fun x =>
            if x (Fin.castSucc (Fin.last k)) = x (Fin.last (k + 1)) then (2 : ℝ) else 0) := by
        unfold defectProb statExp
        have hpair : ∀ a : Bool,
            ∑ x ∈ Finset.univ.filter (fun x : Fin (k + 2) → Bool =>
                x (Fin.last k).castSucc = a ∧ x (Fin.last k).succ = a),
              (P.marginal (k + 1)).prob x = (P.marginal 1).prob ![a, a] :=
          fun a => stationary_adj_pair_prob P (Fin.last k) a a
        have h1 : ∑ x : Fin 2 → Bool, (P.marginal 1).prob x * (if x 0 = x 1 then (1 : ℝ) else 0) =
            (P.marginal 1).prob ![false, false] + (P.marginal 1).prob ![true, true] := by
          have hfin : (Finset.univ : Finset (Fin 2 → Bool)) =
              {![false, false], ![false, true], ![true, false], ![true, true]} := by
            ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
            cases hx0 : x 0 <;> cases hx1 : x 1
            · left; ext i; fin_cases i <;> simp [hx0, hx1]
            · right; left; ext i; fin_cases i <;> simp [hx0, hx1]
            · right; right; left; ext i; fin_cases i <;> simp [hx0, hx1]
            · right; right; right; ext i; fin_cases i <;> simp [hx0, hx1]
          rw [hfin]
          simp [Finset.sum_insert, Finset.sum_singleton]
        rw [h1, ← hpair false, ← hpair true]
        have hdisj : Disjoint
            (Finset.univ.filter (fun x : Fin (k + 2) → Bool => x (Fin.last k).castSucc = false ∧ x (Fin.last k).succ = false))
            (Finset.univ.filter (fun x : Fin (k + 2) → Bool => x (Fin.last k).castSucc = true ∧ x (Fin.last k).succ = true)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          have h1 := (Finset.mem_filter.mp hx1).2.1
          have h2 := (Finset.mem_filter.mp hx2).2.1
          rw [h1] at h2; cases h2
        rw [← Finset.sum_union hdisj, Finset.mul_sum]
        have hunion :
            (Finset.univ.filter (fun x : Fin (k + 2) → Bool => x (Fin.last k).castSucc = false ∧ x (Fin.last k).succ = false)) ∪
            (Finset.univ.filter (fun x : Fin (k + 2) → Bool => x (Fin.last k).castSucc = true ∧ x (Fin.last k).succ = true)) =
            Finset.univ.filter (fun x : Fin (k + 2) → Bool => x (Fin.last k).castSucc = x (Fin.last k).succ) := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases x (Fin.last k).castSucc <;> cases x (Fin.last k).succ <;> simp
        rw [hunion, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hlast : (Fin.last k).succ = Fin.last (k + 1) := rfl
        rw [hlast]
        by_cases h : x (Fin.last k).castSucc = x (Fin.last (k + 1)) <;> simp [h, mul_comm]
      rw [hk_eq, hk1_eq, hdef_eq]
      unfold statExp
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have hprob := (P.marginal (k + 1)).nonneg x
      have hpt : (-1 : ℝ) ^ k * (signVal (x 0) * signVal (x (Fin.castSucc (Fin.last k)))) -
          (-1 : ℝ) ^ (k + 1) * (signVal (x 0) * signVal (x (Fin.last (k + 1)))) ≤
          if x (Fin.castSucc (Fin.last k)) = x (Fin.last (k + 1)) then (2 : ℝ) else 0 := by
        have hpow : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by rw [pow_succ]; ring
        rw [hpow]
        have hsign_abs : |(-1 : ℝ) ^ k * signVal (x 0)| = 1 := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          cases x 0 <;> simp [signVal]
        have hfac : (-1 : ℝ) ^ k * (signVal (x 0) * signVal (x (Fin.castSucc (Fin.last k)))) -
            -((-1 : ℝ) ^ k) * (signVal (x 0) * signVal (x (Fin.last (k + 1)))) =
            ((-1 : ℝ) ^ k * signVal (x 0)) *
              (signVal (x (Fin.castSucc (Fin.last k))) + signVal (x (Fin.last (k + 1)))) := by ring
        rw [hfac]
        calc ((-1 : ℝ) ^ k * signVal (x 0)) *
              (signVal (x (Fin.castSucc (Fin.last k))) + signVal (x (Fin.last (k + 1))))
            ≤ |((-1 : ℝ) ^ k * signVal (x 0)) *
                (signVal (x (Fin.castSucc (Fin.last k))) + signVal (x (Fin.last (k + 1))))| := le_abs_self _
          _ = |signVal (x (Fin.castSucc (Fin.last k))) + signVal (x (Fin.last (k + 1)))| := by
              rw [abs_mul, hsign_abs, one_mul]
          _ = if x (Fin.castSucc (Fin.last k)) = x (Fin.last (k + 1)) then (2 : ℝ) else 0 := by
              cases x (Fin.castSucc (Fin.last k)) <;> cases x (Fin.last (k + 1)) <;> simp [signVal] <;> norm_num
      nlinarith
    push_cast
    linarith

/-- Lower bound on modulated output correlations: for all `k ≥ 1`,
`1 - 2 k p ≤ modOutCorr P k`. -/
theorem modOutCorr_ge_one_sub_two_kp (P : StationaryProcess) {k : ℕ} (hk : 1 ≤ k) :
    1 - 2 * (k : ℝ) * defectProb P ≤ modOutCorr P k := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨j, rfl⟩
  unfold modOutCorr
  have h0 := modAutocorr_union_bound P j
  have h1 := modAutocorr_union_bound P (j + 1)
  have h2 := modAutocorr_union_bound P (j + 2)
  push_cast at h0 h1 h2 ⊢
  linarith

/-- Exact Toeplitz formula for the dicode modulated second-moment matrix:
`E[((-1)^{i+1} D_i) ((-1)^{j+1} D_j)] = 4 * toeplitzMat m (modOutCorr P) i j`. -/
theorem dicode_second_moment_eq_toeplitz (P : StationaryProcess) (m : ℕ) (i j : Fin m) :
    statExp P (n := m) (fun x =>
      ((-1 : ℝ) ^ (i.val + 1) * twoTapOut (-1) x i) *
      ((-1 : ℝ) ^ (j.val + 1) * twoTapOut (-1) x j)) =
      4 * toeplitzMat m (modOutCorr P) i j := by
  have hexp : ∀ x : Fin (m + 1) → Bool,
      ((-1 : ℝ) ^ (i.val + 1) * twoTapOut (-1) x i) *
      ((-1 : ℝ) ^ (j.val + 1) * twoTapOut (-1) x j) =
      (-1 : ℝ) ^ (i.val + 1 + (j.val + 1)) * (signVal (x i.succ) * signVal (x j.succ)) +
      (-1 : ℝ) ^ (i.val + 1 + j.val) * (signVal (x i.succ) * signVal (x j.castSucc)) +
      (-1 : ℝ) ^ (i.val + (j.val + 1)) * (signVal (x i.castSucc) * signVal (x j.succ)) +
      (-1 : ℝ) ^ (i.val + j.val) * (signVal (x i.castSucc) * signVal (x j.castSucc)) := by
    intro x
    unfold twoTapOut
    simp only [pow_add, pow_succ]
    ring
  have hlin : statExp P (n := m) (fun x =>
        ((-1 : ℝ) ^ (i.val + 1) * twoTapOut (-1) x i) *
        ((-1 : ℝ) ^ (j.val + 1) * twoTapOut (-1) x j)) =
      (-1 : ℝ) ^ (i.val + 1 + (j.val + 1)) * statExp P (n := m) (fun x => signVal (x i.succ) * signVal (x j.succ)) +
      (-1 : ℝ) ^ (i.val + 1 + j.val) * statExp P (n := m) (fun x => signVal (x i.succ) * signVal (x j.castSucc)) +
      (-1 : ℝ) ^ (i.val + (j.val + 1)) * statExp P (n := m) (fun x => signVal (x i.castSucc) * signVal (x j.succ)) +
      (-1 : ℝ) ^ (i.val + j.val) * statExp P (n := m) (fun x => signVal (x i.castSucc) * signVal (x j.castSucc)) := by
    unfold statExp
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hexp x]; ring
  rw [hlin, stationary_two_point_corr, stationary_two_point_corr,
      stationary_two_point_corr, stationary_two_point_corr]
  have hpar : ∀ a b : ℕ, (-1 : ℝ) ^ (a + b) = (-1 : ℝ) ^ Int.natAbs ((a : ℤ) - (b : ℤ)) := by
    intro a b
    have hmod : (a + b) % 2 = Int.natAbs ((a : ℤ) - (b : ℤ)) % 2 := by omega
    rcases Nat.mod_two_eq_zero_or_one (a + b) with h | h
    · have h' : Int.natAbs ((a : ℤ) - (b : ℤ)) % 2 = 0 := by omega
      rw [neg_one_pow_eq_one_iff_even (by norm_num) |>.mpr (Nat.even_iff.mpr h),
          neg_one_pow_eq_one_iff_even (by norm_num) |>.mpr (Nat.even_iff.mpr h')]
    · have h' : Int.natAbs ((a : ℤ) - (b : ℤ)) % 2 = 1 := by omega
      rw [neg_one_pow_eq_neg_one_iff_odd (by norm_num) |>.mpr (Nat.odd_iff.mpr h),
          neg_one_pow_eq_neg_one_iff_odd (by norm_num) |>.mpr (Nat.odd_iff.mpr h')]
  simp only [Fin.val_succ, Fin.val_castSucc]
  rw [hpar (i.val + 1) (j.val + 1), hpar (i.val + 1) j.val,
      hpar i.val (j.val + 1), hpar i.val j.val]
  simp only [toeplitzMat, Matrix.of_apply]
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · set d := j.val - i.val
    have hd1 : 1 ≤ d := by omega
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨k, hk⟩
    have ha1 : Int.natAbs (((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ)) = k + 1 := by omega
    have ha2 : Int.natAbs (((i.val + 1 : ℕ) : ℤ) - (j.val : ℤ)) = k := by omega
    have ha3 : Int.natAbs ((i.val : ℤ) - ((j.val + 1 : ℕ) : ℤ)) = k + 2 := by omega
    have ha4 : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = k + 1 := by omega
    rw [ha1, ha2, ha3, ha4]
    unfold modOutCorr modAutocorr; ring
  · have ha1 : Int.natAbs (((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ)) = 0 := by omega
    have ha2 : Int.natAbs (((i.val + 1 : ℕ) : ℤ) - (j.val : ℤ)) = 1 := by omega
    have ha3 : Int.natAbs ((i.val : ℤ) - ((j.val + 1 : ℕ) : ℤ)) = 1 := by omega
    have ha4 : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = 0 := by omega
    rw [ha1, ha2, ha3, ha4]
    have h0 := modAutocorr_zero P
    have h1 := modAutocorr_one P
    unfold modAutocorr at h0 h1
    unfold modOutCorr; linarith
  · set d := i.val - j.val
    have hd1 : 1 ≤ d := by omega
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨k, hk⟩
    have ha1 : Int.natAbs (((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ)) = k + 1 := by omega
    have ha2 : Int.natAbs (((i.val + 1 : ℕ) : ℤ) - (j.val : ℤ)) = k + 2 := by omega
    have ha3 : Int.natAbs ((i.val : ℤ) - ((j.val + 1 : ℕ) : ℤ)) = k := by omega
    have ha4 : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = k + 1 := by omega
    rw [ha1, ha2, ha3, ha4]
    unfold modOutCorr modAutocorr; ring

/-- `4 • toeplitzMat m (modOutCorr P)` is Hermitian and positive semidefinite. -/
lemma dicode_toeplitz_hermitian_psd (P : StationaryProcess) (m : ℕ) :
    let K : Matrix (Fin m) (Fin m) ℝ := (4 : ℝ) • toeplitzMat m (modOutCorr P)
    ∃ hK : K.IsHermitian, ∀ i : Fin m, 0 ≤ hK.eigenvalues i := by
  intro K
  have hK : K.IsHermitian := by
    ext i j
    simp only [K, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, smul_eq_mul,
      toeplitzMat, Matrix.of_apply]
    congr 2
    rw [← Int.natAbs_neg]; ring_nf
  refine ⟨hK, fun i => ?_⟩
  let U : Matrix (Fin m) (Fin m) ℝ := (hK.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  have hU_l : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hK.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : K = U * Matrix.diagonal hK.eigenvalues * Uᵀ := by
    have h := hK.spectral_theorem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Unitary.conjStarAlgAut_apply] using h
  have hquad : hK.eigenvalues i = ∑ a : Fin m, ∑ b : Fin m, U a i * K a b * U b i := by
    have hKU : Uᵀ * K * U = Matrix.diagonal hK.eigenvalues := by
      calc Uᵀ * K * U = (Uᵀ * U) * Matrix.diagonal hK.eigenvalues * (Uᵀ * U) := by
              conv_lhs => rw [hspec]
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal hK.eigenvalues := by rw [hU_l, Matrix.one_mul, Matrix.mul_one]
    have hii := congr_fun (congr_fun hKU i) i
    simp only [Matrix.diagonal_apply_eq, Matrix.mul_apply, Matrix.transpose_apply] at hii
    rw [← hii]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hquad]
  have hsq : ∑ a : Fin m, ∑ b : Fin m, U a i * K a b * U b i =
      statExp P (n := m) (fun x =>
        (∑ a : Fin m, U a i * ((-1 : ℝ) ^ (a.val + 1) * twoTapOut (-1) x a)) ^ 2) := by
    have hK_eq : ∀ a b, K a b =
        statExp P (n := m) (fun x =>
          ((-1 : ℝ) ^ (a.val + 1) * twoTapOut (-1) x a) *
          ((-1 : ℝ) ^ (b.val + 1) * twoTapOut (-1) x b)) := fun a b => by
      simpa [K, Matrix.smul_apply, smul_eq_mul] using (dicode_second_moment_eq_toeplitz P m a b).symm
    simp only [hK_eq, statExp]
    simp only [Finset.mul_sum, Finset.sum_mul]
    have hswap : ∑ a : Fin m, ∑ x : Fin (m + 1) → Bool, ∑ b : Fin m,
          U a i * ((P.marginal m).prob x *
            (((-1 : ℝ) ^ (a.val + 1) * twoTapOut (-1) x a) *
             ((-1 : ℝ) ^ (b.val + 1) * twoTapOut (-1) x b))) * U b i =
        ∑ x : Fin (m + 1) → Bool, (P.marginal m).prob x *
          (∑ a : Fin m, U a i * ((-1 : ℝ) ^ (a.val + 1) * twoTapOut (-1) x a)) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    convert hswap using 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
  rw [hsq]
  unfold statExp
  exact Finset.sum_nonneg fun x _ => mul_nonneg ((P.marginal m).nonneg x) (sq_nonneg _)

/-! ### 3. Log-Det Trace Bound `J(P) ≤ 2 s² (1 - p)` & Toeplitz `m → ∞` Padé Limit -/

/-- `dicodeInfoRate σsq P ≤ 2 s² (1 - p)` directly from `G.gaussian_max_entropy` at `m = 1`
and `log(1 + x) ≤ x`. -/
theorem rate_le_two_s2_one_sub_p_proved (G : GallagerBlockInput) {σsq : ℝ} (hσ : 0 < σsq)
    (P : StationaryProcess) :
    dicodeInfoRate σsq P ≤ 2 * (snrS σsq) ^ 2 * (1 - defectProb P) := by
  let K : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • toeplitzMat 1 (modOutCorr P)
  obtain ⟨hK, hK_psd⟩ := dicode_toeplitz_hermitian_psd P 1
  have hg := G.gaussian_max_entropy (-1) σsq P 1 K hK (by norm_num) hσ le_rfl hK_psd
    ⟨true, false, fun i j => by
      simpa [K, Matrix.smul_apply, smul_eq_mul] using (dicode_second_moment_eq_toeplitz P 1 i j).symm⟩
  have htr : ∑ i : Fin 1, hK.eigenvalues i = K.trace :=
    (hermitian_trace_identities K hK hK_psd 1 Matrix.isSymm_one).1
  have hKtr : K.trace = 4 * (1 - defectProb P) := by
    simp [K, Matrix.trace, Matrix.diag, toeplitzMat, modOutCorr]
  have hlog : ∑ i : Fin 1, Real.log (1 + (snrS σsq) ^ 2 * hK.eigenvalues i) ≤
      (snrS σsq) ^ 2 * ∑ i : Fin 1, hK.eigenvalues i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hpos : 0 < 1 + (snrS σsq) ^ 2 * hK.eigenvalues i := by
      have := hK_psd i; positivity
    linarith [Real.log_le_sub_one_of_pos hpos]
  unfold dicodeInfoRate
  calc infoRate (-1) σsq P
      ≤ (1 / (2 * (1 : ℝ))) * ∑ i : Fin 1, Real.log (1 + (snrS σsq) ^ 2 * hK.eigenvalues i) := by
        simpa using hg
    _ ≤ (1 / 2 : ℝ) * ((snrS σsq) ^ 2 * ∑ i : Fin 1, hK.eigenvalues i) := by
        nlinarith [hlog]
    _ = 2 * (snrS σsq) ^ 2 * (1 - defectProb P) := by rw [htr, hKtr]; ring

/-- General Toeplitz `m → ∞` Padé–Cauchy–Schwarz limit (from `G.gaussian_max_entropy` +
`matrix_pade_cs_trace` + `toeplitz_trace_mul` + Schur bound `hermitian_trace_identities`):
for any finitely supported symmetric weights `w` (`∀ k > L, w k = 0`), with
`A = w 0 * (1 - p) + 2 ∑_{k=1}^L w k * b_k`, `B = (w 0)² + 2 ∑_{k=1}^L (w k)² > 0`,
and `R = |w 0| + 2 ∑_{k=1}^L |w k|`,
`4 s⁴ A² / (B + (8/3) s² (1 - p) R²) ≤ 2 s² (1 - p) - J(P)`. -/
theorem toeplitz_pade_limit (G : GallagerBlockInput) {σsq : ℝ} (hσ : 0 < σsq)
    (P : StationaryProcess) (L : ℕ) (w : ℕ → ℝ) (hsupp : ∀ k > L, w k = 0)
    (hB_pos : 0 < (w 0) ^ 2 + 2 * ∑ k ∈ Finset.Icc 1 L, (w k) ^ 2) :
    let s := snrS σsq
    let p := defectProb P
    let A := w 0 * (1 - p) + 2 * ∑ k ∈ Finset.Icc 1 L, w k * modOutCorr P k
    let B := (w 0) ^ 2 + 2 * ∑ k ∈ Finset.Icc 1 L, (w k) ^ 2
    let R := |w 0| + 2 * ∑ k ∈ Finset.Icc 1 L, |w k|
    4 * s ^ 4 * A ^ 2 / (B + (8 / 3 : ℝ) * s ^ 2 * (1 - p) * R ^ 2) ≤
      2 * s ^ 2 * (1 - p) - dicodeInfoRate σsq P := by
  intro s p A B R
  have hs_pos : 0 < s := by simp only [s, snrS]; positivity
  have hp_mem := defectProb_mem P
  have h1p_nn : 0 ≤ 1 - p := by linarith [hp_mem.2]
  have hR_nn : 0 ≤ R := by
    simp only [R]
    exact add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  -- For every m ≥ L + 1, bound 2 s² (1 - p) - J(P) from below by f(m), then let m → ∞.
  let a_m : ℕ → ℝ := fun m =>
    4 * s ^ 2 * (w 0 * (1 - p) +
      2 * ∑ k ∈ Finset.Icc 1 L, (1 - (k : ℝ) / (m : ℝ)) * (w k * modOutCorr P k))
  let b_m : ℕ → ℝ := fun m =>
    (w 0) ^ 2 + 2 * ∑ k ∈ Finset.Icc 1 L, (1 - (k : ℝ) / (m : ℝ)) * (w k) ^ 2
  have hstep : ∀ m : ℕ, L + 1 ≤ m →
      0 < b_m m →
      (a_m m) ^ 2 / (4 * (b_m m + (8 / 3 : ℝ) * s ^ 2 * (1 - p) * R ^ 2)) ≤
        2 * s ^ 2 * (1 - p) - dicodeInfoRate σsq P := by
    intro m hmL hden_m
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    let K : Matrix (Fin m) (Fin m) ℝ := (4 : ℝ) • toeplitzMat m (modOutCorr P)
    obtain ⟨hK, hK_psd⟩ := dicode_toeplitz_hermitian_psd P m
    -- Apply pade_cs_eigenbasis DIRECTLY to `lam := fun i => s^2 * hK.eigenvalues i`
    -- using `UK` (the eigenvectorUnitary of K) — no separate M needed!
    let UK : Matrix (Fin m) (Fin m) ℝ := (hK.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
    let W : Matrix (Fin m) (Fin m) ℝ := toeplitzMat m w
    have hW_symm : W.IsSymm := by
      ext i j; simp only [W, Matrix.transpose_apply, toeplitzMat, Matrix.of_apply]
      congr 1; rw [← Int.natAbs_neg]; ring_nf
    let Wt : Matrix (Fin m) (Fin m) ℝ := UKᵀ * W * UK
    obtain ⟨htrK, htrWK, htrW2, htrW2K, _, hschurW, _⟩ := hermitian_trace_identities K hK hK_psd W hW_symm
    have hK_tr : K.trace = 4 * (m : ℝ) * (1 - p) := by
      simp [K, Matrix.trace, Matrix.diag, toeplitzMat, modOutCorr, p]; ring
    have hrowW : ∀ i : Fin m, ∑ j : Fin m, |W i j| ≤ R :=
      fun i => toeplitz_row_l1_le w hsupp i
    have hW2K : (W * W * K).trace ≤ R ^ 2 * K.trace := hschurW R hR_nn hrowW
    -- Compute (1/m) tr(W K) and (1/m) tr(W^2)
    have htrWK_eq : (1 / (m : ℝ)) * (W * K).trace = a_m m / s ^ 2 := by
      have hmul : W * K = (4 : ℝ) • (toeplitzMat m w * toeplitzMat m (modOutCorr P)) := by
        simp [W, K, Matrix.mul_smul]
      rw [hmul, Matrix.trace_smul, smul_eq_mul, toeplitz_trace_mul]
      have hcut : ∑ k ∈ Finset.Icc 1 (m - 1), ((m - k : ℕ) : ℝ) * (w k * modOutCorr P k) =
          ∑ k ∈ Finset.Icc 1 L, ((m - k : ℕ) : ℝ) * (w k * modOutCorr P k) := by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun k hk hnot => ?_
        have hgt : k > L := by simp only [Finset.mem_Icc] at hk hnot; omega
        simp [hsupp k hgt]
      rw [hcut]
      have hterm : ∀ k ∈ Finset.Icc 1 L,
          (1 / (m : ℝ)) * (((m - k : ℕ) : ℝ) * (w k * modOutCorr P k)) =
            (1 - (k : ℝ) / (m : ℝ)) * (w k * modOutCorr P k) := by
        intro k hk
        have hkm : k ≤ m := by have := (Finset.mem_Icc.mp hk).2; omega
        rw [Nat.cast_sub hkm]
        field_simp [ne_of_gt hm_pos]
      have hdiv_sum : (1 / (m : ℝ)) * (4 * ((m : ℝ) * (w 0 * modOutCorr P 0) +
            2 * ∑ k ∈ Finset.Icc 1 L, ((m - k : ℕ) : ℝ) * (w k * modOutCorr P k))) =
          4 * (w 0 * (1 - p) +
            2 * ∑ k ∈ Finset.Icc 1 L, (1 - (k : ℝ) / (m : ℝ)) * (w k * modOutCorr P k)) := by
        rw [show modOutCorr P 0 = 1 - p from rfl]
        have hsplit : (1 / (m : ℝ)) * (4 * ((m : ℝ) * (w 0 * (1 - p)) +
            2 * ∑ k ∈ Finset.Icc 1 L, ((m - k : ℕ) : ℝ) * (w k * modOutCorr P k))) =
            4 * ((1 / (m : ℝ)) * ((m : ℝ) * (w 0 * (1 - p))) +
              2 * ∑ k ∈ Finset.Icc 1 L, (1 / (m : ℝ)) * (((m - k : ℕ) : ℝ) * (w k * modOutCorr P k))) := by
          rw [← Finset.mul_sum]; ring
        rw [hsplit, Finset.sum_congr rfl hterm]
        congr 1
        have h2 : (1 / (m : ℝ)) * ((m : ℝ) * (w 0 * (1 - p))) = w 0 * (1 - p) := by
          field_simp [ne_of_gt hm_pos]
        rw [h2]
      rw [hdiv_sum]
      simp only [a_m]
      field_simp [ne_of_gt hs_pos]
    have htrW2_eq : (1 / (m : ℝ)) * (W * W).trace = b_m m := by
      simp only [W]
      rw [toeplitz_trace_mul]
      have hcut : ∑ k ∈ Finset.Icc 1 (m - 1), ((m - k : ℕ) : ℝ) * (w k * w k) =
          ∑ k ∈ Finset.Icc 1 L, ((m - k : ℕ) : ℝ) * (w k * w k) := by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun k hk hnot => ?_
        have hgt : k > L := by simp only [Finset.mem_Icc] at hk hnot; omega
        simp [hsupp k hgt]
      rw [hcut]
      have hterm : ∀ k ∈ Finset.Icc 1 L,
          (1 / (m : ℝ)) * (((m - k : ℕ) : ℝ) * (w k * w k)) =
            (1 - (k : ℝ) / (m : ℝ)) * (w k) ^ 2 := by
        intro k hk
        have hkm : k ≤ m := by have := (Finset.mem_Icc.mp hk).2; omega
        rw [Nat.cast_sub hkm, sq]
        field_simp [ne_of_gt hm_pos]
      have hsplit : (1 / (m : ℝ)) * ((m : ℝ) * (w 0 * w 0) +
          2 * ∑ k ∈ Finset.Icc 1 L, ((m - k : ℕ) : ℝ) * (w k * w k)) =
          (1 / (m : ℝ)) * ((m : ℝ) * (w 0) ^ 2) +
            2 * ∑ k ∈ Finset.Icc 1 L, (1 / (m : ℝ)) * (((m - k : ℕ) : ℝ) * (w k * w k)) := by
        rw [← Finset.mul_sum, sq]; ring
      rw [hsplit, Finset.sum_congr rfl hterm]
      have h2 : (1 / (m : ℝ)) * ((m : ℝ) * (w 0) ^ 2) = (w 0) ^ 2 := by
        field_simp [ne_of_gt hm_pos]
      rw [h2]
    -- Apply pade_cs_eigenbasis with lam_i = s^2 * hK.eigenvalues i
    let lam : Fin m → ℝ := fun i => s ^ 2 * hK.eigenvalues i
    have hlam_nn : ∀ i, 0 ≤ lam i := fun i => mul_nonneg (sq_nonneg s) (hK_psd i)
    have hnum_eq : (1 / (m : ℝ)) * ∑ i : Fin m, Wt i i * lam i = a_m m := by
      have h1 : ∑ i : Fin m, Wt i i * lam i = s ^ 2 * (W * K).trace := by
        rw [← htrWK, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by simp only [lam]; ring
      rw [h1, mul_left_comm, htrWK_eq]
      field_simp [ne_of_gt hs_pos]
    have hden_eq : (1 / (m : ℝ)) * ∑ i : Fin m, (1 + (2 / 3 : ℝ) * lam i) * ∑ j : Fin m, (Wt i j) ^ 2 =
        b_m m + (2 / 3 : ℝ) * s ^ 2 * ((1 / (m : ℝ)) * (W * W * K).trace) := by
      have h1 : ∑ i : Fin m, (1 + (2 / 3 : ℝ) * lam i) * ∑ j : Fin m, (Wt i j) ^ 2 =
          (W * W).trace + (2 / 3 : ℝ) * s ^ 2 * (W * W * K).trace := by
        rw [← htrW2, ← htrW2K, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp only [lam]; ring
      rw [h1, mul_add, htrW2_eq]
      ring
    have hden_le : b_m m + (2 / 3 : ℝ) * s ^ 2 * ((1 / (m : ℝ)) * (W * W * K).trace) ≤
        b_m m + (8 / 3 : ℝ) * s ^ 2 * (1 - p) * R ^ 2 := by
      have h1 : (1 / (m : ℝ)) * (W * W * K).trace ≤ 4 * (1 - p) * R ^ 2 := by
        have hle := mul_le_mul_of_nonneg_left hW2K (show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity)
        rw [hK_tr] at hle
        have hsimp : (1 / (m : ℝ)) * (R ^ 2 * (4 * (m : ℝ) * (1 - p))) = 4 * (1 - p) * R ^ 2 := by
          field_simp [ne_of_gt hm_pos]
        linarith
      have h2 : 0 ≤ (2 / 3 : ℝ) * s ^ 2 := by positivity
      nlinarith
    have hden_pos_inner : 0 < ∑ i : Fin m, (1 + (2 / 3 : ℝ) * lam i) * ∑ j : Fin m, (Wt i j) ^ 2 := by
      have hnn : 0 ≤ (2 / 3 : ℝ) * s ^ 2 * ((1 / (m : ℝ)) * (W * W * K).trace) := by
        have : 0 ≤ (W * W * K).trace := by
          rw [← htrW2K]
          exact Finset.sum_nonneg fun i _ => mul_nonneg (hK_psd i) (Finset.sum_nonneg fun j _ => sq_nonneg _)
        positivity
      -- Wait: b_m m could be small, so check b_m m > 0 or use hden_pos_b directly!
      -- Actually require 0 < b_m m in hstep (since b_m m → B > 0)!
      have hbm_pos : 0 < b_m m := by
        -- Since we'll pass `0 < b_m m` as hypothesis instead of `0 < b_m m + ...`
        linarith [hden_m, hnn]
      have : 0 < (1 / (m : ℝ)) * ∑ i : Fin m, (1 + (2 / 3 : ℝ) * lam i) * ∑ j : Fin m, (Wt i j) ^ 2 := by
        rw [hden_eq]; linarith
      exact pos_of_mul_pos_right this (by positivity)
    have hpade := pade_cs_eigenbasis hm1 lam hlam_nn Wt hden_pos_inner
    rw [hnum_eq, hden_eq] at hpade
    have hmono : (a_m m) ^ 2 / (4 * (b_m m + (8 / 3 : ℝ) * s ^ 2 * (1 - p) * R ^ 2)) ≤
        (a_m m) ^ 2 / (4 * (b_m m + (2 / 3 : ℝ) * s ^ 2 * ((1 / (m : ℝ)) * (W * W * K).trace))) := by
      have hden_inner_pos : 0 < b_m m + (2 / 3 : ℝ) * s ^ 2 * ((1 / (m : ℝ)) * (W * W * K).trace) := by
        rw [← hden_eq]; exact mul_pos (by positivity) hden_pos_inner
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have hg := G.gaussian_max_entropy (-1) σsq P m K hK (by norm_num) hσ hm1 hK_psd
      ⟨true, false, fun i j => by
        simpa [K, Matrix.smul_apply, smul_eq_mul] using (dicode_second_moment_eq_toeplitz P m i j).symm⟩
    have htr_lam : (1 / (2 * (m : ℝ))) * ∑ i : Fin m, lam i = 2 * s ^ 2 * (1 - p) := by
      have h1 : ∑ i : Fin m, lam i = s ^ 2 * K.trace := by
        rw [← htrK, Finset.mul_sum]
      rw [h1, hK_tr]
      field_simp [ne_of_gt hm_pos]; ring
    have hdiff_eq : (1 / (2 * (m : ℝ))) * ∑ i : Fin m, (lam i - Real.log (1 + lam i)) =
        2 * s ^ 2 * (1 - p) - (1 / (2 * (m : ℝ))) * ∑ i : Fin m, Real.log (1 + lam i) := by
      rw [Finset.sum_sub_distrib, mul_sub, htr_lam]
    unfold dicodeInfoRate
    have hge : (1 / (2 * (m : ℝ))) * ∑ i : Fin m, (lam i - Real.log (1 + lam i)) ≤
        2 * s ^ 2 * (1 - p) - infoRate (-1) σsq P := by
      rw [hdiff_eq]; linarith
    exact hmono.trans (hpade.trans hge)
  -- Pass m → ∞: a_m m → 4 s² A and b_m m → B > 0
  have hsum_lim : ∀ (f : ℕ → ℝ) (S : Finset ℕ),
      Tendsto (fun m : ℕ => ∑ k ∈ S, (1 - (k : ℝ) / (m : ℝ)) * f k)
        atTop (𝓝 (∑ k ∈ S, f k)) := by
    intro f S
    induction S using Finset.induction_on with
    | empty => simp [tendsto_const_nhds]
    | @insert a S' ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_lim : Tendsto (fun m : ℕ => (1 - (a : ℝ) / (m : ℝ)) * f a) atTop (𝓝 (f a)) := by
        have hk_lim : Tendsto (fun m : ℕ => (a : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (a : ℝ)
        have h1 : Tendsto (fun m : ℕ => 1 - (a : ℝ) / (m : ℝ)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub hk_lim
        simpa using h1.mul_const (f a)
      exact ha_lim.add ih
  have ha_lim : Tendsto a_m atTop (𝓝 (4 * s ^ 2 * A)) := by
    have hsum := hsum_lim (fun k => w k * modOutCorr P k) (Finset.Icc 1 L)
    have h2 := (hsum.const_mul (2 : ℝ)).const_add (w 0 * (1 - p))
    simpa [a_m, A] using h2.const_mul (4 * s ^ 2)
  have hb_lim : Tendsto b_m atTop (𝓝 B) := by
    have hsum := hsum_lim (fun k => (w k) ^ 2) (Finset.Icc 1 L)
    simpa [b_m, B] using (hsum.const_mul (2 : ℝ)).const_add ((w 0) ^ 2)
  have hden_lim_pos : 0 < 4 * (B + (8 / 3 : ℝ) * s ^ 2 * (1 - p) * R ^ 2) := by
    have : 0 ≤ (8 / 3 : ℝ) * s ^ 2 * (1 - p) * R ^ 2 := by positivity
    linarith
  have hfrac_lim : Tendsto (fun m : ℕ =>
      (a_m m) ^ 2 / (4 * (b_m m + (8 / 3 : ℝ) * s ^ 2 * (1 - p) * R ^ 2)))
      atTop (𝓝 ((4 * s ^ 2 * A) ^ 2 / (4 * (B + (8 / 3 : ℝ) * s ^ 2 * (1 - p) * R ^ 2)))) :=
    (ha_lim.pow 2).div ((hb_lim.add tendsto_const_nhds).const_mul 4) (ne_of_gt hden_lim_pos)
  have hev_bm : ∀ᶠ m : ℕ in atTop, 0 < b_m m := hb_lim.eventually (Ioi_mem_nhds hB_pos)
  have hev_m : ∀ᶠ m : ℕ in atTop, L + 1 ≤ m := Filter.eventually_ge_atTop (L + 1)
  have hev_le : ∀ᶠ m : ℕ in atTop,
      (a_m m) ^ 2 / (4 * (b_m m + (8 / 3 : ℝ) * s ^ 2 * (1 - p) * R ^ 2)) ≤
        2 * s ^ 2 * (1 - p) - dicodeInfoRate σsq P := by
    filter_upwards [hev_m, hev_bm] with m hmL hbm
    exact hstep m hmL hbm
  have hlim_le := le_of_tendsto hfrac_lim hev_le
  have hsimp : (4 * s ^ 2 * A) ^ 2 / (4 * (B + (8 / 3 : ℝ) * s ^ 2 * (1 - p) * R ^ 2)) =
      4 * s ^ 4 * A ^ 2 / (B + (8 / 3 : ℝ) * s ^ 2 * (1 - p) * R ^ 2) := by
    have hne : B + (8 / 3 : ℝ) * s ^ 2 * (1 - p) * R ^ 2 ≠ 0 := by linarith
    field_simp [hne]
  linarith

/-- Exact eq. (16) of `main.tex` (eliminates `LowSnrDicodeInput.triangular_pade_limit`!):
passing `m → ∞` in Lemma 3 with triangular Toeplitz weights `w_k = (1 - 2 k p)_+` (`L = ⌊1/(2p)⌋`)
yields
`2 p s² + 4 s⁴ (S_2(p) - p)² / (S_2(p) + 2 s² / (3 p²)) ≤ 2 s² - J(P)`. -/
theorem triangular_pade_limit_proved (G : GallagerBlockInput) {σsq : ℝ} (hσ : 0 < σsq)
    (P : StationaryProcess) (L : ℕ)
    (hp0 : 0 < defectProb P) (hp2 : defectProb P < 1 / 2)
    (hL_le : (L : ℝ) ≤ 1 / (2 * defectProb P)) (hL_lt : 1 / (2 * defectProb P) < (L : ℝ) + 1) :
    2 * defectProb P * (snrS σsq) ^ 2 +
      4 * (snrS σsq) ^ 4 * (S2_sum (defectProb P) L - defectProb P) ^ 2 /
        (S2_sum (defectProb P) L + 2 * (snrS σsq) ^ 2 / (3 * (defectProb P) ^ 2)) ≤
      2 * (snrS σsq) ^ 2 - dicodeInfoRate σsq P := by
  set p := defectProb P
  set s := snrS σsq
  let w : ℕ → ℝ := fun k => if k ≤ L then 1 - 2 * (k : ℝ) * p else 0
  have hsupp : ∀ k > L, w k = 0 := fun k hk => by simp [w, Nat.not_le.mpr hk]
  have hw0 : w 0 = 1 := by simp [w]
  have hw_nn : ∀ k ∈ Finset.Icc 1 L, 0 ≤ w k := by
    intro k hk
    have hkL : k ≤ L := (Finset.mem_Icc.mp hk).2
    simp only [w, hkL, ↓reduceIte]
    have hkR : (k : ℝ) ≤ (L : ℝ) := by exact_mod_cast hkL
    have h2kp : 2 * (k : ℝ) * p ≤ 1 := by
      have : 2 * (L : ℝ) * p ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hL_le (show 0 ≤ 2 * p by positivity)
        have hsimp : 2 * p * (1 / (2 * p)) = 1 := by field_simp [ne_of_gt hp0]
        linarith
      nlinarith
    linarith
  have hB_eq : (w 0) ^ 2 + 2 * ∑ k ∈ Finset.Icc 1 L, (w k) ^ 2 = S2_sum p L := by
    rw [hw0, one_pow]
    unfold S2_sum
    congr 1; congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [w, (Finset.mem_Icc.mp hk).2]
  have hR_eq : |w 0| + 2 * ∑ k ∈ Finset.Icc 1 L, |w k| = W_sum p L := by
    rw [hw0, abs_one]
    unfold W_sum
    congr 1; congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [abs_of_nonneg (hw_nn k hk)]
    simp [w, (Finset.mem_Icc.mp hk).2]
  have hS2_gt : 1 / (3 * p) < S2_sum p L := S2_sum_gt hp0 hp2 L hL_le hL_lt
  have hB_pos : 0 < (w 0) ^ 2 + 2 * ∑ k ∈ Finset.Icc 1 L, (w k) ^ 2 := by
    rw [hB_eq]; exact lt_trans (by positivity) hS2_gt
  have hlim := toeplitz_pade_limit G hσ P L w hsupp hB_pos
  dsimp only at hlim
  rw [hB_eq, hR_eq] at hlim
  -- Lower bound A ≥ S2_sum p L - p ≥ 0
  have hA_ge : S2_sum p L - p ≤ w 0 * (1 - p) + 2 * ∑ k ∈ Finset.Icc 1 L, w k * modOutCorr P k := by
    rw [hw0, one_mul]
    unfold S2_sum
    have hsum_le : ∑ k ∈ Finset.Icc 1 L, (1 - 2 * (k : ℝ) * p) ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 L, w k * modOutCorr P k := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkL : k ≤ L := (Finset.mem_Icc.mp hk).2
      have hwk : w k = 1 - 2 * (k : ℝ) * p := by simp [w, hkL]
      have hwk_nn : 0 ≤ w k := hw_nn k hk
      have hb : w k ≤ modOutCorr P k := by
        rw [hwk]; exact modOutCorr_ge_one_sub_two_kp P hk1
      rw [sq, ← hwk]
      exact mul_le_mul_of_nonneg_left hb hwk_nn
    linarith
  have hS2_sub_nn : 0 ≤ S2_sum p L - p := by
    have : p < 1 / (3 * p) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  have hA_sq : (S2_sum p L - p) ^ 2 ≤
      (w 0 * (1 - p) + 2 * ∑ k ∈ Finset.Icc 1 L, w k * modOutCorr P k) ^ 2 :=
    pow_le_pow_left₀ hS2_sub_nn hA_ge 2
  -- Upper bound denominator via W_sum_sq_mul_one_sub_lt
  have hW_lt := W_sum_sq_mul_one_sub_lt hp0 hp2 L hL_le hL_lt
  have hden_le : S2_sum p L + (8 / 3 : ℝ) * s ^ 2 * (1 - p) * (W_sum p L) ^ 2 ≤
      S2_sum p L + 2 * s ^ 2 / (3 * p ^ 2) := by
    have h1 : (8 / 3 : ℝ) * s ^ 2 * ((W_sum p L) ^ 2 * (1 - p)) ≤
        (8 / 3 : ℝ) * s ^ 2 * (1 / (4 * p ^ 2)) :=
      mul_le_mul_of_nonneg_left (le_of_lt hW_lt) (by positivity)
    have h2 : (8 / 3 : ℝ) * s ^ 2 * (1 / (4 * p ^ 2)) = 2 * s ^ 2 / (3 * p ^ 2) := by
      field_simp [ne_of_gt hp0]; ring
    linarith
  have hden_pos : 0 < S2_sum p L + (8 / 3 : ℝ) * s ^ 2 * (1 - p) * (W_sum p L) ^ 2 := by
    have : 0 ≤ (8 / 3 : ℝ) * s ^ 2 * (1 - p) * (W_sum p L) ^ 2 := by
      have : 0 ≤ 1 - p := by linarith
      positivity
    linarith [lt_trans (show (0 : ℝ) < 1 / (3 * p) by positivity) hS2_gt]
  have hfrac : 4 * s ^ 4 * (S2_sum p L - p) ^ 2 / (S2_sum p L + 2 * s ^ 2 / (3 * p ^ 2)) ≤
      4 * s ^ 4 * (w 0 * (1 - p) + 2 * ∑ k ∈ Finset.Icc 1 L, w k * modOutCorr P k) ^ 2 /
        (S2_sum p L + (8 / 3 : ℝ) * s ^ 2 * (1 - p) * (W_sum p L) ^ 2) := by
    calc 4 * s ^ 4 * (S2_sum p L - p) ^ 2 / (S2_sum p L + 2 * s ^ 2 / (3 * p ^ 2))
        ≤ 4 * s ^ 4 * (S2_sum p L - p) ^ 2 /
            (S2_sum p L + (8 / 3 : ℝ) * s ^ 2 * (1 - p) * (W_sum p L) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      _ ≤ 4 * s ^ 4 * (w 0 * (1 - p) + 2 * ∑ k ∈ Finset.Icc 1 L, w k * modOutCorr P k) ^ 2 /
            (S2_sum p L + (8 / 3 : ℝ) * s ^ 2 * (1 - p) * (W_sum p L) ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA_sq (by positivity)) (le_of_lt hden_pos)
  linarith

end InfoTheory.PaperProofs.BinaryIsiCapacityBounds
