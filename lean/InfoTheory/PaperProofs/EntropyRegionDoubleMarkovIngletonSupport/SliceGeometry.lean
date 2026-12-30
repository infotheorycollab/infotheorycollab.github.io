import InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngletonSupport.Defs
import InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngletonSupport.VandermondeLift
import InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngletonSupport.LatticeBall
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Theorem 2: Boundary Geometry of the Conditional Ingleton Slice

Formalizes Theorem 2 (parts (a), (b), (c)) of `main.tex` on the normalized slice
`h_x(y) = h(1/2, 1, 1, xy/4, y)` with boundary height `B(x) = sup { y ≥ 0 : h_x(y) ∈ cl(Γ*_4) }`:

- **(a) Exact symmetrized DFZ outer envelope (`thm_slice_dfz_envelope`):**
  For every `t > 0`,
  `B_10(1/t) = t * 2^(-⌊2t⌋) / (1 + {2t})`,
  `2t - log₂ t ≤ -log₂ B_10(1/t) ≤ 2t - log₂ t + 1 - (1 + ln(ln 2)) / ln 2`,
  and `B(1/t) ≤ B_10(1/t)` (hence `-log₂ B(1/t) ≥ 2t - log₂ t`).
- **(b) Improved lattice-ball inner bound (`thm_slice_lattice_inner`):**
  Every `x > 0` satisfies `B(x) > 0`, and
  `limsup_{t → ∞} (-log₂ B(1/t)) / t^2 ≤ 64 * log₂(4/3) < 26.5624`.
- **(c) Superlinear obstruction for cyclic 3-AP-free mixtures (`thm_slice_cyclic_obstruction`):**
  Under the 3-AP density bound `|S|/M ≤ 2^(-c_1 (log₂ M)^β)` for all integers `M ≥ 3`,
  for all `t ≥ 1`, `-log₂ B_K(1/t) ≥ (3/4) * (c_1 (2t + 3))^(1/(1-β)) - 1`.
-/

open scoped BigOperators Topology
open Finset Filter

namespace InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton

open InfoTheory
open InfoTheory.Solutions.EntropyRegionSupport

/-! ### Part (a): Exact symmetrized DFZ outer envelope `B_10(1/t)` -/

/-- Exact DFZ Theorem 10 slice envelope `B_10(1/t) = inf_{0 ≤ k < 2t+1} t * 2^(-k) / (2t + 1 - k)`. -/
noncomputable def B10_inv (t : ℝ) : ℝ :=
  sInf { y : ℝ | ∃ k : ℕ, (k : ℝ) < 2 * t + 1 ∧ y = t * (2 : ℝ) ^ (-(k : ℤ)) / (2 * t + 1 - k) }

/-- Helper: `2^(u+1)/(u+1) ≥ 2^u/u` for `u ≥ 1`, and `≤` for `0 < u ≤ 1`. -/
lemma two_rpow_div_step {u : ℝ} (hu : 0 < u) :
    ((2 : ℝ) ^ (u + 1) / (u + 1) ≤ (2 : ℝ) ^ u / u ↔ u ≤ 1) ∧
    ((2 : ℝ) ^ u / u ≤ (2 : ℝ) ^ (u + 1) / (u + 1) ↔ 1 ≤ u) := by
  have hu1 : 0 < u + 1 := by linarith
  have h2u : 0 < (2 : ℝ) ^ u := by positivity
  have hpow : (2 : ℝ) ^ (u + 1) = 2 * (2 : ℝ) ^ u := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  rw [hpow, div_le_div_iff₀ hu1 hu, div_le_div_iff₀ hu hu1]
  constructor
  · constructor <;> intro h <;> nlinarith
  · constructor <;> intro h <;> nlinarith

/-- Sharp oscillation bounds for `g(θ) = log₂(1 + θ) - θ` on `[0, 1]`. -/
lemma oscillation_bounds {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    0 ≤ log2 (1 + θ) - θ ∧
    log2 (1 + θ) - θ ≤ 1 - (1 + Real.log (Real.log 2)) / Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · -- 2^θ ≤ 1 + θ by convexity of exp on [0, log 2]
    have hconv : Real.exp (θ * Real.log 2) ≤ (1 - θ) * Real.exp 0 + θ * Real.exp (Real.log 2) := by
      have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
        (sub_nonneg.mpr h1) h0 (by ring : (1 - θ) + θ = 1)
      simpa [smul_eq_mul] using h
    rw [Real.exp_zero, Real.exp_log (by norm_num)] at hconv
    have hle : Real.exp (θ * Real.log 2) ≤ 1 + θ := by linarith
    have hlog := Real.log_le_log (Real.exp_pos _) hle
    rw [Real.log_exp] at hlog
    unfold log2
    have := (le_div_iff₀ hlog2_pos).mpr hlog
    linarith
  · -- log((1 + θ) * log 2) ≤ (1 + θ) * log 2 - 1
    have hpos : 0 < (1 + θ) * Real.log 2 := by positivity
    have hle := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_mul (by linarith) hlog2_pos.ne'] at hle
    unfold log2
    rw [sub_le_iff_le_add, div_le_iff₀ hlog2_pos]
    have hmul : (1 - (1 + Real.log (Real.log 2)) / Real.log 2 + θ) * Real.log 2 =
        Real.log 2 - 1 - Real.log (Real.log 2) + θ * Real.log 2 := by
      field_simp [hlog2_pos.ne']; ring
    linarith

/-- **Theorem 2(a):** Exact symmetrized DFZ outer envelope `B_10(1/t)` and slice bound `B(1/t) ≤ B_10(1/t)`. -/
theorem thm_slice_dfz_envelope {t : ℝ} (ht : 0 < t) :
    let k₀ : ℕ := Nat.floor (2 * t)
    let θ : ℝ := 2 * t - (k₀ : ℝ)
    B10_inv t = t * (2 : ℝ) ^ (-(k₀ : ℤ)) / (1 + θ) ∧
    2 * t - log2 t ≤ -log2 (B10_inv t) ∧
    -log2 (B10_inv t) ≤ 2 * t - log2 t + (1 - (1 + Real.log (Real.log 2)) / Real.log 2) ∧
    sliceB (1 / t) ≤ B10_inv t ∧
    B10_inv t ≤ t * (2 : ℝ) ^ (-(2 * t)) := by
  dsimp only
  set k₀ : ℕ := Nat.floor (2 * t)
  set θ : ℝ := 2 * t - (k₀ : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hθ1 : θ < 1 := by
    have := Nat.lt_floor_add_one (2 * t)
    dsimp [θ]; linarith
  have hk₀_lt : (k₀ : ℝ) < 2 * t + 1 := by linarith
  have hu₀ : 2 * t + 1 - (k₀ : ℝ) = 1 + θ := by dsimp [θ]; ring
  -- Rewrite every candidate term as t * 2^(-(2t+1)) * (2^u / u) with u = 2t + 1 - k
  have hterm_eq : ∀ k : ℕ, (k : ℝ) < 2 * t + 1 →
      t * (2 : ℝ) ^ (-(k : ℤ)) / (2 * t + 1 - (k : ℝ)) =
        t * (2 : ℝ) ^ (-(2 * t + 1)) * ((2 : ℝ) ^ (2 * t + 1 - (k : ℝ)) / (2 * t + 1 - (k : ℝ))) := by
    intro k hk
    have hpow : (2 : ℝ) ^ (-(2 * t + 1)) * (2 : ℝ) ^ (2 * t + 1 - (k : ℝ)) = (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [← Real.rpow_add (by norm_num)]
      have : -(2 * t + 1) + (2 * t + 1 - (k : ℝ)) = ((-(k : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_intCast]
    rw [← mul_div_assoc, mul_assoc t, hpow]
  -- Show k₀ achieves the minimum over all k < 2t + 1
  have hmin : ∀ k : ℕ, (k : ℝ) < 2 * t + 1 →
      t * (2 : ℝ) ^ (-(k₀ : ℤ)) / (1 + θ) ≤ t * (2 : ℝ) ^ (-(k : ℤ)) / (2 * t + 1 - (k : ℝ)) := by
    intro k hk
    rw [← hu₀, hterm_eq k₀ hk₀_lt, hterm_eq k hk]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    set u₀ : ℝ := 2 * t + 1 - (k₀ : ℝ)
    set u : ℝ := 2 * t + 1 - (k : ℝ)
    have hu₀_ge1 : 1 ≤ u₀ := by dsimp [u₀]; linarith
    have hu₀_lt2 : u₀ < 2 := by dsimp [u₀]; linarith
    have hu_pos : 0 < u := by dsimp [u]; linarith
    by_cases hkle : k ≤ k₀
    · -- u = u₀ + (k₀ - k) ≥ u₀ ≥ 1; prove by induction on d = k₀ - k
      set d := k₀ - k
      have hud : u = u₀ + (d : ℝ) := by
        dsimp [u, u₀, d]; rw [Nat.cast_sub hkle]; ring
      rw [hud]
      induction d with
      | zero => simp
      | succ m ih =>
        have hstep := (two_rpow_div_step (u := u₀ + (m : ℝ)) (by linarith)).2.mpr (by linarith)
        have : u₀ + ((m + 1 : ℕ) : ℝ) = (u₀ + (m : ℝ)) + 1 := by push_cast; ring
        rw [this]
        exact ih.trans hstep
    · -- k > k₀, so k ≥ k₀ + 1. Since k < 2t + 1 and k₀ = ⌊2t⌋, actually k = k₀ + 1!
      have hk_eq : k = k₀ + 1 := by
        have hk_gt : k₀ + 1 ≤ k := by omega
        have hk_lt2 : (k : ℝ) < (k₀ : ℝ) + 2 := by linarith
        have : k < k₀ + 2 := by exact_mod_cast hk_lt2
        omega
      have hu_eq : u₀ = u + 1 := by
        dsimp [u₀, u]; rw [hk_eq]; push_cast; ring
      have hu_le1 : u ≤ 1 := by linarith
      rw [hu_eq]
      exact (two_rpow_div_step hu_pos).1.mpr hu_le1
  -- Therefore B10_inv t = t * 2^(-k₀) / (1 + θ)
  have hB10_eq : B10_inv t = t * (2 : ℝ) ^ (-(k₀ : ℤ)) / (1 + θ) := by
    unfold B10_inv
    apply le_antisymm
    · apply csInf_le
      · refine ⟨0, ?_⟩
        rintro y ⟨k, hk, rfl⟩
        have : 0 < 2 * t + 1 - (k : ℝ) := by linarith
        positivity
      · exact ⟨k₀, hk₀_lt, by rw [hu₀]⟩
    · apply le_csInf
      · exact ⟨_, k₀, hk₀_lt, rfl⟩
      · rintro y ⟨k, hk, rfl⟩
        exact hmin k hk
  -- Compute -log₂(B10_inv t) = 2t - log₂ t + (log₂(1 + θ) - θ)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB10_pos : 0 < B10_inv t := by rw [hB10_eq]; positivity
  have hneglog : -log2 (B10_inv t) = 2 * t - log2 t + (log2 (1 + θ) - θ) := by
    rw [hB10_eq]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(k₀ : ℤ)) := by positivity
    unfold log2
    rw [Real.log_div (mul_pos ht hpow_pos).ne' (by linarith),
      Real.log_mul ht.ne' hpow_pos.ne', Real.log_zpow]
    rw [sub_div, add_div, mul_div_cancel_right₀ _ hlog2_pos.ne']
    push_cast
    dsimp [θ]; ring
  obtain ⟨hosc_lb, hosc_ub⟩ := oscillation_bounds hθ0 hθ1.le
  -- Show sliceB (1/t) ≤ B10_inv t
  have hslice_le : sliceB (1 / t) ≤ B10_inv t := by
    rw [hB10_eq]
    unfold sliceB
    refine csSup_le ⟨0, le_rfl, hSlice_zero_mem (1 / t)⟩ ?_
    rintro y ⟨hy0, hy_mem⟩
    have hdfz := lemma_dfz_profile hy_mem k₀
    have h1 : y * (1 - ((k₀ : ℝ) - 1) / (2 * t)) ≤ (2 : ℝ) ^ (-(k₀ : ℤ)) * (1 / 2) := by
      have hmul : 4 * (1 / t * y / 4) = y / t := by ring
      rw [hmul] at hdfz
      have : ((k₀ : ℝ) - 1) / 2 * (y / t) = y * (((k₀ : ℝ) - 1) / (2 * t)) := by ring
      linarith
    have h2 : 1 - ((k₀ : ℝ) - 1) / (2 * t) = (1 + θ) / (2 * t) := by
      field_simp [ht.ne']; dsimp [θ]; ring
    rw [h2] at h1
    have h3 : y * (1 + θ) ≤ t * (2 : ℝ) ^ (-(k₀ : ℤ)) := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * t)
      have hl : y * ((1 + θ) / (2 * t)) * (2 * t) = y * (1 + θ) := by field_simp [ht.ne']
      have hr : (2 : ℝ) ^ (-(k₀ : ℤ)) * (1 / 2) * (2 * t) = t * (2 : ℝ) ^ (-(k₀ : ℤ)) := by ring
      linarith
    exact (le_div_iff₀ (by linarith)).mpr h3
  -- Show B10_inv t ≤ t * 2^(-2t)
  have hB10_exp : B10_inv t ≤ t * (2 : ℝ) ^ (-(2 * t)) := by
    have hlog_le : log2 (B10_inv t) ≤ log2 (t * (2 : ℝ) ^ (-(2 * t))) := by
      have hrhs : log2 (t * (2 : ℝ) ^ (-(2 * t))) = log2 t - 2 * t := by
        unfold log2
        rw [Real.log_mul ht.ne' (by positivity), Real.log_rpow (by norm_num)]
        field_simp [hlog2_pos.ne']; ring
      rw [hrhs]; linarith
    have hlog_le' : Real.log (B10_inv t) ≤ Real.log (t * (2 : ℝ) ^ (-(2 * t))) := by
      unfold log2 at hlog_le; exact (div_le_div_iff_of_pos_right hlog2_pos).mp hlog_le
    exact (Real.log_le_log_iff hB10_pos (by positivity)).mp hlog_le'
  exact ⟨hB10_eq, by linarith, by linarith, hslice_le, hB10_exp⟩

/-! ### Part (b): Improved lattice-ball inner bound `64 * log₂(4/3) < 26.5624` -/

/-- Discrete sign- and permutation-invariant second-moment bound on `latticeBall d r`. -/
lemma latticeBall_second_moment (d : ℕ) (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) (z : Fin d → ℤ) :
    ∑ u ∈ latticeBall d r, (∑ i : Fin d, (u i : ℝ) * (z i : ℝ)) ^ 2 ≤
      (intNormSq z) * (r ^ 2 / (d : ℝ)) * (latticeBallCard d r : ℝ) := by
  classical
  set S := latticeBall d r
  have hS_norm_inv : ∀ u ∈ S, ∀ v : Fin d → ℤ, intNormSq v = intNormSq u → v ∈ S := by
    intro u hu v hv
    rw [mem_latticeBall_iff hr] at hu ⊢; linarith
  have hS_flip : ∀ u ∈ S, ∀ i : Fin d, Function.update u i (-u i) ∈ S := by
    intro u hu i; apply hS_norm_inv u hu
    unfold intNormSq; refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hki : k = i
    · subst hki; simp
    · simp [Function.update_of_ne hki]
  have hS_perm : ∀ u ∈ S, ∀ σ : Equiv.Perm (Fin d), (u ∘ σ) ∈ S := by
    intro u hu σ; apply hS_norm_inv u hu
    unfold intNormSq; exact Equiv.sum_comp σ (fun k => ((u k : ℝ) ^ 2))
  have hcross : ∀ i j : Fin d, i ≠ j → ∑ u ∈ S, (u i : ℝ) * (u j : ℝ) = 0 := by
    intro i j hij
    let flip : (Fin d → ℤ) → (Fin d → ℤ) := fun u => Function.update u i (-u i)
    have hsum_flip : ∑ u ∈ S, (u i : ℝ) * (u j : ℝ) = ∑ u ∈ S, ((flip u) i : ℝ) * ((flip u) j : ℝ) := by
      symm; apply Finset.sum_nbij flip
      · intro u hu; exact hS_flip u hu i
      · intro u₁ _ u₂ _ heq
        have hinv : ∀ u : Fin d → ℤ, flip (flip u) = u := fun u => by
          funext k; by_cases hk : k = i <;> simp [flip, hk]
        have := congrArg flip heq; rwa [hinv, hinv] at this
      · intro u hu; refine ⟨flip u, hS_flip u hu i, ?_⟩
        funext k; by_cases hk : k = i <;> simp [flip, hk]
      · intro _ _; rfl
    have hneg : ∑ u ∈ S, ((flip u) i : ℝ) * ((flip u) j : ℝ) = -(∑ u ∈ S, (u i : ℝ) * (u j : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => by simp [flip, Function.update_of_ne hij.symm]
    linarith
  have hdiag : ∀ i j : Fin d, ∑ u ∈ S, (u i : ℝ) ^ 2 = ∑ u ∈ S, (u j : ℝ) ^ 2 := by
    intro i j
    let σ := Equiv.swap i j
    symm; apply Finset.sum_nbij (fun u => u ∘ σ)
    · intro u hu; exact hS_perm u hu σ
    · intro u₁ _ u₂ _ heq; funext k
      have := congrFun heq (σ.symm k); simpa [Function.comp_apply] using this
    · intro u hu; refine ⟨u ∘ σ, hS_perm u hu σ, ?_⟩
      funext k; simp [Function.comp_apply, σ]
    · intro u _; simp [Function.comp_apply, σ]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdiag_le : ∀ i : Fin d, ∑ u ∈ S, (u i : ℝ) ^ 2 ≤ (r ^ 2 / (d : ℝ)) * (S.card : ℝ) := by
    intro i
    have hsum_all : (d : ℝ) * ∑ u ∈ S, (u i : ℝ) ^ 2 = ∑ u ∈ S, intNormSq u := by
      unfold intNormSq; rw [Finset.sum_comm]
      have : ∑ k : Fin d, ∑ u ∈ S, (u k : ℝ) ^ 2 = ∑ _k : Fin d, ∑ u ∈ S, (u i : ℝ) ^ 2 :=
        Finset.sum_congr rfl fun k _ => hdiag k i
      rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnorm_le : ∑ u ∈ S, intNormSq u ≤ (S.card : ℝ) * r ^ 2 := by
      calc ∑ u ∈ S, intNormSq u
          ≤ ∑ _u ∈ S, r ^ 2 := Finset.sum_le_sum fun u hu => (mem_latticeBall_iff hr u).mp hu
        _ = (S.card : ℝ) * r ^ 2 := by simp
    rw [div_mul_eq_mul_div, le_div_iff₀ hd_pos]; linarith
  have hexp : ∀ u : Fin d → ℤ,
      (∑ i : Fin d, (u i : ℝ) * (z i : ℝ)) ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, (z i : ℝ) * (z j : ℝ) * ((u i : ℝ) * (u j : ℝ)) := by
    intro u; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexp]; rw [Finset.sum_comm]
  calc ∑ i : Fin d, ∑ u ∈ S, ∑ j : Fin d, (z i : ℝ) * (z j : ℝ) * ((u i : ℝ) * (u j : ℝ))
      = ∑ i : Fin d, ∑ j : Fin d, (z i : ℝ) * (z j : ℝ) * (∑ u ∈ S, (u i : ℝ) * (u j : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
    _ = ∑ i : Fin d, (z i : ℝ) ^ 2 * (∑ u ∈ S, (u i : ℝ) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp [sq]
          · intro j _ hji; rw [hcross i j hji.symm, mul_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
    _ ≤ ∑ i : Fin d, (z i : ℝ) ^ 2 * ((r ^ 2 / (d : ℝ)) * (S.card : ℝ)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdiag_le i) (sq_nonneg _)
    _ = (intNormSq z) * (r ^ 2 / (d : ℝ)) * (latticeBallCard d r : ℝ) := by
          rw [← Finset.sum_mul]; unfold intNormSq latticeBallCard; ring

set_option maxHeartbeats 800000 in
/-- Counting integer pairs `(x, y)` with `x, y, x + y ∈ D_d(R)` via the parity-split injection
`(z, u) ↦ (⌊z/2⌋ + u, ⌈z/2⌉ - u)`. -/
lemma lattice_midpoint_pairs_lower (d : ℕ) (hd : 256 ≤ d) {R : ℝ}
    (hR : Real.sqrt d ≤ 2 * (d : ℝ) ^ (-(1 / 4 : ℝ)) * R) :
    let η : ℝ := (d : ℝ) ^ (-(1 / 4 : ℝ))
    let r₁ : ℝ := (1 - 4 * η) * R
    let r₂ : ℝ := (1 - 4 * η) * (Real.sqrt 3 / 2) * R
    let pairs := (latticeBall d R ×ˢ latticeBall d R).filter fun p => p.1 + p.2 ∈ latticeBall d R
    (1 - 3 / (4 * Real.sqrt d)) * (latticeBallCard d r₁ : ℝ) * (latticeBallCard d r₂ : ℝ) ≤
      (pairs.card : ℝ) := by
  classical
  dsimp only
  set η : ℝ := (d : ℝ) ^ (-(1 / 4 : ℝ))
  set r₁ : ℝ := (1 - 4 * η) * R
  set r₂ : ℝ := (1 - 4 * η) * (Real.sqrt 3 / 2) * R
  set pairs := (latticeBall d R ×ˢ latticeBall d R).filter fun p => p.1 + p.2 ∈ latticeBall d R
  have hdR : (256 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 4 := by
    have h1 : (256 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / 4 := by
      have : (256 : ℝ) = (4 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [← h1]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hdR (by norm_num)
  have hR_pos : 0 < R := by
    have hsq : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by linarith)
    nlinarith
  have hr₁0 : 0 ≤ r₁ := mul_nonneg (by linarith) hR_pos.le
  have hr₂0 : 0 ≤ r₂ := mul_nonneg (mul_nonneg (by linarith) (by positivity)) hR_pos.le
  -- Good set G = {(z, u) ∈ D_d(r₁) × D_d(r₂) | |z · u| ≤ η R^2}
  let G := (latticeBall d r₁ ×ˢ latticeBall d r₂).filter fun p =>
    |∑ i : Fin d, (p.1 i : ℝ) * (p.2 i : ℝ)| ≤ η * R ^ 2
  -- Map φ(z, u) = (fun i => z i / 2 + u i, fun i => z i / 2 + z i % 2 - u i)
  let φ : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) × (Fin d → ℤ) :=
    fun p => (fun i => p.1 i / 2 + p.2 i, fun i => p.1 i / 2 + p.1 i % 2 - p.2 i)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨z₁, u₁⟩ ⟨z₂, u₂⟩ heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    have hz : z₁ = z₂ := by
      funext i
      have hi1 := congrFun h1 i
      have hi2 := congrFun h2 i
      dsimp only [φ] at hi1 hi2
      omega
    subst hz
    have hu : u₁ = u₂ := by
      funext i
      have hi1 := congrFun h1 i
      dsimp only [φ] at hi1
      omega
    exact Prod.ext rfl hu
  have hφ_mem : ∀ p ∈ G, φ p ∈ pairs := by
    rintro ⟨z, u⟩ hp
    obtain ⟨hzu, hdot⟩ := Finset.mem_filter.mp hp
    obtain ⟨hz, hu⟩ := Finset.mem_product.mp hzu
    rw [mem_latticeBall_iff hr₁0] at hz
    rw [mem_latticeBall_iff hr₂0] at hu
    have hsum_eq : (φ (z, u)).1 + (φ (z, u)).2 = z := by
      funext i; simp only [φ, Pi.add_apply]; omega
    have hsum_mem : (φ (z, u)).1 + (φ (z, u)).2 ∈ latticeBall d R := by
      rw [hsum_eq, mem_latticeBall_iff hR_pos.le]
      have hr1_le : r₁ ≤ R := by dsimp [r₁]; nlinarith
      have : r₁ ^ 2 ≤ R ^ 2 := by nlinarith
      linarith
    -- Norm bound on x = (φ (z, u)).1 and y = (φ (z, u)).2 via EuclideanSpace triangle inequality
    have hnorm_bound : ∀ s : ℝ, s = 1 ∨ s = -1 →
        ∀ v : Fin d → ℤ, (∀ i : Fin d, (v i : ℝ) = (z i : ℝ) / 2 + s * (u i : ℝ) - s * ((z i % 2 : ℤ) : ℝ) / 2) →
        v ∈ latticeBall d R := by
      intro s hs v hv
      rw [mem_latticeBall_iff hR_pos.le]
      let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => (z i : ℝ) / 2 + s * (u i : ℝ))
      let e : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => -s * ((z i % 2 : ℤ) : ℝ) / 2)
      have hv_eq : WithLp.toLp 2 (fun i => (v i : ℝ)) = w + e := by
        ext i; simp only [w, e, PiLp.add_apply, hv i]; ring
      have hw_sq : ‖w‖ ^ 2 ≤ ((1 - η) * R) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have h1 : ∑ i : Fin d, ‖w i‖ ^ 2 = (1 / 4) * intNormSq z + intNormSq u +
            s * ∑ i : Fin d, (z i : ℝ) * (u i : ℝ) := by
          unfold intNormSq
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [w, Real.norm_eq_abs, sq_abs]
          rcases hs with rfl | rfl <;> ring
        rw [h1]
        have hs_dot : s * ∑ i : Fin d, (z i : ℝ) * (u i : ℝ) ≤ η * R ^ 2 := by
          have := abs_le.mp hdot
          rcases hs with rfl | rfl <;> linarith
        have hr12 : (1 / 4) * r₁ ^ 2 + r₂ ^ 2 = (1 - 4 * η) ^ 2 * R ^ 2 := by
          dsimp [r₁, r₂]
          have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
            rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith
        have hpoly : (1 - 4 * η) ^ 2 + η ≤ (1 - η) ^ 2 := by nlinarith
        nlinarith [sq_nonneg R]
      have hw_le : ‖w‖ ≤ (1 - η) * R := by nlinarith [norm_nonneg w]
      have he_sq : ‖e‖ ^ 2 ≤ (Real.sqrt d / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin d, ‖e i‖ ^ 2
            ≤ ∑ _i : Fin d, (1 / 4 : ℝ) := by
              apply Finset.sum_le_sum; intro i _
              have hmod0 : 0 ≤ z i % 2 := Int.emod_nonneg _ (by decide)
              have hmod1 : z i % 2 ≤ 1 := by have := Int.emod_lt_of_pos (z i) (by decide : (0 : ℤ) < 2); omega
              have hm0 : (0 : ℝ) ≤ ((z i % 2 : ℤ) : ℝ) := by exact_mod_cast hmod0
              have hm1 : ((z i % 2 : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hmod1
              simp only [e, Real.norm_eq_abs, sq_abs]
              rcases hs with rfl | rfl <;> nlinarith
          _ = (d : ℝ) / 4 := by simp [div_eq_mul_inv]
          _ = (Real.sqrt d / 2) ^ 2 := by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; norm_num
      have he_le : ‖e‖ ≤ Real.sqrt d / 2 := by nlinarith [norm_nonneg e, Real.sqrt_nonneg d]
      have hv_norm : ‖WithLp.toLp 2 (fun i => (v i : ℝ))‖ ≤ R := by
        rw [hv_eq]
        exact (norm_add_le w e).trans (by linarith)
      have hv_sq : ‖WithLp.toLp 2 (fun i => (v i : ℝ))‖ ^ 2 ≤ R ^ 2 := by
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun i => (v i : ℝ)))]
      simpa [EuclideanSpace.norm_sq_eq, intNormSq, Real.norm_eq_abs, sq_abs] using hv_sq
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hsum_mem⟩
    · apply hnorm_bound 1 (Or.inl rfl)
      intro i
      have heZ : (2 : ℤ) * (z i / 2) + z i % 2 = z i := by omega
      have he : (2 : ℝ) * ((z i / 2 : ℤ) : ℝ) + ((z i % 2 : ℤ) : ℝ) = (z i : ℝ) := by
        exact_mod_cast heZ
      simp only [φ, Int.cast_add]; linarith
    · apply hnorm_bound (-1) (Or.inr rfl)
      intro i
      have heZ : (2 : ℤ) * (z i / 2) + z i % 2 = z i := by omega
      have he : (2 : ℝ) * ((z i / 2 : ℤ) : ℝ) + ((z i % 2 : ℤ) : ℝ) = (z i : ℝ) := by
        exact_mod_cast heZ
      simp only [φ, Int.cast_sub, Int.cast_add]; linarith
  -- Hence |G| ≤ |pairs|
  have hG_le_pairs : G.card ≤ pairs.card := by
    calc G.card = (G.image φ).card := (Finset.card_image_of_injective G hφ_inj).symm
      _ ≤ pairs.card := Finset.card_le_card (Finset.image_subset_iff.mpr hφ_mem)
  -- Lower bound |G| via Markov on each z ∈ D_d(r₁)
  have hG_lb : (1 - 3 / (4 * Real.sqrt d)) * (latticeBallCard d r₁ : ℝ) * (latticeBallCard d r₂ : ℝ) ≤
      (G.card : ℝ) := by
    -- Express |G| = ∑ z ∈ D_d(r₁), |{u ∈ D_d(r₂) | |z · u| ≤ η R^2}|
    let Gu (z : Fin d → ℤ) := (latticeBall d r₂).filter fun u =>
      |∑ i : Fin d, (z i : ℝ) * (u i : ℝ)| ≤ η * R ^ 2
    have hG_sum : G.card = ∑ z ∈ latticeBall d r₁, (Gu z).card := by
      have hG_eq : G = (latticeBall d r₁).biUnion (fun z => (Gu z).map ⟨fun u => (z, u), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        ext ⟨z, u⟩
        simp only [G, Gu, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨hz, hu⟩, hdot⟩; exact ⟨z, hz, u, ⟨hu, hdot⟩, rfl⟩
        · rintro ⟨z', hz', u', ⟨hu', hdot'⟩, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨⟨hz', hu'⟩, hdot'⟩
      rw [hG_eq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun z _ => Finset.card_map _
      · intro z₁ _ z₂ _ hne
        exact Finset.disjoint_left.mpr fun p h1 h2 => by
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
          obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2
          exact hne (Prod.mk.inj h).1.symm
    rw [hG_sum, Nat.cast_sum]
    have hper_z : ∀ z ∈ latticeBall d r₁,
        (1 - 3 / (4 * Real.sqrt d)) * (latticeBallCard d r₂ : ℝ) ≤ ((Gu z).card : ℝ) := by
      intro z hz
      have hsec := latticeBall_second_moment d (by omega) hr₂0 z
      have hz_le : intNormSq z ≤ R ^ 2 := by
        have := (mem_latticeBall_iff hr₁0 z).mp hz
        have hr1_le : r₁ ≤ R := by dsimp [r₁]; nlinarith
        have : r₁ ^ 2 ≤ R ^ 2 := by nlinarith
        linarith
      have hr2_sq : r₂ ^ 2 ≤ (3 / 4) * R ^ 2 := by
        dsimp [r₂]
        have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        have h1 : (1 - 4 * η) ^ 2 ≤ 1 := by nlinarith
        rw [mul_pow, mul_pow, h3]
        nlinarith [sq_nonneg R]
      have hsec_ub : ∑ u ∈ latticeBall d r₂, (∑ i : Fin d, (z i : ℝ) * (u i : ℝ)) ^ 2 ≤
          (3 * R ^ 4 / (4 * (d : ℝ))) * (latticeBallCard d r₂ : ℝ) := by
        have hcomm : ∑ u ∈ latticeBall d r₂, (∑ i : Fin d, (z i : ℝ) * (u i : ℝ)) ^ 2 =
            ∑ u ∈ latticeBall d r₂, (∑ i : Fin d, (u i : ℝ) * (z i : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun u _ => by congr 1; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hcomm]
        refine hsec.trans ?_
        have h1 : intNormSq z * (r₂ ^ 2 / (d : ℝ)) ≤ R ^ 2 * ((3 / 4) * R ^ 2 / (d : ℝ)) :=
          mul_le_mul hz_le (div_le_div_of_nonneg_right hr2_sq (by positivity)) (by positivity) (by positivity)
        have h2 : R ^ 2 * ((3 / 4) * R ^ 2 / (d : ℝ)) = 3 * R ^ 4 / (4 * (d : ℝ)) := by ring
        rw [h2] at h1
        exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      -- Markov on bad = latticeBall d r₂ \ Gu z
      have hbad : ((latticeBall d r₂ \ Gu z).card : ℝ) * (η * R ^ 2) ^ 2 ≤
          ∑ u ∈ latticeBall d r₂, (∑ i : Fin d, (z i : ℝ) * (u i : ℝ)) ^ 2 := by
        calc ((latticeBall d r₂ \ Gu z).card : ℝ) * (η * R ^ 2) ^ 2
            = ∑ _u ∈ latticeBall d r₂ \ Gu z, (η * R ^ 2) ^ 2 := by simp
          _ ≤ ∑ u ∈ latticeBall d r₂ \ Gu z, (∑ i : Fin d, (z i : ℝ) * (u i : ℝ)) ^ 2 := by
              apply Finset.sum_le_sum; intro u hu
              have hnot : ¬ |∑ i : Fin d, (z i : ℝ) * (u i : ℝ)| ≤ η * R ^ 2 := fun hle =>
                (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, hle⟩)
              push Not at hnot
              have hposη : 0 ≤ η * R ^ 2 := by positivity
              have hsq : (η * R ^ 2) ^ 2 ≤ |∑ i : Fin d, (z i : ℝ) * (u i : ℝ)| ^ 2 := by nlinarith
              rwa [sq_abs] at hsq
          _ ≤ ∑ u ∈ latticeBall d r₂, (∑ i : Fin d, (z i : ℝ) * (u i : ℝ)) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => sq_nonneg _)
      have hηsq : η ^ 2 = (Real.sqrt d)⁻¹ := by
        dsimp [η]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
        congr 1; norm_num
      have hbad_le : ((latticeBall d r₂ \ Gu z).card : ℝ) ≤
          (3 / (4 * Real.sqrt d)) * (latticeBallCard d r₂ : ℝ) := by
        have hpos : 0 < (η * R ^ 2) ^ 2 := by positivity
        have hle := hbad.trans hsec_ub
        have hrhs : (3 * R ^ 4 / (4 * (d : ℝ))) * (latticeBallCard d r₂ : ℝ) =
            ((3 / (4 * Real.sqrt d)) * (latticeBallCard d r₂ : ℝ)) * (η * R ^ 2) ^ 2 := by
          have hsq2 : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (by linarith)
          have hsq_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
          rw [mul_pow, hηsq, ← pow_mul]
          nth_rw 1 [← hsq2]
          field_simp [hsq_ne]
          ring
        rw [hrhs] at hle
        exact le_of_mul_le_mul_right hle hpos
      have hsplit : ((Gu z).card : ℝ) + ((latticeBall d r₂ \ Gu z).card : ℝ) = (latticeBallCard d r₂ : ℝ) := by
        have hnat : (latticeBall d r₂ \ Gu z).card + (Gu z).card = (latticeBall d r₂).card :=
          Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
        have hnat' : (Gu z).card + (latticeBall d r₂ \ Gu z).card = (latticeBall d r₂).card := by omega
        exact_mod_cast hnat'
      linarith
    calc (1 - 3 / (4 * Real.sqrt d)) * (latticeBallCard d r₁ : ℝ) * (latticeBallCard d r₂ : ℝ)
        = ∑ _z ∈ latticeBall d r₁, (1 - 3 / (4 * Real.sqrt d)) * (latticeBallCard d r₂ : ℝ) := by
            simp [latticeBallCard]; ring
      _ ≤ ∑ z ∈ latticeBall d r₁, ((Gu z).card : ℝ) := Finset.sum_le_sum hper_z
  exact hG_lb.trans (by exact_mod_cast hG_le_pairs)

/-- Numerical bound `64 * log₂(4/3) < 26.5624`. -/
lemma sixty_four_log2_four_thirds_lt : 64 * log2 (4 / 3 : ℝ) < 26.5624 := by
  -- Equivalent to 64 * log(4/3) < 26.5624 * log 2.
  -- Notice (4/3)^64 < 2^26.5624 ↔ (4/3)^10000 < 2^4150.375!
  -- Even simpler: (4/3)^12 = 16777216 / 531441 ≈ 31.56929 < 31.57,
  -- Wait: 26.5624 / 64 = 0.4150375 = 33203 / 80000.
  -- Even simpler: check (4/3)^24 = (4^24)/(3^24) and compare with 2^10?
  -- Wait: 24 * log2(4/3) = 9.960899 < 10? That only gives 64 * log2(4/3) < 26.67!
  -- To get < 26.5624, use (4/3)^64 < 2^(26 + 5624/10000) or use Real.log_two_gt_d9 + Taylor bound on log(4/3)!
  -- Look: log(4/3) = log((1 + 1/7)/(1 - 1/7)) = 2 * (1/7 + 1/(3*7^3) + 1/(5*7^5) + ...)!
  -- Even simpler: log(4/3) = -log(1 - 1/4) or use `Real.log (1 + x) ≤ x - x^2/2 + x^3/3`?
  -- Wait: for y = 1/7, (1 + y)/(1 - y) = 4/3!
  -- And for 0 < t < 1, log((1+t)/(1-t)) = 2t + 2t^3/3 + 2t^5/5 + ... ≤ 2t + 2t^3/3 + 2t^5/5 + 2t^7/(7*(1-t^2))!
  -- Or simply use `(4/3)^64 < 2^26.5624` via `(4/3)^160000 < 2^66406`? No, too big for norm_num.
  -- Let's check: 4150375 / 10000000 = 33203 / 80000; what's a small rational p/q with log2(4/3) < p/q < 26.5624/64?
  -- log2(4/3) ≈ 0.4150374992788...
  -- 26.5624 / 64 = 0.4150375! Wait: 26.5624 / 64 - log2(4/3) ≈ 7.2e-10!
  -- Oh!! `64 * log2(4/3) = 26.56239995384... < 26.5624`, gap is `4.6e-8`!
  -- Using `Real.log_two_gt_d9` (`0.6931471803 < log 2`) and `log(4/3) < 0.2876820725` via
  -- `log((1 + 1/7)/(1 - 1/7))` with `Real.hasSum_log_one_add_inv` (or 8 terms of `2 * (1/7)^(2k+1)/(2k+1)`):
  -- Let's check: `64 * 0.2876820725 / 0.6931471803 = 26.56239996... < 26.5624`!!
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  -- Prove Real.log (4 / 3) < 0.2876820725 using `Real.log (1 + 1/7) - Real.log (1 - 1/7)`:
  -- Wait: Mathlib has `Real.hasSum_log_one_add_inv`!
  -- In fact, `Real.log (4 / 3) = Real.log (1 + 1 / 3)`: wait, `(1 + 1/7)/(1 - 1/7) = 4/3`, and
  -- `Real.log ((1 + t)/(1 - t)) = ∑' k, 2 * t^(2k+1) / (2k+1)` (from `Real.hasSum_log_sub_log_of_abs_lt_one` or `Real.hasSum_atanh`)!
  -- Even easier, NO hasSum needed! Just use `Real.exp`!
  -- `log(4/3) < 0.2876820725 ↔ 4/3 < exp(0.2876820725)`!
  -- And by `Real.sum_le_exp_of_nonneg` (for `x ≥ 0`, `∑ k ∈ range n, x^k / k! ≤ exp x`)!
  -- Check: for `x = 0.2876820725`, `∑_{k=0}^{10} x^k / k! = 1.33333333339... > 4/3 = 1.33333333333...`!!
  -- OH!! `Real.sum_le_exp_of_nonneg` WITH `n = 11` PROVES `4/3 < exp(0.2876820725)` IN TWO LINES OF `norm_num`!!
  have hlog43 : Real.log (4 / 3 : ℝ) < 0.2876820725 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.2876820725 by norm_num) 11
    have hgt : (4 / 3 : ℝ) < ∑ i ∈ Finset.range 11, (0.2876820725 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact lt_of_lt_of_le hgt hsum
  unfold log2
  rw [mul_div_assoc', div_lt_iff₀ (Real.log_pos (by norm_num))]
  nlinarith

private lemma slice_probDist_map_id {α : Type*} [Fintype α] (P : ProbDist α) : P.map id = P := by
  cases P
  simp only [ProbDist.map, ProbDist.mk.injEq]
  funext b
  rw [Finset.sum_eq_single b]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ b) h

private lemma slice_shannonEntropy_uniform {α : Type*} [Fintype α] [Nonempty α] :
    shannonEntropy (ProbDist.uniform (α := α)) = log2 (Fintype.card α : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold shannonEntropy ProbDist.uniform
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hinv_pos : (0 : ℝ) < 1 / (Fintype.card α : ℝ) := div_pos one_pos hcard_pos
  rw [negPLogP, if_neg (not_le.mpr hinv_pos), one_div, log2, log2, Real.log_inv]
  field_simp [hcard_pos.ne', hlog2_pos.ne']

set_option maxHeartbeats 3000000 in
private lemma exists_lattice_shell_profile (d lam : ℕ) (hd_ge : 10000 ≤ d) (hlam_ge : 16 ≤ lam)
    (hexp_d : 2 * (d : ℝ) ^ 2 ≤ (2 : ℝ) ^ lam) (C_b : ℝ) (hCb_pos : 0 < C_b)
    (hvol_asymp : ∀ d ≥ 2, ∀ r > 0,
      |log2 (ballVol d r) - ((d : ℝ) * log2 r - (1 / 2) * (d : ℝ) * log2 (d : ℝ))| ≤ C_b * (d : ℝ)) :
    ∃ (Kmax q : ℕ) (m p : ℝ) (h : Finset (Fin 4) → ℝ),
      2 ≤ Kmax ∧ Kmax ≤ q ∧ q ≤ 8 * Kmax ∧ 0 ≤ m ∧ 0 ≤ p ∧
      IsEntropicVector 4 h ∧
      h = profile4 (((Kmax - 1 : ℕ) : ℝ) * log2 (q : ℝ)) (log2 (q : ℝ) - m) m
        p (m - 3 * p + log2 (1 - 1 / (q : ℝ))) ∧
      m ≤ log2 (Kmax : ℝ) ∧
      log2 (Kmax : ℝ) ≤ (d : ℝ) * (lam : ℝ) + C_b * (d : ℝ) + 2 * (d : ℝ) ^ (3 / 4 : ℝ) + 2 ∧
      p ≤ (1 / 2 * log2 (4 / 3 : ℝ)) * (d : ℝ) + 2 * (lam : ℝ) + 40 * (d : ℝ) ^ (3 / 4 : ℝ) + 8 ∧
      (d : ℝ) * (lam : ℝ) - (1 / 2) * (d : ℝ) * log2 (d : ℝ) - C_b * (d : ℝ) -
        ((1 / 2 * log2 (4 / 3 : ℝ)) / 2) * (d : ℝ) - (lam : ℝ) - 24 * (d : ℝ) ^ (3 / 4 : ℝ) - 2 ≤ m := by
  classical
  set α : ℝ := (1 / 2 : ℝ) * log2 (4 / 3 : ℝ)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα_pos : 0 < α := by
    dsimp [α]; unfold log2; exact mul_pos (by norm_num) (div_pos (Real.log_pos (by norm_num)) hlog2_pos)
  set R : ℝ := (2 : ℝ) ^ lam
  have hdR : (10000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge
  have hR_pos : 0 < R := by positivity
  set η : ℝ := (d : ℝ) ^ (-(1 / 4 : ℝ))
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 10 := by
    have h1 : (10000 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / 10 := by
      have : (10000 : ℝ) = (10 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [← h1]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hdR (by norm_num)
  have hsqrt_d_le : Real.sqrt d ≤ η * R / 2 := by
    -- We have 2 * d^2 ≤ R and η = d^(-1/4) ≥ 1/d, so η * R / 2 ≥ d ≥ √d!
    have hη_ge : (d : ℝ)⁻¹ ≤ η := by
      dsimp [η]; rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h1 : (d : ℝ) ≤ η * R / 2 := by
      have h2 : (d : ℝ)⁻¹ * (2 * (d : ℝ) ^ 2) / 2 ≤ η * R / 2 := by
        have := mul_le_mul hη_ge hexp_d (by positivity) hη_pos.le
        linarith
      have h3 : (d : ℝ)⁻¹ * (2 * (d : ℝ) ^ 2) / 2 = (d : ℝ) := by
        field_simp [(by linarith : (d : ℝ) ≠ 0)]
      linarith
    have hsq : Real.sqrt d ≤ (d : ℝ) := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    linarith
  -- Apply lattice_midpoint_pairs_lower
  have hηR_pos : 0 < η * R := mul_pos hη_pos hR_pos
  have hNpairs := lattice_midpoint_pairs_lower d (by omega) (R := R) (by linarith)
  set pairs := (latticeBall d R ×ˢ latticeBall d R).filter fun p => p.1 + p.2 ∈ latticeBall d R
  set r₁ : ℝ := (1 - 4 * η) * R
  set r₂ : ℝ := (1 - 4 * η) * (Real.sqrt 3 / 2) * R
  -- Relate n(r₁), n(r₂), n(R) to b(R) via Lemma 2(a)
  have hr₁_ge : (1 - 5 * η) * R ≤ r₁ - Real.sqrt d / 2 := by
    dsimp [r₁]; nlinarith [hsqrt_d_le, hηR_pos]
  have hr₂_ge : (1 - 5 * η) * (Real.sqrt 3 / 2) * R ≤ r₂ - Real.sqrt d / 2 := by
    dsimp [r₂]
    have h3 : (1 / 2 : ℝ) ≤ Real.sqrt 3 / 2 := by
      have : (1 : ℝ) ≤ Real.sqrt 3 := by rw [Real.one_le_sqrt]; norm_num
      linarith
    have h1 : Real.sqrt d / 2 ≤ η * (Real.sqrt 3 / 2) * R := by nlinarith [hsqrt_d_le, hηR_pos]
    nlinarith
  have hR_add_le : R + Real.sqrt d / 2 ≤ (1 + η) * R := by nlinarith [hsqrt_d_le, hηR_pos]
  have hR_sub_ge : (1 - η) * R ≤ R - Real.sqrt d / 2 := by nlinarith [hsqrt_d_le, hηR_pos]
  have hn1_ge : ((1 - 5 * η) ^ d) * ballVol d R ≤ (latticeBallCard d r₁ : ℝ) := by
    have hs := (lemma_lattice_ball_sandwich d (by omega) (r := r₁) (by
      have : (1 - 5 * η) * R ≥ 0 := by nlinarith
      linarith)).1
    refine le_trans ?_ hs
    rw [← ballVol_scale]
    unfold ballVol
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by nlinarith) hr₁_ge d) (by positivity)
  have h1m5 : 0 < 1 - 5 * η := by linarith
  have h1m1 : 0 < 1 - η := by linarith
  have hsqrt_le_R : Real.sqrt d / 2 ≤ R := by nlinarith [hsqrt_d_le, hη_le, hR_pos]
  have hn2_ge : ((1 - 5 * η) * (Real.sqrt 3 / 2)) ^ d * ballVol d R ≤ (latticeBallCard d r₂ : ℝ) := by
    have hr2_ge_sq : Real.sqrt d / 2 ≤ r₂ := by
      have hnn : (0 : ℝ) ≤ (1 - 5 * η) * (Real.sqrt 3 / 2) * R := by positivity
      linarith [hr₂_ge]
    have hs := (lemma_lattice_ball_sandwich d (by omega) (r := r₂) hr2_ge_sq).1
    refine le_trans ?_ hs
    rw [← ballVol_scale]
    unfold ballVol
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr₂_ge d) (by positivity)
  have hnR_le : (latticeBallCard d R : ℝ) ≤ (1 + η) ^ d * ballVol d R := by
    have hs := (lemma_lattice_ball_sandwich d (by omega) (r := R) hsqrt_le_R).2
    refine hs.trans ?_
    rw [← ballVol_scale]
    unfold ballVol
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hR_add_le d) (by positivity)
  have hnR_ge : (1 - η) ^ d * ballVol d R ≤ (latticeBallCard d R : ℝ) := by
    have hs := (lemma_lattice_ball_sandwich d (by omega) (r := R) hsqrt_le_R).1
    refine le_trans ?_ hs
    rw [← ballVol_scale]
    unfold ballVol
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hR_sub_ge d) (by positivity)
  have hbv_pos : 0 < ballVol d R := ballVol_pos hR_pos
  have hnR_pos : (0 : ℝ) < (latticeBallCard d R : ℝ) := lt_of_lt_of_le (by positivity) hnR_ge
  -- Combine into lower bound on pairs.card in terms of n(R)^2:
  -- pairs.card ≥ (1/2) * ((1 - 5η) / (1 + η))^(2d) * (√3 / 2)^d * n(R)^2
  have h1m3 : (1 / 2 : ℝ) ≤ 1 - 3 / (4 * Real.sqrt d) := by
    have : (10 : ℝ) ≤ Real.sqrt d := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have : 3 / (4 * Real.sqrt d) ≤ 3 / 40 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hpairs_lb : (1 / 2 : ℝ) * (((1 - 5 * η) / (1 + η)) ^ 2 * (Real.sqrt 3 / 2)) ^ d *
      (latticeBallCard d R : ℝ) ^ 2 ≤ (pairs.card : ℝ) := by
    have hstep1 : (1 / 2 : ℝ) * ((1 - 5 * η) ^ d * ballVol d R) *
        (((1 - 5 * η) * (Real.sqrt 3 / 2)) ^ d * ballVol d R) ≤ (pairs.card : ℝ) := by
      refine le_trans ?_ hNpairs
      have h1 := mul_le_mul h1m3 hn1_ge (by positivity) (by linarith)
      exact mul_le_mul h1 hn2_ge (by positivity) (by positivity)
    refine le_trans ?_ hstep1
    have h2 : (latticeBallCard d R : ℝ) ^ 2 ≤ ((1 + η) ^ d * ballVol d R) ^ 2 :=
      pow_le_pow_left₀ hnR_pos.le hnR_le 2
    have h3 : (1 / 2 : ℝ) * (((1 - 5 * η) / (1 + η)) ^ 2 * (Real.sqrt 3 / 2)) ^ d *
        ((1 + η) ^ d * ballVol d R) ^ 2 =
        (1 / 2 : ℝ) * ((1 - 5 * η) ^ d * ballVol d R) *
          (((1 - 5 * η) * (Real.sqrt 3 / 2)) ^ d * ballVol d R) := by
      have hne : (1 + η) ^ d ≠ 0 := by positivity
      have hpow_div : (((1 - 5 * η) / (1 + η)) ^ 2) ^ d = ((1 - 5 * η) ^ d) ^ 2 / ((1 + η) ^ d) ^ 2 := by
        rw [← pow_mul, mul_comm 2 d, pow_mul, div_pow, div_pow]
      rw [mul_pow, hpow_div, mul_pow, mul_pow]
      field_simp [hne]
    rw [← h3]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  -- Pigeonhole on squared distance ‖x - y‖² ∈ {0, ..., 4 * 4^lam}
  let maxW : ℕ := 4 * 4 ^ lam
  let distSqNat (p : (Fin d → ℤ) × (Fin d → ℤ)) : ℕ :=
    ∑ i : Fin d, (p.1 i - p.2 i).natAbs ^ 2
  have hdist_le : ∀ p ∈ pairs, distSqNat p ≤ maxW := by
    intro p hp
    obtain ⟨hxy, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    rw [mem_latticeBall_iff hR_pos.le] at hx hy
    have hreal : (distSqNat p : ℝ) ≤ (maxW : ℝ) := by
      have h1 : (distSqNat p : ℝ) = intNormSq (p.1 - p.2) := by
        unfold distSqNat intNormSq; push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]; simp
      have h2 : intNormSq (p.1 - p.2) ≤ 2 * (intNormSq p.1 + intNormSq p.2) := by
        unfold intNormSq; rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [Pi.sub_apply, Int.cast_sub]; nlinarith [sq_nonneg ((p.1 i : ℝ) + (p.2 i : ℝ))]
      have h3 : (maxW : ℝ) = 4 * R ^ 2 := by
        dsimp [maxW, R]; push_cast
        rw [show (4 : ℝ) ^ lam = ((2 : ℝ) ^ lam) ^ 2 by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]]
      linarith
    exact_mod_cast hreal
  have hsum_shells : ∑ w ∈ Finset.range (maxW + 1), (pairs.filter fun p => distSqNat p = w).card = pairs.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hp, _⟩; exact hp
      · intro hp; exact ⟨distSqNat p, Nat.lt_succ_of_le (hdist_le p hp), hp, rfl⟩
    · intro w₁ _ w₂ _ hne
      exact Finset.disjoint_left.mpr fun p h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hex_shell : ∃ w₀ : ℕ,
      (pairs.card : ℝ) / ((maxW + 1 : ℕ) : ℝ) ≤ ((pairs.filter fun p => distSqNat p = w₀).card : ℝ) := by
    by_contra hall; push Not at hall
    have hlt : ∑ w ∈ Finset.range (maxW + 1), ((pairs.filter fun p => distSqNat p = w).card : ℝ) <
        ∑ _w ∈ Finset.range (maxW + 1), (pairs.card : ℝ) / ((maxW + 1 : ℕ) : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)) (fun w _ => hall w)
    rw [← Nat.cast_sum, hsum_shells, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ (by positivity)] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨w₀, hw₀⟩ := hex_shell
  set E := pairs.filter fun p => distSqNat p = w₀
  have hE_pos : 0 < E.card := by
    have hpair_pos : (0 : ℝ) < (pairs.card : ℝ) := lt_of_lt_of_le (by positivity) hpairs_lb
    have : (0 : ℝ) < (E.card : ℝ) := lt_of_lt_of_le (div_pos hpair_pos (by positivity)) hw₀
    exact_mod_cast this
  -- Build the tagged cyclic permutation triple (X, Y, Z) on α = Fin 3 × {u // u ∈ latticeBall d R}
  let Btype := { u : Fin d → ℤ // u ∈ latticeBall d R }
  let Alph := Fin 3 × Btype
  letI : Nonempty { p // p ∈ E } := ⟨⟨(Finset.card_pos.mp hE_pos).choose, (Finset.card_pos.mp hE_pos).choose_spec⟩⟩
  let toTag (ω : Fin 3 × { p // p ∈ E }) : Alph × Alph × Alph :=
    let x : Btype := ⟨ω.2.1.1, (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ω.2.2).1).1).1⟩
    let y : Btype := ⟨ω.2.1.2, (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ω.2.2).1).1).2⟩
    let z : Btype := ⟨ω.2.1.1 + ω.2.1.2, (Finset.mem_filter.mp (Finset.mem_filter.mp ω.2.2).1).2⟩
    match ω.1.val with
    | 0 => ((0, x), (0, y), (0, z))
    | 1 => ((1, y), (1, z), (1, x))
    | _ => ((2, z), (2, x), (2, y))
  have htoTag_inj : Function.Injective toTag := by
    rintro ⟨j₁, ⟨⟨x₁, y₁⟩, h₁⟩⟩ ⟨j₂, ⟨⟨x₂, y₂⟩, h₂⟩⟩ heq
    have hj : j₁ = j₂ := by
      have hfst : (toTag (j₁, ⟨(x₁, y₁), h₁⟩)).1.1 = (toTag (j₂, ⟨(x₂, y₂), h₂⟩)).1.1 :=
        congrArg (fun t => t.1.1) heq
      fin_cases j₁ <;> fin_cases j₂ <;> simp [toTag] at hfst ⊢
    subst hj
    fin_cases j₁ <;> simp only [toTag, Prod.mk.injEq, Subtype.mk.injEq] at heq
    · obtain ⟨⟨_, rfl⟩, ⟨_, rfl⟩, _⟩ := heq; rfl
    · obtain ⟨⟨_, rfl⟩, _, ⟨_, rfl⟩⟩ := heq; rfl
    · obtain ⟨_, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ := heq; rfl
  let μ : ProbDist (Alph × Alph × Alph) := (ProbDist.uniform (α := Fin 3 × { p // p ∈ E })).map toTag
  have hcard_tag_pos : (0 : ℝ) < (Fintype.card (Fin 3 × { p // p ∈ E }) : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]; exact_mod_cast (by omega : 0 < 3 * E.card)
  -- Support characterization of μ
  have hsupp_μ : ∀ a b c : Alph, (a, b, c) ∈ probSupp μ ↔
      a.1 = b.1 ∧ b.1 = c.1 ∧
      ((a.1 = 0 ∧ (a.2.1, b.2.1) ∈ E ∧ c.2.1 = a.2.1 + b.2.1) ∨
       (a.1 = 1 ∧ (c.2.1, a.2.1) ∈ E ∧ b.2.1 = c.2.1 + a.2.1) ∨
       (a.1 = 2 ∧ (b.2.1, c.2.1) ∈ E ∧ a.2.1 = b.2.1 + c.2.1)) := by
    intro ⟨ja, xa⟩ ⟨jb, xb⟩ ⟨jc, xc⟩
    rw [probSupp_map_iff]
    constructor
    · rintro ⟨⟨j, ⟨⟨x, y⟩, hE⟩⟩, _, heq⟩
      fin_cases j <;> simp only [toTag, Prod.mk.injEq, Subtype.mk.injEq] at heq
      · obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := heq
        exact ⟨rfl, rfl, Or.inl ⟨rfl, hE, rfl⟩⟩
      · obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := heq
        exact ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, hE, rfl⟩)⟩
      · obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := heq
        exact ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl, hE, rfl⟩)⟩
    · rintro ⟨rfl, rfl, ⟨rfl, hE, hsum⟩ | ⟨rfl, hE, hsum⟩ | ⟨rfl, hE, hsum⟩⟩
      · refine ⟨(0, ⟨(xa.1, xb.1), hE⟩),
          (mem_probSupp_iff _ _).mpr (by dsimp [ProbDist.uniform]; exact div_pos one_pos hcard_tag_pos), ?_⟩
        exact Prod.ext (Prod.ext rfl (Subtype.ext rfl))
          (Prod.ext (Prod.ext rfl (Subtype.ext rfl)) (Prod.ext rfl (Subtype.ext hsum.symm)))
      · refine ⟨(1, ⟨(xc.1, xa.1), hE⟩),
          (mem_probSupp_iff _ _).mpr (by dsimp [ProbDist.uniform]; exact div_pos one_pos hcard_tag_pos), ?_⟩
        exact Prod.ext (Prod.ext rfl (Subtype.ext rfl))
          (Prod.ext (Prod.ext rfl (Subtype.ext hsum.symm)) (Prod.ext rfl (Subtype.ext rfl)))
      · refine ⟨(2, ⟨(xb.1, xc.1), hE⟩),
          (mem_probSupp_iff _ _).mpr (by dsimp [ProbDist.uniform]; exact div_pos one_pos hcard_tag_pos), ?_⟩
        exact Prod.ext (Prod.ext rfl (Subtype.ext hsum.symm))
          (Prod.ext (Prod.ext rfl (Subtype.ext rfl)) (Prod.ext rfl (Subtype.ext rfl)))
  -- Helper: triangle property for E itself (via parallelogram on 2x-z and 2y-z)
  have hnatAbs_sq_R : ∀ k : ℤ, ((k.natAbs : ℝ) ^ 2) = (k : ℝ) ^ 2 := fun k => by
    rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
  have htri_E : ∀ x y z : Fin d → ℤ,
      (x, y) ∈ E → (x, z - x) ∈ E → (z - y, y) ∈ E → z = x + y := by
    intro x y z hxy hxz hyz
    have hw1 : intNormSq (x - y) = (w₀ : ℝ) := by
      have := (Finset.mem_filter.mp hxy).2
      have hcast : (distSqNat (x, y) : ℝ) = (w₀ : ℝ) := by exact_mod_cast this
      rw [← hcast]; unfold distSqNat intNormSq; push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hnatAbs_sq_R]; simp
    have hw2 : intNormSq (2 • x - z) = (w₀ : ℝ) := by
      have := (Finset.mem_filter.mp hxz).2
      have hcast : (distSqNat (x, z - x) : ℝ) = (w₀ : ℝ) := by exact_mod_cast this
      rw [← hcast]; unfold distSqNat intNormSq; push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hnatAbs_sq_R]
      simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.ofNat_apply,
        Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_ofNat]
      ring
    have hw3 : intNormSq (2 • y - z) = (w₀ : ℝ) := by
      have := (Finset.mem_filter.mp hyz).2
      have hcast : (distSqNat (z - y, y) : ℝ) = (w₀ : ℝ) := by exact_mod_cast this
      rw [← hcast]; unfold distSqNat intNormSq; push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hnatAbs_sq_R]
      simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.ofNat_apply,
        Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_ofNat]
      ring
    -- Parallelogram: ∑ (2*(x_i + y_i - z_i))^2 = 2*(w₀ + w₀) - 4*w₀ = 0
    have hzero : ∑ i : Fin d, (2 * ((x i : ℝ) + (y i : ℝ) - (z i : ℝ))) ^ 2 = 0 := by
      have hid : ∀ i : Fin d, (2 * ((x i : ℝ) + (y i : ℝ) - (z i : ℝ))) ^ 2 =
          2 * ((2 * (x i : ℝ) - (z i : ℝ)) ^ 2 + (2 * (y i : ℝ) - (z i : ℝ)) ^ 2) -
            4 * ((x i : ℝ) - (y i : ℝ)) ^ 2 := fun i => by ring
      simp_rw [hid, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
      have e1 : ∑ i : Fin d, ((x i : ℝ) - (y i : ℝ)) ^ 2 = (w₀ : ℝ) := by simpa [intNormSq] using hw1
      have e2 : ∑ i : Fin d, (2 * (x i : ℝ) - (z i : ℝ)) ^ 2 = (w₀ : ℝ) := by simpa [intNormSq] using hw2
      have e3 : ∑ i : Fin d, (2 * (y i : ℝ) - (z i : ℝ)) ^ 2 = (w₀ : ℝ) := by simpa [intNormSq] using hw3
      rw [e1, e2, e3]; ring
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hzero i (Finset.mem_univ i)
    have hri : (z i : ℝ) = (x i : ℝ) + (y i : ℝ) := by linarith [sq_eq_zero_iff.mp hi]
    exact_mod_cast hri
  -- Triangle property for μ (handles all 3 cyclic tags!)
  have htri : ∀ a b c : Alph,
      (a, b) ∈ probSupp (μ.map (fun t => (t.1, t.2.1))) →
      (a, c) ∈ probSupp (μ.map (fun t => (t.1, t.2.2))) →
      (b, c) ∈ probSupp (μ.map (fun t => (t.2.1, t.2.2))) →
      (a, b, c) ∈ probSupp μ := by
    intro a b c hab hac hbc
    obtain ⟨⟨a₁, b₁, c₁⟩, h1, hp1⟩ := (probSupp_map_iff μ _ _).mp hab
    obtain ⟨ha1, hb1⟩ := Prod.mk.inj hp1
    obtain ⟨⟨a₂, b₂, c₂⟩, h2, hp2⟩ := (probSupp_map_iff μ _ _).mp hac
    obtain ⟨ha2, hc2e⟩ := Prod.mk.inj hp2
    obtain ⟨⟨a₃, b₃, c₃⟩, h3, hp3⟩ := (probSupp_map_iff μ _ _).mp hbc
    obtain ⟨hb3, hc3e⟩ := Prod.mk.inj hp3
    dsimp only at ha1 hb1 ha2 hc2e hb3 hc3e
    rw [ha1, hb1] at h1
    rw [ha2, hc2e] at h2
    rw [hb3, hc3e] at h3
    obtain ⟨hab_j, hbc1_j, hc1⟩ := (hsupp_μ a b c₁).mp h1
    obtain ⟨_, hac2_j, hc2⟩ := (hsupp_μ a b₂ c).mp h2
    obtain ⟨_, _, hc3⟩ := (hsupp_μ a₃ b c).mp h3
    rw [hsupp_μ]; refine ⟨hab_j, by omega, ?_⟩
    rcases hc1 with ⟨hj0, hE1, _⟩ | ⟨hj1, hE1, hsum1⟩ | ⟨hj2, hE1, hsum1⟩
    · -- tag = 0
      rcases hc2 with ⟨_, hE2, hsum2⟩ | ⟨hbad, _, _⟩ | ⟨hbad, _, _⟩
      · rcases hc3 with ⟨_, hE3, hsum3⟩ | ⟨hbad, _, _⟩ | ⟨hbad, _, _⟩
        · have hb2_eq : b₂.2.1 = c.2.1 - a.2.1 := by funext i; have := congrFun hsum2 i; simp only [Pi.add_apply] at this; simp; omega
          have ha3_eq : a₃.2.1 = c.2.1 - b.2.1 := by funext i; have := congrFun hsum3 i; simp only [Pi.add_apply] at this; simp; omega
          rw [hb2_eq] at hE2; rw [ha3_eq] at hE3
          exact Or.inl ⟨hj0, hE1, htri_E _ _ _ hE1 hE2 hE3⟩
        · omega
        · omega
      · omega
      · omega
    · -- tag = 1: (c, a) ∈ E and b = c + a
      rcases hc2 with ⟨hbad, _, _⟩ | ⟨_, hE2, _⟩ | ⟨hbad, _, _⟩
      · omega
      · rcases hc3 with ⟨hbad, _, _⟩ | ⟨_, hE3, hsum3⟩ | ⟨hbad, _, _⟩
        · omega
        · have ha3_eq : a₃.2.1 = b.2.1 - c.2.1 := by funext i; have := congrFun hsum3 i; simp only [Pi.add_apply] at this; simp; omega
          have hc1_eq : c₁.2.1 = b.2.1 - a.2.1 := by funext i; have := congrFun hsum1 i; simp only [Pi.add_apply] at this; simp; omega
          rw [ha3_eq] at hE3; rw [hc1_eq] at hE1
          exact Or.inr (Or.inl ⟨hj1, hE2, htri_E _ _ _ hE2 hE3 hE1⟩)
        · omega
      · omega
    · -- tag = 2: (b, c) ∈ E and a = b + c
      rcases hc2 with ⟨hbad, _, _⟩ | ⟨hbad, _, _⟩ | ⟨_, hE2, hsum2⟩
      · omega
      · omega
      · rcases hc3 with ⟨hbad, _, _⟩ | ⟨hbad, _, _⟩ | ⟨_, hE3, _⟩
        · omega
        · omega
        · have hc1_eq : c₁.2.1 = a.2.1 - b.2.1 := by funext i; have := congrFun hsum1 i; simp only [Pi.add_apply] at this; simp; omega
          have hb2_eq : b₂.2.1 = a.2.1 - c.2.1 := by funext i; have := congrFun hsum2 i; simp only [Pi.add_apply] at this; simp; omega
          rw [hc1_eq] at hE1; rw [hb2_eq] at hE2
          exact Or.inr (Or.inr ⟨hj2, hE3, htri_E _ _ _ hE3 hE1 hE2⟩)
  -- Pairwise determination for μ
  have hdet_of_inj : ∀ (proj : Alph × Alph × Alph → Alph × Alph),
      (∀ t₁ ∈ probSupp μ, ∀ t₂ ∈ probSupp μ, proj t₁ = proj t₂ → t₁ = t₂) →
      shannonEntropy (μ.map proj) = shannonEntropy μ := by
    intro proj hinj
    have hcomp : μ.map proj = (ProbDist.uniform (α := Fin 3 × { p // p ∈ E })).map (proj ∘ toTag) := by
      simp only [μ, ProbDist.map, ProbDist.mk.injEq]; funext b; simp only [Function.comp_apply]
      have hite : ∀ t : Alph × Alph × Alph,
          (if proj t = b then ∑ p : Fin 3 × { p // p ∈ E }, if toTag p = t then
            (ProbDist.uniform (α := Fin 3 × { p // p ∈ E })).pmf p else 0 else 0) =
          ∑ p : Fin 3 × { p // p ∈ E }, if proj t = b ∧ toTag p = t then
            (ProbDist.uniform (α := Fin 3 × { p // p ∈ E })).pmf p else 0 := by
        intro t; by_cases h : proj t = b <;> simp [h]
      trans (∑ t : Alph × Alph × Alph, ∑ p : Fin 3 × { p // p ∈ E }, if proj t = b ∧ toTag p = t then
          (ProbDist.uniform (α := Fin 3 × { p // p ∈ E })).pmf p else 0)
      · refine Finset.sum_congr rfl fun t _ => by convert hite t
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single (toTag p)]
      · simp
      · intro t _ hne; by_cases h : proj t = b
        · simp [h, Ne.symm hne]
        · simp [h]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcomp_inj : Function.Injective (proj ∘ toTag) := by
      intro p₁ p₂ heq
      have h1 : toTag p₁ ∈ probSupp μ := (probSupp_map_iff _ _ _).mpr
        ⟨p₁, (mem_probSupp_iff _ _).mpr (by dsimp [ProbDist.uniform]; exact div_pos one_pos hcard_tag_pos), rfl⟩
      have h2 : toTag p₂ ∈ probSupp μ := (probSupp_map_iff _ _ _).mpr
        ⟨p₂, (mem_probSupp_iff _ _).mpr (by dsimp [ProbDist.uniform]; exact div_pos one_pos hcard_tag_pos), rfl⟩
      exact htoTag_inj (hinj _ h1 _ h2 heq)
    rw [hcomp, shannonEntropy_map_eq_obs, shannonEntropy_map_eq_obs]
    exact EntropyMaskLaws.obs_same _ (proj ∘ toTag) toTag (fun _ _ => by
      rw [hcomp_inj.eq_iff, htoTag_inj.eq_iff])
  have hdetZ : shannonEntropy (μ.map (fun t => (t.1, t.2.1))) = shannonEntropy μ := by
    apply hdet_of_inj; intro ⟨a₁, b₁, c₁⟩ h1 ⟨a₂, b₂, c₂⟩ h2 heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨_, hbc1, hc1⟩ := (hsupp_μ a₁ b₁ c₁).mp h1
    obtain ⟨_, hbc2, hc2⟩ := (hsupp_μ a₁ b₁ c₂).mp h2
    have hcj : c₁.1 = c₂.1 := hbc1.symm.trans hbc2
    have hcv : c₁.2 = c₂.2 := by
      rcases hc1 with ⟨h0, _, e1⟩ | ⟨h1, _, e1⟩ | ⟨h2, _, e1⟩ <;>
        rcases hc2 with ⟨h0', _, e2⟩ | ⟨h1', _, e2⟩ | ⟨h2', _, e2⟩ <;> try omega
      · exact Subtype.ext (e1.trans e2.symm)
      · exact Subtype.ext (add_right_cancel (e1.symm.trans e2))
      · exact Subtype.ext (add_left_cancel (e1.symm.trans e2))
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext hcj hcv))
  have hdetY : shannonEntropy (μ.map (fun t => (t.1, t.2.2))) = shannonEntropy μ := by
    apply hdet_of_inj; intro ⟨a₁, b₁, c₁⟩ h1 ⟨a₂, b₂, c₂⟩ h2 heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨hab1, _, hc1⟩ := (hsupp_μ a₁ b₁ c₁).mp h1
    obtain ⟨hab2, _, hc2⟩ := (hsupp_μ a₁ b₂ c₁).mp h2
    have hbj : b₁.1 = b₂.1 := hab1.symm.trans hab2
    have hbv : b₁.2 = b₂.2 := by
      rcases hc1 with ⟨h0, _, e1⟩ | ⟨h1, _, e1⟩ | ⟨h2, _, e1⟩ <;>
        rcases hc2 with ⟨h0', _, e2⟩ | ⟨h1', _, e2⟩ | ⟨h2', _, e2⟩ <;> try omega
      · exact Subtype.ext (add_left_cancel (e1.symm.trans e2))
      · exact Subtype.ext (e1.trans e2.symm)
      · exact Subtype.ext (add_right_cancel (e1.symm.trans e2))
    exact Prod.ext rfl (Prod.ext (Prod.ext hbj hbv) rfl)
  have hdetX : shannonEntropy (μ.map (fun t => (t.2.1, t.2.2))) = shannonEntropy μ := by
    apply hdet_of_inj; intro ⟨a₁, b₁, c₁⟩ h1 ⟨a₂, b₂, c₂⟩ h2 heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨hab1, _, hc1⟩ := (hsupp_μ a₁ b₁ c₁).mp h1
    obtain ⟨hab2, _, hc2⟩ := (hsupp_μ a₂ b₁ c₁).mp h2
    have haj : a₁.1 = a₂.1 := hab1.trans hab2.symm
    have hav : a₁.2 = a₂.2 := by
      rcases hc1 with ⟨h0, _, e1⟩ | ⟨h1, _, e1⟩ | ⟨h2, _, e1⟩ <;>
        rcases hc2 with ⟨h0', _, e2⟩ | ⟨h1', _, e2⟩ | ⟨h2', _, e2⟩ <;> try omega
      · exact Subtype.ext (add_right_cancel (e1.symm.trans e2))
      · exact Subtype.ext (add_left_cancel (e1.symm.trans e2))
      · exact Subtype.ext (e1.trans e2.symm)
    exact Prod.ext (Prod.ext haj hav) rfl
  -- Cyclic marginal symmetry: H(X) = H(Y) = H(Z)
  have hcyc_sym : shannonEntropy (μ.map (fun t => t.1)) = shannonEntropy (μ.map (fun t => t.2.1)) ∧
      shannonEntropy (μ.map (fun t => t.1)) = shannonEntropy (μ.map (fun t => t.2.2)) := by
    let rot : Alph → Alph := fun a => (a.1 + 1, a.2)
    have hrot_inj : Function.Injective rot := by
      intro ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ heq
      obtain ⟨hj, hx⟩ := Prod.mk.inj heq
      exact Prod.ext (add_right_cancel hj) hx
    have hshift : ∀ (proj₁ proj₂ : Alph × Alph × Alph → Alph),
        (∀ ω : Fin 3 × { p // p ∈ E }, proj₁ (toTag (ω.1 + 1, ω.2)) = rot (proj₂ (toTag ω))) →
        shannonEntropy (μ.map proj₁) = shannonEntropy (μ.map proj₂) := by
      intro proj₁ proj₂ hrel
      have h1 : μ.map proj₁ = (μ.map proj₂).map rot := by
        rw [ProbDist.mk.injEq]
        funext ⟨ja, xa⟩
        have hcol : ∀ (proj : Alph × Alph × Alph → Alph) (b : Alph),
            (μ.map proj).pmf b =
              ∑ ω : Fin 3 × { p // p ∈ E },
                if proj (toTag ω) = b then (1 : ℝ) / (Fintype.card (Fin 3 × { p // p ∈ E }) : ℝ) else 0 := by
          intro proj b; simp only [μ, ProbDist.map, ProbDist.uniform]
          have hite2 : ∀ t : Alph × Alph × Alph,
              (if proj t = b then ∑ ω : Fin 3 × { p // p ∈ E }, if toTag ω = t then
                (1 : ℝ) / (Fintype.card (Fin 3 × { p // p ∈ E }) : ℝ) else 0 else 0) =
              ∑ ω : Fin 3 × { p // p ∈ E }, if proj t = b ∧ toTag ω = t then
                (1 : ℝ) / (Fintype.card (Fin 3 × { p // p ∈ E }) : ℝ) else 0 := by
            intro t; by_cases h : proj t = b <;> simp [h]
          trans (∑ t : Alph × Alph × Alph, ∑ ω : Fin 3 × { p // p ∈ E }, if proj t = b ∧ toTag ω = t then
              (1 : ℝ) / (Fintype.card (Fin 3 × { p // p ∈ E }) : ℝ) else 0)
          · refine Finset.sum_congr rfl fun t _ => by convert hite2 t
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [Finset.sum_eq_single (toTag ω)]
          · simp
          · intro t _ hne; by_cases h : proj t = b
            · simp [h, Ne.symm hne]
            · simp [h]
          · intro h; exact absurd (Finset.mem_univ _) h
        change (μ.map proj₁).pmf (ja, xa) = ((μ.map proj₂).map rot).pmf (ja, xa)
        rw [hcol proj₁ (ja, xa)]
        have h2 : ((μ.map proj₂).map rot).pmf (ja, xa) = (μ.map proj₂).pmf (ja - 1, xa) := by
          simp only [ProbDist.map]
          rw [Finset.sum_eq_single (ja - 1, xa)]
          · simp [rot]
          · intro b _ hne; split_ifs with hr
            · exfalso; apply hne; obtain ⟨hj, hx⟩ := Prod.mk.inj hr; exact Prod.ext (eq_sub_of_add_eq hj) hx
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h2, hcol proj₂ (ja - 1, xa)]
        apply Finset.sum_nbij (fun ω : Fin 3 × { p // p ∈ E } => (ω.1 - 1, ω.2))
        · intro _ _; exact Finset.mem_univ _
        · intro ω₁ _ ω₂ _ heq; obtain ⟨hj, hp⟩ := Prod.mk.inj heq
          exact Prod.ext (sub_left_inj.mp hj) hp
        · intro ω _; exact ⟨(ω.1 + 1, ω.2), Finset.mem_univ _, by simp⟩
        · intro ω _
          have hrel' := hrel (ω.1 - 1, ω.2)
          simp only [sub_add_cancel] at hrel'
          have hiff : proj₁ (toTag ω) = (ja, xa) ↔ proj₂ (toTag (ω.1 - 1, ω.2)) = (ja - 1, xa) := by
            rw [hrel', Prod.ext_iff, Prod.ext_iff]
            dsimp only [rot]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨eq_sub_of_add_eq h1, h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, sub_add_cancel], h2⟩
          simp [hiff]
      calc shannonEntropy (μ.map proj₁)
          = shannonEntropy ((μ.map proj₂).map rot) := by rw [h1]
        _ = shannonEntropy ((μ.map proj₂).map id) := by
            rw [shannonEntropy_map_eq_obs, shannonEntropy_map_eq_obs]
            exact EntropyMaskLaws.obs_same _ rot id (fun _ _ => hrot_inj.eq_iff)
        _ = shannonEntropy (μ.map proj₂) := by rw [slice_probDist_map_id]
    constructor
    · apply hshift (fun t => t.1) (fun t => t.2.1)
      rintro ⟨j, p⟩; fin_cases j <;> simp [toTag, rot]
    · have h2 := hshift (fun t => t.2.1) (fun t => t.2.2) (by rintro ⟨j, p⟩; fin_cases j <;> simp [toTag, rot])
      have h1 := hshift (fun t => t.1) (fun t => t.2.1) (by rintro ⟨j, p⟩; fin_cases j <;> simp [toTag, rot])
      exact h1.trans h2
  -- Compute entropies m, e, p and apply Proposition 1
  set m := shannonEntropy (μ.map (fun t => t.1))
  set e := shannonEntropy μ
  set p := 2 * m - e
  set Kmax : ℕ := 3 * latticeBallCard d R
  have hcardAlph : Fintype.card Alph = Kmax := by
    simp [Alph, Btype, Kmax, latticeBallCard]
  -- m ≤ log₂ Kmax
  have hm_le : m ≤ log2 (Kmax : ℝ) := by
    have hcard_pos : (0 : ℝ) < (Fintype.card Alph : ℝ) := by
      rw [hcardAlph]; exact_mod_cast (by
        have : 0 < latticeBallCard d R := by
          have : (0 : ℝ) < (latticeBallCard d R : ℝ) := hnR_pos
          exact_mod_cast this
        omega : 0 < 3 * latticeBallCard d R)
    have hterm : ∀ x : Alph, negPLogP ((μ.map (fun t => t.1)).pmf x) -
        (μ.map (fun t => t.1)).pmf x * log2 (Fintype.card Alph : ℝ) ≤
        ((1 / (Fintype.card Alph : ℝ)) - (μ.map (fun t => t.1)).pmf x) / Real.log 2 := by
      intro x
      by_cases hx : (μ.map (fun t => t.1)).pmf x ≤ 0
      · have hx0 : (μ.map (fun t => t.1)).pmf x = 0 := le_antisymm hx ((μ.map _).nonneg x)
        rw [hx0, negPLogP, if_pos le_rfl]; simp only [zero_mul, sub_zero]; positivity
      · push Not at hx
        rw [negPLogP, if_neg (not_le.mpr hx)]
        have hlog := Real.log_le_sub_one_of_pos (div_pos (one_div_pos.mpr hcard_pos) hx)
        rw [Real.log_div (one_div_pos.mpr hcard_pos).ne' hx.ne',
          Real.log_div one_ne_zero hcard_pos.ne', Real.log_one, zero_sub] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hx.le
        have hrhs : (μ.map (fun t => t.1)).pmf x * (1 / (Fintype.card Alph : ℝ) / (μ.map (fun t => t.1)).pmf x - 1) =
            1 / (Fintype.card Alph : ℝ) - (μ.map (fun t => t.1)).pmf x := by field_simp [hx.ne']
        rw [hrhs] at hmul
        unfold log2
        rw [show -(μ.map (fun t => t.1)).pmf x * (Real.log ((μ.map (fun t => t.1)).pmf x) / Real.log 2) -
            (μ.map (fun t => t.1)).pmf x * (Real.log (Fintype.card Alph : ℝ) / Real.log 2) =
            ((μ.map (fun t => t.1)).pmf x * (-Real.log (Fintype.card Alph : ℝ) - Real.log ((μ.map (fun t => t.1)).pmf x))) / Real.log 2 by ring]
        exact div_le_div_of_nonneg_right hmul hlog2_pos.le
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hterm x
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (μ.map _).sum_one, one_mul,
      ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one_div_cancel hcard_pos.ne', (μ.map _).sum_one, sub_self, zero_div] at hsum
    rw [← hcardAlph]; unfold m shannonEntropy; linarith
  -- e = log₂ (3 * E.card)
  have he_eq : e = log2 ((3 * E.card : ℕ) : ℝ) := by
    have h1 : shannonEntropy μ = shannonEntropy (ProbDist.uniform (α := Fin 3 × { p // p ∈ E })) := by
      calc shannonEntropy μ
          = shannonEntropy ((ProbDist.uniform (α := Fin 3 × { p // p ∈ E })).map toTag) := rfl
        _ = shannonEntropy ((ProbDist.uniform (α := Fin 3 × { p // p ∈ E })).map id) := by
            rw [shannonEntropy_map_eq_obs, shannonEntropy_map_eq_obs]
            exact EntropyMaskLaws.obs_same _ toTag id (fun _ _ => htoTag_inj.eq_iff)
        _ = shannonEntropy (ProbDist.uniform (α := Fin 3 × { p // p ∈ E })) := by
            rw [slice_probDist_map_id]
    have hcard : Fintype.card (Fin 3 × { p // p ∈ E }) = 3 * E.card := by simp
    rw [show e = shannonEntropy μ from rfl, h1, slice_shannonEntropy_uniform, hcard]
  -- Lower bound on e: e ≥ 2 log₂ n(R) - α d - 2 lam - 40 d^(3/4) - 4
  have he_ge : 2 * log2 (latticeBallCard d R : ℝ) - α * (d : ℝ) - 2 * (lam : ℝ) -
      40 * (d : ℝ) ^ (3 / 4 : ℝ) - 4 ≤ e := by
    have hE_lb : (1 / 2 : ℝ) * (((1 - 5 * η) / (1 + η)) ^ 2 * (Real.sqrt 3 / 2)) ^ d *
        (latticeBallCard d R : ℝ) ^ 2 / (8 * (2 : ℝ) ^ (2 * lam)) ≤ (E.card : ℝ) := by
      refine le_trans ?_ hw₀
      have hmaxW : ((maxW + 1 : ℕ) : ℝ) ≤ 8 * (2 : ℝ) ^ (2 * lam) := by
        dsimp [maxW]; push_cast
        have h4 : (4 : ℝ) ^ lam = (2 : ℝ) ^ (2 * lam) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul]
        rw [h4]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * lam) := one_le_pow₀ (by norm_num)
        linarith
      exact div_le_div₀ (by positivity) hpairs_lb (by positivity) hmaxW
    have h3E_lb : (1 / 16 : ℝ) * (((1 - 5 * η) / (1 + η)) ^ 2 * (Real.sqrt 3 / 2)) ^ d *
        (latticeBallCard d R : ℝ) ^ 2 / (2 : ℝ) ^ (2 * lam) ≤ ((3 * E.card : ℕ) : ℝ) := by
      push_cast
      have : (1 / 16 : ℝ) * (((1 - 5 * η) / (1 + η)) ^ 2 * (Real.sqrt 3 / 2)) ^ d *
          (latticeBallCard d R : ℝ) ^ 2 / (2 : ℝ) ^ (2 * lam) ≤
          3 * ((1 / 2 : ℝ) * (((1 - 5 * η) / (1 + η)) ^ 2 * (Real.sqrt 3 / 2)) ^ d *
            (latticeBallCard d R : ℝ) ^ 2 / (8 * (2 : ℝ) ^ (2 * lam))) := by
        have hpos : 0 ≤ (((1 - 5 * η) / (1 + η)) ^ 2 * (Real.sqrt 3 / 2)) ^ d *
            (latticeBallCard d R : ℝ) ^ 2 / (2 : ℝ) ^ (2 * lam) := by positivity
        have heq1 : (1 / 16 : ℝ) * (((1 - 5 * η) / (1 + η)) ^ 2 * (Real.sqrt 3 / 2)) ^ d *
            (latticeBallCard d R : ℝ) ^ 2 / (2 : ℝ) ^ (2 * lam) =
            (1 / 16 : ℝ) * ((((1 - 5 * η) / (1 + η)) ^ 2 * (Real.sqrt 3 / 2)) ^ d *
              (latticeBallCard d R : ℝ) ^ 2 / (2 : ℝ) ^ (2 * lam)) := by ring
        have heq2 : 3 * ((1 / 2 : ℝ) * (((1 - 5 * η) / (1 + η)) ^ 2 * (Real.sqrt 3 / 2)) ^ d *
            (latticeBallCard d R : ℝ) ^ 2 / (8 * (2 : ℝ) ^ (2 * lam))) =
            (3 / 16 : ℝ) * ((((1 - 5 * η) / (1 + η)) ^ 2 * (Real.sqrt 3 / 2)) ^ d *
              (latticeBallCard d R : ℝ) ^ 2 / (2 : ℝ) ^ (2 * lam)) := by ring
        rw [heq1, heq2]; linarith
      linarith [mul_le_mul_of_nonneg_left hE_lb (by norm_num : (0 : ℝ) ≤ 3)]
    rw [he_eq]
    have hlog_le := div_le_div_of_nonneg_right (Real.log_le_log (by positivity) h3E_lb) hlog2_pos.le
    refine le_trans ?_ hlog_le
    have hlog_lhs : log2 ((1 / 16 : ℝ) * (((1 - 5 * η) / (1 + η)) ^ 2 * (Real.sqrt 3 / 2)) ^ d *
        (latticeBallCard d R : ℝ) ^ 2 / (2 : ℝ) ^ (2 * lam)) =
        2 * log2 (latticeBallCard d R : ℝ) - α * (d : ℝ) - 2 * (lam : ℝ) - 4 +
          2 * (d : ℝ) * log2 ((1 - 5 * η) / (1 + η)) := by
      have h15 : 0 < 1 - 5 * η := by linarith
      have h1p : 0 < 1 + η := by linarith
      have h32 : 0 < Real.sqrt 3 / 2 := by positivity
      have hlog32 : log2 (Real.sqrt 3 / 2) = -α := by
        dsimp [α]; unfold log2
        rw [Real.log_div (Real.sqrt_pos.mpr (by norm_num)).ne' (by norm_num),
          Real.log_sqrt (by norm_num), Real.log_div (by norm_num) (by norm_num),
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        ring
      unfold log2 at hlog32 ⊢
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
        Real.log_mul (by positivity) h32.ne', Real.log_pow,
        show (1 / 16 : ℝ) = ((2 : ℝ) ^ (4 : ℕ))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      field_simp [hlog2_pos.ne']
      have hlog32' : Real.log (Real.sqrt 3 / 2) = -α * Real.log 2 := by
        have := (div_eq_iff hlog2_pos.ne').mp hlog32; linarith
      rw [hlog32']; push_cast; ring
    rw [show Real.log _ / Real.log 2 = log2 _ from rfl, hlog_lhs]
    have hlog_eta : -20 * η ≤ log2 ((1 - 5 * η) / (1 + η)) := by
      have h1 : Real.log (1 + η) ≤ η := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + η)]
      have h2 : -10 * η ≤ Real.log (1 - 5 * η) := by
        have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 - 5 * η))
        rw [Real.log_inv] at hinv
        have h3 : (1 - 5 * η)⁻¹ - 1 ≤ 10 * η := by
          have : (1 - 5 * η)⁻¹ - 1 = 5 * η / (1 - 5 * η) := by field_simp [(by linarith : 1 - 5 * η ≠ 0)]; ring
          rw [this, div_le_iff₀ (by linarith)]; nlinarith
        linarith
      unfold log2
      rw [Real.log_div (by linarith) (by linarith), le_div_iff₀ hlog2_pos]
      have hln2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    have hd_eta : (d : ℝ) * η = (d : ℝ) ^ (3 / 4 : ℝ) := by
      dsimp [η]
      nth_rw 1 [← Real.rpow_one (d : ℝ)]
      rw [← Real.rpow_add (by linarith)]
      norm_num
    nlinarith
  -- Apply Proposition 1 with s = Kmax ≥ 2 and q = 2^(clog 2 (3 * Kmax))
  have hKmax_ge2 : 2 ≤ Kmax := by
    have : 1 ≤ latticeBallCard d R := by
      exact_mod_cast (show (0 : ℝ) < (latticeBallCard d R : ℝ) from hnR_pos)
    dsimp [Kmax]; omega
  let mq : ℕ := Nat.clog 2 (3 * Kmax)
  let q : ℕ := 2 ^ mq
  have hmq1 : 1 ≤ mq := Nat.clog_pos (by decide) (by omega)
  have hq_ge : 3 * Kmax ≤ q := Nat.le_pow_clog (by decide) (3 * Kmax)
  have hq_lt : q < 6 * Kmax := by
    have h1 : 2 ^ (mq - 1) < 3 * Kmax := by
      by_contra hge; push Not at hge
      have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hge
      omega
    have h2 : q = 2 * 2 ^ (mq - 1) := by dsimp [q]; rw [← pow_succ', Nat.sub_add_cancel hmq1]
    omega
  have hq_pp : IsPrimePow q := by rw [isPrimePow_nat_iff]; exact ⟨2, mq, Nat.prime_two, hmq1, rfl⟩
  have hsuppZ_le : (probSupp (μ.map (fun t => t.2.2))).card ≤ Kmax := by
    calc _ ≤ Fintype.card Alph := Finset.card_le_univ _
      _ = Kmax := hcardAlph
  obtain ⟨h, hh_ent, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hprof⟩ :=
    prop_asymmetric_vandermonde_lift μ htri hdetZ hdetY hdetX hcyc_sym.1 Kmax hKmax_ge2
      (fun _ _ => (Finset.card_le_univ _).trans hcardAlph.le)
      (fun _ _ => (Finset.card_le_univ _).trans hcardAlph.le)
      q hq_pp (by linarith [hsuppZ_le, hq_ge])
  have hh_prof : h = profile4 (((Kmax - 1 : ℕ) : ℝ) * log2 (q : ℝ)) (log2 (q : ℝ) - m) m
      p (m - 3 * p + log2 (1 - 1 / (q : ℝ))) := by
    have h1 := hprof hcyc_sym.2
    rw [← hcyc_sym.2] at h1
    have hm_def : shannonEntropy (μ.map (fun t => t.1)) = m := rfl
    have he_def : shannonEntropy μ = e := rfl
    have hp_eq : m + m - e = p := by dsimp [p]; ring
    rw [hm_def, he_def, hp_eq] at h1
    exact h1
  -- Bounds on log₂ n(R), p, m, v - 4 t p
  have hlog_nR_lb : (d : ℝ) * (lam : ℝ) - (1 / 2) * (d : ℝ) * log2 (d : ℝ) - C_b * (d : ℝ) -
      4 * (d : ℝ) ^ (3 / 4 : ℝ) ≤ log2 (latticeBallCard d R : ℝ) := by
    have hbv := hvol_asymp d (by omega) R hR_pos
    have hlogR : log2 R = (lam : ℝ) := by
      dsimp [R]; unfold log2; rw [Real.log_pow, mul_div_cancel_right₀ _ hlog2_pos.ne']
    rw [hlogR] at hbv
    have h1 : log2 ((1 - η) ^ d * ballVol d R) ≤ log2 (latticeBallCard d R : ℝ) :=
      div_le_div_of_nonneg_right (Real.log_le_log (mul_pos (pow_pos h1m1 d) hbv_pos) hnR_ge) hlog2_pos.le
    have h2 : log2 ((1 - η) ^ d * ballVol d R) = (d : ℝ) * log2 (1 - η) + log2 (ballVol d R) := by
      unfold log2; rw [Real.log_mul (pow_pos h1m1 d).ne' hbv_pos.ne', Real.log_pow]; ring
    have h3 : -4 * η ≤ log2 (1 - η) := by
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1m1)
      rw [Real.log_inv] at hinv
      have h4 : (1 - η)⁻¹ - 1 ≤ 2 * η := by
        have : (1 - η)⁻¹ - 1 = η / (1 - η) := by field_simp [h1m1.ne']; ring
        rw [this, div_le_iff₀ h1m1]; nlinarith only [hη_pos, hη_le]
      unfold log2; rw [le_div_iff₀ hlog2_pos]
      have hln2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      nlinarith only [hinv, h4, hlog2_pos, hln2, hη_pos]
    have hd_eta : (d : ℝ) * η = (d : ℝ) ^ (3 / 4 : ℝ) := by
      dsimp [η]
      nth_rw 1 [← Real.rpow_one (d : ℝ)]
      rw [← Real.rpow_add (by linarith only [hdR])]
      norm_num
    rw [h2] at h1
    have hbv1 := (abs_le.mp hbv).1
    have hd_mul : (d : ℝ) * (-4 * η) ≤ (d : ℝ) * log2 (1 - η) :=
      mul_le_mul_of_nonneg_left h3 (by linarith only [hdR])
    linarith only [h1, hd_mul, hd_eta, hbv1]
  have hlog_nR_ub : log2 (latticeBallCard d R : ℝ) ≤
      (d : ℝ) * (lam : ℝ) + C_b * (d : ℝ) + 2 * (d : ℝ) ^ (3 / 4 : ℝ) := by
    have hbv := hvol_asymp d (by omega) R hR_pos
    have hlogR : log2 R = (lam : ℝ) := by
      dsimp [R]; unfold log2; rw [Real.log_pow, mul_div_cancel_right₀ _ hlog2_pos.ne']
    rw [hlogR] at hbv
    have h1 : log2 (latticeBallCard d R : ℝ) ≤ log2 ((1 + η) ^ d * ballVol d R) :=
      div_le_div_of_nonneg_right (Real.log_le_log hnR_pos hnR_le) hlog2_pos.le
    have h2 : log2 ((1 + η) ^ d * ballVol d R) = (d : ℝ) * log2 (1 + η) + log2 (ballVol d R) := by
      unfold log2; rw [Real.log_mul (pow_pos (by linarith only [hη_pos]) d).ne' hbv_pos.ne', Real.log_pow]; ring
    have h3 : log2 (1 + η) ≤ 2 * η := by
      unfold log2; rw [div_le_iff₀ hlog2_pos]
      have h4 := Real.log_le_sub_one_of_pos (by linarith only [hη_pos] : 0 < 1 + η)
      have hln2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      nlinarith only [h4, hln2, hη_pos]
    have hd_eta : (d : ℝ) * η = (d : ℝ) ^ (3 / 4 : ℝ) := by
      dsimp [η]
      nth_rw 1 [← Real.rpow_one (d : ℝ)]
      rw [← Real.rpow_add (by linarith only [hdR])]
      norm_num
    have hlogd_nonneg : 0 ≤ log2 (d : ℝ) := div_nonneg (Real.log_nonneg (by linarith only [hdR])) hlog2_pos.le
    rw [h2] at h1
    have hbv2 := (abs_le.mp hbv).2
    have hd_mul : (d : ℝ) * log2 (1 + η) ≤ (d : ℝ) * (2 * η) :=
      mul_le_mul_of_nonneg_left h3 (by linarith only [hdR])
    have hd_logd_nn : 0 ≤ (1 / 2 : ℝ) * (d : ℝ) * log2 (d : ℝ) := by
      have : (0 : ℝ) ≤ (d : ℝ) := by linarith only [hdR]
      exact mul_nonneg (mul_nonneg (by norm_num) this) hlogd_nonneg
    linarith only [h1, hd_mul, hd_eta, hbv2, hd_logd_nn]
  have hp_ub : p ≤ α * (d : ℝ) + 2 * (lam : ℝ) + 40 * (d : ℝ) ^ (3 / 4 : ℝ) + 8 := by
    have hlogKmax : log2 (Kmax : ℝ) ≤ log2 (latticeBallCard d R : ℝ) + 2 := by
      have : (Kmax : ℝ) = 3 * (latticeBallCard d R : ℝ) := by dsimp [Kmax]; push_cast; ring
      rw [this]; unfold log2; rw [Real.log_mul (by norm_num) hnR_pos.ne']
      have hlog3 : Real.log 3 / Real.log 2 ≤ 2 := by
        rw [div_le_iff₀ hlog2_pos]
        have : Real.log 3 ≤ Real.log ((2 : ℝ) ^ (2 : ℕ)) := Real.log_le_log (by norm_num) (by norm_num)
        rw [Real.log_pow] at this; push_cast at this; linarith only [this]
      linarith only [hlog3, show (Real.log 3 + Real.log (latticeBallCard d R : ℝ)) / Real.log 2 =
        Real.log 3 / Real.log 2 + Real.log (latticeBallCard d R : ℝ) / Real.log 2 by ring]
    dsimp [p]; linarith only [hm_le, hlogKmax, he_ge]
  have hp_nonneg : 0 ≤ p := by
    -- By subadditivity H(X, Z) ≤ H(X) + H(Z), i.e. e ≤ 2m.
    have hsub := EntropyShannon.subadd_row (fun (x : Alph) (z : Alph) => (μ.map (fun t => (t.1, t.2.2))).pmf (x, z))
      (fun x z => (μ.map _).nonneg (x, z))
    have hsum1 : ∑ x : Alph, ∑ z : Alph, (μ.map (fun t => (t.1, t.2.2))).pmf (x, z) = 1 := by
      rw [← Fintype.sum_prod_type']; exact (μ.map _).sum_one
    have hmargX : ∀ x : Alph, ∑ z : Alph, (μ.map (fun t => (t.1, t.2.2))).pmf (x, z) = (μ.map (fun t => t.1)).pmf x := by
      intro x; simp only [ProbDist.map]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single t.2.2]
      · by_cases h1 : t.1 = x <;> simp [h1]
      · intro z _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmargZ : ∀ z : Alph, ∑ x : Alph, (μ.map (fun t => (t.1, t.2.2))).pmf (x, z) = (μ.map (fun t => t.2.2)).pmf z := by
      intro z; simp only [ProbDist.map]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_eq_single t.1]
      · by_cases h1 : t.2.2 = z <;> simp [h1]
      · intro x _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hmargX, hmargZ] at hsub
    rw [(μ.map (fun t => t.1)).sum_one, Real.negMulLog_one, add_zero] at hsub
    have hdiv := div_le_div_of_nonneg_right hsub hlog2_pos.le
    rw [add_div] at hdiv
    have he1 : (∑ x : Alph, ∑ z : Alph, Real.negMulLog ((μ.map (fun t => (t.1, t.2.2))).pmf (x, z))) / Real.log 2 = e := by
      rw [← Fintype.sum_prod_type', ← hdetY, shannonEntropy_eq_ent]; rfl
    have he2 : (∑ x : Alph, Real.negMulLog ((μ.map (fun t => t.1)).pmf x)) / Real.log 2 = m := by
      rw [show m = shannonEntropy (μ.map (fun t => t.1)) from rfl, shannonEntropy_eq_ent]; rfl
    have he3 : (∑ z : Alph, Real.negMulLog ((μ.map (fun t => t.2.2)).pmf z)) / Real.log 2 = m := by
      rw [hcyc_sym.2, shannonEntropy_eq_ent]; rfl
    rw [he1, he2, he3] at hdiv; dsimp [p]; linarith only [hdiv]
  have hm_lb : (d : ℝ) * (lam : ℝ) - (1 / 2) * (d : ℝ) * log2 (d : ℝ) - C_b * (d : ℝ) -
      (α / 2) * (d : ℝ) - (lam : ℝ) - 24 * (d : ℝ) ^ (3 / 4 : ℝ) - 2 ≤ m := by
    have : e ≤ 2 * m := by dsimp [p] at hp_nonneg; linarith only [hp_nonneg]
    linarith only [this, he_ge, hlog_nR_lb]
  have hm_nonneg : 0 ≤ m := by
    unfold m shannonEntropy
    apply Finset.sum_nonneg; intro x _
    unfold negPLogP; split_ifs with h0
    · exact le_rfl
    · push Not at h0
      have hle1 : (μ.map (fun t => t.1)).pmf x ≤ 1 := by
        rw [← (μ.map (fun t => t.1)).sum_one]
        exact Finset.single_le_sum (fun y _ => (μ.map _).nonneg y) (Finset.mem_univ x)
      have hlog0 : log2 ((μ.map (fun t => t.1)).pmf x) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos h0.le hle1) hlog2_pos.le
      nlinarith only [h0, hlog0]
  have hlogKmax_fin : log2 (Kmax : ℝ) ≤ (d : ℝ) * (lam : ℝ) + C_b * (d : ℝ) + 2 * (d : ℝ) ^ (3 / 4 : ℝ) + 2 := by
    have : (Kmax : ℝ) = 3 * (latticeBallCard d R : ℝ) := by dsimp [Kmax]; push_cast; ring
    rw [this]; unfold log2; rw [Real.log_mul (by norm_num) hnR_pos.ne']
    have hlog3 : Real.log 3 / Real.log 2 ≤ 2 := by
      rw [div_le_iff₀ hlog2_pos]
      have h34 : Real.log 3 ≤ Real.log ((2 : ℝ) ^ (2 : ℕ)) := Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h34; push_cast at h34; linarith only [h34]
    have hlog_nR_ub' : Real.log (latticeBallCard d R : ℝ) / Real.log 2 ≤
        (d : ℝ) * (lam : ℝ) + C_b * (d : ℝ) + 2 * (d : ℝ) ^ (3 / 4 : ℝ) := hlog_nR_ub
    linarith only [hlog3, show (Real.log 3 + Real.log (latticeBallCard d R : ℝ)) / Real.log 2 =
      Real.log 3 / Real.log 2 + Real.log (latticeBallCard d R : ℝ) / Real.log 2 by ring, hlog_nR_ub']
  exact ⟨Kmax, q, m, p, h, hKmax_ge2, by omega, by omega, hm_nonneg, hp_nonneg,
    hh_ent, hh_prof, hm_le, hlogKmax_fin, hp_ub, hm_lb⟩

set_option maxHeartbeats 600000 in
/-- Helper: Fixed-distance lattice-ball shell + cyclic symmetrization + Proposition 1 gives
normalized slice points `h_{x_t}(y_t)` with `x_t < 1/t` and `-log₂ y_t ≤ 64 log₂(4/3) ρ² t² + O(t log₂ t)`. -/
lemma exists_lattice_shell_slice_point (ρ : ℝ) (hρ : 1 < ρ) :
    ∃ (C : ℝ) (t₀ : ℝ), 0 < C ∧ 1 ≤ t₀ ∧ ∀ t ≥ t₀,
      ∃ x y : ℝ, 0 < x ∧ x < 1 / t ∧ 0 < y ∧
        InAlmostEntropicCone 4 (hSlice x y) ∧
        -log2 y ≤ 64 * log2 (4 / 3 : ℝ) * ρ ^ 2 * t ^ 2 + C * t * log2 t := by
  classical
  set α : ℝ := (1 / 2 : ℝ) * log2 (4 / 3 : ℝ)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα_pos : 0 < α := by
    dsimp [α]; unfold log2; exact mul_pos (by norm_num) (div_pos (Real.log_pos (by norm_num)) hlog2_pos)
  obtain ⟨C_b, hCb_pos, hvol_asymp⟩ := log2_ballVol_asymp
  -- For any large t, set d = ⌈16 ρ t⌉ and λ = ⌈8 α ρ t⌉, R = 2^λ.
  -- Let's prove there exists t₀ ≥ 16 such that for all t ≥ t₀, all conditions hold!
  -- Key inequalities for d = ⌈16 ρ t⌉, λ = ⌈8 α ρ t⌉, R = 2^λ:
  -- 1. d ≥ 256, λ ≥ 16
  -- 2. √d ≤ 2 η R (since R = 2^λ grows exponentially in t while √d / η = d^(3/4) grows polynomially!)
  -- 3. n(r₁) ≥ b(r₁ - √d/2) ≥ b(R) * (1 - 5η)^d, n(r₂) ≥ b(r₂ - √d/2) ≥ b(R) * (√3/2)^d * (1 - 5η)^d
  -- 4. n(R) ≤ b(R + √d/2) ≤ b(R) * (1 + η)^d
  -- 5. Hence log₂ N_pairs ≥ 2 log₂ n(R) - α d - O(d^(3/4))
  -- 6. By pigeonhole on ‖x - y‖^2 ∈ {0, ..., 4 R^2}, |E_{w₀}| ≥ N_pairs / (4 R^2 + 1)
  --    so log₂ |E_{w₀}| ≥ 2 log₂ n(R) - α d - 2 λ - O(d^(3/4))
  -- 7. Cyclic tagging with J₀ ∈ Fin 3 gives H(X)=H(Y)=H(Z)=m, e = log₂ 3 + log₂ |E_{w₀}|,
  --    p = 2m - e ≤ α d + 2 λ + O(d^(3/4)), m ≥ d λ - O(d log₂ d).
  -- 8. Then m - (4t + 3) p - 1 ≥ 128 α ρ (ρ - 1) t^2 - O(t^(7/4)) > 0 for t ≥ t₀!
  -- 9. Proposition 1 gives profile with v > 4 t p ≥ 0, scaling by 1/(2f) + padding gives h_{x_t}(y_t)!
  -- First, bound (1 - 5η)^d / (1 + η)^d: since log(1 - 5η) ≥ -10η (for 5η ≤ 1/2) and log(1 + η) ≤ η,
  -- log₂((1 - 5η) / (1 + η)) ≥ -11η / log 2 ≥ -20 η, so d * log₂(...) ≥ -20 d^(3/4)!
  -- And 1 - 3/(4√d) ≥ 1/2 for d ≥ 256.
  -- Let's pick C₀ large enough and prove the existential t₀ cleanly!
  have h128 : 0 < 128 * α * ρ * (ρ - 1) := by
    have : 0 < ρ - 1 := by linarith
    positivity
  -- Choose t₀ large enough so that:
  -- (a) 16 ρ t ≥ 10000 (so η = d^(-1/4) ≤ 1/10, 5η ≤ 1/2)
  -- (b) 2^λ ≥ 2 * d (so √d ≤ η * R / 2, r₁ - √d/2 ≥ (1-5η)R, r₂ - √d/2 ≥ (1-5η)(√3/2)R, R + √d/2 ≤ (1+η)R)
  -- (c) 128 α ρ (ρ - 1) t^2 dominates all O(t^(7/4)) and O(t log₂ t) error terms!
  -- To prove (b) & (c) cleanly without messy manual arithmetic, use Filter.Eventually on `atTop : Filter ℝ`!
  have hd_tendsto : Tendsto (fun t : ℝ => (Nat.ceil (16 * ρ * t) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_ceil_atTop.comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < 16 * ρ)))
  have hlam_tendsto : Tendsto (fun t : ℝ => (Nat.ceil (8 * α * ρ * t) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_ceil_atTop.comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < 8 * α * ρ)))
  -- Show eventually 2^(⌈8αρt⌉) ≥ 2 * (⌈16ρt⌉)^2
  have hexp_dom : ∀ᶠ t : ℝ in atTop,
      2 * ((Nat.ceil (16 * ρ * t) : ℝ) ^ 2) ≤ (2 : ℝ) ^ (Nat.ceil (8 * α * ρ * t)) := by
    have h1 : Tendsto (fun t : ℝ => (16 * ρ * t + 1) ^ 2 / (2 : ℝ) ^ (8 * α * ρ * t)) atTop (𝓝 0) := by
      have ha : 0 < 8 * α * ρ * Real.log 2 := by positivity
      have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
      have h3 : Tendsto (fun t : ℝ => (8 * α * ρ * Real.log 2 * t) ^ 2 * Real.exp (-(8 * α * ρ * Real.log 2 * t)))
          atTop (𝓝 0) := h2.comp (tendsto_id.const_mul_atTop ha)
      have h4 : Tendsto (fun t : ℝ => t ^ 2 / (2 : ℝ) ^ (8 * α * ρ * t)) atTop (𝓝 0) := by
        have hscaled := h3.const_mul ((8 * α * ρ * Real.log 2) ^ 2)⁻¹
        rw [mul_zero] at hscaled
        refine hscaled.congr' (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv, ← Real.exp_neg]
          have hne : (8 * α * ρ * Real.log 2) ^ 2 ≠ 0 := by positivity
          have : -(Real.log 2 * (8 * α * ρ * t)) = -(8 * α * ρ * Real.log 2 * t) := by ring
          rw [this]; field_simp [hne])
      have h5 : Tendsto (fun t : ℝ => (16 * ρ + 1 / t) ^ 2 * (t ^ 2 / (2 : ℝ) ^ (8 * α * ρ * t))) atTop (𝓝 0) := by
        have hc : Tendsto (fun t : ℝ => (16 * ρ + 1 / t) ^ 2) atTop (𝓝 ((16 * ρ + 0) ^ 2)) :=
          (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).pow 2
        simpa using hc.mul h4
      refine h5.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        field_simp [ht.ne'])
    filter_upwards [h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop (1 : ℝ)] with t ht h1t
    have hd_le : (Nat.ceil (16 * ρ * t) : ℝ) ≤ 16 * ρ * t + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hlam_ge : 8 * α * ρ * t ≤ (Nat.ceil (8 * α * ρ * t) : ℝ) := Nat.le_ceil _
    have hpow_ge : (2 : ℝ) ^ (8 * α * ρ * t) ≤ (2 : ℝ) ^ (Nat.ceil (8 * α * ρ * t)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hlam_ge
    have hsq_le : (Nat.ceil (16 * ρ * t) : ℝ) ^ 2 ≤ (16 * ρ * t + 1) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le 2
    have hdiv := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (8 * α * ρ * t))).mp ht
    nlinarith
  -- Show eventually the main quadratic margin beats all lower-order terms!
  -- Specifically, with K_err := 40 * (16 * ρ + 1) + C_b * (16 * ρ + 1) + 1000,
  -- we need: (128 α ρ (ρ - 1)) t^2 > K_err * t^(7/4) + K_err * t * log2 t + K_err * t + K_err
  let K_err : ℝ := 500 * (16 * ρ + 8 * α * ρ + C_b + 10) ^ 2
  have hquad_dom : ∀ᶠ t : ℝ in atTop,
      K_err * t ^ (7 / 4 : ℝ) + K_err * t * log2 t + K_err * t + K_err + 10 ≤
        128 * α * ρ * (ρ - 1) * t ^ 2 := by
    have h1 : Tendsto (fun t : ℝ => t ^ (7 / 4 : ℝ) / t ^ 2) atTop (𝓝 0) := by
      have : Tendsto (fun t : ℝ => t ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      refine this.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [← Real.rpow_natCast t 2, ← Real.rpow_sub ht]; norm_num)
    have h2 : Tendsto (fun t : ℝ => (t * log2 t) / t ^ 2) atTop (𝓝 0) := by
      have hlog := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hscaled := hlog.div_const (Real.log 2)
      rw [zero_div] at hscaled
      refine hscaled.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        unfold log2; field_simp [ht.ne', hlog2_pos.ne']; ring)
    have h3 : Tendsto (fun t : ℝ => t / t ^ 2) atTop (𝓝 0) := by
      refine ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        simp only [id_eq]
        rw [div_eq_div_iff ht.ne' (pow_ne_zero 2 ht.ne')]; ring)
    have h4 : Tendsto (fun t : ℝ => (K_err + 10) / t ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
    have hsum : Tendsto (fun t : ℝ =>
        K_err * (t ^ (7 / 4 : ℝ) / t ^ 2) + K_err * ((t * log2 t) / t ^ 2) +
          K_err * (t / t ^ 2) + (K_err + 10) / t ^ 2) atTop (𝓝 0) := by
      simpa using (((h1.const_mul K_err).add (h2.const_mul K_err)).add (h3.const_mul K_err)).add h4
    filter_upwards [hsum.eventually (gt_mem_nhds h128), eventually_gt_atTop (1 : ℝ)] with t ht h1t
    have ht2 : 0 < t ^ 2 := by positivity
    have hmul : K_err * t ^ (7 / 4 : ℝ) + K_err * t * log2 t + K_err * t + K_err + 10 <
        128 * α * ρ * (ρ - 1) * t ^ 2 := by
      have hdiv : (K_err * t ^ (7 / 4 : ℝ) + K_err * t * log2 t + K_err * t + K_err + 10) / t ^ 2 <
          128 * α * ρ * (ρ - 1) := by
        calc (K_err * t ^ (7 / 4 : ℝ) + K_err * t * log2 t + K_err * t + K_err + 10) / t ^ 2
            = K_err * (t ^ (7 / 4 : ℝ) / t ^ 2) + K_err * ((t * log2 t) / t ^ 2) +
                K_err * (t / t ^ 2) + (K_err + 10) / t ^ 2 := by ring
          _ < 128 * α * ρ * (ρ - 1) := ht
      exact (div_lt_iff₀ ht2).mp hdiv
    linarith
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp
    ((hd_tendsto.eventually_ge_atTop (10000 : ℝ)).and
      ((hlam_tendsto.eventually_ge_atTop (16 : ℝ)).and
        (hexp_dom.and (hquad_dom.and (eventually_ge_atTop (max 16 (1 / (α * ρ))))))))
  refine ⟨64 * (16 * ρ + 8 * α * ρ + C_b + 10) ^ 2, max t₀ 16, by positivity, by linarith [le_max_right t₀ 16], ?_⟩
  intro t ht
  have ht_ge : t₀ ≤ t := le_trans (le_max_left t₀ 16) ht
  have ht16 : 16 ≤ t := le_trans (le_max_right t₀ 16) ht
  obtain ⟨hd_big, hlam_big, hexp_d, hquad_d, ht_max⟩ := ht₀ t ht_ge
  set d : ℕ := Nat.ceil (16 * ρ * t)
  set lam : ℕ := Nat.ceil (8 * α * ρ * t)
  have hd_ge : 10000 ≤ d := by exact_mod_cast hd_big
  have hlam_ge : 16 ≤ lam := by exact_mod_cast hlam_big
  have hdR : (10000 : ℝ) ≤ (d : ℝ) := hd_big
  obtain ⟨Kmax, q, m, p, h, hKmax_ge2, hKmax_le_q, hq_le_8Kmax, hm_nonneg, hp_nonneg,
      hh_ent, hh_prof, hm_le, hlogKmax, hp_ub, hm_lb⟩ :=
    exists_lattice_shell_profile d lam hd_ge hlam_ge hexp_d C_b hCb_pos hvol_asymp
  change p ≤ α * (d : ℝ) + 2 * (lam : ℝ) + 40 * (d : ℝ) ^ (3 / 4 : ℝ) + 8 at hp_ub
  change (d : ℝ) * (lam : ℝ) - (1 / 2) * (d : ℝ) * log2 (d : ℝ) - C_b * (d : ℝ) -
      (α / 2) * (d : ℝ) - (lam : ℝ) - 24 * (d : ℝ) ^ (3 / 4 : ℝ) - 2 ≤ m at hm_lb
  -- Show v - 4 t p ≥ 1 using hquad_d!
  set v : ℝ := m - 3 * p + log2 (1 - 1 / (q : ℝ))
  have hlog1mq : -1 ≤ log2 (1 - 1 / (q : ℝ)) := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
    have h12 : (1 / 2 : ℝ) ≤ 1 - 1 / (q : ℝ) := by
      have : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
      linarith only [this]
    have h1 := div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) h12) hlog2_pos.le
    have h2 : Real.log (1 / 2 : ℝ) / Real.log 2 = -1 := by
      rw [one_div, Real.log_inv, neg_div, div_self hlog2_pos.ne']
    unfold log2; linarith only [h1, h2]
  have hαρ : 0 < α * ρ := mul_pos hα_pos (by linarith only [hρ])
  let B : ℝ := 16 * ρ + 8 * α * ρ + C_b + 10
  have hB_ge : (26 : ℝ) ≤ B := by dsimp [B]; linarith only [hρ, hαρ, hCb_pos]
  have hB_pos : 0 < B := by linarith only [hB_ge]
  have hB_le_sq : B ≤ B ^ 2 := by nlinarith only [hB_ge]
  have h16_le_B : 16 * ρ + 1 ≤ B := by dsimp [B]; linarith only [hαρ, hCb_pos]
  have h8_le_B : 8 * α * ρ + 1 ≤ B := by dsimp [B]; linarith only [hρ, hCb_pos]
  have hCb_le_B : C_b ≤ B := by dsimp [B]; linarith only [hρ, hαρ]
  have hα_le_B : α ≤ B := by
    have : α ≤ α * ρ := by nlinarith only [hα_pos, hρ]
    dsimp [B]; linarith only [this, hαρ, hρ, hCb_pos]
  have hKerr_eq : K_err = 500 * B ^ 2 := rfl
  have hd_ge_t : 16 * ρ * t ≤ (d : ℝ) := Nat.le_ceil _
  have hd_le_t : (d : ℝ) ≤ 16 * ρ * t + 1 := (Nat.ceil_lt_add_one (by nlinarith only [hρ, ht16] : 0 ≤ 16 * ρ * t)).le
  have hlam_ge_t : 8 * α * ρ * t ≤ (lam : ℝ) := Nat.le_ceil _
  have hlam_le_t : (lam : ℝ) ≤ 8 * α * ρ * t + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hα_pos.le) (by linarith only [hρ])) (by linarith only [ht16]))).le
  have hd_le_mul : (d : ℝ) ≤ (16 * ρ + 1) * t := by nlinarith only [hd_le_t, ht16]
  have hd34_le : (d : ℝ) ^ (3 / 4 : ℝ) ≤ (16 * ρ + 1) * t ^ (3 / 4 : ℝ) := by
    calc (d : ℝ) ^ (3 / 4 : ℝ)
        ≤ ((16 * ρ + 1) * t) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by linarith only [hdR]) hd_le_mul (by norm_num)
      _ = (16 * ρ + 1) ^ (3 / 4 : ℝ) * t ^ (3 / 4 : ℝ) :=
          Real.mul_rpow (by linarith only [hρ]) (by linarith only [ht16])
      _ ≤ (16 * ρ + 1) * t ^ (3 / 4 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith only [ht16]) _)
          conv_rhs => rw [← Real.rpow_one (16 * ρ + 1)]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hρ]) (by norm_num)
  have hlogd_le : log2 (d : ℝ) ≤ log2 t + (16 * ρ + 1) := by
    have h2 : log2 (d : ℝ) ≤ log2 ((16 * ρ + 1) * t) :=
      div_le_div_of_nonneg_right (Real.log_le_log (by linarith only [hdR]) hd_le_mul) hlog2_pos.le
    have h3 : log2 ((16 * ρ + 1) * t) = log2 (16 * ρ + 1) + log2 t := by
      unfold log2; rw [Real.log_mul (by linarith only [hρ]) (by linarith only [ht16])]; ring
    have h4 : log2 (16 * ρ + 1) ≤ 16 * ρ + 1 := by
      unfold log2; rw [div_le_iff₀ hlog2_pos]
      have hlg := Real.log_le_sub_one_of_pos (by linarith only [hρ] : 0 < (16 * ρ + 1) / 2)
      rw [Real.log_div (by linarith only [hρ]) (by norm_num)] at hlg
      have hln2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hln2u : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [this]
      nlinarith only [hlg, hln2, hln2u, hρ]
    linarith only [h2, h3, h4]
  have hv_gt : 1 ≤ v - 4 * t * p := by
    have hdl : 128 * α * ρ ^ 2 * t ^ 2 ≤ (d : ℝ) * (lam : ℝ) := by
      have h1 := mul_le_mul hd_ge_t hlam_ge_t
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hα_pos.le) (by linarith only [hρ])) (by linarith only [ht16]))
        (by linarith only [hdR])
      linarith only [h1, show (16 * ρ * t) * (8 * α * ρ * t) = 128 * α * ρ ^ 2 * t ^ 2 by ring]
    have h4tp : (4 * t + 3) * p ≤ 128 * α * ρ * t ^ 2 +
        K_err * t ^ (7 / 4 : ℝ) / 2 + K_err * t / 2 + K_err / 2 := by
      have h1 : α * (d : ℝ) + 2 * (lam : ℝ) ≤ 32 * α * ρ * t + (α + 2) := by
        have h1a := mul_le_mul_of_nonneg_left hd_le_t hα_pos.le
        linarith only [h1a, hlam_le_t]
      have h2 : p ≤ 32 * α * ρ * t + 40 * (16 * ρ + 1) * t ^ (3 / 4 : ℝ) + (α + 10) := by
        linarith only [hp_ub, h1, hd34_le]
      have ht34 : t * t ^ (3 / 4 : ℝ) = t ^ (7 / 4 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one t]
        rw [← Real.rpow_add (by linarith only [ht16])]; norm_num
      have ht34_le : t ^ (3 / 4 : ℝ) ≤ t := by
        conv_rhs => rw [← Real.rpow_one t]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [ht16]) (by norm_num)
      have hK_big : 160 * (16 * ρ + 1) ≤ K_err / 2 := by
        rw [hKerr_eq]; linarith only [h16_le_B, hB_le_sq, hB_ge]
      have hK_big2 : 96 * α * ρ + 4 * (α + 10) + 120 * (16 * ρ + 1) ≤ K_err / 2 := by
        rw [hKerr_eq]; linarith only [h8_le_B, hα_le_B, h16_le_B, hB_le_sq, hB_ge]
      have hK_big3 : 3 * (α + 10) ≤ K_err / 2 := by
        rw [hKerr_eq]; linarith only [hα_le_B, hB_le_sq, hB_ge]
      have hmul := mul_le_mul_of_nonneg_left h2 (by linarith only [ht16] : 0 ≤ 4 * t + 3)
      have hexp : (4 * t + 3) * (32 * α * ρ * t + 40 * (16 * ρ + 1) * t ^ (3 / 4 : ℝ) + (α + 10)) =
          128 * α * ρ * t ^ 2 + 160 * (16 * ρ + 1) * (t * t ^ (3 / 4 : ℝ)) +
            (96 * α * ρ + 4 * (α + 10)) * t + 120 * (16 * ρ + 1) * t ^ (3 / 4 : ℝ) + 3 * (α + 10) := by ring
      rw [hexp, ht34] at hmul
      have ht74_nn : 0 ≤ t ^ (7 / 4 : ℝ) := Real.rpow_nonneg (by linarith only [ht16]) _
      have ha1 : 160 * (16 * ρ + 1) * t ^ (7 / 4 : ℝ) ≤ (K_err / 2) * t ^ (7 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right hK_big ht74_nn
      have ha2 : 120 * (16 * ρ + 1) * t ^ (3 / 4 : ℝ) ≤ 120 * (16 * ρ + 1) * t :=
        mul_le_mul_of_nonneg_left ht34_le (by linarith only [hρ])
      have ha3 : (96 * α * ρ + 4 * (α + 10) + 120 * (16 * ρ + 1)) * t ≤ (K_err / 2) * t :=
        mul_le_mul_of_nonneg_right hK_big2 (by linarith only [ht16])
      linarith only [hmul, ha1, ha2, ha3, hK_big3]
    have hm_err : (1 / 2) * (d : ℝ) * log2 (d : ℝ) + C_b * (d : ℝ) +
        (α / 2) * (d : ℝ) + (lam : ℝ) + 24 * (d : ℝ) ^ (3 / 4 : ℝ) + 2 ≤
        K_err * t * log2 t + K_err * t ^ (7 / 4 : ℝ) / 2 + K_err * t / 2 + K_err / 2 := by
      have ht34_le : t ^ (3 / 4 : ℝ) ≤ t := by
        conv_rhs => rw [← Real.rpow_one t]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [ht16]) (by norm_num)
      have hlogt_ge : 1 ≤ log2 t := by
        unfold log2; rw [le_div_iff₀ hlog2_pos, one_mul]
        exact Real.log_le_log (by norm_num) (by linarith only [ht16])
      have hlam_le2 : (lam : ℝ) ≤ (8 * α * ρ + 1) * t := by nlinarith only [hlam_le_t, ht16]
      have h1 : (1 / 2) * (d : ℝ) * log2 (d : ℝ) ≤
          (1 / 2) * ((16 * ρ + 1) * t) * (log2 t + (16 * ρ + 1)) := by
        apply mul_le_mul (by linarith only [hd_le_mul]) hlogd_le
          (div_nonneg (Real.log_nonneg (by linarith only [hdR])) hlog2_pos.le)
          (mul_nonneg (by norm_num) (mul_nonneg (by linarith only [hρ]) (by linarith only [ht16])))
      have hK1 : (1 / 2) * (16 * ρ + 1) ≤ K_err := by
        rw [hKerr_eq]; linarith only [h16_le_B, hB_le_sq, hB_ge]
      have hK2 : (1 / 2) * (16 * ρ + 1) ^ 2 + (C_b + α / 2 + 24) * (16 * ρ + 1) + (8 * α * ρ + 1) ≤ K_err / 2 := by
        rw [hKerr_eq]
        have hs1 : (16 * ρ + 1) ^ 2 ≤ B ^ 2 := by nlinarith only [h16_le_B, hρ]
        have hs2 : (C_b + α / 2 + 24) * (16 * ρ + 1) ≤ (3 * B) * B := by
          apply mul_le_mul (by linarith only [hCb_le_B, hα_le_B, hB_ge]) h16_le_B
            (by linarith only [hρ]) (by linarith only [hB_pos])
        nlinarith only [hs1, hs2, h8_le_B, hB_le_sq, hB_ge]
      have hK3 : (2 : ℝ) ≤ K_err / 2 := by
        rw [hKerr_eq]; linarith only [hB_le_sq, hB_ge]
      have hb1 : (1 / 2) * (16 * ρ + 1) * (t * log2 t) ≤ K_err * (t * log2 t) :=
        mul_le_mul_of_nonneg_right hK1 (mul_nonneg (by linarith only [ht16]) (by linarith only [hlogt_ge]))
      have hb2 : (C_b + α / 2) * (d : ℝ) ≤ (C_b + α / 2) * ((16 * ρ + 1) * t) :=
        mul_le_mul_of_nonneg_left hd_le_mul (by linarith only [hCb_pos, hα_pos])
      have hb3 : 24 * (d : ℝ) ^ (3 / 4 : ℝ) ≤ 24 * (16 * ρ + 1) * t := by
        have := mul_le_mul_of_nonneg_left ht34_le (by linarith only [hρ] : 0 ≤ 24 * (16 * ρ + 1))
        linarith only [this, hd34_le]
      have hb4 : ((1 / 2) * (16 * ρ + 1) ^ 2 + (C_b + α / 2 + 24) * (16 * ρ + 1) + (8 * α * ρ + 1)) * t ≤
          (K_err / 2) * t :=
        mul_le_mul_of_nonneg_right hK2 (by linarith only [ht16])
      have ht74_nn : 0 ≤ K_err * t ^ (7 / 4 : ℝ) / 2 := by
        have hKnn : 0 ≤ K_err := by linarith only [hK3]
        exact div_nonneg (mul_nonneg hKnn (Real.rpow_nonneg (by linarith only [ht16]) _)) (by norm_num)
      linarith only [h1, hb1, hb2, hb3, hb4, hlam_le2, hK3, ht74_nn]
    dsimp [v]
    linarith only [hm_lb, hdl, h4tp, hm_err, hlog1mq, hquad_d]
  have hv_pos : 1 ≤ v := by linarith only [hv_gt, mul_nonneg (by linarith only [ht16] : (0 : ℝ) ≤ 4 * t) hp_nonneg]
  have hp_pos : 0 < p := by
    by_contra hp0
    have hp_eq0 : p = 0 := le_antisymm (not_lt.mp hp0) hp_nonneg
    have hP0 : P4 h = 0 := by rw [hh_prof, (profile4_identities ..).2.2.2.2.1, hp_eq0, mul_zero]
    have hV0 := (lemma_dfz_symmetrized h (isEntropicVector_imp_inAlmostEntropicCone hh_ent)).2.2 hP0
    rw [hh_prof, (profile4_identities ..).2.2.2.2.2] at hV0
    linarith only [hV0, hv_pos]
  -- Scale by 1 / (2 f) and pad l, m to 1 to obtain hSlice x_t y_t ∈ cl(Γ*_4)!
  set Q : ℝ := log2 (q : ℝ)
  set f : ℝ := ((Kmax - 1 : ℕ) : ℝ) * Q
  have hQ_pos : 0 < Q := by
    unfold Q log2; exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < q))) hlog2_pos
  have hf_ge_Q : Q ≤ f := by
    have : (1 : ℝ) ≤ ((Kmax - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Kmax - 1)
    dsimp [f]; nlinarith only [this, hQ_pos]
  have hf_pos : 0 < f := lt_of_lt_of_le hQ_pos hf_ge_Q
  have hm_le_Q : m ≤ Q := by
    have h1 : log2 (Kmax : ℝ) ≤ Q := by
      unfold Q log2
      exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast (by omega : 0 < Kmax))
        (by exact_mod_cast (by omega : Kmax ≤ q))) hlog2_pos.le
    exact hm_le.trans h1
  let c_scale : ℝ := 1 / (2 * f)
  let c_l : ℝ := 1 - (Q - m) / (2 * f)
  let c_m : ℝ := 1 - m / (2 * f)
  have hcl_nn : 0 ≤ c_l := by
    dsimp [c_l]; rw [sub_nonneg, div_le_one (by linarith only [hf_pos])]; linarith only [hf_ge_Q, hm_nonneg, hQ_pos]
  have hcm_nn : 0 ≤ c_m := by
    dsimp [c_m]; rw [sub_nonneg, div_le_one (by linarith only [hf_pos])]; linarith only [hf_ge_Q, hm_le_Q, hQ_pos]
  let x_t : ℝ := 4 * p / v
  let y_t : ℝ := v / (2 * f)
  have hslice_mem : InAlmostEntropicCone 4 (hSlice x_t y_t) := by
    have hcomb := inAlmostEntropicCone_add
      (inAlmostEntropicCone_add
        (inAlmostEntropicCone_smul (div_nonneg zero_le_one (by linarith only [hf_pos]) : 0 ≤ c_scale)
          (isEntropicVector_imp_inAlmostEntropicCone hh_ent))
        (inAlmostEntropicCone_smul hcl_nn (isEntropicVector_imp_inAlmostEntropicCone fixture_01000_mem)))
      (inAlmostEntropicCone_smul hcm_nn (isEntropicVector_imp_inAlmostEntropicCone fixture_00100_mem))
    have heq : c_scale • h + c_l • profile4 0 1 0 0 0 + c_m • profile4 0 0 1 0 0 = hSlice x_t y_t := by
      rw [hh_prof, profile4_smul, profile4_smul, profile4_smul, profile4_add, profile4_add]
      unfold hSlice
      have hv_ne : v ≠ 0 := by linarith only [hv_pos]
      congr 1
      · dsimp [c_scale]; field_simp [hf_pos.ne']; ring
      · dsimp [c_scale, c_l]; field_simp [hf_pos.ne']; ring
      · dsimp [c_scale, c_m]; field_simp [hf_pos.ne']; ring
      · dsimp [c_scale, x_t, y_t]; field_simp [hf_pos.ne', hv_ne]; ring
      · dsimp [c_scale, y_t]; field_simp [hf_pos.ne']; ring
    rwa [heq] at hcomb
  -- Bound -log₂ y_t ≤ 64 log₂(4/3) ρ² t² + C * t * log₂ t
  refine ⟨x_t, y_t, div_pos (by linarith only [hp_pos]) (by linarith only [hv_pos]), ?_,
    div_pos (by linarith only [hv_pos]) (by linarith only [hf_pos]), hslice_mem, ?_⟩
  · -- x_t = 4 p / v < 1 / t
    dsimp [x_t]
    rw [div_lt_div_iff₀ (by linarith only [hv_pos]) (by linarith only [ht16])]; linarith only [hv_gt]
  · -- -log₂ y_t = log₂ (2 f / v) ≤ log₂ (2 Kmax Q) ≤ d lam + O(t log₂ t)
    have hneg_yt : -log2 y_t ≤ log2 (2 * (Kmax : ℝ) * Q) := by
      have h1 : (2 * f) / v ≤ 2 * (Kmax : ℝ) * Q := by
        have hf_le : f ≤ (Kmax : ℝ) * Q := by
          dsimp [f]
          have hkm : ((Kmax - 1 : ℕ) : ℝ) ≤ (Kmax : ℝ) := by exact_mod_cast Nat.sub_le Kmax 1
          exact mul_le_mul_of_nonneg_right hkm hQ_pos.le
        calc (2 * f) / v ≤ 2 * f := div_le_self (by linarith only [hf_pos]) hv_pos
          _ ≤ 2 * (Kmax : ℝ) * Q := by linarith only [hf_le]
      have h2 : log2 ((2 * f) / v) = -log2 y_t := by
        dsimp [y_t]; unfold log2; rw [Real.log_div (by linarith only [hf_pos]) (by linarith only [hv_pos]),
          Real.log_div (by linarith only [hv_pos]) (by linarith only [hf_pos])]; ring
      rw [← h2]
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (div_pos (by linarith only [hf_pos]) (by linarith only [hv_pos])) h1) hlog2_pos.le
    refine hneg_yt.trans ?_
    have hKmax_ne : (Kmax : ℝ) ≠ 0 := by exact_mod_cast (by omega : Kmax ≠ 0)
    have hQ_ub : Q ≤ (d : ℝ) * (lam : ℝ) + C_b * (d : ℝ) + 2 * (d : ℝ) ^ (3 / 4 : ℝ) + 5 := by
      have hq_le' : (q : ℝ) ≤ 8 * (Kmax : ℝ) := by exact_mod_cast (by omega : q ≤ 8 * Kmax)
      have h1 : Q ≤ log2 (8 * (Kmax : ℝ)) :=
        div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast (by omega : 0 < q)) hq_le') hlog2_pos.le
      have h2 : log2 (8 * (Kmax : ℝ)) = 3 + log2 (Kmax : ℝ) := by
        unfold log2; rw [Real.log_mul (by norm_num) hKmax_ne,
          show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
        field_simp [hlog2_pos.ne']; ring
      linarith only [h1, h2, hlogKmax]
    have hlog_prod : log2 (2 * (Kmax : ℝ) * Q) = 1 + log2 (Kmax : ℝ) + log2 Q := by
      unfold log2
      rw [Real.log_mul (mul_ne_zero (by norm_num) hKmax_ne) hQ_pos.ne', Real.log_mul (by norm_num) hKmax_ne]
      field_simp [hlog2_pos.ne']
    rw [hlog_prod]
    have hlogQ_le : log2 Q ≤ 2 * log2 t + B ^ 2 := by
      have hQ_poly : Q ≤ B ^ 2 * t ^ 2 := by
        have ht34_le : t ^ (3 / 4 : ℝ) ≤ t := by
          conv_rhs => rw [← Real.rpow_one t]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith only [ht16]) (by norm_num)
        have hlam_le2 : (lam : ℝ) ≤ (8 * α * ρ + 1) * t := by nlinarith only [hlam_le_t, ht16]
        have hdl_le : (d : ℝ) * (lam : ℝ) ≤ (16 * ρ + 1) * (8 * α * ρ + 1) * t ^ 2 := by
          have := mul_le_mul hd_le_mul hlam_le2 (Nat.cast_nonneg lam)
            (mul_nonneg (by linarith only [hρ]) (by linarith only [ht16]))
          linarith only [this, show (16 * ρ + 1) * t * ((8 * α * ρ + 1) * t) = (16 * ρ + 1) * (8 * α * ρ + 1) * t ^ 2 by ring]
        have hCbd : C_b * (d : ℝ) ≤ C_b * (16 * ρ + 1) * t ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hd_le_mul hCb_pos.le
          have h2 : t ≤ t ^ 2 := by nlinarith only [ht16]
          have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hCb_pos.le (by linarith only [hρ] : 0 ≤ 16 * ρ + 1))
          linarith only [h1, h3]
        have h2d34 : 2 * (d : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * (16 * ρ + 1) * t ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left ht34_le (by linarith only [hρ] : 0 ≤ 2 * (16 * ρ + 1))
          have h2 : t ≤ t ^ 2 := by nlinarith only [ht16]
          have h3 := mul_le_mul_of_nonneg_left h2 (by linarith only [hρ] : 0 ≤ 2 * (16 * ρ + 1))
          linarith only [hd34_le, h1, h3]
        have hcoeff : (16 * ρ + 1) * (8 * α * ρ + 1) + C_b * (16 * ρ + 1) + 2 * (16 * ρ + 1) + 5 ≤
            B ^ 2 := by
          have hs1 : (16 * ρ + 1) * (8 * α * ρ + 1) ≤ (16 * ρ + 1) * (8 * α * ρ + 1) := le_rfl
          have hB_exp : B ^ 2 = (16 * ρ + 8 * α * ρ + C_b + 10) ^ 2 := rfl
          have h1 : (16 * ρ + 1) * (8 * α * ρ + 1 + C_b + 2) + 5 ≤
              (16 * ρ + 1) * (8 * α * ρ + C_b + 9) + 5 := by
            have := mul_le_mul_of_nonneg_left (by linarith only : 8 * α * ρ + 1 + C_b + 2 ≤ 8 * α * ρ + C_b + 9)
              (by linarith only [hρ] : 0 ≤ 16 * ρ + 1)
            linarith only [this]
          have h2 : (16 * ρ + 1) * (8 * α * ρ + C_b + 9) ≤ (16 * ρ + 1 + (8 * α * ρ + C_b + 9)) ^ 2 / 4 := by
            have hsq : 0 ≤ ((16 * ρ + 1) - (8 * α * ρ + C_b + 9)) ^ 2 := sq_nonneg _
            have hid : (16 * ρ + 1 + (8 * α * ρ + C_b + 9)) ^ 2 / 4 - (16 * ρ + 1) * (8 * α * ρ + C_b + 9) =
                ((16 * ρ + 1) - (8 * α * ρ + C_b + 9)) ^ 2 / 4 := by ring
            linarith only [hsq, hid]
          have h3 : 16 * ρ + 1 + (8 * α * ρ + C_b + 9) = B := by dsimp [B]; ring
          rw [h3] at h2
          have h4 : (5 : ℝ) ≤ (3 / 4 : ℝ) * B ^ 2 := by nlinarith only [hB_ge]
          linarith only [h1, h2, h4, show (16 * ρ + 1) * (8 * α * ρ + 1) + C_b * (16 * ρ + 1) + 2 * (16 * ρ + 1) =
            (16 * ρ + 1) * (8 * α * ρ + 1 + C_b + 2) by ring]
        have h5 : (5 : ℝ) ≤ 5 * t ^ 2 := by nlinarith only [ht16]
        have hmul := mul_le_mul_of_nonneg_right hcoeff (by nlinarith only [ht16] : 0 ≤ t ^ 2)
        linarith only [hQ_ub, hdl_le, hCbd, h2d34, h5, hmul]
      have h1 : log2 Q ≤ log2 (B ^ 2 * t ^ 2) :=
        div_le_div_of_nonneg_right (Real.log_le_log hQ_pos hQ_poly) hlog2_pos.le
      have h2 : log2 (B ^ 2 * t ^ 2) = log2 (B ^ 2) + 2 * log2 t := by
        unfold log2; rw [Real.log_mul (pow_pos hB_pos 2).ne' (pow_pos (by linarith only [ht16]) 2).ne',
          Real.log_pow, Real.log_pow]
        push_cast; ring
      have h3 : log2 (B ^ 2) ≤ B ^ 2 := by
        unfold log2; rw [div_le_iff₀ hlog2_pos]
        have hB2_ge : (2 : ℝ) ≤ B ^ 2 := by nlinarith only [hB_ge]
        have hlg := Real.log_le_sub_one_of_pos (by linarith only [hB2_ge] : 0 < B ^ 2 / 2)
        rw [Real.log_div (by linarith only [hB2_ge]) (by norm_num)] at hlg
        have hln2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
        have hln2u : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [this]
        nlinarith only [hlg, hln2, hln2u, hB2_ge]
      linarith only [h1, h2, h3]
    have hdl_ub : (d : ℝ) * (lam : ℝ) ≤ 64 * log2 (4 / 3 : ℝ) * ρ ^ 2 * t ^ 2 +
        (16 * ρ + 8 * α * ρ + 1) * t := by
      have h128a : 128 * α = 64 * log2 (4 / 3 : ℝ) := by dsimp [α]; ring
      have h1 := mul_le_mul hd_le_t hlam_le_t (Nat.cast_nonneg lam) (by nlinarith only [hρ, ht16])
      have h2 : (16 * ρ * t + 1) * (8 * α * ρ * t + 1) =
          128 * α * ρ ^ 2 * t ^ 2 + (16 * ρ + 8 * α * ρ) * t + 1 := by ring
      rw [h2, h128a] at h1
      linarith only [h1, ht16]
    have ht34_le : t ^ (3 / 4 : ℝ) ≤ t := by
      conv_rhs => rw [← Real.rpow_one t]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [ht16]) (by norm_num)
    have hlogt_ge : 4 ≤ log2 t := by
      unfold log2; rw [le_div_iff₀ hlog2_pos]
      have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      have hlg := Real.log_le_log (by norm_num) ht16
      rw [h16, Real.log_pow] at hlg; push_cast at hlg; linarith only [hlg]
    have hCbd : C_b * (d : ℝ) ≤ C_b * (16 * ρ + 1) * t := by
      have := mul_le_mul_of_nonneg_left hd_le_mul hCb_pos.le; linarith only [this]
    have h2d34 : 2 * (d : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * (16 * ρ + 1) * t := by
      have := mul_le_mul_of_nonneg_left ht34_le (by linarith only [hρ] : 0 ≤ 2 * (16 * ρ + 1))
      linarith only [hd34_le, this]
    have hlogt_le : 2 * log2 t ≤ 2 * t * log2 t := by nlinarith only [ht16, hlogt_ge]
    have ht_le_tlogt : t ≤ t * log2 t := by nlinarith only [ht16, hlogt_ge]
    have h1_le_tlogt : (1 : ℝ) ≤ t * log2 t := by nlinarith only [ht16, hlogt_ge]
    have hcoeff_fin : (16 * ρ + 8 * α * ρ + 1) + C_b * (16 * ρ + 1) + 2 * (16 * ρ + 1) + 2 +
        3 + B ^ 2 ≤ 64 * B ^ 2 := by
      have hCb16 : C_b * (16 * ρ + 1) ≤ B ^ 2 := by
        have := mul_le_mul hCb_le_B h16_le_B (by linarith only [hρ]) hB_pos.le
        linarith only [this, show B * B = B ^ 2 by ring]
      linarith only [h16_le_B, h8_le_B, hCb16, hB_le_sq, hB_ge]
    have hsum_err : (16 * ρ + 8 * α * ρ + 1) * t + C_b * (16 * ρ + 1) * t + 2 * (16 * ρ + 1) * t +
        2 * log2 t + 3 + B ^ 2 ≤
        64 * B ^ 2 * (t * log2 t) := by
      have h1_nn : 0 ≤ (16 * ρ + 8 * α * ρ + 1) + C_b * (16 * ρ + 1) + 2 * (16 * ρ + 1) := by
        have hCb16_nn : 0 ≤ C_b * (16 * ρ + 1) := mul_nonneg hCb_pos.le (by linarith only [hρ])
        linarith only [hρ, hαρ, hCb16_nn]
      have h1 := mul_le_mul_of_nonneg_left ht_le_tlogt h1_nn
      have h2 := mul_le_mul_of_nonneg_left h1_le_tlogt (by nlinarith only [hB_pos] : 0 ≤ 3 + B ^ 2)
      have h3 := mul_le_mul_of_nonneg_right hcoeff_fin (by nlinarith only [ht16, hlogt_ge] : 0 ≤ t * log2 t)
      linarith only [h1, h2, h3, hlogt_le]
    have hB_goal : 64 * B ^ 2 * (t * log2 t) = 64 * (16 * ρ + 8 * α * ρ + C_b + 10) ^ 2 * (t * log2 t) := rfl
    linarith only [hlogKmax, hlogQ_le, hdl_ub, hCbd, h2d34, hsum_err, hB_goal]

/-- **Theorem 2(b):** Every `x > 0` satisfies `B(x) > 0`, and
`limsup_{t → ∞} (-log₂ B(1/t)) / t² ≤ 64 log₂(4/3) < 26.5624`. -/
theorem thm_slice_lattice_inner :
    (∀ x : ℝ, 0 < x → 0 < sliceB x) ∧
    (∀ ε > 0, ∃ t₀ > 0, ∀ t ≥ t₀,
      (-log2 (sliceB (1 / t))) / t ^ 2 ≤ 64 * log2 (4 / 3 : ℝ) + ε) ∧
    64 * log2 (4 / 3 : ℝ) < 26.5624 := by
  -- Fix one base point h_{x₀}(y₀) from exists_lattice_shell_slice_point with ρ = 2
  obtain ⟨C₂, t₂, _, ht₂1, hpt₂⟩ := exists_lattice_shell_slice_point 2 (by norm_num)
  obtain ⟨x₀, y₀, hx₀0, _, hy₀0, hmem₀, _⟩ := hpt₂ t₂ le_rfl
  -- Negative-height slice point h_neg = h(1/2, 1, 1, 1/12, -1/4) ∈ cl(Γ*_4)
  have hneg_mem : InAlmostEntropicCone 4 (profile4 (1 / 2) 1 1 (1 / 12) (-(1 / 4))) := by
    have h1 := inAlmostEntropicCone_smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (isEntropicVector_imp_inAlmostEntropicCone fixture_10000_mem)
    have h2 := isEntropicVector_imp_inAlmostEntropicCone fixture_01000_mem
    have h3 := inAlmostEntropicCone_smul (by norm_num : (0 : ℝ) ≤ 11 / 12)
      (isEntropicVector_imp_inAlmostEntropicCone fixture_00100_mem)
    have h4 := inAlmostEntropicCone_smul (by norm_num : (0 : ℝ) ≤ 1 / 12)
      (isEntropicVector_imp_inAlmostEntropicCone r_AB_mem)
    have hcomb := inAlmostEntropicCone_add (inAlmostEntropicCone_add (inAlmostEntropicCone_add h1 h2) h3) h4
    have heq : (1 / 2 : ℝ) • profile4 1 0 0 0 0 + profile4 0 1 0 0 0 +
        (11 / 12 : ℝ) • profile4 0 0 1 0 0 + (1 / 12 : ℝ) • r_AB =
        profile4 (1 / 2) 1 1 (1 / 12) (-(1 / 4)) := by
      unfold r_AB
      rw [profile4_smul, profile4_smul, profile4_smul, profile4_add, profile4_add, profile4_add]
      congr 1 <;> norm_num
    rwa [heq] at hcomb
  have hbdd_slice : ∀ x : ℝ, 0 < x → BddAbove { y : ℝ | 0 ≤ y ∧ InAlmostEntropicCone 4 (hSlice x y) } := by
    intro x hx
    refine ⟨B10_inv (1 / x), ?_⟩
    rintro y ⟨hy0, hymem⟩
    have h1 := (thm_slice_dfz_envelope (t := 1 / x) (by positivity)).2.2.2.1
    have hx_inv : 1 / (1 / x) = x := one_div_one_div x
    rw [hx_inv] at h1
    -- Actually prove directly y ≤ 1/2 from U4(hSlice x y) ≥ 0 (even simpler for BddAbove!)
    have hp := isPolymatroid_of_inAlmostEntropicCone hymem
    have hU : 0 ≤ U4 (hSlice x y) := by
      have hsub := hp.2.2 {0, 2} {1, 2}
      have hun : ({0, 2} : Finset (Fin 4)) ∪ {1, 2} = {0, 1, 2} := by decide
      have hin : ({0, 2} : Finset (Fin 4)) ∩ {1, 2} = {2} := by decide
      rw [hun, hin] at hsub; unfold U4; linarith
    -- Better: just use 1/2 as upper bound!
    have : y ≤ 1 / 2 := by linarith [(hSlice_identities x y).2.1, mul_nonneg hx.le hy0]
    exact le_trans (le_csSup (s := { y' : ℝ | 0 ≤ y' ∧ InAlmostEntropicCone 4 (hSlice x y') })
      ⟨1 / 2, fun y' ⟨hy'0, hy'm⟩ => by
        have hp' := isPolymatroid_of_inAlmostEntropicCone hy'm
        have hU' : 0 ≤ U4 (hSlice x y') := by
          have hsub := hp'.2.2 {0, 2} {1, 2}
          have hun : ({0, 2} : Finset (Fin 4)) ∪ {1, 2} = {0, 1, 2} := by decide
          have hin : ({0, 2} : Finset (Fin 4)) ∩ {1, 2} = {2} := by decide
          rw [hun, hin] at hsub; unfold U4; linarith
        linarith [(hSlice_identities x y').2.1, mul_nonneg hx.le hy'0]⟩ ⟨hy0, hymem⟩) h1
  -- Helper: convex combination of h_{x_a}(y_a) and h_{x_b}(y_b) hits any x ∈ [x_a, x_b] with y ≥ min(y_a, y_b)
  have hconvex_hit : ∀ {xa ya xb yb x : ℝ}, 0 < ya → 0 < yb → xa < x → x < xb →
      InAlmostEntropicCone 4 (hSlice xa ya) → InAlmostEntropicCone 4 (hSlice xb yb) →
      ∃ y : ℝ, min ya yb ≤ y ∧ InAlmostEntropicCone 4 (hSlice x y) := by
    intro xa ya xb yb x hya hyb hax hxb ha hb
    let θ : ℝ := ((xb - x) * yb) / ((xb - x) * yb + (x - xa) * ya)
    have hden : 0 < (xb - x) * yb + (x - xa) * ya := by nlinarith
    have hθ0 : 0 ≤ θ := div_nonneg (by nlinarith) hden.le
    have hθ1 : θ ≤ 1 := (div_le_one hden).mpr (by nlinarith)
    let y : ℝ := θ * ya + (1 - θ) * yb
    refine ⟨y, ?_, ?_⟩
    · have : min ya yb ≤ θ * ya + (1 - θ) * yb := by
        have h1 := mul_le_mul_of_nonneg_left (min_le_left ya yb) hθ0
        have h2 := mul_le_mul_of_nonneg_left (min_le_right ya yb) (sub_nonneg.mpr hθ1)
        linarith
      exact this
    · have hcomb := inAlmostEntropicCone_convex hθ0 hθ1 ha hb
      have heq : θ • hSlice xa ya + (1 - θ) • hSlice xb yb = hSlice x y := by
        unfold hSlice
        rw [profile4_smul, profile4_smul, profile4_add]
        congr 1 <;> dsimp [y, θ] <;> field_simp [hden.ne'] <;> ring
      rwa [heq] at hcomb
  -- Part 1: ∀ x > 0, 0 < sliceB x
  have hB_pos : ∀ x : ℝ, 0 < x → 0 < sliceB x := by
    intro x hx
    by_cases hlt : x < x₀
    · -- Use exists_lattice_shell_slice_point at t = max t₂ (1/x + 1) to get x_t < x < x₀
      obtain ⟨xt, yt, _, hxt_lt, hyt_pos, hmem_t, _⟩ := hpt₂ (max t₂ (1 / x + 1)) (le_max_left _ _)
      have hxt_x : xt < x := by
        have h1 : 1 / max t₂ (1 / x + 1) ≤ 1 / (1 / x + 1) :=
          one_div_le_one_div_of_le (by positivity) (le_max_right _ _)
        have h2 : 1 / (1 / x + 1) < x := by
          rw [div_lt_iff₀ (by positivity)]
          have : x * (1 / x + 1) = 1 + x := by field_simp [hx.ne']
          linarith
        linarith
      obtain ⟨y, hy_min, hymem⟩ := hconvex_hit hyt_pos hy₀0 hxt_x hlt hmem_t hmem₀
      have hy_pos : 0 < y := lt_of_lt_of_le (lt_min hyt_pos hy₀0) hy_min
      exact lt_of_lt_of_le hy_pos (le_csSup (hbdd_slice x hx) ⟨hy_pos.le, hymem⟩)
    · push Not at hlt
      by_cases heq : x = x₀
      · subst heq; exact lt_of_lt_of_le hy₀0 (le_csSup (hbdd_slice x hx) ⟨hy₀0.le, hmem₀⟩)
      · have hgt : x₀ < x := lt_of_le_of_ne hlt (Ne.symm heq)
        -- Convex combination θ * h_{x₀}(y₀) + (1 - θ) * h_neg with P(θ) = x * v(θ):
        -- θ (x₀ y₀) + (1 - θ)(1/3) = x (θ y₀ - (1 - θ)(1/4))
        -- Solve for θ: θ (x y₀ - x₀ y₀ + x/4 + 1/3) = x/4 + 1/3
        let num : ℝ := x / 4 + 1 / 3
        let den : ℝ := (x - x₀) * y₀ + x / 4 + 1 / 3
        have hnum_pos : 0 < num := by dsimp [num]; linarith
        have hden_pos : 0 < den := by dsimp [den]; nlinarith
        let θ : ℝ := num / den
        have hθ0 : 0 ≤ θ := div_nonneg hnum_pos.le hden_pos.le
        have hθ1 : θ ≤ 1 := (div_le_one hden_pos).mpr (by dsimp [num, den]; nlinarith)
        let y : ℝ := θ * y₀ + (1 - θ) * (-(1 / 4))
        have hy_pos : 0 < y := by
          dsimp [y, θ, num, den]
          have h1 : (x / 4 + 1 / 3) / ((x - x₀) * y₀ + x / 4 + 1 / 3) * y₀ +
              (1 - (x / 4 + 1 / 3) / ((x - x₀) * y₀ + x / 4 + 1 / 3)) * (-(1 / 4)) =
              (y₀ / 3 + x₀ * y₀ / 4) / ((x - x₀) * y₀ + x / 4 + 1 / 3) := by
            field_simp [hden_pos.ne']; ring
          rw [h1]; exact div_pos (by nlinarith) hden_pos
        have hcomb := inAlmostEntropicCone_convex hθ0 hθ1 hmem₀ hneg_mem
        have hEq : θ • hSlice x₀ y₀ + (1 - θ) • profile4 (1 / 2) 1 1 (1 / 12) (-(1 / 4)) = hSlice x y := by
          unfold hSlice
          rw [profile4_smul, profile4_smul, profile4_add]
          congr 1 <;> dsimp [y, θ, num, den] <;> field_simp [hden_pos.ne'] <;> ring
        rw [hEq] at hcomb
        exact lt_of_lt_of_le hy_pos (le_csSup (hbdd_slice x hx) ⟨hy_pos.le, hcomb⟩)
  -- Part 2: limsup (-log₂ B(1/t)) / t² ≤ 64 log₂(4/3)
  have hlimsup : ∀ ε > 0, ∃ t₀ > 0, ∀ t ≥ t₀,
      (-log2 (sliceB (1 / t))) / t ^ 2 ≤ 64 * log2 (4 / 3 : ℝ) + ε := by
    intro ε hε
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hc64_pos : 0 < 64 * log2 (4 / 3 : ℝ) := by
      unfold log2; exact mul_pos (by norm_num) (div_pos (Real.log_pos (by norm_num)) hlog2_pos)
    -- Pick ρ > 1 so that 64 log₂(4/3) ρ² ≤ 64 log₂(4/3) + ε / 2
    let ρ : ℝ := Real.sqrt (1 + ε / (2 * (64 * log2 (4 / 3 : ℝ))))
    have hρ : 1 < ρ := by
      dsimp [ρ]; rw [Real.lt_sqrt (by norm_num)]
      have : 0 < ε / (2 * (64 * log2 (4 / 3 : ℝ))) := by positivity
      linarith
    have hρ2 : 64 * log2 (4 / 3 : ℝ) * ρ ^ 2 = 64 * log2 (4 / 3 : ℝ) + ε / 2 := by
      dsimp [ρ]
      rw [Real.sq_sqrt (by positivity), mul_add, mul_one]
      have hlog43_ne : log2 (4 / 3 : ℝ) ≠ 0 := by linarith
      field_simp [hlog43_ne]
    obtain ⟨C, t₁, hC, ht₁1, hpt⟩ := exists_lattice_shell_slice_point ρ hρ
    -- Choose t₀ large enough so that:
    -- 1. t ≥ t₁ and 1/t < x₀
    -- 2. C * log₂ t / t ≤ ε / 2
    -- 3. -log₂ y₀ / t² ≤ 64 log₂(4/3) + ε
    have hlogt_div : Tendsto (fun t : ℝ => C * log2 t / t) atTop (𝓝 0) := by
      have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul (C / Real.log 2)
      rw [mul_zero] at h1
      refine h1.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
        unfold log2; ring)
    have hy₀_div : Tendsto (fun t : ℝ => (-log2 y₀) / t ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
    obtain ⟨t₃, ht₃⟩ := Filter.eventually_atTop.mp
      ((hlogt_div.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))).and
        (hy₀_div.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < 64 * log2 (4 / 3 : ℝ) + ε))))
    let t₀ : ℝ := max (max t₁ (1 / x₀ + 1)) (max t₃ 2)
    refine ⟨t₀, by positivity, ?_⟩
    intro t ht
    have ht_t1 : t₁ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
    have ht_x0 : 1 / x₀ + 1 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
    have ht_t3 : t₃ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
    have ht2 : 2 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
    have ht_pos : 0 < t := by linarith
    have hinv_lt : 1 / t < x₀ := by
      rw [div_lt_iff₀ ht_pos]
      have : 1 < x₀ * (1 / x₀ + 1) := by field_simp [hx₀0.ne']; linarith
      nlinarith
    obtain ⟨xt, yt, _, hxt_lt, hyt_pos, hmem_t, hyt_lb⟩ := hpt t ht_t1
    obtain ⟨y, hy_min, hymem⟩ := hconvex_hit hyt_pos hy₀0 hxt_lt hinv_lt hmem_t hmem₀
    have hy_pos : 0 < y := lt_of_lt_of_le (lt_min hyt_pos hy₀0) hy_min
    have hy_le_B : y ≤ sliceB (1 / t) := le_csSup (hbdd_slice (1 / t) (by positivity)) ⟨hy_pos.le, hymem⟩
    have hneglog_B : -log2 (sliceB (1 / t)) ≤ -log2 y := by
      have := div_le_div_of_nonneg_right (Real.log_le_log hy_pos hy_le_B) hlog2_pos.le
      unfold log2; linarith
    obtain ⟨hc_err, hy0_err⟩ := ht₃ t ht_t3
    rcases le_total yt y₀ with hle | hle
    · rw [min_eq_left hle] at hy_min
      have hneglog_y : -log2 y ≤ -log2 yt := by
        have := div_le_div_of_nonneg_right (Real.log_le_log hyt_pos hy_min) hlog2_pos.le
        unfold log2; linarith
      have h1 : (-log2 (sliceB (1 / t))) / t ^ 2 ≤
          (64 * log2 (4 / 3 : ℝ) * ρ ^ 2 * t ^ 2 + C * t * log2 t) / t ^ 2 :=
        div_le_div_of_nonneg_right (hneglog_B.trans (hneglog_y.trans hyt_lb)) (by positivity)
      have h2 : (64 * log2 (4 / 3 : ℝ) * ρ ^ 2 * t ^ 2 + C * t * log2 t) / t ^ 2 =
          64 * log2 (4 / 3 : ℝ) * ρ ^ 2 + C * log2 t / t := by
        field_simp [ht_pos.ne']
      rw [h2, hρ2] at h1
      linarith
    · rw [min_eq_right hle] at hy_min
      have hneglog_y : -log2 y ≤ -log2 y₀ := by
        have := div_le_div_of_nonneg_right (Real.log_le_log hy₀0 hy_min) hlog2_pos.le
        unfold log2; linarith
      have h1 : (-log2 (sliceB (1 / t))) / t ^ 2 ≤ (-log2 y₀) / t ^ 2 :=
        div_le_div_of_nonneg_right (hneglog_B.trans hneglog_y) (by positivity)
      linarith
  exact ⟨hB_pos, hlimsup, sixty_four_log2_four_thirds_lt⟩

/-! ### Part (c): Superlinear obstruction for cyclic 3-AP-free Vandermonde mixtures -/

/-- A subset `S ⊆ {0, ..., M-1}` is 3-AP-free in `ℕ`. -/
def Is3APFreeNat (M : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Finset.range M ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b = 2 * c → a = c

/-- A subset `S ⊆ ZMod M` is 3-AP-free in `ZMod M`. -/
def Is3APFreeZMod (M : ℕ) (S : Finset (ZMod M)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b = c + c → a = c

/-- Cyclic 3-AP-free Vandermonde profile vector (eq. (12) of `main.tex`). -/
noncomputable def cyclicProfile (M s q : ℕ) : Finset (Fin 4) → ℝ :=
  let Δ := log2 ((M : ℝ) / (s : ℝ))
  profile4 (((s - 1 : ℕ) : ℝ) * log2 (q : ℝ)) (log2 (q : ℝ) - log2 (M : ℝ)) (log2 (M : ℝ))
    Δ (log2 (M : ℝ) - 3 * Δ + log2 (1 - 1 / (q : ℝ)))

/-- The set of all valid cyclic 3-AP-free Vandermonde profile vectors. -/
def CyclicGenerators : Set (Finset (Fin 4) → ℝ) :=
  { h | ∃ (M s q : ℕ) (S : Finset (ZMod M)),
    3 ≤ M ∧ Odd M ∧ Is3APFreeZMod M S ∧ S.card = s ∧ 2 ≤ s ∧ IsPrimePow q ∧ M ≤ q ∧
    h = cyclicProfile M s q }

/-- Finite conic combinations of cyclic 3-AP-free Vandermonde vectors and the three neutral fixtures. -/
def CyclicConicHull : Set (Finset (Fin 4) → ℝ) :=
  { h | ∃ (n : ℕ) (w : Fin n → ℝ) (g : Fin n → (Finset (Fin 4) → ℝ)) (a b c : ℝ),
    (∀ i, 0 ≤ w i) ∧ (∀ i, g i ∈ CyclicGenerators) ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
    h = (∑ i : Fin n, w i • g i) +
      a • profile4 1 0 0 0 0 + b • profile4 0 1 0 0 0 + c • profile4 0 0 1 0 0 }

/-- Closed conic hull `cK` of cyclic 3-AP-free Vandermonde tables and neutral fixtures. -/
def cyclicCone : Set (Finset (Fin 4) → ℝ) := closure CyclicConicHull

/-- Slice boundary height on `cK`: `B_K(x) = sup { y ≥ 0 : h_x(y) ∈ cK }`. -/
noncomputable def sliceB_K (x : ℝ) : ℝ :=
  sSup { y : ℝ | 0 ≤ y ∧ hSlice x y ∈ cyclicCone }

/-- Continuous linear extraction of the `f`-parameter on the profile subspace:
`f(h) = U(h) + (1/2) P(h) + V(h)`. -/
noncomputable def fParam (h : Finset (Fin 4) → ℝ) : ℝ := U4 h + (1 / 2) * P4 h + V4 h

lemma fParam_profile4 (f l m δ v : ℝ) : fParam (profile4 f l m δ v) = f := by
  have hid := profile4_identities f l m δ v
  unfold fParam; linarith [hid.2.1, hid.2.2.2.2.1, hid.2.2.2.2.2]

lemma fParam_add (h₁ h₂ : Finset (Fin 4) → ℝ) : fParam (h₁ + h₂) = fParam h₁ + fParam h₂ := by
  unfold fParam; rw [U4_add, P4_add, V4_add]; ring

lemma fParam_smul (c : ℝ) (h : Finset (Fin 4) → ℝ) : fParam (c • h) = c * fParam h := by
  unfold fParam; rw [U4_smul, P4_smul, V4_smul]; ring

lemma fParam_sum {ι : Type*} (s : Finset ι) (g : ι → (Finset (Fin 4) → ℝ)) :
    fParam (∑ i ∈ s, g i) = ∑ i ∈ s, fParam (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fParam, U4, P4, cDef4, dDef4, V4, J4, W4, Icd4]
  | insert a s ha ih => rw [Finset.sum_insert ha, fParam_add, ih, Finset.sum_insert ha]

lemma V4_sum {ι : Type*} (s : Finset ι) (g : ι → (Finset (Fin 4) → ℝ)) :
    V4 (∑ i ∈ s, g i) = ∑ i ∈ s, V4 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [V4, J4, U4, W4, Icd4]
  | insert a s ha ih => rw [Finset.sum_insert ha, V4_add, ih, Finset.sum_insert ha]

lemma P4_sum {ι : Type*} (s : Finset ι) (g : ι → (Finset (Fin 4) → ℝ)) :
    P4 (∑ i ∈ s, g i) = ∑ i ∈ s, P4 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [P4, cDef4, dDef4]
  | insert a s ha ih => rw [Finset.sum_insert ha, P4_add, ih, Finset.sum_insert ha]

/-- **Theorem 2(c):** Superlinear obstruction for all conic mixtures `cK` of cyclic
3-AP-free Vandermonde tables under the 3-AP density hypothesis `|S|/M ≤ 2^(-c_1 (log₂ M)^β)`. -/
theorem thm_slice_cyclic_obstruction {c₁ β : ℝ} (hc₁ : 0 < c₁) (hβ0 : 0 < β) (hβ1 : β < 1)
    (h3AP : ∀ M : ℕ, 3 ≤ M → ∀ S : Finset ℕ, Is3APFreeNat M S →
      (S.card : ℝ) / (M : ℝ) ≤ (2 : ℝ) ^ (-c₁ * (log2 (M : ℝ)) ^ β)) :
    ∀ t : ℝ, 1 ≤ t →
      sliceB_K (1 / t) ≤ 2 * (2 : ℝ) ^ (-(3 / 4 : ℝ) * (c₁ * (2 * t + 3)) ^ ((1 - β)⁻¹)) ∧
      (0 < sliceB_K (1 / t) →
        (3 / 4 : ℝ) * (c₁ * (2 * t + 3)) ^ ((1 - β)⁻¹) - 1 ≤ -log2 (sliceB_K (1 / t))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1mβ : 0 < 1 - β := by linarith
  -- Single-table cap (eq. (15) of main.tex): for any g ∈ CyclicGenerators with V4 g > 0 and V4 g / P4 g ≥ τ ≥ 1/4,
  -- V4 g ≤ 2 * 2^(-(3/4) * (c₁ * (4 τ + 3))^((1-β)⁻¹)) * fParam g.
  have hsingle : ∀ g ∈ CyclicGenerators, ∀ τ : ℝ, 1 / 4 ≤ τ →
      0 < V4 g → τ * P4 g ≤ V4 g →
      V4 g ≤ 2 * (2 : ℝ) ^ (-(3 / 4 : ℝ) * (c₁ * (4 * τ + 3)) ^ ((1 - β)⁻¹)) * fParam g := by
    rintro g ⟨M, s, q, S, hM3, _, hS3AP, hScard, hs2, _, hMq, rfl⟩ τ hτ hVpos hrat
    haveI : NeZero M := ⟨by omega⟩
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    -- Embed S ⊆ ZMod M into Finset ℕ via ZMod.val; preserves 3-AP-freedom!
    let Snat : Finset ℕ := S.image ZMod.val
    have hSnat_card : Snat.card = s := by
      rw [Finset.card_image_of_injective S (ZMod.val_injective M), hScard]
    have hSnat_3AP : Is3APFreeNat M Snat := by
      refine ⟨?_, ?_⟩
      · intro n hn; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hn
        exact Finset.mem_range.mpr (ZMod.val_lt a)
      · intro a ha b hb c hc heq
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
        have hmod : x + y = z + z := by
          have := congrArg (Nat.cast (R := ZMod M)) heq
          push_cast at this; simpa [ZMod.natCast_zmod_val, two_mul] using this
        have hxz := hS3AP x hx y hy z hz hmod
        rw [hxz]
    have hdens := h3AP M hM3 Snat hSnat_3AP
    rw [hSnat_card] at hdens
    set L : ℝ := log2 (M : ℝ)
    set Δ : ℝ := log2 ((M : ℝ) / (s : ℝ))
    have hL_pos : 0 < L := by
      unfold L log2; exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < M))) hlog2_pos
    have hΔ_ge : c₁ * L ^ β ≤ Δ := by
      have h1 : Real.log ((s : ℝ) / (M : ℝ)) ≤ Real.log ((2 : ℝ) ^ (-c₁ * L ^ β)) :=
        Real.log_le_log (by positivity) hdens
      rw [Real.log_div hspos.ne' hMpos.ne', Real.log_rpow (by norm_num)] at h1
      have h2 : Δ = (Real.log (M : ℝ) - Real.log (s : ℝ)) / Real.log 2 := by
        unfold Δ log2; rw [Real.log_div hMpos.ne' hspos.ne']
      rw [h2, le_div_iff₀ hlog2_pos]; linarith
    have hid := profile4_identities (((s - 1 : ℕ) : ℝ) * log2 (q : ℝ)) (log2 (q : ℝ) - L) L
      Δ (L - 3 * Δ + log2 (1 - 1 / (q : ℝ)))
    have hP_eq : P4 (cyclicProfile M s q) = 4 * Δ := hid.2.2.2.2.1
    have hV_eq : V4 (cyclicProfile M s q) = L - 3 * Δ + log2 (1 - 1 / (q : ℝ)) := hid.2.2.2.2.2
    have hf_eq : fParam (cyclicProfile M s q) = ((s - 1 : ℕ) : ℝ) * log2 (q : ℝ) := fParam_profile4 ..
    have hlog1mq_neg : log2 (1 - 1 / (q : ℝ)) < 0 := by
      unfold log2
      apply div_neg_of_neg_of_pos (Real.log_neg (by
        have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
        have : 1 / (q : ℝ) < 1 := (div_lt_one hqpos).mpr this
        linarith) (by linarith [div_pos one_pos hqpos])) hlog2_pos
    have hV_lt : V4 (cyclicProfile M s q) < L - 3 * Δ := by linarith
    have hΔ_lt : Δ < L / (4 * τ + 3) := by
      rw [lt_div_iff₀ (by linarith)]
      rw [hP_eq] at hrat; linarith
    -- Combine c₁ L^β ≤ Δ < L / (4 τ + 3) ⇒ L^(1-β) > c₁ (4 τ + 3) ⇒ L > (c₁ (4 τ + 3))^((1-β)⁻¹)
    have hL_pow : c₁ * (4 * τ + 3) < L ^ (1 - β) := by
      have h1 : c₁ * L ^ β * (4 * τ + 3) < L := by
        have := (lt_div_iff₀ (by linarith : 0 < 4 * τ + 3)).mp (lt_of_le_of_lt hΔ_ge hΔ_lt)
        linarith
      have hLβ_pos : 0 < L ^ β := Real.rpow_pos_of_pos hL_pos β
      have hsplit : L = L ^ (1 - β) * L ^ β := by
        rw [← Real.rpow_add hL_pos, sub_add_cancel, Real.rpow_one]
      rw [hsplit] at h1
      nlinarith
    have hL_lb : (c₁ * (4 * τ + 3)) ^ ((1 - β)⁻¹) < L := by
      have h1 := Real.rpow_lt_rpow (by positivity) hL_pow (inv_pos.mpr h1mβ)
      rwa [← Real.rpow_mul hL_pos.le, mul_inv_cancel₀ h1mβ.ne', Real.rpow_one] at h1
    -- log₂ s = L - Δ ≥ (3/4) L (since τ ≥ 1/4 ⇒ 4τ+3 ≥ 4 ⇒ Δ < L/4)
    have hlogs_ge : (3 / 4 : ℝ) * L ≤ log2 (s : ℝ) := by
      have hΔ_L4 : Δ < L / 4 := lt_of_lt_of_le hΔ_lt (div_le_div_of_nonneg_left hL_pos.le (by norm_num) (by linarith))
      have hlogs : log2 (s : ℝ) = L - Δ := by
        unfold L Δ log2; rw [Real.log_div hMpos.ne' hspos.ne']; ring
      linarith
    have hs_ge : (2 : ℝ) ^ ((3 / 4 : ℝ) * (c₁ * (4 * τ + 3)) ^ ((1 - β)⁻¹)) ≤ (s : ℝ) := by
      have h1 : (2 : ℝ) ^ ((3 / 4 : ℝ) * (c₁ * (4 * τ + 3)) ^ ((1 - β)⁻¹)) ≤ (2 : ℝ) ^ (log2 (s : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (2 : ℝ) ^ (log2 (s : ℝ)) = (s : ℝ) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        unfold log2; rw [mul_div_cancel₀ _ hlog2_pos.ne', Real.exp_log hspos]
      rwa [h2] at h1
    -- Finally: V4 g < L ≤ log₂ q, and fParam g = (s - 1) log₂ q ≥ (s/2) * L
    have hsm1_ge : (s : ℝ) / 2 ≤ ((s - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
      have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
      linarith
    have hQ_ge_L : L ≤ log2 (q : ℝ) :=
      div_le_div_of_nonneg_right (Real.log_le_log hMpos (by exact_mod_cast hMq)) hlog2_pos.le
    have hf_ge : (s : ℝ) / 2 * L ≤ fParam (cyclicProfile M s q) := by
      rw [hf_eq]; exact mul_le_mul hsm1_ge hQ_ge_L hL_pos.le (by positivity)
    have hV_le_L : V4 (cyclicProfile M s q) ≤ L := by
      have hΔ_nn : 0 ≤ Δ := le_trans (by positivity) hΔ_ge
      linarith
    have hpow_pos : 0 < (2 : ℝ) ^ ((3 / 4 : ℝ) * (c₁ * (4 * τ + 3)) ^ ((1 - β)⁻¹)) := by positivity
    have hneg_pow : (2 : ℝ) ^ (-(3 / 4 : ℝ) * (c₁ * (4 * τ + 3)) ^ ((1 - β)⁻¹)) =
        ((2 : ℝ) ^ ((3 / 4 : ℝ) * (c₁ * (4 * τ + 3)) ^ ((1 - β)⁻¹)))⁻¹ := by
      rw [show -(3 / 4 : ℝ) * (c₁ * (4 * τ + 3)) ^ ((1 - β)⁻¹) = -((3 / 4 : ℝ) * (c₁ * (4 * τ + 3)) ^ ((1 - β)⁻¹)) by ring,
        Real.rpow_neg (by norm_num)]
    rw [hneg_pow]
    have hstep1 : L ≤ 2 * ((2 : ℝ) ^ ((3 / 4 : ℝ) * (c₁ * (4 * τ + 3)) ^ ((1 - β)⁻¹)))⁻¹ * ((s : ℝ) / 2 * L) := by
      have h1 : 1 ≤ ((2 : ℝ) ^ ((3 / 4 : ℝ) * (c₁ * (4 * τ + 3)) ^ ((1 - β)⁻¹)))⁻¹ * (s : ℝ) := by
        rw [inv_mul_eq_div, one_le_div hpow_pos]; exact hs_ge
      calc L = 1 * L := (one_mul L).symm
        _ ≤ (((2 : ℝ) ^ ((3 / 4 : ℝ) * (c₁ * (4 * τ + 3)) ^ ((1 - β)⁻¹)))⁻¹ * (s : ℝ)) * L :=
            mul_le_mul_of_nonneg_right h1 hL_pos.le
        _ = 2 * ((2 : ℝ) ^ ((3 / 4 : ℝ) * (c₁ * (4 * τ + 3)) ^ ((1 - β)⁻¹)))⁻¹ * ((s : ℝ) / 2 * L) := by ring
    exact hV_le_L.trans (hstep1.trans (mul_le_mul_of_nonneg_left hf_ge (by positivity)))
  -- Finite conic combination cap: for any h ∈ CyclicConicHull with V4 h > 0 and V4 h ≥ t' * P4 h (t' ≥ 1/2),
  -- V4 h ≤ 4 * 2^(-(3/4) * (c₁ * (2 t' + 3))^((1-β)⁻¹)) * fParam h.
  have hconic : ∀ h ∈ CyclicConicHull, ∀ t' : ℝ, 1 / 2 ≤ t' →
      0 < V4 h → t' * P4 h ≤ V4 h →
      V4 h ≤ 4 * (2 : ℝ) ^ (-(3 / 4 : ℝ) * (c₁ * (2 * t' + 3)) ^ ((1 - β)⁻¹)) * fParam h := by
    rintro h ⟨n, w, g, a, b, c, hw, hg, ha, hb, hc, rfl⟩ t' ht' hVpos hrat
    have hV_eq : V4 ((∑ i : Fin n, w i • g i) + a • profile4 1 0 0 0 0 +
        b • profile4 0 1 0 0 0 + c • profile4 0 0 1 0 0) = ∑ i : Fin n, w i * V4 (g i) := by
      simp only [V4_add, V4_smul, V4_sum, (profile4_identities ..).2.2.2.2.2, mul_zero, add_zero]
    have hP_eq : P4 ((∑ i : Fin n, w i • g i) + a • profile4 1 0 0 0 0 +
        b • profile4 0 1 0 0 0 + c • profile4 0 0 1 0 0) = ∑ i : Fin n, w i * P4 (g i) := by
      simp only [P4_add, P4_smul, P4_sum, (profile4_identities ..).2.2.2.2.1, mul_zero, add_zero]
    have hf_eq : fParam ((∑ i : Fin n, w i • g i) + a • profile4 1 0 0 0 0 +
        b • profile4 0 1 0 0 0 + c • profile4 0 0 1 0 0) = (∑ i : Fin n, w i * fParam (g i)) + a := by
      simp only [fParam_add, fParam_smul, fParam_sum, fParam_profile4, mul_zero, mul_one, add_zero]
    have hgen_nn : ∀ i : Fin n, 0 ≤ P4 (g i) ∧ 0 ≤ fParam (g i) := by
      intro i
      obtain ⟨M, s, q, S, hM3, _, hS3AP, hScard, hs2, _, hMq, hgi⟩ := hg i
      rw [hgi]
      haveI : NeZero M := ⟨by omega⟩
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      have hSleM : s ≤ M := by
        rw [← hScard]; calc S.card ≤ Fintype.card (ZMod M) := Finset.card_le_univ _
          _ = M := ZMod.card M
      have hΔ_nn : 0 ≤ log2 ((M : ℝ) / (s : ℝ)) := by
        unfold log2; apply div_nonneg (Real.log_nonneg ((one_le_div hspos).mpr (by exact_mod_cast hSleM))) hlog2_pos.le
      have hQ_nn : 0 ≤ log2 (q : ℝ) := by
        unfold log2; apply div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))) hlog2_pos.le
      unfold cyclicProfile
      rw [(profile4_identities ..).2.2.2.2.1, fParam_profile4]
      exact ⟨by linarith, by positivity⟩
    classical
    let Igood : Finset (Fin n) := Finset.univ.filter fun i => 0 < V4 (g i) ∧ (t' / 2) * P4 (g i) ≤ V4 (g i)
    let Ibad : Finset (Fin n) := Finset.univ \ Igood
    have hbad_sum : ∑ i ∈ Ibad, w i * V4 (g i) ≤ (t' / 2) * ∑ i : Fin n, w i * P4 (g i) := by
      calc ∑ i ∈ Ibad, w i * V4 (g i)
          ≤ ∑ i ∈ Ibad, w i * ((t' / 2) * P4 (g i)) := by
            apply Finset.sum_le_sum; intro i hi
            have hnot : ¬ (0 < V4 (g i) ∧ (t' / 2) * P4 (g i) ≤ V4 (g i)) := by
              intro h1; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
            have hle : V4 (g i) ≤ (t' / 2) * P4 (g i) := by
              by_cases hv : 0 < V4 (g i)
              · push Not at hnot; exact (hnot hv).le
              · exact le_trans (not_lt.mp hv) (mul_nonneg (by linarith) (hgen_nn i).1)
            exact mul_le_mul_of_nonneg_left hle (hw i)
        _ = (t' / 2) * ∑ i ∈ Ibad, w i * P4 (g i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ (t' / 2) * ∑ i : Fin n, w i * P4 (g i) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun i _ _ => mul_nonneg (hw i) (hgen_nn i).1)
    have hgood_ge : (1 / 2) * (∑ i : Fin n, w i * V4 (g i)) ≤ ∑ i ∈ Igood, w i * V4 (g i) := by
      have hsplit : (∑ i ∈ Igood, w i * V4 (g i)) + (∑ i ∈ Ibad, w i * V4 (g i)) =
          ∑ i : Fin n, w i * V4 (g i) := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      rw [hV_eq, hP_eq] at hrat
      linarith
    have hgood_ub : ∑ i ∈ Igood, w i * V4 (g i) ≤
        2 * (2 : ℝ) ^ (-(3 / 4 : ℝ) * (c₁ * (2 * t' + 3)) ^ ((1 - β)⁻¹)) *
          ((∑ i : Fin n, w i * fParam (g i)) + a) := by
      have h4t : 4 * (t' / 2) + 3 = 2 * t' + 3 := by ring
      calc ∑ i ∈ Igood, w i * V4 (g i)
          ≤ ∑ i ∈ Igood, w i * (2 * (2 : ℝ) ^ (-(3 / 4 : ℝ) * (c₁ * (2 * t' + 3)) ^ ((1 - β)⁻¹)) * fParam (g i)) := by
            apply Finset.sum_le_sum; intro i hi
            obtain ⟨hv, hr⟩ := (Finset.mem_filter.mp hi).2
            have hs := hsingle (g i) (hg i) (t' / 2) (by linarith) hv hr
            rw [h4t] at hs
            exact mul_le_mul_of_nonneg_left hs (hw i)
        _ = 2 * (2 : ℝ) ^ (-(3 / 4 : ℝ) * (c₁ * (2 * t' + 3)) ^ ((1 - β)⁻¹)) *
              ∑ i ∈ Igood, w i * fParam (g i) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ 2 * (2 : ℝ) ^ (-(3 / 4 : ℝ) * (c₁ * (2 * t' + 3)) ^ ((1 - β)⁻¹)) *
              ((∑ i : Fin n, w i * fParam (g i)) + a) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have h1 : ∑ i ∈ Igood, w i * fParam (g i) ≤ ∑ i : Fin n, w i * fParam (g i) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun i _ _ => mul_nonneg (hw i) (hgen_nn i).2)
            linarith
    rw [hV_eq, hf_eq]; linarith
  -- Extend to the closure `cyclicCone = closure CyclicConicHull` and conclude for `sliceB_K (1/t)`
  intro t ht
  have hmem_bound : ∀ y : ℝ, 0 ≤ y → hSlice (1 / t) y ∈ cyclicCone →
      y ≤ 2 * (2 : ℝ) ^ (-(3 / 4 : ℝ) * (c₁ * (2 * t + 3)) ^ ((1 - β)⁻¹)) := by
    intro y hy0 hy_mem
    by_cases hy_eq0 : y = 0
    · subst hy_eq0; positivity
    · have hy_pos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy_eq0)
      -- For every δ ∈ (0, 1/2), show y ≤ 2 * 2^(-(3/4) * (c₁ * (2*(1-δ)*t + 3))^((1-β)⁻¹))
      have hfor_delta : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
          y ≤ 2 * (2 : ℝ) ^ (-(3 / 4 : ℝ) * (c₁ * (2 * ((1 - δ) * t) + 3)) ^ ((1 - β)⁻¹)) := by
        intro δ hδ0 hδ1
        set t' : ℝ := (1 - δ) * t
        have ht'_ge : 1 / 2 ≤ t' := by dsimp [t']; nlinarith
        -- By closure, there is a sequence h_n ∈ CyclicConicHull converging to hSlice (1/t) y
        rw [cyclicCone, mem_closure_iff_seq_limit] at hy_mem
        obtain ⟨hn, hn_mem, hn_lim⟩ := hy_mem
        have hV_lim : Tendsto (fun k => V4 (hn k)) atTop (𝓝 y) := by
          have hc : Continuous V4 := by unfold V4 J4 U4 W4 Icd4; fun_prop
          have h1 := (hc.tendsto (hSlice (1 / t) y)).comp hn_lim
          rw [(hSlice_identities (1 / t) y).2.2.2.2.2] at h1
          exact h1
        have hP_lim : Tendsto (fun k => P4 (hn k)) atTop (𝓝 (y / t)) := by
          have hc : Continuous P4 := by unfold P4 cDef4 dDef4; fun_prop
          have hPval : P4 (hSlice (1 / t) y) = y / t := by
            rw [(hSlice_identities (1 / t) y).2.2.2.2.1]; ring
          have h1 := (hc.tendsto (hSlice (1 / t) y)).comp hn_lim
          rw [hPval] at h1
          exact h1
        have hf_lim : Tendsto (fun k => fParam (hn k)) atTop (𝓝 (1 / 2 : ℝ)) := by
          have hcU : Continuous U4 := by unfold U4; fun_prop
          have hcP : Continuous P4 := by unfold P4 cDef4 dDef4; fun_prop
          have hcV : Continuous V4 := by unfold V4 J4 U4 W4 Icd4; fun_prop
          have hc : Continuous fParam := (hcU.add (continuous_const.mul hcP)).add hcV
          have hfval : fParam (hSlice (1 / t) y) = 1 / 2 := fParam_profile4 ..
          have h1 := (hc.tendsto (hSlice (1 / t) y)).comp hn_lim
          rw [hfval] at h1
          exact h1
        have hdiff_lim : Tendsto (fun k => V4 (hn k) - t' * P4 (hn k)) atTop (𝓝 (y - t' * (y / t))) :=
          hV_lim.sub (hP_lim.const_mul t')
        have hgap : 0 < y - t' * (y / t) := by
          have : y - t' * (y / t) = δ * y := by dsimp [t']; field_simp [(by linarith : t ≠ 0)]; ring
          rw [this]; exact mul_pos hδ0 hy_pos
        have hev : ∀ᶠ k : ℕ in atTop,
            V4 (hn k) ≤ 4 * (2 : ℝ) ^ (-(3 / 4 : ℝ) * (c₁ * (2 * t' + 3)) ^ ((1 - β)⁻¹)) * fParam (hn k) := by
          filter_upwards [hV_lim.eventually (lt_mem_nhds hy_pos),
            hdiff_lim.eventually (lt_mem_nhds hgap)] with k hVk hdiffk
          exact hconic (hn k) (hn_mem k) t' ht'_ge hVk (by linarith)
        have hrhs_lim : Tendsto (fun k =>
            4 * (2 : ℝ) ^ (-(3 / 4 : ℝ) * (c₁ * (2 * t' + 3)) ^ ((1 - β)⁻¹)) * fParam (hn k))
            atTop (𝓝 (4 * (2 : ℝ) ^ (-(3 / 4 : ℝ) * (c₁ * (2 * t' + 3)) ^ ((1 - β)⁻¹)) * (1 / 2 : ℝ))) :=
          hf_lim.const_mul _
        have hlim_le := le_of_tendsto_of_tendsto hV_lim hrhs_lim hev
        linarith
      -- Let δ ↓ 0 by continuity of δ ↦ 2 * 2^(-(3/4) * (c₁ * (2*(1-δ)*t + 3))^((1-β)⁻¹))!
      have hcont : ContinuousAt (fun δ : ℝ =>
          2 * (2 : ℝ) ^ (-(3 / 4 : ℝ) * (c₁ * (2 * ((1 - δ) * t) + 3)) ^ ((1 - β)⁻¹))) 0 := by
        have hpos : 0 < c₁ * (2 * ((1 - (0 : ℝ)) * t) + 3) := by positivity
        have h1 : ContinuousAt (fun δ : ℝ => c₁ * (2 * ((1 - δ) * t) + 3)) 0 := by fun_prop
        have h2 : ContinuousAt (fun δ : ℝ => (c₁ * (2 * ((1 - δ) * t) + 3)) ^ ((1 - β)⁻¹)) 0 :=
          h1.rpow_const (Or.inl hpos.ne')
        have h3 : ContinuousAt (fun δ : ℝ => -(3 / 4 : ℝ) * (c₁ * (2 * ((1 - δ) * t) + 3)) ^ ((1 - β)⁻¹)) 0 :=
          continuousAt_const.mul h2
        have h4 : ContinuousAt (fun δ : ℝ => (2 : ℝ) ^ (-(3 / 4 : ℝ) * (c₁ * (2 * ((1 - δ) * t) + 3)) ^ ((1 - β)⁻¹))) 0 :=
          (Real.continuousAt_const_rpow (by norm_num)).comp h3
        exact continuousAt_const.mul h4
      have hlim_seq : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hval_lim := hcont.tendsto.comp hlim_seq
      simp only [sub_zero, one_mul] at hval_lim
      exact ge_of_tendsto hval_lim (Filter.Eventually.of_forall fun n =>
        hfor_delta (1 / ((n : ℝ) + 3)) (by positivity) (by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) n]))
  have h0_mem : hSlice (1 / t) 0 ∈ cyclicCone := by
    apply subset_closure
    refine ⟨0, Fin.elim0, Fin.elim0, 1 / 2, 1, 1, fun i => i.elim0, fun i => i.elim0,
      by norm_num, by norm_num, by norm_num, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add,
      profile4_smul, profile4_add, hSlice]
    congr 1 <;> norm_num
  have hB_le : sliceB_K (1 / t) ≤ 2 * (2 : ℝ) ^ (-(3 / 4 : ℝ) * (c₁ * (2 * t + 3)) ^ ((1 - β)⁻¹)) :=
    csSup_le ⟨0, le_rfl, h0_mem⟩ (fun y ⟨hy0, hymem⟩ => hmem_bound y hy0 hymem)
  refine ⟨hB_le, ?_⟩
  intro hBpos
  have hlog_le : log2 (sliceB_K (1 / t)) ≤
      log2 (2 * (2 : ℝ) ^ (-(3 / 4 : ℝ) * (c₁ * (2 * t + 3)) ^ ((1 - β)⁻¹))) :=
    div_le_div_of_nonneg_right (Real.log_le_log hBpos hB_le) hlog2_pos.le
  have hrhs : log2 (2 * (2 : ℝ) ^ (-(3 / 4 : ℝ) * (c₁ * (2 * t + 3)) ^ ((1 - β)⁻¹))) =
      1 - (3 / 4 : ℝ) * (c₁ * (2 * t + 3)) ^ ((1 - β)⁻¹) := by
    unfold log2
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by norm_num)]
    field_simp [hlog2_pos.ne']; ring
  rw [hrhs] at hlog_le
  linarith

end InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton
