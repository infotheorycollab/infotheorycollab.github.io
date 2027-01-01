import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Model
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Foundations
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.FoundationsLinear
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Collapse
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryBenchmarksCert
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryBenchmarks

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

open scoped Matrix BigOperators
open InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.BinaryBenchmarksCert

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry
open VLSAInstance

/-! ### Part (b): Exact Sharp Binary `N = 1` Blocklength Threshold `L = 3` and `(L = 1, N ≤ 3)` Dominance -/

/-- Exact binary entropy `h_2(k / n)` for `0 ≤ k ≤ n` (in bits). -/
private noncomputable def binEntRat (k n : ℕ) : ℝ :=
  if k = 0 ∨ k = n then 0
  else -((k : ℝ) / n) * log2 ((k : ℝ) / n) - ((n - k : ℝ) / n) * log2 ((n - k : ℝ) / n)

/-- Helper: `a / b ≤ binEntRat k n` from the exact integer power inequality
`n^(b * n) * 2^(a * n) ≤ ...`, specifically `k^(b * k) * (n - k)^(b * (n - k)) * 2^(a * n) ≤ n^(b * n)`! -/
private lemma rat_le_binEntRat (a b k n : ℕ) (hb : 0 < b) (hk0 : 0 < k) (hkn : k < n)
    (hineq : k ^ (b * k) * (n - k) ^ (b * (n - k)) * 2 ^ (a * n) ≤ n ^ (b * n)) :
    (a : ℝ) / (b : ℝ) ≤ binEntRat k n := by
  have hk_ne0 : k ≠ 0 := by omega
  have hk_nen : k ≠ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [binEntRat, hk_ne0, hk_nen, or_self, ↓reduceIte, log2]
  have hcast_nk : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (le_of_lt hkn)
  rw [← hcast_nk]
  have hineqR : ((k : ℝ) ^ (b * k)) * (((n - k : ℕ) : ℝ) ^ (b * (n - k))) * ((2 : ℝ) ^ (a * n)) ≤
      (n : ℝ) ^ (b * n) := by exact_mod_cast hineq
  have hlog := Real.log_le_log (by positivity) hineqR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  rw [Real.log_div hk_pos.ne' hn_pos.ne', Real.log_div hnk_pos.ne' hn_pos.ne']
  rw [div_le_iff₀ hb_pos]
  -- Multiply by `n * Real.log 2 > 0`!
  have hmul : (a : ℝ) * ((n : ℝ) * Real.log 2) ≤
      (-(k : ℝ) * (Real.log k - Real.log n) - ((n - k : ℕ) : ℝ) * (Real.log (n - k : ℕ) - Real.log n)) * (b : ℝ) := by
    have hsum : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by rw [hcast_nk]; ring
    have hbn : (b : ℝ) * (k : ℝ) * Real.log n + (b : ℝ) * ((n - k : ℕ) : ℝ) * Real.log n =
        (b : ℝ) * (n : ℝ) * Real.log n := by
      calc (b : ℝ) * (k : ℝ) * Real.log n + (b : ℝ) * ((n - k : ℕ) : ℝ) * Real.log n
          = (b : ℝ) * ((k : ℝ) + ((n - k : ℕ) : ℝ)) * Real.log n := by ring
        _ = (b : ℝ) * (n : ℝ) * Real.log n := by rw [hsum]
    linarith
  have hden_pos : 0 < (n : ℝ) * Real.log 2 := mul_pos hn_pos hlog2_pos
  have hrew : (-(k : ℝ) / n * ((Real.log k - Real.log n) / Real.log 2) -
      ((n - k : ℕ) : ℝ) / n * ((Real.log (n - k : ℕ) - Real.log n) / Real.log 2)) * (b : ℝ) =
      ((-(k : ℝ) * (Real.log k - Real.log n) - ((n - k : ℕ) : ℝ) * (Real.log (n - k : ℕ) - Real.log n)) * (b : ℝ)) /
        ((n : ℝ) * Real.log 2) := by
    field_simp [hn_pos.ne', hlog2_pos.ne']
  have hgoal_eq : (-((k : ℝ) / n) * ((Real.log k - Real.log n) / Real.log 2) -
      ((n - k : ℕ) : ℝ) / n * ((Real.log (n - k : ℕ) - Real.log n) / Real.log 2)) * (b : ℝ) =
      (-(k : ℝ) / n * ((Real.log k - Real.log n) / Real.log 2) -
      ((n - k : ℕ) : ℝ) / n * ((Real.log (n - k : ℕ) - Real.log n) / Real.log 2)) * (b : ℝ) := by ring
  rw [hgoal_eq, hrew, le_div_iff₀ hden_pos]
  exact hmul

/-- Binary entropy of a Boolean function `g : Ω → ZMod 2` on a uniform space `Ω` of size `n`
equals `binEntRat k n` where `k = |{u : g u = 1}|`. -/
private lemma map_uniform_pmf {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [DecidableEq β]
    (f : α → β) (b : β) :
    ((ProbDist.uniform (α := α)).map f).pmf b =
      ((Finset.univ.filter fun a => f a = b).card : ℝ) / (Fintype.card α : ℝ) := by
  classical
  simp only [ProbDist.map, ProbDist.uniform]
  have h0 : (∑ a : α, if f a = b then (1 : ℝ) / (Fintype.card α : ℝ) else 0) =
      ((Finset.univ.filter fun a => f a = b).card : ℝ) / (Fintype.card α : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [← h0]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : f a = b <;> simp [h]

private lemma Hq_bool_eq_binEntRat {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (g : Ω → ZMod 2) :
    Hq (Fintype.card (ZMod 2)) (ProbDist.uniform (α := Ω)) g =
      binEntRat (Finset.univ.filter fun u : Ω => g u = 1).card (Fintype.card Ω) := by
  let k := (Finset.univ.filter fun u : Ω => g u = 1).card
  let n := Fintype.card Ω
  have hn_pos : 0 < n := Fintype.card_pos
  have hcard0 : (Finset.univ.filter fun u : Ω => g u = 0).card = n - k := by
    have h1 := card_filter_add_not (fun u : Ω => g u = 1)
    have hcompl : (Finset.univ.filter fun u : Ω => ¬ g u = 1) = (Finset.univ.filter fun u : Ω => g u = 0) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : ∀ z : ZMod 2, z ≠ 1 ↔ z = 0 := by decide
      exact this (g u)
    rw [hcompl] at h1
    omega
  have hpmf1 : ((ProbDist.uniform (α := Ω)).map g).pmf 1 = (k : ℝ) / (n : ℝ) :=
    map_uniform_pmf g 1
  have hpmf0 : ((ProbDist.uniform (α := Ω)).map g).pmf 0 = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
    rw [map_uniform_pmf g 0, hcard0]
  have hHq : Hq (Fintype.card (ZMod 2)) (ProbDist.uniform (α := Ω)) g =
      H2 (ProbDist.uniform (α := Ω)) g := by
    unfold Hq; simp only [ZMod.card, Nat.cast_ofNat, log2, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', div_one]
  rw [hHq]
  unfold H2 shannonEntropy
  have hsum2 : ∑ x : ZMod 2, negPLogP (((ProbDist.uniform (α := Ω)).map g).pmf x) =
      negPLogP (((ProbDist.uniform (α := Ω)).map g).pmf 0) +
      negPLogP (((ProbDist.uniform (α := Ω)).map g).pmf 1) := by
    change ∑ x : Fin 2, _ = _
    rw [Fin.sum_univ_two]; rfl
  rw [hsum2, hpmf0, hpmf1]
  unfold negPLogP
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hkle : k ≤ n := Finset.card_le_univ _
  by_cases hk0 : k = 0
  · have hdiv1 : ((n - 0 : ℕ) : ℝ) / (n : ℝ) = 1 := by simp [div_self hnR.ne']
    have hlog1 : log2 1 = 0 := by unfold log2; simp
    have hbin0 : binEntRat k n = 0 := by simp [binEntRat, hk0]
    rw [hbin0, hk0, hdiv1, Nat.cast_zero, zero_div, if_pos (le_refl 0), if_neg (by norm_num : ¬ (1 : ℝ) ≤ 0), hlog1]
    ring
  · by_cases hkn : k = n
    · have hdiv1 : (n : ℝ) / (n : ℝ) = 1 := div_self hnR.ne'
      have hlog1 : log2 1 = 0 := by unfold log2; simp
      have hsub0 : ((n - n : ℕ) : ℝ) / (n : ℝ) = 0 := by simp
      have hbin0 : binEntRat k n = 0 := by simp [binEntRat, hkn]
      rw [hbin0, hkn, hsub0, hdiv1, if_pos (le_refl 0), if_neg (by norm_num : ¬ (1 : ℝ) ≤ 0), hlog1]
      ring
    · have h1pos : (0 : ℝ) < (k : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) hnR
      have h0pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr (by omega)) hnR
      have hbin : binEntRat k n = -((k : ℝ) / n) * log2 ((k : ℝ) / n) - ((n - k : ℝ) / n) * log2 ((n - k : ℝ) / n) := by
        simp [binEntRat, hk0, hkn]
      rw [hbin, if_neg (not_le.mpr h0pos), if_neg (not_le.mpr h1pos)]
      have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkle
      rw [hcast]; ring

/-- Helper: a valid binary support from any affine basis of `𝔽₂^N` (`L = 1`).
If `B : Fin (N + 1) → (Fin N → ZMod 2)` is an affine basis of `𝔽₂^N` (i.e. `{B (succ i) - B 0}` is a
basis of `𝔽₂^N`), and `s : DetSection inst 1`, then `I = {k : ∃ i, s(B i) k 0 ≠ s(B 0) k 0}`
satisfies `inst.rho I = N`. -/
private lemma rho_eq_N_of_affine_basis {M N K : ℕ} (inst : VLSAInstance (ZMod 2) M N K)
    (s : DetSection inst 1) (B : Fin (N + 1) → (Fin N → ZMod 2))
    (hB : LinearIndependent (ZMod 2) (fun i : Fin N => B i.succ - B 0)) :
    inst.rho (Finset.univ.filter fun k : Fin K => ∃ i : Fin N,
      s.toFun (Matrix.of fun r _ => B i.succ r) k 0 ≠ s.toFun (Matrix.of fun r _ => B 0 r) k 0) = N := by
  let I := Finset.univ.filter fun k : Fin K => ∃ i : Fin N,
    s.toFun (Matrix.of fun r _ => B i.succ r) k 0 ≠ s.toFun (Matrix.of fun r _ => B 0 r) k 0
  have hle := rho_le_N inst I
  rw [rho_eq_finrank_range_G_kerF]
  -- For each `i : Fin N`, `d_i = s(B i.succ) - s(B 0)` is supported on `I`, lies in `ker F`, and `G d_i = B i.succ - B 0`.
  have hspan : Submodule.span (ZMod 2) (Set.range fun i : Fin N => B i.succ - B 0) ≤
      LinearMap.range ((inst.G.submatrix id Subtype.val).mulVecLin.domRestrict (inst.subF I).mulVecLin.ker) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    let u_i : Matrix (Fin N) (Fin 1) (ZMod 2) := Matrix.of fun r _ => B i.succ r
    let u_0 : Matrix (Fin N) (Fin 1) (ZMod 2) := Matrix.of fun r _ => B 0 r
    let x : {k : Fin K // k ∈ I} → ZMod 2 := fun k => s.toFun u_i k.1 0 - s.toFun u_0 k.1 0
    have hsupp : ∀ k : Fin K, k ∉ I → s.toFun u_i k 0 - s.toFun u_0 k 0 = 0 := fun k hk => by
      have hnot : ¬ ∃ j : Fin N, s.toFun (Matrix.of fun r _ => B j.succ r) k 0 ≠ s.toFun u_0 k 0 := by
        simpa [I] using hk
      push_neg at hnot
      exact sub_eq_zero.mpr (hnot i)
    have hxF : x ∈ (inst.subF I).mulVecLin.ker := by
      rw [LinearMap.mem_ker]; ext r
      have hF : (inst.F * (s.toFun u_i - s.toFun u_0)) r 0 = 0 := by
        rw [Matrix.mul_sub, s.ker_F u_i, s.ker_F u_0, sub_self]; rfl
      simp only [Matrix.mul_apply, Matrix.sub_apply] at hF
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, VLSAInstance.subF,
        Matrix.submatrix_apply, id_eq, Pi.zero_apply]
      rw [← hF]
      symm
      calc ∑ k : Fin K, inst.F r k * (s.toFun u_i k 0 - s.toFun u_0 k 0)
          = ∑ k ∈ I, inst.F r k * (s.toFun u_i k 0 - s.toFun u_0 k 0) :=
            (Finset.sum_subset (Finset.subset_univ I) fun k _ hk => by rw [hsupp k hk, mul_zero]).symm
        _ = ∑ k : {k : Fin K // k ∈ I}, inst.F r k.1 * x k :=
            Finset.sum_bij (fun k hk => ⟨k, hk⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h) (fun k _ => ⟨k.1, k.2, rfl⟩)
              (fun _ _ => rfl)
    refine ⟨⟨x, hxF⟩, ?_⟩
    ext r
    have hG : (inst.G * (s.toFun u_i - s.toFun u_0)) r 0 = (u_i - u_0) r 0 := by
      rw [Matrix.mul_sub, s.sec_G u_i, s.sec_G u_0]
    simp only [Matrix.mul_apply, Matrix.sub_apply, u_i, u_0, Matrix.of_apply] at hG
    simp only [LinearMap.domRestrict_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.submatrix_apply, id_eq, Pi.sub_apply]
    rw [← hG]
    symm
    calc ∑ k : Fin K, inst.G r k * (s.toFun u_i k 0 - s.toFun u_0 k 0)
        = ∑ k ∈ I, inst.G r k * (s.toFun u_i k 0 - s.toFun u_0 k 0) :=
          (Finset.sum_subset (Finset.subset_univ I) fun k _ hk => by rw [hsupp k hk, mul_zero]).symm
      _ = ∑ k : {k : Fin K // k ∈ I}, inst.G r k.1 * x k :=
          Finset.sum_bij (fun k hk => ⟨k, hk⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h) (fun k _ => ⟨k.1, k.2, rfl⟩)
            (fun _ _ => rfl)
  have hge : N ≤ Module.finrank (ZMod 2)
      (LinearMap.range ((inst.G.submatrix id Subtype.val).mulVecLin.domRestrict (inst.subF I).mulVecLin.ker)) := by
    have h1 := Submodule.finrank_mono hspan
    rw [finrank_span_eq_card hB, Fintype.card_fin] at h1
    exact h1
  rw [rho_eq_finrank_range_G_kerF] at hle
  dsimp only [I] at hge hle ⊢
  omega

/-- **Theorem 3(b)(i)**: Binary `(L = 1, N ≤ 3)` dominance `h(s) ∈ P_bin` for every deterministic section `s`. -/
theorem thm_binary_benchmarks_b_L1_Nle3 {M N K : ℕ} (inst : VLSAInstance (ZMod 2) M N K)
    (hN : N ≤ 3) (s : DetSection inst 1) :
    s.coordEntropyVec ∈ inst.P_bin := by
  have hcases : N = 0 ∨ N = 1 ∨ N = 2 ∨ N = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · -- `N = 0`: `0 ∈ P_bin` via `I = ∅` (`rho ∅ = 0`).
    refine ⟨indicatorVec ∅, subset_convexHull ℝ _ ⟨∅, by
      have := rho_le_N inst ∅; omega, rfl⟩, fun k => ?_⟩
    simp only [indicatorVec, Finset.notMem_empty, ↓reduceIte, DetSection.coordEntropyVec]
    exact div_nonneg (div_nonneg (H2_nonneg _ _) (le_of_lt (log2_pos_of_two_le (by decide)))) (by positivity)
  · -- `N = 1`: single affine basis `{0, 1}`!
    let B : Fin 2 → (Fin 1 → ZMod 2) := fun i => if i = 0 then 0 else fun _ => 1
    have hB : LinearIndependent (ZMod 2) (fun i : Fin 1 => B i.succ - B 0) := by
      rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
      have := congrFun hg 0; simp [B] at this; exact this
    let I := Finset.univ.filter fun k : Fin K => ∃ i : Fin 1,
      s.toFun (Matrix.of fun r _ => B i.succ r) k 0 ≠ s.toFun (Matrix.of fun r _ => B 0 r) k 0
    have hI := rho_eq_N_of_affine_basis inst s B hB
    refine ⟨indicatorVec I, subset_convexHull ℝ _ ⟨I, hI, rfl⟩, fun k => ?_⟩
    simp only [DetSection.coordEntropyVec, Nat.cast_one, div_one]
    by_cases hk : k ∈ I
    · simp only [indicatorVec, hk, ↓reduceIte]
      have hne01 : s.toFun (Matrix.of fun r _ => B (Fin.succ 0) r) k 0 ≠
          s.toFun (Matrix.of fun r _ => B 0 r) k 0 := by
        rcases (Finset.mem_filter.mp hk).2 with ⟨i, hi⟩
        fin_cases i; exact hi
      have hbij : Function.Bijective (fun u : Matrix (Fin 1) (Fin 1) (ZMod 2) => s.toFun u k) := by
        have hinj : Function.Injective (fun u : Matrix (Fin 1) (Fin 1) (ZMod 2) => s.toFun u k) := by
          intro u1 u2 heq
          have h1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (u1 0 0)
          have h2 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (u2 0 0)
          have hu_eq : ∀ u : Matrix (Fin 1) (Fin 1) (ZMod 2),
              (u 0 0 = 0 → u = Matrix.of fun r _ => B 0 r) ∧
              (u 0 0 = 1 → u = Matrix.of fun r _ => B (Fin.succ 0) r) := fun u =>
            ⟨fun h => by ext r c; fin_cases r; fin_cases c; simpa [B] using h,
             fun h => by ext r c; fin_cases r; fin_cases c; simpa [B] using h⟩
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · rw [(hu_eq u1).1 h1, (hu_eq u2).1 h2]
          · rw [(hu_eq u1).1 h1, (hu_eq u2).2 h2] at heq; exact absurd (congrFun heq 0).symm hne01
          · rw [(hu_eq u1).2 h1, (hu_eq u2).1 h2] at heq; exact absurd (congrFun heq 0) hne01
          · rw [(hu_eq u1).2 h1, (hu_eq u2).2 h2]
        exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by decide⟩
      have hH2 : H2 (ProbDist.uniform (α := Matrix (Fin 1) (Fin 1) (ZMod 2))) (fun u => s.toFun u k) = log2 2 := by
        have h1 := H2_congr_equiv (ProbDist.uniform (α := Matrix (Fin 1) (Fin 1) (ZMod 2))) id (Equiv.ofBijective _ hbij)
        have h2 := H2_uniform (α := Matrix (Fin 1) (Fin 1) (ZMod 2))
        have hcard2 : Fintype.card (Matrix (Fin 1) (Fin 1) (ZMod 2)) = 2 := by decide
        rw [hcard2] at h2
        exact h1.trans h2
      have hlog2ne : log2 2 ≠ 0 := (log2_pos_of_two_le (by norm_num : 2 ≤ 2)).ne'
      unfold Hq; rw [hH2, ZMod.card, Nat.cast_ofNat, div_self hlog2ne]
    · simp only [indicatorVec, hk, ↓reduceIte]
      have hconst : ∀ u : Matrix (Fin 1) (Fin 1) (ZMod 2),
          s.toFun u k = s.toFun (Matrix.of fun r _ => B 0 r) k := fun u => by
        ext j; fin_cases j
        have hnot : s.toFun (Matrix.of fun r _ => B (Fin.succ 0) r) k 0 =
            s.toFun (Matrix.of fun r _ => B 0 r) k 0 := by
          by_contra hne; exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, hne⟩⟩)
        have hu : u = Matrix.of (fun r _ => B 0 r) ∨ u = Matrix.of (fun r _ => B (Fin.succ 0) r) := by
          have : u 0 0 = 0 ∨ u 0 0 = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (u 0 0)
          rcases this with h0 | h1
          · left; ext r c; fin_cases r; fin_cases c; simpa [B] using h0
          · right; ext r c; fin_cases r; fin_cases c; simpa [B] using h1
        rcases hu with rfl | rfl
        · rfl
        · exact hnot
      have h0 : Hq (Fintype.card (ZMod 2)) (ProbDist.uniform (α := Matrix (Fin 1) (Fin 1) (ZMod 2)))
          (fun u => s.toFun u k) = 0 := by
        unfold Hq
        have hH2 : H2 (ProbDist.uniform (α := Matrix (Fin 1) (Fin 1) (ZMod 2))) (fun u => s.toFun u k) = 0 := by
          have hle := H2_map_le_log2_card_image (ProbDist.uniform (α := Matrix (Fin 1) (Fin 1) (ZMod 2)))
            (fun u => s.toFun u k) {s.toFun (Matrix.of fun r _ => B 0 r) k}
            (fun u _ => Finset.mem_singleton.mpr (hconst u)) (Finset.singleton_nonempty _)
          rw [Finset.card_singleton, Nat.cast_one] at hle
          have hlog1 : log2 1 = 0 := by unfold log2; simp
          rw [hlog1] at hle
          exact le_antisymm hle (H2_nonneg _ _)
        rw [hH2, zero_div]
      linarith
  · -- `N = 2`: uniform average over the 4 affine bases of `𝔽₂²` (each 3-subset of `𝔽₂²`)!
    let pts : Fin 4 → (Fin 2 → ZMod 2) := ![
      ![0, 0], ![1, 0], ![0, 1], ![1, 1]
    ]
    let bases : Fin 4 → Fin 3 → (Fin 2 → ZMod 2) := ![
      ![pts 0, pts 1, pts 2],
      ![pts 0, pts 1, pts 3],
      ![pts 0, pts 2, pts 3],
      ![pts 1, pts 2, pts 3]
    ]
    have hbases_ind : ∀ b : Fin 4, LinearIndependent (ZMod 2) (fun i : Fin 2 => bases b i.succ - bases b 0) := by
      have hdec : ∀ (b : Fin 4) (g0 g1 : ZMod 2),
          (∀ r : Fin 2, g0 * (bases b 1 r - bases b 0 r) + g1 * (bases b 2 r - bases b 0 r) = 0) →
          g0 = 0 ∧ g1 = 0 := by decide
      intro b; rw [Fintype.linearIndependent_iff]; intro g hg
      have hlin : ∀ r : Fin 2, g 0 * (bases b 1 r - bases b 0 r) + g 1 * (bases b 2 r - bases b 0 r) = 0 := fun r => by
        have := congrFun hg r
        simpa [Fin.sum_univ_two] using this
      obtain ⟨h0, h1⟩ := hdec b (g 0) (g 1) hlin
      intro i; fin_cases i <;> assumption
    let Iof (b : Fin 4) : Finset (Fin K) :=
      Finset.univ.filter fun k : Fin K => ∃ i : Fin 2,
        s.toFun (Matrix.of fun r _ => bases b i.succ r) k 0 ≠ s.toFun (Matrix.of fun r _ => bases b 0 r) k 0
    have hIof : ∀ b : Fin 4, inst.rho (Iof b) = 2 := fun b => rho_eq_N_of_affine_basis inst s (bases b) (hbases_ind b)
    -- Convex combination `(1/4) ∑_b 1_{Iof b} ∈ conv{...}` dominates `s.coordEntropyVec`!
    let v : Fin K → ℝ := ∑ b : Fin 4, ((1 : ℝ) / 4) • indicatorVec (Iof b)
    have hv_mem : v ∈ convexHull ℝ {u : Fin K → ℝ | ∃ I : Finset (Fin K), inst.rho I = 2 ∧ u = indicatorVec I} :=
      (convex_convexHull ℝ _).sum_mem (fun _ _ => by norm_num) (by norm_num)
        fun b _ => subset_convexHull ℝ _ ⟨Iof b, hIof b, rfl⟩
    refine ⟨v, hv_mem, fun k => ?_⟩
    -- Identify `s_k` with a Boolean function `g : Fin 4 → ZMod 2`, `g j = s(pts j) k 0`.
    let g : Fin 4 → ZMod 2 := fun j => s.toFun (Matrix.of fun r _ => pts j r) k 0
    let m := (Finset.univ.filter fun j : Fin 4 => g j = 1).card
    have hEnt : s.coordEntropyVec k = binEntRat m 4 := by
      simp only [DetSection.coordEntropyVec, Nat.cast_one, div_one]
      let e4 : Matrix (Fin 2) (Fin 1) (ZMod 2) ≃ Fin 4 :=
        { toFun := fun u =>
            if u 0 0 = 0 then (if u 1 0 = 0 then 0 else 2) else (if u 1 0 = 0 then 1 else 3)
          invFun := fun j => Matrix.of fun r _ => pts j r
          left_inv := fun u => by
            ext r c; fin_cases c
            have h0 : u 0 0 = 0 ∨ u 0 0 = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) _
            have h1 : u 1 0 = 0 ∨ u 1 0 = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) _
            rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> fin_cases r <;> simp [pts, h0, h1]
          right_inv := fun j => by fin_cases j <;> decide }
      let e2 : (Fin 1 → ZMod 2) ≃ ZMod 2 :=
        { toFun := fun w => w 0, invFun := fun z _ => z,
          left_inv := fun w => by ext i; fin_cases i; rfl, right_inv := fun _ => rfl }
      have h1 : Hq (Fintype.card (ZMod 2)) (ProbDist.uniform (α := Matrix (Fin 2) (Fin 1) (ZMod 2)))
          (fun u => s.toFun u k) =
          Hq (Fintype.card (ZMod 2)) (ProbDist.uniform (α := Matrix (Fin 2) (Fin 1) (ZMod 2)))
          (fun u => s.toFun u k 0) := by
        unfold Hq; congr 1; exact (H2_congr_equiv _ (fun u => s.toFun u k) e2).symm
      rw [h1]
      have h2 : Hq (Fintype.card (ZMod 2)) (ProbDist.uniform (α := Matrix (Fin 2) (Fin 1) (ZMod 2)))
          (fun u => s.toFun u k 0) =
          Hq (Fintype.card (ZMod 2)) (ProbDist.uniform (α := Fin 4)) g := by
        unfold Hq; congr 1
        have hmap : (ProbDist.uniform (α := Matrix (Fin 2) (Fin 1) (ZMod 2))).map (fun u => s.toFun u k 0) =
            (ProbDist.uniform (α := Fin 4)).map g := by
          apply probDist_ext; intro z
          rw [map_uniform_pmf, map_uniform_pmf]
          have hcard_eq : (Finset.univ.filter fun u => s.toFun u k 0 = z).card =
              (Finset.univ.filter fun j : Fin 4 => g j = z).card :=
            Finset.card_bij (fun u _ => e4 u)
              (fun u hu => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
                have heq : e4.symm (e4 u) = u := e4.symm_apply_apply u
                change s.toFun (e4.symm (e4 u)) k 0 = z
                rw [heq]; exact hu)
              (fun _ _ _ _ h => e4.injective h)
              (fun j hj => ⟨e4.symm j,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
                e4.apply_symm_apply j⟩)
          have htot : Fintype.card (Matrix (Fin 2) (Fin 1) (ZMod 2)) = Fintype.card (Fin 4) :=
            Fintype.card_congr e4
          rw [hcard_eq, htot]
        unfold H2; rw [hmap]
      rw [h2, Hq_bool_eq_binEntRat g]
      rfl
    rw [hEnt]
    -- Compute `v k`: if `m ∈ {0, 4}`, `v k = 0`; if `m ∈ {1, 3}`, `v k = 3/4 ≤ binEntRat 1 4`; if `m = 2`, `v k ≤ 1 = binEntRat 2 4`!
    have hm_le : m ≤ 4 := Finset.card_le_univ _
    have hvk_le : ∀ b : Fin 4, indicatorVec (Iof b) k ≤ 1 := fun b => by
      dsimp only [indicatorVec]; split_ifs <;> norm_num
    have hpts_base : ∀ (b : Fin 4) (i : Fin 2), ∃ j1 j2 : Fin 4, bases b i.succ = pts j1 ∧ bases b 0 = pts j2 := by
      decide
    by_cases hm0 : m = 0
    · have hg0 : ∀ j : Fin 4, g j = 0 := fun j => by
        have hnot : g j ≠ 1 := fun h1 => by
          have : 0 < m := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
          omega
        exact (by decide : ∀ z : ZMod 2, z ≠ 1 → z = 0) _ hnot
      have hvk0 : v k = 0 := by
        simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun b _ => ?_
        have hnot : k ∉ Iof b := by
          simp only [Iof, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not]
          intro i
          obtain ⟨j1, j2, h1, h2⟩ := hpts_base b i
          rw [h1, h2]
          exact (hg0 j1).trans (hg0 j2).symm
        simp [indicatorVec, hnot]
      rw [hvk0]; simp [binEntRat, hm0]
    · by_cases hm4 : m = 4
      · have hg1 : ∀ j : Fin 4, g j = 1 := fun j => by
          have hall : Finset.univ.filter (fun j : Fin 4 => g j = 1) = Finset.univ :=
            Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
          have hmem : j ∈ Finset.univ.filter (fun j : Fin 4 => g j = 1) := by rw [hall]; exact Finset.mem_univ j
          exact (Finset.mem_filter.mp hmem).2
        have hvk0 : v k = 0 := by
          simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero fun b _ => ?_
          have hnot : k ∉ Iof b := by
            simp only [Iof, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not]
            intro i
            obtain ⟨j1, j2, h1, h2⟩ := hpts_base b i
            rw [h1, h2]
            exact (hg1 j1).trans (hg1 j2).symm
          simp [indicatorVec, hnot]
        rw [hvk0]; simp [binEntRat, hm4]
      · by_cases hm2 : m = 2
        · have hbin2 : binEntRat 2 4 = 1 := by
            simp only [binEntRat, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 4 by omega, or_self, ↓reduceIte]
            norm_num [log2]
            have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
            rw [hlog]; field_simp [ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne' ]; ring
          rw [hm2, hbin2]
          simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          calc ∑ b : Fin 4, (1 : ℝ) / 4 * indicatorVec (Iof b) k
              ≤ ∑ _b : Fin 4, (1 : ℝ) / 4 * 1 := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hvk_le b) (by norm_num)
            _ = 1 := by norm_num
        · -- `m = 1` or `m = 3`: the unique minority element is missed by 1 of the 4 bases, so `v k ≤ 3/4`!
          have hm13 : m = 1 ∨ m = 3 := by omega
          have hex_miss : ∃ b : Fin 4, k ∉ Iof b := by
            rcases hm13 with hm1 | hm3
            · obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp hm1
              have hg_eq : ∀ j : Fin 4, g j = if j = j0 then 1 else 0 := fun j => by
                by_cases hj : j = j0
                · subst hj; rw [if_pos rfl]
                  have : j ∈ Finset.univ.filter (fun j : Fin 4 => g j = 1) := by rw [hj0]; simp
                  exact (Finset.mem_filter.mp this).2
                · rw [if_neg hj]
                  have hnot : j ∉ Finset.univ.filter (fun j : Fin 4 => g j = 1) := by rw [hj0]; simp [hj]
                  have hne1 : g j ≠ 1 := by simpa using hnot
                  exact (by decide : ∀ z : ZMod 2, z ≠ 1 → z = 0) _ hne1
              dsimp only [g] at hg_eq
              fin_cases j0
              · refine ⟨3, ?_⟩; simp only [Iof, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not]
                intro i; fin_cases i <;> (simp only [bases, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                  Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.succ_mk, Fin.val_zero, Fin.val_one,
                  show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]; rw [hg_eq, hg_eq]; decide)
              · refine ⟨2, ?_⟩; simp only [Iof, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not]
                intro i; fin_cases i <;> (simp only [bases, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                  Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.succ_mk, Fin.val_zero, Fin.val_one,
                  show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]; rw [hg_eq, hg_eq]; decide)
              · refine ⟨1, ?_⟩; simp only [Iof, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not]
                intro i; fin_cases i <;> (simp only [bases, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                  Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.succ_mk, Fin.val_zero, Fin.val_one,
                  show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]; rw [hg_eq, hg_eq]; decide)
              · refine ⟨0, ?_⟩; simp only [Iof, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not]
                intro i; fin_cases i <;> (simp only [bases, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                  Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.succ_mk, Fin.val_zero, Fin.val_one,
                  show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]; rw [hg_eq, hg_eq]; decide)
            · have hcomp1 : (Finset.univ.filter fun j : Fin 4 => g j ≠ 1).card = 1 := by
                have htot := card_filter_add_not (fun j : Fin 4 => g j = 1)
                have hm_def : (Finset.univ.filter fun j : Fin 4 => g j = 1).card = m := rfl
                rw [hm_def, Fintype.card_fin] at htot
                change (Finset.univ.filter fun j : Fin 4 => ¬ g j = 1).card = 1
                omega
              obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp hcomp1
              have hg_eq : ∀ j : Fin 4, g j = if j = j0 then 0 else 1 := fun j => by
                by_cases hj : j = j0
                · subst hj; rw [if_pos rfl]
                  have : j ∈ Finset.univ.filter (fun j : Fin 4 => g j ≠ 1) := by rw [hj0]; simp
                  exact (by decide : ∀ z : ZMod 2, z ≠ 1 → z = 0) _ (Finset.mem_filter.mp this).2
                · rw [if_neg hj]
                  have hnot : j ∉ Finset.univ.filter (fun j : Fin 4 => g j ≠ 1) := by rw [hj0]; simp [hj]
                  simpa using hnot
              dsimp only [g] at hg_eq
              fin_cases j0
              · refine ⟨3, ?_⟩; simp only [Iof, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not]
                intro i; fin_cases i <;> (simp only [bases, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                  Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.succ_mk, Fin.val_zero, Fin.val_one,
                  show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]; rw [hg_eq, hg_eq]; decide)
              · refine ⟨2, ?_⟩; simp only [Iof, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not]
                intro i; fin_cases i <;> (simp only [bases, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                  Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.succ_mk, Fin.val_zero, Fin.val_one,
                  show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]; rw [hg_eq, hg_eq]; decide)
              · refine ⟨1, ?_⟩; simp only [Iof, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not]
                intro i; fin_cases i <;> (simp only [bases, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                  Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.succ_mk, Fin.val_zero, Fin.val_one,
                  show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]; rw [hg_eq, hg_eq]; decide)
              · refine ⟨0, ?_⟩; simp only [Iof, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not]
                intro i; fin_cases i <;> (simp only [bases, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                  Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.succ_mk, Fin.val_zero, Fin.val_one,
                  show (⟨1, by omega⟩ : Fin 3) = 1 from rfl, show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]; rw [hg_eq, hg_eq]; decide)
          obtain ⟨b0, hb0⟩ := hex_miss
          have hvk_le34 : v k ≤ 3 / 4 := by
            simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b0)]
            have h0 : indicatorVec (Iof b0) k = 0 := if_neg hb0
            rw [h0, mul_zero, zero_add]
            calc ∑ b ∈ Finset.univ.erase b0, (1 : ℝ) / 4 * indicatorVec (Iof b) k
                ≤ ∑ _b ∈ Finset.univ.erase b0, (1 : ℝ) / 4 * 1 :=
                  Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hvk_le b) (by norm_num)
              _ = 3 / 4 := by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]; norm_num
          have h34_le : (3 : ℝ) / 4 ≤ binEntRat m 4 := by
            rcases hm13 with hm1 | hm3
            · rw [hm1]; exact rat_le_binEntRat 3 4 1 4 (by omega) (by omega) (by omega) (by norm_num)
            · rw [hm3]; exact rat_le_binEntRat 3 4 3 4 (by omega) (by omega) (by omega) (by norm_num)
          linarith
  · -- `N = 3`: uniform average over all 56 affine bases of `𝔽₂³` via `suite1a_all256_ok`!
    let natToV3 (a : ℕ) : Fin 3 → ZMod 2 := fun r =>
      if (a >>> r.val) &&& 1 != 0 then 1 else 0
    -- Decode each 8-bit mask `bm ∈ affineBases3` into its 4 sorted vertices `a < b < c < d`.
    let maskToVerts (bm : ℕ) : List ℕ := (List.range 8).filter (fun a => (bm >>> a) &&& 1 != 0)
    have hbm_ok : affineBases3.all (fun bm =>
        let vs := maskToVerts bm
        vs.length == 4 &&
        (let a := vs.getD 0 0; let b := vs.getD 1 0; let c := vs.getD 2 0; let d := vs.getD 3 0
         a < 8 && b < 8 && c < 8 && d < 8 &&
         ((b ^^^ a) != 0) && ((c ^^^ a) != 0) && ((d ^^^ a) != 0) &&
         ((b ^^^ a) != (c ^^^ a)) && ((b ^^^ a) != (d ^^^ a)) && ((c ^^^ a) != (d ^^^ a)) &&
         (((b ^^^ a) ^^^ (c ^^^ a)) != (d ^^^ a)))) = true := by decide
    let IofMask (bm : ℕ) : Finset (Fin K) :=
      let vs := maskToVerts bm
      let a := vs.getD 0 0; let b := vs.getD 1 0; let c := vs.getD 2 0; let d := vs.getD 3 0
      Finset.univ.filter fun k : Fin K =>
        s.toFun (Matrix.of fun r _ => natToV3 b r) k 0 ≠ s.toFun (Matrix.of fun r _ => natToV3 a r) k 0 ∨
        s.toFun (Matrix.of fun r _ => natToV3 c r) k 0 ≠ s.toFun (Matrix.of fun r _ => natToV3 a r) k 0 ∨
        s.toFun (Matrix.of fun r _ => natToV3 d r) k 0 ≠ s.toFun (Matrix.of fun r _ => natToV3 a r) k 0
    -- Helper: `natToV3 (x ^^^ y) = natToV3 x - natToV3 y` over `ZMod 2` for `x, y < 8`.
    have hxor_v3 : ∀ x y : ℕ, x < 8 → y < 8 → ∀ r : Fin 3,
        natToV3 (x ^^^ y) r = natToV3 x r - natToV3 y r := by
      have htab : ∀ x : Fin 8, ∀ y : Fin 8, ∀ r : Fin 3,
          natToV3 (x.val ^^^ y.val) r = natToV3 x.val r - natToV3 y.val r := by decide
      intro x y hx hy r; exact htab ⟨x, hx⟩ ⟨y, hy⟩ r
    have hbm_rho : ∀ bm ∈ affineBases3, inst.rho (IofMask bm) = 3 := by
      intro bm hbm
      have hok := List.all_eq_true.mp hbm_ok bm hbm
      simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hok
      let vs := maskToVerts bm
      let a := vs.getD 0 0; let b := vs.getD 1 0; let c := vs.getD 2 0; let d := vs.getD 3 0
      let B : Fin 4 → (Fin 3 → ZMod 2) := ![natToV3 a, natToV3 b, natToV3 c, natToV3 d]
      have hB : LinearIndependent (ZMod 2) (fun i : Fin 3 => B i.succ - B 0) := by
        -- Purely a `ZMod 2` 3-vector independence check from `hok`!
        have htab : ∀ v1 v2 v3 : Fin 8,
            v1.val ≠ 0 → v2.val ≠ 0 → v3.val ≠ 0 →
            v1.val ≠ v2.val → v1.val ≠ v3.val → v2.val ≠ v3.val →
            (v1.val ^^^ v2.val) ≠ v3.val →
            ∀ c0 c1 c2 : ZMod 2,
              (∀ r : Fin 3, c0 * natToV3 v1.val r + c1 * natToV3 v2.val r + c2 * natToV3 v3.val r = 0) →
              c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by decide
        rcases hok with ⟨hvs_len, ha8, hb8, hc8, hd8, hba_ne0, hca_ne0, hda_ne0, hba_ca, hba_da, hca_da, hxor_ne⟩
        have hba8 : b ^^^ a < 8 := Nat.xor_lt_two_pow (n := 3) hb8 ha8
        have hca8 : c ^^^ a < 8 := Nat.xor_lt_two_pow (n := 3) hc8 ha8
        have hda8 : d ^^^ a < 8 := Nat.xor_lt_two_pow (n := 3) hd8 ha8
        rw [Fintype.linearIndependent_iff]; intro g hg
        have hlin : ∀ r : Fin 3, g 0 * natToV3 (b ^^^ a) r + g 1 * natToV3 (c ^^^ a) r + g 2 * natToV3 (d ^^^ a) r = 0 := by
          intro r
          have hr := congrFun hg r
          simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
            Pi.zero_apply, B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons] at hr
          rw [hxor_v3 b a hb8 ha8 r, hxor_v3 c a hc8 ha8 r, hxor_v3 d a hd8 ha8 r]
          exact hr
        obtain ⟨h0, h1, h2⟩ := htab ⟨b ^^^ a, hba8⟩ ⟨c ^^^ a, hca8⟩ ⟨d ^^^ a, hda8⟩
          hba_ne0 hca_ne0 hda_ne0 hba_ca hba_da hca_da hxor_ne (g 0) (g 1) (g 2) hlin
        intro i; fin_cases i <;> assumption
      have hIeq : IofMask bm = Finset.univ.filter (fun k : Fin K => ∃ i : Fin 3,
          s.toFun (Matrix.of fun r _ => B i.succ r) k 0 ≠ s.toFun (Matrix.of fun r _ => B 0 r) k 0) := by
        ext k; simp only [IofMask, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (h | h | h)
          · exact ⟨0, h⟩
          · exact ⟨1, h⟩
          · exact ⟨2, h⟩
        · rintro ⟨i, hi⟩; fin_cases i
          · exact Or.inl hi
          · exact Or.inr (Or.inl hi)
          · exact Or.inr (Or.inr hi)
      rw [hIeq]; exact rho_eq_N_of_affine_basis inst s B hB
    -- Form the uniform convex combination over all 56 masks in `affineBases3`!
    let v : Fin K → ℝ := ∑ i : Fin affineBases3.length, ((1 : ℝ) / 56) • indicatorVec (IofMask affineBases3[i])
    have hv_mem : v ∈ convexHull ℝ {u : Fin K → ℝ | ∃ I : Finset (Fin K), inst.rho I = 3 ∧ u = indicatorVec I} :=
      (convex_convexHull ℝ _).sum_mem (fun _ _ => by norm_num) (by simp [affineBases3_len])
        fun i _ => subset_convexHull ℝ _ ⟨IofMask affineBases3[i], hbm_rho _ (List.getElem_mem _), rfl⟩
    refine ⟨v, hv_mem, fun k => ?_⟩
    -- Encode `s_k` as an 8-bit mask `mk < 256`!
    let g : Fin 8 → ZMod 2 := fun a => s.toFun (Matrix.of fun r _ => natToV3 a.val r) k 0
    let mk : ℕ := (List.range 8).foldl (fun acc a =>
      if h : a < 8 then if g ⟨a, h⟩ = 1 then acc ||| (1 <<< a) else acc else acc) 0
    have hmk_lt : mk < 256 := by
      have hfold : ∀ (l : List ℕ) (acc : ℕ), acc < 2 ^ 8 → (∀ a ∈ l, a < 8) →
          l.foldl (fun acc a => if h : a < 8 then if g ⟨a, h⟩ = 1 then acc ||| (1 <<< a) else acc else acc) acc < 2 ^ 8 := by
        intro l; induction l with
        | nil => intro acc hacc _; exact hacc
        | cons a t ih =>
          intro acc hacc hl
          simp only [List.foldl_cons]
          refine ih _ ?_ (fun x hx => hl x (List.mem_cons_of_mem a hx))
          have ha : a < 8 := hl a List.mem_cons_self
          rw [dif_pos ha]
          split_ifs
          · have h1 : 1 <<< a < 2 ^ 8 := (by decide : ∀ x : Fin 8, 1 <<< x.val < 2 ^ 8) ⟨a, ha⟩
            exact Nat.or_lt_two_pow hacc h1
          · exact hacc
      exact hfold (List.range 8) 0 (by norm_num) (fun x hx => List.mem_range.mp hx)
    have hmk_bit : ∀ a : Fin 8, ((mk >>> a.val) &&& 1 != 0) = true ↔ g a = 1 := by
      have hbit_or8 : ∀ (x y j : ℕ), y < 8 → j < 8 →
          ((((x ||| (1 <<< y)) >>> j) &&& 1) != 0) = ((((x >>> j) &&& 1) != 0) || (y == j)) := by
        intro x y j hy hj
        have h1 : ((x ||| (1 <<< y)) >>> j) &&& 1 = (((x >>> j) &&& 1) ||| (((1 <<< y) >>> j) &&& 1)) :=
          Nat.eq_of_testBit_eq fun i => by
            simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight]
            cases x.testBit (j + i) <;> cases (1 <<< y).testBit (j + i) <;> cases (1 : ℕ).testBit i <;> rfl
        rw [h1]
        have hdec1 : ∀ b1 b2 : Fin 2, (((b1.val ||| b2.val) != 0) = ((b1.val != 0) || (b2.val != 0))) := by decide
        have hb1 : (x >>> j) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by norm_num)
        have hb2 : ((1 <<< y) >>> j) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by norm_num)
        rw [hdec1 ⟨_, hb1⟩ ⟨_, hb2⟩]
        have h2 : ∀ (y' j' : Fin 8), ((((1 <<< y'.val) >>> j'.val) &&& 1) != 0) = (y'.val == j'.val) := by decide
        rw [h2 ⟨y, hy⟩ ⟨j, hj⟩]
      intro a
      have hfold : ∀ (l : List ℕ) (acc : ℕ), (∀ x ∈ l, x < 8) →
          ((((l.foldl (fun acc x => if h : x < 8 then if g ⟨x, h⟩ = 1 then acc ||| (1 <<< x) else acc else acc) acc) >>> a.val) &&& 1 != 0) = true ↔
            (((acc >>> a.val) &&& 1 != 0) = true ∨ ∃ h : a.val ∈ l, g a = 1)) := by
        intro l; induction l with
        | nil => intro acc _; simp
        | cons x t ih =>
          intro acc hl
          have hx8 : x < 8 := hl x List.mem_cons_self
          simp only [List.foldl_cons, dif_pos hx8]
          rw [ih _ (fun y hy => hl y (List.mem_cons_of_mem x hy))]
          by_cases hgx : g ⟨x, hx8⟩ = 1
          · rw [if_pos hgx, hbit_or8 acc x a.val hx8 a.isLt]
            simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons]
            constructor
            · rintro ((h1 | h2) | ⟨ht, hga⟩)
              · left; exact h1
              · right; exact ⟨Or.inl h2.symm, by convert hgx using 2; exact Fin.ext h2.symm⟩
              · right; exact ⟨Or.inr ht, hga⟩
            · rintro (h1 | ⟨rfl | ht, hga⟩)
              · left; left; exact h1
              · left; right; rfl
              · right; exact ⟨ht, hga⟩
          · rw [if_neg hgx]
            simp only [List.mem_cons]
            constructor
            · rintro (h1 | ⟨ht, hga⟩)
              · left; exact h1
              · right; exact ⟨Or.inr ht, hga⟩
            · rintro (h1 | ⟨rfl | ht, hga⟩)
              · left; exact h1
              · exact absurd hga hgx
              · right; exact ⟨ht, hga⟩
      rw [hfold (List.range 8) 0 (fun x hx => List.mem_range.mp hx)]
      simp [a.isLt]
    -- Relate `v k` to `hitCount3 mk / 56`!
    have hhit_iff : ∀ bm ∈ affineBases3,
        k ∈ IofMask bm ↔ ((bm &&& mk) != bm && (bm &&& (255 ^^^ mk)) != bm) = true := by
      intro bm hbm
      -- Both sides hold iff `g` is NOT constant on the 4 vertices of `bm`!
      have hok := List.all_eq_true.mp hbm_ok bm hbm
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
      have hbm_lt : bm < 256 := by
        have : affineBases3.all (· < 256) = true := by decide
        exact of_decide_eq_true (List.all_eq_true.mp this bm hbm)
      have hbit_and : ∀ (x y : ℕ), x < 256 → y < 256 →
          ((x &&& y) == x) = (List.range 8).all (fun i => !((x >>> i) &&& 1 != 0) || ((y >>> i) &&& 1 != 0)) := by
        intro x y hx hy
        rw [Bool.eq_iff_iff, beq_iff_eq, List.all_eq_true]
        constructor
        · intro h i hi
          have hi8 := List.mem_range.mp hi
          simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne]
          by_cases hxi : (x >>> i) &&& 1 = 0
          · left; exact Bool.eq_false_iff.mpr (by simpa using hxi)
          · right
            have hbi : ((x &&& y) >>> i) &&& 1 = (x >>> i) &&& 1 := by rw [h]
            rw [Nat.shiftRight_and_distrib] at hbi
            have h0 : ((x >>> i) &&& (y >>> i)) &&& 1 = ((x >>> i) &&& 1) &&& ((y >>> i) &&& 1) :=
              Nat.eq_of_testBit_eq fun k => by
                simp only [Nat.testBit_and]
                cases (x >>> i).testBit k <;> cases (y >>> i).testBit k <;> cases (1 : ℕ).testBit k <;> rfl
            rw [h0] at hbi
            intro hy0; rw [hy0, Nat.and_zero] at hbi; exact hxi hbi.symm
        · intro hall
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_and]
          by_cases hi8 : i < 8
          · have h1 := hall i (List.mem_range.mpr hi8)
            simp only [Bool.or_eq_true, Bool.not_eq_true', bne_eq_false_iff_eq, bne_iff_ne,
              Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow] at h1 ⊢
            have hx2 := Nat.mod_lt (x / 2 ^ i) (by norm_num : 0 < 2)
            have hy2 := Nat.mod_lt (y / 2 ^ i) (by norm_num : 0 < 2)
            rcases h1 with h0 | h1
            · simp [h0]
            · have hy1 : y / 2 ^ i % 2 = 1 := by omega
              simp [hy1]
          · have hx0 : x.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (by
              have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
              omega))
            simp [hx0]
      have hcomp_bit : ∀ i < 8, (((255 ^^^ mk) >>> i) &&& 1 != 0) = !((mk >>> i) &&& 1 != 0) := by
        have htab : ∀ (m' : Fin 256) (i : Fin 8),
            (((255 ^^^ m'.val) >>> i.val) &&& 1 != 0) = !((m'.val >>> i.val) &&& 1 != 0) := by decide
        intro i hi; exact htab ⟨mk, hmk_lt⟩ ⟨i, hi⟩
      -- Now match `IofMask bm` with the 4 vertices `vs = maskToVerts bm`!
      let vs := maskToVerts bm
      have hvs_len : vs.length = 4 := hok.1
      have hvs_mem : ∀ x : ℕ, x ∈ vs ↔ x < 8 ∧ ((bm >>> x) &&& 1 != 0) = true := fun x => by
        simp [vs, maskToVerts]
      have hvs_get : ∀ x ∈ vs, x = vs.getD 0 0 ∨ x = vs.getD 1 0 ∨ x = vs.getD 2 0 ∨ x = vs.getD 3 0 := by
        intro x hx
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
        have hidx4 : idx < 4 := hvs_len ▸ hidx
        have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · left; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
        · right; left; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
        · right; right; left; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
        · right; right; right; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
      have hmem0 : vs.getD 0 0 ∈ vs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact List.getElem_mem _
      have hmem1 : vs.getD 1 0 ∈ vs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact List.getElem_mem _
      have hmem2 : vs.getD 2 0 ∈ vs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact List.getElem_mem _
      have hmem3 : vs.getD 3 0 ∈ vs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact List.getElem_mem _
      have hcomp_lt : 255 ^^^ mk < 256 := Nat.xor_lt_two_pow (n := 8) (by norm_num) hmk_lt
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      have h1 := hbit_and bm mk hbm_lt hmk_lt
      have h2 := hbit_and bm (255 ^^^ mk) hbm_lt hcomp_lt
      have hne_iff : ∀ a b : ℕ, (¬ a = b) ↔ (a == b) = false := fun a b => by
        rw [beq_eq_false_iff_ne]
      rw [hne_iff, hne_iff, h1, h2, List.all_eq_false, List.all_eq_false]
      simp only [List.mem_range, IofMask, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hor
        -- At least one of `b, c, d` differs from `a` in `g`, so `g` takes both `0` and `1` on `vs`!
        have hex01 : (∃ x : ℕ, ∃ hx : x ∈ vs, g ⟨x, ((hvs_mem x).mp hx).1⟩ = 1) ∧
            (∃ y : ℕ, ∃ hy : y ∈ vs, g ⟨y, ((hvs_mem y).mp hy).1⟩ = 0) := by
          -- Directly case split on `g a = 1` vs `g a = 0`!
          have ha8 := ((hvs_mem _).mp hmem0).1
          have hb8 := ((hvs_mem _).mp hmem1).1
          have hc8 := ((hvs_mem _).mp hmem2).1
          have hd8 := ((hvs_mem _).mp hmem3).1
          have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
          rcases hz2 (g ⟨vs.getD 0 0, ha8⟩) with hga | hga
          · refine ⟨?_, ⟨vs.getD 0 0, hmem0, hga⟩⟩
            rcases hor with hne | hne | hne
            · exact ⟨vs.getD 1 0, hmem1, (hz2 _).resolve_left (fun h => hne (by change g ⟨vs.getD 1 0, hb8⟩ = g ⟨vs.getD 0 0, ha8⟩; rw [h, hga]))⟩
            · exact ⟨vs.getD 2 0, hmem2, (hz2 _).resolve_left (fun h => hne (by change g ⟨vs.getD 2 0, hc8⟩ = g ⟨vs.getD 0 0, ha8⟩; rw [h, hga]))⟩
            · exact ⟨vs.getD 3 0, hmem3, (hz2 _).resolve_left (fun h => hne (by change g ⟨vs.getD 3 0, hd8⟩ = g ⟨vs.getD 0 0, ha8⟩; rw [h, hga]))⟩
          · refine ⟨⟨vs.getD 0 0, hmem0, hga⟩, ?_⟩
            rcases hor with hne | hne | hne
            · exact ⟨vs.getD 1 0, hmem1, (hz2 _).resolve_right (fun h => hne (by change g ⟨vs.getD 1 0, hb8⟩ = g ⟨vs.getD 0 0, ha8⟩; rw [h, hga]))⟩
            · exact ⟨vs.getD 2 0, hmem2, (hz2 _).resolve_right (fun h => hne (by change g ⟨vs.getD 2 0, hc8⟩ = g ⟨vs.getD 0 0, ha8⟩; rw [h, hga]))⟩
            · exact ⟨vs.getD 3 0, hmem3, (hz2 _).resolve_right (fun h => hne (by change g ⟨vs.getD 3 0, hd8⟩ = g ⟨vs.getD 0 0, ha8⟩; rw [h, hga]))⟩
        rcases hex01 with ⟨⟨x, hx, hgx1⟩, ⟨y, hy, hgy0⟩⟩
        constructor
        · refine ⟨y, ((hvs_mem y).mp hy).1, ?_⟩
          have hby := ((hvs_mem y).mp hy).2
          have hmy : ((mk >>> y) &&& 1 != 0) = false := Bool.eq_false_iff.mpr fun h => by
            have := (hmk_bit ⟨y, ((hvs_mem y).mp hy).1⟩).mp h; rw [hgy0] at this; exact zero_ne_one this
          rw [hby, hmy]; decide
        · refine ⟨x, ((hvs_mem x).mp hx).1, ?_⟩
          have hbx := ((hvs_mem x).mp hx).2
          have hmx : (((255 ^^^ mk) >>> x) &&& 1 != 0) = false := by
            rw [hcomp_bit x ((hvs_mem x).mp hx).1, (hmk_bit ⟨x, ((hvs_mem x).mp hx).1⟩).mpr hgx1]; rfl
          rw [hbx, hmx]; decide
      · rintro ⟨⟨y, hy8, hby_my⟩, ⟨x, hx8, hbx_mx⟩⟩
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hby_my hbx_mx
        have hby : ((bm >>> y) &&& 1 != 0) = true := by
          cases h : ((bm >>> y) &&& 1 != 0)
          · exact absurd h hby_my.1
          · rfl
        have hmy : ((mk >>> y) &&& 1 != 0) = false := Bool.eq_false_iff.mpr hby_my.2
        have hbx : ((bm >>> x) &&& 1 != 0) = true := by
          cases h : ((bm >>> x) &&& 1 != 0)
          · exact absurd h hbx_mx.1
          · rfl
        have hmx : (((255 ^^^ mk) >>> x) &&& 1 != 0) = false := Bool.eq_false_iff.mpr hbx_mx.2
        have hx_mem : x ∈ vs := (hvs_mem x).mpr ⟨hx8, hbx⟩
        have hy_mem : y ∈ vs := (hvs_mem y).mpr ⟨hy8, hby⟩
        have hgx1 : g ⟨x, hx8⟩ = 1 := by
          rw [hcomp_bit x hx8] at hmx
          exact (hmk_bit ⟨x, hx8⟩).mp (by simpa using hmx)
        have hgy0 : g ⟨y, hy8⟩ = 0 := by
          have hne1 : g ⟨y, hy8⟩ ≠ 1 := fun h => by
            have := (hmk_bit ⟨y, hy8⟩).mpr h; rw [hmy] at this; exact Bool.false_ne_true this
          exact (by decide : ∀ z : ZMod 2, z ≠ 1 → z = 0) _ hne1
        by_contra hconst; push_neg at hconst
        have hall_eq : ∀ z ∈ vs, ∀ hz : z < 8, g ⟨z, hz⟩ = g ⟨vs.getD 0 0, ((hvs_mem _).mp hmem0).1⟩ := fun z hz hz8 => by
          rcases hvs_get z hz with rfl | rfl | rfl | rfl
          · rfl
          · exact hconst.1
          · exact hconst.2.1
          · exact hconst.2.2
        have h1 := hall_eq x hx_mem hx8
        have h2 := hall_eq y hy_mem hy8
        rw [hgx1] at h1; rw [hgy0] at h2
        exact zero_ne_one (h2.trans h1.symm)
    -- Therefore `v k = hitCount3 mk / 56 ≤ boundNum3 (popcnt mk) / 56 ≤ binEntRat (popcnt mk) 8 = s.coordEntropyVec k`!
    have hvk_eq : v k = (hitCount3 mk : ℝ) / 56 := by
      simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [one_div, inv_mul_eq_div]
      congr 1
      have hcnt : ∑ i : Fin affineBases3.length, indicatorVec (IofMask affineBases3[i]) k =
          ((affineBases3.filter fun bm => (bm &&& mk) != bm && (bm &&& (255 ^^^ mk)) != bm).length : ℝ) := by
        have h1 : ∀ (l : List ℕ), (∀ bm ∈ l, k ∈ IofMask bm ↔ ((bm &&& mk) != bm && (bm &&& (255 ^^^ mk)) != bm) = true) →
            ∑ i : Fin l.length, indicatorVec (IofMask l[i]) k =
              ((l.filter fun bm => (bm &&& mk) != bm && (bm &&& (255 ^^^ mk)) != bm).length : ℝ) := by
          intro l; induction l with
          | nil => intro _; simp
          | cons a t ih =>
            intro hall
            change ∑ i : Fin (t.length + 1), indicatorVec (IofMask (a :: t)[i]) k = _
            rw [Fin.sum_univ_succ, List.filter_cons]
            have ha := hall a List.mem_cons_self
            have ht := ih (fun bm hbm => hall bm (List.mem_cons_of_mem a hbm))
            have hget0 : (a :: t)[(0 : Fin (t.length + 1))] = a := rfl
            have hgets : ∀ i : Fin t.length, (a :: t)[i.succ] = t[i] := fun _ => rfl
            simp_rw [hget0, hgets]
            rw [ht]
            by_cases hka : k ∈ IofMask a
            · rw [if_pos (ha.mp hka), List.length_cons, Nat.cast_add, Nat.cast_one]
              simp only [indicatorVec, hka, ↓reduceIte]; ring
            · have hf : ((a &&& mk) != a && (a &&& (255 ^^^ mk)) != a) = false :=
                Bool.eq_false_iff.mpr (mt ha.mpr hka)
              rw [if_neg (by rw [hf]; exact Bool.false_ne_true)]
              dsimp only [indicatorVec]; rw [if_neg hka, zero_add]
        exact h1 affineBases3 hhit_iff
      exact hcnt
    have hhit_le : hitCount3 mk ≤ boundNum3 (popcnt mk) :=
      of_decide_eq_true (List.all_eq_true.mp suite1a_all256_ok mk (List.mem_range.mpr hmk_lt))
    have hpop_eq : popcnt mk = (Finset.univ.filter fun a : Fin 8 => g a = 1).card := by
      have htab : ∀ m' : Fin 256, popcnt m'.val =
          ((List.range 8).filter fun a => (m'.val >>> a) &&& 1 != 0).length := by decide
      rw [htab ⟨mk, hmk_lt⟩]
      have hlen : ((List.range 8).filter fun a => (mk >>> a) &&& 1 != 0).length =
          (Finset.univ.filter fun a : Fin 8 => ((mk >>> a.val) &&& 1 != 0) = true).card := by
        have hnodup : ((List.range 8).filter fun a => (mk >>> a) &&& 1 != 0).Nodup :=
          List.nodup_range.filter _
        rw [← List.toFinset_card_of_nodup hnodup]
        refine Finset.card_bij (fun a ha => ⟨a, (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp ha)).1)⟩)
          (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (List.mem_filter.mp (List.mem_toFinset.mp ha)).2⟩)
          (fun _ _ _ _ h => congrArg Fin.val h)
          (fun a ha => ⟨a.val, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr a.isLt, (Finset.mem_filter.mp ha).2⟩), Fin.ext rfl⟩)
      rw [hlen]
      congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hmk_bit a
    -- Relate `s.coordEntropyVec k` to `binEntRat (popcnt mk) 8`!
    have hEnt : s.coordEntropyVec k = binEntRat (popcnt mk) 8 := by
      simp only [DetSection.coordEntropyVec, Nat.cast_one, div_one]
      let e8 : Matrix (Fin 3) (Fin 1) (ZMod 2) ≃ Fin 8 :=
        { toFun := fun u =>
            ⟨(if u 0 0 = 1 then 1 else 0) + (if u 1 0 = 1 then 2 else 0) + (if u 2 0 = 1 then 4 else 0), by
              split_ifs <;> omega⟩
          invFun := fun a => Matrix.of fun r _ => natToV3 a.val r
          left_inv := fun u => by
            ext r c; fin_cases c
            have h0 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (u 0 0)
            have h1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (u 1 0)
            have h2 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (u 2 0)
            rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
              fin_cases r <;> simp [natToV3, h0, h1, h2]
          right_inv := fun a => by
            fin_cases a <;> rfl }
      let e2 : (Fin 1 → ZMod 2) ≃ ZMod 2 :=
        { toFun := fun w => w 0, invFun := fun z _ => z,
          left_inv := fun w => by ext i; fin_cases i; rfl, right_inv := fun _ => rfl }
      have h1 : Hq (Fintype.card (ZMod 2)) (ProbDist.uniform (α := Matrix (Fin 3) (Fin 1) (ZMod 2)))
          (fun u => s.toFun u k) =
          Hq (Fintype.card (ZMod 2)) (ProbDist.uniform (α := Matrix (Fin 3) (Fin 1) (ZMod 2)))
          (fun u => s.toFun u k 0) := by
        unfold Hq; congr 1; exact (H2_congr_equiv _ (fun u => s.toFun u k) e2).symm
      rw [h1]
      have h2 : Hq (Fintype.card (ZMod 2)) (ProbDist.uniform (α := Matrix (Fin 3) (Fin 1) (ZMod 2)))
          (fun u => s.toFun u k 0) =
          Hq (Fintype.card (ZMod 2)) (ProbDist.uniform (α := Fin 8)) g := by
        unfold Hq; congr 1
        have hmap : (ProbDist.uniform (α := Matrix (Fin 3) (Fin 1) (ZMod 2))).map (fun u => s.toFun u k 0) =
            (ProbDist.uniform (α := Fin 8)).map g := by
          apply probDist_ext; intro z
          rw [map_uniform_pmf, map_uniform_pmf]
          have hcard_eq : (Finset.univ.filter fun u => s.toFun u k 0 = z).card =
              (Finset.univ.filter fun a : Fin 8 => g a = z).card :=
            Finset.card_bij (fun u _ => e8 u)
              (fun u hu => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
                have heq : e8.symm (e8 u) = u := e8.symm_apply_apply u
                change s.toFun (e8.symm (e8 u)) k 0 = z
                rw [heq]; exact hu)
              (fun _ _ _ _ h => e8.injective h)
              (fun a ha => ⟨e8.symm a,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩,
                e8.apply_symm_apply a⟩)
          have htot : Fintype.card (Matrix (Fin 3) (Fin 1) (ZMod 2)) = Fintype.card (Fin 8) :=
            Fintype.card_congr e8
          rw [hcard_eq, htot]
        unfold H2; rw [hmap]
      rw [h2, Hq_bool_eq_binEntRat g, hpop_eq]; rfl
    rw [hvk_eq, hEnt]
    have hstep : (hitCount3 mk : ℝ) / 56 ≤ (boundNum3 (popcnt mk) : ℝ) / 56 :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hhit_le) (by norm_num)
    refine le_trans hstep ?_
    have hpop_le : popcnt mk ≤ 8 := by rw [hpop_eq]; exact Finset.card_le_univ _
    have hcases_m : popcnt mk = 0 ∨ popcnt mk = 1 ∨ popcnt mk = 2 ∨ popcnt mk = 3 ∨
        popcnt mk = 4 ∨ popcnt mk = 5 ∨ popcnt mk = 6 ∨ popcnt mk = 7 ∨ popcnt mk = 8 := by omega
    rcases hcases_m with h | h | h | h | h | h | h | h | h <;> rw [h]
    · simp [boundNum3, binEntRat]
    · have := rat_le_binEntRat 1 2 1 8 (by omega) (by omega) (by omega) (by norm_num)
      simpa [boundNum3] using (by norm_num : (28 : ℝ) / 56 = 1 / 2) ▸ this
    · have := rat_le_binEntRat 11 14 2 8 (by omega) (by omega) (by omega) (by norm_num)
      simpa [boundNum3] using (by norm_num : (44 : ℝ) / 56 = 11 / 14) ▸ this
    · have := rat_le_binEntRat 13 14 3 8 (by omega) (by omega) (by omega) (by norm_num)
      simpa [boundNum3] using (by norm_num : (52 : ℝ) / 56 = 13 / 14) ▸ this
    · have hbin4 : binEntRat 4 8 = 1 := by
        simp only [binEntRat, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 8 by omega, or_self, ↓reduceIte]
        norm_num [log2]
        have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
        rw [hlog]; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']; ring
      rw [hbin4]; norm_num [boundNum3]
    · have := rat_le_binEntRat 13 14 5 8 (by omega) (by omega) (by omega) (by norm_num)
      simpa [boundNum3] using (by norm_num : (52 : ℝ) / 56 = 13 / 14) ▸ this
    · have := rat_le_binEntRat 11 14 6 8 (by omega) (by omega) (by omega) (by norm_num)
      simpa [boundNum3] using (by norm_num : (44 : ℝ) / 56 = 11 / 14) ▸ this
    · have := rat_le_binEntRat 1 2 7 8 (by omega) (by omega) (by omega) (by norm_num)
      simpa [boundNum3] using (by norm_num : (28 : ℝ) / 56 = 1 / 2) ▸ this
    · simp [boundNum3, binEntRat]

/-- **Theorem 3(b)(ii)**: Binary `(L = 2, N = 1)` dominance `h(s) ∈ P_bin` for every deterministic section `s`
(via the 10-term exact rational dual in Suite 1b). -/
theorem thm_binary_benchmarks_b_L2_N1 {M K : ℕ} (inst : VLSAInstance (ZMod 2) M 1 K)
    (s : DetSection inst 2) :
    s.coordEntropyVec ∈ inst.P_bin := by
  -- Shift `s` by `s(0)` so `s'(0) = 0`; shifting preserves `coordEntropyVec`!
  let u0 : Matrix (Fin 1) (Fin 2) (ZMod 2) := 0
  let u1 : Matrix (Fin 1) (Fin 2) (ZMod 2) := Matrix.of ![![1, 0]]
  let u2 : Matrix (Fin 1) (Fin 2) (ZMod 2) := Matrix.of ![![0, 1]]
  let u3 : Matrix (Fin 1) (Fin 2) (ZMod 2) := Matrix.of ![![1, 1]]
  -- The 6 columns of `s'(u1), s'(u2), s'(u3)`:
  let col6 : Fin 6 → (Fin K → ZMod 2) := ![
    fun k => s.toFun u1 k 0 - s.toFun u0 k 0,
    fun k => s.toFun u1 k 1 - s.toFun u0 k 1,
    fun k => s.toFun u2 k 0 - s.toFun u0 k 0,
    fun k => s.toFun u2 k 1 - s.toFun u0 k 1,
    fun k => s.toFun u3 k 0 - s.toFun u0 k 0,
    fun k => s.toFun u3 k 1 - s.toFun u0 k 1
  ]
  have hcolF : ∀ b : Fin 6, inst.F.mulVec (col6 b) = 0 := by
    intro b
    have hdiff : ∀ (u : Matrix (Fin 1) (Fin 2) (ZMod 2)) (j : Fin 2),
        inst.F.mulVec (fun k => s.toFun u k j - s.toFun u0 k j) = 0 := fun u j => by
      ext r
      have h0 : (inst.F * (s.toFun u - s.toFun u0)) r j = 0 := by
        rw [Matrix.mul_sub, s.ker_F u, s.ker_F u0, sub_self]; rfl
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h0
    fin_cases b <;> exact hdiff _ _
  have hcolG : ∀ b : Fin 6, inst.G.mulVec (col6 b) 0 = if (gMaskL2 >>> b.val) &&& 1 != 0 then 1 else 0 := by
    have hdiff : ∀ (u : Matrix (Fin 1) (Fin 2) (ZMod 2)) (j : Fin 2),
        inst.G.mulVec (fun k => s.toFun u k j - s.toFun u0 k j) 0 = u 0 j := fun u j => by
      have h0 : (inst.G * (s.toFun u - s.toFun u0)) 0 j = (u - u0) 0 j := by
        rw [Matrix.mul_sub, s.sec_G u, s.sec_G u0]
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, u0] using h0
    intro b; fin_cases b
    · change inst.G.mulVec (fun k => s.toFun u1 k 0 - s.toFun u0 k 0) 0 = _; rw [hdiff]; decide
    · change inst.G.mulVec (fun k => s.toFun u1 k 1 - s.toFun u0 k 1) 0 = _; rw [hdiff]; decide
    · change inst.G.mulVec (fun k => s.toFun u2 k 0 - s.toFun u0 k 0) 0 = _; rw [hdiff]; decide
    · change inst.G.mulVec (fun k => s.toFun u2 k 1 - s.toFun u0 k 1) 0 = _; rw [hdiff]; decide
    · change inst.G.mulVec (fun k => s.toFun u3 k 0 - s.toFun u0 k 0) 0 = _; rw [hdiff]; decide
    · change inst.G.mulVec (fun k => s.toFun u3 k 1 - s.toFun u0 k 1) 0 = _; rw [hdiff]; decide
  -- For any 6-bit mask `c` with `(popcnt (c &&& gMaskL2) &&& 1) = 1`, `w_c = ∑_{b ∈ c} col6 b`
  -- lies in `ker F` and satisfies `G w_c = 1`, so `rho (supp w_c) = 1`!
  let wOf (c : ℕ) : Fin K → ZMod 2 := fun k =>
    ∑ b : Fin 6, if (c >>> b.val) &&& 1 != 0 then col6 b k else 0
  let Iof (c : ℕ) : Finset (Fin K) := Finset.univ.filter fun k => wOf c k ≠ 0
  have hIof_rho : ∀ c : ℕ, (popcnt (c &&& gMaskL2) &&& 1) = 1 → inst.rho (Iof c) = 1 := by
    intro c hc
    have hwF : inst.F.mulVec (wOf c) = 0 := by
      ext r
      simp only [Matrix.mulVec, dotProduct, wOf, Finset.mul_sum, Pi.zero_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : ((c >>> b.val) &&& 1 != 0) = true
      · simp only [hb, ↓reduceIte]; exact congrFun (hcolF b) r
      · have hbf : ((c >>> b.val) &&& 1 != 0) = false := Bool.eq_false_iff.mpr hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    have hwG : inst.G.mulVec (wOf c) 0 = 1 := by
      simp only [Matrix.mulVec, dotProduct, wOf, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h1 : ∀ b : Fin 6, ∑ k : Fin K, inst.G 0 k * (if (c >>> b.val) &&& 1 != 0 then col6 b k else 0) =
          if ((c >>> b.val) &&& 1 != 0) && ((gMaskL2 >>> b.val) &&& 1 != 0) then 1 else 0 := fun b => by
        by_cases hb : ((c >>> b.val) &&& 1 != 0) = true
        · simp only [hb, ↓reduceIte, Bool.true_and]
          exact hcolG b
        · have hbf : ((c >>> b.val) &&& 1 != 0) = false := Bool.eq_false_iff.mpr hb
          simp only [hbf, Bool.false_eq_true, ↓reduceIte, mul_zero, Finset.sum_const_zero, Bool.false_and]
      simp_rw [h1]
      have hmod : (∑ b : Fin 6, if ((c >>> b.val) &&& 1 != 0) && ((gMaskL2 >>> b.val) &&& 1 != 0) then (1 : ZMod 2) else 0) =
          ((popcnt (c &&& gMaskL2) &&& 1 : ℕ) : ZMod 2) := by
        have hlt64 : c &&& gMaskL2 < 64 := by
          have : gMaskL2 < 64 := by decide
          exact lt_of_le_of_lt Nat.and_le_right this
        have htab : ∀ m : Fin 64,
            (∑ b : Fin 6, if ((m.val >>> b.val) &&& 1 != 0) then (1 : ZMod 2) else 0) =
            ((popcnt m.val &&& 1 : ℕ) : ZMod 2) := by decide
        rw [← htab ⟨c &&& gMaskL2, hlt64⟩]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hbit : (((c &&& gMaskL2) >>> b.val) &&& 1 != 0) =
            (((c >>> b.val) &&& 1 != 0) && ((gMaskL2 >>> b.val) &&& 1 != 0)) := by
          rw [Nat.shiftRight_and_distrib]
          have h0 : (((c >>> b.val) &&& (gMaskL2 >>> b.val)) &&& 1) =
              ((c >>> b.val) &&& 1) &&& ((gMaskL2 >>> b.val) &&& 1) :=
            Nat.eq_of_testBit_eq fun k => by
              simp only [Nat.testBit_and]
              cases (c >>> b.val).testBit k <;> cases (gMaskL2 >>> b.val).testBit k <;> cases (1 : ℕ).testBit k <;> rfl
          rw [h0]
          have hb1 : (c >>> b.val) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by norm_num)
          have hb2 : (gMaskL2 >>> b.val) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by norm_num)
          have hdec : ∀ x y : Fin 2, ((x.val &&& y.val) != 0) = ((x.val != 0) && (y.val != 0)) := by decide
          exact hdec ⟨_, hb1⟩ ⟨_, hb2⟩
        rw [hbit]
      rw [hmod, hc]; rfl
    -- `wOf c` is supported on `Iof c`, lies in `ker F`, and has `G (wOf c) 0 = 1`, so `rho (Iof c) = 1`!
    have hle := rho_le_N inst (Iof c)
    rw [rho_eq_finrank_range_G_kerF] at hle ⊢
    have hpos : 0 < Module.finrank (ZMod 2)
        (LinearMap.range ((inst.G.submatrix id Subtype.val).mulVecLin.domRestrict (inst.subF (Iof c)).mulVecLin.ker)) := by
      have hne_bot : LinearMap.range ((inst.G.submatrix id Subtype.val).mulVecLin.domRestrict (inst.subF (Iof c)).mulVecLin.ker) ≠ ⊥ := by
        intro hbot
        let x : {k : Fin K // k ∈ Iof c} → ZMod 2 := fun k => wOf c k.1
        have hxF : x ∈ (inst.subF (Iof c)).mulVecLin.ker := by
          rw [LinearMap.mem_ker]; ext r
          have h0 := congrFun hwF r
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, VLSAInstance.subF,
            Matrix.submatrix_apply, id_eq, Pi.zero_apply] at h0 ⊢
          rw [← h0]; symm
          calc ∑ k : Fin K, inst.F r k * wOf c k
              = ∑ k ∈ Iof c, inst.F r k * wOf c k :=
                (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => by
                  have : wOf c k = 0 := by simpa [Iof] using hk
                  rw [this, mul_zero]).symm
            _ = ∑ k : {k : Fin K // k ∈ Iof c}, inst.F r k.1 * x k :=
                Finset.sum_bij (fun k hk => ⟨k, hk⟩) (fun _ _ => Finset.mem_univ _)
                  (fun _ _ _ _ h => congrArg Subtype.val h) (fun k _ => ⟨k.1, k.2, rfl⟩)
                  (fun _ _ => rfl)
        have hmem : ((inst.G.submatrix id Subtype.val).mulVecLin.domRestrict (inst.subF (Iof c)).mulVecLin.ker) ⟨x, hxF⟩ ∈
            LinearMap.range ((inst.G.submatrix id Subtype.val).mulVecLin.domRestrict (inst.subF (Iof c)).mulVecLin.ker) :=
          ⟨⟨x, hxF⟩, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        have h0 := congrFun hmem 0
        simp only [LinearMap.domRestrict_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
          Matrix.submatrix_apply, id_eq, Pi.zero_apply] at h0
        have hG1 : ∑ k : {k : Fin K // k ∈ Iof c}, inst.G 0 k.1 * x k = 1 := by
          rw [← hwG]; simp only [Matrix.mulVec, dotProduct]; symm
          calc ∑ k : Fin K, inst.G 0 k * wOf c k
              = ∑ k ∈ Iof c, inst.G 0 k * wOf c k :=
                (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => by
                  have : wOf c k = 0 := by simpa [Iof] using hk
                  rw [this, mul_zero]).symm
            _ = ∑ k : {k : Fin K // k ∈ Iof c}, inst.G 0 k.1 * x k :=
                Finset.sum_bij (fun k hk => ⟨k, hk⟩) (fun _ _ => Finset.mem_univ _)
                  (fun _ _ _ _ h => congrArg Subtype.val h) (fun k _ => ⟨k.1, k.2, rfl⟩)
                  (fun _ _ => rfl)
        rw [hG1] at h0; exact one_ne_zero h0
      by_contra h0; exact hne_bot (Submodule.finrank_eq_zero.mp (by omega))
    omega
  -- Form the 10-term convex combination from `dualL2`!
  have h1b := suite1b_ok
  unfold checkSuite1b at h1b
  simp only [Bool.and_eq_true, beq_iff_eq] at h1b
  let v : Fin K → ℝ := ∑ i : Fin dualL2.length, ((dualL2[i].2 : ℝ) / 20) • indicatorVec (Iof dualL2[i].1)
  have hsum_w : ∑ i : Fin dualL2.length, ((dualL2[i].2 : ℝ) / 20) = 1 := by
    have hnat : ∑ i : Fin dualL2.length, dualL2[i].2 = 20 := by decide
    rw [← Finset.sum_div, ← Nat.cast_sum, hnat]; norm_num
  have hv_mem : v ∈ convexHull ℝ {u : Fin K → ℝ | ∃ I : Finset (Fin K), inst.rho I = 1 ∧ u = indicatorVec I} :=
    (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) hsum_w fun i _ =>
      subset_convexHull ℝ _ ⟨Iof dualL2[i].1,
        hIof_rho _ (beq_iff_eq.mp (List.all_eq_true.mp h1b.1.2 _ (List.getElem_mem _))), rfl⟩
  refine ⟨v, hv_mem, fun k => ?_⟩
  -- Encode `(col6 0 k, ..., col6 5 k)` as a 6-bit integer `pat < 64`!
  let pat : ℕ :=
    (if col6 0 k = 1 then 1 else 0) + (if col6 1 k = 1 then 2 else 0) +
    (if col6 2 k = 1 then 4 else 0) + (if col6 3 k = 1 then 8 else 0) +
    (if col6 4 k = 1 then 16 else 0) + (if col6 5 k = 1 then 32 else 0)
  have hpat_lt : pat < 64 := by dsimp only [pat]; split_ifs <;> omega
  have hpat_bit : ∀ b : Fin 6, ((pat >>> b.val) &&& 1 != 0) = true ↔ col6 b k = 1 := by
    have h0 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (col6 0 k)
    have h1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (col6 1 k)
    have h2 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (col6 2 k)
    have h3 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (col6 3 k)
    have h4 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (col6 4 k)
    have h5 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (col6 5 k)
    intro b
    have hdec : ∀ (b0 b1 b2 b3 b4 b5 : Bool) (idx : Fin 6),
        ((((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
           (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)) >>> idx.val) &&& 1 != 0) =
        match idx.val with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5 := by decide
    have := hdec (decide (col6 0 k = 1)) (decide (col6 1 k = 1)) (decide (col6 2 k = 1))
      (decide (col6 3 k = 1)) (decide (col6 4 k = 1)) (decide (col6 5 k = 1)) b
    simp only [decide_eq_true_eq] at this
    dsimp only [pat]; rw [this]
    fin_cases b <;> simp
  have hvk_le_bound : v k ≤ (patternBound20 pat : ℝ) / 20 := by
    have hchk := of_decide_eq_true (List.all_eq_true.mp h1b.2 pat (List.mem_range.mpr hpat_lt))
    have hmem_iff : ∀ c < 64, k ∈ Iof c ↔ (popcnt (c &&& pat) &&& 1) = 1 := fun c hc => by
      have htab : ∀ (c' p' : Fin 64),
          ((∑ b : Fin 6, if ((c'.val >>> b.val) &&& 1 != 0) && ((p'.val >>> b.val) &&& 1 != 0) then (1 : ZMod 2) else 0) ≠ 0) ↔
          (popcnt (c'.val &&& p'.val) &&& 1) = 1 := by decide
      rw [← htab ⟨c, hc⟩ ⟨pat, hpat_lt⟩]
      simp only [Iof, Finset.mem_filter, Finset.mem_univ, true_and, wOf]
      have hsum_eq : ∑ b : Fin 6, (if (c >>> b.val) &&& 1 != 0 then col6 b k else 0) =
          ∑ b : Fin 6, if ((c >>> b.val) &&& 1 != 0) && ((pat >>> b.val) &&& 1 != 0) then (1 : ZMod 2) else 0 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        have hz2 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (col6 b k)
        by_cases hcb : ((c >>> b.val) &&& 1 != 0) = true
        · rcases hz2 with h0 | h1
          · have hpb : ((pat >>> b.val) &&& 1 != 0) = false :=
              Bool.eq_false_iff.mpr fun h => by have := (hpat_bit b).mp h; rw [h0] at this; exact zero_ne_one this
            simp only [hcb, hpb, Bool.and_false, Bool.false_eq_true, ↓reduceIte, h0]
          · have hpb := (hpat_bit b).mpr h1
            simp only [hcb, hpb, Bool.and_true, ↓reduceIte, h1]
        · have hcbf : ((c >>> b.val) &&& 1 != 0) = false := Bool.eq_false_iff.mpr hcb
          simp only [hcbf, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
      rw [hsum_eq]
    have hdual_lt : ∀ p ∈ dualL2, p.1 < 64 := by decide
    have hvk_eq : v k = ((dualL2.foldl (fun acc p =>
        if (popcnt (p.1 &&& pat) &&& 1) == 1 then acc + p.2 else acc) 0 : ℕ) : ℝ) / 20 := by
      simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
      rw [← Finset.sum_div]
      congr 1
      have hfold : ∀ (l : List (ℕ × ℕ)) (init : ℕ), (∀ p ∈ l, p.1 < 64) →
          ((l.foldl (fun acc p => if (popcnt (p.1 &&& pat) &&& 1) == 1 then acc + p.2 else acc) init : ℕ) : ℝ) =
          (init : ℝ) + ∑ i : Fin l.length, (l[i].2 : ℝ) * indicatorVec (Iof l[i].1) k := by
        intro l; induction l with
        | nil => intro init _; simp
        | cons a t ih =>
          intro init hall
          change ((List.foldl (fun acc p => if (popcnt (p.1 &&& pat) &&& 1) == 1 then acc + p.2 else acc) init (a :: t) : ℕ) : ℝ) =
            (init : ℝ) + ∑ i : Fin (t.length + 1), ((a :: t)[i].2 : ℝ) * indicatorVec (Iof (a :: t)[i].1) k
          simp only [List.foldl_cons, Fin.sum_univ_succ]
          have hget0 : (a :: t)[(0 : Fin (t.length + 1))] = a := rfl
          have hgets : ∀ x : Fin t.length, (a :: t)[x.succ] = t[x] := fun _ => rfl
          simp_rw [hget0, hgets]
          have ha := hmem_iff a.1 (hall a List.mem_cons_self)
          by_cases hka : k ∈ Iof a.1
          · rw [if_pos (beq_iff_eq.mpr (ha.mp hka)), ih _ (fun p hp => hall p (List.mem_cons_of_mem a hp))]
            dsimp only [indicatorVec]; rw [if_pos hka, mul_one, Nat.cast_add]; ring
          · have hneq : ¬ ((popcnt (a.1 &&& pat) &&& 1 == 1) = true) := by
              rw [beq_iff_eq]; exact mt ha.mpr hka
            rw [if_neg hneq, ih _ (fun p hp => hall p (List.mem_cons_of_mem a hp))]
            dsimp only [indicatorVec]; rw [if_neg hka, mul_zero, zero_add]
      have := hfold dualL2 0 hdual_lt
      simpa using this.symm
    rw [hvk_eq]
    have hchk' : dualL2.foldl (fun acc p => if (popcnt (p.1 &&& pat) &&& 1) == 1 then acc + p.2 else acc) 0 ≤ patternBound20 pat := by
      simpa [beq_iff_eq] using hchk
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hchk') (by norm_num)
  refine le_trans hvk_le_bound ?_
  -- Relate `s.coordEntropyVec k = H_2(s_k(U)) / 2` to `patternBound20 pat / 20`!
  -- `s_k(U) - s_k(0)` takes the 4 values `0, pat &&& 3, (pat >>> 2) &&& 3, (pat >>> 4) &&& 3` in `Fin 4`!
  have hlt4_0 : pat &&& 3 < 4 := (by decide : ∀ p : Fin 64, p.val &&& 3 < 4) ⟨pat, hpat_lt⟩
  have hlt4_1 : (pat >>> 2) &&& 3 < 4 := (by decide : ∀ p : Fin 64, (p.val >>> 2) &&& 3 < 4) ⟨pat, hpat_lt⟩
  have hlt4_2 : (pat >>> 4) &&& 3 < 4 := (by decide : ∀ p : Fin 64, (p.val >>> 4) &&& 3 < 4) ⟨pat, hpat_lt⟩
  let vals : Fin 4 → Fin 4 := ![
    0,
    ⟨pat &&& 3, hlt4_0⟩,
    ⟨(pat >>> 2) &&& 3, hlt4_1⟩,
    ⟨(pat >>> 4) &&& 3, hlt4_2⟩
  ]
  have hEnt : s.coordEntropyVec k = H2 (ProbDist.uniform (α := Fin 4)) vals / 2 := by
    simp only [DetSection.coordEntropyVec, Nat.cast_ofNat]
    have hHq : Hq (Fintype.card (ZMod 2)) (ProbDist.uniform (α := Matrix (Fin 1) (Fin 2) (ZMod 2)))
        (fun u => s.toFun u k) =
        H2 (ProbDist.uniform (α := Matrix (Fin 1) (Fin 2) (ZMod 2))) (fun u => s.toFun u k) := by
      unfold Hq; simp only [ZMod.card, Nat.cast_ofNat, log2, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', div_one]
    rw [hHq]; congr 1
    let e4u : Matrix (Fin 1) (Fin 2) (ZMod 2) ≃ Fin 4 :=
      { toFun := fun u =>
          if u 0 0 = 0 then (if u 0 1 = 0 then 0 else 2) else (if u 0 1 = 0 then 1 else 3)
        invFun := ![u0, u1, u2, u3]
        left_inv := fun u => by
          ext r c; fin_cases r
          have h0 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (u 0 0)
          have h1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (u 0 1)
          rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> fin_cases c <;> simp [u0, u1, u2, u3, h0, h1]
        right_inv := fun j => by fin_cases j <;> decide }
    let e4v : (Fin 2 → ZMod 2) ≃ Fin 4 :=
      { toFun := fun w =>
          ⟨(if w 0 - s.toFun u0 k 0 = 1 then 1 else 0) + (if w 1 - s.toFun u0 k 1 = 1 then 2 else 0), by
            split_ifs <;> omega⟩
        invFun := fun j => fun r =>
          (if (j.val >>> r.val) &&& 1 != 0 then 1 else 0) + s.toFun u0 k r
        left_inv := fun w => by
          ext r
          have hdec : ∀ (a0 b0 a1 b1 : ZMod 2) (r' : Fin 2),
              (if (((if a0 - b0 = 1 then 1 else 0) + (if a1 - b1 = 1 then 2 else 0)) >>> r'.val) &&& 1 != 0 then (1 : ZMod 2) else 0) +
                (if r' = 0 then b0 else b1) = (if r' = 0 then a0 else a1) := by decide
          have h := hdec (w 0) (s.toFun u0 k 0) (w 1) (s.toFun u0 k 1) r
          fin_cases r <;> simpa using h
        right_inv := fun j => by
          fin_cases j <;> (apply Fin.ext; simp [add_sub_cancel_right]) }
    rw [← H2_congr_equiv _ (fun u => s.toFun u k) e4v]
    have hmap : (ProbDist.uniform (α := Matrix (Fin 1) (Fin 2) (ZMod 2))).map (e4v ∘ fun u => s.toFun u k) =
        (ProbDist.uniform (α := Fin 4)).map vals := by
      apply probDist_ext; intro z
      rw [map_uniform_pmf, map_uniform_pmf]
      have hvals_eq : ∀ j : Fin 4, e4v (s.toFun (e4u.symm j) k) = vals j := fun j => by
        apply Fin.ext
        have hdec : ∀ (b0 b1 b2 b3 b4 b5 : Bool),
            let p := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
              (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)
            ((if b0 then 1 else 0) + (if b1 then 2 else 0) = p &&& 3) ∧
            ((if b2 then 1 else 0) + (if b3 then 2 else 0) = (p >>> 2) &&& 3) ∧
            ((if b4 then 1 else 0) + (if b5 then 2 else 0) = (p >>> 4) &&& 3) := by decide
        have h := hdec (decide (col6 0 k = 1)) (decide (col6 1 k = 1)) (decide (col6 2 k = 1))
          (decide (col6 3 k = 1)) (decide (col6 4 k = 1)) (decide (col6 5 k = 1))
        simp only [decide_eq_true_eq] at h
        fin_cases j
        · simp [e4v, e4u, vals]
        · exact h.1
        · exact h.2.1
        · exact h.2.2
      have hcard_eq : (Finset.univ.filter fun u => (e4v ∘ fun u => s.toFun u k) u = z).card =
          (Finset.univ.filter fun j : Fin 4 => vals j = z).card :=
        Finset.card_bij (fun u _ => e4u u)
          (fun u hu => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hu ⊢
            rw [← hvals_eq (e4u u), e4u.symm_apply_apply u]; exact hu)
          (fun _ _ _ _ h => e4u.injective h)
          (fun j hj => ⟨e4u.symm j,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simp only [Function.comp_apply, hvals_eq j]; exact (Finset.mem_filter.mp hj).2⟩,
            e4u.apply_symm_apply j⟩)
      have htot : Fintype.card (Matrix (Fin 1) (Fin 2) (ZMod 2)) = Fintype.card (Fin 4) :=
        Fintype.card_congr e4u
      rw [hcard_eq, htot]
    unfold H2; rw [hmap]
  rw [hEnt]
  -- Case split on the frequency histogram of `vals : Fin 4 → Fin 4` (4 possibilities: 4, 3+1, 2+2, 2+1+1, 1+1+1+1)!
  let cnt (x : Fin 4) : ℕ := (Finset.univ.filter fun j : Fin 4 => vals j = x).card
  have hH2_vals : H2 (ProbDist.uniform (α := Fin 4)) vals =
      ∑ x : Fin 4, if cnt x = 0 then 0 else -((cnt x : ℝ) / 4) * log2 ((cnt x : ℝ) / 4) := by
    unfold H2 shannonEntropy negPLogP
    refine Finset.sum_congr rfl fun x _ => ?_
    have hpmf : ((ProbDist.uniform (α := Fin 4)).map vals).pmf x = (cnt x : ℝ) / 4 := by
      rw [map_uniform_pmf, Fintype.card_fin]; rfl
    rw [hpmf]
    by_cases hc0 : cnt x = 0
    · simp [hc0]
    · have hpos : (0 : ℝ) < (cnt x : ℝ) / 4 := div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num)
      simp [hc0, not_le.mpr hpos]
  have hsum_cnt : cnt 0 + cnt 1 + cnt 2 + cnt 3 = 4 := by
    have h1 : ∑ x : Fin 4, cnt x = 4 := by
      have hbu := (Finset.card_biUnion (s := (Finset.univ : Finset (Fin 4)))
        (t := fun x : Fin 4 => Finset.univ.filter fun j : Fin 4 => vals j = x)
        (fun x _ y _ hxy => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hxy (h1.symm.trans h2))).symm
      dsimp only [cnt]; rw [hbu]
      have hunion : Finset.univ.biUnion (fun x : Fin 4 => Finset.univ.filter fun j : Fin 4 => vals j = x) = Finset.univ := by
        ext j; simp
      rw [hunion]; simp
    rw [Fin.sum_univ_four] at h1; omega
  -- Evaluate `term c = if c = 0 then 0 else -(c/4) * log2(c/4)` for `c ∈ {0, 1, 2, 3, 4}`!
  have hlog2_half : log2 (1 / 2 : ℝ) = -1 := by
    simp only [log2, one_div, Real.log_inv, neg_div]
    rw [div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have hlog2_qtr : log2 (1 / 4 : ℝ) = -2 := by
    have : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) := by norm_num
    rw [this, log2, Real.log_zpow]; push_cast
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have hterm : ∀ c : ℕ, c ≤ 4 →
      (if c = 0 then (0 : ℝ) else -((c : ℝ) / 4) * log2 ((c : ℝ) / 4)) =
      match c with
      | 0 => 0
      | 1 => 1 / 2
      | 2 => 1 / 2
      | 3 => -3 / 4 * log2 (3 / 4)
      | _ => 0 := fun c hc => by
    have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · simp
    · norm_num [hlog2_qtr]
    · norm_num [show (2 : ℝ) / 4 = 1 / 2 by norm_num, hlog2_half]
    · norm_num
    · norm_num [log2]
  -- Match `patternBound20 pat` with `(cnt 0, cnt 1, cnt 2, cnt 3)` via `decide` on `pat < 64`!
  have hpat_cnt : ∀ p : Fin 64,
      let vs := [0, p.val &&& 3, (p.val >>> 2) &&& 3, (p.val >>> 4) &&& 3]
      let c0 := (vs.filter (· == 0)).length
      let c1 := (vs.filter (· == 1)).length
      let c2 := (vs.filter (· == 2)).length
      let c3 := (vs.filter (· == 3)).length
      (patternBound20 p.val == 0 && (c0 == 4 || c1 == 4 || c2 == 4 || c3 == 4)) ||
      (patternBound20 p.val == 8 && (c0 == 3 || c1 == 3 || c2 == 3 || c3 == 3)) ||
      (patternBound20 p.val == 10 && ((c0 == 2 && (c1 == 2 || c2 == 2 || c3 == 2)) ||
        (c1 == 2 && (c2 == 2 || c3 == 2)) || (c2 == 2 && c3 == 2))) ||
      (patternBound20 p.val == 15 && (c0 == 2 || c1 == 2 || c2 == 2 || c3 == 2)) ||
      (patternBound20 p.val == 20 && c0 == 1 && c1 == 1 && c2 == 1 && c3 == 1) := by decide
  have hcnt_eq : ∀ x : Fin 4, cnt x =
      (([0, pat &&& 3, (pat >>> 2) &&& 3, (pat >>> 4) &&& 3].filter (· == x.val)).length) := fun x => by
    dsimp only [cnt]
    rw [Finset.card_filter, Fin.sum_univ_four]
    have h1 : ∀ a : Fin 4, (if a = x then 1 else 0) = if (a.val == x.val) = true then 1 else 0 := by
      intro a; by_cases h : a = x
      · subst h; simp
      · simp [h, beq_iff_eq, Fin.val_ne_of_ne h]
    rw [h1 (vals 0), h1 (vals 1), h1 (vals 2), h1 (vals 3)]
    have hlen4 : ∀ (a0 a1 a2 a3 y : ℕ),
        (if (a0 == y) = true then 1 else 0) + (if (a1 == y) = true then 1 else 0) +
        (if (a2 == y) = true then 1 else 0) + (if (a3 == y) = true then 1 else 0) =
        ([a0, a1, a2, a3].filter (· == y)).length := fun a0 a1 a2 a3 y => by
      simp only [List.filter_cons, List.filter_nil]
      cases (a0 == y) <;> cases (a1 == y) <;> cases (a2 == y) <;> cases (a3 == y) <;> simp
    rw [← hlen4]
    simp only [vals, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.val_zero]
    rfl
  have hpc := hpat_cnt ⟨pat, hpat_lt⟩
  dsimp only at hpc
  have hc0 : ([0, pat &&& 3, (pat >>> 2) &&& 3, (pat >>> 4) &&& 3].filter (· == 0)).length = cnt 0 := (hcnt_eq 0).symm
  have hc1 : ([0, pat &&& 3, (pat >>> 2) &&& 3, (pat >>> 4) &&& 3].filter (· == 1)).length = cnt 1 := (hcnt_eq 1).symm
  have hc2 : ([0, pat &&& 3, (pat >>> 2) &&& 3, (pat >>> 4) &&& 3].filter (· == 2)).length = cnt 2 := (hcnt_eq 2).symm
  have hc3 : ([0, pat &&& 3, (pat >>> 2) &&& 3, (pat >>> 4) &&& 3].filter (· == 3)).length = cnt 3 := (hcnt_eq 3).symm
  rw [hc0, hc1, hc2, hc3] at hpc
  rw [hH2_vals, Fin.sum_univ_four]
  rw [hterm (cnt 0) (by omega), hterm (cnt 1) (by omega), hterm (cnt 2) (by omega), hterm (cnt 3) (by omega)]
  have h8_le : (8 : ℝ) / 20 ≤ (1 / 2 + (-3 / 4 * log2 (3 / 4))) / 2 := by
    have h := rat_le_binEntRat 4 5 1 4 (by omega) (by omega) (by omega) (by norm_num)
    simp only [binEntRat, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 4 by omega, or_self, ↓reduceIte] at h
    norm_num [hlog2_qtr] at h ⊢
    linarith
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpc
  rcases hpc with (((⟨hb, _⟩ | ⟨hb, h3⟩) | ⟨hb, h22⟩) | ⟨hb, h211⟩) | ⟨⟨⟨⟨hb, h10⟩, h11⟩, h12⟩, h13⟩
  · rw [hb]; simp only [Nat.cast_zero, zero_div]
    have hnn : ∀ c ≤ 4, (0 : ℝ) ≤ match c with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | 3 => -3 / 4 * log2 (3 / 4) | _ => 0 := by
      intro c hc
      have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> try norm_num
      have hneg : log2 (3 / 4 : ℝ) < 0 := by
        unfold log2; exact div_neg_of_neg_of_pos (Real.log_neg (by norm_num) (by norm_num)) (Real.log_pos (by norm_num))
      linarith
    have h0 := hnn (cnt 0) (by omega)
    have h1 := hnn (cnt 1) (by omega)
    have h2 := hnn (cnt 2) (by omega)
    have h3 := hnn (cnt 3) (by omega)
    linarith
  · rw [hb]; simp only [Nat.cast_ofNat]
    -- One count is 3, one is 1, two are 0!
    rcases h3 with ((h | h) | h) | h
    · have : (cnt 1 = 1 ∧ cnt 2 = 0 ∧ cnt 3 = 0) ∨ (cnt 1 = 0 ∧ cnt 2 = 1 ∧ cnt 3 = 0) ∨ (cnt 1 = 0 ∧ cnt 2 = 0 ∧ cnt 3 = 1) := by omega
      rcases this with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [h, a, b, c] <;> simp only [] <;> linarith
    · have : (cnt 0 = 1 ∧ cnt 2 = 0 ∧ cnt 3 = 0) ∨ (cnt 0 = 0 ∧ cnt 2 = 1 ∧ cnt 3 = 0) ∨ (cnt 0 = 0 ∧ cnt 2 = 0 ∧ cnt 3 = 1) := by omega
      rcases this with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [h, a, b, c] <;> simp only [] <;> linarith
    · have : (cnt 0 = 1 ∧ cnt 1 = 0 ∧ cnt 3 = 0) ∨ (cnt 0 = 0 ∧ cnt 1 = 1 ∧ cnt 3 = 0) ∨ (cnt 0 = 0 ∧ cnt 1 = 0 ∧ cnt 3 = 1) := by omega
      rcases this with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [h, a, b, c] <;> simp only [] <;> linarith
    · have : (cnt 0 = 1 ∧ cnt 1 = 0 ∧ cnt 2 = 0) ∨ (cnt 0 = 0 ∧ cnt 1 = 1 ∧ cnt 2 = 0) ∨ (cnt 0 = 0 ∧ cnt 1 = 0 ∧ cnt 2 = 1) := by omega
      rcases this with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [h, a, b, c] <;> simp only [] <;> linarith
  · rw [hb]
    -- Two counts are 2, two are 0 → sum = 1, divided by 2 = 1/2 = 10/20!
    rcases h22 with (⟨h0, (h1 | h2) | h3⟩ | ⟨h1, h2 | h3⟩) | ⟨h2, h3⟩
    · have : cnt 2 = 0 ∧ cnt 3 = 0 := by omega
      rw [h0, h1, this.1, this.2]; norm_num
    · have : cnt 1 = 0 ∧ cnt 3 = 0 := by omega
      rw [h0, this.1, h2, this.2]; norm_num
    · have : cnt 1 = 0 ∧ cnt 2 = 0 := by omega
      rw [h0, this.1, this.2, h3]; norm_num
    · have : cnt 0 = 0 ∧ cnt 3 = 0 := by omega
      rw [this.1, h1, h2, this.2]; norm_num
    · have : cnt 0 = 0 ∧ cnt 2 = 0 := by omega
      rw [this.1, h1, this.2, h3]; norm_num
    · have : cnt 0 = 0 ∧ cnt 1 = 0 := by omega
      rw [this.1, this.2, h2, h3]; norm_num
  · rw [hb]
    have hnz3 : (if cnt 0 > 0 then 1 else 0) + (if cnt 1 > 0 then 1 else 0) +
        (if cnt 2 > 0 then 1 else 0) + (if cnt 3 > 0 then 1 else 0) = 3 := by
      have htab : ∀ p : Fin 64,
          let vs := [0, p.val &&& 3, (p.val >>> 2) &&& 3, (p.val >>> 4) &&& 3]
          let c0 := (vs.filter (· == 0)).length
          let c1 := (vs.filter (· == 1)).length
          let c2 := (vs.filter (· == 2)).length
          let c3 := (vs.filter (· == 3)).length
          patternBound20 p.val != 15 ||
          ((if c0 > 0 then 1 else 0) + (if c1 > 0 then 1 else 0) +
           (if c2 > 0 then 1 else 0) + (if c3 > 0 then 1 else 0) == 3) := by decide
      have h := htab ⟨pat, hpat_lt⟩
      dsimp only at h
      rw [hc0, hc1, hc2, hc3, hb] at h
      simpa using h
    have hle2 : cnt 0 ≤ 2 ∧ cnt 1 ≤ 2 ∧ cnt 2 ≤ 2 ∧ cnt 3 ≤ 2 := by
      split_ifs at hnz3 <;> omega
    have hval_i : ∀ c : ℕ, c ≤ 2 →
        (match c with | 0 => (0 : ℝ) | 1 => 1 / 2 | 2 => 1 / 2 | 3 => -3 / 4 * log2 (3 / 4) | _ => 0) =
        (if c > 0 then (1 : ℝ) / 2 else 0) := fun c hc => by
      have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num
    rw [hval_i (cnt 0) hle2.1, hval_i (cnt 1) hle2.2.1, hval_i (cnt 2) hle2.2.2.1, hval_i (cnt 3) hle2.2.2.2]
    split_ifs at hnz3 ⊢ <;> first | (norm_num; done) | omega
  · rw [hb, h10, h11, h12, h13]; norm_num

/-- **Theorem 3(b)(iii)**: Binary bilinear trace code on `Ω = {(v, w) ∈ (𝔽₂^L \ {0})² : v · w = 1}`
for every `L ≥ 3`: `R_Z^* = R_{Z,lin}^* = 1/L` while `R_{Z,bin}^* ≥ (2^{L-1} + 1) / (2(2^L - 1)) > 1/4`. -/
theorem thm_binary_benchmarks_b_bilinear_trace {M K L : ℕ} (hL : 3 ≤ L)
    (inst : VLSAInstance (ZMod 2) M 1 K)
    (e : Fin K ≃ {p : (Fin L → ZMod 2) × (Fin L → ZMod 2) // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ dotProduct p.1 p.2 = 1})
    (hker : ∀ c : Fin K → ZMod 2, inst.F.mulVec c = 0 ↔
      ∃ X : Matrix (Fin L) (Fin L) (ZMod 2), ∀ k, c k = dotProduct (e k).1.1 (X.mulVec (e k).1.2))
    (hG : ∀ X : Matrix (Fin L) (Fin L) (ZMod 2),
      inst.G.mulVec (fun k => dotProduct (e k).1.1 (X.mulVec (e k).1.2)) 0 = Matrix.trace X) :
    K = (2 ^ L - 1) * 2 ^ (L - 1) ∧
    (∃ s : DetSection inst L, s.IsLinear ∧ ∀ k, s.coordEntropyVec k ≤ 1 / (L : ℝ)) ∧
    R_Z_star inst = 1 / (L : ℝ) ∧
    R_Z_lin_star inst = 1 / (L : ℝ) ∧
    ((2 ^ (L - 1) + 1 : ℕ) : ℝ) / (2 * (2 ^ L - 1 : ℕ) : ℝ) ≤ inst.R_Z_bin_star ∧
    (1 : ℝ) / 4 < ((2 ^ (L - 1) + 1 : ℕ) : ℝ) / (2 * (2 ^ L - 1 : ℕ) : ℝ) := by
  -- 1. Fiber counting on `Ω`: for each nonzero `v : Fin L → ZMod 2`, `|{w : v · w = 1}| = 2^(L - 1)`.
  have hfib_dot1 : ∀ v : Fin L → ZMod 2, v ≠ 0 →
      (Finset.univ.filter fun w : Fin L → ZMod 2 => dotProduct v w = 1).card = 2 ^ (L - 1) := by
    intro v hv
    have hex : ∃ i : Fin L, v i ≠ 0 := by
      by_contra hall; push_neg at hall; exact hv (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    have hi1 : v i₀ = 1 := (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ hi₀
    let eW : (Fin L → ZMod 2) ≃ ZMod 2 × ({j : Fin L // j ≠ i₀} → ZMod 2) :=
      { toFun := fun w => (w i₀, fun j => w j.1)
        invFun := fun p j => if h : j = i₀ then p.1 else p.2 ⟨j, h⟩
        left_inv := fun w => by ext j; by_cases h : j = i₀ <;> simp [h]
        right_inv := fun p => Prod.ext (by simp) (by ext j; simp [j.2]) }
    have hcard : (Finset.univ.filter fun w : Fin L → ZMod 2 => dotProduct v w = 1).card =
        Fintype.card ({j : Fin L // j ≠ i₀} → ZMod 2) := by
      refine Finset.card_bij (fun w _ => fun j : {j : Fin L // j ≠ i₀} => w j.1)
        (fun _ _ => Finset.mem_univ _)
        (fun w1 hw1 w2 hw2 heq => by
          have h1 := (Finset.mem_filter.mp hw1).2
          have h2 := (Finset.mem_filter.mp hw2).2
          have hrest : ∀ j ≠ i₀, w1 j = w2 j := fun j hj => congrFun heq ⟨j, hj⟩
          have h0 : w1 i₀ = w2 i₀ := by
            have hd1 : v i₀ * w1 i₀ + ∑ j ∈ Finset.univ.erase i₀, v j * w1 j = 1 := by
              rw [Finset.add_sum_erase Finset.univ (fun j => v j * w1 j) (Finset.mem_univ i₀)]; exact h1
            have hd2 : v i₀ * w2 i₀ + ∑ j ∈ Finset.univ.erase i₀, v j * w2 j = 1 := by
              rw [Finset.add_sum_erase Finset.univ (fun j => v j * w2 j) (Finset.mem_univ i₀)]; exact h2
            have hse : ∑ j ∈ Finset.univ.erase i₀, v j * w1 j = ∑ j ∈ Finset.univ.erase i₀, v j * w2 j :=
              Finset.sum_congr rfl fun j hj => by rw [hrest j (Finset.mem_erase.mp hj).1]
            rw [hi1, one_mul, hse] at hd1; rw [hi1, one_mul] at hd2
            linear_combination hd1 - hd2
          ext j; by_cases hj : j = i₀
          · subst hj; exact h0
          · exact hrest j hj)
        (fun y _ => by
          let t : ZMod 2 := 1 - ∑ j : Fin L, if h : j = i₀ then 0 else v j * y ⟨j, h⟩
          let w : Fin L → ZMod 2 := fun j => if h : j = i₀ then t else y ⟨j, h⟩
          refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext j; simp [w, j.2]⟩
          unfold dotProduct
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have hw0 : w i₀ = t := dif_pos rfl
          rw [hw0, hi1, one_mul]
          have hsum_eq : ∑ j ∈ Finset.univ.erase i₀, v j * w j =
              ∑ j : Fin L, if h : j = i₀ then 0 else v j * y ⟨j, h⟩ := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
            simp only [↓reduceDIte, zero_add]
            refine Finset.sum_congr rfl fun j hj => by
              have hne := (Finset.mem_erase.mp hj).1
              simp [w, hne]
          rw [hsum_eq]; dsimp only [t]; ring)
    rw [hcard, Fintype.card_fun, ZMod.card, card_fin_ne]
  -- Two linearly independent vectors `v, u` over `𝔽₂` have `|{w : v·w = 1 ∧ u·w = 1}| = 2^(L - 2)`.
  have hfib_dot11 : ∀ v u : Fin L → ZMod 2, v ≠ 0 → u ≠ 0 → u ≠ v →
      (Finset.univ.filter fun w : Fin L → ZMod 2 => dotProduct v w = 1 ∧ dotProduct u w = 1).card = 2 ^ (L - 2) := by
    intro v u hv hu huv
    let A : Matrix (Fin 2) (Fin L) (ZMod 2) := Matrix.of ![v, u]
    have hind : LinearIndependent (ZMod 2) (fun i : Fin 2 => A i) := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hA0 : A 0 = v := rfl
      have hA1 : A 1 = u := rfl
      have h0 : g 0 • v + g 1 • u = 0 := by rw [Fin.sum_univ_two, hA0, hA1] at hg; exact hg
      have hz0 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (g 0)
      have hz1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (g 1)
      rcases hz0 with h00 | h01 <;> rcases hz1 with h10 | h11
      · intro i; fin_cases i <;> assumption
      · rw [h00, h11, zero_smul, one_smul, zero_add] at h0; exact absurd h0 hu
      · rw [h01, h10, one_smul, zero_smul, add_zero] at h0; exact absurd h0 hv
      · rw [h01, h11, one_smul, one_smul] at h0
        have heq : u = v := by
          ext j; have := congrFun h0 j
          have hz := (by decide : ∀ a b : ZMod 2, a + b = 0 → b = a) (v j) (u j)
          exact hz (by simpa using this)
        exact absurd heq huv
    have hrkAT : Aᵀ.rank = 2 := by
      have hrange : LinearMap.range Aᵀ.mulVecLin = Submodule.span (ZMod 2) (Set.range fun i : Fin 2 => A i) := by
        rw [Matrix.range_mulVecLin]; rfl
      unfold Matrix.rank
      rw [hrange, finrank_span_eq_card hind]; simp
    have hrkA : A.rank = 2 := by rw [← Matrix.rank_transpose]; exact hrkAT
    have hsurj : LinearMap.range A.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hrkA)
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) = L - 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
      rw [Module.finrank_fin_fun] at hrn
      change A.rank + Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) = L at hrn
      omega
    have hmem11 : (![1, 1] : Fin 2 → ZMod 2) ∈ LinearMap.range A.mulVecLin := by rw [hsurj]; trivial
    obtain ⟨w0, hw0⟩ := hmem11
    classical
    have hcard_eq : (Finset.univ.filter fun w : Fin L → ZMod 2 => dotProduct v w = 1 ∧ dotProduct u w = 1).card =
        Fintype.card (LinearMap.ker A.mulVecLin) := by
      refine Finset.card_bij (fun w hw => ⟨w - w0, ?_⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => sub_left_inj.mp (congrArg Subtype.val h))
        (fun z _ => ⟨z.1 + w0, ?_, Subtype.ext (add_sub_cancel_right z.1 w0)⟩)
      · rw [LinearMap.mem_ker, map_sub, hw0]
        ext i; fin_cases i
        · simp [A, Matrix.mulVec, (Finset.mem_filter.mp hw).2.1]
        · simp [A, Matrix.mulVec, (Finset.mem_filter.mp hw).2.2]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hz := LinearMap.mem_ker.mp z.2
        have hadd : A.mulVecLin (z.1 + w0) = ![1, 1] := by rw [map_add, hz, zero_add, hw0]
        exact ⟨by simpa [A, Matrix.mulVec] using congrFun hadd 0,
               by simpa [A, Matrix.mulVec] using congrFun hadd 1⟩
    rw [hcard_eq, card_submodule_eq, ZMod.card, hker_dim]
  -- 2. Compute `K = |Ω| = (2^L - 1) * 2^(L - 1)`!
  have hK_eq : K = (2 ^ L - 1) * 2 ^ (L - 1) := by
    have hcard : K = Fintype.card {p : (Fin L → ZMod 2) × (Fin L → ZMod 2) // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ dotProduct p.1 p.2 = 1} := by
      simpa using Fintype.card_congr e
    rw [hcard, Fintype.card_subtype]
    have hsum : (Finset.univ.filter fun p : (Fin L → ZMod 2) × (Fin L → ZMod 2) =>
        p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ dotProduct p.1 p.2 = 1).card =
        ∑ v ∈ Finset.univ.filter (fun v : Fin L → ZMod 2 => v ≠ 0),
          (Finset.univ.filter fun w : Fin L → ZMod 2 => dotProduct v w = 1).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin L → ZMod 2 => v ≠ 0)]
      have h0 : ∑ v ∈ Finset.univ.filter (fun v : Fin L → ZMod 2 => ¬ v ≠ 0),
          ∑ w : Fin L → ZMod 2, (if v ≠ 0 ∧ w ≠ 0 ∧ dotProduct v w = 1 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun w _ => by
          have hv0 : v = 0 := not_not.mp (Finset.mem_filter.mp hv).2
          simp [hv0]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv_ne := (Finset.mem_filter.mp hv).2
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hd : dotProduct v w = 1
      · have hw_ne : w ≠ 0 := fun hw0 => by rw [hw0, dotProduct_zero] at hd; exact zero_ne_one hd
        simp [hv_ne, hw_ne, hd]
      · simp [hd]
    rw [hsum]
    have hcongr : ∑ v ∈ Finset.univ.filter (fun v : Fin L → ZMod 2 => v ≠ 0),
        (Finset.univ.filter fun w : Fin L → ZMod 2 => dotProduct v w = 1).card =
        ∑ _v ∈ Finset.univ.filter (fun v : Fin L → ZMod 2 => v ≠ 0), 2 ^ (L - 1) :=
      Finset.sum_congr rfl fun v hv => hfib_dot1 v (Finset.mem_filter.mp hv).2
    rw [hcongr, Finset.sum_const, smul_eq_mul]
    have hnz_card : (Finset.univ.filter fun v : Fin L → ZMod 2 => v ≠ 0).card = 2 ^ L - 1 := by
      have : (Finset.univ.filter fun v : Fin L → ZMod 2 => v ≠ 0) = Finset.univ.erase 0 := by
        ext v; simp
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [hnz_card]
  have hK_pos : 0 < K := by
    rw [hK_eq]
    have h1 : 1 < 2 ^ L := by have : 2 ^ 3 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL; omega
    exact Nat.mul_pos (by omega) (pow_pos (by norm_num) _)
  -- 3. Exact weight formula `N(X) = 2^(L - 2) * (2^L - 1 + n1 - n0)` and lower bound for `trace X = 1`!
  have hweight_tr1 : ∀ X : Matrix (Fin L) (Fin L) (ZMod 2), Matrix.trace X = 1 →
      2 ^ (L - 2) * (2 ^ (L - 1) + 1) ≤
        (Finset.univ.filter fun k : Fin K => dotProduct (e k).1.1 (X.mulVec (e k).1.2) ≠ 0).card := by
    intro X htr
    -- For each `v ≠ 0`, `dotProduct v (X *ᵥ w) = dotProduct (Xᵀ *ᵥ v) w`.
    have hdot_adj : ∀ v w : Fin L → ZMod 2, dotProduct v (X.mulVec w) = dotProduct (Xᵀ.mulVec v) w := fun v w => by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    let Vnz := Finset.univ.filter fun v : Fin L → ZMod 2 => v ≠ 0
    have hVnz_card : Vnz.card = 2 ^ L - 1 := by
      have : Vnz = Finset.univ.erase 0 := by ext v; simp [Vnz]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hcount_X : (Finset.univ.filter fun k : Fin K => dotProduct (e k).1.1 (X.mulVec (e k).1.2) ≠ 0).card =
        ∑ v ∈ Vnz, (Finset.univ.filter fun w : Fin L → ZMod 2 => dotProduct v w = 1 ∧ dotProduct (Xᵀ.mulVec v) w = 1).card := by
      have hbij : (Finset.univ.filter fun k : Fin K => dotProduct (e k).1.1 (X.mulVec (e k).1.2) ≠ 0).card =
          (Finset.univ.filter fun p : (Fin L → ZMod 2) × (Fin L → ZMod 2) =>
            p.1 ≠ 0 ∧ dotProduct p.1 p.2 = 1 ∧ dotProduct (Xᵀ.mulVec p.1) p.2 = 1).card := by
        refine Finset.card_bij (fun k _ => (e k).1)
          (fun k hk => by
            have hne := (Finset.mem_filter.mp hk).2
            rw [hdot_adj] at hne
            have h1 := (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ hne
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e k).2.1, (e k).2.2.2, h1⟩)
          (fun _ _ _ _ h => e.injective (Subtype.ext h))
          (fun p hp => by
            rcases (Finset.mem_filter.mp hp).2 with ⟨hp1, hd1, hd2⟩
            have hp2 : p.2 ≠ 0 := fun h0 => by rw [h0, dotProduct_zero] at hd1; exact zero_ne_one hd1
            refine ⟨e.symm ⟨p, hp1, hp2, hd1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · simp only [e.apply_symm_apply, hdot_adj, hd2]; exact one_ne_zero
            · simp)
      rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin L → ZMod 2 => v ≠ 0)]
      have h0 : ∑ v ∈ Finset.univ.filter (fun v : Fin L → ZMod 2 => ¬ v ≠ 0),
          ∑ w : Fin L → ZMod 2, (if v ≠ 0 ∧ dotProduct v w = 1 ∧ dotProduct (Xᵀ.mulVec v) w = 1 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun v hv => Finset.sum_eq_zero fun w _ => by
          have hv0 : v = 0 := not_not.mp (Finset.mem_filter.mp hv).2; simp [hv0]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun v hv => by
        rw [Finset.card_filter]; refine Finset.sum_congr rfl fun w _ => by simp [(Finset.mem_filter.mp hv).2]
    let V0 := Vnz.filter fun v => Xᵀ.mulVec v = 0
    let V1 := Vnz.filter fun v => Xᵀ.mulVec v = v
    let V2 := Vnz.filter fun v => Xᵀ.mulVec v ≠ 0 ∧ Xᵀ.mulVec v ≠ v
    have hV_part : ∀ v ∈ Vnz,
        (Finset.univ.filter fun w : Fin L → ZMod 2 => dotProduct v w = 1 ∧ dotProduct (Xᵀ.mulVec v) w = 1).card =
        if Xᵀ.mulVec v = 0 then 0 else if Xᵀ.mulVec v = v then 2 ^ (L - 1) else 2 ^ (L - 2) := fun v hv => by
      have hv_ne := (Finset.mem_filter.mp hv).2
      by_cases h0 : Xᵀ.mulVec v = 0
      · rw [if_pos h0]; simp [h0]
      · rw [if_neg h0]
        by_cases h1 : Xᵀ.mulVec v = v
        · rw [if_pos h1]
          have hflt : (Finset.univ.filter fun w : Fin L → ZMod 2 => dotProduct v w = 1 ∧ dotProduct (Xᵀ.mulVec v) w = 1) =
              Finset.univ.filter fun w : Fin L → ZMod 2 => dotProduct v w = 1 := by
            ext w; simp [h1]
          rw [hflt]; exact hfib_dot1 v hv_ne
        · rw [if_neg h1]; exact hfib_dot11 v (Xᵀ.mulVec v) hv_ne h0 h1
    have hcard_sum : V0.card + V1.card + V2.card = 2 ^ L - 1 := by
      have hdisj01 : Disjoint V0 V1 := Finset.disjoint_filter.mpr fun v hv h0 h1 =>
        (Finset.mem_filter.mp hv).2 (h1.symm.trans h0)
      have hdisj012 : Disjoint (V0 ∪ V1) V2 := Finset.disjoint_left.mpr fun v hv01 hv2 => by
        rcases Finset.mem_union.mp hv01 with h0 | h1
        · exact (Finset.mem_filter.mp hv2).2.1 (Finset.mem_filter.mp h0).2
        · exact (Finset.mem_filter.mp hv2).2.2 (Finset.mem_filter.mp h1).2
      have hunion : V0 ∪ V1 ∪ V2 = Vnz := by
        ext v; simp only [Finset.mem_union, V0, V1, V2, Finset.mem_filter]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro hv; by_cases h0 : Xᵀ.mulVec v = 0; · left; left; exact ⟨hv, h0⟩
          · by_cases h1 : Xᵀ.mulVec v = v; · left; right; exact ⟨hv, h1⟩
            · right; exact ⟨hv, h0, h1⟩
      rw [← hVnz_card, ← hunion, Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hdisj01]
    have hNX_eq : (Finset.univ.filter fun k : Fin K => dotProduct (e k).1.1 (X.mulVec (e k).1.2) ≠ 0).card =
        2 ^ (L - 2) * (2 * V1.card + V2.card) := by
      rw [hcount_X, Finset.sum_congr rfl hV_part]
      have hpow : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by
        have : L - 1 = (L - 2) + 1 := by omega
        rw [this, pow_succ']
      have hsum_split : ∑ v ∈ Vnz, (if Xᵀ.mulVec v = 0 then 0 else if Xᵀ.mulVec v = v then 2 ^ (L - 1) else 2 ^ (L - 2)) =
          V1.card * 2 ^ (L - 1) + V2.card * 2 ^ (L - 2) := by
        have hunion : Vnz = V0 ∪ V1 ∪ V2 := by
          ext v; simp only [Finset.mem_union, V0, V1, V2, Finset.mem_filter]
          constructor
          · intro hv; by_cases h0 : Xᵀ.mulVec v = 0; · left; left; exact ⟨hv, h0⟩
            · by_cases h1 : Xᵀ.mulVec v = v; · left; right; exact ⟨hv, h1⟩
              · right; exact ⟨hv, h0, h1⟩
          · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        have hdisj01 : Disjoint V0 V1 := Finset.disjoint_filter.mpr fun v hv h0 h1 =>
          (Finset.mem_filter.mp hv).2 (h1.symm.trans h0)
        have hdisj012 : Disjoint (V0 ∪ V1) V2 := Finset.disjoint_left.mpr fun v hv01 hv2 => by
          rcases Finset.mem_union.mp hv01 with h0 | h1
          · exact (Finset.mem_filter.mp hv2).2.1 (Finset.mem_filter.mp h0).2
          · exact (Finset.mem_filter.mp hv2).2.2 (Finset.mem_filter.mp h1).2
        conv_lhs => rw [hunion]
        rw [Finset.sum_union hdisj012, Finset.sum_union hdisj01]
        have s0 : ∑ v ∈ V0, (if Xᵀ.mulVec v = 0 then 0 else if Xᵀ.mulVec v = v then 2 ^ (L - 1) else 2 ^ (L - 2)) = 0 :=
          Finset.sum_eq_zero fun v hv => by simp [(Finset.mem_filter.mp hv).2]
        have s1 : ∑ v ∈ V1, (if Xᵀ.mulVec v = 0 then 0 else if Xᵀ.mulVec v = v then 2 ^ (L - 1) else 2 ^ (L - 2)) =
            V1.card * 2 ^ (L - 1) := by
          have h1 : ∀ v ∈ V1, (if Xᵀ.mulVec v = 0 then 0 else if Xᵀ.mulVec v = v then 2 ^ (L - 1) else 2 ^ (L - 2)) = 2 ^ (L - 1) := by
            intro v hv
            have hv_ne := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
            have hv1 := (Finset.mem_filter.mp hv).2
            rw [if_neg (by rw [hv1]; exact hv_ne), if_pos hv1]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
        have s2 : ∑ v ∈ V2, (if Xᵀ.mulVec v = 0 then 0 else if Xᵀ.mulVec v = v then 2 ^ (L - 1) else 2 ^ (L - 2)) =
            V2.card * 2 ^ (L - 2) := by
          have h2 : ∀ v ∈ V2, (if Xᵀ.mulVec v = 0 then 0 else if Xᵀ.mulVec v = v then 2 ^ (L - 1) else 2 ^ (L - 2)) = 2 ^ (L - 2) := by
            intro v hv
            have h2 := (Finset.mem_filter.mp hv).2
            rw [if_neg h2.1, if_neg h2.2]
          rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
        rw [s0, s1, s2, zero_add]
      rw [hsum_split, hpow]; ring
    rw [hNX_eq]
    refine Nat.mul_le_mul_left _ ?_
    -- Show `2^(L - 1) + 1 ≤ 2 * V1.card + V2.card` using `V0.card = 2^(L - rank Xᵀ) - 1`!
    have hV0_card : V0.card = 2 ^ (L - Xᵀ.rank) - 1 := by
      classical
      have hbij : V0.card = (Finset.univ.erase (0 : LinearMap.ker Xᵀ.mulVecLin)).card :=
        Finset.card_bij (fun v hv => ⟨v, LinearMap.mem_ker.mpr (Finset.mem_filter.mp hv).2⟩)
          (fun v hv => Finset.mem_erase.mpr ⟨fun h0 => (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
            (congrArg Subtype.val h0), Finset.mem_univ _⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun z hz => ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h0 => (Finset.mem_erase.mp hz).1 (Subtype.ext h0)⟩, LinearMap.mem_ker.mp z.2⟩, Subtype.ext rfl⟩)
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_submodule_eq, ZMod.card]
      have hrn := LinearMap.finrank_range_add_finrank_ker Xᵀ.mulVecLin
      rw [Module.finrank_fin_fun] at hrn
      change Xᵀ.rank + Module.finrank (ZMod 2) (LinearMap.ker Xᵀ.mulVecLin) = L at hrn
      have : Module.finrank (ZMod 2) (LinearMap.ker Xᵀ.mulVecLin) = L - Xᵀ.rank := by omega
      rw [this]
    have hX_ne0 : Xᵀ.rank ≠ 0 := by
      intro hrk0
      have hX0 : X = 0 := by
        have hXT0 : Xᵀ = 0 := by
          have hbot : LinearMap.range Xᵀ.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hrk0
          ext i j
          have hmem : Xᵀ.mulVec (Pi.single j 1) ∈ LinearMap.range Xᵀ.mulVecLin := ⟨Pi.single j 1, rfl⟩
          rw [hbot, Submodule.mem_bot] at hmem
          have := congrFun hmem i
          simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
        exact Matrix.transpose_eq_zero.mp hXT0
      rw [hX0, Matrix.trace_zero] at htr; exact zero_ne_one htr
    by_cases hrk1 : Xᵀ.rank = 1
    · have hV1_pos : 1 ≤ V1.card := by
        have hne_bot : LinearMap.range Xᵀ.mulVecLin ≠ ⊥ := by
          intro hbot; rw [Matrix.rank, hbot, finrank_bot] at hrk1; omega
        obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
        have hspan_eq : Submodule.span (ZMod 2) {a} = LinearMap.range Xᵀ.mulVecLin :=
          Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha_mem))
            (by rw [finrank_span_singleton ha_ne]; exact hrk1.symm)
        have hcol : ∀ j : Fin L, ∃ b : ZMod 2, Xᵀ.mulVec (Pi.single j 1) = b • a := fun j => by
          have hm : Xᵀ.mulVec (Pi.single j 1) ∈ Submodule.span (ZMod 2) {a} := hspan_eq ▸ ⟨Pi.single j 1, rfl⟩
          rcases Submodule.mem_span_singleton.mp hm with ⟨b, hb⟩
          exact ⟨b, hb.symm⟩
        choose b hb using hcol
        have hXT_eq : ∀ i j : Fin L, Xᵀ i j = a i * b j := fun i j => by
          have := congrFun (hb j) i
          simpa [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm] using this
        have htr_eq : Matrix.trace X = ∑ i : Fin L, a i * b i := by
          unfold Matrix.trace Matrix.diag
          refine Finset.sum_congr rfl fun i _ => by rw [← Matrix.transpose_apply X i i, hXT_eq i i]
        have hXa_eq : Xᵀ.mulVec a = (∑ j : Fin L, b j * a j) • a := by
          ext i; simp only [Matrix.mulVec, dotProduct, hXT_eq, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hba1 : ∑ j : Fin L, b j * a j = 1 := by
          rw [← htr, htr_eq]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hba1, one_smul] at hXa_eq
        exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_ne⟩, hXa_eq⟩⟩
      rw [hrk1] at hV0_card
      have hpow2 : 2 ^ L = 2 * 2 ^ (L - 1) := by
        have : L = (L - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      omega
    · -- Rank `≥ 2`: `V0.card ≤ 2^(L - 2) - 1`, so `V1.card + V2.card ≥ 2^L - 2^(L - 2) = 3 * 2^(L - 2) ≥ 2^(L - 1) + 1`!
      have hrk2 : 2 ≤ Xᵀ.rank := by omega
      have hV0_le : V0.card ≤ 2 ^ (L - 2) - 1 := by
        rw [hV0_card]
        exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (by omega)) 1
      have hpow1 : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by
        have : L - 1 = (L - 2) + 1 := by omega
        rw [this, pow_succ']
      have hpow0 : 2 ^ L = 4 * 2 ^ (L - 2) := by
        have : L = (L - 2) + 2 := by omega
        conv_lhs => rw [this, pow_add]
        norm_num; ring
      have h2ge2 : 2 ≤ 2 ^ (L - 2) := by
        have : 1 ≤ L - 2 := by omega
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (L - 2) := Nat.pow_le_pow_right (by norm_num) this
      omega
  -- 4. Explicit `L`-blocklength linear section `s_{(v, w)}(u) = (v wᵀ) *ᵥ (u 0)` achieves `1/L`, matching `P_cut` on `{(e_i, e_i)}`!
  let s : DetSection inst L :=
    { hL := by omega
      toFun := fun u k j => (e k).1.1 j * dotProduct (e k).1.2 (u 0)
      ker_F := fun u => by
        ext r j
        change (inst.F.mulVec (fun k => (e k).1.1 j * dotProduct (e k).1.2 (u 0))) r = 0
        have hmem : inst.F.mulVec (fun k => (e k).1.1 j * dotProduct (e k).1.2 (u 0)) = 0 := by
          rw [hker]
          refine ⟨Matrix.of fun a b => if a = j then u 0 b else 0, fun k => ?_⟩
          simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
          symm
          rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte]; congr 1; refine Finset.sum_congr rfl fun b _ => by ring
          · intro a _ haj; simp [haj]
          · intro h; exact absurd (Finset.mem_univ j) h
        exact congrFun hmem r
      sec_G := fun u => by
        ext i j; fin_cases i
        change (inst.G.mulVec (fun k => (e k).1.1 j * dotProduct (e k).1.2 (u 0))) 0 = u 0 j
        let X : Matrix (Fin L) (Fin L) (ZMod 2) := Matrix.of fun a b => if a = j then u 0 b else 0
        have hfun : (fun k => (e k).1.1 j * dotProduct (e k).1.2 (u 0)) =
            (fun k => dotProduct (e k).1.1 (X.mulVec (e k).1.2)) := by
          ext k
          symm
          change ∑ a : Fin L, (e k).1.1 a * ∑ b : Fin L, X a b * (e k).1.2 b = (e k).1.1 j * ∑ b : Fin L, (e k).1.2 b * u 0 b
          rw [Finset.sum_eq_single j]
          · simp only [X, Matrix.of_apply, ↓reduceIte]; congr 1; refine Finset.sum_congr rfl fun b _ => by ring
          · intro a _ haj; simp only [X, Matrix.of_apply, haj, ↓reduceIte, zero_mul, Finset.sum_const_zero, mul_zero]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hfun, hG X]
        unfold Matrix.trace Matrix.diag
        rw [Finset.sum_eq_single j]
        · simp [X]
        · intro a _ haj; simp [X, haj]
        · intro h; exact absurd (Finset.mem_univ j) h }
  have hslin : s.IsLinear := by
    constructor
    · intro u1 u2; ext k j
      change (e k).1.1 j * dotProduct (e k).1.2 (u1 0 + u2 0) =
        (e k).1.1 j * dotProduct (e k).1.2 (u1 0) + (e k).1.1 j * dotProduct (e k).1.2 (u2 0)
      rw [dotProduct_add, mul_add]
    · intro c u; ext k j
      change (e k).1.1 j * dotProduct (e k).1.2 (c • u 0) = c * ((e k).1.1 j * dotProduct (e k).1.2 (u 0))
      rw [dotProduct_smul, smul_eq_mul]; ring
  have hs_rate : ∀ k : Fin K, s.coordEntropyVec k ≤ 1 / (L : ℝ) := fun k => by
    let φ : ZMod 2 → (Fin L → ZMod 2) := fun α j => (e k).1.1 j * α
    let ψ : Matrix (Fin 1) (Fin L) (ZMod 2) → ZMod 2 := fun u => dotProduct (e k).1.2 (u 0)
    have hHq_le : Hq (Fintype.card (ZMod 2)) (ProbDist.uniform (α := Matrix (Fin 1) (Fin L) (ZMod 2)))
        (fun u => s.toFun u k) ≤ 1 := by
      have h1 : (fun u => s.toFun u k) = φ ∘ ψ := rfl
      rw [h1]
      calc Hq (Fintype.card (ZMod 2)) (ProbDist.uniform (α := Matrix (Fin 1) (Fin L) (ZMod 2))) (φ ∘ ψ)
          ≤ Hq (Fintype.card (ZMod 2)) (ProbDist.uniform (α := Matrix (Fin 1) (Fin L) (ZMod 2))) ψ := by
            unfold Hq; exact div_le_div_of_nonneg_right (H2_map_le _ ψ φ)
              (le_of_lt (log2_pos_of_two_le (by decide)))
        _ ≤ 1 := by
            unfold Hq; exact (div_le_one (log2_pos_of_two_le (by decide))).mpr (H2_le_log2_card _ ψ)
    exact div_le_div_of_nonneg_right hHq_le (by positivity)
  -- Cut lower bound on `S_diag = {e.symm (e_i, e_i) : i : Fin L}` (`|S_diag| = L`, `rho S_diagᶜ = 0`)!
  let diagPt (i : Fin L) : {p : (Fin L → ZMod 2) × (Fin L → ZMod 2) // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ dotProduct p.1 p.2 = 1} :=
    ⟨(Pi.single i (1 : ZMod 2), Pi.single i (1 : ZMod 2)),
      fun h0 => (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h0 i),
      fun h0 => (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h0 i),
      by simp [dotProduct, Pi.single_apply]⟩
  let S_diag : Finset (Fin K) := Finset.univ.image fun i : Fin L => e.symm (diagPt i)
  have hS_card : S_diag.card = L := by
    rw [Finset.card_image_of_injective _ (fun i j hij => by
      have h1 := congrArg (fun p => p.1.1 i) (e.symm.injective hij)
      by_contra hne; simp [diagPt, Pi.single_eq_of_ne hne] at h1)]
    simp
  have hrho_Sc : inst.rho S_diagᶜ = 0 := by
    by_contra hne0
    have hle1 := rho_le_N inst S_diagᶜ
    have h1 : inst.rho S_diagᶜ = 1 := by omega
    obtain ⟨c, hcF, hcG, hcsupp⟩ := exists_codeword_supp_subset_of_rho_eq_one inst S_diagᶜ h1
    obtain ⟨X, hX⟩ := (hker c).mp hcF
    have hdiag0 : ∀ i : Fin L, X i i = 0 := fun i => by
      have hnot : e.symm (diagPt i) ∉ S_diagᶜ := by
        simp only [Finset.mem_compl, not_not]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have hc0 : c (e.symm (diagPt i)) = 0 := by
        by_contra hne; exact hnot (hcsupp _ hne)
      rw [hX, e.apply_symm_apply] at hc0
      simpa [diagPt, dotProduct, Matrix.mulVec, Pi.single_apply] using hc0
    have htr0 : Matrix.trace X = 0 := Finset.sum_eq_zero fun i _ => hdiag0 i
    have hGeq : inst.G.mulVec c 0 = Matrix.trace X := by
      have hcf : c = fun k => dotProduct (e k).1.1 (X.mulVec (e k).1.2) := funext hX
      rw [hcf]; exact hG X
    rw [hGeq, htr0] at hcG; exact zero_ne_one hcG
  have hRZ_ge : 1 / (L : ℝ) ≤ R_Z_star inst := by
    have := R_Z_star_ge_inv_card_of_cut inst S_diag (by omega) hrho_Sc
    rwa [hS_card] at this
  have hRZ_le_lin : R_Z_star inst ≤ R_Z_lin_star inst := by
    have hbdd : BddBelow {r : ℝ | (fun _ => r) ∈ inst.R_ind} :=
      ⟨0, fun r hr => (prop_foundations_b inst hr).1 ⟨0, hK_pos⟩⟩
    have hne : ({r : ℝ | (fun _ => r) ∈ inst.R_lin}).Nonempty :=
      ⟨1 / (L : ℝ), subset_closure (Set.mem_iUnion.mpr ⟨L, s.coordEntropyVec, ⟨s, hslin, rfl⟩, hs_rate⟩)⟩
    exact csInf_le_csInf hbdd hne fun r hr => R_lin_subset_R_ind inst hr
  have hRZlin_le : R_Z_lin_star inst ≤ 1 / (L : ℝ) := by
    have hmem : (fun _ => 1 / (L : ℝ)) ∈ inst.R_lin :=
      subset_closure (Set.mem_iUnion.mpr ⟨L, s.coordEntropyVec, ⟨s, hslin, rfl⟩, hs_rate⟩)
    have hbdd : BddBelow {r : ℝ | (fun _ => r) ∈ inst.R_lin} :=
      ⟨0, fun r hr => (prop_foundations_b inst (R_lin_subset_R_ind inst hr)).1 ⟨0, hK_pos⟩⟩
    exact csInf_le hbdd hmem
  have hbin_ge : ((2 ^ (L - 1) + 1 : ℕ) : ℝ) / (2 * (2 ^ L - 1 : ℕ) : ℝ) ≤ inst.R_Z_bin_star := by
    have hmin : ∀ I : Finset (Fin K), inst.rho I = 1 → 2 ^ (L - 2) * (2 ^ (L - 1) + 1) ≤ I.card := fun I hI => by
      obtain ⟨c, hcF, hcG, hcsupp⟩ := exists_codeword_supp_subset_of_rho_eq_one inst I hI
      obtain ⟨X, hX⟩ := (hker c).mp hcF
      have htr1 : Matrix.trace X = 1 := by
        have hcf : c = fun k => dotProduct (e k).1.1 (X.mulVec (e k).1.2) := funext hX
        rw [hcf, hG X] at hcG; exact hcG
      have hwt := hweight_tr1 X htr1
      have hsub : (Finset.univ.filter fun k : Fin K => dotProduct (e k).1.1 (X.mulVec (e k).1.2) ≠ 0) ⊆ I :=
        fun k hk => hcsupp k (by rw [hX k]; exact (Finset.mem_filter.mp hk).2)
      exact le_trans hwt (Finset.card_le_card hsub)
    have hbin := R_Z_bin_star_ge_of_min_support inst hK_pos (2 ^ (L - 2) * (2 ^ (L - 1) + 1)) hmin
    have hrat : ((2 ^ (L - 1) + 1 : ℕ) : ℝ) / (2 * (2 ^ L - 1 : ℕ) : ℝ) =
        ((2 ^ (L - 2) * (2 ^ (L - 1) + 1) : ℕ) : ℝ) / (K : ℝ) := by
      rw [hK_eq]
      have hpow : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by
        have : L - 1 = (L - 2) + 1 := by omega
        rw [this, pow_succ']
      rw [hpow]
      push_cast
      have hpos1 : (2 : ℝ) ^ (L - 2) ≠ 0 := by positivity
      have hpos2 : ((2 ^ L - 1 : ℕ) : ℝ) ≠ 0 := by
        have : 1 < 2 ^ L := by have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hL; omega
        exact Nat.cast_ne_zero.mpr (by omega)
      field_simp [hpos1, hpos2]
    rw [hrat]; exact hbin
  have hgt_qtr : (1 : ℝ) / 4 < ((2 ^ (L - 1) + 1 : ℕ) : ℝ) / (2 * (2 ^ L - 1 : ℕ) : ℝ) := by
    have h2L : 2 ^ L = 2 * 2 ^ (L - 1) := by
      have : L = (L - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hpos : (0 : ℝ) < 2 * ((2 ^ L - 1 : ℕ) : ℝ) := by
      have h1 : 1 < 2 ^ L := by have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hL; omega
      have h2 : (0 : ℝ) < ((2 ^ L - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith
    rw [div_lt_div_iff₀ (by norm_num) hpos]
    have hsub : ((2 ^ L - 1 : ℕ) : ℝ) = (2 : ℝ) * (2 : ℝ) ^ (L - 1) - 1 := by
      have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by norm_num)
      rw [Nat.cast_sub h1, h2L]; push_cast; ring
    rw [hsub]; push_cast; linarith
  exact ⟨hK_eq, ⟨s,hslin,hs_rate⟩, le_antisymm (le_trans hRZ_le_lin hRZlin_le) hRZ_ge,
         le_antisymm hRZlin_le (le_trans hRZ_ge hRZ_le_lin), hbin_ge, hgt_qtr⟩


end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry
