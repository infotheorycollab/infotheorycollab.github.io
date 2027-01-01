import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Model
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Foundations
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Delta4Cert
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.FoundationsLinear
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Order.Compact

/-!
# Structural Collapse, Padding Lemma, and Sharp Thresholds: Lemma 1 & Theorem 1

Proves Appendix Lemma 1 (`lem:padding`) and Theorem 1 (`thm:collapse`) of
"Individual Key Rates in Vector Linear Secure Aggregation: Geometry and Nonlinearity":
- **Lemma 1 (`lem_padding`):** Padding Lemma on `(F_2^2)^3` (60 maximal sum-free triples).
- **Theorem 1(a)(i):** Universal vector-linear collapse `R_lin = P_bin = P_cut ∩ {∑ R_k ≥ N + 1}` for `M = 1`.
- **Theorem 1(a)(ii):** Universal vector-linear collapse `R_lin = P_bin` for `d ≤ 1` via simultaneous left eigenspaces.
- **Theorem 1(b)(i)–(v):** Unrestricted collapse `R_ind = R_lin = P_bin` for `d = 0`, `M = 1` (binary / 2-valued),
  `d = 1` (hypercube submodularity), `(d = 2, N ≤ 2)` over `F_2`, and all binary `K ≤ 6`.
-/

open scoped BigOperators Matrix
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry

/-! ### 1. Universal Hypercube Submodularity Lemma (Eq. (8)) -/

section HypercubeSubmodularity

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]

/-- **Hypercube Submodularity Lemma (Eq. (8) of Theorem 1(b.iii)):**
For any `N ≥ 1`, any ambient distribution `P` of `(F, U_1, …, U_N)` with `U = (U_1, …, U_N)`
having `H_2(U) = N * L * log2 q`, setting `Z_t = F + ∑_i t_i U_i` for `t : Fin N → Bool`
(embedded as `{0, 1}^N ⊆ Fq^N`), we have:
  `∑ t, H_2(Z_t) ≥ (2^N - N - 1) * L * log2 q + H_2(Z_{\{0,1\}^N}) ≥ (2^N - 1) * L * log2 q`. -/
theorem hypercube_submodularity {Ω : Type*} [Fintype Ω] (P : ProbDist Ω)
    {L : ℕ} :
    ∀ (N : ℕ) (hN : 1 ≤ N)
      (F : Ω → (Fin L → Fq)) (U : Ω → Fin N → (Fin L → Fq))
      (hU : H2 P U = (N : ℝ) * (L : ℝ) * log2 (Fintype.card Fq)),
      let Z : Ω → (Fin N → Bool) → (Fin L → Fq) :=
        fun ω t => F ω + ∑ i : Fin N, if t i then U ω i else 0
      ((2 ^ N - N - 1 : ℕ) : ℝ) * (L : ℝ) * log2 (Fintype.card Fq) + H2 P Z ≤
        ∑ t : Fin N → Bool, H2 P (fun ω => Z ω t) ∧
      ((2 ^ N - 1 : ℕ) : ℝ) * (L : ℝ) * log2 (Fintype.card Fq) ≤
        ∑ t : Fin N → Bool, H2 P (fun ω => Z ω t) := by
  intro N
  induction N with
  | zero => intro hN; omega
  | succ N ih =>
    intro _ F U hU Z
    -- Helper: `Z` determines `U` via `U i = Z (single i true) - Z (const false)`
    have hZ_ge_U : H2 P U ≤ H2 P Z := by
      have hrec : U = (fun (z : (Fin (N + 1) → Bool) → (Fin L → Fq)) (i : Fin (N + 1)) =>
          z (fun j => decide (j = i)) - z (fun _ => false)) ∘ Z := by
        funext ω i
        simp only [Function.comp_apply, Z, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero,
          add_zero]
        have hsum : (∑ j : Fin (N + 1), if decide (j = i) = true then U ω j else 0) = U ω i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum]; abel
      rw [hrec]
      exact H2_map_le P Z _
    by_cases hN0 : N = 0
    · subst hN0
      -- Base case `N + 1 = 1`: `H(Z_0) + H(Z_1) ≥ H(Z_0, Z_1) = H(Z)`
      let e1 : (Fin 1 → Bool) ≃ Bool :=
        { toFun := fun t => t 0
          invFun := fun b _ => b
          left_inv := fun t => by ext i; fin_cases i; rfl
          right_inv := fun _ => rfl }
      let eZ : ((Fin 1 → Bool) → (Fin L → Fq)) ≃ (Fin L → Fq) × (Fin L → Fq) :=
        { toFun := fun z => (z (fun _ => false), z (fun _ => true))
          invFun := fun p t => if t 0 then p.2 else p.1
          left_inv := fun z => by
            ext t j
            by_cases ht : t 0 = true
            · have hteq : t = fun _ => true := by ext i; fin_cases i; exact ht
              subst hteq; simp
            · have ht' : t 0 = false := Bool.eq_false_iff.mpr ht
              have hteq : t = fun _ => false := by ext i; fin_cases i; exact ht'
              subst hteq; simp
          right_inv := fun ⟨a, b⟩ => by ext j <;> simp }
      have hH_eq : H2 P Z = H2 P (fun ω => (Z ω (fun _ => false), Z ω (fun _ => true))) :=
        (H2_congr_equiv P Z eZ).symm
      have hpair := H2_pair_le_add P (fun ω => Z ω (fun _ => false)) (fun ω => Z ω (fun _ => true))
      have hsum_eq : ∑ t : Fin 1 → Bool, H2 P (fun ω => Z ω t) =
          H2 P (fun ω => Z ω (fun _ => false)) + H2 P (fun ω => Z ω (fun _ => true)) := by
        rw [← Fintype.sum_equiv e1.symm (fun b => H2 P (fun ω => Z ω (e1.symm b)))
          (fun t => H2 P (fun ω => Z ω t)) (fun _ => rfl)]
        simp [e1, Fintype.sum_bool, add_comm]
      rw [hsum_eq, hH_eq]
      have h1 : ((2 ^ 1 - 1 - 1 : ℕ) : ℝ) = 0 := by norm_num
      have h2 : ((2 ^ 1 - 1 : ℕ) : ℝ) = 1 := by norm_num
      rw [h1, h2]
      constructor
      · linarith
      · have hU1 : H2 P U = 1 * (L : ℝ) * log2 (Fintype.card Fq) := by simpa using hU
        linarith [hZ_ge_U, hH_eq, hU1]
    · -- Inductive step `N ≥ 1`: split `Fin (N + 1) → Bool` into `H_0 = {t last = false}` and `H_1 = {t last = true}`
      have hN1 : 1 ≤ N := by omega
      let U_init : Ω → Fin N → (Fin L → Fq) := fun ω i => U ω i.castSucc
      let U_last : Ω → (Fin L → Fq) := fun ω => U ω (Fin.last N)
      -- Show `H2 P U_init = N * L * log2 q` (from `H2 P U = (N+1) * L * log2 q`, `H2 P U_init ≤ N * L * log2 q`, `H2 P U_last ≤ L * log2 q`)
      have hU_split : H2 P U ≤ H2 P U_init + H2 P U_last := by
        let eU : (Fin (N + 1) → (Fin L → Fq)) ≃ (Fin N → (Fin L → Fq)) × (Fin L → Fq) :=
          { toFun := fun u => (fun i => u i.castSucc, u (Fin.last N))
            invFun := fun p i => Fin.lastCases p.2 (fun j => p.1 j) i
            left_inv := fun u => by
              ext i j; refine Fin.lastCases ?_ ?_ i <;> simp
            right_inv := fun ⟨u1, u2⟩ => by
              apply Prod.ext
              · ext i j; simp
              · ext j; simp }
        have h1 := H2_congr_equiv P U eU
        rw [← h1]
        exact H2_pair_le_add P U_init U_last
      have hU_init_le : H2 P U_init ≤ (N : ℝ) * (L : ℝ) * log2 (Fintype.card Fq) := by
        have hle := H2_le_log2_card P U_init
        have hcard : Fintype.card (Fin N → Fin L → Fq) = (Fintype.card Fq) ^ (N * L) := by
          rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
        rw [hcard] at hle
        have hlog : log2 (((Fintype.card Fq) ^ (N * L) : ℕ) : ℝ) =
            (N : ℝ) * (L : ℝ) * log2 (Fintype.card Fq) := by
          unfold log2; rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul]; ring
        linarith
      have hU_last_le : H2 P U_last ≤ (L : ℝ) * log2 (Fintype.card Fq) := by
        have hle := H2_le_log2_card P U_last
        have hcard : Fintype.card (Fin L → Fq) = (Fintype.card Fq) ^ L := by
          rw [Fintype.card_fun, Fintype.card_fin]
        rw [hcard] at hle
        have hlog : log2 (((Fintype.card Fq) ^ L : ℕ) : ℝ) = (L : ℝ) * log2 (Fintype.card Fq) := by
          unfold log2; rw [Nat.cast_pow, Real.log_pow]; ring
        linarith
      have hU_init_eq : H2 P U_init = (N : ℝ) * (L : ℝ) * log2 (Fintype.card Fq) := by
        have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := Nat.cast_succ N
        rw [hcast] at hU
        linarith
      -- Apply IH to `(F, U_init)` and `(F + U_last, U_init)`
      have hIH0 := (ih hN1 F U_init hU_init_eq).1
      have hIH1 := (ih hN1 (fun ω => F ω + U_last ω) U_init hU_init_eq).1
      let Z0 : Ω → (Fin N → Bool) → (Fin L → Fq) :=
        fun ω t => F ω + ∑ i : Fin N, if t i then U_init ω i else 0
      let Z1 : Ω → (Fin N → Bool) → (Fin L → Fq) :=
        fun ω t => (F ω + U_last ω) + ∑ i : Fin N, if t i then U_init ω i else 0
      -- Both `Z0` and `Z1` determine `U_init`, and `(Z0, Z1)` is equivalent to `Z`!
      let recFn : ((Fin N → Bool) → (Fin L → Fq)) → (Fin N → (Fin L → Fq)) :=
        fun z i => z (fun j => decide (j = i)) - z (fun _ => false)
      have hZ0_det : H2 P (fun ω => (Z0 ω, U_init ω)) = H2 P Z0 := by
        have hfun : (fun ω => (Z0 ω, U_init ω)) = (fun ω => (Z0 ω, recFn (Z0 ω))) := by
          funext ω; refine Prod.ext rfl ?_; ext i j
          simp only [recFn, Z0, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero,
            Pi.sub_apply, Pi.add_apply, Finset.sum_apply]
          have hsum : (∑ k : Fin N, (if decide (k = i) = true then U_init ω k else 0) j) = U_init ω i j := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum, Pi.zero_apply]; ring
        rw [hfun]
        exact H2_pair_det P Z0 recFn
      have hZ1_det : H2 P (fun ω => (Z1 ω, U_init ω)) = H2 P Z1 := by
        have hfun : (fun ω => (Z1 ω, U_init ω)) = (fun ω => (Z1 ω, recFn (Z1 ω))) := by
          funext ω; refine Prod.ext rfl ?_; ext i j
          simp only [recFn, Z1, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero,
            Pi.sub_apply, Pi.add_apply, Finset.sum_apply]
          have hsum : (∑ k : Fin N, (if decide (k = i) = true then U_init ω k else 0) j) = U_init ω i j := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum, Pi.zero_apply]; ring
        rw [hfun]
        exact H2_pair_det P Z1 recFn
      -- Submodularity: `H(Z0, Z1, U_init) + H(U_init) ≤ H(Z0, U_init) + H(Z1, U_init)`
      have hsub := H2_submod P Z0 Z1 U_init
      rw [hZ0_det, hZ1_det, hU_init_eq] at hsub
      have hZ01_eq_Z : H2 P (fun ω => (Z0 ω, Z1 ω)) = H2 P Z := by
        let eZ : ((Fin (N + 1) → Bool) → (Fin L → Fq)) ≃
            ((Fin N → Bool) → (Fin L → Fq)) × ((Fin N → Bool) → (Fin L → Fq)) :=
          { toFun := fun z =>
              (fun t => z (Fin.snoc t false), fun t => z (Fin.snoc t true))
            invFun := fun p t =>
              if t (Fin.last N) then p.2 (Fin.init t) else p.1 (Fin.init t)
            left_inv := fun z => by
              ext t j; dsimp only
              by_cases ht : t (Fin.last N) = true
              · rw [if_pos ht]; congr 1
                have := Fin.snoc_init_self t; rw [ht] at this; exact this
              · have ht' : t (Fin.last N) = false := Bool.eq_false_iff.mpr ht
                rw [if_neg ht]; congr 1
                have := Fin.snoc_init_self t; rw [ht'] at this; exact this
            right_inv := fun ⟨z0, z1⟩ => by
              apply Prod.ext
              · ext t j; simp [Fin.snoc_last, Fin.init_snoc]
              · ext t j; simp [Fin.snoc_last, Fin.init_snoc] }
        have hcomp : eZ ∘ Z = fun ω => (Z0 ω, Z1 ω) := by
          funext ω
          apply Prod.ext
          · ext t j
            simp only [Function.comp_apply, eZ, Equiv.coe_fn_mk, Z, Z0, U_init,
              Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true,
              ↓reduceIte, add_zero]
          · ext t j
            simp only [Function.comp_apply, eZ, Equiv.coe_fn_mk, Z, Z1, U_init, U_last,
              Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, ↓reduceIte,
              Pi.add_apply, Finset.sum_apply]
            ring
        rw [← hcomp]
        exact H2_congr_equiv P Z eZ
      have hZ_le_triple : H2 P Z ≤ H2 P (fun ω => (Z0 ω, Z1 ω, U_init ω)) := by
        rw [← hZ01_eq_Z]
        exact H2_map_le P (fun ω => (Z0 ω, Z1 ω, U_init ω)) (fun t => (t.1, t.2.1))
      -- Split the sum `∑ t : Fin (N+1) → Bool, H(Z t) = ∑ t : Fin N → Bool, H(Z0 t) + ∑ t, H(Z1 t)`
      have hsum_split : ∑ t : Fin (N + 1) → Bool, H2 P (fun ω => Z ω t) =
          (∑ t : Fin N → Bool, H2 P (fun ω => Z0 ω t)) +
          (∑ t : Fin N → Bool, H2 P (fun ω => Z1 ω t)) := by
        let eT : (Fin (N + 1) → Bool) ≃ Bool × (Fin N → Bool) :=
          { toFun := fun t => (t (Fin.last N), Fin.init t)
            invFun := fun p => Fin.snoc p.2 p.1
            left_inv := fun t => Fin.snoc_init_self t
            right_inv := fun ⟨b, t⟩ => by ext <;> simp [Fin.snoc_last, Fin.init_snoc] }
        rw [← Fintype.sum_equiv eT.symm (fun p => H2 P (fun ω => Z ω (eT.symm p)))
          (fun t => H2 P (fun ω => Z ω t)) (fun _ => rfl)]
        rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun t _ => ?_
          congr 1; funext ω
          simp [eT, Z, Z0, U_init, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
        · refine Finset.sum_congr rfl fun t _ => ?_
          congr 1; funext ω; ext j
          simp only [eT, Equiv.coe_fn_symm_mk, Z, Z1, U_init, U_last, Fin.sum_univ_castSucc,
            Fin.snoc_castSucc, Fin.snoc_last, ↓reduceIte, Pi.add_apply, Finset.sum_apply]
          ring
      -- Combine! Note `2 * (2^N - N - 1) + N = 2^(N+1) - (N+1) - 1` for `N ≥ 1`!
      have hpow_ge : N + 1 ≤ 2 ^ N := Nat.lt_two_pow_self
      have hnat_eq : 2 * (2 ^ N - N - 1) + N = 2 ^ (N + 1) - (N + 1) - 1 := by
        have h2 : 2 ^ (N + 1) = 2 * 2 ^ N := by ring
        omega
      have hcast_eq : (((2 ^ (N + 1) - (N + 1) - 1 : ℕ) : ℝ)) =
          2 * ((2 ^ N - N - 1 : ℕ) : ℝ) + (N : ℝ) := by
        rw [← hnat_eq]; push_cast; ring
      have hpart1 : ((2 ^ (N + 1) - (N + 1) - 1 : ℕ) : ℝ) * (L : ℝ) * log2 (Fintype.card Fq) + H2 P Z ≤
          ∑ t : Fin (N + 1) → Bool, H2 P (fun ω => Z ω t) := by
        rw [hsum_split, hcast_eq]
        linarith [hIH0, hIH1, hsub, hZ_le_triple]
      refine ⟨hpart1, ?_⟩
      have hnat2 : (2 ^ (N + 1) - (N + 1) - 1) + (N + 1) = 2 ^ (N + 1) - 1 := by
        have h2 : 2 ^ (N + 1) = 2 * 2 ^ N := by ring
        omega
      have hcast2 : ((2 ^ (N + 1) - 1 : ℕ) : ℝ) =
          ((2 ^ (N + 1) - (N + 1) - 1 : ℕ) : ℝ) + ((N + 1 : ℕ) : ℝ) := by
        rw [← hnat2]; push_cast; ring
      rw [hcast2]
      linarith [hpart1, hZ_ge_U, hU]

end HypercubeSubmodularity

/-! ### 2. Theorem 1(a)(ii): Simultaneous Left Eigenspaces (`d ≤ 1`) -/

section SimultaneousEigenspaces

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]

/-- **Simultaneous Left Eigenspace Direct Sum (Theorem 1(a)(ii)):**
Given matrices `A : Fin N → Matrix (Fin L) (Fin L) Fq` and a finite family of distinct eigenvalue
vectors `c : Fin m → (Fin N → Fq)`, the simultaneous left eigenspaces
`V(c_r) = {y : Fin L → Fq | ∀ i, A_iᵀ *ᵥ y = c_r i • y}` are independent, so
`∑ r, finrank (V(c_r)) ≤ L`. -/
theorem simultaneous_left_eigenspaces_sum_finrank_le {N L m : ℕ}
    (A : Fin N → Matrix (Fin L) (Fin L) Fq)
    (c : Fin m → (Fin N → Fq)) (hc : Function.Injective c) :
    let V : Fin m → Submodule Fq (Fin L → Fq) := fun r =>
      { carrier := {y | ∀ i : Fin N, (A i)ᵀ.mulVec y = c r i • y}
        add_mem' := fun h1 h2 i => by rw [Matrix.mulVec_add, h1 i, h2 i, smul_add]
        zero_mem' := fun i => by simp
        smul_mem' := fun a y hy i => by rw [Matrix.mulVec_smul, hy i, smul_comm] }
    ∑ r : Fin m, Module.finrank Fq (V r) ≤ L := by
  classical
  intro V
  -- Prove by induction on `k` that any linear relation `∑ r ∈ S, y r = 0` with `y r ∈ V r`
  -- forces `y r = 0` for all `r ∈ S` (shortest nontrivial relation argument!).
  have hindep : ∀ (S : Finset (Fin m)) (y : Fin m → (Fin L → Fq)),
      (∀ r ∈ S, y r ∈ V r) → (∑ r ∈ S, y r = 0) → ∀ r ∈ S, y r = 0 := by
    intro S
    induction hcard : S.card using Nat.strong_induction_on generalizing S with
    | _ k ih =>
      intro y hy hsum r hr
      by_cases h1 : S.card ≤ 1
      · have hS_eq : S = {r} := by
          ext x
          simp only [Finset.mem_singleton]
          constructor
          · intro hx
            by_contra hne
            have h2 : ({x, r} : Finset (Fin m)).card ≤ S.card :=
              Finset.card_le_card (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
            rw [Finset.card_pair hne] at h2; omega
          · rintro rfl; exact hr
        rw [hS_eq, Finset.sum_singleton] at hsum; exact hsum
      · -- `S.card ≥ 2`: pick `r' ∈ S` with `r' ≠ r`
        obtain ⟨r', hr', hne⟩ : ∃ r' ∈ S, r' ≠ r := by
          by_contra h; push Not at h
          have hsub : S ⊆ {r} := fun x hx => Finset.mem_singleton.mpr (h x hx)
          have hle := Finset.card_le_card hsub
          simp at hle; omega
        -- Since `c` is injective and `r ≠ r'`, pick `i : Fin N` with `c r i ≠ c r' i`
        obtain ⟨i, hi⟩ : ∃ i : Fin N, c r i ≠ c r' i := by
          by_contra h; push Not at h
          exact hne (hc (funext h)).symm
        -- Apply `(A i)ᵀ - c r' i • I` to `∑ x ∈ S, y x = 0`:
        -- eliminates `r'`, leaving `∑ x ∈ S.erase r', (c x i - c r' i) • y x = 0`!
        let y' : Fin m → (Fin L → Fq) := fun x => (c x i - c r' i) • y x
        have hy'_mem : ∀ x ∈ S.erase r', y' x ∈ V x := fun x hx =>
          (V x).smul_mem _ (hy x (Finset.mem_of_mem_erase hx))
        have hy'_sum : ∑ x ∈ S.erase r', y' x = 0 := by
          have hA0 : (A i)ᵀ.mulVec (∑ x ∈ S, y x) - c r' i • (∑ x ∈ S, y x) = 0 := by
            rw [hsum, Matrix.mulVec_zero, smul_zero, sub_self]
          have hexp : (A i)ᵀ.mulVec (∑ x ∈ S, y x) - c r' i • (∑ x ∈ S, y x) =
              ∑ x ∈ S, y' x := by
            rw [Matrix.mulVec_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [hy x hx i, ← sub_smul]
          rw [hexp, ← Finset.add_sum_erase S y' hr'] at hA0
          have hr'0 : y' r' = 0 := by simp [y']
          rw [hr'0, zero_add] at hA0
          exact hA0
        have hlt : (S.erase r').card < k := by
          rw [Finset.card_erase_of_mem hr', hcard]; omega
        have hr_in : r ∈ S.erase r' := Finset.mem_erase.mpr ⟨hne.symm, hr⟩
        have h0 := ih (S.erase r').card hlt (S.erase r') rfl y' hy'_mem hy'_sum r hr_in
        exact (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hi)
  -- Therefore the sum map `(∀ r, V r) →ₗ (Fin L → Fq)` is injective, so `∑ r, finrank (V r) ≤ L`!
  let Φ : (∀ r : Fin m, V r) →ₗ[Fq] (Fin L → Fq) :=
    { toFun := fun y => ∑ r : Fin m, (y r).1
      map_add' := fun y1 y2 => by simp [Finset.sum_add_distrib]
      map_smul' := fun c y => by simp [Finset.smul_sum] }
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    have h0 := hindep Finset.univ (fun r => (y r).1) (fun r _ => (y r).2) hy
    ext r j
    exact congrFun (h0 r (Finset.mem_univ r)) j
  have hle := LinearMap.finrank_le_finrank_of_injective hΦ_inj
  rw [Module.finrank_pi_fintype, Module.finrank_fin_fun] at hle
  exact hle

end SimultaneousEigenspaces

/-! ### 3. General `P_bin` Properties and Theorem 1(a)(i) (`M = 1` Collapse) -/

section PbinAndM1

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]

/-- Helper: `inst.rho I = dim(range(G_I | ker F_I))`. -/
lemma rho_eq_finrank_range_G_kerF {M N K : ℕ} (inst : VLSAInstance Fq M N K)
    (I : Finset (Fin K)) :
    let φF : (I → Fq) →ₗ[Fq] (Fin M → Fq) := Matrix.mulVecLin (inst.subF I)
    let φG : (I → Fq) →ₗ[Fq] (Fin N → Fq) := Matrix.mulVecLin (inst.G.submatrix id Subtype.val)
    inst.rho I = Module.finrank Fq (LinearMap.range (φG.domRestrict (LinearMap.ker φF))) := by
  classical
  intro φF φG
  let φFG : (I → Fq) →ₗ[Fq] (Fin M ⊕ Fin N → Fq) := Matrix.mulVecLin (inst.subFG I)
  have hker_eq : LinearMap.ker (φG.domRestrict (LinearMap.ker φF)) =
      (LinearMap.ker φFG).comap (LinearMap.ker φF).subtype := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_comap,
      Submodule.coe_subtype, φF, φG, φFG, Matrix.mulVecLin_apply] at hx ⊢
    constructor
    · intro hG; ext (i | j); exact congrFun hx i; exact congrFun hG j
    · intro hFG; ext j; exact congrFun hFG (Sum.inr j)
  have hsub_le : LinearMap.ker φFG ≤ LinearMap.ker φF := by
    intro x hx; simp only [LinearMap.mem_ker, φF, φFG, Matrix.mulVecLin_apply] at hx ⊢
    ext i; exact congrFun hx (Sum.inl i)
  have hker_finrank : Module.finrank Fq (LinearMap.ker (φG.domRestrict (LinearMap.ker φF))) =
      Module.finrank Fq (LinearMap.ker φFG) := by
    rw [hker_eq]
    have hmap := Submodule.map_comap_eq_of_le (f := (LinearMap.ker φF).subtype)
      (by simpa [Submodule.range_subtype] using hsub_le)
    have h1 := LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective (LinearMap.ker φF).subtype (Submodule.subtype_injective _)
        ((LinearMap.ker φFG).comap (LinearMap.ker φF).subtype))
    rw [hmap] at h1; exact h1
  have hnullF := LinearMap.finrank_range_add_finrank_ker φF
  have hnullFG := LinearMap.finrank_range_add_finrank_ker φFG
  have hnullRes := LinearMap.finrank_range_add_finrank_ker (φG.domRestrict (LinearMap.ker φF))
  have hker_le : Module.finrank Fq (LinearMap.ker φFG) ≤ Module.finrank Fq (LinearMap.ker φF) :=
    Submodule.finrank_mono hsub_le
  unfold VLSAInstance.rho
  change Module.finrank Fq (LinearMap.range φFG) - Module.finrank Fq (LinearMap.range φF) =
    Module.finrank Fq (LinearMap.range (φG.domRestrict (LinearMap.ker φF)))
  omega

/-- Every valid binary support `I` (`inst.rho I = N`) admits an `L = 1` linear section supported on `I`,
so `VLSAInstance.indicatorVec I ∈ inst.R_lin`. -/
lemma indicatorVec_mem_R_lin {M N K : ℕ} (inst : VLSAInstance Fq M N K)
    (I : Finset (Fin K)) (hI : inst.rho I = N) :
    VLSAInstance.indicatorVec I ∈ inst.R_lin := by
  classical
  let φF : (I → Fq) →ₗ[Fq] (Fin M → Fq) := Matrix.mulVecLin (inst.subF I)
  let φG : (I → Fq) →ₗ[Fq] (Fin N → Fq) := Matrix.mulVecLin (inst.G.submatrix id Subtype.val)
  have hrange_finrank : Module.finrank Fq (LinearMap.range (φG.domRestrict (LinearMap.ker φF))) = N := by
    rw [← rho_eq_finrank_range_G_kerF inst I]; exact hI
  have hsurj : Function.Surjective (φG.domRestrict (LinearMap.ker φF)) := by
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq (by rw [hrange_finrank, Module.finrank_fin_fun])
  have hpre : ∀ j : Fin N, ∃ x : I → Fq,
      (inst.subF I).mulVec x = 0 ∧ (inst.G.submatrix id Subtype.val).mulVec x = Pi.single j 1 := by
    intro j; obtain ⟨⟨x, hx⟩, hG⟩ := hsurj (Pi.single j 1); exact ⟨x, hx, hG⟩
  choose xBasis hxF hxG using hpre
  let s : DetSection inst 1 :=
    { hL := Nat.zero_lt_one
      toFun := fun u => Matrix.of fun k j =>
        if hk : k ∈ I then ∑ i : Fin N, xBasis i ⟨k, hk⟩ * u i j else 0
      ker_F := fun u => by
        ext r j; simp only [Matrix.mul_apply, Matrix.zero_apply, Matrix.of_apply]
        calc ∑ k : Fin K, inst.F r k * (if hk : k ∈ I then ∑ i : Fin N, xBasis i ⟨k, hk⟩ * u i j else 0)
            = ∑ k : I, inst.subF I r k * ∑ i : Fin N, xBasis i k * u i j := by
                rw [← Finset.sum_subset (Finset.subset_univ I) (fun k _ hk => by simp [hk]),
                  ← Finset.sum_coe_sort I]
                refine Finset.sum_congr rfl fun k _ => by simp [k.2, VLSAInstance.subF]
          _ = ∑ i : Fin N, (∑ k : I, inst.subF I r k * xBasis i k) * u i j := by
                simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
          _ = ∑ i : Fin N, 0 * u i j := by
                refine Finset.sum_congr rfl fun i _ => congrArg (· * u i j) (congrFun (hxF i) r)
          _ = 0 := by simp
      sec_G := fun u => by
        ext r j; simp only [Matrix.mul_apply, Matrix.of_apply]
        calc ∑ k : Fin K, inst.G r k * (if hk : k ∈ I then ∑ i : Fin N, xBasis i ⟨k, hk⟩ * u i j else 0)
            = ∑ k : I, (inst.G.submatrix id Subtype.val) r k * ∑ i : Fin N, xBasis i k * u i j := by
                rw [← Finset.sum_subset (Finset.subset_univ I) (fun k _ hk => by simp [hk]),
                  ← Finset.sum_coe_sort I]
                refine Finset.sum_congr rfl fun k _ => by simp [k.2]
          _ = ∑ i : Fin N, (∑ k : I, (inst.G.submatrix id Subtype.val) r k * xBasis i k) * u i j := by
                simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
          _ = ∑ i : Fin N, (if r = i then (1 : Fq) else 0) * u i j := by
                refine Finset.sum_congr rfl fun i _ => ?_
                have hGi := congrFun (hxG i) r
                simpa [Matrix.mulVec, dotProduct, Pi.single_apply, eq_comm] using congrArg (· * u i j) hGi
          _ = u r j := by
                rw [Finset.sum_eq_single r]; simp; intro i _ hi; simp [Ne.symm hi]; intro h; exact absurd (Finset.mem_univ _) h }
  have hs_lin : s.IsLinear := ⟨fun u1 u2 => by
      ext k j; simp only [s, Matrix.of_apply, Matrix.add_apply]
      split_ifs <;> simp [mul_add, Finset.sum_add_distrib],
    fun c u => by
      ext k j; simp only [s, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp [Finset.mul_sum, mul_left_comm]⟩
  refine subset_closure (Set.mem_iUnion.mpr ⟨1, s.coordEntropyVec, ⟨s, hs_lin, rfl⟩, fun k => ?_⟩)
  rw [linear_section_coordEntropy_eq_rank s hs_lin k]
  simp only [Nat.cast_one, div_one, VLSAInstance.indicatorVec]
  split_ifs with hk
  · have hle : (sectionCoordMatrix s hs_lin k).rank ≤ 1 := by
      have h := Submodule.finrank_le (LinearMap.range (Matrix.mulVecLin (sectionCoordMatrix s hs_lin k)))
      rwa [Module.finrank_fin_fun] at h
    exact_mod_cast hle
  · have hzero : sectionCoordMatrix s hs_lin k = 0 := by
      ext j p
      simp only [sectionCoordMatrix, LinearMap.toMatrix'_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.of_apply, Matrix.zero_apply, s, hk, ↓reduceDIte]
    rw [hzero, Matrix.rank_zero]; simp

/-- `R_lin ⊆ R_ind`. -/
lemma R_lin_sub_R_ind {M N K : ℕ} (inst : VLSAInstance Fq M N K) :
    inst.R_lin ⊆ inst.R_ind := by
  rw [prop_foundations_a_ind inst]
  refine closure_minimal ?_ (upwardHull_closure_H_set_closed inst)
  rintro R hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨L, h, ⟨s, _, rfl⟩, hle⟩ := hR
  exact ⟨s.coordEntropyVec, subset_closure ⟨L, s, rfl⟩, hle⟩

/-- `P_bin` is closed and convex. -/
lemma P_bin_isClosed_and_convex {M N K : ℕ} (inst : VLSAInstance Fq M N K) :
    IsClosed inst.P_bin ∧ Convex ℝ inst.P_bin := by
  let V : Set (Fin K → ℝ) := {v | ∃ I : Finset (Fin K), inst.rho I = N ∧ v = VLSAInstance.indicatorVec I}
  have hV_fin : V.Finite := by
    have hsub : V ⊆ Set.range (VLSAInstance.indicatorVec (K := K)) := by rintro v ⟨I, _, rfl⟩; exact ⟨I, rfl⟩
    exact (Set.finite_range _).subset hsub
  have hC_comp : IsCompact (convexHull ℝ V) := hV_fin.isCompact_convexHull (𝕜 := ℝ)
  have hC_conv : Convex ℝ (convexHull ℝ V) := convex_convexHull ℝ V
  constructor
  · rw [← isSeqClosed_iff_isClosed]
    intro u x hu htend
    choose y hy hy_le using hu
    obtain ⟨y0, hy0, φ, hφ, hyφ⟩ := hC_comp.isSeqCompact hy
    refine ⟨y0, hy0, fun k => ?_⟩
    have hx_sub := htend.comp hφ.tendsto_atTop
    have h1 := (continuous_apply k).continuousAt.tendsto.comp hyφ
    have h2 := (continuous_apply k).continuousAt.tendsto.comp hx_sub
    exact le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun n => hy_le (φ n) k)
  · rintro R1 ⟨y1, hy1, h1⟩ R2 ⟨y2, hy2, h2⟩ a b ha hb hab
    refine ⟨a • y1 + b • y2, hC_conv hy1 hy2 ha hb hab, fun k => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [h1 k, h2 k]

/-- Upward closure, convexity, and exact blocklengths under stacking. -/
lemma R_lin_structure {M N K : ℕ} (inst : VLSAInstance Fq M N K) :
    (∀ R ∈ inst.R_lin, ∀ R', (∀ k, R k ≤ R' k) → R' ∈ inst.R_lin) ∧
    Convex ℝ inst.R_lin ∧
    (∀ {L1 L2 : ℕ} (s1 : DetSection inst L1) (hs1 : s1.IsLinear)
      (s2 : DetSection inst L2) (hs2 : s2.IsLinear),
      ∃ (s3 : DetSection inst (L1 + L2)) (hs3 : s3.IsLinear),
        ∀ k : Fin K, s3.coordEntropyVec k ≤
          ((L1 : ℝ) / ((L1 + L2 : ℕ) : ℝ)) * s1.coordEntropyVec k +
          ((L2 : ℝ) / ((L1 + L2 : ℕ) : ℝ)) * s2.coordEntropyVec k) := by
  classical
  -- Show `R_lin` is upward-closed and convex via block-diagonal stacking of linear `DetSection`s.
  have hR_up : ∀ R ∈ inst.R_lin, ∀ R', (∀ k, R k ≤ R' k) → R' ∈ inst.R_lin := by
    intro R hR R' hle
    rw [VLSAInstance.R_lin, Metric.mem_closure_iff] at hR ⊢
    intro ε hε
    obtain ⟨y, hy, hdist⟩ := hR ε hε
    simp only [Set.mem_iUnion] at hy
    obtain ⟨L, z, hz, hz_le⟩ := hy
    refine ⟨fun k => y k + (R' k - R k), ?_, ?_⟩
    · simp only [Set.mem_iUnion]; exact ⟨L, z, hz, fun k => by linarith [hz_le k, hle k]⟩
    · rw [dist_pi_lt_iff hε] at hdist ⊢
      intro k; have hk := hdist k; rw [Real.dist_eq] at hk ⊢
      have : R' k - (y k + (R' k - R k)) = R k - y k := by ring
      rw [this]; exact hk
  -- Stack two linear sections `(s1, L1)` and `(s2, L2)` into a linear section at length `L1 + L2`
  have hstack : ∀ {L1 L2 : ℕ} (s1 : DetSection inst L1) (hs1 : s1.IsLinear)
      (s2 : DetSection inst L2) (hs2 : s2.IsLinear),
      ∃ (s3 : DetSection inst (L1 + L2)) (hs3 : s3.IsLinear),
        ∀ k : Fin K, s3.coordEntropyVec k ≤
          ((L1 : ℝ) / ((L1 + L2 : ℕ) : ℝ)) * s1.coordEntropyVec k +
          ((L2 : ℝ) / ((L1 + L2 : ℕ) : ℝ)) * s2.coordEntropyVec k := by
    intro L1 L2 s1 hs1 s2 hs2
    let eCol : Fin (L1 + L2) ≃ Fin L1 ⊕ Fin L2 := finSumFinEquiv.symm
    let proj1 : Matrix (Fin N) (Fin (L1 + L2)) Fq → Matrix (Fin N) (Fin L1) Fq :=
      fun u => Matrix.of fun i c1 => u i (finSumFinEquiv (Sum.inl c1))
    let proj2 : Matrix (Fin N) (Fin (L1 + L2)) Fq → Matrix (Fin N) (Fin L2) Fq :=
      fun u => Matrix.of fun i c2 => u i (finSumFinEquiv (Sum.inr c2))
    let s3 : DetSection inst (L1 + L2) :=
      { hL := Nat.add_pos_left s1.hL L2
        toFun := fun u => Matrix.of fun k j =>
          match eCol j with
          | Sum.inl j1 => s1.toFun (proj1 u) k j1
          | Sum.inr j2 => s2.toFun (proj2 u) k j2
        ker_F := fun u => by
          ext i j; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
          cases hj : eCol j with
          | inl j1 => exact congrFun (congrFun (s1.ker_F (proj1 u)) i) j1
          | inr j2 => exact congrFun (congrFun (s2.ker_F (proj2 u)) i) j2
        sec_G := fun u => by
          ext i j; simp only [Matrix.mul_apply, Matrix.of_apply]
          cases hj : eCol j with
          | inl j1 =>
            have h := congrFun (congrFun (s1.sec_G (proj1 u)) i) j1
            have hj' : j = finSumFinEquiv (Sum.inl j1) := by
              simpa [eCol] using (Equiv.symm_apply_eq finSumFinEquiv).mp hj
            simpa [Matrix.mul_apply, proj1, hj'] using h
          | inr j2 =>
            have h := congrFun (congrFun (s2.sec_G (proj2 u)) i) j2
            have hj' : j = finSumFinEquiv (Sum.inr j2) := by
              simpa [eCol] using (Equiv.symm_apply_eq finSumFinEquiv).mp hj
            simpa [Matrix.mul_apply, proj2, hj'] using h }
    have hs3 : s3.IsLinear := ⟨fun u1 u2 => by
        ext k j; simp only [s3, Matrix.of_apply, Matrix.add_apply]
        cases eCol j with
        | inl j1 =>
          have hp : proj1 (u1 + u2) = proj1 u1 + proj1 u2 := by ext i c; rfl
          rw [hp, hs1.1]; rfl
        | inr j2 =>
          have hp : proj2 (u1 + u2) = proj2 u1 + proj2 u2 := by ext i c; rfl
          rw [hp, hs2.1]; rfl,
      fun c u => by
        ext k j; simp only [s3, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        cases eCol j with
        | inl j1 =>
          have hp : proj1 (c • u) = c • proj1 u := by ext i c'; rfl
          rw [hp, hs1.2]; rfl
        | inr j2 =>
          have hp : proj2 (c • u) = c • proj2 u := by ext i c'; rfl
          rw [hp, hs2.2]; rfl⟩
    refine ⟨s3, hs3, fun k => ?_⟩
    -- Use `H2_pair_le_add` on `(s1(proj1 u) k, s2(proj2 u) k)`!
    let P3 := ProbDist.uniform (α := Matrix (Fin N) (Fin (L1 + L2)) Fq)
    let P1 := ProbDist.uniform (α := Matrix (Fin N) (Fin L1) Fq)
    let P2 := ProbDist.uniform (α := Matrix (Fin N) (Fin L2) Fq)
    let eU : Matrix (Fin N) (Fin (L1 + L2)) Fq ≃ Matrix (Fin N) (Fin L1) Fq × Matrix (Fin N) (Fin L2) Fq :=
      { toFun := fun u => (proj1 u, proj2 u)
        invFun := fun p => Matrix.of fun i j => match eCol j with
          | Sum.inl j1 => p.1 i j1 | Sum.inr j2 => p.2 i j2
        left_inv := fun u => by
          ext i j; simp only [Matrix.of_apply]
          cases hj : eCol j with
          | inl j1 =>
            have hj' : j = finSumFinEquiv (Sum.inl j1) := by simpa [eCol] using (Equiv.symm_apply_eq finSumFinEquiv).mp hj
            simp [proj1, hj']
          | inr j2 =>
            have hj' : j = finSumFinEquiv (Sum.inr j2) := by simpa [eCol] using (Equiv.symm_apply_eq finSumFinEquiv).mp hj
            simp [proj2, hj']
        right_inv := fun p => by
          ext i j <;> simp [proj1, proj2, eCol] }
    have hH3_le : H2 P3 (fun u => s3.toFun u k) ≤
        H2 P3 (fun u => s1.toFun (proj1 u) k) + H2 P3 (fun u => s2.toFun (proj2 u) k) := by
      have hcomp : (fun u => s3.toFun u k) =
          (fun p : (Fin L1 → Fq) × (Fin L2 → Fq) => fun j =>
            match eCol j with | Sum.inl j1 => p.1 j1 | Sum.inr j2 => p.2 j2) ∘
          (fun u => (s1.toFun (proj1 u) k, s2.toFun (proj2 u) k)) := by
        funext u; ext j; simp [s3]
      exact le_trans (by rw [hcomp]; exact H2_map_le _ _ _) (H2_pair_le_add P3 _ _)
    have hmap1 : ProbDist.map proj1 P3 = P1 := by
      apply probDist_ext; intro u1
      simp only [ProbDist.map, ProbDist.uniform, P3, P1]
      rw [← Equiv.sum_comp eU.symm, Fintype.sum_prod_type]
      have h1 : ∀ a : Matrix (Fin N) (Fin L1) Fq,
          (∑ b : Matrix (Fin N) (Fin L2) Fq,
            if proj1 (eU.symm (a, b)) = u1 then (1 : ℝ) / Fintype.card (Matrix (Fin N) (Fin (L1 + L2)) Fq) else 0) =
          if a = u1 then (Fintype.card (Matrix (Fin N) (Fin L2) Fq) : ℝ) / Fintype.card (Matrix (Fin N) (Fin (L1 + L2)) Fq) else 0 := by
        intro a
        have hp : ∀ b, proj1 (eU.symm (a, b)) = a := fun b => congrArg Prod.fst (eU.apply_symm_apply (a, b))
        simp_rw [hp]
        split_ifs
        · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
        · exact Finset.sum_const_zero
      simp_rw [h1]
      rw [Finset.sum_eq_single u1]
      · simp only [↓reduceIte]
        have hcard : Fintype.card (Matrix (Fin N) (Fin (L1 + L2)) Fq) =
            Fintype.card (Matrix (Fin N) (Fin L1) Fq) * Fintype.card (Matrix (Fin N) (Fin L2) Fq) := by
          rw [Fintype.card_congr eU, Fintype.card_prod]
        rw [hcard, Nat.cast_mul]
        have hne1 : (Fintype.card (Matrix (Fin N) (Fin L1) Fq) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have hne2 : (Fintype.card (Matrix (Fin N) (Fin L2) Fq) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp [hne1, hne2]
      · intro a _ ha; exact if_neg ha
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmap2 : ProbDist.map proj2 P3 = P2 := by
      apply probDist_ext; intro u2
      simp only [ProbDist.map, ProbDist.uniform, P3, P2]
      rw [← Equiv.sum_comp eU.symm, Fintype.sum_prod_type, Finset.sum_comm]
      have h2 : ∀ b : Matrix (Fin N) (Fin L2) Fq,
          (∑ a : Matrix (Fin N) (Fin L1) Fq,
            if proj2 (eU.symm (a, b)) = u2 then (1 : ℝ) / Fintype.card (Matrix (Fin N) (Fin (L1 + L2)) Fq) else 0) =
          if b = u2 then (Fintype.card (Matrix (Fin N) (Fin L1) Fq) : ℝ) / Fintype.card (Matrix (Fin N) (Fin (L1 + L2)) Fq) else 0 := by
        intro b
        have hp : ∀ a, proj2 (eU.symm (a, b)) = b := fun a => congrArg Prod.snd (eU.apply_symm_apply (a, b))
        simp_rw [hp]
        split_ifs
        · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
        · exact Finset.sum_const_zero
      simp_rw [h2]
      rw [Finset.sum_eq_single u2]
      · simp only [↓reduceIte]
        have hcard : Fintype.card (Matrix (Fin N) (Fin (L1 + L2)) Fq) =
            Fintype.card (Matrix (Fin N) (Fin L1) Fq) * Fintype.card (Matrix (Fin N) (Fin L2) Fq) := by
          rw [Fintype.card_congr eU, Fintype.card_prod]
        rw [hcard, Nat.cast_mul]
        have hne1 : (Fintype.card (Matrix (Fin N) (Fin L1) Fq) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have hne2 : (Fintype.card (Matrix (Fin N) (Fin L2) Fq) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp [hne1, hne2]
      · intro b _ hb; exact if_neg hb
      · intro h; exact absurd (Finset.mem_univ _) h
    have hH1_eq : H2 P3 (fun u => s1.toFun (proj1 u) k) = H2 P1 (fun u => s1.toFun u k) := by
      unfold H2; rw [← hmap1, map_comp_eq]; rfl
    have hH2_eq : H2 P3 (fun u => s2.toFun (proj2 u) k) = H2 P2 (fun u => s2.toFun u k) := by
      unfold H2; rw [← hmap2, map_comp_eq]; rfl
    rw [hH1_eq, hH2_eq] at hH3_le
    unfold DetSection.coordEntropyVec Hq
    have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
    have hlog_pos : 0 < log2 (Fintype.card Fq : ℝ) := by
      unfold log2; exact div_pos (Real.log_pos (by exact_mod_cast hq2)) (Real.log_pos (by norm_num))
    have hL1_pos : (0 : ℝ) < (L1 : ℝ) := Nat.cast_pos.mpr s1.hL
    have hL2_pos : (0 : ℝ) < (L2 : ℝ) := Nat.cast_pos.mpr s2.hL
    have hL3_pos : (0 : ℝ) < ((L1 + L2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.add_pos_left s1.hL L2)
    have hdiv := div_le_div_of_nonneg_right hH3_le (le_of_lt (mul_pos hL3_pos hlog_pos))
    have h1 : H2 P3 (fun u => s3.toFun u k) / log2 (Fintype.card Fq : ℝ) / ((L1 + L2 : ℕ) : ℝ) =
        H2 P3 (fun u => s3.toFun u k) / (((L1 + L2 : ℕ) : ℝ) * log2 (Fintype.card Fq : ℝ)) := by
      rw [div_div, mul_comm]
    have h2 : (H2 P1 (fun u => s1.toFun u k) + H2 P2 (fun u => s2.toFun u k)) /
        (((L1 + L2 : ℕ) : ℝ) * log2 (Fintype.card Fq : ℝ)) =
        ((L1 : ℝ) / ((L1 + L2 : ℕ) : ℝ)) * (H2 P1 (fun u => s1.toFun u k) / log2 (Fintype.card Fq : ℝ) / (L1 : ℝ)) +
        ((L2 : ℝ) / ((L1 + L2 : ℕ) : ℝ)) * (H2 P2 (fun u => s2.toFun u k) / log2 (Fintype.card Fq : ℝ) / (L2 : ℝ)) := by
      field_simp [ne_of_gt hL1_pos, ne_of_gt hL2_pos, ne_of_gt hL3_pos, ne_of_gt hlog_pos]
    linarith
  -- Repeat any linear section `r ≥ 1` times
  have hrep : ∀ (r : ℕ) (hr : 0 < r) {L : ℕ} (s : DetSection inst L) (hs : s.IsLinear),
      ∃ (sr : DetSection inst (r * L)) (hsr : sr.IsLinear),
        ∀ k : Fin K, sr.coordEntropyVec k ≤ s.coordEntropyVec k := by
    intro r hr L s hs
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0
        change ∃ (sr : DetSection inst (1 * L)) (_ : sr.IsLinear), ∀ k, sr.coordEntropyVec k ≤ s.coordEntropyVec k
        rw [one_mul]; exact ⟨s, hs, fun _ => le_rfl⟩
      · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
        obtain ⟨sr, hsr, hle⟩ := ih hr_pos
        obtain ⟨s3, hs3, h3le⟩ := hstack sr hsr s hs
        have hlen : r * L + L = (r + 1) * L := by ring
        let sr' : DetSection inst ((r + 1) * L) :=
          { hL := Nat.mul_pos (Nat.succ_pos r) s.hL
            toFun := fun u => (s3.toFun (u.submatrix id (finCongr hlen))).submatrix id (finCongr hlen.symm)
            ker_F := fun u => by
              ext i j
              have h := congrFun (congrFun (s3.ker_F (u.submatrix id (finCongr hlen))) i) (finCongr hlen.symm j)
              simpa [Matrix.mul_apply] using h
            sec_G := fun u => by
              ext i j
              have h := congrFun (congrFun (s3.sec_G (u.submatrix id (finCongr hlen))) i) (finCongr hlen.symm j)
              simpa [Matrix.mul_apply] using h }
        have hsr' : sr'.IsLinear := ⟨fun u1 u2 => by
            ext k j; simp only [sr', Matrix.submatrix_apply, id_eq, Matrix.add_apply]
            have hp : (u1 + u2).submatrix id (finCongr hlen) =
                u1.submatrix id (finCongr hlen) + u2.submatrix id (finCongr hlen) := by ext i c; rfl
            rw [hp, hs3.1]; rfl,
          fun c u => by
            ext k j; simp only [sr', Matrix.submatrix_apply, id_eq, Matrix.smul_apply, smul_eq_mul]
            have hp : (c • u).submatrix id (finCongr hlen) = c • u.submatrix id (finCongr hlen) := by ext i c'; rfl
            rw [hp, hs3.2]; rfl⟩
        refine ⟨sr', hsr', fun k => ?_⟩
        have hEnt_eq : sr'.coordEntropyVec k = s3.coordEntropyVec k := by
          let eIn : Matrix (Fin N) (Fin ((r + 1) * L)) Fq ≃ Matrix (Fin N) (Fin (r * L + L)) Fq :=
            { toFun := fun u => u.submatrix id (finCongr hlen)
              invFun := fun u => u.submatrix id (finCongr hlen.symm)
              left_inv := fun u => by ext i j; simp
              right_inv := fun u => by ext i j; simp }
          let eOut : (Fin (r * L + L) → Fq) ≃ (Fin ((r + 1) * L) → Fq) :=
            { toFun := fun v j => v (finCongr hlen.symm j)
              invFun := fun v j => v (finCongr hlen j)
              left_inv := fun v => by ext j; simp
              right_inv := fun v => by ext j; simp }
          have hH_eq : H2 (ProbDist.uniform (α := Matrix (Fin N) (Fin ((r + 1) * L)) Fq)) (fun u => sr'.toFun u k) =
              H2 (ProbDist.uniform (α := Matrix (Fin N) (Fin (r * L + L)) Fq)) (fun u => s3.toFun u k) := by
            have h1 : (fun u => sr'.toFun u k) = eOut ∘ (fun u => s3.toFun (eIn u) k) := by
              funext u; ext j; rfl
            rw [h1, H2_congr_equiv]
            unfold H2
            have hmap : ProbDist.map eIn (ProbDist.uniform (α := Matrix (Fin N) (Fin ((r + 1) * L)) Fq)) =
                ProbDist.uniform := by
              apply probDist_ext; intro y
              simp only [ProbDist.map, ProbDist.uniform]
              rw [Finset.sum_eq_single (eIn.symm y)]
              · simp [Fintype.card_congr eIn]
              · intro x _ hx; rw [if_neg fun h => hx (eIn.injective (by simpa using h))]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [← hmap, map_comp_eq]; rfl
          unfold DetSection.coordEntropyVec Hq
          rw [hH_eq, show (((r + 1) * L : ℕ) : ℝ) = ((r * L + L : ℕ) : ℝ) by exact_mod_cast hlen.symm]
        rw [hEnt_eq]
        have hpos : (0 : ℝ) < ((r * L + L : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.add_pos_right _ s.hL)
        have h1 : (((r * L : ℕ) : ℝ) / ((r * L + L : ℕ) : ℝ)) * sr.coordEntropyVec k ≤
            (((r * L : ℕ) : ℝ) / ((r * L + L : ℕ) : ℝ)) * s.coordEntropyVec k :=
          mul_le_mul_of_nonneg_left (hle k) (by positivity)
        have hsum1 : ((r * L : ℕ) : ℝ) / ((r * L + L : ℕ) : ℝ) + (L : ℝ) / ((r * L + L : ℕ) : ℝ) = 1 := by
          rw [← add_div, ← Nat.cast_add, div_self (ne_of_gt hpos)]
        have hcomb : ((r * L : ℕ) : ℝ) / ((r * L + L : ℕ) : ℝ) * s.coordEntropyVec k +
            (L : ℝ) / ((r * L + L : ℕ) : ℝ) * s.coordEntropyVec k = s.coordEntropyVec k := by
          rw [← add_mul, hsum1, one_mul]
        linarith [h3le k, h1]
  -- Convexity of `R_lin`
  have hR_conv : Convex ℝ inst.R_lin := by
    intro R1 hR1 R2 hR2 a b ha hb hab
    by_cases ha0 : a = 0
    · subst ha0; have hb1 : b = 1 := by linarith
      subst hb1; simpa using hR2
    by_cases hb0 : b = 0
    · subst hb0; have ha1 : a = 1 := by linarith
      subst ha1; simpa using hR1
    have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    rw [VLSAInstance.R_lin, Metric.mem_closure_iff] at hR1 hR2 ⊢
    intro ε hε
    obtain ⟨y1, hy1, hd1⟩ := hR1 (ε / 4) (by linarith)
    obtain ⟨y2, hy2, hd2⟩ := hR2 (ε / 4) (by linarith)
    simp only [Set.mem_iUnion] at hy1 hy2
    obtain ⟨L1, z1, ⟨s1, hs1, rfl⟩, hz1_le⟩ := hy1
    obtain ⟨L2, z2, ⟨s2, hs2, rfl⟩, hz2_le⟩ := hy2
    let Mbound : ℝ := (∑ k : Fin K, |y1 k - y2 k|) + 1
    have hMbound_pos : 0 < Mbound := by
      have : 0 ≤ ∑ k : Fin K, |y1 k - y2 k| := Finset.sum_nonneg fun k _ => abs_nonneg _
      linarith
    obtain ⟨m, hm⟩ := exists_nat_gt (max (4 * Mbound / ε) (max (2 / a) (2 / b)))
    have hm_pos : 0 < m := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) (le_of_lt hm)))
    let p : ℕ := Nat.floor (a * (m : ℝ))
    have hp_pos : 0 < p := Nat.floor_pos.mpr (by
      have h1 : 2 / a < (m : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hm
      have h2 := (div_lt_iff₀ ha_pos).mp h1
      nlinarith)
    have hp_lt_m : p < m := (Nat.cast_lt (α := ℝ)).mp (by
      have h1 : 2 / b < (m : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hm
      have hbm : (2 : ℝ) < b * (m : ℝ) := by have := (div_lt_iff₀ hb_pos).mp h1; nlinarith
      have hple : (p : ℝ) ≤ a * (m : ℝ) := Nat.floor_le (by positivity)
      have hsum : a * (m : ℝ) + b * (m : ℝ) = (m : ℝ) := by rw [← add_mul, hab, one_mul]
      linarith)
    let q : ℕ := m - p
    have hq_pos : 0 < q := Nat.sub_pos_of_lt hp_lt_m
    obtain ⟨sr1, hsr1, hsr1_le⟩ := hrep (p * L2) (Nat.mul_pos hp_pos s2.hL) s1 hs1
    obtain ⟨sr2, hsr2, hsr2_le⟩ := hrep (q * L1) (Nat.mul_pos hq_pos s1.hL) s2 hs2
    obtain ⟨s3, hs3, hs3_le⟩ := hstack sr1 hsr1 sr2 hsr2
    let Ltot : ℕ := p * L2 * L1 + q * L1 * L2
    have hLtot_eq : (Ltot : ℝ) = (m : ℝ) * (L1 : ℝ) * (L2 : ℝ) := by
      have hnat : Ltot = m * L1 * L2 := by
        dsimp only [Ltot, q]; calc p * L2 * L1 + (m - p) * L1 * L2 = (p + (m - p)) * L1 * L2 := by ring
          _ = m * L1 * L2 := by rw [Nat.add_sub_of_le (le_of_lt hp_lt_m)]
      exact_mod_cast hnat
    let w : Fin K → ℝ := fun k => ((p : ℝ) / (m : ℝ)) * y1 k + ((q : ℝ) / (m : ℝ)) * y2 k
    refine ⟨w, ?_, ?_⟩
    · simp only [Set.mem_iUnion]
      refine ⟨Ltot, s3.coordEntropyVec, ⟨s3, hs3, rfl⟩, fun k => ?_⟩
      have hL1_ne : (L1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt s1.hL)
      have hL2_ne : (L2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt s2.hL)
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
      have hcoeff1 : ((p * L2 * L1 : ℕ) : ℝ) / (Ltot : ℝ) = (p : ℝ) / (m : ℝ) := by
        rw [hLtot_eq]; push_cast; field_simp [hL1_ne, hL2_ne, hm_ne]
      have hcoeff2 : ((q * L1 * L2 : ℕ) : ℝ) / (Ltot : ℝ) = (q : ℝ) / (m : ℝ) := by
        rw [hLtot_eq]; push_cast; field_simp [hL1_ne, hL2_ne, hm_ne]
      have h1 := hs3_le k
      rw [hcoeff1, hcoeff2] at h1
      have hle1 : ((p : ℝ) / (m : ℝ)) * sr1.coordEntropyVec k ≤ ((p : ℝ) / (m : ℝ)) * y1 k :=
        mul_le_mul_of_nonneg_left (le_trans (hsr1_le k) (hz1_le k)) (by positivity)
      have hle2 : ((q : ℝ) / (m : ℝ)) * sr2.coordEntropyVec k ≤ ((q : ℝ) / (m : ℝ)) * y2 k :=
        mul_le_mul_of_nonneg_left (le_trans (hsr2_le k) (hz2_le k)) (by positivity)
      linarith
    · rw [dist_pi_lt_iff (by linarith : 0 < ε / 4)] at hd1 hd2
      rw [dist_pi_lt_iff hε]
      intro k
      have hk1 := hd1 k; have hk2 := hd2 k
      rw [Real.dist_eq] at hk1 hk2 ⊢
      have hpq : (p : ℝ) / (m : ℝ) + (q : ℝ) / (m : ℝ) = 1 := by
        rw [← add_div, ← Nat.cast_add, show p + q = m from Nat.add_sub_of_le (le_of_lt hp_lt_m),
          div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos))]
      have hdiff_a : |a - (p : ℝ) / (m : ℝ)| ≤ 1 / (m : ℝ) := by
        have hfl1 : (p : ℝ) ≤ a * (m : ℝ) := Nat.floor_le (by positivity)
        have hfl2 : a * (m : ℝ) < (p : ℝ) + 1 := Nat.lt_floor_add_one _
        have hm_p : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
        rw [abs_le]
        constructor
        · linarith [(div_le_iff₀ hm_p).mpr hfl1, show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity]
        · have : a - (p : ℝ) / (m : ℝ) = (a * (m : ℝ) - (p : ℝ)) / (m : ℝ) := by field_simp [ne_of_gt hm_p]
          rw [this]; exact (div_le_div_iff_of_pos_right hm_p).mpr (by linarith)
      have hsplit : (a • R1 + b • R2) k - w k =
          a * (R1 k - y1 k) + b * (R2 k - y2 k) + (a - (p : ℝ) / (m : ℝ)) * (y1 k - y2 k) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w]
        have hb_eq : b = (q : ℝ) / (m : ℝ) - (a - (p : ℝ) / (m : ℝ)) := by linarith
        rw [hb_eq]; ring
      rw [hsplit]
      have htri1 := abs_add_le (a * (R1 k - y1 k) + b * (R2 k - y2 k)) ((a - (p : ℝ) / (m : ℝ)) * (y1 k - y2 k))
      have htri2 := abs_add_le (a * (R1 k - y1 k)) (b * (R2 k - y2 k))
      simp only [abs_mul, abs_of_pos ha_pos, abs_of_pos hb_pos] at htri1 htri2
      have hy_le : |y1 k - y2 k| ≤ Mbound := by
        have h1 : |y1 k - y2 k| ≤ ∑ j : Fin K, |y1 j - y2 j| :=
          Finset.single_le_sum (f := fun j => |y1 j - y2 j|) (fun j _ => abs_nonneg _) (Finset.mem_univ k)
        dsimp only [Mbound]; linarith
      have hm_gt : 4 * Mbound / ε < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
      have hterm3 : |a - (p : ℝ) / (m : ℝ)| * |y1 k - y2 k| < ε / 4 := by
        calc |a - (p : ℝ) / (m : ℝ)| * |y1 k - y2 k|
            ≤ (1 / (m : ℝ)) * Mbound := mul_le_mul hdiff_a hy_le (abs_nonneg _) (by positivity)
          _ < ε / 4 := by
              rw [one_div, inv_mul_eq_div, div_lt_iff₀ (Nat.cast_pos.mpr hm_pos)]
              linarith [(div_lt_iff₀ hε).mp hm_gt]
      nlinarith
  exact ⟨hR_up,hR_conv,@hstack⟩

/-- `P_bin ⊆ R_lin`. -/
lemma P_bin_sub_R_lin {M N K : ℕ} (inst : VLSAInstance Fq M N K) :
    inst.P_bin ⊆ inst.R_lin := by
  obtain ⟨hR_up,hR_conv,_⟩ := R_lin_structure inst
  rintro R ⟨y, hy, hy_le⟩
  have hsub : {v : Fin K → ℝ | ∃ I : Finset (Fin K), inst.rho I = N ∧ v = VLSAInstance.indicatorVec I} ⊆ inst.R_lin := by
    rintro v ⟨I, hI, rfl⟩; exact indicatorVec_mem_R_lin inst I hI
  exact hR_up y ((convexHull_min hsub hR_conv) hy) R hy_le

/-- **Theorem 1(a)(i) (Universal Vector-Linear Collapse for `M = 1`, Eq. (6)):**
For any reduced VLSA instance with scalar target `M = 1` and `N ≥ 1` over any finite field `Fq`,
`R_lin(F, G) = P_bin(F, G) = P_cut(F, G) ∩ {R ≥ 0 | ∑ k, R k ≥ N + 1}`. -/
theorem thm_collapse_a_i {N K : ℕ} (inst : VLSAInstance Fq 1 N K) (hN : 1 ≤ N) :
    inst.R_lin = inst.P_bin ∧
    inst.P_bin = inst.P_cut ∩ {R : Fin K → ℝ | (∀ k, 0 ≤ R k) ∧ ((N + 1 : ℕ) : ℝ) ≤ ∑ k, R k} := by
  classical
  let Q : Set (Fin K → ℝ) := inst.P_cut ∩ {R : Fin K → ℝ | (∀ k, 0 ≤ R k) ∧ ((N + 1 : ℕ) : ℝ) ≤ ∑ k, R k}
  have hF0_ne : ∀ k : Fin K, inst.F 0 k ≠ 0 := by
    intro k; obtain ⟨i, hi⟩ := inst.col_ne_zero k; fin_cases i; exact hi
  have h1 : inst.P_bin ⊆ inst.R_lin := P_bin_sub_R_lin inst
  have h2 : inst.R_lin ⊆ Q := by
    have hcont_sum : ∀ S : Finset (Fin K), Continuous (fun R : Fin K → ℝ => ∑ k ∈ S, R k) := by
      intro S; induction S using Finset.induction with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert a s ha ih =>
        have heq : (fun R : Fin K → ℝ => ∑ k ∈ insert a s, R k) = fun R => R a + ∑ k ∈ s, R k := by
          funext R; exact Finset.sum_insert ha
        rw [heq]; exact (continuous_apply a).add ih
    have hQ_closed : IsClosed Q := by
      refine IsClosed.inter ?_ ?_
      · have hpc : inst.P_cut =
            (⋂ k : Fin K, {R : Fin K → ℝ | 0 ≤ R k}) ∩
            (⋂ A : Finset (Fin K), {R : Fin K → ℝ | (N : ℝ) - (inst.rho Aᶜ : ℝ) ≤ ∑ k ∈ A, R k}) := by
          ext R; simp [VLSAInstance.P_cut]
        rw [hpc]
        exact IsClosed.inter (isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k))
          (isClosed_iInter fun A => isClosed_le continuous_const (hcont_sum A))
      · have hq2 : {R : Fin K → ℝ | (∀ k, 0 ≤ R k) ∧ ((N + 1 : ℕ) : ℝ) ≤ ∑ k, R k} =
            (⋂ k : Fin K, {R : Fin K → ℝ | 0 ≤ R k}) ∩
            {R : Fin K → ℝ | ((N + 1 : ℕ) : ℝ) ≤ ∑ k, R k} := by
          ext R; simp
        rw [hq2]
        exact IsClosed.inter (isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k))
          (isClosed_le continuous_const (hcont_sum Finset.univ))
    refine closure_minimal ?_ hQ_closed
    rintro R hR
    have hR_cut : R ∈ inst.P_cut :=
      (prop_foundations_b inst) ((R_lin_sub_R_ind inst) (subset_closure hR))
    refine ⟨hR_cut, hR_cut.1, ?_⟩
    simp only [Set.mem_iUnion] at hR
    obtain ⟨L, z, ⟨s, hs, rfl⟩, hz_le⟩ := hR
    let M_mat := sectionCoordMatrix s hs
    let r : Fin K → ℕ := fun k => (M_mat k).rank
    -- Factor each `M_mat k = B k * C k`
    have hfact : ∀ k : Fin K, ∃ (B : Matrix (Fin L) (Fin (r k)) Fq) (C : Matrix (Fin (r k)) (Fin N × Fin L) Fq),
        M_mat k = B * C := by
      intro k
      let S := LinearMap.range (Matrix.mulVecLin (M_mat k))
      let b : Module.Basis (Fin (r k)) Fq S := Module.finBasisOfFinrankEq Fq S rfl
      let B : Matrix (Fin L) (Fin (r k)) Fq := Matrix.of fun j t => (b t).1 j
      let C : Matrix (Fin (r k)) (Fin N × Fin L) Fq :=
        Matrix.of fun t p => (b.repr ⟨(M_mat k).mulVec (Pi.single p 1), ⟨Pi.single p 1, rfl⟩⟩) t
      refine ⟨B, C, ?_⟩
      ext j p
      simp only [Matrix.mul_apply, B, C, Matrix.of_apply]
      have hlin := b.sum_repr ⟨(M_mat k).mulVec (Pi.single p 1), ⟨Pi.single p 1, rfl⟩⟩
      have hj := congrFun (congrArg Subtype.val hlin) j
      have hsum_val : (∑ t : Fin (r k), (b.repr ⟨(M_mat k).mulVec (Pi.single p 1), ⟨Pi.single p 1, rfl⟩⟩) t • (b t)).1 j =
          ∑ t : Fin (r k), (b.repr ⟨(M_mat k).mulVec (Pi.single p 1), ⟨Pi.single p 1, rfl⟩⟩) t * (b t).1 j := by
        rw [Submodule.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun t _ => rfl
      rw [hsum_val] at hj
      have hj' : (∑ t : Fin (r k), (b t).1 j * (b.repr ⟨(M_mat k).mulVec (Pi.single p 1), ⟨Pi.single p 1, rfl⟩⟩) t) =
          (M_mat k).mulVec (Pi.single p 1) j := by
        have hcomm : (∑ t : Fin (r k), (b t).1 j * (b.repr ⟨(M_mat k).mulVec (Pi.single p 1), ⟨Pi.single p 1, rfl⟩⟩) t) =
            ∑ t : Fin (r k), (b.repr ⟨(M_mat k).mulVec (Pi.single p 1), ⟨Pi.single p 1, rfl⟩⟩) t * (b t).1 j :=
          Finset.sum_congr rfl fun t _ => mul_comm _ _
        rw [hcomm]; exact hj
      rw [hj']
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single p]; simp; intro q _ hq; simp [Pi.single_eq_of_ne hq]; intro h; exact absurd (Finset.mem_univ _) h
    choose B C hBC using hfact
    have he := prop_foundations_e_i inst s hs r B C hBC Finset.univ
    -- Show `M_F` has rank `L` (surjective onto `Fin 1 × Fin L → Fq`)
    let colIdx := Σ k : Fin K, Fin (r k)
    let M_F : Matrix (Fin 1 × Fin L) colIdx Fq :=
      Matrix.of (fun ij kc => inst.F ij.1 kc.1 * B kc.1 ij.2 kc.2)
    have hMF_surj : Function.Surjective (Matrix.mulVecLin M_F) := by
      intro y
      let i0 : Fin N := ⟨0, hN⟩
      let u : Matrix (Fin N) (Fin L) Fq := Matrix.of fun i j => if i = i0 then y (0, j) else 0
      let x : colIdx → Fq := fun kc =>
        (inst.G i0 kc.1 * (inst.F 0 kc.1)⁻¹) * ((C kc.1).mulVec (vecLinearEquiv N L u) kc.2)
      refine ⟨x, ?_⟩
      ext ⟨i, j⟩
      have hi0 : i = 0 := Subsingleton.elim _ _
      subst hi0
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M_F, Matrix.of_apply, x]
      rw [Fintype.sum_sigma]
      have hinner : ∀ k : Fin K, (∑ t : Fin (r k),
          inst.F 0 k * B k j t * (inst.G i0 k * (inst.F 0 k)⁻¹ * (C k).mulVec (vecLinearEquiv N L u) t)) =
          inst.G i0 k * (s.toFun u k j) := by
        intro k
        have hM_eq : (M_mat k).mulVec (vecLinearEquiv N L u) j = s.toFun u k j := by
          simp only [M_mat, sectionCoordMatrix, Matrix.mulVec, dotProduct]
          have hu_sum : u = ∑ p : Fin N × Fin L, (vecLinearEquiv N L u p) • (vecLinearEquiv N L).symm (Pi.single p 1) := by
            apply (vecLinearEquiv N L).injective
            rw [map_sum]; simp_rw [map_smul, LinearEquiv.apply_symm_apply]
            ext p; simp [Finset.sum_apply, Pi.single_apply]
          let fLin : Matrix (Fin N) (Fin L) Fq →ₗ[Fq] Matrix (Fin K) (Fin L) Fq :=
            { toFun := s.toFun, map_add' := hs.1, map_smul' := hs.2 }
          have hfu : s.toFun u = ∑ p : Fin N × Fin L, (vecLinearEquiv N L u p) • s.toFun ((vecLinearEquiv N L).symm (Pi.single p 1)) := by
            change fLin u = _; conv_lhs => rw [hu_sum]
            rw [map_sum]; refine Finset.sum_congr rfl fun p _ => map_smul fLin _ _
          have hkj := congrFun (congrFun hfu k) j
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hkj
          rw [hkj]; refine Finset.sum_congr rfl fun p _ => mul_comm _ _
        rw [← hM_eq, hBC k, ← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hne := hF0_ne k; field_simp [hne]
      trans (∑ k : Fin K, inst.G i0 k * s.toFun u k j)
      · exact Finset.sum_congr rfl fun k _ => hinner k
      · have hG0 := congrFun (congrFun (s.sec_G u) i0) j
        change ∑ k : Fin K, inst.G i0 k * s.toFun u k j = u i0 j at hG0
        rw [hG0]
        change (if i0 = i0 then y (0, j) else 0) = y (0, j)
        rw [if_pos rfl]
    have hMF_rk : M_F.rank = L := by
      rw [Matrix.rank, LinearMap.range_eq_top.mpr hMF_surj, finrank_top, Module.finrank_fintype_fun_eq_card,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, one_mul]
    rw [Finset.compl_univ] at he
    have hsub0 : inst.subRank ∅ = 0 := by
      unfold VLSAInstance.subRank VLSAInstance.subFG Matrix.rank
      exact Submodule.finrank_eq_zero.mpr ((Submodule.eq_bot_iff _).mpr fun v ⟨x, hx⟩ => by
        rw [← hx]; ext i; simp [Matrix.mulVec, dotProduct])
    rw [hsub0, zero_mul, add_zero] at he
    have hsum_r : (N + 1) * L ≤ ∑ k : Fin K, r k := by
      change N * L + M_F.rank ≤ ∑ k : Fin K, r k at he
      rw [hMF_rk] at he; linarith
    have hsum_z : ((N + 1 : ℕ) : ℝ) ≤ ∑ k : Fin K, s.coordEntropyVec k := by
      simp_rw [linear_section_coordEntropy_eq_rank s hs]
      rw [← Finset.sum_div, le_div_iff₀ (Nat.cast_pos.mpr s.hL)]
      have hcast : (((N + 1) * L : ℕ) : ℝ) ≤ ((∑ k : Fin K, r k : ℕ) : ℝ) := by exact_mod_cast hsum_r
      push_cast at hcast ⊢; exact hcast
    exact le_trans hsum_z (Finset.sum_le_sum fun k _ => hz_le k)
  -- Step 3: `Q ⊆ P_bin` via `geometric_hahn_banach_closed_point` + Edmonds greedy basis + summation by parts!
  have h3 : Q ⊆ inst.P_bin := by
    intro R hR
    by_contra hnot
    obtain ⟨hP_closed, hP_conv⟩ := P_bin_isClosed_and_convex inst
    obtain ⟨f, u, hf_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hP_conv hP_closed hnot
    let c : Fin K → ℝ := fun k => f (Pi.single k 1)
    have hf_eq : ∀ x : Fin K → ℝ, f x = ∑ k : Fin K, c k * x k := by
      intro x
      have hx : x = ∑ k : Fin K, x k • Pi.single k (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hrank_univ_eq : ∀ {Idx : Type} [Fintype Idx] (M : Matrix Idx (Fin K) Fq),
        (M.submatrix id (fun x : (Finset.univ : Finset (Fin K)) => x.1)).rank = M.rank := by
      intro Idx _ M
      unfold Matrix.rank
      refine congrArg (fun S : Submodule Fq (Idx → Fq) => Module.finrank Fq S) (le_antisymm ?_ ?_)
      · rintro y ⟨x, rfl⟩
        refine ⟨fun k => x ⟨k, Finset.mem_univ k⟩, ?_⟩
        ext i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
        let e : (Finset.univ : Finset (Fin K)) ≃ Fin K :=
          { toFun := fun a => a.1, invFun := fun a => ⟨a, Finset.mem_univ a⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
      · rintro y ⟨x, rfl⟩
        refine ⟨fun k => x k.1, ?_⟩
        ext i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
        let e : (Finset.univ : Finset (Fin K)) ≃ Fin K :=
          { toFun := fun a => a.1, invFun := fun a => ⟨a, Finset.mem_univ a⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        exact Fintype.sum_equiv e _ _ fun _ => rfl
    have hrho_univ : inst.rho Finset.univ = N := by
      unfold VLSAInstance.rho VLSAInstance.subF VLSAInstance.subFG
      rw [hrank_univ_eq inst.F, hrank_univ_eq (stackMatrix inst.F inst.G), inst.rank_F, inst.rank_FG]
      omega
    have huniv_in : VLSAInstance.indicatorVec (Finset.univ : Finset (Fin K)) ∈ inst.P_bin :=
      ⟨VLSAInstance.indicatorVec Finset.univ, subset_convexHull ℝ _ ⟨Finset.univ, hrho_univ, rfl⟩, fun _ => le_rfl⟩
    have hc_nonpos : ∀ k : Fin K, c k ≤ 0 := by
      intro k; by_contra hpos; push Not at hpos
      let t : ℝ := (u - f (VLSAInstance.indicatorVec Finset.univ)) / c k + 1
      have ht_nonneg : 0 ≤ t := by
        linarith [div_pos (sub_pos.mpr (hf_lt _ huniv_in)) hpos]
      have hmem : VLSAInstance.indicatorVec Finset.univ + t • Pi.single k (1 : ℝ) ∈ inst.P_bin := by
        obtain ⟨y, hy, hy_le⟩ := huniv_in
        refine ⟨y, hy, fun j => ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hjk : j = k
        · subst hjk; simp only [↓reduceIte, mul_one]; linarith [hy_le j]
        · simp only [if_neg hjk, mul_zero, add_zero]; exact hy_le j
      have hlt := hf_lt _ hmem
      rw [map_add, map_smul, smul_eq_mul] at hlt
      have hval : f (VLSAInstance.indicatorVec Finset.univ) + t * c k = u + c k := by
        have hne : f (Pi.single k 1) ≠ 0 := ne_of_gt hpos
        dsimp only [t, c]; field_simp [hne]; ring
      linarith
    let w : Fin K → ℝ := fun k => -c k
    have hw_nonneg : ∀ k : Fin K, 0 ≤ w k := fun k => neg_nonneg.mpr (hc_nonpos k)
    have hsep : ∀ y ∈ inst.P_bin, ∑ k : Fin K, w k * R k < ∑ k : Fin K, w k * y k := by
      intro y hy
      have hlt : f y < f R := lt_trans (hf_lt y hy) hu_lt
      rw [hf_eq y, hf_eq R] at hlt
      have h1 : ∑ k : Fin K, w k * R k = -(∑ k : Fin K, c k * R k) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => by dsimp only [w]; ring
      have h2 : ∑ k : Fin K, w k * y k = -(∑ k : Fin K, c k * y k) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => by dsimp only [w]; ring
      linarith
    let π : Equiv.Perm (Fin K) := Tuple.sort w
    have hπ_mono : Monotone (w ∘ π) := Tuple.monotone_sort w
    let A : ℕ → Finset (Fin K) := fun j => Finset.univ.filter fun k => (π.symm k).1 < j
    let I : Finset (Fin K) := Finset.univ.filter fun k =>
      inst.subRank (A (π.symm k).1) < inst.subRank (A ((π.symm k).1 + 1))
    let col : Fin K → (Fin 1 ⊕ Fin N → Fq) := fun k i => stackMatrix inst.F inst.G i k
    have hsubRank_eq_span : ∀ S : Finset (Fin K),
        inst.subRank S = Module.finrank Fq (Submodule.span Fq (col '' (S : Set (Fin K)))) := by
      intro S; unfold VLSAInstance.subRank VLSAInstance.subFG
      have hrange : LinearMap.range (Matrix.mulVecLin ((stackMatrix inst.F inst.G).submatrix id (Subtype.val : S → Fin K))) =
          Submodule.span Fq (col '' (S : Set (Fin K))) := by
        apply le_antisymm
        · rintro y ⟨x, rfl⟩
          have hsum : ((stackMatrix inst.F inst.G).submatrix id Subtype.val).mulVec x =
              ∑ k : S, x k • col k.1 := by
            ext i; simp [Matrix.mulVec, dotProduct, col, Finset.sum_apply, mul_comm]
          rw [Matrix.mulVecLin_apply, hsum]
          exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k.1, k.2, rfl⟩)
        · rw [Submodule.span_le]; rintro _ ⟨k, hk, rfl⟩
          refine ⟨Pi.single ⟨k, hk⟩ 1, ?_⟩
          ext i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, col]
          rw [Finset.sum_eq_single ⟨k, hk⟩]; simp; intro b _ hb; simp [Pi.single_eq_of_ne hb]
          intro h; exact absurd (Finset.mem_univ _) h
      exact congrArg (fun V : Submodule Fq (Fin 1 ⊕ Fin N → Fq) => Module.finrank Fq V) hrange
    have hstep_span : ∀ (j : ℕ) (hj : j < K),
        let k := π ⟨j, hj⟩
        A (j + 1) = insert k (A j) ∧ k ∉ A j := by
      intro j hj k; constructor
      · ext x; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, k]
        constructor
        · intro hx; rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | heq
          · right; exact hlt
          · left; exact (Equiv.symm_apply_eq π).mp (Fin.ext heq)
        · rintro (rfl | hlt); simp [Equiv.symm_apply_apply]; exact Nat.lt_succ_of_lt hlt
      · simp [A, k, Equiv.symm_apply_apply]
    have hgreedy : ∀ j : ℕ, j ≤ K →
        (I ∩ A j).card = inst.subRank (A j) ∧
        Submodule.span Fq (col '' ((I ∩ A j : Finset (Fin K)) : Set (Fin K))) =
        Submodule.span Fq (col '' ((A j : Finset (Fin K)) : Set (Fin K))) := by
      intro j; induction j with
      | zero =>
        intro _; have hA0 : A 0 = ∅ := by ext x; simp [A]
        rw [hA0, Finset.inter_empty, Finset.card_empty, hsubRank_eq_span,
          Finset.coe_empty, Set.image_empty, Submodule.span_empty, finrank_bot]
        exact ⟨rfl, rfl⟩
      | succ j ih =>
        intro hj; have hj_lt : j < K := hj
        obtain ⟨hcard_j, hspan_j⟩ := ih (Nat.le_of_succ_le hj)
        obtain ⟨hins, hnot⟩ := hstep_span j hj_lt
        set k := π ⟨j, hj_lt⟩
        have hspan_succ : Submodule.span Fq (col '' ((A (j + 1) : Finset (Fin K)) : Set (Fin K))) =
            Submodule.span Fq (col '' ((A j : Finset (Fin K)) : Set (Fin K))) ⊔ (Fq ∙ col k) := by
          rw [hins, Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
        by_cases hmem : col k ∈ Submodule.span Fq (col '' ((A j : Finset (Fin K)) : Set (Fin K)))
        · have hspan_eq : Submodule.span Fq (col '' ((A (j + 1) : Finset (Fin K)) : Set (Fin K))) =
              Submodule.span Fq (col '' ((A j : Finset (Fin K)) : Set (Fin K))) := by
            rw [hspan_succ, sup_eq_left, Submodule.span_singleton_le_iff_mem]; exact hmem
          have hrk_eq : inst.subRank (A (j + 1)) = inst.subRank (A j) := by
            rw [hsubRank_eq_span, hsubRank_eq_span, hspan_eq]
          have hk_notin : k ∉ I := by
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, k, Equiv.symm_apply_apply]; omega
          have h1 : (I ∩ A (j + 1)).card = inst.subRank (A (j + 1)) := by
            rw [hins, Finset.inter_insert_of_notMem hk_notin, ← hins, hrk_eq, hcard_j]
          refine ⟨h1, ?_⟩
          rw [hins, Finset.inter_insert_of_notMem hk_notin, hspan_j, ← hins, hspan_eq]
        · have hdim_add : Module.finrank Fq (Submodule.span Fq (col '' ((A (j + 1) : Finset (Fin K)) : Set (Fin K)))) =
              Module.finrank Fq (Submodule.span Fq (col '' ((A j : Finset (Fin K)) : Set (Fin K)))) + 1 := by
            rw [hspan_succ]
            have hdisj : Submodule.span Fq (col '' ((A j : Finset (Fin K)) : Set (Fin K))) ⊓ (Fq ∙ col k) = ⊥ := by
              rw [Submodule.eq_bot_iff]; rintro v ⟨hv1, hv2⟩
              obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv2
              by_cases ha : a = 0
              · simp [ha]
              · exfalso; apply hmem; simpa [inv_smul_smul₀ ha] using Submodule.smul_mem _ a⁻¹ hv1
            have h1 := Submodule.finrank_sup_add_finrank_inf_eq
              (Submodule.span Fq (col '' ((A j : Finset (Fin K)) : Set (Fin K)))) (Fq ∙ col k)
            rw [hdisj, finrank_bot, add_zero] at h1
            have hcol_ne : col k ≠ 0 := by intro h0; apply hmem; rw [h0]; exact Submodule.zero_mem _
            rw [finrank_span_singleton hcol_ne] at h1; exact h1
          have hrk_succ : inst.subRank (A (j + 1)) = inst.subRank (A j) + 1 := by
            rw [hsubRank_eq_span, hsubRank_eq_span, hdim_add]
          have hk_in : k ∈ I := by
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, k, Equiv.symm_apply_apply]; omega
          have hk_not_inter : k ∉ I ∩ A j := fun h => hnot (Finset.mem_inter.mp h).2
          have h1 : (I ∩ A (j + 1)).card = inst.subRank (A (j + 1)) := by
            rw [hins, Finset.inter_insert_of_mem hk_in, Finset.card_insert_of_notMem hk_not_inter, ← hins, hrk_succ, hcard_j]
          refine ⟨h1, ?_⟩
          rw [hins, Finset.inter_insert_of_mem hk_in, Finset.coe_insert, Set.image_insert_eq,
            Submodule.span_insert, sup_comm, hspan_j, ← hspan_succ, hins]
    have hAK : A K = Finset.univ := by ext x; simp [A, (π.symm x).2]
    obtain ⟨hI_card, hI_span⟩ := hgreedy K le_rfl
    rw [hAK, Finset.inter_univ] at hI_card hI_span
    have hsubRank_univ : inst.subRank Finset.univ = N + 1 := by
      unfold VLSAInstance.subRank VLSAInstance.subFG
      rw [hrank_univ_eq (stackMatrix inst.F inst.G), inst.rank_FG]; omega
    have hI_card_eq : I.card = N + 1 := by rw [hI_card, hsubRank_univ]
    have hI_subRank : inst.subRank I = N + 1 := by
      rw [hsubRank_eq_span, hI_span, ← hsubRank_eq_span, hsubRank_univ]
    have hF_nonempty_rk : ∀ S : Finset (Fin K), S.Nonempty → (inst.subF S).rank = 1 := by
      intro S ⟨k0, hk0⟩
      apply le_antisymm
      · have h := Submodule.finrank_le (LinearMap.range (Matrix.mulVecLin (inst.subF S)))
        rwa [Module.finrank_fin_fun] at h
      · have hcol_ne : (inst.subF S).mulVec (Pi.single ⟨k0, hk0⟩ 1) ≠ 0 := by
          intro h0; have := congrFun h0 0
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
          rw [Finset.sum_eq_single ⟨k0, hk0⟩] at this
          · simp [VLSAInstance.subF, hF0_ne k0] at this
          · intro b _ hb; simp [Pi.single_eq_of_ne hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hpos : 0 < (inst.subF S).rank := by
          rw [Matrix.rank]
          by_contra h0
          have hbot : LinearMap.range (Matrix.mulVecLin (inst.subF S)) = ⊥ :=
            Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
          have hmem : (inst.subF S).mulVec (Pi.single ⟨k0, hk0⟩ 1) ∈ (⊥ : Submodule Fq (Fin 1 → Fq)) :=
            hbot ▸ ⟨Pi.single ⟨k0, hk0⟩ 1, rfl⟩
          exact hcol_ne hmem
        omega
    have hI_rho : inst.rho I = N := by
      unfold VLSAInstance.rho
      have h1 : (inst.subFG I).rank = N + 1 := hI_subRank
      rw [h1, hF_nonempty_rk I (Finset.card_pos.mp (by omega))]; omega
    have hI_in_P : VLSAInstance.indicatorVec I ∈ inst.P_bin :=
      ⟨VLSAInstance.indicatorVec I, subset_convexHull ℝ _ ⟨I, hI_rho, rfl⟩, fun _ => le_rfl⟩
    have hK_pos : 0 < K := by
      have : N + 1 ≤ K := by rw [← hI_card_eq]; exact le_trans (Finset.card_le_univ I) (by simp)
      omega
    have htail_nonneg : ∀ j : ℕ, j ≤ K → 0 ≤ ∑ k ∈ (A j)ᶜ, (R k - VLSAInstance.indicatorVec I k) := by
      intro j hj; rw [Finset.sum_sub_distrib]
      have hind : ∑ k ∈ (A j)ᶜ, VLSAInstance.indicatorVec I k = ((N + 1 : ℕ) : ℝ) - (inst.subRank (A j) : ℝ) := by
        have h1 : ∑ k ∈ (A j)ᶜ, VLSAInstance.indicatorVec I k = ((I ∩ (A j)ᶜ).card : ℝ) := by
          simp only [VLSAInstance.indicatorVec]; rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]
        have h2 : (I ∩ (A j)ᶜ).card + (I ∩ A j).card = I.card := by
          have hdisj : Disjoint (I ∩ (A j)ᶜ) (I ∩ A j) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            exact (Finset.mem_compl.mp (Finset.mem_inter.mp hx1).2) (Finset.mem_inter.mp hx2).2
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
        have h3 := (hgreedy j hj).1
        have h4 : (I ∩ (A j)ᶜ).card = N + 1 - inst.subRank (A j) := by omega
        have hle_rk : inst.subRank (A j) ≤ N + 1 := by
          rw [← hI_card_eq, ← h3]; exact Finset.card_le_card Finset.inter_subset_left
        rw [h1, h4, Nat.cast_sub hle_rk]
      rw [hind]
      by_cases hAj_emp : A j = ∅
      · rw [hAj_emp, Finset.compl_empty]
        have hsub0 : inst.subRank ∅ = 0 := by
          unfold VLSAInstance.subRank VLSAInstance.subFG Matrix.rank
          exact Submodule.finrank_eq_zero.mpr ((Submodule.eq_bot_iff _).mpr fun v ⟨x, hx⟩ => by
            rw [← hx]; ext i; simp [Matrix.mulVec, dotProduct])
        rw [hsub0, Nat.cast_zero, sub_zero]; linarith [hR.2.2]
      · have hF_Aj := hF_nonempty_rk (A j) (Finset.nonempty_iff_ne_empty.mpr hAj_emp)
        have hle : (inst.subF (A j)).rank ≤ inst.subRank (A j) := by
          unfold VLSAInstance.subRank VLSAInstance.subFG
          let proj : (Fin 1 ⊕ Fin N → Fq) →ₗ[Fq] (Fin 1 → Fq) :=
            { toFun := fun v i => v (Sum.inl i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
          have hcomp : Matrix.mulVecLin (inst.subF (A j)) =
              proj.comp (Matrix.mulVecLin ((stackMatrix inst.F inst.G).submatrix id Subtype.val)) := by
            ext x i; rfl
          rw [Matrix.rank, Matrix.rank, hcomp, LinearMap.range_comp]
          exact Submodule.finrank_map_le proj _
        have hrk_rho : inst.subRank (A j) = 1 + inst.rho (A j) := by
          unfold VLSAInstance.rho VLSAInstance.subRank at hle ⊢; omega
        have hcut := hR.1.2 (A j)ᶜ; rw [compl_compl] at hcut
        have hcast : ((N + 1 : ℕ) : ℝ) - (inst.subRank (A j) : ℝ) = (N : ℝ) - (inst.rho (A j) : ℝ) := by
          rw [hrk_rho]; push_cast; ring
        linarith
    let d : Fin K → ℝ := fun k => R k - VLSAInstance.indicatorVec I k
    let T : ℕ → ℝ := fun j => ∑ k ∈ (A j)ᶜ, d k
    have hT_step : ∀ (j : ℕ) (hj : j < K), T j - T (j + 1) = d (π ⟨j, hj⟩) := by
      intro j hj; obtain ⟨hins, hnot⟩ := hstep_span j hj
      have hcompl : (A j)ᶜ = insert (π ⟨j, hj⟩) (A (j + 1))ᶜ := by
        rw [hins]; ext x; simp only [Finset.mem_compl, Finset.mem_insert]
        constructor
        · intro hx; by_cases h : x = π ⟨j, hj⟩
          · left; exact h
          · right; push Not; exact ⟨h, hx⟩
        · rintro (rfl | hx)
          · exact hnot
          · push Not at hx; exact hx.2
      have hnot_in : π ⟨j, hj⟩ ∉ (A (j + 1))ᶜ := by
        rw [hins, Finset.mem_compl]; exact not_not.mpr (Finset.mem_insert_self _ _)
      dsimp only [T]; rw [hcompl, Finset.sum_insert hnot_in]; ring
    have hTK : T K = 0 := by dsimp only [T]; rw [hAK, Finset.compl_univ, Finset.sum_empty]
    have habp : ∑ k : Fin K, w k * d k =
        w (π ⟨0, hK_pos⟩) * T 0 +
        ∑ j : Fin (K - 1), (w (π ⟨j.1 + 1, by omega⟩) - w (π ⟨j.1, by omega⟩)) * T (j.1 + 1) := by
      rw [← Equiv.sum_comp π]
      have hsum_fin : ∀ (m : ℕ) (hm : m ≤ K) (hm_pos : 0 < m),
          ∑ i : Fin m, w (π ⟨i.1, by omega⟩) * d (π ⟨i.1, by omega⟩) =
          w (π ⟨0, by omega⟩) * T 0 - w (π ⟨m - 1, by omega⟩) * T m +
          ∑ j : Fin (m - 1), (w (π ⟨j.1 + 1, by omega⟩) - w (π ⟨j.1, by omega⟩)) * T (j.1 + 1) := by
        intro m; induction m with
        | zero => intro _ hm0; omega
        | succ m ih =>
          intro hm _
          by_cases hm0 : m = 0
          · subst hm0
            have h0 := hT_step 0 (by omega)
            rw [Fin.sum_univ_one]
            have hzero : (∑ j : Fin (0 + 1 - 1), (w (π ⟨j.1 + 1, by omega⟩) - w (π ⟨j.1, by omega⟩)) * T (j.1 + 1)) = 0 :=
              Finset.sum_eq_zero fun j _ => Fin.elim0 j
            rw [hzero, add_zero]
            change w (π ⟨0, hK_pos⟩) * d (π ⟨0, hK_pos⟩) = w (π ⟨0, hK_pos⟩) * T 0 - w (π ⟨0, hK_pos⟩) * T 1
            rw [← h0]; ring
          · have hm_pos' : 0 < m := Nat.pos_of_ne_zero hm0
            rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
            rw [ih (Nat.le_of_succ_le hm) hm_pos']
            have hsum_rhs : ∑ j : Fin (m + 1 - 1), (w (π ⟨j.1 + 1, by omega⟩) - w (π ⟨j.1, by omega⟩)) * T (j.1 + 1) =
                (∑ j : Fin (m - 1), (w (π ⟨j.1 + 1, by omega⟩) - w (π ⟨j.1, by omega⟩)) * T (j.1 + 1)) +
                (w (π ⟨m, by omega⟩) - w (π ⟨m - 1, by omega⟩)) * T m := by
              have hm_eq : m + 1 - 1 = (m - 1) + 1 := by omega
              rw [← Equiv.sum_comp (finCongr hm_eq.symm)]
              rw [Fin.sum_univ_castSucc]
              congr 1
              simp [finCongr, Nat.sub_add_cancel hm_pos']
            rw [hsum_rhs, ← hT_step m (by omega)]
            have hm1 : (⟨m + 1 - 1, by omega⟩ : Fin K) = ⟨m, by omega⟩ := Fin.ext (by simp)
            rw [hm1]; ring
      have hK := hsum_fin K le_rfl hK_pos
      rw [hTK, mul_zero, sub_zero] at hK; exact hK
    have hnonneg : 0 ≤ ∑ k : Fin K, w k * d k := by
      rw [habp]
      refine add_nonneg (mul_nonneg (hw_nonneg _) (htail_nonneg 0 (Nat.zero_le K)))
        (Finset.sum_nonneg fun j _ => mul_nonneg ?_ (htail_nonneg (j.1 + 1) (by omega)))
      have hmono := hπ_mono (show (⟨j.1, by omega⟩ : Fin K) ≤ ⟨j.1 + 1, by omega⟩ from Nat.le_succ j.1)
      simp only [Function.comp_apply] at hmono; linarith
    have hlt := hsep (VLSAInstance.indicatorVec I) hI_in_P
    have hdiff : ∑ k : Fin K, w k * d k =
        (∑ k : Fin K, w k * R k) - (∑ k : Fin K, w k * VLSAInstance.indicatorVec I k) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by dsimp only [d]; ring
    linarith
  exact ⟨Set.Subset.antisymm (Set.Subset.trans h2 h3) h1, Set.Subset.antisymm (Set.Subset.trans h1 h2) h3⟩

end PbinAndM1

/-! ### 4. Theorem 1(a)(ii) & Theorem 1(b)(i)–(iii) (`d ≤ 1` and `M = 1` Unrestricted Collapse) -/

section CodimLeOneAndUnrestricted

open scoped Classical
variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq]

/-- Helper: continuity of `R ↦ ∑ k ∈ S, R k`. -/
lemma continuous_finset_sum_apply {K : ℕ} (S : Finset (Fin K)) :
    Continuous (fun R : Fin K → ℝ => ∑ k ∈ S, R k) := by
  induction S using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a s ha ih =>
    have heq : (fun R : Fin K → ℝ => ∑ k ∈ insert a s, R k) = fun R => R a + ∑ k ∈ s, R k := by
      funext R; exact Finset.sum_insert ha
    rw [heq]; exact (continuous_apply a).add ih

/-- Helper: `inst.rho I = N` whenever there is a matrix `H : Matrix (Fin K) (Fin N) Fq` with
`F * H = 0`, `G * H = 1`, and rows of `H` vanishing outside `I`. -/
lemma rho_eq_N_of_supported_right_inv {M N K : ℕ} (inst : VLSAInstance Fq M N K)
    (I : Finset (Fin K)) (H : Matrix (Fin K) (Fin N) Fq)
    (hFH : inst.F * H = 0) (hGH : inst.G * H = 1)
    (hsupp : ∀ k : Fin K, k ∉ I → ∀ i : Fin N, H k i = 0) :
    inst.rho I = N := by
  classical
  rw [rho_eq_finrank_range_G_kerF inst I]
  let φF : (I → Fq) →ₗ[Fq] (Fin M → Fq) := Matrix.mulVecLin (inst.subF I)
  let φG : (I → Fq) →ₗ[Fq] (Fin N → Fq) := Matrix.mulVecLin (inst.G.submatrix id Subtype.val)
  have hsurj : Function.Surjective (φG.domRestrict (LinearMap.ker φF)) := by
    intro y
    let x : I → Fq := fun k => (H.mulVec y) k.1
    have hH_zero : ∀ k, k ∉ I → H.mulVec y k = 0 := by
      intro k hk; simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun j _ => by rw [hsupp k hk j, zero_mul]
    have hxF : φF x = 0 := by
      ext i
      have h1 := congrFun (by rw [Matrix.mulVec_mulVec, hFH, Matrix.zero_mulVec] :
        inst.F.mulVec (H.mulVec y) = 0) i
      simp only [φF, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h1 ⊢
      trans (∑ k : Fin K, inst.F i k * H.mulVec y k)
      · rw [← Finset.sum_subset (Finset.subset_univ I) (fun k _ hk => by rw [hH_zero k hk, mul_zero]),
          ← Finset.sum_coe_sort I]; rfl
      · exact h1
    refine ⟨⟨x, hxF⟩, ?_⟩
    ext i
    have h1 := congrFun (by rw [Matrix.mulVec_mulVec, hGH, Matrix.one_mulVec] :
      inst.G.mulVec (H.mulVec y) = y) i
    simp only [φG, LinearMap.domRestrict_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at h1 ⊢
    trans (∑ k : Fin K, inst.G i k * H.mulVec y k)
    · rw [← Finset.sum_subset (Finset.subset_univ I) (fun k _ hk => by rw [hH_zero k hk, mul_zero]),
        ← Finset.sum_coe_sort I]; rfl
    · exact h1
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]

/-- **Theorem 1(a)(ii) & 1(b)(i) (`d = 0` Full-Privacy Collapse):**
When `B : AdaptedBasis inst 0` (i.e. `d = 0`, `M + N = K`),
`R_ind = R_lin = P_bin = {R ≥ 0 | ∀ k ∈ S_0, R k ≥ 1}`, where `S_0 = {k | H1 k ≠ 0}`. -/
theorem thm_collapse_d0 {M N K : ℕ} (inst : VLSAInstance Fq M N K)
    (B : AdaptedBasis inst 0) :
    let S0 : Finset (Fin K) := Finset.univ.filter fun k => ∃ i : Fin N, B.H1 k i ≠ 0
    inst.R_ind = inst.R_lin ∧
    inst.R_lin = inst.P_bin ∧
    inst.P_bin = {R : Fin K → ℝ | (∀ k, 0 ≤ R k) ∧ ∀ k ∈ S0, 1 ≤ R k} := by
  classical
  intro S0
  let RHS : Set (Fin K → ℝ) := {R : Fin K → ℝ | (∀ k, 0 ≤ R k) ∧ ∀ k ∈ S0, 1 ≤ R k}
  have hPR : inst.P_bin ⊆ inst.R_lin := P_bin_sub_R_lin inst
  have hRI : inst.R_lin ⊆ inst.R_ind := R_lin_sub_R_ind inst
  have hIR : inst.R_ind ⊆ RHS := by
    rw [prop_foundations_a_ind inst]
    have hRHS_closed : IsClosed RHS := by
      have heq : RHS = (⋂ k : Fin K, {R : Fin K → ℝ | 0 ≤ R k}) ∩
          (⋂ k ∈ S0, {R : Fin K → ℝ | 1 ≤ R k}) := by ext R; simp [RHS]
      rw [heq]
      exact IsClosed.inter (isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k))
        (isClosed_biInter fun k _ => isClosed_le continuous_const (continuous_apply k))
    rintro R ⟨R', hR', hR'_le⟩
    have hR'_in : R' ∈ RHS := by
      refine closure_minimal ?_ hRHS_closed hR'
      rintro _ ⟨L, s, rfl⟩
      have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
      have hlog_pos : 0 < log2 (Fintype.card Fq : ℝ) := by
        unfold log2; exact div_pos (Real.log_pos (by exact_mod_cast hq2)) (Real.log_pos (by norm_num))
      refine ⟨fun k => by unfold DetSection.coordEntropyVec Hq H2; exact div_nonneg (div_nonneg (shannonEntropy_nonneg _) (le_of_lt hlog_pos)) (Nat.cast_nonneg L),
        fun k hk => ?_⟩
      -- Every column of `s.toFun u` is in `ker F` with `G`-image `u`, so by `B.spans_kerF` with `d = 0`, `s.toFun u = B.H1 * u`!
      have hs_eq : ∀ u : Matrix (Fin N) (Fin L) Fq, s.toFun u = B.H1 * u := by
        intro u; ext r j
        have hF0 : inst.F.mulVec (fun k => s.toFun u k j) = 0 := by
          ext i; have := congrFun (congrFun (s.ker_F u) i) j
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
        obtain ⟨u', w, hw⟩ := B.spans_kerF (fun k => s.toFun u k j) hF0
        have hw0 : B.H2.mulVec w = 0 := by
          ext k; simp [Matrix.mulVec, dotProduct]
        rw [hw0, add_zero] at hw
        have hu' : u' = fun i => u i j := by
          have hG := congrArg inst.G.mulVec hw
          rw [Matrix.mulVec_mulVec, B.GH1, Matrix.one_mulVec] at hG
          ext i; have h1 := congrFun hG i
          have h2 := congrFun (congrFun (s.sec_G u) i) j
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h1.symm.trans h2
        rw [hu'] at hw
        have := congrFun hw r
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
      obtain ⟨i0, hi0⟩ : ∃ i0 : Fin N, B.H1 k i0 ≠ 0 := (Finset.mem_filter.mp hk).2
      let φ : Matrix (Fin N) (Fin L) Fq →ₗ[Fq] (Fin L → Fq) :=
        { toFun := fun u => (B.H1 * u) k
          map_add' := fun u1 u2 => by ext j; simp [Matrix.mul_add]
          map_smul' := fun c u => by ext j; simp [Matrix.mul_smul] }
      have hsurj : Function.Surjective φ := by
        intro y
        refine ⟨Matrix.of fun i j => if i = i0 then (B.H1 k i0)⁻¹ * y j else 0, ?_⟩
        ext j; simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Matrix.of_apply]
        rw [Finset.sum_eq_single i0]
        · simp only [↓reduceIte]; rw [← mul_assoc, mul_inv_cancel₀ hi0, one_mul]
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hHq : Hq (Fintype.card Fq) (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)) (fun u => s.toFun u k) =
          (L : ℝ) := by
        have hfeq : (fun u => s.toFun u k) = fun u => φ u := funext fun u => by rw [hs_eq u]; rfl
        rw [hfeq, Hq_linearMap_uniform (Fq := Fq) φ, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
      unfold DetSection.coordEntropyVec
      rw [hHq, div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt s.hL))]
    exact ⟨fun k => le_trans (hR'_in.1 k) (hR'_le k), fun k hk => le_trans (hR'_in.2 k hk) (hR'_le k)⟩
  have hRP : RHS ⊆ inst.P_bin := by
    have hrho_S0 : inst.rho S0 = N :=
      rho_eq_N_of_supported_right_inv inst S0 B.H1 B.FH1 B.GH1 (fun k hk i => by
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hk
        exact hk i)
    intro R hR
    refine ⟨VLSAInstance.indicatorVec S0, subset_convexHull ℝ _ ⟨S0, hrho_S0, rfl⟩, fun k => ?_⟩
    simp only [VLSAInstance.indicatorVec]; split_ifs with hk
    · exact hR.2 k hk
    · exact hR.1 k
  exact ⟨Set.Subset.antisymm (Set.Subset.trans hIR (Set.Subset.trans hRP hPR)) hRI,
    Set.Subset.antisymm (Set.Subset.trans hRI (Set.Subset.trans hIR hRP)) hPR,
    Set.Subset.antisymm (Set.Subset.trans hPR (Set.Subset.trans hRI hIR)) hRP⟩

/-- **Theorem 1(a)(ii) (`d = 1` Universal Vector-Linear Collapse, Eq. (7)):**
For any adapted basis `B : AdaptedBasis inst 1` (`d = 1`),
`R_lin = P_bin = {R ≥ 0 | (∀ k ∈ S0, 1 ≤ R k) ∧ ∑ c, max_{k ∈ Gc c} (1 - R k)_+ ≤ 1}`. -/
theorem thm_collapse_a_ii_d1 {M N K : ℕ} (inst : VLSAInstance Fq M N K)
    (B : AdaptedBasis inst 1) :
    let S0 : Finset (Fin K) := Finset.univ.filter fun k => B.H2 k 0 = 0 ∧ ∃ i : Fin N, B.H1 k i ≠ 0
    let Gc : (Fin N → Fq) → Finset (Fin K) := fun c =>
      Finset.univ.filter fun k => B.H2 k 0 ≠ 0 ∧ (-(B.H2 k 0)⁻¹) • B.H1 k = c
    inst.R_lin = inst.P_bin ∧
    inst.P_bin = {R : Fin K → ℝ | (∀ k, 0 ≤ R k) ∧ (∀ k ∈ S0, 1 ≤ R k) ∧
      ∑ c : Fin N → Fq, (Gc c).fold max (0 : ℝ) (fun k => max 0 (1 - R k)) ≤ 1} := by
  classical
  intro S0 Gc
  let weight : (Fin K → ℝ) → (Fin N → Fq) → ℝ := fun R c =>
    (Gc c).fold max (0 : ℝ) (fun k => max 0 (1 - R k))
  let RHS : Set (Fin K → ℝ) := {R : Fin K → ℝ | (∀ k, 0 ≤ R k) ∧ (∀ k ∈ S0, 1 ≤ R k) ∧
    ∑ c : Fin N → Fq, weight R c ≤ 1}
  have hfold_nonneg : ∀ (S : Finset (Fin K)) (f : Fin K → ℝ), 0 ≤ S.fold max (0 : ℝ) f := by
    intro S f; induction S using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih
  have hfold_ge : ∀ (S : Finset (Fin K)) (f : Fin K → ℝ) (k : Fin K), k ∈ S → f k ≤ S.fold max (0 : ℝ) f := by
    intro S f k hk; induction S using Finset.induction with
    | empty => exact absurd hk (Finset.notMem_empty _)
    | insert a s ha ih =>
      rw [Finset.fold_insert ha]; rcases Finset.mem_insert.mp hk with rfl | hks
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih hks)
  have hfold_le : ∀ (S : Finset (Fin K)) (f : Fin K → ℝ) (b : ℝ),
      0 ≤ b → (∀ k ∈ S, f k ≤ b) → S.fold max (0 : ℝ) f ≤ b := by
    intro S f b hb hle; induction S using Finset.induction with
    | empty => simpa using hb
    | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact max_le (hle a (Finset.mem_insert_self a s)) (ih fun k hk => hle k (Finset.mem_insert_of_mem hk))
  have hfold_cont : ∀ (S : Finset (Fin K)),
      Continuous (fun R : Fin K → ℝ => S.fold max (0 : ℝ) (fun k => max 0 (1 - R k))) := by
    intro S; induction S using Finset.induction with
    | empty => simp only [Finset.fold_empty]; exact continuous_const
    | insert a s ha ih =>
      have heq : (fun R : Fin K → ℝ => (insert a s).fold max (0 : ℝ) (fun k => max 0 (1 - R k))) =
          fun R => max (max 0 (1 - R a)) (s.fold max (0 : ℝ) (fun k => max 0 (1 - R k))) := by
        funext R; exact Finset.fold_insert ha
      rw [heq]; exact (continuous_const.max (continuous_const.sub (continuous_apply a))).max ih
  have hsum_weight_cont : Continuous (fun R : Fin K → ℝ => ∑ c : Fin N → Fq, weight R c) := by
    have : ∀ T : Finset (Fin N → Fq), Continuous (fun R : Fin K → ℝ => ∑ c ∈ T, weight R c) := by
      intro T; induction T using Finset.induction with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert a s ha ih =>
        have heq : (fun R : Fin K → ℝ => ∑ c ∈ insert a s, weight R c) = fun R => weight R a + ∑ c ∈ s, weight R c := by
          funext R; exact Finset.sum_insert ha
        rw [heq]; exact (hfold_cont (Gc a)).add ih
    exact this Finset.univ
  have h1 : inst.P_bin ⊆ inst.R_lin := P_bin_sub_R_lin inst
  have h2 : inst.R_lin ⊆ RHS := by
    rw [prop_foundations_d_pencil inst B]
    have hRHS_closed : IsClosed RHS := by
      have heq : RHS = (⋂ k : Fin K, {R : Fin K → ℝ | 0 ≤ R k}) ∩
          ((⋂ k ∈ S0, {R : Fin K → ℝ | 1 ≤ R k}) ∩
            {R : Fin K → ℝ | ∑ c : Fin N → Fq, weight R c ≤ 1}) := by ext R; simp [RHS]
      rw [heq]
      exact IsClosed.inter (isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k))
        (IsClosed.inter (isClosed_biInter fun k _ => isClosed_le continuous_const (continuous_apply k))
          (isClosed_le hsum_weight_cont continuous_const))
    refine closure_minimal ?_ hRHS_closed
    rintro R ⟨h, ⟨L, hL, A, hh⟩, hle⟩
    let A_blk : Fin N → Matrix (Fin L) (Fin L) Fq := fun i => Matrix.of fun r c => A 0 r (i, c)
    let V : (Fin N → Fq) → Submodule Fq (Fin L → Fq) := fun c =>
      { carrier := {y | ∀ i : Fin N, (A_blk i)ᵀ.mulVec y = c i • y}
        add_mem' := fun ha hb i => by rw [Matrix.mulVec_add, ha i, hb i, smul_add]
        zero_mem' := fun i => by simp
        smul_mem' := fun a y hy i => by rw [Matrix.mulVec_smul, hy i, smul_comm] }
    have hsum_V : ∑ c : Fin N → Fq, Module.finrank Fq (V c) ≤ L := by
      let eC : (Fin N → Fq) ≃ Fin (Fintype.card (Fin N → Fq)) := Fintype.equivFin (Fin N → Fq)
      have h := simultaneous_left_eigenspaces_sum_finrank_le A_blk eC.symm eC.symm.injective
      rw [← Equiv.sum_comp eC.symm]; exact h
    refine ⟨fun k => le_trans (by rw [hh k]; positivity) (hle k), fun k hk => ?_, ?_⟩
    · -- `k ∈ S0`: `B.H2 k 0 = 0`, `∃ i0, B.H1 k i0 ≠ 0`, so `pencilMatrix` has rank `L`!
      have hb0 : B.H2 k 0 = 0 := (Finset.mem_filter.mp hk).2.1
      obtain ⟨i0, hi0⟩ : ∃ i0 : Fin N, B.H1 k i0 ≠ 0 := (Finset.mem_filter.mp hk).2.2
      have hsurj : Function.Surjective (Matrix.mulVecLin (pencilMatrix (B.H1 k) (B.H2 k) A)) := by
        intro y
        let x : Fin N × Fin L → Fq := fun p => if p.1 = i0 then (B.H1 k i0)⁻¹ * y p.2 else 0
        refine ⟨x, ?_⟩; ext r
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, pencilMatrix, Matrix.of_apply,
          Fin.sum_univ_one, hb0, zero_mul, add_zero]
        rw [Finset.sum_eq_single (i0, r)]
        · simp [x, ← mul_assoc, mul_inv_cancel₀ hi0]
        · intro ⟨i, c⟩ _ hne
          by_cases h1 : i = i0
          · subst h1; have h2 : r ≠ c := fun h => hne (Prod.ext rfl h.symm); simp [h2]
          · simp [x, h1]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hrk : (pencilMatrix (B.H1 k) (B.H2 k) A).rank = L := by
        rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
      have hh1 : h k = 1 := by rw [hh k, hrk, div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL))]
      linarith [hle k]
    · -- For each `c` and `k ∈ Gc c`, `ker((pencilMatrix k)ᵀ) = V c`, so `1 - R k ≤ dim(V c) / L`!
      have hweight_le : ∀ c : Fin N → Fq, weight R c ≤ (Module.finrank Fq (V c) : ℝ) / (L : ℝ) := by
        intro c; apply hfold_le _ _ _ (by positivity)
        intro k hk
        have hbk : B.H2 k 0 ≠ 0 := (Finset.mem_filter.mp hk).2.1
        have hck : (-(B.H2 k 0)⁻¹) • B.H1 k = c := (Finset.mem_filter.mp hk).2.2
        have hker_eq : LinearMap.ker (Matrix.mulVecLin (pencilMatrix (B.H1 k) (B.H2 k) A)ᵀ) = V c := by
          ext y
          simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_mk, AddSubmonoid.mem_mk,
            AddSubsemigroup.mem_mk, Set.mem_setOf_eq, V]
          constructor
          · intro hy i; ext r
            have hp := congrFun hy (i, r)
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, pencilMatrix, Matrix.of_apply,
              Fin.sum_univ_one, Pi.zero_apply, add_mul, Finset.sum_add_distrib] at hp
            have h1 : (∑ s : Fin L, (if s = r then B.H1 k i else 0) * y s) = B.H1 k i * y r := by
              rw [Finset.sum_eq_single r]; simp; intro s _ hs; simp [hs]; intro h; exact absurd (Finset.mem_univ _) h
            have h2 : (∑ s : Fin L, B.H2 k 0 * A 0 s (i, r) * y s) = B.H2 k 0 * ((A_blk i)ᵀ.mulVec y r) := by
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A_blk, Matrix.of_apply,
                Finset.mul_sum, mul_assoc]
            rw [h1, h2] at hp
            have hci : c i = -(B.H2 k 0)⁻¹ * B.H1 k i := by simpa using (congrFun hck i).symm
            simp only [Pi.smul_apply, smul_eq_mul, hci]
            have hlin : B.H2 k 0 * ((A_blk i)ᵀ.mulVec y r) = -(B.H1 k i * y r) := eq_neg_of_add_eq_zero_right hp
            calc (A_blk i)ᵀ.mulVec y r
                = (B.H2 k 0)⁻¹ * (B.H2 k 0 * ((A_blk i)ᵀ.mulVec y r)) := by
                    rw [← mul_assoc, inv_mul_cancel₀ hbk, one_mul]
              _ = (B.H2 k 0)⁻¹ * (-(B.H1 k i * y r)) := by rw [hlin]
              _ = -(B.H2 k 0)⁻¹ * B.H1 k i * y r := by ring
          · intro hy; ext ⟨i, r⟩
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, pencilMatrix, Matrix.of_apply,
              Fin.sum_univ_one, Pi.zero_apply, add_mul, Finset.sum_add_distrib]
            have h1 : (∑ s : Fin L, (if s = r then B.H1 k i else 0) * y s) = B.H1 k i * y r := by
              rw [Finset.sum_eq_single r]; simp; intro s _ hs; simp [hs]; intro h; exact absurd (Finset.mem_univ _) h
            have h2 : (∑ s : Fin L, B.H2 k 0 * A 0 s (i, r) * y s) = B.H2 k 0 * ((A_blk i)ᵀ.mulVec y r) := by
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A_blk, Matrix.of_apply,
                Finset.mul_sum, mul_assoc]
            rw [h1, h2, hy i]
            have hci : c i = -(B.H2 k 0)⁻¹ * B.H1 k i := by simpa using (congrFun hck i).symm
            simp only [Pi.smul_apply, smul_eq_mul, hci]
            have : B.H2 k 0 * (-(B.H2 k 0)⁻¹ * B.H1 k i * y r) = -(B.H1 k i * y r) := by
              calc B.H2 k 0 * (-(B.H2 k 0)⁻¹ * B.H1 k i * y r)
                  = -((B.H2 k 0 * (B.H2 k 0)⁻¹) * B.H1 k i * y r) := by ring
                _ = -(1 * B.H1 k i * y r) := by rw [mul_inv_cancel₀ hbk]
                _ = -(B.H1 k i * y r) := by ring
            rw [this, add_neg_cancel]
        have hnull := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (pencilMatrix (B.H1 k) (B.H2 k) A)ᵀ)
        rw [Module.finrank_fin_fun, hker_eq] at hnull
        have hrk_tr : Module.finrank Fq (LinearMap.range (Matrix.mulVecLin (pencilMatrix (B.H1 k) (B.H2 k) A)ᵀ)) =
            (pencilMatrix (B.H1 k) (B.H2 k) A).rank := by
          change (pencilMatrix (B.H1 k) (B.H2 k) A)ᵀ.rank = (pencilMatrix (B.H1 k) (B.H2 k) A).rank
          exact Matrix.rank_transpose _
        rw [hrk_tr] at hnull
        have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
        have h1_sub : 1 - h k = (Module.finrank Fq (V c) : ℝ) / (L : ℝ) := by
          rw [hh k]
          have hcast : ((pencilMatrix (B.H1 k) (B.H2 k) A).rank : ℝ) + (Module.finrank Fq (V c) : ℝ) = (L : ℝ) := by
            exact_mod_cast hnull
          field_simp [ne_of_gt hL_pos]; linarith
        exact max_le (by positivity) (by linarith [hle k, h1_sub])
      calc ∑ c : Fin N → Fq, weight R c
          ≤ ∑ c : Fin N → Fq, (Module.finrank Fq (V c) : ℝ) / (L : ℝ) := Finset.sum_le_sum fun c _ => hweight_le c
        _ = (∑ c : Fin N → Fq, (Module.finrank Fq (V c) : ℝ)) / (L : ℝ) := (Finset.sum_div _ _ _).symm
        _ ≤ (L : ℝ) / (L : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hsum_V) (Nat.cast_nonneg L)
        _ = 1 := div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL))
  have h3 : RHS ⊆ inst.P_bin := by
    let Sact : Finset (Fin K) := Finset.univ.filter fun k => B.H1 k ≠ 0 ∨ B.H2 k 0 ≠ 0
    have hrho_minus : ∀ c : Fin N → Fq, inst.rho (Sact \ Gc c) = N := by
      intro c
      let Hc : Matrix (Fin K) (Fin N) Fq := B.H1 + B.H2 * Matrix.of (fun (_ : Fin 1) (i : Fin N) => c i)
      refine rho_eq_N_of_supported_right_inv inst (Sact \ Gc c) Hc
        (by rw [Matrix.mul_add, B.FH1, ← Matrix.mul_assoc, B.FH2, Matrix.zero_mul, add_zero])
        (by rw [Matrix.mul_add, B.GH1, ← Matrix.mul_assoc, B.GH2, Matrix.zero_mul, add_zero])
        (fun k hk i => ?_)
      simp only [Finset.mem_sdiff, Sact, Gc, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hk
      simp only [Hc, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply]
      by_cases hact : B.H1 k ≠ 0 ∨ B.H2 k 0 ≠ 0
      · have hgc : B.H2 k 0 ≠ 0 ∧ (-(B.H2 k 0)⁻¹) • B.H1 k = c := by
          by_contra h; exact hk hact (fun h1 h2 => h ⟨h1, h2⟩)
        obtain ⟨hbk, hck⟩ := hgc
        have hci : c i = -(B.H2 k 0)⁻¹ * B.H1 k i := by simpa using (congrFun hck i).symm
        rw [hci]
        calc B.H1 k i + B.H2 k 0 * (-(B.H2 k 0)⁻¹ * B.H1 k i)
            = B.H1 k i - (B.H2 k 0 * (B.H2 k 0)⁻¹) * B.H1 k i := by ring
          _ = B.H1 k i - 1 * B.H1 k i := by rw [mul_inv_cancel₀ hbk]
          _ = 0 := by ring
      · push Not at hact; simp [congrFun hact.1 i, hact.2]
    have hrho_Sact : inst.rho Sact = N :=
      rho_eq_N_of_supported_right_inv inst Sact B.H1 B.FH1 B.GH1 (fun k hk i => by
        simp only [Sact, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hk
        exact congrFun hk.1 i)
    intro R ⟨hR0, hRS0, hRsum⟩
    let w0 : ℝ := 1 - ∑ c : Fin N → Fq, weight R c
    let y : Fin K → ℝ := w0 • VLSAInstance.indicatorVec Sact +
      ∑ c : Fin N → Fq, weight R c • VLSAInstance.indicatorVec (Sact \ Gc c)
    have hy_in : y ∈ convexHull ℝ {v : Fin K → ℝ | ∃ I : Finset (Fin K), inst.rho I = N ∧ v = VLSAInstance.indicatorVec I} := by
      let idx := Option (Fin N → Fq)
      let wt : idx → ℝ := fun o => match o with | none => w0 | some c => weight R c
      let vec : idx → (Fin K → ℝ) := fun o =>
        match o with | none => VLSAInstance.indicatorVec Sact | some c => VLSAInstance.indicatorVec (Sact \ Gc c)
      have hy_eq : y = ∑ o : idx, wt o • vec o := by rw [Fintype.sum_option]
      rw [hy_eq]
      refine (convex_convexHull ℝ _).sum_mem (fun o _ => ?_) ?_ (fun o _ => ?_)
      · cases o with
        | none => dsimp only [wt, w0]; linarith
        | some c => exact hfold_nonneg (Gc c) _
      · rw [Fintype.sum_option]; dsimp only [wt, w0]; ring
      · cases o with
        | none => exact subset_convexHull ℝ _ ⟨Sact, hrho_Sact, rfl⟩
        | some c => exact subset_convexHull ℝ _ ⟨Sact \ Gc c, hrho_minus c, rfl⟩
    refine ⟨y, hy_in, fun k => ?_⟩
    simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    by_cases hact : k ∈ Sact
    · by_cases hbk : B.H2 k 0 = 0
      · have hkS0 : k ∈ S0 := by
          simp only [Sact, Finset.mem_filter, Finset.mem_univ, true_and] at hact
          have hne : B.H1 k ≠ 0 := hact.resolve_right (not_not.mpr hbk)
          have hex : ∃ i : Fin N, B.H1 k i ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbk, hex⟩
        have hall : ∀ c, VLSAInstance.indicatorVec (Sact \ Gc c) k = 1 := by
          intro c; simp only [VLSAInstance.indicatorVec, Finset.mem_sdiff, Gc, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [if_pos ⟨hact, fun h => h.1 hbk⟩]
        simp_rw [hall, mul_one]
        have h1 : VLSAInstance.indicatorVec Sact k = 1 := by simp [VLSAInstance.indicatorVec, hact]
        rw [h1, mul_one]
        have : w0 + ∑ c : Fin N → Fq, weight R c = 1 := by dsimp only [w0]; ring
        linarith [hRS0 k hkS0]
      · let c0 : Fin N → Fq := (-(B.H2 k 0)⁻¹) • B.H1 k
        have hkc0 : k ∈ Gc c0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbk, rfl⟩
        have hsum_split : ∑ c : Fin N → Fq, weight R c * VLSAInstance.indicatorVec (Sact \ Gc c) k =
            (∑ c : Fin N → Fq, weight R c) - weight R c0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c0)]
          have h0 : VLSAInstance.indicatorVec (Sact \ Gc c0) k = 0 := by simp [VLSAInstance.indicatorVec, hkc0]
          rw [h0, mul_zero, zero_add]
          have hrest : ∑ c ∈ Finset.univ.erase c0, weight R c * VLSAInstance.indicatorVec (Sact \ Gc c) k =
              ∑ c ∈ Finset.univ.erase c0, weight R c := by
            refine Finset.sum_congr rfl fun c hc => ?_
            have hnot : k ∉ Gc c := by
              simp only [Gc, Finset.mem_filter, Finset.mem_univ, true_and]
              rintro ⟨_, h⟩; exact (Finset.mem_erase.mp hc).1 h.symm
            simp [VLSAInstance.indicatorVec, hact, hnot]
          rw [hrest, Finset.sum_erase_eq_sub (Finset.mem_univ c0)]
        have h1 : VLSAInstance.indicatorVec Sact k = 1 := by simp [VLSAInstance.indicatorVec, hact]
        rw [h1, mul_one, hsum_split]
        have hw_ge : 1 - R k ≤ weight R c0 :=
          le_trans (le_max_right 0 (1 - R k)) (hfold_ge (Gc c0) _ k hkc0)
        dsimp only [w0]; linarith
    · have h0 : VLSAInstance.indicatorVec Sact k = 0 := by simp [VLSAInstance.indicatorVec, hact]
      have hall : ∀ c, VLSAInstance.indicatorVec (Sact \ Gc c) k = 0 := fun c => by simp [VLSAInstance.indicatorVec, hact]
      simp_rw [h0, hall, mul_zero, Finset.sum_const_zero, add_zero]; exact hR0 k
  exact ⟨Set.Subset.antisymm (Set.Subset.trans h2 h3) h1, Set.Subset.antisymm (Set.Subset.trans h1 h2) h3⟩

/-- Standalone subadditivity of `H2` over a `Fin m`-indexed tuple. -/
lemma H2_fin_le_sum {Ω : Type*} [Fintype Ω] (P : ProbDist Ω)
    {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ {m : ℕ} (f : Ω → Fin m → α),
      H2 P f ≤ ∑ i : Fin m, H2 P (fun ω => f ω i) := by
  intro m
  induction m with
  | zero =>
    intro f; simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have h0 := H2_le_log2_card P f
    have hc : Fintype.card (Fin 0 → α) = 1 := Fintype.card_unique
    rw [hc, Nat.cast_one] at h0; unfold log2 at h0; rw [Real.log_one, zero_div] at h0; exact h0
  | succ m ih =>
    intro f; rw [Fin.sum_univ_succ]
    let e : (Fin (m + 1) → α) ≃ α × (Fin m → α) :=
      { toFun := fun v => (v 0, fun i => v i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun v => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun p => Prod.ext rfl (by funext i; rfl) }
    have h1 := H2_congr_equiv P f e
    have h2 := H2_pair_le_add P (fun ω => f ω 0) (fun ω (i : Fin m) => f ω i.succ)
    have h3 := ih (fun ω i => f ω i.succ)
    change H2 P (fun ω => (f ω 0, fun i : Fin m => f ω i.succ)) = H2 P f at h1
    linarith

/-- **Theorem 1(b)(ii) (Unrestricted Collapse for `M = 1` with a 2-valued row, including all binary `M = 1`):** -/
theorem thm_collapse_b_ii {N K : ℕ} (inst : VLSAInstance Fq 1 N K) (hN : 1 ≤ N)
    (htwo : ∃ (u : Fin N → Fq) (α : Fq), u ≠ 0 ∧
      ∀ k : Fin K, let g := (inst.F 0 k)⁻¹ * (∑ i : Fin N, u i * inst.G i k) + α
        g = 0 ∨ g = 1) :
    inst.R_ind = inst.R_lin ∧ inst.R_lin = inst.P_bin := by
  classical
  have ⟨hRL, hPB⟩ := thm_collapse_a_i inst hN
  refine ⟨?_, hRL⟩
  apply Set.Subset.antisymm _ (R_lin_sub_R_ind inst)
  rw [hRL, hPB]
  intro R hR
  have hRc := prop_foundations_b inst hR
  refine ⟨hRc, hRc.1, ?_⟩
  rw [prop_foundations_a_ind inst] at hR
  obtain ⟨R', hR', hR'_le⟩ := hR
  have hsum_R' : ((N + 1 : ℕ) : ℝ) ≤ ∑ k : Fin K, R' k := by
    have hclosed : IsClosed {x : Fin K → ℝ | ((N + 1 : ℕ) : ℝ) ≤ ∑ k : Fin K, x k} :=
      isClosed_le continuous_const (continuous_finset_sum_apply Finset.univ)
    refine closure_minimal ?_ hclosed hR'
    rintro _ ⟨L, s, rfl⟩
    change ((N + 1 : ℕ) : ℝ) ≤ ∑ k : Fin K, s.coordEntropyVec k
    obtain ⟨u, α, hu_ne, h01⟩ := htwo
    let g : Fin K → Fq := fun k => (inst.F 0 k)⁻¹ * (∑ i : Fin N, u i * inst.G i k) + α
    let A : Finset (Fin K) := Finset.univ.filter fun k => g k = 0
    let B : Finset (Fin K) := Finset.univ.filter fun k => g k = 1
    have hF0_ne : ∀ k : Fin K, inst.F 0 k ≠ 0 := by
      intro k; obtain ⟨i, hi⟩ := inst.col_ne_zero k; fin_cases i; exact hi
    let P := ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)
    let U1 : Matrix (Fin N) (Fin L) Fq → (Fin L → Fq) := fun U j => ∑ i : Fin N, u i * U i j
    let SA : Matrix (Fin N) (Fin L) Fq → (A → Fin L → Fq) := fun U k => s.toFun U k.1
    let SB : Matrix (Fin N) (Fin L) Fq → (B → Fin L → Fq) := fun U k => s.toFun U k.1
    obtain ⟨i0, hi0⟩ : ∃ i0 : Fin N, u i0 ≠ 0 := by
      by_contra h; push Not at h; exact hu_ne (funext h)
    have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
    have hlog_pos : 0 < log2 (Fintype.card Fq : ℝ) := by
      unfold log2; exact div_pos (Real.log_pos (by exact_mod_cast hq2)) (Real.log_pos (by norm_num))
    have hH_U1 : H2 P U1 = (L : ℝ) * log2 (Fintype.card Fq) := by
      let φ : Matrix (Fin N) (Fin L) Fq →ₗ[Fq] (Fin L → Fq) :=
        { toFun := U1
          map_add' := fun a b => by ext j; simp [U1, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c a => by ext j; simp [U1, Finset.mul_sum, mul_left_comm] }
      have hsurj : Function.Surjective φ := by
        intro y
        refine ⟨Matrix.of fun i j => if i = i0 then (u i0)⁻¹ * y j else 0, ?_⟩
        ext j; simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, U1, Matrix.of_apply]
        rw [Finset.sum_eq_single i0]
        · simp [← mul_assoc, mul_inv_cancel₀ hi0]
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hHq := Hq_linearMap_uniform φ
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun] at hHq
      unfold Hq at hHq
      exact (div_eq_iff (ne_of_gt hlog_pos)).mp hHq
    have hU1_from_B : ∀ U : Matrix (Fin N) (Fin L) Fq,
        U1 U = fun j => ∑ k : B, inst.F 0 k.1 * s.toFun U k.1 j := by
      intro U; ext j
      have hF0 : ∑ k : Fin K, inst.F 0 k * s.toFun U k j = 0 := congrFun (congrFun (s.ker_F U) 0) j
      have hG0 : ∑ k : Fin K, (∑ i : Fin N, u i * inst.G i k) * s.toFun U k j = U1 U j := by
        simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]
        have := congrFun (congrFun (s.sec_G U) i) j
        simp only [Matrix.mul_apply] at this; rw [this]
      have hsum_g : ∑ k : Fin K, g k * (inst.F 0 k * s.toFun U k j) = U1 U j := by
        have hterm : ∀ k : Fin K, g k * (inst.F 0 k * s.toFun U k j) =
            (∑ i : Fin N, u i * inst.G i k) * s.toFun U k j + α * (inst.F 0 k * s.toFun U k j) := by
          intro k; dsimp only [g]; have hne := hF0_ne k
          calc ((inst.F 0 k)⁻¹ * (∑ i : Fin N, u i * inst.G i k) + α) * (inst.F 0 k * s.toFun U k j)
              = ((inst.F 0 k)⁻¹ * inst.F 0 k) * (∑ i : Fin N, u i * inst.G i k) * s.toFun U k j +
                α * (inst.F 0 k * s.toFun U k j) := by ring
            _ = (∑ i : Fin N, u i * inst.G i k) * s.toFun U k j + α * (inst.F 0 k * s.toFun U k j) := by
                rw [inv_mul_cancel₀ hne, one_mul]
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hG0, hF0, mul_zero, add_zero]
      trans (∑ k : Fin K, g k * (inst.F 0 k * s.toFun U k j))
      · exact hsum_g.symm
      · have hsubB : ∑ k : Fin K, g k * (inst.F 0 k * s.toFun U k j) =
            ∑ k ∈ B, g k * (inst.F 0 k * s.toFun U k j) :=
          (Finset.sum_subset (Finset.subset_univ B) fun k _ hk => by
            have h1 : g k ≠ 1 := by simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hk; exact hk
            have h0 : g k = 0 := (h01 k).resolve_right h1
            rw [h0, zero_mul]).symm
        rw [hsubB, ← Finset.sum_coe_sort B (fun k => g k * (inst.F 0 k * s.toFun U k j))]
        refine Finset.sum_congr rfl fun k _ => by
          have hk1 : g k.1 = 1 := (Finset.mem_filter.mp k.2).2
          rw [hk1, one_mul]
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro k hA hB
      exact zero_ne_one ((Finset.mem_filter.mp hA).2.symm.trans (Finset.mem_filter.mp hB).2)
    have hunion : A ∪ B = Finset.univ := by
      ext k; simp only [Finset.mem_union, A, B, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact h01 k
    have hU1_from_A : ∀ U : Matrix (Fin N) (Fin L) Fq,
        U1 U = fun j => -(∑ k : A, inst.F 0 k.1 * s.toFun U k.1 j) := by
      intro U; ext j
      have hF0 : ∑ k : Fin K, inst.F 0 k * s.toFun U k j = 0 := congrFun (congrFun (s.ker_F U) 0) j
      have hA_s : (∑ k : A, inst.F 0 k.1 * s.toFun U k.1 j) = ∑ k ∈ A, inst.F 0 k * s.toFun U k j :=
        Finset.sum_coe_sort A (fun k => inst.F 0 k * s.toFun U k j)
      have hB_s : (∑ k : B, inst.F 0 k.1 * s.toFun U k.1 j) = ∑ k ∈ B, inst.F 0 k * s.toFun U k j :=
        Finset.sum_coe_sort B (fun k => inst.F 0 k * s.toFun U k j)
      have hsplit : (∑ k : A, inst.F 0 k.1 * s.toFun U k.1 j) + (∑ k : B, inst.F 0 k.1 * s.toFun U k.1 j) = 0 := by
        rw [hA_s, hB_s, ← Finset.sum_union hdisj, hunion]; exact hF0
      have hB_eq : U1 U j = ∑ k : B, inst.F 0 k.1 * s.toFun U k.1 j := congrFun (hU1_from_B U) j
      rw [← hB_eq] at hsplit
      exact eq_neg_of_add_eq_zero_right hsplit
    have hSAB_ge_U : H2 P id ≤ H2 P (fun U => (SA U, SB U)) := by
      let recU : (A → Fin L → Fq) × (B → Fin L → Fq) → Matrix (Fin N) (Fin L) Fq := fun p =>
        inst.G * Matrix.of fun k j =>
          if hk : k ∈ A then p.1 ⟨k, hk⟩ j
          else p.2 ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h01 k).resolve_left (by simpa [A] using hk)⟩⟩ j
      have hrec : (id : Matrix (Fin N) (Fin L) Fq → _) = recU ∘ (fun U => (SA U, SB U)) := by
        funext U; simp only [Function.comp_apply, id_eq, recU]
        have hmat : (Matrix.of fun k j =>
            if hk : k ∈ A then SA U ⟨k, hk⟩ j
            else SB U ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h01 k).resolve_left (by simpa [A] using hk)⟩⟩ j) =
            s.toFun U := by ext k j; simp only [Matrix.of_apply, SA, SB]; split_ifs <;> rfl
        rw [hmat, s.sec_G U]
      rw [hrec]; exact H2_map_le P _ recU
    have hH_U : H2 P id = (N : ℝ) * (L : ℝ) * log2 (Fintype.card Fq) := by
      rw [H2_uniform]
      change log2 ((Fintype.card (Fin N → Fin L → Fq) : ℕ) : ℝ) = _
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, Nat.cast_pow]
      unfold log2; rw [Real.log_pow]; push_cast; ring
    have hsubm := H2_submod P SA SB U1
    have hSA_U1 : H2 P (fun U => (SA U, U1 U)) = H2 P SA := by
      have h1 : (fun U => (SA U, U1 U)) = (fun a => (a, fun j => -(∑ k : A, inst.F 0 k.1 * a k j))) ∘ SA :=
        funext fun U => Prod.ext rfl (hU1_from_A U)
      exact le_antisymm (by rw [h1]; exact H2_map_le P SA _) (H2_le_pair_left P SA U1)
    have hSB_U1 : H2 P (fun U => (SB U, U1 U)) = H2 P SB := by
      have h1 : (fun U => (SB U, U1 U)) = (fun b => (b, fun j => ∑ k : B, inst.F 0 k.1 * b k j)) ∘ SB :=
        funext fun U => Prod.ext rfl (hU1_from_B U)
      exact le_antisymm (by rw [h1]; exact H2_map_le P SB _) (H2_le_pair_left P SB U1)
    have hSAB_le_triple : H2 P (fun U => (SA U, SB U)) ≤ H2 P (fun U => (SA U, SB U, U1 U)) :=
      H2_map_le P (fun U => (SA U, SB U, U1 U)) (fun t => (t.1, t.2.1))
    have hsub_fin : ∀ (S : Finset (Fin K)),
        H2 P (fun U (k : S) => s.toFun U k.1) ≤ ∑ k ∈ S, H2 P (fun U => s.toFun U k) := by
      intro S
      let eS : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
      let eFun : (S → Fin L → Fq) ≃ (Fin S.card → Fin L → Fq) := Equiv.arrowCongr eS (Equiv.refl _)
      have h1 := H2_congr_equiv P (fun U (k : S) => s.toFun U k.1) eFun
      have h2 := H2_fin_le_sum P (fun U (i : Fin S.card) => s.toFun U (eS.symm i).1)
      have hsum : ∑ i : Fin S.card, H2 P (fun U => s.toFun U (eS.symm i).1) =
          ∑ k ∈ S, H2 P (fun U => s.toFun U k) := by
        rw [← Finset.sum_coe_sort S]
        exact Fintype.sum_equiv eS.symm _ _ fun _ => rfl
      rw [← hsum]
      change H2 P (fun U (i : Fin S.card) => s.toFun U (eS.symm i).1) =
        H2 P (fun U (k : S) => s.toFun U k.1) at h1
      linarith
    have hsum_H2 : ((N + 1 : ℕ) : ℝ) * (L : ℝ) * log2 (Fintype.card Fq) ≤
        ∑ k : Fin K, H2 P (fun U => s.toFun U k) := by
      rw [← hunion, Finset.sum_union hdisj]
      have hA := hsub_fin A; have hB := hsub_fin B
      push_cast; linarith
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr s.hL
    have hdenom : 0 < (L : ℝ) * log2 (Fintype.card Fq : ℝ) := mul_pos hL_pos hlog_pos
    have hsum_eq : ∑ k : Fin K, s.coordEntropyVec k =
        (∑ k : Fin K, H2 P (fun U => s.toFun U k)) / ((L : ℝ) * log2 (Fintype.card Fq : ℝ)) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => ?_
      unfold DetSection.coordEntropyVec Hq; rw [div_div, mul_comm]
    rw [hsum_eq, le_div_iff₀ hdenom]; linarith
  exact le_trans hsum_R' (Finset.sum_le_sum fun k _ => hR'_le k)

/-- **Theorem 1(b)(iii) (Unrestricted Collapse for `d = 1` when `{c_k}` lies in an affine `{0, 1}^N` cube):** -/
theorem thm_collapse_b_iii {M N K : ℕ} (inst : VLSAInstance Fq M N K)
    (hN : 1 ≤ N) (B : AdaptedBasis inst 1)
    (c0 : Fin N → Fq) (Pmat : Matrix (Fin N) (Fin N) Fq) (hP_inv : IsUnit Pmat.det)
    (hcube : ∀ k : Fin K, B.H2 k 0 ≠ 0 →
      ∃ t : Fin N → Bool, (-(B.H2 k 0)⁻¹) • B.H1 k =
        c0 + Pmat.mulVec (fun i => if t i then 1 else 0)) :
    inst.R_ind = inst.R_lin ∧ inst.R_lin = inst.P_bin := by
  classical
  have ⟨hRL, hPB⟩ := thm_collapse_a_ii_d1 inst B
  refine ⟨?_, hRL⟩
  apply Set.Subset.antisymm _ (R_lin_sub_R_ind inst)
  rw [hRL, hPB]
  let S0 : Finset (Fin K) := Finset.univ.filter fun k => B.H2 k 0 = 0 ∧ ∃ i : Fin N, B.H1 k i ≠ 0
  let Gc : (Fin N → Fq) → Finset (Fin K) := fun c =>
    Finset.univ.filter fun k => B.H2 k 0 ≠ 0 ∧ (-(B.H2 k 0)⁻¹) • B.H1 k = c
  let RHS : Set (Fin K → ℝ) := {R : Fin K → ℝ | (∀ k, 0 ≤ R k) ∧ (∀ k ∈ S0, 1 ≤ R k) ∧
    ∑ c : Fin N → Fq, (Gc c).fold max (0 : ℝ) (fun k => max 0 (1 - R k)) ≤ 1}
  rw [prop_foundations_a_ind inst]
  rintro R ⟨R', hR', hR'_le⟩
  have hfold_cont : ∀ (S : Finset (Fin K)),
      Continuous (fun x : Fin K → ℝ => S.fold max (0 : ℝ) (fun k => max 0 (1 - x k))) := by
    intro S; induction S using Finset.induction with
    | empty => simp only [Finset.fold_empty]; exact continuous_const
    | insert a s ha ih =>
      have heq : (fun x : Fin K → ℝ => (insert a s).fold max (0 : ℝ) (fun k => max 0 (1 - x k))) =
          fun x => max (max 0 (1 - x a)) (s.fold max (0 : ℝ) (fun k => max 0 (1 - x k))) := by
        funext x; exact Finset.fold_insert ha
      rw [heq]; exact (continuous_const.max (continuous_const.sub (continuous_apply a))).max ih
  have hsum_cont : Continuous (fun x : Fin K → ℝ =>
      ∑ c : Fin N → Fq, (Gc c).fold max (0 : ℝ) (fun k => max 0 (1 - x k))) := by
    have : ∀ T : Finset (Fin N → Fq),
        Continuous (fun x : Fin K → ℝ => ∑ c ∈ T, (Gc c).fold max (0 : ℝ) (fun k => max 0 (1 - x k))) := by
      intro T; induction T using Finset.induction with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert a s ha ih =>
        have heq : (fun x : Fin K → ℝ => ∑ c ∈ insert a s, (Gc c).fold max (0 : ℝ) (fun k => max 0 (1 - x k))) =
            fun x => (Gc a).fold max (0 : ℝ) (fun k => max 0 (1 - x k)) +
              ∑ c ∈ s, (Gc c).fold max (0 : ℝ) (fun k => max 0 (1 - x k)) := by
          funext x; exact Finset.sum_insert ha
        rw [heq]; exact (hfold_cont (Gc a)).add ih
    exact this Finset.univ
  have hRHS_closed : IsClosed RHS := by
    have heq : RHS = (⋂ k : Fin K, {x : Fin K → ℝ | 0 ≤ x k}) ∩
        ((⋂ k ∈ S0, {x : Fin K → ℝ | 1 ≤ x k}) ∩
          {x : Fin K → ℝ | ∑ c : Fin N → Fq, (Gc c).fold max (0 : ℝ) (fun k => max 0 (1 - x k)) ≤ 1}) := by
      ext x; simp [RHS]
    rw [heq]
    exact IsClosed.inter (isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k))
      (IsClosed.inter (isClosed_biInter fun k _ => isClosed_le continuous_const (continuous_apply k))
        (isClosed_le hsum_cont continuous_const))
  have hR'_in : R' ∈ RHS := by
    refine closure_minimal ?_ hRHS_closed hR'
    rintro _ ⟨L, s, rfl⟩
    -- Factor `s.toFun U k j = (B.H1 * U) k j + B.H2 k 0 * f U j` using `B.spans_kerF`!
    have hf_ex : ∀ U : Matrix (Fin N) (Fin L) Fq, ∃ f : Fin L → Fq,
        ∀ k j, s.toFun U k j = (B.H1 * U) k j + B.H2 k 0 * f j := by
      intro U
      have hcol : ∀ j : Fin L, ∃ c : Fq, ∀ k : Fin K, s.toFun U k j = (B.H1 * U) k j + B.H2 k 0 * c := by
        intro j
        have hF0 : inst.F.mulVec (fun k => s.toFun U k j) = 0 := by
          ext i; have := congrFun (congrFun (s.ker_F U) i) j
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
        obtain ⟨u', w, hw⟩ := B.spans_kerF (fun k => s.toFun U k j) hF0
        have hu' : u' = fun i => U i j := by
          have hG := congrArg inst.G.mulVec hw
          rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, B.GH1, B.GH2,
            Matrix.one_mulVec, Matrix.zero_mulVec, add_zero] at hG
          ext i; have h1 := congrFun hG i
          have h2 := congrFun (congrFun (s.sec_G U) i) j
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h1.symm.trans h2
        refine ⟨w 0, fun k => ?_⟩
        have hk := congrFun hw k
        simpa [hu', Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one] using hk
      choose f hf using hcol
      exact ⟨f, fun k j => hf j k⟩
    choose f hf using hf_ex
    let P := ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)
    let F_tilde : Matrix (Fin N) (Fin L) Fq → (Fin L → Fq) := fun U j => f U j - ∑ i : Fin N, c0 i * U i j
    let U_tilde : Matrix (Fin N) (Fin L) Fq → Fin N → (Fin L → Fq) := fun U i j => -(∑ r : Fin N, Pmat r i * U r j)
    have hU_tilde_bij : Function.Bijective U_tilde := by
      have hlin : ∀ U, U_tilde U = fun i j => ((-Pmatᵀ) * U) i j := by
        intro U; ext i j; simp [U_tilde, Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply]
      have hdet : IsUnit (-Pmatᵀ).det := by
        rw [Matrix.det_neg, Matrix.det_transpose]
        exact ((isUnit_one (M := Fq)).neg.pow _).mul hP_inv
      refine ⟨fun U1 U2 h => ?_, fun V => ⟨(-Pmatᵀ)⁻¹ * Matrix.of V, ?_⟩⟩
      · have h1 : (-Pmatᵀ) * U1 = (-Pmatᵀ) * U2 := by
          ext i j; have hij := congrFun (congrFun h i) j; rwa [hlin U1, hlin U2] at hij
        have h2 : (-Pmatᵀ)⁻¹ * ((-Pmatᵀ) * U1) = (-Pmatᵀ)⁻¹ * ((-Pmatᵀ) * U2) :=
          congrArg (fun X => (-Pmatᵀ)⁻¹ * X) h1
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
          Matrix.one_mul, Matrix.one_mul] at h2
        exact h2
      · ext i j
        have h1 : (-Pmatᵀ) * ((-Pmatᵀ)⁻¹ * Matrix.of V) = Matrix.of V := by
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
        rw [hlin, h1]; rfl
    have hH_Ut : H2 P U_tilde = (N : ℝ) * (L : ℝ) * log2 (Fintype.card Fq) := by
      have h1 := H2_congr_equiv P id (Equiv.ofBijective U_tilde hU_tilde_bij)
      change H2 P U_tilde = H2 P id at h1
      rw [h1, H2_uniform]
      change log2 ((Fintype.card (Fin N → Fin L → Fq) : ℕ) : ℝ) = _
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, Nat.cast_pow]
      unfold log2; rw [Real.log_pow]; push_cast; ring
    have hhyp := (hypercube_submodularity P N hN F_tilde U_tilde hH_Ut).2
    have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
    have hlog_pos : 0 < log2 (Fintype.card Fq : ℝ) := by
      unfold log2; exact div_pos (Real.log_pos (by exact_mod_cast hq2)) (Real.log_pos (by norm_num))
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr s.hL
    refine ⟨fun k => by unfold DetSection.coordEntropyVec Hq H2; exact div_nonneg (div_nonneg (shannonEntropy_nonneg _) (le_of_lt hlog_pos)) (le_of_lt hL_pos),
      fun k hk => ?_, ?_⟩
    · have hbk : B.H2 k 0 = 0 := (Finset.mem_filter.mp hk).2.1
      obtain ⟨i0, hi0⟩ : ∃ i0 : Fin N, B.H1 k i0 ≠ 0 := (Finset.mem_filter.mp hk).2.2
      let φ : Matrix (Fin N) (Fin L) Fq →ₗ[Fq] (Fin L → Fq) :=
        { toFun := fun U => (B.H1 * U) k
          map_add' := fun a b => by ext j; simp [Matrix.mul_add]
          map_smul' := fun c a => by ext j; simp [Matrix.mul_smul] }
      have hsurj : Function.Surjective φ := by
        intro y
        refine ⟨Matrix.of fun i j => if i = i0 then (B.H1 k i0)⁻¹ * y j else 0, ?_⟩
        ext j; simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Matrix.of_apply]
        rw [Finset.sum_eq_single i0]
        · simp only [↓reduceIte]; rw [← mul_assoc, mul_inv_cancel₀ hi0, one_mul]
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hfeq : (fun U => s.toFun U k) = fun U => φ U := funext fun U => by
        ext j; rw [hf U k j, hbk, zero_mul, add_zero]; rfl
      unfold DetSection.coordEntropyVec
      rw [hfeq, Hq_linearMap_uniform φ, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
        div_self (ne_of_gt hL_pos)]
    · let Z : Matrix (Fin N) (Fin L) Fq → (Fin N → Bool) → (Fin L → Fq) :=
        fun U t => F_tilde U + ∑ i : Fin N, if t i then U_tilde U i else 0
      let emb : (Fin N → Bool) → (Fin N → Fq) := fun t => c0 + Pmat.mulVec (fun i => if t i then 1 else 0)
      have hemb_inj : Function.Injective emb := by
        intro t1 t2 h
        have h1 : Pmat.mulVec (fun i => if t1 i then (1 : Fq) else 0) =
            Pmat.mulVec (fun i => if t2 i then (1 : Fq) else 0) := add_left_cancel h
        have h2 := congrArg Pmat⁻¹.mulVec h1
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP_inv,
          Matrix.one_mulVec, Matrix.one_mulVec] at h2
        funext i; have hi := congrFun h2 i
        cases ht1 : t1 i <;> cases ht2 : t2 i <;> simp [ht1, ht2] at hi ⊢
      have hfold_le_Z : ∀ t : Fin N → Bool,
          (Gc (emb t)).fold max (0 : ℝ) (fun k => max 0 (1 - s.coordEntropyVec k)) ≤
          1 - H2 P (fun U => Z U t) / ((L : ℝ) * log2 (Fintype.card Fq : ℝ)) := by
        intro t
        have hZ_le_1 : H2 P (fun U => Z U t) ≤ (L : ℝ) * log2 (Fintype.card Fq : ℝ) := by
          have h1 := H2_le_log2_card P (fun U => Z U t)
          rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h1
          unfold log2 at h1 ⊢; rw [Real.log_pow] at h1; ring_nf at h1 ⊢; linarith
        have hnn : 0 ≤ 1 - H2 P (fun U => Z U t) / ((L : ℝ) * log2 (Fintype.card Fq : ℝ)) := by
          linarith [(div_le_one (mul_pos hL_pos hlog_pos)).mpr hZ_le_1]
        have hfold_le_gen : ∀ (S : Finset (Fin K)) (g : Fin K → ℝ) (b : ℝ),
            0 ≤ b → (∀ k ∈ S, g k ≤ b) → S.fold max (0 : ℝ) g ≤ b := by
          intro S g b hb hle; induction S using Finset.induction with
          | empty => simpa using hb
          | insert a s ha ih =>
            rw [Finset.fold_insert ha]
            exact max_le (hle a (Finset.mem_insert_self a s)) (ih fun k hk => hle k (Finset.mem_insert_of_mem hk))
        apply hfold_le_gen _ _ _ hnn
        intro k hk
        have hbk : B.H2 k 0 ≠ 0 := (Finset.mem_filter.mp hk).2.1
        have hck : (-(B.H2 k 0)⁻¹) • B.H1 k = emb t := (Finset.mem_filter.mp hk).2.2
        have hsk_eq : (fun U => s.toFun U k) = (fun v : Fin L → Fq => B.H2 k 0 • v) ∘ (fun U => Z U t) := by
          funext U; ext j
          simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Z, Pi.add_apply, Finset.sum_apply,
            F_tilde, U_tilde]
          rw [hf U k j]
          have hsum_t : (∑ i : Fin N, (if t i then (fun j => -(∑ r : Fin N, Pmat r i * U r j)) else 0) j) =
              -(∑ r : Fin N, (Pmat.mulVec (fun i => if t i then 1 else 0) r) * U r j) := by
            have h1 : (∑ i : Fin N, (if t i then (fun j => -(∑ r : Fin N, Pmat r i * U r j)) else 0) j) =
                -(∑ i : Fin N, ∑ r : Fin N, (Pmat r i * (if t i then (1 : Fq) else 0)) * U r j) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp [Finset.sum_neg_distrib]
            rw [h1, Finset.sum_comm]; congr 1
            refine Finset.sum_congr rfl fun r _ => by simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
          rw [hsum_t]
          have ha_eq : ∀ r : Fin N, B.H1 k r = -(B.H2 k 0 * emb t r) := by
            intro r; have := congrFun hck r; simp only [Pi.smul_apply, smul_eq_mul] at this
            calc B.H1 k r = -(B.H2 k 0 * (-(B.H2 k 0)⁻¹ * B.H1 k r)) := by
                    calc B.H1 k r = (B.H2 k 0 * (B.H2 k 0)⁻¹) * B.H1 k r := by rw [mul_inv_cancel₀ hbk, one_mul]
                      _ = -(B.H2 k 0 * (-(B.H2 k 0)⁻¹ * B.H1 k r)) := by ring
              _ = -(B.H2 k 0 * emb t r) := by rw [this]
          have hH1U : (B.H1 * U) k j = -(B.H2 k 0 * ∑ r : Fin N, emb t r * U r j) := by
            simp only [Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun r _ => by rw [ha_eq r]; ring
          rw [hH1U]
          have hemb_sum : ∑ r : Fin N, emb t r * U r j =
              (∑ r : Fin N, c0 r * U r j) + ∑ r : Fin N, Pmat.mulVec (fun i => if t i then 1 else 0) r * U r j := by
            simp only [emb, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          rw [hemb_sum]; ring
        have hH_eq : H2 P (fun U => s.toFun U k) = H2 P (fun U => Z U t) := by
          apply le_antisymm
          · rw [hsk_eq]; exact H2_map_le _ _ _
          · have hinv : (fun U => Z U t) = (fun v : Fin L → Fq => (B.H2 k 0)⁻¹ • v) ∘ (fun U => s.toFun U k) := by
              funext U; rw [hsk_eq]; simp [inv_smul_smul₀ hbk]
            rw [hinv]; exact H2_map_le _ _ _
        have hcoord : s.coordEntropyVec k = H2 P (fun U => Z U t) / ((L : ℝ) * log2 (Fintype.card Fq : ℝ)) := by
          unfold DetSection.coordEntropyVec Hq; rw [hH_eq, div_div, mul_comm]
        rw [hcoord]; exact max_le hnn le_rfl
      have hfold_empty : ∀ c : Fin N → Fq, c ∉ Set.range emb →
          (Gc c).fold max (0 : ℝ) (fun k => max 0 (1 - s.coordEntropyVec k)) = 0 := by
        intro c hc
        have hemp : Gc c = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro k hk
          obtain ⟨hbk, hck⟩ := (Finset.mem_filter.mp hk).2
          obtain ⟨t, ht⟩ := hcube k hbk; exact hc ⟨t, ht.symm.trans hck⟩
        rw [hemp, Finset.fold_empty]
      have hsum_emb : ∑ c : Fin N → Fq, (Gc c).fold max (0 : ℝ) (fun k => max 0 (1 - s.coordEntropyVec k)) =
          ∑ t : Fin N → Bool, (Gc (emb t)).fold max (0 : ℝ) (fun k => max 0 (1 - s.coordEntropyVec k)) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)) (fun c _ hc =>
          hfold_empty c fun ⟨t, ht⟩ => hc (ht ▸ Finset.mem_image_of_mem emb (Finset.mem_univ t)))]
        exact Finset.sum_image (fun t1 _ t2 _ h => hemb_inj h)
      rw [hsum_emb]
      calc ∑ t : Fin N → Bool, (Gc (emb t)).fold max (0 : ℝ) (fun k => max 0 (1 - s.coordEntropyVec k))
          ≤ ∑ t : Fin N → Bool, (1 - H2 P (fun U => Z U t) / ((L : ℝ) * log2 (Fintype.card Fq : ℝ))) :=
            Finset.sum_le_sum fun t _ => hfold_le_Z t
        _ = ((2 ^ N : ℕ) : ℝ) - (∑ t : Fin N → Bool, H2 P (fun U => Z U t)) / ((L : ℝ) * log2 (Fintype.card Fq : ℝ)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div]
        _ ≤ ((2 ^ N : ℕ) : ℝ) - (((2 ^ N - 1 : ℕ) : ℝ) * (L : ℝ) * log2 (Fintype.card Fq : ℝ)) / ((L : ℝ) * log2 (Fintype.card Fq : ℝ)) := by
            linarith [div_le_div_of_nonneg_right hhyp (le_of_lt (mul_pos hL_pos hlog_pos))]
        _ = 1 := by
            have hpos : (0 : ℝ) < (L : ℝ) * log2 (Fintype.card Fq : ℝ) := mul_pos hL_pos hlog_pos
            rw [mul_assoc, mul_div_cancel_right₀ _ (ne_of_gt hpos), Nat.cast_sub Nat.one_le_two_pow, Nat.cast_one]; ring
  have hfold_anti : ∀ (S : Finset (Fin K)),
      S.fold max (0 : ℝ) (fun k => max 0 (1 - R k)) ≤ S.fold max (0 : ℝ) (fun k => max 0 (1 - R' k)) := by
    intro S; induction S using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.fold_insert ha, Finset.fold_insert ha]
      exact max_le_max (max_le_max le_rfl (by linarith [hR'_le a])) ih
  exact ⟨fun k => le_trans (hR'_in.1 k) (hR'_le k),
    fun k hk => le_trans (hR'_in.2.1 k hk) (hR'_le k),
    le_trans (Finset.sum_le_sum fun c _ => hfold_anti (Gc c)) hR'_in.2.2⟩

end CodimLeOneAndUnrestricted

/-! ### 5. Theorem 1(b)(iv) Case `N = 1`: Binary `(d = 2, N = 1)` Collapse via Fourier–Motzkin -/

section BinaryD2N1

/-- **Theorem 1(b)(iv) (`N = 1`):**
For every binary VLSA instance over `ZMod 2` with `N = 1` and adapted basis `B : AdaptedBasis inst 2`,
`R_ind = R_lin = P_bin = P_cut`. -/
theorem thm_collapse_b_iv_N1 {M K : ℕ} (inst : VLSAInstance (ZMod 2) M 1 K)
    (B : AdaptedBasis inst 2) :
    inst.R_ind = inst.R_lin ∧ inst.R_lin = inst.P_bin ∧ inst.P_bin = inst.P_cut := by
  classical
  have h1 : inst.P_bin ⊆ inst.R_lin := P_bin_sub_R_lin inst
  have h2 : inst.R_lin ⊆ inst.R_ind := R_lin_sub_R_ind inst
  have h3 : inst.R_ind ⊆ inst.P_cut := prop_foundations_b inst
  have h4 : inst.P_cut ⊆ inst.P_bin := by
    let cw : ZMod 2 → ZMod 2 → (Fin K → ZMod 2) := fun c1 c2 k =>
      B.H1 k 0 + c1 * B.H2 k 0 + c2 * B.H2 k 1
    let supp : ZMod 2 → ZMod 2 → Finset (Fin K) := fun c1 c2 =>
      Finset.univ.filter fun k => cw c1 c2 k ≠ 0
    have hcw_eq : ∀ c1 c2 : ZMod 2,
        cw c1 c2 = B.H1.mulVec (fun _ => 1) + B.H2.mulVec ![c1, c2] := by
      intro c1 c2; ext k
      simp only [cw, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
    have hrho_supp : ∀ c1 c2 : ZMod 2, inst.rho (supp c1 c2) = 1 := by
      intro c1 c2
      let Hc : Matrix (Fin K) (Fin 1) (ZMod 2) := Matrix.of fun k _ => cw c1 c2 k
      have hHc_eq : Hc = B.H1 + B.H2 * Matrix.of (fun (j : Fin 2) (_ : Fin 1) => if j = 0 then c1 else c2) := by
        ext k i; fin_cases i
        simp only [Hc, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
          ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, cw]
        change B.H1 k 0 + c1 * B.H2 k 0 + c2 * B.H2 k 1 = B.H1 k 0 + (B.H2 k 0 * c1 + B.H2 k 1 * c2); ring
      refine rho_eq_N_of_supported_right_inv inst (supp c1 c2) Hc
        (by rw [hHc_eq, Matrix.mul_add, B.FH1, ← Matrix.mul_assoc, B.FH2, Matrix.zero_mul, add_zero])
        (by rw [hHc_eq, Matrix.mul_add, B.GH1, ← Matrix.mul_assoc, B.GH2, Matrix.zero_mul, add_zero])
        (fun k hk _ => by simpa [Hc, supp] using hk)
    have hhit : ∀ (A : Finset (Fin K)),
        (∀ c1 c2 : ZMod 2, ∃ k ∈ A, cw c1 c2 k ≠ 0) → inst.rho Aᶜ = 0 := by
      intro A hA; by_contra hne
      let Ac : Finset (Fin K) := Aᶜ
      have hpos : 0 < inst.rho Ac := Nat.pos_of_ne_zero hne
      rw [rho_eq_finrank_range_G_kerF inst Ac] at hpos
      let φF : (Ac → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2) := Matrix.mulVecLin (inst.subF Ac)
      let φG : (Ac → ZMod 2) →ₗ[ZMod 2] (Fin 1 → ZMod 2) := Matrix.mulVecLin (inst.G.submatrix id Subtype.val)
      have hrk_eq : Module.finrank (ZMod 2) (LinearMap.range (φG.domRestrict (LinearMap.ker φF))) = 1 := by
        have hle := Submodule.finrank_le (LinearMap.range (φG.domRestrict (LinearMap.ker φF)))
        rw [Module.finrank_fin_fun] at hle
        exact le_antisymm hle hpos
      have hsurj : Function.Surjective (φG.domRestrict (LinearMap.ker φF)) := by
        rw [← LinearMap.range_eq_top]
        exact Submodule.eq_top_of_finrank_eq (by rw [hrk_eq, Module.finrank_fin_fun])
      obtain ⟨⟨x, hxF⟩, hxG⟩ := hsurj (fun _ => 1)
      let v : Fin K → ZMod 2 := fun k => if hk : k ∈ Ac then x ⟨k, hk⟩ else 0
      have hvF : inst.F.mulVec v = 0 := by
        ext i; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        rw [← Finset.sum_subset (Finset.subset_univ Ac) (fun k _ hk => by simp [v, hk]),
          ← Finset.sum_coe_sort Ac]
        have h := congrFun hxF i
        simpa [φF, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, v, VLSAInstance.subF] using h
      have hvG : inst.G.mulVec v = fun _ => 1 := by
        ext i; simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.sum_subset (Finset.subset_univ Ac) (fun k _ hk => by simp [v, hk]),
          ← Finset.sum_coe_sort Ac]
        have h := congrFun hxG i
        simpa [φG, LinearMap.domRestrict_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, v] using h
      obtain ⟨u, w, hw⟩ := B.spans_kerF v hvF
      have hu : u = fun _ => 1 := by
        have hG := congrArg inst.G.mulVec hw
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, B.GH1, B.GH2,
          Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, hvG] at hG
        exact hG.symm
      have hv_eq : v = cw (w 0) (w 1) := by
        have hw_eq : w = ![w 0, w 1] := by ext j; fin_cases j <;> rfl
        rw [hw, hu, hcw_eq (w 0) (w 1), ← hw_eq]
      obtain ⟨k, hkA, hcw_ne⟩ := hA (w 0) (w 1)
      have hk_not : k ∉ Ac := fun h => (Finset.mem_compl.mp h) hkA
      have hk0 : v k = 0 := dif_neg hk_not
      rw [hv_eq] at hk0; exact hcw_ne hk0
    intro R ⟨hR0, hRcut⟩
    let bkt : ZMod 2 → ZMod 2 → ZMod 2 → Finset (Fin K) := fun a b1 b2 =>
      Finset.univ.filter fun k => B.H1 k 0 = a ∧ B.H2 k 0 = b1 ∧ B.H2 k 1 = b2
    let bmin : ZMod 2 → ZMod 2 → ZMod 2 → ℝ := fun a b1 b2 => (bkt a b1 b2).fold min (1 : ℝ) R
    have hbmin_le_one : ∀ a b1 b2, bmin a b1 b2 ≤ 1 := by
      intro a b1 b2; have : ∀ S : Finset (Fin K), S.fold min (1 : ℝ) R ≤ 1 := fun S => by
        induction S using Finset.induction with
        | empty => simp
        | insert x s hx ih => rw [Finset.fold_insert hx]; exact min_le_of_right_le ih
      exact this _
    have hbmin_nonneg : ∀ a b1 b2, 0 ≤ bmin a b1 b2 := by
      intro a b1 b2; have : ∀ S : Finset (Fin K), 0 ≤ S.fold min (1 : ℝ) R := fun S => by
        induction S using Finset.induction with
        | empty => norm_num
        | insert x s hx ih => rw [Finset.fold_insert hx]; exact le_min (hR0 x) ih
      exact this _
    have hbmin_le_R : ∀ a b1 b2 k, k ∈ bkt a b1 b2 → bmin a b1 b2 ≤ R k := by
      intro a b1 b2 k hk; have : ∀ S : Finset (Fin K), k ∈ S → S.fold min (1 : ℝ) R ≤ R k := fun S => by
        induction S using Finset.induction with
        | empty => intro h; exact absurd h (Finset.notMem_empty _)
        | insert x s hx ih =>
          intro h; rw [Finset.fold_insert hx]; rcases Finset.mem_insert.mp h with rfl | hks
          · exact min_le_left _ _
          · exact min_le_of_right_le (ih hks)
      exact this _ hk
    have hbmin_att : ∀ a b1 b2, bmin a b1 b2 = 1 ∨ ∃ k ∈ bkt a b1 b2, bmin a b1 b2 = R k := by
      intro a b1 b2; have : ∀ S : Finset (Fin K), S.fold min (1 : ℝ) R = 1 ∨ ∃ k ∈ S, S.fold min (1 : ℝ) R = R k := fun S => by
        induction S using Finset.induction with
        | empty => left; simp
        | insert x s hx ih =>
          rw [Finset.fold_insert hx]; rcases min_cases (R x) (s.fold min (1 : ℝ) R) with ⟨h, _⟩ | ⟨h, _⟩
          · right; exact ⟨x, Finset.mem_insert_self x s, h⟩
          · rcases ih with h1 | ⟨k, hk, h2⟩
            · left; rw [h, h1]
            · right; exact ⟨k, Finset.mem_insert_of_mem hk, h.trans h2⟩
      exact this _
    set x0 := bmin 0 1 0; set x1 := bmin 1 1 0
    set y0 := bmin 0 0 1; set y1 := bmin 1 0 1
    set z0 := bmin 0 1 1; set z1 := bmin 1 1 1
    have hpair : ∀ (a1 b11 b12 a2 b21 b22 : ZMod 2),
        (∀ c1 c2 : ZMod 2, a1 + c1 * b11 + c2 * b12 ≠ 0 ∨ a2 + c1 * b21 + c2 * b22 ≠ 0) →
        1 ≤ bmin a1 b11 b12 + bmin a2 b21 b22 := by
      intro a1 b11 b12 a2 b21 b22 hcov
      rcases hbmin_att a1 b11 b12 with hm1 | ⟨k1, hk1, hm1⟩
      · linarith [hbmin_nonneg a2 b21 b22]
      · rcases hbmin_att a2 b21 b22 with hm2 | ⟨k2, hk2, hm2⟩
        · linarith [hbmin_nonneg a1 b11 b12]
        · have hA : inst.rho ({k1, k2} : Finset (Fin K))ᶜ = 0 := by
            apply hhit; intro c1 c2
            have hk1' := (Finset.mem_filter.mp hk1).2; have hk2' := (Finset.mem_filter.mp hk2).2
            rcases hcov c1 c2 with hc | hc
            · exact ⟨k1, Finset.mem_insert_self _ _, by simpa [cw, hk1'.1, hk1'.2.1, hk1'.2.2] using hc⟩
            · exact ⟨k2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
                by simpa [cw, hk2'.1, hk2'.2.1, hk2'.2.2] using hc⟩
          have hcut := hRcut {k1, k2}; simp only [hA, Nat.cast_one, Nat.cast_zero, sub_zero] at hcut
          by_cases heq : k1 = k2
          · subst heq; simp only [Finset.pair_eq_singleton, Finset.sum_singleton] at hcut
            linarith [hbmin_nonneg a2 b21 b22]
          · rw [Finset.sum_pair heq] at hcut; linarith
    have htriple : ∀ (a1 b11 b12 a2 b21 b22 a3 b31 b32 : ZMod 2),
        (∀ c1 c2 : ZMod 2, a1 + c1 * b11 + c2 * b12 ≠ 0 ∨ a2 + c1 * b21 + c2 * b22 ≠ 0 ∨ a3 + c1 * b31 + c2 * b32 ≠ 0) →
        1 ≤ bmin a1 b11 b12 + bmin a2 b21 b22 + bmin a3 b31 b32 := by
      intro a1 b11 b12 a2 b21 b22 a3 b31 b32 hcov
      rcases hbmin_att a1 b11 b12 with hm1 | ⟨k1, hk1, hm1⟩
      · linarith [hbmin_nonneg a2 b21 b22, hbmin_nonneg a3 b31 b32]
      · rcases hbmin_att a2 b21 b22 with hm2 | ⟨k2, hk2, hm2⟩
        · linarith [hbmin_nonneg a1 b11 b12, hbmin_nonneg a3 b31 b32]
        · rcases hbmin_att a3 b31 b32 with hm3 | ⟨k3, hk3, hm3⟩
          · linarith [hbmin_nonneg a1 b11 b12, hbmin_nonneg a2 b21 b22]
          · have hA : inst.rho ({k1, k2, k3} : Finset (Fin K))ᶜ = 0 := by
              apply hhit; intro c1 c2
              have hk1' := (Finset.mem_filter.mp hk1).2; have hk2' := (Finset.mem_filter.mp hk2).2
              have hk3' := (Finset.mem_filter.mp hk3).2
              rcases hcov c1 c2 with hc | hc | hc
              · exact ⟨k1, by simp, by simpa [cw, hk1'.1, hk1'.2.1, hk1'.2.2] using hc⟩
              · exact ⟨k2, by simp, by simpa [cw, hk2'.1, hk2'.2.1, hk2'.2.2] using hc⟩
              · exact ⟨k3, by simp, by simpa [cw, hk3'.1, hk3'.2.1, hk3'.2.2] using hc⟩
            have hcut := hRcut {k1, k2, k3}; simp only [hA, Nat.cast_one, Nat.cast_zero, sub_zero] at hcut
            have hsum_le : ∑ k ∈ ({k1, k2, k3} : Finset (Fin K)), R k ≤ R k1 + R k2 + R k3 := by
              calc ∑ k ∈ ({k1, k2, k3} : Finset (Fin K)), R k
                  ≤ R k1 + ∑ k ∈ ({k2, k3} : Finset (Fin K)), R k := by
                    by_cases h : k1 ∈ ({k2, k3} : Finset (Fin K))
                    · rw [Finset.insert_eq_of_mem h]; linarith [hR0 k1]
                    · rw [Finset.sum_insert h]
                _ ≤ R k1 + (R k2 + R k3) := by
                    by_cases h : k2 = k3
                    · subst h; simp; linarith [hR0 k2]
                    · rw [Finset.sum_pair h]
                _ = R k1 + R k2 + R k3 := by ring
            linarith
    have hx : 1 ≤ x0 + x1 := hpair 0 1 0 1 1 0 (by decide)
    have hy : 1 ≤ y0 + y1 := hpair 0 0 1 1 0 1 (by decide)
    have hz : 1 ≤ z0 + z1 := hpair 0 1 1 1 1 1 (by decide)
    have h111 : 1 ≤ x1 + y1 + z1 := htriple 1 1 0 1 0 1 1 1 1 (by decide)
    have h001 : 1 ≤ x0 + y0 + z1 := htriple 0 1 0 0 0 1 1 1 1 (by decide)
    have h010 : 1 ≤ x0 + y1 + z0 := htriple 0 1 0 1 0 1 0 1 1 (by decide)
    have h100 : 1 ≤ x1 + y0 + z0 := htriple 1 1 0 0 0 1 0 1 1 (by decide)
    have hstar : ∀ k ∈ bkt 1 0 0, 1 ≤ R k := by
      intro k hk; have hk' := (Finset.mem_filter.mp hk).2
      have hA : inst.rho ({k} : Finset (Fin K))ᶜ = 0 := by
        apply hhit; intro c1 c2
        exact ⟨k, Finset.mem_singleton_self k, by simp [cw, hk'.1, hk'.2.1, hk'.2.2]⟩
      have hcut := hRcut {k}; simp only [hA, Nat.cast_one, Nat.cast_zero, sub_zero, Finset.sum_singleton] at hcut; exact hcut
    let La : ℝ := 1 - x1; let Ua : ℝ := x0
    let Lb : ℝ := 1 - y1; let Ub : ℝ := y0
    let Lc : ℝ := 1 - z1; let Uc : ℝ := z0
    have hLa0 : 0 ≤ La := by dsimp only [La, x1]; linarith [hbmin_le_one 1 1 0]
    have hLb0 : 0 ≤ Lb := by dsimp only [Lb, y1]; linarith [hbmin_le_one 1 0 1]
    have hLc0 : 0 ≤ Lc := by dsimp only [Lc, z1]; linarith [hbmin_le_one 1 1 1]
    have hUa1 : Ua ≤ 1 := hbmin_le_one 0 1 0
    have hUb1 : Ub ≤ 1 := hbmin_le_one 0 0 1
    have hUc1 : Uc ≤ 1 := hbmin_le_one 0 1 1
    let a : ℝ := max La (max (Lb - Uc) (Lc - Ub))
    have ha_bounds : La ≤ a ∧ a ≤ Ua ∧ a ≤ 2 - Lb - Lc ∧ a ≤ Ub + Uc ∧ Lb - Uc ≤ a ∧ Lc - Ub ≤ a := by
      dsimp only [La, Ua, Lb, Ub, Lc, Uc] at *
      refine ⟨le_max_left _ _, max_le (by linarith) (max_le (by linarith) (by linarith)),
        max_le (by linarith) (max_le (by linarith) (by linarith)),
        max_le (by linarith) (max_le (by linarith) (by linarith)),
        le_trans (le_max_left _ _) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_right _ _)⟩
    let b : ℝ := max Lb (max (Lc - a) (a - Uc))
    have hb_bounds : Lb ≤ b ∧ b ≤ Ub ∧ b ≤ 2 - a - Lc ∧ b ≤ a + Uc ∧ Lc - a ≤ b ∧ a - Uc ≤ b := by
      refine ⟨le_max_left _ _, max_le (by linarith) (max_le (by linarith) (by linarith)),
        max_le (by linarith) (max_le (by linarith) (by linarith)),
        max_le (by linarith) (max_le (by linarith) (by linarith)),
        le_trans (le_max_left _ _) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_right _ _)⟩
    let c : ℝ := max Lc (max (a - b) (b - a))
    have hc_bounds : Lc ≤ c ∧ c ≤ Uc ∧ a + b + c ≤ 2 ∧ a - b ≤ c ∧ b - a ≤ c ∧ c ≤ a + b := by
      refine ⟨le_max_left _ _, max_le (by linarith) (max_le (by linarith) (by linarith)),
        by dsimp only [c]; rcases max_cases Lc (max (a - b) (b - a)) with ⟨h, _⟩ | ⟨h, _⟩
           · linarith
           · rcases max_cases (a - b) (b - a) with ⟨h', _⟩ | ⟨h', _⟩ <;> linarith,
        le_trans (le_max_left _ _) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_right _ _),
        max_le (by linarith) (max_le (by linarith) (by linarith))⟩
    let w0 : ℝ := 1 - (a + b + c) / 2; let w1 : ℝ := (a + c - b) / 2
    let w2 : ℝ := (b + c - a) / 2; let w3 : ℝ := (a + b - c) / 2
    let y : Fin K → ℝ :=
      w0 • VLSAInstance.indicatorVec (supp 0 0) + w1 • VLSAInstance.indicatorVec (supp 1 0) +
      w2 • VLSAInstance.indicatorVec (supp 0 1) + w3 • VLSAInstance.indicatorVec (supp 1 1)
    have hy_in : y ∈ convexHull ℝ {v : Fin K → ℝ | ∃ I : Finset (Fin K), inst.rho I = 1 ∧ v = VLSAInstance.indicatorVec I} := by
      let wt : Fin 4 → ℝ := ![w0, w1, w2, w3]
      let vec : Fin 4 → (Fin K → ℝ) :=
        ![VLSAInstance.indicatorVec (supp 0 0), VLSAInstance.indicatorVec (supp 1 0),
          VLSAInstance.indicatorVec (supp 0 1), VLSAInstance.indicatorVec (supp 1 1)]
      have hy_eq : y = ∑ r : Fin 4, wt r • vec r := by rw [Fin.sum_univ_four]; simp [y, wt, vec, add_assoc]
      rw [hy_eq]
      refine (convex_convexHull ℝ _).sum_mem (fun r _ => ?_) ?_ (fun r _ => ?_)
      · fin_cases r
        · change 0 ≤ w0; dsimp only [w0]; linarith [hc_bounds]
        · change 0 ≤ w1; dsimp only [w1]; linarith [hc_bounds]
        · change 0 ≤ w2; dsimp only [w2]; linarith [hc_bounds]
        · change 0 ≤ w3; dsimp only [w3]; linarith [hc_bounds]
      · rw [Fin.sum_univ_four]
        change w0 + w1 + w2 + w3 = 1; dsimp only [w0, w1, w2, w3]; ring
      · fin_cases r
        · exact subset_convexHull ℝ _ ⟨supp 0 0, hrho_supp 0 0, rfl⟩
        · exact subset_convexHull ℝ _ ⟨supp 1 0, hrho_supp 1 0, rfl⟩
        · exact subset_convexHull ℝ _ ⟨supp 0 1, hrho_supp 0 1, rfl⟩
        · exact subset_convexHull ℝ _ ⟨supp 1 1, hrho_supp 1 1, rfl⟩
    refine ⟨y, hy_in, fun k => ?_⟩
    have hcases : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    have hz2_0 : (1 : ZMod 2) + 1 = 0 := by decide
    have hite1 : (if (1 : ZMod 2) ≠ 0 then (1 : ℝ) else 0) = 1 := if_pos (by decide)
    have hite0 : (if (0 : ZMod 2) ≠ 0 then (1 : ℝ) else 0) = 0 := if_neg (by decide)
    rcases hcases (B.H1 k 0) with ha | ha <;>
    rcases hcases (B.H2 k 0) with hb1 | hb1 <;>
    rcases hcases (B.H2 k 1) with hb2 | hb2 <;>
    · have hmem : k ∈ bkt (B.H1 k 0) (B.H2 k 0) (B.H2 k 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, rfl⟩
      simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, VLSAInstance.indicatorVec, supp,
        Finset.mem_filter, Finset.mem_univ, true_and, cw, ha, hb1, hb2,
        zero_mul, one_mul, add_zero, zero_add, hz2_0, hite1, hite0, mul_zero, mul_one]
      try (have hle := hbmin_le_R _ _ _ k (by simpa [ha, hb1, hb2] using hmem);
           dsimp only [w0, w1, w2, w3, x0, x1, y0, y1, z0, z1, La, Ua, Lb, Ub, Lc, Uc] at *;
           linarith [hR0 k])
      try (have hs := hstar k (by simpa [ha, hb1, hb2] using hmem);
           dsimp only [w0, w1, w2, w3]; linarith)
  exact ⟨Set.Subset.antisymm (Set.Subset.trans h3 (Set.Subset.trans h4 h1)) h2,
    Set.Subset.antisymm (Set.Subset.trans h2 (Set.Subset.trans h3 h4)) h1,
    Set.Subset.antisymm (Set.Subset.trans h1 (Set.Subset.trans h2 h3)) h4⟩

end BinaryD2N1

/-! ### Section 6: Appendix Lemma 1 (`lem:padding`) and Theorem 1(b)(iv) Binary `(d = 2, N = 2)` -/

section BinaryD2N2

open Delta4Cert

/-- A triple `(S1, S2, S3)` of subsets of `Fin 4` (identified with `𝔽₂²` via `xor4`) is
sum-free if `(S1 + S2) ∩ S3 = ∅`. -/
def SumFreeTriple (S1 S2 S3 : Finset (Fin 4)) : Prop :=
  ∀ a ∈ S1, ∀ b ∈ S2, xor4 a b ∉ S3

instance (S1 S2 S3 : Finset (Fin 4)) : Decidable (SumFreeTriple S1 S2 S3) := by
  unfold SumFreeTriple; infer_instance

/-- The 60 maximal sum-free triples in `(𝔽₂²)³`: sizes `(1,1,3)`, `(1,3,1)`, `(3,1,1)`, `(2,2,2)`. -/
def MaxSumFreeTriple (S1 S2 S3 : Finset (Fin 4)) : Prop :=
  SumFreeTriple S1 S2 S3 ∧
    ((S1.card = 1 ∧ S2.card = 1 ∧ S3.card = 3) ∨
     (S1.card = 1 ∧ S2.card = 3 ∧ S3.card = 1) ∨
     (S1.card = 3 ∧ S2.card = 1 ∧ S3.card = 1) ∨
     (S1.card = 2 ∧ S2.card = 2 ∧ S3.card = 2))

instance (S1 S2 S3 : Finset (Fin 4)) : Decidable (MaxSumFreeTriple S1 S2 S3) := by
  unfold MaxSumFreeTriple; infer_instance

lemma xor4_comm (a b : Fin 4) : xor4 a b = xor4 b a := by revert a b; decide
lemma xor4_self (a : Fin 4) : xor4 a a = 0 := by revert a; decide
lemma xor4_assoc (a b c : Fin 4) : xor4 (xor4 a b) c = xor4 a (xor4 b c) := by revert a b c; decide
lemma xor4_eq_iff (a b c : Fin 4) : xor4 a b = c ↔ xor4 b c = a := by revert a b c; decide

lemma xor4_cancel_right (a b : Fin 4) : xor4 (xor4 a b) b = a := by revert a b; decide
lemma xor4_cancel_left (a b : Fin 4) : xor4 a (xor4 a b) = b := by revert a b; decide
lemma xor4_inj_right (z : Fin 4) : Function.Injective (fun x : Fin 4 => xor4 x z) := by
  intro x y h; have := congrArg (xor4 · z) h; rwa [xor4_cancel_right, xor4_cancel_right] at this
lemma xor4_inj_left (z : Fin 4) : Function.Injective (fun x : Fin 4 => xor4 z x) := by
  intro x y h; have := congrArg (xor4 z ·) h; rwa [xor4_cancel_left, xor4_cancel_left] at this

/-- Cyclic symmetry of `MaxSumFreeTriple`. -/
lemma maxSumFreeTriple_rot (S1 S2 S3 : Finset (Fin 4))
    (h : MaxSumFreeTriple S1 S2 S3) : MaxSumFreeTriple S2 S3 S1 := by
  refine ⟨fun b hb c hc ha => h.1 _ ha _ hb (by rw [xor4_comm b c, xor4_cancel_right]; exact hc), ?_⟩
  rcases h.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inr (Or.inl ⟨h2, h3, h1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h2, h3, h1⟩))
  · exact Or.inl ⟨h2, h3, h1⟩
  · exact Or.inr (Or.inr (Or.inr ⟨h2, h3, h1⟩))

/-- Characterization of `(2,2,2)` maximal sum-free triples as cosets of a subgroup `{0, v}`. -/
lemma maxSumFree_card2_coset (A1 A2 A3 : Finset (Fin 4)) (hm : MaxSumFreeTriple A1 A2 A3)
    (hc : A1.card = 2) :
    ∃ a1 a2 a3 v : Fin 4, v ≠ 0 ∧ xor4 (xor4 a1 a2) a3 ≠ 0 ∧ xor4 (xor4 a1 a2) a3 ≠ v ∧
      A1 = {a1, xor4 a1 v} ∧ A2 = {a2, xor4 a2 v} ∧ A3 = {a3, xor4 a3 v} := by
  revert A1 A2 A3 hm hc; decide

/-- Characterization of `(3,1,1)` maximal sum-free triples. -/
lemma maxSumFree_card3 (A1 A2 A3 : Finset (Fin 4)) (hm : MaxSumFreeTriple A1 A2 A3)
    (hc : A1.card = 3) :
    ∃ b c : Fin 4, A1 = Finset.univ.erase (xor4 b c) ∧ A2 = {b} ∧ A3 = {c} := by
  revert A1 A2 A3 hm hc; decide

/-- Characterization of `(1,1,3)` and `(1,3,1)` maximal sum-free triples. -/
lemma maxSumFree_card1 (A1 A2 A3 : Finset (Fin 4)) (hm : MaxSumFreeTriple A1 A2 A3)
    (hc : A1.card = 1) :
    ∃ x : Fin 4, A1 = {x} ∧
      ((∃ b : Fin 4, A2 = {b} ∧ A3 = Finset.univ.erase (xor4 x b)) ∨
       (∃ c : Fin 4, A2 = Finset.univ.erase (xor4 x c) ∧ A3 = {c})) := by
  revert A1 A2 A3 hm hc; decide

/-- Every nonempty sum-free triple extends to a maximal sum-free triple. -/
lemma sumFreeTriple_ext_max (S1 S2 S3 : Finset (Fin 4))
    (h1 : S1.Nonempty) (h2 : S2.Nonempty) (h3 : S3.Nonempty) (hsf : SumFreeTriple S1 S2 S3) :
    ∃ T1 T2 T3 : Finset (Fin 4), S1 ⊆ T1 ∧ S2 ⊆ T2 ∧ S3 ⊆ T3 ∧ MaxSumFreeTriple T1 T2 T3 := by
  have h113_ok : ∀ a b : Fin 4, MaxSumFreeTriple {a} {b} (Finset.univ.erase (xor4 a b)) := by decide
  have h131_ok : ∀ a c : Fin 4, MaxSumFreeTriple {a} (Finset.univ.erase (xor4 a c)) {c} := by decide
  have h311_ok : ∀ b c : Fin 4, MaxSumFreeTriple (Finset.univ.erase (xor4 b c)) {b} {c} := by decide
  have h122_ok : ∀ a b1 b2 c1 c2 : Fin 4, b1 ≠ b2 → c1 ≠ c2 →
      SumFreeTriple {a} {b1, b2} {c1, c2} → MaxSumFreeTriple {a, xor4 a (xor4 b1 b2)} {b1, b2} {c1, c2} := by decide
  have h212_ok : ∀ a1 a2 b c1 c2 : Fin 4, a1 ≠ a2 → c1 ≠ c2 →
      SumFreeTriple {a1, a2} {b} {c1, c2} → MaxSumFreeTriple {a1, a2} {b, xor4 b (xor4 a1 a2)} {c1, c2} := by decide
  have h221_ok : ∀ a1 a2 b1 b2 c : Fin 4, a1 ≠ a2 → b1 ≠ b2 →
      SumFreeTriple {a1, a2} {b1, b2} {c} → MaxSumFreeTriple {a1, a2} {b1, b2} {c, xor4 c (xor4 a1 a2)} := by decide
  obtain ⟨a0, ha0⟩ := h1; obtain ⟨b0, hb0⟩ := h2; obtain ⟨c0, hc0⟩ := h3
  have hdisj_card : ∀ (X Y : Finset (Fin 4)) (z : Fin 4), (∀ x ∈ X, xor4 x z ∉ Y) → X.card + Y.card ≤ 4 := by
    intro X Y z hxy
    have hd : Disjoint (X.image (fun x => xor4 x z)) Y :=
      Finset.disjoint_left.mpr fun w hw => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw; exact hxy x hx
    have := Finset.card_le_univ (X.image (fun x => xor4 x z) ∪ Y)
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (xor4_inj_right z), Fintype.card_fin] at this
    exact this
  have h13 := hdisj_card S1 S3 b0 (fun a ha => hsf a ha b0 hb0)
  have h23 := hdisj_card S2 S3 a0 (fun b hb => by rw [xor4_comm]; exact hsf a0 ha0 b hb)
  have h12 := hdisj_card S1 S2 c0 (fun a ha hb => hsf a ha _ hb (by rw [xor4_cancel_left]; exact hc0))
  have hc1_pos : 1 ≤ S1.card := Finset.card_pos.mpr ⟨a0, ha0⟩
  have hc2_pos : 1 ≤ S2.card := Finset.card_pos.mpr ⟨b0, hb0⟩
  have hc3_pos : 1 ≤ S3.card := Finset.card_pos.mpr ⟨c0, hc0⟩
  by_cases h11 : S1.card = 1 ∧ S2.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h11.1
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp h11.2
    exact ⟨{a}, {b}, Finset.univ.erase (xor4 a b), Finset.Subset.rfl, Finset.Subset.rfl,
      fun c hc => Finset.mem_erase.mpr ⟨fun h => hsf a (Finset.mem_singleton_self a) b (Finset.mem_singleton_self b) (h ▸ hc), Finset.mem_univ c⟩,
      h113_ok a b⟩
  · by_cases h13' : S1.card = 1 ∧ S3.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h13'.1
      obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp h13'.2
      exact ⟨{a}, Finset.univ.erase (xor4 a c), {c}, Finset.Subset.rfl,
        fun b hb => Finset.mem_erase.mpr ⟨fun h => hsf a (Finset.mem_singleton_self a) b hb
          (by rw [h, xor4_cancel_left]; exact Finset.mem_singleton_self c), Finset.mem_univ b⟩,
        Finset.Subset.rfl, h131_ok a c⟩
    · by_cases h23' : S2.card = 1 ∧ S3.card = 1
      · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp h23'.1
        obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp h23'.2
        exact ⟨Finset.univ.erase (xor4 b c), {b}, {c},
          fun a ha => Finset.mem_erase.mpr ⟨fun h => hsf a ha b (Finset.mem_singleton_self b)
            (by rw [h, xor4_comm b c, xor4_cancel_right]; exact Finset.mem_singleton_self c), Finset.mem_univ a⟩,
          Finset.Subset.rfl, Finset.Subset.rfl, h311_ok b c⟩
      · by_cases hc1 : S1.card = 1
        · have hc2 : S2.card = 2 := by omega
          have hc3 : S3.card = 2 := by omega
          obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
          obtain ⟨b1, b2, hb12, rfl⟩ := Finset.card_eq_two.mp hc2
          obtain ⟨c1, c2, hc12, rfl⟩ := Finset.card_eq_two.mp hc3
          exact ⟨{a, xor4 a (xor4 b1 b2)}, {b1, b2}, {c1, c2},
            Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _), Finset.Subset.rfl, Finset.Subset.rfl,
            h122_ok a b1 b2 c1 c2 hb12 hc12 hsf⟩
        · by_cases hc2 : S2.card = 1
          · have hc1' : S1.card = 2 := by omega
            have hc3 : S3.card = 2 := by omega
            obtain ⟨a1, a2, ha12, rfl⟩ := Finset.card_eq_two.mp hc1'
            obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hc2
            obtain ⟨c1, c2, hc12, rfl⟩ := Finset.card_eq_two.mp hc3
            exact ⟨{a1, a2}, {b, xor4 b (xor4 a1 a2)}, {c1, c2}, Finset.Subset.rfl,
              Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _), Finset.Subset.rfl,
              h212_ok a1 a2 b c1 c2 ha12 hc12 hsf⟩
          · by_cases hc3 : S3.card = 1
            · have hc1' : S1.card = 2 := by omega
              have hc2' : S2.card = 2 := by omega
              obtain ⟨a1, a2, ha12, rfl⟩ := Finset.card_eq_two.mp hc1'
              obtain ⟨b1, b2, hb12, rfl⟩ := Finset.card_eq_two.mp hc2'
              obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hc3
              exact ⟨{a1, a2}, {b1, b2}, {c, xor4 c (xor4 a1 a2)}, Finset.Subset.rfl, Finset.Subset.rfl,
                Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _),
                h221_ok a1 a2 b1 b2 c ha12 hb12 hsf⟩
            · exact ⟨S1, S2, S3, Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl,
                ⟨hsf, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩⟩

set_option maxHeartbeats 800000 in
/-- **Appendix Lemma 1 (Part 1, Slack-Coordinate Lemma):**
If `d = (d₁, d₂, d₃) ∈ [0,1]¹²` satisfies `∑ d₁ < 1`, `∑ d₂ ≤ 1`, `∑ d₃ ≤ 1`, and
`d₁(S₁) + d₂(S₂) + d₃(S₃) ≤ 2` for all 60 maximal sum-free triples, then some `x ∈ Fin 4`
belongs to no tight maximal sum-free triple. -/
theorem lem_padding_slack (d1 d2 d3 : Fin 4 → ℝ)
    (h01 : ∀ a, 0 ≤ d1 a) (h02 : ∀ b, 0 ≤ d2 b) (h03 : ∀ c, 0 ≤ d3 c)
    (hs1 : ∑ a : Fin 4, d1 a < 1) (hs2 : ∑ b : Fin 4, d2 b ≤ 1) (hs3 : ∑ c : Fin 4, d3 c ≤ 1)
    (h60 : ∀ S1 S2 S3 : Finset (Fin 4), MaxSumFreeTriple S1 S2 S3 →
      (∑ a ∈ S1, d1 a) + (∑ b ∈ S2, d2 b) + (∑ c ∈ S3, d3 c) ≤ 2) :
    ∃ x : Fin 4, ∀ S1 S2 S3 : Finset (Fin 4), MaxSumFreeTriple S1 S2 S3 → x ∈ S1 →
      (∑ a ∈ S1, d1 a) + (∑ b ∈ S2, d2 b) + (∑ c ∈ S3, d3 c) < 2 := by
  classical
  have hsub1 : ∀ S : Finset (Fin 4), ∑ a ∈ S, d1 a ≤ ∑ a : Fin 4, d1 a :=
    fun S => Finset.sum_le_univ_sum_of_nonneg h01
  have hsub2 : ∀ S : Finset (Fin 4), ∑ b ∈ S, d2 b ≤ 1 :=
    fun S => (Finset.sum_le_univ_sum_of_nonneg h02).trans hs2
  have hsub3 : ∀ S : Finset (Fin 4), ∑ c ∈ S, d3 c ≤ 1 :=
    fun S => (Finset.sum_le_univ_sum_of_nonneg h03).trans hs3
  have hsum_union_inter : ∀ (f : Fin 4 → ℝ) (A B : Finset (Fin 4)),
      (∑ x ∈ A, f x) + (∑ x ∈ B, f x) = (∑ x ∈ A ∪ B, f x) + (∑ x ∈ A ∩ B, f x) :=
    fun f A B => (Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)).symm
  have hsf_le2 : ∀ S1 S2 S3 : Finset (Fin 4), SumFreeTriple S1 S2 S3 →
      (∑ a ∈ S1, d1 a) + (∑ b ∈ S2, d2 b) + (∑ c ∈ S3, d3 c) ≤ 2 := by
    intro S1 S2 S3 hsf
    by_cases h1 : S1.Nonempty
    · by_cases h2 : S2.Nonempty
      · by_cases h3 : S3.Nonempty
        · obtain ⟨T1, T2, T3, s1, s2, s3, hmax⟩ := sumFreeTriple_ext_max S1 S2 S3 h1 h2 h3 hsf
          have := h60 T1 T2 T3 hmax
          have l1 := Finset.sum_le_sum_of_subset_of_nonneg s1 (fun a _ _ => h01 a)
          have l2 := Finset.sum_le_sum_of_subset_of_nonneg s2 (fun b _ _ => h02 b)
          have l3 := Finset.sum_le_sum_of_subset_of_nonneg s3 (fun c _ _ => h03 c)
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty.mp h3, Finset.sum_empty]; linarith [hsub1 S1, hsub2 S2]
      · rw [Finset.not_nonempty_iff_eq_empty.mp h2, Finset.sum_empty]; linarith [hsub1 S1, hsub3 S3]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h1, Finset.sum_empty]; linarith [hsub2 S2, hsub3 S3]
  by_contra hno
  push_neg at hno
  have hall : ∀ x : Fin 4, ∃ S1 S2 S3 : Finset (Fin 4), MaxSumFreeTriple S1 S2 S3 ∧ x ∈ S1 ∧
      (∑ a ∈ S1, d1 a) + (∑ b ∈ S2, d2 b) + (∑ c ∈ S3, d3 c) = 2 := by
    intro x; obtain ⟨S1, S2, S3, hm, hx, hge⟩ := hno x
    exact ⟨S1, S2, S3, hm, hx, le_antisymm (h60 S1 S2 S3 hm) hge⟩
  -- Key helper: two tight triples whose `S1`-sets cover `Fin 4` give a contradiction!
  -- Direct 3-case proof (disjoint, `(3,2)`, `(3,3)`), zero 6-Finset `decide`!
  have hno_pair : ∀ (S1 S2 S3 T1 T2 T3 : Finset (Fin 4)),
      MaxSumFreeTriple S1 S2 S3 → MaxSumFreeTriple T1 T2 T3 →
      S1 ∪ T1 = Finset.univ →
      (∑ a ∈ S1, d1 a) + (∑ b ∈ S2, d2 b) + (∑ c ∈ S3, d3 c) = 2 →
      (∑ a ∈ T1, d1 a) + (∑ b ∈ T2, d2 b) + (∑ c ∈ T3, d3 c) = 2 → False := by
    intro S1 S2 S3 T1 T2 T3 hS hT hcov heqS heqT
    have h1 := hsum_union_inter d1 S1 T1; rw [hcov] at h1
    have h2 := hsum_union_inter d2 S2 T2
    have h3 := hsum_union_inter d3 S3 T3
    -- First handle `S1 ∩ T1 = ∅`
    by_cases hdisj : S1 ∩ T1 = ∅
    · rw [hdisj, Finset.sum_empty, add_zero] at h1
      -- Forces `S2 ∩ T2 ≠ ∅` AND `S3 ∩ T3 ≠ ∅`
      have h2ne : (S2 ∩ T2).Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty, add_zero] at h2
        linarith [hsub2 (S2 ∪ T2), hsub3 (S3 ∪ T3), hsub3 (S3 ∩ T3)]
      have h3ne : (S3 ∩ T3).Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty, add_zero] at h3
        linarith [hsub2 (S2 ∪ T2), hsub2 (S2 ∩ T2), hsub3 (S3 ∪ T3)]
      obtain ⟨b0, hb0⟩ := h2ne
      obtain ⟨c0, hc0⟩ := h3ne
      have ha0 : xor4 b0 c0 ∈ Finset.univ := Finset.mem_univ _
      rw [← hcov, Finset.mem_union] at ha0
      rcases ha0 with haS | haT
      · exact hS.1 (xor4 b0 c0) haS b0 (Finset.mem_inter.mp hb0).1 (by
          rw [xor4_comm b0 c0, xor4_cancel_right]; exact (Finset.mem_inter.mp hc0).1)
      · exact hT.1 (xor4 b0 c0) haT b0 (Finset.mem_inter.mp hb0).2 (by
          rw [xor4_comm b0 c0, xor4_cancel_right]; exact (Finset.mem_inter.mp hc0).2)
    · -- `S1 ∩ T1 ≠ ∅` and `S1 ∪ T1 = univ`: at least one of `S1, T1` has card 3!
      have hcard_sum : S1.card + T1.card ≥ 5 := by
        have h1' := Finset.card_union_add_card_inter S1 T1
        rw [hcov, Finset.card_univ, Fintype.card_fin] at h1'
        have hpos : 1 ≤ (S1 ∩ T1).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hdisj)
        omega
      have hle3S : S1.card ≤ 3 := by
        rcases hS.2 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
      have hle3T : T1.card ≤ 3 := by
        rcases hT.2 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
      -- Helper for the WLOG case `S1.card = 3`:
      have h3any : ∀ (A1 A2 A3 B1 B2 B3 : Finset (Fin 4)),
          MaxSumFreeTriple A1 A2 A3 → MaxSumFreeTriple B1 B2 B3 →
          A1.card = 3 → A1 ∪ B1 = Finset.univ →
          (∑ a ∈ A1, d1 a) + (∑ b ∈ A2, d2 b) + (∑ c ∈ A3, d3 c) = 2 →
          (∑ a ∈ B1, d1 a) + (∑ b ∈ B2, d2 b) + (∑ c ∈ B3, d3 c) = 2 → False := by
        intro A1 A2 A3 B1 B2 B3 hA hB hcA hcov' heqA heqB
        obtain ⟨b0, c0, rfl, rfl, rfl⟩ := maxSumFree_card3 A1 A2 A3 hA hcA
        have h1' := hsum_union_inter d1 (Finset.univ.erase (xor4 b0 c0)) B1; rw [hcov'] at h1'
        have h2' := hsum_union_inter d2 {b0} B2
        have h3' := hsum_union_inter d3 {c0} B3
        -- Not both `b0 ∈ B2` and `c0 ∈ B3` (since `xor4 b0 c0 ∈ B1`!)
        have ha0_in : xor4 b0 c0 ∈ B1 := by
          have : xor4 b0 c0 ∈ Finset.univ.erase (xor4 b0 c0) ∪ B1 := hcov'.symm ▸ Finset.mem_univ _
          exact (Finset.mem_union.mp this).resolve_left (Finset.notMem_erase _ _)
        have hnotboth : ¬(b0 ∈ B2 ∧ c0 ∈ B3) := fun ⟨hb, hc⟩ =>
          hB.1 (xor4 b0 c0) ha0_in b0 hb (by rw [xor4_comm b0 c0, xor4_cancel_right]; exact hc)
        by_cases hb : b0 ∈ B2
        · have hc : c0 ∉ B3 := fun hc => hnotboth ⟨hb, hc⟩
          -- `((univ.erase (b0+c0)) ∩ B1, {b0}, {c0} ∪ B3)` is sum-free!
          have hsf : SumFreeTriple (Finset.univ.erase (xor4 b0 c0) ∩ B1) {b0} ({c0} ∪ B3) := by
            intro a ha b' hb' hmem
            rw [Finset.mem_singleton.mp hb'] at hmem
            have ha1 := (Finset.mem_inter.mp ha).1
            have ha2 := (Finset.mem_inter.mp ha).2
            rcases Finset.mem_union.mp hmem with hc' | hB3
            · rw [Finset.mem_singleton] at hc'
              exact (Finset.mem_erase.mp ha1).1 ((xor4_eq_iff a b0 c0).mp hc').symm
            · exact hB.1 a ha2 b0 hb hB3
          have hle := hsf_le2 _ _ _ hsf
          have hinter2 : ({b0} : Finset (Fin 4)) ∩ B2 = {b0} := Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hb)
          have hinter3 : ({c0} : Finset (Fin 4)) ∩ B3 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_left.mpr hc)
          rw [hinter2] at h2'; rw [hinter3, Finset.sum_empty, add_zero] at h3'
          linarith [hsub2 ({b0} ∪ B2)]
        · by_cases hc : c0 ∈ B3
          · -- Symmetric: `((univ.erase (b0+c0)) ∩ B1, {b0} ∪ B2, {c0})` is sum-free!
            have hsf : SumFreeTriple (Finset.univ.erase (xor4 b0 c0) ∩ B1) ({b0} ∪ B2) {c0} := by
              intro a ha b' hb' hmem
              rw [Finset.mem_singleton] at hmem
              have ha1 := (Finset.mem_inter.mp ha).1
              have ha2 := (Finset.mem_inter.mp ha).2
              rcases Finset.mem_union.mp hb' with hb'' | hB2
              · rw [Finset.mem_singleton.mp hb''] at hmem
                exact (Finset.mem_erase.mp ha1).1 ((xor4_eq_iff a b0 c0).mp hmem).symm
              · exact hB.1 a ha2 b' hB2 (hmem ▸ hc)
            have hle := hsf_le2 _ _ _ hsf
            have hinter2 : ({b0} : Finset (Fin 4)) ∩ B2 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_left.mpr hb)
            have hinter3 : ({c0} : Finset (Fin 4)) ∩ B3 = {c0} := Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hc)
            rw [hinter2, Finset.sum_empty, add_zero] at h2'; rw [hinter3] at h3'
            linarith [hsub3 ({c0} ∪ B3)]
          · -- Neither `b0 ∈ B2` nor `c0 ∈ B3`: `4 = sum d1 + d1(inter) + d2(union) + d3(union) < 1 + 1 + 1 + 1 = 4`!
            have hinter2 : ({b0} : Finset (Fin 4)) ∩ B2 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_left.mpr hb)
            have hinter3 : ({c0} : Finset (Fin 4)) ∩ B3 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_left.mpr hc)
            rw [hinter2, Finset.sum_empty, add_zero] at h2'
            rw [hinter3, Finset.sum_empty, add_zero] at h3'
            linarith [hsub1 (Finset.univ.erase (xor4 b0 c0) ∩ B1), hsub2 ({b0} ∪ B2), hsub3 ({c0} ∪ B3)]
      by_cases hS3 : S1.card = 3
      · exact h3any S1 S2 S3 T1 T2 T3 hS hT hS3 hcov heqS heqT
      · have hT3 : T1.card = 3 := by omega
        exact h3any T1 T2 T3 S1 S2 S3 hT hS hT3 (by rw [Finset.union_comm]; exact hcov) heqT heqS
  -- Consequence 1: no tight triple has `|S1| = 3`!
  have hno_card3 : ∀ S1 S2 S3 : Finset (Fin 4), MaxSumFreeTriple S1 S2 S3 → S1.card = 3 →
      (∑ a ∈ S1, d1 a) + (∑ b ∈ S2, d2 b) + (∑ c ∈ S3, d3 c) = 2 → False := by
    intro S1 S2 S3 hS hc3 heqS
    have hex : ∃ x : Fin 4, x ∉ S1 := by
      by_contra h; push_neg at h
      have : S1 = Finset.univ := Finset.eq_univ_iff_forall.mpr h
      rw [this, Finset.card_univ, Fintype.card_fin] at hc3; omega
    obtain ⟨x, hx⟩ := hex
    obtain ⟨T1, T2, T3, hT, hxT, heqT⟩ := hall x
    have hcov : S1 ∪ T1 = Finset.univ := by
      apply Finset.eq_univ_of_card
      have hsub : S1 ⊂ S1 ∪ T1 := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_union_left, fun h => hx (h ▸ Finset.mem_union_right _ hxT)⟩
      have hlt := Finset.card_lt_card hsub
      have hle := Finset.card_le_univ (S1 ∪ T1)
      rw [Fintype.card_fin] at hle ⊢; omega
    exact hno_pair S1 S2 S3 T1 T2 T3 hS hT hcov heqS heqT
  -- Consequence 2: no two tight `(2,2,2)` triples have disjoint `S1`-sets!
  have hno_disj2 : ∀ S1 S2 S3 T1 T2 T3 : Finset (Fin 4),
      MaxSumFreeTriple S1 S2 S3 → MaxSumFreeTriple T1 T2 T3 →
      S1.card = 2 → T1.card = 2 → Disjoint S1 T1 →
      (∑ a ∈ S1, d1 a) + (∑ b ∈ S2, d2 b) + (∑ c ∈ S3, d3 c) = 2 →
      (∑ a ∈ T1, d1 a) + (∑ b ∈ T2, d2 b) + (∑ c ∈ T3, d3 c) = 2 → False := by
    intro S1 S2 S3 T1 T2 T3 hS hT hcS hcT hdisj heqS heqT
    have hcov : S1 ∪ T1 = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint hdisj, hcS, hcT, Fintype.card_fin]
    exact hno_pair S1 S2 S3 T1 T2 T3 hS hT hcov heqS heqT
  -- Any two tight `(1,1,3)` triples at `x ≠ y` share the same `b` (and symmetrically for `(1,3,1)`).
  have h113_same_b : ∀ x y bx by_ : Fin 4, x ≠ y → 1 ≤ d1 x + d2 bx → 1 ≤ d1 y + d2 by_ → bx = by_ := by
    intro x y bx by_ hxy hx hy; by_contra hne
    have h1 : d1 x + d1 y ≤ ∑ a : Fin 4, d1 a := by
      have := Finset.sum_le_univ_sum_of_nonneg (s := ({x, y} : Finset (Fin 4))) h01; rwa [Finset.sum_pair hxy] at this
    have h2 : d2 bx + d2 by_ ≤ ∑ b : Fin 4, d2 b := by
      have := Finset.sum_le_univ_sum_of_nonneg (s := ({bx, by_} : Finset (Fin 4))) h02; rwa [Finset.sum_pair hne] at this
    linarith
  have h131_same_c : ∀ x y cx cy : Fin 4, x ≠ y → 1 ≤ d1 x + d3 cx → 1 ≤ d1 y + d3 cy → cx = cy := by
    intro x y cx cy hxy hx hy; by_contra hne
    have h1 : d1 x + d1 y ≤ ∑ a : Fin 4, d1 a := by
      have := Finset.sum_le_univ_sum_of_nonneg (s := ({x, y} : Finset (Fin 4))) h01; rwa [Finset.sum_pair hxy] at this
    have h3 : d3 cx + d3 cy ≤ ∑ c : Fin 4, d3 c := by
      have := Finset.sum_le_univ_sum_of_nonneg (s := ({cx, cy} : Finset (Fin 4))) h03; rwa [Finset.sum_pair hne] at this
    linarith
  have hmix : ∀ x y b c : Fin 4, x ≠ y →
      d1 x + d2 b + (∑ z ∈ Finset.univ.erase (xor4 x b), d3 z) = 2 →
      d1 y + (∑ z ∈ Finset.univ.erase (xor4 y c), d2 z) + d3 c = 2 →
      d1 x + d2 b = 1 ∧ d1 y + d3 c = 1 ∧ b ≠ xor4 y c ∧ c ≠ xor4 x b := by
    intro x y b c hxy hx hy
    have hge1 : 1 ≤ d1 x + d2 b := by linarith [hsub3 (Finset.univ.erase (xor4 x b))]
    have hge2 : 1 ≤ d1 y + d3 c := by linarith [hsub2 (Finset.univ.erase (xor4 y c))]
    have h1pair : d1 x + d1 y ≤ ∑ a : Fin 4, d1 a := by
      have := Finset.sum_le_univ_sum_of_nonneg (s := ({x, y} : Finset (Fin 4))) h01; rwa [Finset.sum_pair hxy] at this
    have hne1 : b ≠ xor4 y c := by
      intro heq
      have h2sum : d2 b + ∑ z ∈ Finset.univ.erase (xor4 y c), d2 z = ∑ z : Fin 4, d2 z := by
        rw [heq]; exact Finset.add_sum_erase _ _ (Finset.mem_univ _)
      linarith [hsub3 (Finset.univ.erase (xor4 x b)), show d3 c ≤ 1 from by simpa using hsub3 {c}]
    have hne2 : c ≠ xor4 x b := by
      intro heq
      have h3sum : d3 c + ∑ z ∈ Finset.univ.erase (xor4 x b), d3 z = ∑ z : Fin 4, d3 z := by
        rw [heq]; exact Finset.add_sum_erase _ _ (Finset.mem_univ _)
      linarith [hsub2 (Finset.univ.erase (xor4 y c)), show d2 b ≤ 1 from by simpa using hsub2 {b}]
    have hsf : SumFreeTriple {x, y} {b} {c} := by
      intro a ha b' hb' hc'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb' hc'
      rw [hb'] at hc'
      rcases ha with rfl | rfl
      · exact hne2 hc'.symm
      · exact hne1 (by rw [← hc', xor4_cancel_left])
    have hle2 := hsf_le2 {x, y} {b} {c} hsf
    simp only [Finset.sum_pair hxy, Finset.sum_singleton] at hle2
    exact ⟨by linarith, by linarith, hne1, hne2⟩
  let P2 : Finset (Fin 4) → Prop := fun S1 =>
    S1.card = 2 ∧ ∃ S2 S3 : Finset (Fin 4), MaxSumFreeTriple S1 S2 S3 ∧
      (∑ a ∈ S1, d1 a) + (∑ b ∈ S2, d2 b) + (∑ c ∈ S3, d3 c) = 2
  obtain ⟨U2, hU2_def⟩ : ∃ U2 : Finset (Finset (Fin 4)), ∀ S, S ∈ U2 ↔ P2 S :=
    ⟨Finset.univ.filter P2, fun S => by simp⟩
  let E2 : Finset (Fin 4) := U2.biUnion id
  have hnotE2 : ∀ x : Fin 4, x ∉ E2 →
      (∃ b : Fin 4, d1 x + d2 b + (∑ c ∈ Finset.univ.erase (xor4 x b), d3 c) = 2) ∨
      (∃ c : Fin 4, d1 x + (∑ b ∈ Finset.univ.erase (xor4 x c), d2 b) + d3 c = 2) := by
    intro x hx
    obtain ⟨S1, S2, S3, hmax, hx1, heq⟩ := hall x
    rcases hmax.2 with ⟨hc1, _, _⟩ | ⟨hc1, _, _⟩ | ⟨hc3, _, _⟩ | ⟨hc2, _, _⟩
    · obtain ⟨x', rfl, ⟨b, rfl, rfl⟩ | ⟨c, rfl, rfl⟩⟩ := maxSumFree_card1 S1 S2 S3 hmax hc1
      · have rfl' : x = x' := Finset.mem_singleton.mp hx1; subst rfl'
        simp only [Finset.sum_singleton] at heq; exact Or.inl ⟨b, heq⟩
      · have rfl' : x = x' := Finset.mem_singleton.mp hx1; subst rfl'
        simp only [Finset.sum_singleton] at heq; exact Or.inr ⟨c, heq⟩
    · obtain ⟨x', rfl, ⟨b, rfl, rfl⟩ | ⟨c, rfl, rfl⟩⟩ := maxSumFree_card1 S1 S2 S3 hmax hc1
      · have rfl' : x = x' := Finset.mem_singleton.mp hx1; subst rfl'
        simp only [Finset.sum_singleton] at heq; exact Or.inl ⟨b, heq⟩
      · have rfl' : x = x' := Finset.mem_singleton.mp hx1; subst rfl'
        simp only [Finset.sum_singleton] at heq; exact Or.inr ⟨c, heq⟩
    · exact absurd heq (hno_card3 S1 S2 S3 hmax hc3)
    · exfalso; apply hx
      exact Finset.mem_biUnion.mpr ⟨S1, (hU2_def S1).mpr ⟨hc2, S2, S3, hmax, heq⟩, hx1⟩
  have hU2_ndisj : ∀ S1 ∈ U2, ∀ T1 ∈ U2, ¬ Disjoint S1 T1 := by
    intro S1 hS1 T1 hT1 hdisj
    obtain ⟨hcS, S2, S3, hmS, heqS⟩ := (hU2_def S1).mp hS1
    obtain ⟨hcT, T2, T3, hmT, heqT⟩ := (hU2_def T1).mp hT1
    exact hno_disj2 S1 S2 S3 T1 T2 T3 hmS hmT hcS hcT hdisj heqS heqT
  have hU2_cases :
      (E2 = ∅) ∨
      (∃ S1 ∈ U2, E2 = S1) ∨
      (∃ S1 ∈ U2, ∃ T1 ∈ U2, ∃ a3 : Fin 4, S1 ≠ T1 ∧ a3 ∉ E2 ∧ (S1 ∪ T1) = Finset.univ.erase a3) ∨
      (∃ S1 ∈ U2, ∃ T1 ∈ U2, ∃ W1 ∈ U2, ∃ a0 : Fin 4,
        S1 ≠ T1 ∧ S1 ≠ W1 ∧ T1 ≠ W1 ∧ a0 ∈ S1 ∧ a0 ∈ T1 ∧ a0 ∈ W1) := by
    have hgen : ∀ (F : Finset (Finset (Fin 4))),
        (∀ S ∈ F, S.card = 2) → (∀ S ∈ F, ∀ T ∈ F, ¬ Disjoint S T) →
        let E := F.biUnion id
        (E = ∅) ∨
        (∃ S1 ∈ F, E = S1) ∨
        (∃ S1 ∈ F, ∃ T1 ∈ F, ∃ a3 : Fin 4, S1 ≠ T1 ∧ a3 ∉ E ∧ (S1 ∪ T1) = Finset.univ.erase a3) ∨
        (∃ S1 ∈ F, ∃ T1 ∈ F, ∃ W1 ∈ F, ∃ a0 : Fin 4,
          S1 ≠ T1 ∧ S1 ≠ W1 ∧ T1 ≠ W1 ∧ a0 ∈ S1 ∧ a0 ∈ T1 ∧ a0 ∈ W1) := by
      intro F hcard_all hnd E
      by_cases hE0 : E = ∅
      · exact Or.inl hE0
      · by_cases hE4 : E = Finset.univ
        · right; right; right
          obtain ⟨S1, hS1⟩ : F.Nonempty := by
            by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; exact hE0 (by simp [E, h])
          have hS1c : S1.card = 2 := hcard_all S1 hS1
          have hcomp : (Finset.univ \ S1).card = 2 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS1c]
          obtain ⟨x, y, hxy, hS1c_eq⟩ := Finset.card_eq_two.mp hcomp
          have hxE : x ∈ F.biUnion id := by change x ∈ E; rw [hE4]; exact Finset.mem_univ x
          have hyE : y ∈ F.biUnion id := by change y ∈ E; rw [hE4]; exact Finset.mem_univ y
          obtain ⟨T1, hT1, hxT1⟩ := Finset.mem_biUnion.mp hxE
          obtain ⟨W1, hW1, hyW1⟩ := Finset.mem_biUnion.mp hyE
          dsimp only [id_eq] at hxT1 hyW1
          have hxS1 : x ∉ S1 := by
            have : x ∈ Finset.univ \ S1 := by rw [hS1c_eq]; simp
            exact (Finset.mem_sdiff.mp this).2
          have hyS1 : y ∉ S1 := by
            have : y ∈ Finset.univ \ S1 := by rw [hS1c_eq]; simp
            exact (Finset.mem_sdiff.mp this).2
          have hST : S1 ≠ T1 := fun h => hxS1 (h ▸ hxT1)
          have hSW : S1 ≠ W1 := fun h => hyS1 (h ▸ hyW1)
          have hTW_ne : T1 ≠ W1 := by
            intro h; subst h
            have hT1_eq : T1 = {x, y} := (Finset.eq_of_subset_of_card_le
              (Finset.insert_subset hxT1 (Finset.singleton_subset_iff.mpr hyW1))
              (by rw [hcard_all T1 hT1, Finset.card_pair hxy])).symm
            exact hnd S1 hS1 T1 hT1 (by rw [hT1_eq, ← hS1c_eq]; exact disjoint_sdiff_self_right)
          obtain ⟨a0, ha0S, ha0T⟩ := Finset.not_disjoint_iff.mp (hnd S1 hS1 T1 hT1)
          obtain ⟨b0, hb0S, hb0W⟩ := Finset.not_disjoint_iff.mp (hnd S1 hS1 W1 hW1)
          have hT1_eq : T1 = {x, a0} := (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset hxT1 (Finset.singleton_subset_iff.mpr ha0T))
            (by rw [hcard_all T1 hT1, Finset.card_pair (fun h => hxS1 (by subst h; exact ha0S))])).symm
          have hW1_eq : W1 = {y, b0} := (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset hyW1 (Finset.singleton_subset_iff.mpr hb0W))
            (by rw [hcard_all W1 hW1, Finset.card_pair (fun h => hyS1 (by subst h; exact hb0S))])).symm
          obtain ⟨z, hzT, hzW⟩ := Finset.not_disjoint_iff.mp (hnd T1 hT1 W1 hW1)
          have hzT' : z = x ∨ z = a0 := by rw [hT1_eq, Finset.mem_insert, Finset.mem_singleton] at hzT; exact hzT
          have hzW' : z = y ∨ z = b0 := by rw [hW1_eq, Finset.mem_insert, Finset.mem_singleton] at hzW; exact hzW
          have hab : a0 = b0 := by
            rcases hzT' with rfl | rfl <;> rcases hzW' with h1 | h2
            · exact absurd h1 hxy
            · exact absurd (by subst h2; exact hb0S) hxS1
            · exact absurd (by subst h1; exact ha0S) hyS1
            · exact h2
          exact ⟨S1, hS1, T1, hT1, W1, hW1, a0, hST, hSW, hTW_ne, ha0S, ha0T, hab ▸ hb0W⟩
        · obtain ⟨S1, hS1⟩ : F.Nonempty := by
            by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; exact hE0 (by simp [E, h])
          by_cases huniq : ∀ T1 ∈ F, T1 = S1
          · right; left; refine ⟨S1, hS1, ?_⟩
            ext x; simp only [E, Finset.mem_biUnion, id_eq]
            exact ⟨fun ⟨T1, hT1, hx⟩ => huniq T1 hT1 ▸ hx, fun hx => ⟨S1, hS1, hx⟩⟩
          · push_neg at huniq; obtain ⟨T1, hT1, hne⟩ := huniq
            right; right; left
            obtain ⟨a3, ha3⟩ : ∃ a3 : Fin 4, a3 ∉ E := by
              by_contra h; push_neg at h; exact hE4 (Finset.eq_univ_iff_forall.mpr h)
            refine ⟨S1, hS1, T1, hT1, a3, hne.symm, ha3, ?_⟩
            have hsub : S1 ∪ T1 ⊆ Finset.univ.erase a3 := by
              intro x hx; rw [Finset.mem_erase]
              refine ⟨fun h => ha3 (h ▸ Finset.mem_biUnion.mpr ?_), Finset.mem_univ x⟩
              rcases Finset.mem_union.mp hx with h1 | h2
              · exact ⟨S1, hS1, h1⟩
              · exact ⟨T1, hT1, h2⟩
            have hcard3 : (S1 ∪ T1).card = 3 := by
              have hle3 : (S1 ∪ T1).card ≤ 3 := by
                have := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this; exact this
              have hint_ge1 : 1 ≤ (S1 ∩ T1).card :=
                Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp (hnd S1 hS1 T1 hT1))
              have hint_le1 : (S1 ∩ T1).card ≤ 1 := by
                by_contra hgt; push_neg at hgt
                have hS1_eq : S1 ∩ T1 = S1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcard_all S1 hS1]; omega)
                have hT1_eq : S1 ∩ T1 = T1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hcard_all T1 hT1]; omega)
                exact hne (hT1_eq.symm.trans hS1_eq)
              have := Finset.card_union_add_card_inter S1 T1
              rw [hcard_all S1 hS1, hcard_all T1 hT1] at this; omega
            exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, hcard3])
    exact hgen U2 (fun S hS => ((hU2_def S).mp hS).1) hU2_ndisj
  rcases hU2_cases with hE0 | ⟨S1, hS1, hE_eq⟩ | ⟨S1, hS1, T1, hT1, a3, hST, ha3, hcov3⟩ | ⟨S1, hS1, T1, hT1, W1, hW1, a0, hST, hSW, hTW, ha0S, ha0T, ha0W⟩
  · -- Case 1: `(1,1,1,1)`
    have h1all : ∀ x : Fin 4,
        (∃ b : Fin 4, d1 x + d2 b + (∑ c ∈ Finset.univ.erase (xor4 x b), d3 c) = 2) ∨
        (∃ c : Fin 4, d1 x + (∑ b ∈ Finset.univ.erase (xor4 x c), d2 b) + d3 c = 2) :=
      fun x => hnotE2 x (by simp [hE0])
    by_cases hA : ∀ x : Fin 4, ∃ b : Fin 4, d1 x + d2 b + (∑ c ∈ Finset.univ.erase (xor4 x b), d3 c) = 2
    · obtain ⟨b0, hb0⟩ := hA 0
      have hb_all : ∀ x : Fin 4, d1 x + d2 b0 + (∑ c ∈ Finset.univ.erase (xor4 x b0), d3 c) = 2 := by
        intro x
        by_cases hx0 : x = 0
        · subst hx0; exact hb0
        · obtain ⟨bx, hbx⟩ := hA x
          have heq := h113_same_b 0 x b0 bx (Ne.symm hx0) (by linarith [hsub3 (Finset.univ.erase (xor4 0 b0))])
            (by linarith [hsub3 (Finset.univ.erase (xor4 x bx))])
          rwa [← heq] at hbx
      have hsum4 : ∑ x : Fin 4, (d1 x + d2 b0 + ∑ c ∈ Finset.univ.erase (xor4 x b0), d3 c) = ∑ _x : Fin 4, (2 : ℝ) :=
        Finset.sum_congr rfl (fun x _ => hb_all x)
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum4
      have h3sum : ∑ x : Fin 4, ∑ c ∈ Finset.univ.erase (xor4 x b0), d3 c = 3 * ∑ c : Fin 4, d3 c := by
        have hbi : ∀ x : Fin 4, ∑ c ∈ Finset.univ.erase (xor4 x b0), d3 c = (∑ c : Fin 4, d3 c) - d3 (xor4 x b0) :=
          fun x => eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ _))
        simp_rw [hbi, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hperm : ∑ x : Fin 4, d3 (xor4 x b0) = ∑ c : Fin 4, d3 c :=
          Fintype.sum_equiv ⟨fun x => xor4 x b0, fun c => xor4 c b0,
            fun x => xor4_cancel_right x b0, fun c => xor4_cancel_right c b0⟩ _ _ (fun _ => rfl)
        rw [hperm]; ring
      rw [h3sum] at hsum4
      norm_num at hsum4
      linarith [show d2 b0 ≤ 1 from by simpa using hsub2 {b0}]
    · by_cases hB : ∀ x : Fin 4, ∃ c : Fin 4, d1 x + (∑ b ∈ Finset.univ.erase (xor4 x c), d2 b) + d3 c = 2
      · obtain ⟨c0, hc0⟩ := hB 0
        have hc_all : ∀ x : Fin 4, d1 x + (∑ b ∈ Finset.univ.erase (xor4 x c0), d2 b) + d3 c0 = 2 := by
          intro x
          by_cases hx0 : x = 0
          · subst hx0; exact hc0
          · obtain ⟨cx, hcx⟩ := hB x
            have heq := h131_same_c 0 x c0 cx (Ne.symm hx0) (by linarith [hsub2 (Finset.univ.erase (xor4 0 c0))])
              (by linarith [hsub2 (Finset.univ.erase (xor4 x cx))])
            rwa [← heq] at hcx
        have hsum4 : ∑ x : Fin 4, (d1 x + (∑ b ∈ Finset.univ.erase (xor4 x c0), d2 b) + d3 c0) = ∑ _x : Fin 4, (2 : ℝ) :=
          Finset.sum_congr rfl (fun x _ => hc_all x)
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum4
        have h2sum : ∑ x : Fin 4, ∑ b ∈ Finset.univ.erase (xor4 x c0), d2 b = 3 * ∑ b : Fin 4, d2 b := by
          have hbi : ∀ x : Fin 4, ∑ b ∈ Finset.univ.erase (xor4 x c0), d2 b = (∑ b : Fin 4, d2 b) - d2 (xor4 x c0) :=
            fun x => eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ _))
          simp_rw [hbi, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hperm : ∑ x : Fin 4, d2 (xor4 x c0) = ∑ b : Fin 4, d2 b :=
            Fintype.sum_equiv ⟨fun x => xor4 x c0, fun b => xor4 b c0,
              fun x => xor4_cancel_right x c0, fun b => xor4_cancel_right b c0⟩ _ _ (fun _ => rfl)
          rw [hperm]; ring
        rw [h2sum] at hsum4
        norm_num at hsum4
        linarith [show d3 c0 ≤ 1 from by simpa using hsub3 {c0}]
      · push_neg at hA hB
        obtain ⟨y0, hy0_not113⟩ := hA
        obtain ⟨x0, hx0_not131⟩ := hB
        obtain ⟨c0, hc0⟩ := (h1all y0).resolve_left (fun ⟨b, hb⟩ => hy0_not113 b hb)
        obtain ⟨b0, hb0⟩ := (h1all x0).resolve_right (fun ⟨c, hc⟩ => hx0_not131 c hc)
        have hxy : x0 ≠ y0 := fun h => hy0_not113 b0 (h ▸ hb0)
        set z := xor4 b0 c0
        rcases h1all z with ⟨bz, hbz⟩ | ⟨cz, hcz⟩
        · have hbz_eq : bz = b0 := by
            by_cases hzx : z = x0
            · subst hzx
              have ⟨_, _, _, hne⟩ := hmix z y0 b0 c0 hxy hb0 hc0
              exact absurd (by dsimp only [z]; rw [xor4_comm b0 c0, xor4_cancel_right] : xor4 z b0 = c0).symm hne
            · exact (h113_same_b x0 z b0 bz (Ne.symm hzx)
                (by linarith [hsub3 (Finset.univ.erase (xor4 x0 b0))])
                (by linarith [hsub3 (Finset.univ.erase (xor4 z bz))])).symm
          have hzy : z ≠ y0 := fun h => hy0_not113 bz (h ▸ hbz)
          have ⟨_, _, _, hne⟩ := hmix z y0 b0 c0 hzy (hbz_eq ▸ hbz) hc0
          exact hne (by dsimp only [z]; rw [xor4_comm b0 c0, xor4_cancel_right] : xor4 z b0 = c0).symm
        · have hcz_eq : cz = c0 := by
            by_cases hzy : z = y0
            · subst hzy
              have ⟨_, _, hne, _⟩ := hmix x0 z b0 c0 hxy hb0 hc0
              exact absurd (by dsimp only [z]; rw [xor4_cancel_right] : xor4 z c0 = b0).symm hne
            · exact (h131_same_c y0 z c0 cz (Ne.symm hzy)
                (by linarith [hsub2 (Finset.univ.erase (xor4 y0 c0))])
                (by linarith [hsub2 (Finset.univ.erase (xor4 z cz))])).symm
          have hzx : x0 ≠ z := fun h => hx0_not131 cz (h ▸ hcz)
          have ⟨_, _, hne, _⟩ := hmix x0 z b0 c0 hzx hb0 (hcz_eq ▸ hcz)
          exact hne (by dsimp only [z]; rw [xor4_cancel_right] : xor4 z c0 = b0).symm
  · -- Case 2: `(2,1,1)`
    obtain ⟨hcS1, S2, S3, hmS, heqS⟩ := (hU2_def S1).mp hS1
    have hcomp : (Finset.univ \ S1).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcS1]
    obtain ⟨a2, a3, h23, hcomp_eq⟩ := Finset.card_eq_two.mp hcomp
    have ha2 : a2 ∉ E2 := by
      rw [hE_eq]; have : a2 ∈ Finset.univ \ S1 := by rw [hcomp_eq]; simp
      exact (Finset.mem_sdiff.mp this).2
    have ha3 : a3 ∉ E2 := by
      rw [hE_eq]; have : a3 ∈ Finset.univ \ S1 := by rw [hcomp_eq]; simp
      exact (Finset.mem_sdiff.mp this).2
    have hS1_sum : (∑ a ∈ S1, d1 a) + d1 a2 + d1 a3 = ∑ a : Fin 4, d1 a := by
      have hdisj : Disjoint S1 {a2, a3} := by rw [← hcomp_eq]; exact disjoint_sdiff_self_right
      have hun : S1 ∪ {a2, a3} = Finset.univ := by rw [← hcomp_eq, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      rw [← hun, Finset.sum_union hdisj, Finset.sum_pair h23]; ring
    have hS3_of_b : ∀ b ∈ S2, S3 = {xor4 a2 b, xor4 a3 b} := by
      intro b hb
      have hsub : S3 ⊆ {xor4 a2 b, xor4 a3 b} := by
        intro c hc
        have hmem : xor4 c b ∈ Finset.univ := Finset.mem_univ _
        have hun : S1 ∪ {a2, a3} = Finset.univ := by rw [← hcomp_eq, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        rw [← hun, Finset.mem_union] at hmem
        rcases hmem with hS1m | h23m
        · exact absurd (by rw [xor4_cancel_right]; exact hc) (hmS.1 _ hS1m _ hb)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h23m ⊢
          rcases h23m with h | h
          · left; rw [← h, xor4_cancel_right]
          · right; rw [← h, xor4_cancel_right]
      have hne : xor4 a2 b ≠ xor4 a3 b := fun h => h23 (xor4_inj_right b h)
      have hcS3 : S3.card = 2 := by rcases hmS.2 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩ <;> omega
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hcS3, Finset.card_pair hne])
    have hS2_of_c : ∀ c ∈ S3, S2 = {xor4 a2 c, xor4 a3 c} := by
      intro c hc
      have hsub : S2 ⊆ {xor4 a2 c, xor4 a3 c} := by
        intro b hb
        have hmem : xor4 b c ∈ Finset.univ := Finset.mem_univ _
        have hun : S1 ∪ {a2, a3} = Finset.univ := by rw [← hcomp_eq, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        rw [← hun, Finset.mem_union] at hmem
        rcases hmem with hS1m | h23m
        · exact absurd (by rw [xor4_comm b c, xor4_cancel_right]; exact hc) (hmS.1 _ hS1m _ hb)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h23m ⊢
          rcases h23m with h | h
          · left; rw [← h, xor4_cancel_right]
          · right; rw [← h, xor4_cancel_right]
      have hne : xor4 a2 c ≠ xor4 a3 c := fun h => h23 (xor4_inj_right c h)
      have hcS2 : S2.card = 2 := by rcases hmS.2 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ <;> omega
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hcS2, Finset.card_pair hne])
    rcases hnotE2 a2 ha2 with ⟨b2, hb2⟩ | ⟨c2, hc2⟩ <;> rcases hnotE2 a3 ha3 with ⟨b3, hb3⟩ | ⟨c3, hc3⟩
    · have hb_eq : b2 = b3 := h113_same_b a2 a3 b2 b3 h23
        (by linarith [hsub3 (Finset.univ.erase (xor4 a2 b2))])
        (by linarith [hsub3 (Finset.univ.erase (xor4 a3 b3))])
      subst hb_eq
      by_cases hbS2 : b2 ∈ S2
      · have hS3_eq : S3 = {xor4 a2 b2, xor4 a3 b2} := hS3_of_b b2 hbS2
        have h3eq : (∑ c ∈ S3, d3 c) + (∑ c ∈ Finset.univ.erase (xor4 a2 b2), d3 c) +
            (∑ c ∈ Finset.univ.erase (xor4 a3 b2), d3 c) = 2 * ∑ c : Fin 4, d3 c := by
          have hne : xor4 a2 b2 ≠ xor4 a3 b2 := fun h => h23 (xor4_inj_right b2 h)
          rw [hS3_eq, Finset.sum_pair hne]
          have e1 := Finset.add_sum_erase Finset.univ d3 (Finset.mem_univ (xor4 a2 b2))
          have e2 := Finset.add_sum_erase Finset.univ d3 (Finset.mem_univ (xor4 a3 b2))
          linarith
        linarith [hsub2 S2, show d2 b2 ≤ 1 from by simpa using hsub2 {b2}]
      · have h2le : (∑ b ∈ S2, d2 b) + d2 b2 ≤ 1 := by
          have := hsub2 (insert b2 S2); rwa [Finset.sum_insert hbS2, add_comm] at this
        linarith [show d2 b2 ≤ 1 from by simpa using hsub2 {b2},
          hsub3 S3, hsub3 (Finset.univ.erase (xor4 a2 b2)), hsub3 (Finset.univ.erase (xor4 a3 b2))]
    · have ⟨h1_eq, h2_eq, hne1, hne2⟩ := hmix a2 a3 b2 c3 h23 hb2 hc3
      have hbS2 : b2 ∈ S2 := by
        by_contra hnot
        have h2le : (∑ b ∈ S2, d2 b) + d2 b2 ≤ 1 := by
          have := hsub2 (insert b2 S2); rwa [Finset.sum_insert hnot, add_comm] at this
        have h1le : (∑ a ∈ S1, d1 a) + d1 a2 ≤ ∑ a : Fin 4, d1 a := by
          have := Finset.sum_le_univ_sum_of_nonneg (s := insert a2 S1) h01
          rwa [Finset.sum_insert (hE_eq ▸ ha2), add_comm] at this
        linarith [hsub3 S3]
      have hcS3 : c3 ∈ S3 := by
        by_contra hnot
        have h3le : (∑ c ∈ S3, d3 c) + d3 c3 ≤ 1 := by
          have := hsub3 (insert c3 S3); rwa [Finset.sum_insert hnot, add_comm] at this
        have h1le : (∑ a ∈ S1, d1 a) + d1 a3 ≤ ∑ a : Fin 4, d1 a := by
          have := Finset.sum_le_univ_sum_of_nonneg (s := insert a3 S1) h01
          rwa [Finset.sum_insert (hE_eq ▸ ha3), add_comm] at this
        linarith [hsub2 S2]
      rw [hS3_of_b b2 hbS2, Finset.mem_insert, Finset.mem_singleton] at hcS3
      rcases hcS3 with h | h
      · exact hne2 h
      · exact hne1 (by rw [h, xor4_cancel_left])
    · have ⟨h1_eq, h2_eq, hne1, hne2⟩ := hmix a3 a2 b3 c2 h23.symm hb3 hc2
      have hbS2 : b3 ∈ S2 := by
        by_contra hnot
        have h2le : (∑ b ∈ S2, d2 b) + d2 b3 ≤ 1 := by
          have := hsub2 (insert b3 S2); rwa [Finset.sum_insert hnot, add_comm] at this
        have h1le : (∑ a ∈ S1, d1 a) + d1 a3 ≤ ∑ a : Fin 4, d1 a := by
          have := Finset.sum_le_univ_sum_of_nonneg (s := insert a3 S1) h01
          rwa [Finset.sum_insert (hE_eq ▸ ha3), add_comm] at this
        linarith [hsub3 S3]
      have hcS3 : c2 ∈ S3 := by
        by_contra hnot
        have h3le : (∑ c ∈ S3, d3 c) + d3 c2 ≤ 1 := by
          have := hsub3 (insert c2 S3); rwa [Finset.sum_insert hnot, add_comm] at this
        have h1le : (∑ a ∈ S1, d1 a) + d1 a2 ≤ ∑ a : Fin 4, d1 a := by
          have := Finset.sum_le_univ_sum_of_nonneg (s := insert a2 S1) h01
          rwa [Finset.sum_insert (hE_eq ▸ ha2), add_comm] at this
        linarith [hsub2 S2]
      rw [hS3_of_b b3 hbS2, Finset.mem_insert, Finset.mem_singleton] at hcS3
      rcases hcS3 with h | h
      · exact hne1 (by rw [h, xor4_cancel_left])
      · exact hne2 h
    · have hc_eq : c2 = c3 := h131_same_c a2 a3 c2 c3 h23
        (by linarith [hsub2 (Finset.univ.erase (xor4 a2 c2))])
        (by linarith [hsub2 (Finset.univ.erase (xor4 a3 c3))])
      subst hc_eq
      by_cases hcS3 : c2 ∈ S3
      · have hS2_eq : S2 = {xor4 a2 c2, xor4 a3 c2} := hS2_of_c c2 hcS3
        have h2eq : (∑ b ∈ S2, d2 b) + (∑ b ∈ Finset.univ.erase (xor4 a2 c2), d2 b) +
            (∑ b ∈ Finset.univ.erase (xor4 a3 c2), d2 b) = 2 * ∑ b : Fin 4, d2 b := by
          have hne : xor4 a2 c2 ≠ xor4 a3 c2 := fun h => h23 (xor4_inj_right c2 h)
          rw [hS2_eq, Finset.sum_pair hne]
          have e1 := Finset.add_sum_erase Finset.univ d2 (Finset.mem_univ (xor4 a2 c2))
          have e2 := Finset.add_sum_erase Finset.univ d2 (Finset.mem_univ (xor4 a3 c2))
          linarith
        linarith [hsub3 S3, show d3 c2 ≤ 1 from by simpa using hsub3 {c2}]
      · have h3le : (∑ c ∈ S3, d3 c) + d3 c2 ≤ 1 := by
          have := hsub3 (insert c2 S3); rwa [Finset.sum_insert hcS3, add_comm] at this
        linarith [show d3 c2 ≤ 1 from by simpa using hsub3 {c2},
          hsub2 S2, hsub2 (Finset.univ.erase (xor4 a2 c2)), hsub2 (Finset.univ.erase (xor4 a3 c2))]
  · -- Case 3: `(2,2,1)`
    obtain ⟨hcS1, S2, S3, hmS, heqS⟩ := (hU2_def S1).mp hS1
    obtain ⟨hcT1, T2, T3, hmT, heqT⟩ := (hU2_def T1).mp hT1
    have ha3S1 : a3 ∉ S1 := fun h => ha3 (Finset.mem_biUnion.mpr ⟨S1, hS1, h⟩)
    have ha3T1 : a3 ∉ T1 := fun h => ha3 (Finset.mem_biUnion.mpr ⟨T1, hT1, h⟩)
    have hint1 : (S1 ∩ T1).card = 1 := by
      have h1 := Finset.card_union_add_card_inter S1 T1
      rw [hcov3, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, hcS1, hcT1] at h1; omega
    obtain ⟨a0, ha0_eq⟩ := Finset.card_eq_one.mp hint1
    have h1sum : (∑ a ∈ S1, d1 a) + (∑ a ∈ T1, d1 a) + d1 a3 = (∑ a : Fin 4, d1 a) + d1 a0 := by
      have h := hsum_union_inter d1 S1 T1
      rw [hcov3, ha0_eq, Finset.sum_singleton] at h
      have e := Finset.add_sum_erase Finset.univ d1 (Finset.mem_univ a3); linarith
    have ha0S1 : a0 ∈ S1 := (Finset.mem_inter.mp (ha0_eq.symm ▸ Finset.mem_singleton_self a0)).1
    have ha0T1 : a0 ∈ T1 := (Finset.mem_inter.mp (ha0_eq.symm ▸ Finset.mem_singleton_self a0)).2
    rcases hnotE2 a3 ha3 with ⟨b0, hb0⟩ | ⟨c0, hc0⟩
    · have hb0S2 : b0 ∈ S2 := by
        by_contra hnot
        have h2le : (∑ b ∈ S2, d2 b) + d2 b0 ≤ 1 := by
          have := hsub2 (insert b0 S2); rwa [Finset.sum_insert hnot, add_comm] at this
        have h1le : (∑ a ∈ S1, d1 a) + d1 a3 ≤ ∑ a : Fin 4, d1 a := by
          have := Finset.sum_le_univ_sum_of_nonneg (s := insert a3 S1) h01
          rwa [Finset.sum_insert ha3S1, add_comm] at this
        linarith [hsub3 S3, hsub3 (Finset.univ.erase (xor4 a3 b0))]
      have hb0T2 : b0 ∈ T2 := by
        by_contra hnot
        have h2le : (∑ b ∈ T2, d2 b) + d2 b0 ≤ 1 := by
          have := hsub2 (insert b0 T2); rwa [Finset.sum_insert hnot, add_comm] at this
        have h1le : (∑ a ∈ T1, d1 a) + d1 a3 ≤ ∑ a : Fin 4, d1 a := by
          have := Finset.sum_le_univ_sum_of_nonneg (s := insert a3 T1) h01
          rwa [Finset.sum_insert ha3T1, add_comm] at this
        linarith [hsub3 T3, hsub3 (Finset.univ.erase (xor4 a3 b0))]
      have h3eq_sdiff : ∀ (A1 A2 A3 : Finset (Fin 4)), MaxSumFreeTriple A1 A2 A3 → A1.card = 2 → b0 ∈ A2 →
          A3 = Finset.univ \ A1.image (fun a => xor4 a b0) := by
        intro A1 A2 A3 hmA hcA hbA
        have hsub : A3 ⊆ Finset.univ \ A1.image (fun a => xor4 a b0) := by
          intro c hc; rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ c, fun hm => ?_⟩
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm; exact hmA.1 a ha b0 hbA hc
        have hc3 : A3.card = 2 := by rcases hmA.2 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩ <;> omega
        exact Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            Finset.card_image_of_injective _ (xor4_inj_right b0), hcA, hc3])
      have hS3_sd := h3eq_sdiff S1 S2 S3 hmS hcS1 hb0S2
      have hT3_sd := h3eq_sdiff T1 T2 T3 hmT hcT1 hb0T2
      have h3comb : S3 ∪ T3 = Finset.univ.erase (xor4 a0 b0) ∧ S3 ∩ T3 = {xor4 a3 b0} := by
        rw [hS3_sd, hT3_sd]
        constructor
        · ext c; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, and_true,
            Finset.mem_image, Finset.mem_erase, not_exists, not_and]
          constructor
          · rintro (h | h) heq
            · exact h a0 ha0S1 heq.symm
            · exact h a0 ha0T1 heq.symm
          · intro hne
            by_contra hboth; push_neg at hboth
            obtain ⟨⟨a, haS, heq1⟩, ⟨a', haT, heq2⟩⟩ := hboth
            have ha_eq : a = a' := xor4_inj_right b0 (heq1.trans heq2.symm)
            subst ha_eq
            have ha_a0 : a = a0 := Finset.mem_singleton.mp (ha0_eq ▸ Finset.mem_inter.mpr ⟨haS, haT⟩)
            exact hne (ha_a0 ▸ heq1.symm)
        · ext c; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and, and_true,
            Finset.mem_image, Finset.mem_singleton, not_exists, not_and]
          constructor
          · rintro ⟨h1, h2⟩
            have hnot : xor4 c b0 ∉ S1 ∪ T1 := by
              rw [Finset.mem_union]; rintro (hS' | hT')
              · exact h1 _ hS' (xor4_cancel_right c b0)
              · exact h2 _ hT' (xor4_cancel_right c b0)
            rw [hcov3, Finset.mem_erase] at hnot
            have heq : xor4 c b0 = a3 := by by_contra hne; exact hnot ⟨hne, Finset.mem_univ _⟩
            rw [← heq, xor4_cancel_right]
          · rintro rfl
            exact ⟨fun a ha heq => ha3S1 (xor4_inj_right b0 heq ▸ ha),
                   fun a ha heq => ha3T1 (xor4_inj_right b0 heq ▸ ha)⟩
      have h3sum : (∑ c ∈ S3, d3 c) + (∑ c ∈ T3, d3 c) + (∑ c ∈ Finset.univ.erase (xor4 a3 b0), d3 c) =
          (∑ c : Fin 4, d3 c) + (∑ c ∈ Finset.univ.erase (xor4 a0 b0), d3 c) := by
        have h := hsum_union_inter d3 S3 T3
        rw [h3comb.1, h3comb.2, Finset.sum_singleton] at h
        have e := Finset.add_sum_erase Finset.univ d3 (Finset.mem_univ (xor4 a3 b0)); linarith
      have h113_ok : ∀ a b : Fin 4, MaxSumFreeTriple {a} {b} (Finset.univ.erase (xor4 a b)) := by decide
      have hsf_a0 : d1 a0 + d2 b0 + (∑ c ∈ Finset.univ.erase (xor4 a0 b0), d3 c) ≤ 2 := by
        have h := h60 {a0} {b0} (Finset.univ.erase (xor4 a0 b0)) (h113_ok a0 b0); simpa using h
      linarith [hsub2 S2, hsub2 T2]
    · have hc0S3 : c0 ∈ S3 := by
        by_contra hnot
        have h3le : (∑ c ∈ S3, d3 c) + d3 c0 ≤ 1 := by
          have := hsub3 (insert c0 S3); rwa [Finset.sum_insert hnot, add_comm] at this
        have h1le : (∑ a ∈ S1, d1 a) + d1 a3 ≤ ∑ a : Fin 4, d1 a := by
          have := Finset.sum_le_univ_sum_of_nonneg (s := insert a3 S1) h01
          rwa [Finset.sum_insert ha3S1, add_comm] at this
        linarith [hsub2 S2, hsub2 (Finset.univ.erase (xor4 a3 c0))]
      have hc0T3 : c0 ∈ T3 := by
        by_contra hnot
        have h3le : (∑ c ∈ T3, d3 c) + d3 c0 ≤ 1 := by
          have := hsub3 (insert c0 T3); rwa [Finset.sum_insert hnot, add_comm] at this
        have h1le : (∑ a ∈ T1, d1 a) + d1 a3 ≤ ∑ a : Fin 4, d1 a := by
          have := Finset.sum_le_univ_sum_of_nonneg (s := insert a3 T1) h01
          rwa [Finset.sum_insert ha3T1, add_comm] at this
        linarith [hsub2 T2, hsub2 (Finset.univ.erase (xor4 a3 c0))]
      have h2eq_sdiff : ∀ (A1 A2 A3 : Finset (Fin 4)), MaxSumFreeTriple A1 A2 A3 → A1.card = 2 → c0 ∈ A3 →
          A2 = Finset.univ \ A1.image (fun a => xor4 a c0) := by
        intro A1 A2 A3 hmA hcA hcA3
        have hsub : A2 ⊆ Finset.univ \ A1.image (fun a => xor4 a c0) := by
          intro b hb; rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ b, fun hm => ?_⟩
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
          exact hmA.1 a ha _ hb (by rw [xor4_cancel_left]; exact hcA3)
        have hc2 : A2.card = 2 := by rcases hmA.2 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ <;> omega
        exact Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            Finset.card_image_of_injective _ (xor4_inj_right c0), hcA, hc2])
      have hS2_sd := h2eq_sdiff S1 S2 S3 hmS hcS1 hc0S3
      have hT2_sd := h2eq_sdiff T1 T2 T3 hmT hcT1 hc0T3
      have h2comb : S2 ∪ T2 = Finset.univ.erase (xor4 a0 c0) ∧ S2 ∩ T2 = {xor4 a3 c0} := by
        rw [hS2_sd, hT2_sd]
        constructor
        · ext b; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, and_true,
            Finset.mem_image, Finset.mem_erase, not_exists, not_and]
          constructor
          · rintro (h | h) heq
            · exact h a0 ha0S1 heq.symm
            · exact h a0 ha0T1 heq.symm
          · intro hne
            by_contra hboth; push_neg at hboth
            obtain ⟨⟨a, haS, heq1⟩, ⟨a', haT, heq2⟩⟩ := hboth
            have ha_eq : a = a' := xor4_inj_right c0 (heq1.trans heq2.symm)
            subst ha_eq
            have ha_a0 : a = a0 := Finset.mem_singleton.mp (ha0_eq ▸ Finset.mem_inter.mpr ⟨haS, haT⟩)
            exact hne (ha_a0 ▸ heq1.symm)
        · ext b; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and, and_true,
            Finset.mem_image, Finset.mem_singleton, not_exists, not_and]
          constructor
          · rintro ⟨h1, h2⟩
            have hnot : xor4 b c0 ∉ S1 ∪ T1 := by
              rw [Finset.mem_union]; rintro (hS' | hT')
              · exact h1 _ hS' (xor4_cancel_right b c0)
              · exact h2 _ hT' (xor4_cancel_right b c0)
            rw [hcov3, Finset.mem_erase] at hnot
            have heq : xor4 b c0 = a3 := by by_contra hne; exact hnot ⟨hne, Finset.mem_univ _⟩
            rw [← heq, xor4_cancel_right]
          · rintro rfl
            exact ⟨fun a ha heq => ha3S1 (xor4_inj_right c0 heq ▸ ha),
                   fun a ha heq => ha3T1 (xor4_inj_right c0 heq ▸ ha)⟩
      have h2sum : (∑ b ∈ S2, d2 b) + (∑ b ∈ T2, d2 b) + (∑ b ∈ Finset.univ.erase (xor4 a3 c0), d2 b) =
          (∑ b : Fin 4, d2 b) + (∑ b ∈ Finset.univ.erase (xor4 a0 c0), d2 b) := by
        have h := hsum_union_inter d2 S2 T2
        rw [h2comb.1, h2comb.2, Finset.sum_singleton] at h
        have e := Finset.add_sum_erase Finset.univ d2 (Finset.mem_univ (xor4 a3 c0)); linarith
      have h131_ok : ∀ a c : Fin 4, MaxSumFreeTriple {a} (Finset.univ.erase (xor4 a c)) {c} := by decide
      have hsf_a0 : d1 a0 + (∑ b ∈ Finset.univ.erase (xor4 a0 c0), d2 b) + d3 c0 ≤ 2 := by
        have h := h60 {a0} (Finset.univ.erase (xor4 a0 c0)) {c0} (h131_ok a0 c0); simpa using h
      linarith [hsub3 S3, hsub3 T3]
  · -- Case 4: `(2,2,2)`
    obtain ⟨hcS1, S2, S3, hmS, heqS⟩ := (hU2_def S1).mp hS1
    obtain ⟨hcT1, T2, T3, hmT, heqT⟩ := (hU2_def T1).mp hT1
    obtain ⟨hcW1, W2, W3, hmW, heqW⟩ := (hU2_def W1).mp hW1
    have hcoset : ∀ A1 A2 A3 : Finset (Fin 4), ∀ a0 : Fin 4,
        MaxSumFreeTriple A1 A2 A3 → A1.card = 2 → a0 ∈ A1 →
        ∃ v u : Fin 4, v ≠ 0 ∧ A1 = {a0, xor4 a0 v} ∧ A2 = {u, xor4 u v} ∧
          A3 = Finset.univ \ {xor4 a0 u, xor4 (xor4 a0 u) v} := by decide
    obtain ⟨v1, u1, hv1, rfl, rfl, rfl⟩ := hcoset S1 S2 S3 a0 hmS hcS1 ha0S
    obtain ⟨v2, u2, hv2, rfl, rfl, rfl⟩ := hcoset T1 T2 T3 a0 hmT hcT1 ha0T
    obtain ⟨v3, u3, hv3, rfl, rfl, rfl⟩ := hcoset W1 W2 W3 a0 hmW hcW1 ha0W
    have hv12 : v1 ≠ v2 := fun h => hST (by rw [h])
    have hv13 : v1 ≠ v3 := fun h => hSW (by rw [h])
    have hv23 : v2 ≠ v3 := fun h => hTW (by rw [h])
    have h1sum : (∑ a ∈ ({a0, xor4 a0 v1} : Finset (Fin 4)), d1 a) +
        (∑ a ∈ ({a0, xor4 a0 v2} : Finset (Fin 4)), d1 a) +
        (∑ a ∈ ({a0, xor4 a0 v3} : Finset (Fin 4)), d1 a) = (∑ a : Fin 4, d1 a) + 2 * d1 a0 := by
      have hmult : ∀ a0 v1 v2 v3 x : Fin 4, v1 ≠ 0 → v2 ≠ 0 → v3 ≠ 0 → v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 →
          (if x ∈ ({a0, xor4 a0 v1} : Finset (Fin 4)) then (1 : ℕ) else 0) +
          (if x ∈ ({a0, xor4 a0 v2} : Finset (Fin 4)) then 1 else 0) +
          (if x ∈ ({a0, xor4 a0 v3} : Finset (Fin 4)) then 1 else 0) = 1 + (if x = a0 then 2 else 0) := by decide
      calc _ = ∑ x : Fin 4, ((if x ∈ ({a0, xor4 a0 v1} : Finset (Fin 4)) then (1 : ℝ) else 0) +
              (if x ∈ ({a0, xor4 a0 v2} : Finset (Fin 4)) then 1 else 0) +
              (if x ∈ ({a0, xor4 a0 v3} : Finset (Fin 4)) then 1 else 0)) * d1 x := by
            simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ x : Fin 4, (1 + (if x = a0 then (2 : ℝ) else 0)) * d1 x :=
            Finset.sum_congr rfl fun x _ => by
              have := congrArg (Nat.cast (R := ℝ)) (hmult a0 v1 v2 v3 x hv1 hv2 hv3 hv12 hv13 hv23)
              simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] at this
              rw [this]
        _ = (∑ a : Fin 4, d1 a) + 2 * d1 a0 := by
            simp only [add_mul, one_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hdec : ∀ a0 v1 v2 v3 u1 u2 u3 : Fin 4,
        v1 ≠ 0 → v2 ≠ 0 → v3 ≠ 0 → v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 →
        (∃ b0 : Fin 4,
          (∀ y : Fin 4, (if y ∈ ({u1, xor4 u1 v1} : Finset (Fin 4)) then (1 : ℕ) else 0) +
            (if y ∈ ({u2, xor4 u2 v2} : Finset (Fin 4)) then 1 else 0) +
            (if y ∈ ({u3, xor4 u3 v3} : Finset (Fin 4)) then 1 else 0) = 1 + (if y = b0 then 2 else 0)) ∧
          (∀ z : Fin 4, (if z ∈ (Finset.univ \ {xor4 a0 u1, xor4 (xor4 a0 u1) v1} : Finset (Fin 4)) then (1 : ℕ) else 0) +
            (if z ∈ (Finset.univ \ {xor4 a0 u2, xor4 (xor4 a0 u2) v2} : Finset (Fin 4)) then 1 else 0) +
            (if z ∈ (Finset.univ \ {xor4 a0 u3, xor4 (xor4 a0 u3) v3} : Finset (Fin 4)) then 1 else 0) =
            if z = xor4 a0 b0 then 0 else 2)) ∨
        (∃ c0 : Fin 4,
          (∀ z : Fin 4, (if z ∈ (Finset.univ \ {xor4 a0 u1, xor4 (xor4 a0 u1) v1} : Finset (Fin 4)) then (1 : ℕ) else 0) +
            (if z ∈ (Finset.univ \ {xor4 a0 u2, xor4 (xor4 a0 u2) v2} : Finset (Fin 4)) then 1 else 0) +
            (if z ∈ (Finset.univ \ {xor4 a0 u3, xor4 (xor4 a0 u3) v3} : Finset (Fin 4)) then 1 else 0) =
            1 + (if z = c0 then 2 else 0)) ∧
          (∀ y : Fin 4, (if y ∈ ({u1, xor4 u1 v1} : Finset (Fin 4)) then (1 : ℕ) else 0) +
            (if y ∈ ({u2, xor4 u2 v2} : Finset (Fin 4)) then 1 else 0) +
            (if y ∈ ({u3, xor4 u3 v3} : Finset (Fin 4)) then 1 else 0) =
            if y = xor4 a0 c0 then 0 else 2)) := by decide
    have h113_ok : ∀ a b : Fin 4, MaxSumFreeTriple {a} {b} (Finset.univ.erase (xor4 a b)) := by decide
    have h131_ok : ∀ a c : Fin 4, MaxSumFreeTriple {a} (Finset.univ.erase (xor4 a c)) {c} := by decide
    rcases hdec a0 v1 v2 v3 u1 u2 u3 hv1 hv2 hv3 hv12 hv13 hv23 with ⟨b0, hb2, hb3⟩ | ⟨c0, hc3, hc2⟩
    · have h2sum : (∑ b ∈ ({u1, xor4 u1 v1} : Finset (Fin 4)), d2 b) +
          (∑ b ∈ ({u2, xor4 u2 v2} : Finset (Fin 4)), d2 b) +
          (∑ b ∈ ({u3, xor4 u3 v3} : Finset (Fin 4)), d2 b) = (∑ b : Fin 4, d2 b) + 2 * d2 b0 := by
        calc _ = ∑ y : Fin 4, ((if y ∈ ({u1, xor4 u1 v1} : Finset (Fin 4)) then (1 : ℝ) else 0) +
                (if y ∈ ({u2, xor4 u2 v2} : Finset (Fin 4)) then 1 else 0) +
                (if y ∈ ({u3, xor4 u3 v3} : Finset (Fin 4)) then 1 else 0)) * d2 y := by
              simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
          _ = ∑ y : Fin 4, (1 + (if y = b0 then (2 : ℝ) else 0)) * d2 y :=
              Finset.sum_congr rfl fun y _ => by
                have := congrArg (Nat.cast (R := ℝ)) (hb2 y)
                simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] at this
                rw [this]
          _ = (∑ b : Fin 4, d2 b) + 2 * d2 b0 := by
              simp only [add_mul, one_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
                Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h3sum : (∑ c ∈ (Finset.univ \ {xor4 a0 u1, xor4 (xor4 a0 u1) v1} : Finset (Fin 4)), d3 c) +
          (∑ c ∈ (Finset.univ \ {xor4 a0 u2, xor4 (xor4 a0 u2) v2} : Finset (Fin 4)), d3 c) +
          (∑ c ∈ (Finset.univ \ {xor4 a0 u3, xor4 (xor4 a0 u3) v3} : Finset (Fin 4)), d3 c) =
          2 * ∑ c ∈ Finset.univ.erase (xor4 a0 b0), d3 c := by
        calc _ = ∑ z : Fin 4, ((if z ∈ (Finset.univ \ {xor4 a0 u1, xor4 (xor4 a0 u1) v1} : Finset (Fin 4)) then (1 : ℝ) else 0) +
                (if z ∈ (Finset.univ \ {xor4 a0 u2, xor4 (xor4 a0 u2) v2} : Finset (Fin 4)) then 1 else 0) +
                (if z ∈ (Finset.univ \ {xor4 a0 u3, xor4 (xor4 a0 u3) v3} : Finset (Fin 4)) then 1 else 0)) * d3 z := by
              simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
          _ = ∑ z : Fin 4, (if z = xor4 a0 b0 then (0 : ℝ) else 2) * d3 z :=
              Finset.sum_congr rfl fun z _ => by
                have := congrArg (Nat.cast (R := ℝ)) (hb3 z)
                simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] at this
                rw [this]
          _ = 2 * ∑ c ∈ Finset.univ.erase (xor4 a0 b0), d3 c := by
              rw [← Finset.add_sum_erase Finset.univ (fun z => (if z = xor4 a0 b0 then (0 : ℝ) else 2) * d3 z) (Finset.mem_univ (xor4 a0 b0))]
              simp only [↓reduceIte, zero_mul, zero_add, Finset.mul_sum]
              exact Finset.sum_congr rfl fun z hz => by rw [if_neg (Finset.mem_erase.mp hz).1]
      have hsf_a0 : d1 a0 + d2 b0 + (∑ c ∈ Finset.univ.erase (xor4 a0 b0), d3 c) ≤ 2 := by
        have h := h60 {a0} {b0} (Finset.univ.erase (xor4 a0 b0)) (h113_ok a0 b0); simpa using h
      linarith
    · have h3sum : (∑ c ∈ (Finset.univ \ {xor4 a0 u1, xor4 (xor4 a0 u1) v1} : Finset (Fin 4)), d3 c) +
          (∑ c ∈ (Finset.univ \ {xor4 a0 u2, xor4 (xor4 a0 u2) v2} : Finset (Fin 4)), d3 c) +
          (∑ c ∈ (Finset.univ \ {xor4 a0 u3, xor4 (xor4 a0 u3) v3} : Finset (Fin 4)), d3 c) =
          (∑ c : Fin 4, d3 c) + 2 * d3 c0 := by
        calc _ = ∑ z : Fin 4, ((if z ∈ (Finset.univ \ {xor4 a0 u1, xor4 (xor4 a0 u1) v1} : Finset (Fin 4)) then (1 : ℝ) else 0) +
                (if z ∈ (Finset.univ \ {xor4 a0 u2, xor4 (xor4 a0 u2) v2} : Finset (Fin 4)) then 1 else 0) +
                (if z ∈ (Finset.univ \ {xor4 a0 u3, xor4 (xor4 a0 u3) v3} : Finset (Fin 4)) then 1 else 0)) * d3 z := by
              simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
          _ = ∑ z : Fin 4, (1 + (if z = c0 then (2 : ℝ) else 0)) * d3 z :=
              Finset.sum_congr rfl fun z _ => by
                have := congrArg (Nat.cast (R := ℝ)) (hc3 z)
                simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] at this
                rw [this]
          _ = (∑ c : Fin 4, d3 c) + 2 * d3 c0 := by
              simp only [add_mul, one_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
                Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h2sum : (∑ b ∈ ({u1, xor4 u1 v1} : Finset (Fin 4)), d2 b) +
          (∑ b ∈ ({u2, xor4 u2 v2} : Finset (Fin 4)), d2 b) +
          (∑ b ∈ ({u3, xor4 u3 v3} : Finset (Fin 4)), d2 b) =
          2 * ∑ b ∈ Finset.univ.erase (xor4 a0 c0), d2 b := by
        calc _ = ∑ y : Fin 4, ((if y ∈ ({u1, xor4 u1 v1} : Finset (Fin 4)) then (1 : ℝ) else 0) +
                (if y ∈ ({u2, xor4 u2 v2} : Finset (Fin 4)) then 1 else 0) +
                (if y ∈ ({u3, xor4 u3 v3} : Finset (Fin 4)) then 1 else 0)) * d2 y := by
              simp only [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
          _ = ∑ y : Fin 4, (if y = xor4 a0 c0 then (0 : ℝ) else 2) * d2 y :=
              Finset.sum_congr rfl fun y _ => by
                have := congrArg (Nat.cast (R := ℝ)) (hc2 y)
                simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] at this
                rw [this]
          _ = 2 * ∑ b ∈ Finset.univ.erase (xor4 a0 c0), d2 b := by
              rw [← Finset.add_sum_erase Finset.univ (fun y => (if y = xor4 a0 c0 then (0 : ℝ) else 2) * d2 y) (Finset.mem_univ (xor4 a0 c0))]
              simp only [↓reduceIte, zero_mul, zero_add, Finset.mul_sum]
              exact Finset.sum_congr rfl fun y hy => by rw [if_neg (Finset.mem_erase.mp hy).1]
      have hsf_a0 : d1 a0 + (∑ b ∈ Finset.univ.erase (xor4 a0 c0), d2 b) + d3 c0 ≤ 2 := by
        have h := h60 {a0} (Finset.univ.erase (xor4 a0 c0)) {c0} (h131_ok a0 c0); simpa using h
      linarith

/-- **Appendix Lemma 1 (`lem:padding`, Padding Lemma on `(𝔽₂²)³`):**
Every `d = (d₁, d₂, d₃) ∈ [0,1]¹²` satisfying `∑ dᵢ ≤ 1` (`i = 1, 2, 3`) and all 60 maximal
sum-free triple inequalities `d₁(S₁) + d₂(S₂) + d₃(S₃) ≤ 2` can be padded coordinatewise
(in finitely many greedy slack-coordinate steps) to `(p, q, r) ∈ Δ₄³` with `p ≥ d₁, q ≥ d₂,
r ≥ d₃` satisfying all 60 inequalities. -/
theorem lem_padding (d1 d2 d3 : Fin 4 → ℝ)
    (h01 : ∀ a, 0 ≤ d1 a) (h02 : ∀ b, 0 ≤ d2 b) (h03 : ∀ c, 0 ≤ d3 c)
    (hs1 : ∑ a : Fin 4, d1 a ≤ 1) (hs2 : ∑ b : Fin 4, d2 b ≤ 1) (hs3 : ∑ c : Fin 4, d3 c ≤ 1)
    (h60 : ∀ S1 S2 S3 : Finset (Fin 4), MaxSumFreeTriple S1 S2 S3 →
      (∑ a ∈ S1, d1 a) + (∑ b ∈ S2, d2 b) + (∑ c ∈ S3, d3 c) ≤ 2) :
    ∃ p q r : Fin 4 → ℝ,
      (∀ a, d1 a ≤ p a) ∧ (∀ b, d2 b ≤ q b) ∧ (∀ c, d3 c ≤ r c) ∧
      (∑ a : Fin 4, p a = 1) ∧ (∑ b : Fin 4, q b = 1) ∧ (∑ c : Fin 4, r c = 1) ∧
      (∀ S1 S2 S3 : Finset (Fin 4), MaxSumFreeTriple S1 S2 S3 →
        (∑ a ∈ S1, p a) + (∑ b ∈ S2, q b) + (∑ c ∈ S3, r c) ≤ 2) := by
  classical
  have hT_ex : ∀ x : Fin 4, MaxSumFreeTriple {x} {0} (Finset.univ.erase (xor4 x 0)) := by decide
  have hpad1 : ∀ (n : ℕ) (a1 a2 a3 : Fin 4 → ℝ),
      (∀ a, 0 ≤ a1 a) → (∀ b, 0 ≤ a2 b) → (∀ c, 0 ≤ a3 c) →
      (∑ a : Fin 4, a1 a ≤ 1) → (∑ b : Fin 4, a2 b ≤ 1) → (∑ c : Fin 4, a3 c ≤ 1) →
      (∀ S1 S2 S3 : Finset (Fin 4), MaxSumFreeTriple S1 S2 S3 →
        (∑ a ∈ S1, a1 a) + (∑ b ∈ S2, a2 b) + (∑ c ∈ S3, a3 c) ≤ 2) →
      (Finset.univ.filter (fun T : Finset (Fin 4) × Finset (Fin 4) × Finset (Fin 4) =>
        MaxSumFreeTriple T.1 T.2.1 T.2.2 ∧
        (∑ a ∈ T.1, a1 a) + (∑ b ∈ T.2.1, a2 b) + (∑ c ∈ T.2.2, a3 c) < 2)).card ≤ n →
      ∃ p : Fin 4 → ℝ, (∀ a, a1 a ≤ p a) ∧ (∑ a : Fin 4, p a = 1) ∧
        (∀ S1 S2 S3 : Finset (Fin 4), MaxSumFreeTriple S1 S2 S3 →
          (∑ a ∈ S1, p a) + (∑ b ∈ S2, a2 b) + (∑ c ∈ S3, a3 c) ≤ 2) := by
    intro n
    induction n with
    | zero =>
      intro a1 a2 a3 h1 h2 h3 hs1' hs2' hs3' h60' hcard
      by_cases hlt : ∑ a : Fin 4, a1 a < 1
      · exfalso
        obtain ⟨x, hx⟩ := lem_padding_slack a1 a2 a3 h1 h2 h3 hlt hs2' hs3' h60'
        have hmem : ({x}, {0}, Finset.univ.erase (xor4 x 0)) ∈
            Finset.univ.filter (fun T : Finset (Fin 4) × Finset (Fin 4) × Finset (Fin 4) =>
              MaxSumFreeTriple T.1 T.2.1 T.2.2 ∧
              (∑ a ∈ T.1, a1 a) + (∑ b ∈ T.2.1, a2 b) + (∑ c ∈ T.2.2, a3 c) < 2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT_ex x, hx _ _ _ (hT_ex x) (Finset.mem_singleton_self x)⟩
        have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
      · exact ⟨a1, fun _ => le_rfl, le_antisymm hs1' (le_of_not_gt hlt), h60'⟩
    | succ n ih =>
      intro a1 a2 a3 h1 h2 h3 hs1' hs2' hs3' h60' hcard
      by_cases hlt : ∑ a : Fin 4, a1 a < 1
      · obtain ⟨x, hx⟩ := lem_padding_slack a1 a2 a3 h1 h2 h3 hlt hs2' hs3' h60'
        let Sx := Finset.univ.filter (fun T : Finset (Fin 4) × Finset (Fin 4) × Finset (Fin 4) =>
          MaxSumFreeTriple T.1 T.2.1 T.2.2 ∧ x ∈ T.1)
        have hSx_ne : Sx.Nonempty := ⟨({x}, {0}, Finset.univ.erase (xor4 x 0)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT_ex x, Finset.mem_singleton_self x⟩⟩
        let slack : Finset (Fin 4) × Finset (Fin 4) × Finset (Fin 4) → ℝ := fun T =>
          2 - ((∑ a ∈ T.1, a1 a) + (∑ b ∈ T.2.1, a2 b) + (∑ c ∈ T.2.2, a3 c))
        obtain ⟨T0, hT0_mem, hT0_min⟩ := Finset.exists_min_image Sx slack hSx_ne
        let δ : ℝ := min (1 - ∑ a : Fin 4, a1 a) (slack T0)
        have hδ_pos : 0 < δ := by
          refine lt_min (by linarith) ?_
          have hT0 := (Finset.mem_filter.mp hT0_mem).2
          have := hx T0.1 T0.2.1 T0.2.2 hT0.1 hT0.2
          dsimp only [slack]; linarith
        let a1' : Fin 4 → ℝ := fun a => if a = x then a1 a + δ else a1 a
        have ha1'_ge : ∀ a, a1 a ≤ a1' a := fun a => by dsimp only [a1']; split_ifs <;> linarith
        have ha1'_nn : ∀ a, 0 ≤ a1' a := fun a => (h1 a).trans (ha1'_ge a)
        have hsum_a1' : ∑ a : Fin 4, a1' a = (∑ a : Fin 4, a1 a) + δ := by
          have : ∑ a : Fin 4, a1' a = ∑ a : Fin 4, (a1 a + if a = x then δ else 0) :=
            Finset.sum_congr rfl fun a _ => by dsimp only [a1']; split_ifs <;> ring
          rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ x (fun _ => δ)]; simp
        have hs1'' : ∑ a : Fin 4, a1' a ≤ 1 := by rw [hsum_a1']; linarith [min_le_left (1 - ∑ a : Fin 4, a1 a) (slack T0)]
        have h60'' : ∀ S1 S2 S3 : Finset (Fin 4), MaxSumFreeTriple S1 S2 S3 →
            (∑ a ∈ S1, a1' a) + (∑ b ∈ S2, a2 b) + (∑ c ∈ S3, a3 c) ≤ 2 := by
          intro S1 S2 S3 hmax
          by_cases hxS : x ∈ S1
          · have hsumS : ∑ a ∈ S1, a1' a = (∑ a ∈ S1, a1 a) + δ := by
              have : ∑ a ∈ S1, a1' a = ∑ a ∈ S1, (a1 a + if a = x then δ else 0) :=
                Finset.sum_congr rfl fun a _ => by dsimp only [a1']; split_ifs <;> ring
              rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq' S1 x (fun _ => δ), if_pos hxS]
            rw [hsumS]
            have hle_min := hT0_min (S1, S2, S3) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax, hxS⟩)
            have hle_δ : δ ≤ slack T0 := min_le_right _ _
            dsimp only [slack] at hle_min hle_δ; linarith
          · have hsumS : ∑ a ∈ S1, a1' a = ∑ a ∈ S1, a1 a :=
              Finset.sum_congr rfl fun a ha => by
                dsimp only [a1']; exact if_neg (fun h => hxS (by subst h; exact ha))
            rw [hsumS]; exact h60' S1 S2 S3 hmax
        by_cases hsat : ∑ a : Fin 4, a1' a = 1
        · exact ⟨a1', ha1'_ge, hsat, h60''⟩
        · have hδ_eq : δ = slack T0 := by
            dsimp only [δ]
            rcases min_cases (1 - ∑ a : Fin 4, a1 a) (slack T0) with ⟨h, _⟩ | ⟨h, _⟩
            · exfalso; apply hsat; rw [hsum_a1']; dsimp only [δ]; rw [h]; ring
            · exact h
          have hT0_tight : (∑ a ∈ T0.1, a1' a) + (∑ b ∈ T0.2.1, a2 b) + (∑ c ∈ T0.2.2, a3 c) = 2 := by
            have hxT0 : x ∈ T0.1 := (Finset.mem_filter.mp hT0_mem).2.2
            have hsumT : ∑ a ∈ T0.1, a1' a = (∑ a ∈ T0.1, a1 a) + δ := by
              have : ∑ a ∈ T0.1, a1' a = ∑ a ∈ T0.1, (a1 a + if a = x then δ else 0) :=
                Finset.sum_congr rfl fun a _ => by dsimp only [a1']; split_ifs <;> ring
              rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq' T0.1 x (fun _ => δ), if_pos hxT0]
            rw [hsumT, hδ_eq]; dsimp only [slack]; ring
          have hssub :
              Finset.univ.filter (fun T : Finset (Fin 4) × Finset (Fin 4) × Finset (Fin 4) =>
                MaxSumFreeTriple T.1 T.2.1 T.2.2 ∧
                (∑ a ∈ T.1, a1' a) + (∑ b ∈ T.2.1, a2 b) + (∑ c ∈ T.2.2, a3 c) < 2) ⊂
              Finset.univ.filter (fun T : Finset (Fin 4) × Finset (Fin 4) × Finset (Fin 4) =>
                MaxSumFreeTriple T.1 T.2.1 T.2.2 ∧
                (∑ a ∈ T.1, a1 a) + (∑ b ∈ T.2.1, a2 b) + (∑ c ∈ T.2.2, a3 c) < 2) := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨T0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hT0_mem).2.1,
                hx T0.1 T0.2.1 T0.2.2 (Finset.mem_filter.mp hT0_mem).2.1 (Finset.mem_filter.mp hT0_mem).2.2⟩,
                fun h => by have := (Finset.mem_filter.mp h).2.2; linarith⟩
            · intro T hT
              obtain ⟨hm, hlt'⟩ := (Finset.mem_filter.mp hT).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, ?_⟩
              have hle : ∑ a ∈ T.1, a1 a ≤ ∑ a ∈ T.1, a1' a := Finset.sum_le_sum fun a _ => ha1'_ge a
              linarith
          have hcard' := Finset.card_lt_card hssub
          obtain ⟨p, hp_ge, hp1, hp60⟩ := ih a1' a2 a3 ha1'_nn h2 h3 hs1'' hs2' hs3' h60'' (by omega)
          exact ⟨p, fun a => (ha1'_ge a).trans (hp_ge a), hp1, hp60⟩
      · exact ⟨a1, fun _ => le_rfl, le_antisymm hs1' (le_of_not_gt hlt), h60'⟩
  obtain ⟨p, hp_ge, hp1, hp60⟩ := hpad1 _ d1 d2 d3 h01 h02 h03 hs1 hs2 hs3 h60 le_rfl
  have hp0 : ∀ a, 0 ≤ p a := fun a => (h01 a).trans (hp_ge a)
  have hq60_in : ∀ S1 S2 S3, MaxSumFreeTriple S1 S2 S3 →
      (∑ a ∈ S1, d2 a) + (∑ b ∈ S2, d3 b) + (∑ c ∈ S3, p c) ≤ 2 := fun S1 S2 S3 hm => by
    have := hp60 S3 S1 S2 (maxSumFreeTriple_rot _ _ _ (maxSumFreeTriple_rot _ _ _ hm)); linarith
  obtain ⟨q, hq_ge, hq1, hq60⟩ := hpad1 _ d2 d3 p h02 h03 hp0 hs2 hs3 (le_of_eq hp1) hq60_in le_rfl
  have hq0 : ∀ b, 0 ≤ q b := fun b => (h02 b).trans (hq_ge b)
  have hr60_in : ∀ S1 S2 S3, MaxSumFreeTriple S1 S2 S3 →
      (∑ a ∈ S1, d3 a) + (∑ b ∈ S2, p b) + (∑ c ∈ S3, q c) ≤ 2 := fun S1 S2 S3 hm => by
    have := hq60 S3 S1 S2 (maxSumFreeTriple_rot _ _ _ (maxSumFreeTriple_rot _ _ _ hm)); linarith
  obtain ⟨r, hr_ge, hr1, hr60⟩ := hpad1 _ d3 p q h03 hp0 hq0 hs3 (le_of_eq hp1) (le_of_eq hq1) hr60_in le_rfl
  refine ⟨p, q, r, hp_ge, hq_ge, hr_ge, hp1, hq1, hr1, fun S1 S2 S3 hm => ?_⟩
  have := hr60 S3 S1 S2 (maxSumFreeTriple_rot _ _ _ (maxSumFreeTriple_rot _ _ _ hm)); linarith

/-- Identify `Fin 2 → ZMod 2` with `Fin 4` via `v ↦ (v 0).val + 2 * (v 1).val`. -/
def vec2ToFin4 (v : Fin 2 → ZMod 2) : Fin 4 :=
  ⟨(v 0).val + 2 * (v 1).val, by have h0 := (v 0).val_lt; have h1 := (v 1).val_lt; omega⟩

/-- Inverse map `Fin 4 → (Fin 2 → ZMod 2)`. -/
def fin4ToVec2 (a : Fin 4) : Fin 2 → ZMod 2 :=
  ![((a.1 % 2 : ℕ) : ZMod 2), ((a.1 / 2 : ℕ) : ZMod 2)]

lemma vec2ToFin4_fin4ToVec2 (a : Fin 4) : vec2ToFin4 (fin4ToVec2 a) = a := by revert a; decide
lemma fin4ToVec2_vec2ToFin4 (v : Fin 2 → ZMod 2) : fin4ToVec2 (vec2ToFin4 v) = v := by revert v; decide
lemma vec2ToFin4_add (u v : Fin 2 → ZMod 2) :
    vec2ToFin4 (u + v) = xor4 (vec2ToFin4 u) (vec2ToFin4 v) := by revert u v; decide
lemma fin4ToVec2_xor4 (a b : Fin 4) : fin4ToVec2 (xor4 a b) = fin4ToVec2 a + fin4ToVec2 b := by
  revert a b; decide

set_option maxHeartbeats 600000 in
/-- **Theorem 1(b)(iv), case `(d = 2, N = 2)` over `𝔽₂`:**
Every binary VLSA instance over `ZMod 2` with `N = 2` and adapted basis `B : AdaptedBasis inst 2`
satisfies full unrestricted collapse `R_ind = R_lin = P_bin`. -/
theorem thm_collapse_b_iv_N2 {M K : ℕ} (inst : VLSAInstance (ZMod 2) M 2 K)
    (B : AdaptedBasis inst 2) :
    inst.R_ind = inst.R_lin ∧ inst.R_lin = inst.P_bin := by
  classical
  have h1 : inst.P_bin ⊆ inst.R_lin := P_bin_sub_R_lin inst
  have h2 : inst.R_lin ⊆ inst.R_ind := R_lin_sub_R_ind inst
  suffices hsub : inst.R_ind ⊆ inst.P_bin by
    exact ⟨Set.Subset.antisymm (hsub.trans h1) h2, Set.Subset.antisymm (h2.trans hsub) h1⟩
  have hH_sub : inst.H_set ⊆ inst.P_bin := by
    rintro h ⟨ℓ, s, rfl⟩
    have hℓR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr s.hL
    let U := Matrix (Fin 2) (Fin ℓ) (ZMod 2)
    let P : ProbDist U := ProbDist.uniform (α := U)
    have hlog2 : log2 (Fintype.card (ZMod 2) : ℝ) = 1 := by
      rw [ZMod.card]; norm_num; unfold log2; exact div_self (ne_of_gt (Real.log_pos (by norm_num)))
    -- Extract `F1, F2 : U → (Fin ℓ → ZMod 2)` via `B.spans_kerF`!
    have hdecomp : ∃ (F1 F2 : U → (Fin ℓ → ZMod 2)),
        ∀ (u : U) (k : Fin K) (j : Fin ℓ),
          s.toFun u k j = B.H1 k 0 * u 0 j + B.H1 k 1 * u 1 j + B.H2 k 0 * F1 u j + B.H2 k 1 * F2 u j := by
      have hcol : ∀ (u : U) (j : Fin ℓ),
          ∃ (v : Fin 2 → ZMod 2), ∀ k : Fin K,
            s.toFun u k j = B.H1 k 0 * u 0 j + B.H1 k 1 * u 1 j + B.H2 k 0 * v 0 + B.H2 k 1 * v 1 := by
        intro u j
        have hF0 : inst.F.mulVec (fun k => s.toFun u k j) = 0 := by
          ext m; have := congrFun (congrFun (s.ker_F u) m) j
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
        obtain ⟨c1, c2, hcw⟩ := B.spans_kerF (fun k => s.toFun u k j) hF0
        have hc1_eq : c1 = fun i => u i j := by
          have := congrArg inst.G.mulVec hcw
          rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            B.GH1, B.GH2, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero] at this
          ext i
          have h1 := congrFun this i
          have h2 := congrFun (congrFun (s.sec_G u) i) j
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h1.symm.trans h2
        refine ⟨c2, fun k => ?_⟩
        have hk := congrFun hcw k
        simpa [hc1_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_assoc] using hk
      choose v hv using hcol
      exact ⟨fun u j => v u j 0, fun u j => v u j 1, fun u k j => hv u j k⟩
    obtain ⟨F1, F2, hF12⟩ := hdecomp
    let Z1 : Fin 4 → U → (Fin ℓ → ZMod 2) := fun a u j =>
      F1 u j + fin4ToVec2 a 0 * u 0 j + fin4ToVec2 a 1 * u 1 j
    let Z2 : Fin 4 → U → (Fin ℓ → ZMod 2) := fun b u j =>
      F2 u j + fin4ToVec2 b 0 * u 0 j + fin4ToVec2 b 1 * u 1 j
    let Z3 : Fin 4 → U → (Fin ℓ → ZMod 2) := fun c u j =>
      F1 u j + F2 u j + fin4ToVec2 c 0 * u 0 j + fin4ToVec2 c 1 * u 1 j
    let d1 : Fin 4 → ℝ := fun a => 1 - H2 P (Z1 a) / (ℓ : ℝ)
    let d2 : Fin 4 → ℝ := fun b => 1 - H2 P (Z2 b) / (ℓ : ℝ)
    let d3 : Fin 4 → ℝ := fun c => 1 - H2 P (Z3 c) / (ℓ : ℝ)
    have hlog2_pow2 : ∀ n : ℕ, log2 ((2 : ℝ) ^ n) = (n : ℝ) := fun n => by
      unfold log2; rw [Real.log_pow, mul_div_assoc, div_self (ne_of_gt (Real.log_pos (by norm_num))), mul_one]
    have hH2_le_ell : ∀ (f : U → (Fin ℓ → ZMod 2)), H2 P f ≤ (ℓ : ℝ) := fun f => by
      have h := H2_le_log2_card P f
      have hcard : (Fintype.card (Fin ℓ → ZMod 2) : ℝ) = (2 : ℝ) ^ ℓ := by
        simp [ZMod.card]
      rw [hcard, hlog2_pow2] at h; exact h
    have hd1_nn : ∀ a, 0 ≤ d1 a := fun a => by dsimp only [d1]; rw [sub_nonneg, div_le_one hℓR]; exact hH2_le_ell _
    have hd2_nn : ∀ b, 0 ≤ d2 b := fun b => by dsimp only [d2]; rw [sub_nonneg, div_le_one hℓR]; exact hH2_le_ell _
    have hd3_nn : ∀ c, 0 ≤ d3 c := fun c => by dsimp only [d3]; rw [sub_nonneg, div_le_one hℓR]; exact hH2_le_ell _
    have hU_ent : H2 P (id : U → U) = 2 * (ℓ : ℝ) := by
      have hunif : H2 P (id : U → U) = log2 (Fintype.card U : ℝ) := by
        have h1 := H2_uniform (α := U)
        simpa [P] using h1
      rw [hunif]
      have hcard : (Fintype.card U : ℝ) = (2 : ℝ) ^ (2 * ℓ) := by
        change (Fintype.card (Fin 2 → Fin ℓ → ZMod 2) : ℝ) = (2 : ℝ) ^ (2 * ℓ)
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card,
          Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm]
      rw [hcard, hlog2_pow2]; push_cast; ring
    have hcube : ∀ (F : U → (Fin ℓ → ZMod 2)),
        3 * (ℓ : ℝ) ≤ ∑ a : Fin 4, H2 P (fun u j => F u j + fin4ToVec2 a 0 * u 0 j + fin4ToVec2 a 1 * u 1 j) := by
      intro F
      have hcs := (hypercube_submodularity (Fq := ZMod 2) P 2 (by omega) F (fun u : U => u)
        (by change H2 P (id : U → U) = _; rw [hU_ent, hlog2]; push_cast; ring)).2
      dsimp only at hcs
      rw [hlog2, mul_one] at hcs
      have hsum_eq : ∑ t : Fin 2 → Bool,
          H2 P (fun u : U => F u + ∑ i : Fin 2, if t i then u i else 0) =
          ∑ a : Fin 4, H2 P (fun u j => F u j + fin4ToVec2 a 0 * u 0 j + fin4ToVec2 a 1 * u 1 j) := by
        refine Fintype.sum_equiv
          ⟨fun t => vec2ToFin4 (fun i => if t i then 1 else 0),
           fun a i => fin4ToVec2 a i == 1,
           fun t => by revert t; decide,
           fun a => by revert a; decide⟩ _ _ (fun t => ?_)
        congr 1; funext u; ext j
        simp only [Pi.add_apply, Fin.sum_univ_two, Equiv.coe_fn_mk]
        have h0 : fin4ToVec2 (vec2ToFin4 (fun i => if t i then (1 : ZMod 2) else 0)) 0 = if t 0 then 1 else 0 :=
          congrFun (fin4ToVec2_vec2ToFin4 _) 0
        have h1 : fin4ToVec2 (vec2ToFin4 (fun i => if t i then (1 : ZMod 2) else 0)) 1 = if t 1 then 1 else 0 :=
          congrFun (fin4ToVec2_vec2ToFin4 _) 1
        rw [h0, h1]
        cases t 0 <;> cases t 1 <;> simp [add_assoc]
      have hcs' : ((2 ^ 2 - 1 : ℕ) : ℝ) * (ℓ : ℝ) ≤
          ∑ t : Fin 2 → Bool, H2 P (fun u : U => F u + ∑ i : Fin 2, if t i then u i else 0) := hcs
      rw [hsum_eq] at hcs'
      have hcast : ((2 ^ 2 - 1 : ℕ) : ℝ) = 3 := by norm_num
      rw [hcast] at hcs'; exact hcs'
    have hsum_d1 : ∑ a : Fin 4, d1 a ≤ 1 := by
      have h := hcube F1
      have hsum : ∑ a : Fin 4, d1 a = 4 - (∑ a : Fin 4, H2 P (Z1 a)) / (ℓ : ℝ) := by
        simp only [d1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, ← Finset.sum_div]; push_cast; rfl
      have hdiv : 3 ≤ (∑ a : Fin 4, H2 P (Z1 a)) / (ℓ : ℝ) := (le_div_iff₀ hℓR).mpr (by linarith)
      linarith
    have hsum_d2 : ∑ b : Fin 4, d2 b ≤ 1 := by
      have h := hcube F2
      have hsum : ∑ b : Fin 4, d2 b = 4 - (∑ b : Fin 4, H2 P (Z2 b)) / (ℓ : ℝ) := by
        simp only [d2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, ← Finset.sum_div]; push_cast; rfl
      have hdiv : 3 ≤ (∑ b : Fin 4, H2 P (Z2 b)) / (ℓ : ℝ) := (le_div_iff₀ hℓR).mpr (by linarith)
      linarith
    have hsum_d3 : ∑ c : Fin 4, d3 c ≤ 1 := by
      have h := hcube (fun u j => F1 u j + F2 u j)
      have hsum : ∑ c : Fin 4, d3 c = 4 - (∑ c : Fin 4, H2 P (Z3 c)) / (ℓ : ℝ) := by
        simp only [d3, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, ← Finset.sum_div]; push_cast; rfl
      have hdiv : 3 ≤ (∑ c : Fin 4, H2 P (Z3 c)) / (ℓ : ℝ) := (le_div_iff₀ hℓR).mpr (by linarith)
      linarith
    have hchar2 : ∀ x : ZMod 2, x + x = 0 := by decide
    have hZ_add : ∀ (a b : Fin 4) (u : U) (j : Fin ℓ), Z1 a u j + Z2 b u j = Z3 (xor4 a b) u j := by
      intro a b u j; simp only [Z1, Z2, Z3, fin4ToVec2_xor4, Pi.add_apply]; ring
    have hZ2_sub : ∀ (a c : Fin 4) (u : U) (j : Fin ℓ), Z1 a u j + Z3 c u j = Z2 (xor4 a c) u j := by
      intro a c u j; simp only [Z1, Z2, Z3, fin4ToVec2_xor4, Pi.add_apply]
      have : F1 u j + fin4ToVec2 a 0 * u 0 j + fin4ToVec2 a 1 * u 1 j +
          (F1 u j + F2 u j + fin4ToVec2 c 0 * u 0 j + fin4ToVec2 c 1 * u 1 j) =
          (F1 u j + F1 u j) + (F2 u j + (fin4ToVec2 a 0 + fin4ToVec2 c 0) * u 0 j +
          (fin4ToVec2 a 1 + fin4ToVec2 c 1) * u 1 j) := by ring
      rw [this, hchar2, zero_add]
    have hZ1_sub : ∀ (b c : Fin 4) (u : U) (j : Fin ℓ), Z2 b u j + Z3 c u j = Z1 (xor4 b c) u j := by
      intro b c u j; simp only [Z1, Z2, Z3, fin4ToVec2_xor4, Pi.add_apply]
      have : F2 u j + fin4ToVec2 b 0 * u 0 j + fin4ToVec2 b 1 * u 1 j +
          (F1 u j + F2 u j + fin4ToVec2 c 0 * u 0 j + fin4ToVec2 c 1 * u 1 j) =
          (F2 u j + F2 u j) + (F1 u j + (fin4ToVec2 b 0 + fin4ToVec2 c 0) * u 0 j +
          (fin4ToVec2 b 1 + fin4ToVec2 c 1) * u 1 j) := by ring
      rw [this, hchar2, zero_add]
    have hH2_lin : ∀ (v : Fin 2 → ZMod 2), v ≠ 0 →
        H2 P (fun u : U => fun j : Fin ℓ => v 0 * u 0 j + v 1 * u 1 j) = (ℓ : ℝ) := by
      intro v hv
      have hsurj : Function.Surjective (fun u : U => fun j : Fin ℓ => v 0 * u 0 j + v 1 * u 1 j) := by
        intro y
        by_cases hv0 : v 0 = 1
        · refine ⟨Matrix.of ![y, 0], ?_⟩; ext j; simp [hv0]
        · have hv0' : v 0 = 0 := by generalize v 0 = x at hv0 ⊢; revert x hv0; decide
          have hv1' : v 1 = 1 := by
            by_contra h1
            have hv10 : v 1 = 0 := by generalize v 1 = x at h1 ⊢; revert x h1; decide
            exact hv (by ext i; fin_cases i <;> assumption)
          refine ⟨Matrix.of ![0, y], ?_⟩; ext j; simp [hv0', hv1']
      let Lmap : U →ₗ[ZMod 2] (Fin ℓ → ZMod 2) :=
        { toFun := fun u j => v 0 * u 0 j + v 1 * u 1 j
          map_add' := fun u1 u2 => by ext j; change v 0 * (u1 0 j + u2 0 j) + v 1 * (u1 1 j + u2 1 j) = (v 0 * u1 0 j + v 1 * u1 1 j) + (v 0 * u2 0 j + v 1 * u2 1 j); ring
          map_smul' := fun c u => by ext j; change v 0 * (c * u 0 j) + v 1 * (c * u 1 j) = c * (v 0 * u 0 j + v 1 * u 1 j); ring }
      have hHq := Hq_linearMap_uniform Lmap
      have hH2eq : H2 P (fun u : U => fun j : Fin ℓ => v 0 * u 0 j + v 1 * u 1 j) = Hq (Fintype.card (ZMod 2)) P Lmap := by
        unfold Hq; rw [hlog2, div_one]; rfl
      rw [hH2eq, hHq, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
    have h60 : ∀ S1 S2 S3 : Finset (Fin 4), MaxSumFreeTriple S1 S2 S3 →
        (∑ a ∈ S1, d1 a) + (∑ b ∈ S2, d2 b) + (∑ c ∈ S3, d3 c) ≤ 2 := by
      intro S1 S2 S3 hm
      rcases hm.2 with ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩
      · have hchar : ∀ A1 A2 A3 : Finset (Fin 4), MaxSumFreeTriple A1 A2 A3 →
            A1.card = 1 → A2.card = 1 → ∃ a b : Fin 4, A1 = {a} ∧ A2 = {b} ∧ A3 = Finset.univ.erase (xor4 a b) := by
          decide
        obtain ⟨a, b, rfl, rfl, rfl⟩ := hchar S1 S2 S3 hm hc1 hc2
        have hle1 : H2 P (Z3 (xor4 a b)) ≤ H2 P (Z1 a) + H2 P (Z2 b) := by
          have hmap : H2 P (Z3 (xor4 a b)) ≤ H2 P (fun u => (Z1 a u, Z2 b u)) := by
            have := H2_map_le P (fun u => (Z1 a u, Z2 b u)) (fun p j => p.1 j + p.2 j)
            convert this using 1; congr 1; ext u j; exact (hZ_add a b u j).symm
          exact hmap.trans (H2_pair_le_add P (Z1 a) (Z2 b))
        have h3 := hcube (fun u j => F1 u j + F2 u j)
        have herase := Finset.add_sum_erase Finset.univ (fun c => H2 P (Z3 c)) (Finset.mem_univ (xor4 a b))
        have hsum_d3' : ∑ c ∈ Finset.univ.erase (xor4 a b), d3 c =
            3 - (∑ c ∈ Finset.univ.erase (xor4 a b), H2 P (Z3 c)) / (ℓ : ℝ) := by
          simp only [d3, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div]; norm_num
        simp only [Finset.sum_singleton, hsum_d3', d1, d2]
        have hdiv : 3 ≤ (H2 P (Z1 a) + H2 P (Z2 b) + ∑ c ∈ Finset.univ.erase (xor4 a b), H2 P (Z3 c)) / (ℓ : ℝ) := by
          rw [le_div_iff₀ hℓR]; linarith
        linarith [show H2 P (Z1 a) / (ℓ : ℝ) + H2 P (Z2 b) / (ℓ : ℝ) +
          (∑ c ∈ Finset.univ.erase (xor4 a b), H2 P (Z3 c)) / (ℓ : ℝ) =
          (H2 P (Z1 a) + H2 P (Z2 b) + ∑ c ∈ Finset.univ.erase (xor4 a b), H2 P (Z3 c)) / (ℓ : ℝ) by ring]
      · have hchar : ∀ A1 A2 A3 : Finset (Fin 4), MaxSumFreeTriple A1 A2 A3 →
            A1.card = 1 → A3.card = 1 → ∃ a c : Fin 4, A1 = {a} ∧ A2 = Finset.univ.erase (xor4 a c) ∧ A3 = {c} := by
          decide
        obtain ⟨a, c, rfl, rfl, rfl⟩ := hchar S1 S2 S3 hm hc1 hc3
        have hle1 : H2 P (Z2 (xor4 a c)) ≤ H2 P (Z1 a) + H2 P (Z3 c) := by
          have hmap : H2 P (Z2 (xor4 a c)) ≤ H2 P (fun u => (Z1 a u, Z3 c u)) := by
            have := H2_map_le P (fun u => (Z1 a u, Z3 c u)) (fun p j => p.1 j + p.2 j)
            convert this using 1; congr 1; ext u j; exact (hZ2_sub a c u j).symm
          exact hmap.trans (H2_pair_le_add P (Z1 a) (Z3 c))
        have h2 := hcube F2
        have herase := Finset.add_sum_erase Finset.univ (fun b => H2 P (Z2 b)) (Finset.mem_univ (xor4 a c))
        have hsum_d2' : ∑ b ∈ Finset.univ.erase (xor4 a c), d2 b =
            3 - (∑ b ∈ Finset.univ.erase (xor4 a c), H2 P (Z2 b)) / (ℓ : ℝ) := by
          simp only [d2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div]; norm_num
        simp only [Finset.sum_singleton, hsum_d2', d1, d3]
        have hdiv : 3 ≤ (H2 P (Z1 a) + H2 P (Z3 c) + ∑ b ∈ Finset.univ.erase (xor4 a c), H2 P (Z2 b)) / (ℓ : ℝ) := by
          rw [le_div_iff₀ hℓR]; linarith
        linarith [show H2 P (Z1 a) / (ℓ : ℝ) + (∑ b ∈ Finset.univ.erase (xor4 a c), H2 P (Z2 b)) / (ℓ : ℝ) +
          H2 P (Z3 c) / (ℓ : ℝ) =
          (H2 P (Z1 a) + H2 P (Z3 c) + ∑ b ∈ Finset.univ.erase (xor4 a c), H2 P (Z2 b)) / (ℓ : ℝ) by ring]
      · obtain ⟨b, c, rfl, rfl, rfl⟩ := maxSumFree_card3 S1 S2 S3 hm hc1
        have hle1 : H2 P (Z1 (xor4 b c)) ≤ H2 P (Z2 b) + H2 P (Z3 c) := by
          have hmap : H2 P (Z1 (xor4 b c)) ≤ H2 P (fun u => (Z2 b u, Z3 c u)) := by
            have := H2_map_le P (fun u => (Z2 b u, Z3 c u)) (fun p j => p.1 j + p.2 j)
            convert this using 1; congr 1; ext u j; exact (hZ1_sub b c u j).symm
          exact hmap.trans (H2_pair_le_add P (Z2 b) (Z3 c))
        have h1 := hcube F1
        have herase := Finset.add_sum_erase Finset.univ (fun a => H2 P (Z1 a)) (Finset.mem_univ (xor4 b c))
        have hsum_d1' : ∑ a ∈ Finset.univ.erase (xor4 b c), d1 a =
            3 - (∑ a ∈ Finset.univ.erase (xor4 b c), H2 P (Z1 a)) / (ℓ : ℝ) := by
          simp only [d1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div]; norm_num
        simp only [Finset.sum_singleton, hsum_d1', d2, d3]
        have hdiv : 3 ≤ (H2 P (Z2 b) + H2 P (Z3 c) + ∑ a ∈ Finset.univ.erase (xor4 b c), H2 P (Z1 a)) / (ℓ : ℝ) := by
          rw [le_div_iff₀ hℓR]; linarith
        linarith [show (∑ a ∈ Finset.univ.erase (xor4 b c), H2 P (Z1 a)) / (ℓ : ℝ) + H2 P (Z2 b) / (ℓ : ℝ) +
          H2 P (Z3 c) / (ℓ : ℝ) =
          (H2 P (Z2 b) + H2 P (Z3 c) + ∑ a ∈ Finset.univ.erase (xor4 b c), H2 P (Z1 a)) / (ℓ : ℝ) by ring]
      · obtain ⟨a1, a2, a3, v, hv0, hw0, hwv, rfl, rfl, rfl⟩ := maxSumFree_card2_coset S1 S2 S3 hm hc1
        let P1 : U → (Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2) := fun u => (Z1 a1 u, Z1 (xor4 a1 v) u)
        let P2 : U → (Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2) := fun u => (Z2 a2 u, Z2 (xor4 a2 v) u)
        let P3 : U → (Fin ℓ → ZMod 2) × (Fin ℓ → ZMod 2) := fun u => (Z3 a3 u, Z3 (xor4 a3 v) u)
        let L_v : U → (Fin ℓ → ZMod 2) := fun u j => fin4ToVec2 v 0 * u 0 j + fin4ToVec2 v 1 * u 1 j
        let w : Fin 4 := xor4 (xor4 a1 a2) a3
        let L_w : U → (Fin ℓ → ZMod 2) := fun u j => fin4ToVec2 w 0 * u 0 j + fin4ToVec2 w 1 * u 1 j
        have hdet1 : ∀ u, (fun j => (P1 u).1 j + (P1 u).2 j) = L_v u := fun u => by
          ext j; simp only [P1, Z1, L_v, fin4ToVec2_xor4, Pi.add_apply]
          have : F1 u j + fin4ToVec2 a1 0 * u 0 j + fin4ToVec2 a1 1 * u 1 j +
              (F1 u j + (fin4ToVec2 a1 0 + fin4ToVec2 v 0) * u 0 j +
              (fin4ToVec2 a1 1 + fin4ToVec2 v 1) * u 1 j) =
              (F1 u j + F1 u j) + (fin4ToVec2 a1 0 + fin4ToVec2 a1 0) * u 0 j +
              (fin4ToVec2 a1 1 + fin4ToVec2 a1 1) * u 1 j +
              (fin4ToVec2 v 0 * u 0 j + fin4ToVec2 v 1 * u 1 j) := by ring
          rw [this, hchar2, hchar2, hchar2]; ring
        have hdet2 : ∀ u, (fun j => (P2 u).1 j + (P2 u).2 j) = L_v u := fun u => by
          ext j; simp only [P2, Z2, L_v, fin4ToVec2_xor4, Pi.add_apply]
          have : F2 u j + fin4ToVec2 a2 0 * u 0 j + fin4ToVec2 a2 1 * u 1 j +
              (F2 u j + (fin4ToVec2 a2 0 + fin4ToVec2 v 0) * u 0 j +
              (fin4ToVec2 a2 1 + fin4ToVec2 v 1) * u 1 j) =
              (F2 u j + F2 u j) + (fin4ToVec2 a2 0 + fin4ToVec2 a2 0) * u 0 j +
              (fin4ToVec2 a2 1 + fin4ToVec2 a2 1) * u 1 j +
              (fin4ToVec2 v 0 * u 0 j + fin4ToVec2 v 1 * u 1 j) := by ring
          rw [this, hchar2, hchar2, hchar2]; ring
        have hdet3 : ∀ u, (fun j => (P3 u).1 j + (P3 u).2 j) = L_v u := fun u => by
          ext j; simp only [P3, Z3, L_v, fin4ToVec2_xor4, Pi.add_apply]
          have : F1 u j + F2 u j + fin4ToVec2 a3 0 * u 0 j + fin4ToVec2 a3 1 * u 1 j +
              (F1 u j + F2 u j + (fin4ToVec2 a3 0 + fin4ToVec2 v 0) * u 0 j +
              (fin4ToVec2 a3 1 + fin4ToVec2 v 1) * u 1 j) =
              (F1 u j + F1 u j) + (F2 u j + F2 u j) + (fin4ToVec2 a3 0 + fin4ToVec2 a3 0) * u 0 j +
              (fin4ToVec2 a3 1 + fin4ToVec2 a3 1) * u 1 j +
              (fin4ToVec2 v 0 * u 0 j + fin4ToVec2 v 1 * u 1 j) := by ring
          simp only [this, hchar2, zero_add, add_zero, zero_mul]
        have hdet_w : ∀ u, (fun j => (P1 u).1 j + (P2 u).1 j + (P3 u).1 j) = L_w u := fun u => by
          ext j; simp only [P1, P2, P3, Z1, Z2, Z3, L_w, w, fin4ToVec2_xor4, Pi.add_apply]
          have h1 : F1 u j + fin4ToVec2 a1 0 * u 0 j + fin4ToVec2 a1 1 * u 1 j +
              (F2 u j + fin4ToVec2 a2 0 * u 0 j + fin4ToVec2 a2 1 * u 1 j) +
              (F1 u j + F2 u j + fin4ToVec2 a3 0 * u 0 j + fin4ToVec2 a3 1 * u 1 j) =
              (F1 u j + F1 u j) + (F2 u j + F2 u j) +
              ((fin4ToVec2 a1 0 + fin4ToVec2 a2 0 + fin4ToVec2 a3 0) * u 0 j +
               (fin4ToVec2 a1 1 + fin4ToVec2 a2 1 + fin4ToVec2 a3 1) * u 1 j) := by ring
          rw [h1, hchar2, hchar2, zero_add, zero_add]
        have hvw_inj : Function.Injective (fun u : U => (L_v u, L_w u)) := by
          intro u1 u2 heq
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
          have hlin : ∀ (v w : Fin 4) (x0 x1 y0 y1 : ZMod 2),
              v ≠ 0 → w ≠ 0 → w ≠ v →
              fin4ToVec2 v 0 * x0 + fin4ToVec2 v 1 * x1 = fin4ToVec2 v 0 * y0 + fin4ToVec2 v 1 * y1 →
              fin4ToVec2 w 0 * x0 + fin4ToVec2 w 1 * x1 = fin4ToVec2 w 0 * y0 + fin4ToVec2 w 1 * y1 →
              x0 = y0 ∧ x1 = y1 := by decide
          ext i j
          have ⟨h0, h1'⟩ := hlin v w (u1 0 j) (u1 1 j) (u2 0 j) (u2 1 j) hv0 hw0 hwv
            (congrFun h1 j) (congrFun h2 j)
          fin_cases i; exact h0; exact h1'
        have hsub1 : H2 P L_v + H2 P (fun u => (P1 u, P2 u)) ≤ H2 P P1 + H2 P P2 := by
          have hs := H2_submod P P1 P2 L_v
          have h1 : H2 P (fun u => (P1 u, L_v u)) = H2 P P1 := by
            have := H2_pair_det P P1 (fun p j => p.1 j + p.2 j)
            convert this using 1; congr 1; funext u; exact Prod.ext rfl (hdet1 u).symm
          have h2 : H2 P (fun u => (P2 u, L_v u)) = H2 P P2 := by
            have := H2_pair_det P P2 (fun p j => p.1 j + p.2 j)
            convert this using 1; congr 1; funext u; exact Prod.ext rfl (hdet2 u).symm
          have h3 : H2 P (fun u => (P1 u, P2 u)) ≤ H2 P (fun u => (P1 u, P2 u, L_v u)) :=
            H2_map_le P (fun u => (P1 u, P2 u, L_v u)) (fun p => (p.1, p.2.1))
          linarith
        have hsub2 : H2 P L_v + H2 P (fun u => ((P1 u, P2 u), P3 u)) ≤ H2 P (fun u => (P1 u, P2 u)) + H2 P P3 := by
          have hs := H2_submod P (fun u => (P1 u, P2 u)) P3 L_v
          have h1 : H2 P (fun u => ((P1 u, P2 u), L_v u)) = H2 P (fun u => (P1 u, P2 u)) := by
            have := H2_pair_det P (fun u => (P1 u, P2 u)) (fun p j => p.1.1 j + p.1.2 j)
            convert this using 1; congr 1; funext u; exact Prod.ext rfl (hdet1 u).symm
          have h2 : H2 P (fun u => (P3 u, L_v u)) = H2 P P3 := by
            have := H2_pair_det P P3 (fun p j => p.1 j + p.2 j)
            convert this using 1; congr 1; funext u; exact Prod.ext rfl (hdet3 u).symm
          have h3 : H2 P (fun u => ((P1 u, P2 u), P3 u)) ≤ H2 P (fun u => ((P1 u, P2 u), P3 u, L_v u)) :=
            H2_map_le P (fun u => ((P1 u, P2 u), P3 u, L_v u)) (fun p => (p.1, p.2.1))
          linarith
        have hLv_eq : H2 P L_v = (ℓ : ℝ) := hH2_lin (fin4ToVec2 v) (fun h => hv0 (by
          rw [← vec2ToFin4_fin4ToVec2 v, h]; decide))
        have hU_le : 2 * (ℓ : ℝ) ≤ H2 P (fun u => ((P1 u, P2 u), P3 u)) := by
          have hmap : H2 P (fun u : U => (L_v u, L_w u)) ≤ H2 P (fun u => ((P1 u, P2 u), P3 u)) := by
            have := H2_map_le P (fun u => ((P1 u, P2 u), P3 u))
              (fun p => ((fun j => p.1.1.1 j + p.1.1.2 j), (fun j => p.1.1.1 j + p.1.2.1 j + p.2.1 j)))
            convert this using 1; congr 1; funext u; exact Prod.ext (hdet1 u).symm (hdet_w u).symm
          have hbij : H2 P (id : U → U) ≤ H2 P (fun u : U => (L_v u, L_w u)) := by
            obtain ⟨g, hg⟩ := hvw_inj.hasLeftInverse
            have := H2_map_le P (fun u : U => (L_v u, L_w u)) g
            convert this using 1; congr 1; funext u; exact (hg u).symm
          linarith [hU_ent]
        have hP1 : H2 P P1 ≤ H2 P (Z1 a1) + H2 P (Z1 (xor4 a1 v)) := H2_pair_le_add P _ _
        have hP2 : H2 P P2 ≤ H2 P (Z2 a2) + H2 P (Z2 (xor4 a2 v)) := H2_pair_le_add P _ _
        have hP3 : H2 P P3 ≤ H2 P (Z3 a3) + H2 P (Z3 (xor4 a3 v)) := H2_pair_le_add P _ _
        have hne_aux : ∀ a v : Fin 4, v ≠ 0 → a ≠ xor4 a v := by decide
        have hne1 : a1 ≠ xor4 a1 v := hne_aux a1 v hv0
        have hne2 : a2 ≠ xor4 a2 v := hne_aux a2 v hv0
        have hne3 : a3 ≠ xor4 a3 v := hne_aux a3 v hv0
        simp only [Finset.sum_pair hne1, Finset.sum_pair hne2, Finset.sum_pair hne3, d1, d2, d3]
        have hdiv : 4 ≤ (H2 P (Z1 a1) + H2 P (Z1 (xor4 a1 v)) + H2 P (Z2 a2) + H2 P (Z2 (xor4 a2 v)) +
            H2 P (Z3 a3) + H2 P (Z3 (xor4 a3 v))) / (ℓ : ℝ) := by
          rw [le_div_iff₀ hℓR]; linarith
        linarith [show H2 P (Z1 a1) / (ℓ : ℝ) + H2 P (Z1 (xor4 a1 v)) / (ℓ : ℝ) +
          H2 P (Z2 a2) / (ℓ : ℝ) + H2 P (Z2 (xor4 a2 v)) / (ℓ : ℝ) +
          H2 P (Z3 a3) / (ℓ : ℝ) + H2 P (Z3 (xor4 a3 v)) / (ℓ : ℝ) =
          (H2 P (Z1 a1) + H2 P (Z1 (xor4 a1 v)) + H2 P (Z2 a2) + H2 P (Z2 (xor4 a2 v)) +
           H2 P (Z3 a3) + H2 P (Z3 (xor4 a3 v))) / (ℓ : ℝ) by ring]
    obtain ⟨p, q, r, hp_ge, hq_ge, hr_ge, hp1, hq1, hr1, hpqr60⟩ :=
      lem_padding d1 d2 d3 hd1_nn hd2_nn hd3_nn hsum_d1 hsum_d2 hsum_d3 h60
    have hp0 : ∀ a, 0 ≤ p a := fun a => (hd1_nn a).trans (hp_ge a)
    have hq0 : ∀ b, 0 ≤ q b := fun b => (hd2_nn b).trans (hq_ge b)
    have hr0 : ∀ c, 0 ≤ r c := fun c => (hd3_nn c).trans (hr_ge c)
    have hcuts : ∀ (H0 H1 : Finset (Fin 4)),
        (H0 = {0, 1} ∧ H1 = {2, 3}) ∨ (H0 = {0, 2} ∧ H1 = {1, 3}) ∨ (H0 = {0, 3} ∧ H1 = {1, 2}) →
        ∀ (b1 b2 b3 : Bool), (b1.xor b2).xor b3 = true →
          (∑ a ∈ (if b1 then H1 else H0), p a) +
          (∑ b ∈ (if b2 then H1 else H0), q b) +
          (∑ c ∈ (if b3 then H1 else H0), r c) ≤ 2 := by
      intro H0 H1 hH b1 b2 b3 hb
      apply hpqr60
      rcases hH with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (revert b1 b2 b3 hb; decide)
    have hmem_D16 := delta4_12cuts_mem_conv_D16 p q r hp0 hq0 hr0 hp1 hq1 hr1 hcuts
    let D16Pair : Fin 4 × Fin 4 → (Fin 12 → ℝ) := fun ab => D16Vec ab.1 ab.2
    have hmem_fin : (fun t : Fin 12 => if h1 : t.1 < 4 then p ⟨t.1, h1⟩
        else if h2 : t.1 < 8 then q ⟨t.1 - 4, by omega⟩ else r ⟨t.1 - 8, by omega⟩) ∈
        convexHull ℝ (Finset.image D16Pair (Finset.univ : Finset (Fin 4 × Fin 4)) : Set (Fin 12 → ℝ)) := by
      convert hmem_D16 using 2; ext x; simp [D16Pair]
    rw [Finset.convexHull_eq] at hmem_fin
    obtain ⟨w', hw'0, hw'1, hw'eq⟩ := hmem_fin
    have hD16_inj : Function.Injective D16Pair := by
      intro ⟨a1, b1⟩ ⟨a2, b2⟩ heq
      have h1 := congrFun heq ⟨a1.1, by omega⟩
      have h2 := congrFun heq ⟨b1.1 + 4, by omega⟩
      simp only [D16Pair, D16Vec, a1.2, ↓reduceIte, show ¬(b1.1 + 4 < 4) by omega, show b1.1 + 4 < 8 by omega,
        Nat.add_sub_cancel] at h1 h2
      have ha : a1 = a2 := by
        by_contra hne; have : a1.1 ≠ a2.1 := fun h => hne (Fin.ext h)
        rw [if_neg this] at h1; norm_num at h1
      have hb : b1 = b2 := by
        by_contra hne; have : b1.1 ≠ b2.1 := fun h => hne (Fin.ext h)
        rw [if_neg this] at h2; norm_num at h2
      exact Prod.ext ha hb
    let w : Fin 4 × Fin 4 → ℝ := fun ab => w' (D16Pair ab)
    have hw0 : ∀ ab, 0 ≤ w ab := fun ab => hw'0 (D16Pair ab) (Finset.mem_image_of_mem _ (Finset.mem_univ ab))
    have hw1 : ∑ ab : Fin 4 × Fin 4, w ab = 1 := by
      simpa only [w] using (Finset.sum_image (f := w') (g := D16Pair) (fun _ _ _ _ h => hD16_inj h)).symm.trans hw'1
    have hpqr_eq : ∀ t : Fin 12,
        (if h1 : t.1 < 4 then p ⟨t.1, h1⟩ else if h2 : t.1 < 8 then q ⟨t.1 - 4, by omega⟩
          else r ⟨t.1 - 8, by omega⟩) = ∑ ab : Fin 4 × Fin 4, w ab * D16Pair ab t := by
      intro t
      have h := congrFun hw'eq t
      simp only [Finset.centerMass, hw'1, inv_one, id_eq, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, one_mul] at h
      have himg : ∑ x ∈ Finset.image D16Pair (Finset.univ : Finset (Fin 4 × Fin 4)), w' x * x t =
          ∑ ab : Fin 4 × Fin 4, w ab * D16Pair ab t :=
        Finset.sum_image (f := fun x : Fin 12 → ℝ => w' x * x t) (g := D16Pair) (fun _ _ _ _ heq => hD16_inj heq)
      exact h.symm.trans himg
    let cw : Fin 4 × Fin 4 → Matrix (Fin K) (Fin 2) (ZMod 2) := fun ab =>
      B.H1 + B.H2 * Matrix.of ![fin4ToVec2 ab.1, fin4ToVec2 ab.2]
    let supp : Fin 4 × Fin 4 → Finset (Fin K) := fun ab =>
      Finset.univ.filter (fun k => cw ab k 0 ≠ 0 ∨ cw ab k 1 ≠ 0)
    have hrho_supp : ∀ ab : Fin 4 × Fin 4, inst.rho (supp ab) = 2 := by
      intro ab
      refine rho_eq_N_of_supported_right_inv inst (supp ab) (cw ab)
        (by simp only [cw, Matrix.mul_add, B.FH1, zero_add, ← Matrix.mul_assoc, B.FH2, Matrix.zero_mul])
        (by simp only [cw, Matrix.mul_add, B.GH1, ← Matrix.mul_assoc, B.GH2, Matrix.zero_mul, add_zero])
        (fun k hk i => by
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_ne_iff] at hk
          fin_cases i; exact hk.1; exact hk.2)
    let y : Fin K → ℝ := ∑ ab : Fin 4 × Fin 4, w ab • VLSAInstance.indicatorVec (supp ab)
    have hy_in : y ∈ convexHull ℝ {v : Fin K → ℝ | ∃ I : Finset (Fin K), inst.rho I = 2 ∧ v = VLSAInstance.indicatorVec I} :=
      (convex_convexHull ℝ _).sum_mem (fun ab _ => hw0 ab) hw1
        (fun ab _ => subset_convexHull ℝ _ ⟨supp ab, hrho_supp ab, rfl⟩)
    refine ⟨y, hy_in, fun k => ?_⟩
    have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have hcoord_eq : s.coordEntropyVec k = H2 P (fun u => s.toFun u k) / (ℓ : ℝ) := by
      unfold DetSection.coordEntropyVec Hq; rw [hlog2, div_one]
    rw [hcoord_eq]
    have hyk : y k = ∑ ab : Fin 4 × Fin 4, w ab * (if k ∈ supp ab then (1 : ℝ) else 0) := by
      simp [y, Finset.sum_apply, VLSAInstance.indicatorVec]
    rw [hyk]
    set a_k : Fin 4 := vec2ToFin4 (fun i => B.H1 k i)
    have hak_0 : fin4ToVec2 a_k 0 = B.H1 k 0 := congrFun (fin4ToVec2_vec2ToFin4 (fun i => B.H1 k i)) 0
    have hak_1 : fin4ToVec2 a_k 1 = B.H1 k 1 := congrFun (fin4ToVec2_vec2ToFin4 (fun i => B.H1 k i)) 1
    rcases hz2 (B.H2 k 0) with hb0 | hb0 <;> rcases hz2 (B.H2 k 1) with hb1 | hb1
    · by_cases ha0 : a_k = 0
      · have hH10 : B.H1 k 0 = 0 := by rw [← hak_0, ha0]; decide
        have hH11 : B.H1 k 1 = 0 := by rw [← hak_1, ha0]; decide
        have hnotin : ∀ ab, k ∉ supp ab := fun ab => by
          simp [supp, cw, Matrix.mul_apply, Fin.sum_univ_two, hH10, hH11, hb0, hb1]
        simp only [hnotin, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        exact div_nonneg (H2_nonneg P _) (le_of_lt hℓR)
      · have hsk : (fun u : U => s.toFun u k) = fun u j => B.H1 k 0 * u 0 j + B.H1 k 1 * u 1 j := by
          ext u j; rw [hF12 u k j, hb0, hb1]; ring
        have hH1_ne : (fun i => B.H1 k i) ≠ 0 := fun h => ha0 (by simp [a_k, h, vec2ToFin4])
        rw [hsk, hH2_lin (fun i => B.H1 k i) hH1_ne, div_self (ne_of_gt hℓR)]
        calc ∑ ab : Fin 4 × Fin 4, w ab * (if k ∈ supp ab then (1 : ℝ) else 0)
            ≤ ∑ ab : Fin 4 × Fin 4, w ab * 1 := Finset.sum_le_sum fun ab _ =>
              mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (hw0 ab)
          _ = 1 := by simp [hw1]
    · have hsk : (fun u : U => s.toFun u k) = Z2 a_k := by
        ext u j; rw [hF12 u k j, hb0, hb1]; simp only [Z2, hak_0, hak_1]; ring
      have hmem_iff : ∀ ab : Fin 4 × Fin 4, (if k ∈ supp ab then (1 : ℝ) else 0) =
          1 - D16Pair ab ⟨a_k.1 + 4, by omega⟩ := by
        intro ab
        have hcw_eq : (cw ab k 0 = 0 ∧ cw ab k 1 = 0) ↔ ab.2 = a_k := by
          simp only [cw, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hb0, hb1, zero_mul, one_mul,
            zero_add, ← hak_0, ← hak_1]
          constructor
          · intro ⟨h0, h1⟩
            have hadd : fin4ToVec2 a_k + fin4ToVec2 ab.2 = 0 := by ext i; fin_cases i; exact h0; exact h1
            have : fin4ToVec2 ab.2 = fin4ToVec2 a_k := by
              ext i; have hi := congrFun hadd i; simp only [Pi.add_apply, Pi.zero_apply] at hi
              generalize fin4ToVec2 a_k i = x at hi ⊢; generalize fin4ToVec2 ab.2 i = y at hi ⊢
              revert x y hi; decide
            rw [← vec2ToFin4_fin4ToVec2 ab.2, this, vec2ToFin4_fin4ToVec2]
          · intro h; rw [h]; exact ⟨hchar2 _, hchar2 _⟩
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, D16Pair, D16Vec,
          show ¬(a_k.1 + 4 < 4) by omega, show a_k.1 + 4 < 8 by omega, Nat.add_sub_cancel, ↓reduceIte]
        by_cases h : ab.2 = a_k
        · have ⟨h0, h1⟩ := hcw_eq.mpr h
          rw [if_neg (by simp [h0, h1]), if_pos (congrArg Fin.val h).symm]; ring
        · have : cw ab k 0 ≠ 0 ∨ cw ab k 1 ≠ 0 := by by_contra hc; push_neg at hc; exact h (hcw_eq.mp hc)
          rw [if_pos this, if_neg (fun heq => h (Fin.ext heq.symm))]; ring
      simp_rw [hmem_iff, mul_sub, mul_one, Finset.sum_sub_distrib, hw1]
      have hq_eq := hpqr_eq ⟨a_k.1 + 4, by omega⟩
      simp only [show ¬(a_k.1 + 4 < 4) by omega, show a_k.1 + 4 < 8 by omega, ↓reduceDIte,
        Nat.add_sub_cancel, Fin.eta] at hq_eq
      rw [← hq_eq, hsk]; linarith [hq_ge a_k]
    · have hsk : (fun u : U => s.toFun u k) = Z1 a_k := by
        ext u j; rw [hF12 u k j, hb0, hb1]; simp only [Z1, hak_0, hak_1]; ring
      have hmem_iff : ∀ ab : Fin 4 × Fin 4, (if k ∈ supp ab then (1 : ℝ) else 0) =
          1 - D16Pair ab ⟨a_k.1, by omega⟩ := by
        intro ab
        have hcw_eq : (cw ab k 0 = 0 ∧ cw ab k 1 = 0) ↔ ab.1 = a_k := by
          simp only [cw, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, hb0, hb1, zero_mul, one_mul,
            add_zero, ← hak_0, ← hak_1]
          constructor
          · intro ⟨h0, h1⟩
            have hadd : fin4ToVec2 a_k + fin4ToVec2 ab.1 = 0 := by ext i; fin_cases i; exact h0; exact h1
            have : fin4ToVec2 ab.1 = fin4ToVec2 a_k := by
              ext i; have hi := congrFun hadd i; simp only [Pi.add_apply, Pi.zero_apply] at hi
              generalize fin4ToVec2 a_k i = x at hi ⊢; generalize fin4ToVec2 ab.1 i = y at hi ⊢
              revert x y hi; decide
            rw [← vec2ToFin4_fin4ToVec2 ab.1, this, vec2ToFin4_fin4ToVec2]
          · intro h; rw [h]; exact ⟨hchar2 _, hchar2 _⟩
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, D16Pair, D16Vec, a_k.2, ↓reduceIte]
        by_cases h : ab.1 = a_k
        · have ⟨h0, h1⟩ := hcw_eq.mpr h
          rw [if_neg (by simp [h0, h1]), if_pos (congrArg Fin.val h).symm]; ring
        · have : cw ab k 0 ≠ 0 ∨ cw ab k 1 ≠ 0 := by by_contra hc; push_neg at hc; exact h (hcw_eq.mp hc)
          rw [if_pos this, if_neg (fun heq => h (Fin.ext heq.symm))]; ring
      simp_rw [hmem_iff, mul_sub, mul_one, Finset.sum_sub_distrib, hw1]
      have hp_eq := hpqr_eq ⟨a_k.1, by omega⟩
      simp only [a_k.2, ↓reduceDIte, Fin.eta] at hp_eq
      rw [← hp_eq, hsk]; linarith [hp_ge a_k]
    · have hsk : (fun u : U => s.toFun u k) = Z3 a_k := by
        ext u j; rw [hF12 u k j, hb0, hb1]; simp only [Z3, hak_0, hak_1]; ring
      have hmem_iff : ∀ ab : Fin 4 × Fin 4, (if k ∈ supp ab then (1 : ℝ) else 0) =
          1 - D16Pair ab ⟨a_k.1 + 8, by omega⟩ := by
        intro ab
        have hcw_eq : (cw ab k 0 = 0 ∧ cw ab k 1 = 0) ↔ xor4 ab.1 ab.2 = a_k := by
          simp only [cw, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hb0, hb1, one_mul,
            ← hak_0, ← hak_1]
          constructor
          · intro ⟨h0, h1⟩
            have hadd : fin4ToVec2 a_k + fin4ToVec2 (xor4 ab.1 ab.2) = 0 := by
              ext i; simp only [fin4ToVec2_xor4, Pi.add_apply, Pi.zero_apply]; fin_cases i; exact h0; exact h1
            have : fin4ToVec2 (xor4 ab.1 ab.2) = fin4ToVec2 a_k := by
              ext i; have hi := congrFun hadd i; simp only [Pi.add_apply, Pi.zero_apply] at hi
              generalize fin4ToVec2 a_k i = x at hi ⊢; generalize fin4ToVec2 (xor4 ab.1 ab.2) i = y at hi ⊢
              revert x y hi; decide
            rw [← vec2ToFin4_fin4ToVec2 (xor4 ab.1 ab.2), this, vec2ToFin4_fin4ToVec2]
          · intro h
            have h' : fin4ToVec2 ab.1 + fin4ToVec2 ab.2 = fin4ToVec2 a_k := by rw [← fin4ToVec2_xor4, h]
            refine ⟨?_, ?_⟩
            · have := congrFun h' 0; simp only [Pi.add_apply] at this; rw [← this]; exact hchar2 _
            · have := congrFun h' 1; simp only [Pi.add_apply] at this; rw [← this]; exact hchar2 _
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, D16Pair, D16Vec,
          show ¬(a_k.1 + 8 < 4) by omega, show ¬(a_k.1 + 8 < 8) by omega, Nat.add_sub_cancel, ↓reduceIte]
        by_cases h : xor4 ab.1 ab.2 = a_k
        · have ⟨h0, h1⟩ := hcw_eq.mpr h
          rw [if_neg (by simp [h0, h1]), if_pos (congrArg Fin.val h).symm]; ring
        · have : cw ab k 0 ≠ 0 ∨ cw ab k 1 ≠ 0 := by by_contra hc; push_neg at hc; exact h (hcw_eq.mp hc)
          rw [if_pos this, if_neg (fun heq => h (Fin.ext heq.symm))]; ring
      simp_rw [hmem_iff, mul_sub, mul_one, Finset.sum_sub_distrib, hw1]
      have hr_eq := hpqr_eq ⟨a_k.1 + 8, by omega⟩
      simp only [show ¬(a_k.1 + 8 < 4) by omega, show ¬(a_k.1 + 8 < 8) by omega, ↓reduceDIte,
        Nat.add_sub_cancel, Fin.eta] at hr_eq
      rw [← hr_eq, hsk]; linarith [hr_ge a_k]
  have ⟨hP_closed, _⟩ := P_bin_isClosed_and_convex inst
  have hcl : closure inst.H_set ⊆ inst.P_bin := closure_minimal hH_sub hP_closed
  rw [prop_foundations_a_ind inst]
  rintro R ⟨h, hh, hle⟩
  obtain ⟨y, hy, hyh⟩ := hcl hh
  exact ⟨y, hy, fun k => (hyh k).trans (hle k)⟩

end BinaryD2N2

end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry

