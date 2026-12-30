import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import InfoTheory.PaperProofs.AmeStatesInvariantBarriersSupport.RainsShadow
import InfoTheory.PaperProofs.AmeStatesInvariantBarriersSupport.ThreeCopyContraction

/-!
# Corollary 1: Operator-Level Two-Copy Commutant & Index-Contraction Bridge

Closes the operator-level bridge for Corollary 1 (`cor:2copy-barrier`) of
`paper/ame-states-invariant-barriers/main.tex`:
1. Direct self-contained proof of two-copy Schur–Weyl duality on `(ℂ^d)^{⊗ 2}` for all `d ≥ 2`:
   - The commutant of `{U ⊗ U : U ∈ U(d)}` is `span{Π_+, Π_-}`.
   - The commutant of `{U ⊗ Ū : U ∈ U(d)}` is `span{Q_0, Q_1}`.
2. Extension to `n` qudits `(ℂ^d)^{⊗ 2n}` and exact PSD-cone characterization:
   - Every `U(d)^{⊗ n}`-invariant matrix `Y` on `(ℂ^d)^{⊗ 2n}` is a unique linear combination
     `Y = ∑_T c_T (Π_-^{⊗ T} ⊗ Π_+^{⊗ Tᶜ})`, and `Y.PosSemidef ↔ ∀ T, c_T ∈ ℝ_{≥ 0}`.
   - Every `(U(d) ⊗ Ū(d))^{⊗ n}`-invariant matrix `Z` on `(ℂ^d)^{⊗ 2n}` is a unique linear
     combination `Z = ∑_S c_S (Q_0^{⊗ Sᶜ} ⊗ Q_1^{⊗ S})`, and `Z.PosSemidef ↔ ∀ S, c_S ∈ ℝ_{≥ 0}`.
3. Exact pure-state index contractions for `ρ = |ψ⟩⟨ψ|`:
   - `Tr((Π_-^{⊗ T} ⊗ Π_+^{⊗ Tᶜ}) (ρ ⊗ ρ)) = 2^{-n} ∑_S (-1)^{|S ∩ T|} Tr(ρ_S^2)`,
     which equals `2^{-n} S_T(n, d)` when `IsAME n d ψ`.
   - `Tr((Q_0^{⊗ K} ⊗ I^{⊗ Kᶜ}) (ρ ⊗ ρ^*)) = d^{-|K|} Tr(ρ_K^2)`.
   - Eq. (14): `Tr((Q_0^{⊗ Sᶜ} ⊗ Q_1^{⊗ S}) (ρ ⊗ ρ^*)) = d^{-n} ∑_{J ⊆ S} (-1)^{|S|-|J|} d^{|J|} Tr(ρ_{Jᶜ}^2)`,
     which equals `twoCopyRhoRhoStarExp n d S` when `IsAME n d ψ`.
4. Full operator-level Corollary 1 (`corollary1_operator_two_copy_barrier`) for all `d ≥ 6, n ≥ 2`.
-/

namespace InfoTheory.PaperProofs.AmeStatesInvariantBarriers

noncomputable section

open scoped BigOperators Matrix ComplexOrder

/-! ### Part 1: Single-Qudit Two-Copy Operators & Commutants on `(ℂ^d)^{⊗ 2}` -/

/-- Two-copy index for a single qudit of dimension `d`. -/
abbrev Q2 (d : ℕ) := Fin d × Fin d

/-- A `d × d` complex matrix is unitary. -/
def IsUnitaryMat {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  U * Uᴴ = 1 ∧ Uᴴ * U = 1

/-- Kronecker product of two `d × d` matrices on `Q2 d`. -/
def kron2 {d : ℕ} (U V : Matrix (Fin d) (Fin d) ℂ) : Matrix (Q2 d) (Q2 d) ℂ :=
  Matrix.of fun a b => U a.1 b.1 * V a.2 b.2

/-- Swap operator `𝔽` on `(ℂ^d)^{⊗ 2}`. -/
def swapOp (d : ℕ) : Matrix (Q2 d) (Q2 d) ℂ :=
  Matrix.of fun a b => if a.1 = b.2 ∧ a.2 = b.1 then 1 else 0

/-- Symmetric projector `Π_+ = (I + 𝔽) / 2` on `(ℂ^d)^{⊗ 2}`. -/
def projSym (d : ℕ) : Matrix (Q2 d) (Q2 d) ℂ :=
  (2 : ℂ)⁻¹ • (1 + swapOp d)

/-- Antisymmetric projector `Π_- = (I - 𝔽) / 2` on `(ℂ^d)^{⊗ 2}`. -/
def projAnti (d : ℕ) : Matrix (Q2 d) (Q2 d) ℂ :=
  (2 : ℂ)⁻¹ • (1 - swapOp d)

/-- Maximally entangled projector `Q_0 = |Φ^+⟩⟨Φ^+|` on `(ℂ^d)^{⊗ 2}`. -/
def projBell (d : ℕ) : Matrix (Q2 d) (Q2 d) ℂ :=
  Matrix.of fun a b => if a.1 = a.2 ∧ b.1 = b.2 then (d : ℂ)⁻¹ else 0

/-- Orthogonal complement `Q_1 = I - Q_0` on `(ℂ^d)^{⊗ 2}`. -/
def projBellCompl (d : ℕ) : Matrix (Q2 d) (Q2 d) ℂ :=
  1 - projBell d

/-- Partial transpose on copy 1 of a two-copy single-qudit operator. -/
def ptCopy1 {d : ℕ} (A : Matrix (Q2 d) (Q2 d) ℂ) : Matrix (Q2 d) (Q2 d) ℂ :=
  Matrix.of fun a b => A (a.1, b.2) (b.1, a.2)

/-- Single-qudit `U ⊗ U`-commutant predicate. -/
def IsLocalUUInv {d : ℕ} (A : Matrix (Q2 d) (Q2 d) ℂ) : Prop :=
  ∀ U : Matrix (Fin d) (Fin d) ℂ, IsUnitaryMat U → kron2 U U * A = A * kron2 U U

/-- Single-qudit `U ⊗ Ū`-commutant predicate. -/
def IsLocalUUbarInv {d : ℕ} (A : Matrix (Q2 d) (Q2 d) ℂ) : Prop :=
  ∀ U : Matrix (Fin d) (Fin d) ℂ, IsUnitaryMat U →
    kron2 U (U.map star) * A = A * kron2 U (U.map star)

lemma kron2_mul_swapOp {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) :
    kron2 U U * swapOp d = swapOp d * kron2 U U := by
  ext ⟨a0, a1⟩ ⟨b0, b1⟩
  simp only [Matrix.mul_apply, kron2, swapOp, Matrix.of_apply]
  have hL : ∑ x : Q2 d, U a0 x.1 * U a1 x.2 * (if x.1 = b1 ∧ x.2 = b0 then (1 : ℂ) else 0) =
      U a0 b1 * U a1 b0 := by
    rw [Finset.sum_eq_single (b1, b0)]
    · simp
    · intro x _ hx
      have hne : ¬ (x.1 = b1 ∧ x.2 = b0) := by
        rintro ⟨h1, h2⟩; exact hx (Prod.ext h1 h2)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : ∑ x : Q2 d, (if a0 = x.2 ∧ a1 = x.1 then (1 : ℂ) else 0) * (U x.1 b0 * U x.2 b1) =
      U a1 b0 * U a0 b1 := by
    rw [Finset.sum_eq_single (a1, a0)]
    · simp
    · intro x _ hx
      have hne : ¬ (a0 = x.2 ∧ a1 = x.1) := by
        rintro ⟨h1, h2⟩; exact hx (Prod.ext h2.symm h1.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR, mul_comm]

/-- Single-qudit Schur–Weyl commutant of `{U ⊗ U : U ∈ U(d)}` for all `d ≥ 2`. -/
theorem local_UU_commutant {d : ℕ} (hd : 2 ≤ d) (A : Matrix (Q2 d) (Q2 d) ℂ) :
    IsLocalUUInv A ↔ ∃ c0 c1 : ℂ, A = c0 • projSym d + c1 • projAnti d := by
  constructor
  · intro hA
    -- Step 1: Diagonal phase unitaries `U_x = diag(1, ..., i at x, ..., 1)`
    have hsupp : ∀ a0 a1 b0 b1 : Fin d,
        ¬ ((a0 = b0 ∧ a1 = b1) ∨ (a0 = b1 ∧ a1 = b0)) → A (a0, a1) (b0, b1) = 0 := by
      intro a0 a1 b0 b1 hne
      have hphase : ∀ x : Fin d,
          ((if a0 = x then Complex.I else 1) * (if a1 = x then Complex.I else 1)) * A (a0, a1) (b0, b1) =
          A (a0, a1) (b0, b1) * ((if b0 = x then Complex.I else 1) * (if b1 = x then Complex.I else 1)) := by
        intro x
        let U : Matrix (Fin d) (Fin d) ℂ :=
          Matrix.diagonal (fun y => if y = x then Complex.I else 1)
        have hU : IsUnitaryMat U := by
          constructor <;>
          · ext r s
            simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
              Matrix.one_apply]
            by_cases hrs : r = s
            · subst hrs
              rw [Finset.sum_eq_single r]
              · by_cases hrx : r = x
                · simp [hrx, Complex.I_mul_I]
                · simp [hrx]
              · intro k _ hkr; simp [hkr, Ne.symm hkr]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [Finset.sum_eq_zero]
              · simp [hrs]
              · intro k _; by_cases hrk : r = k
                · subst hrk; simp [hrs, Ne.symm hrs]
                · simp [hrk, Ne.symm hrk]
        have hcomm := congrFun (congrFun (hA U hU) (a0, a1)) (b0, b1)
        simp only [Matrix.mul_apply, kron2, Matrix.of_apply, U, Matrix.diagonal_apply] at hcomm
        have hL : ∑ k : Q2 d,
            ((if a0 = k.1 then if a0 = x then Complex.I else 1 else 0) *
             (if a1 = k.2 then if a1 = x then Complex.I else 1 else 0)) * A k (b0, b1) =
            ((if a0 = x then Complex.I else 1) * (if a1 = x then Complex.I else 1)) * A (a0, a1) (b0, b1) := by
          rw [Finset.sum_eq_single (a0, a1)]
          · simp
          · intro k _ hk
            have : ¬ (a0 = k.1 ∧ a1 = k.2) := fun ⟨h1, h2⟩ => hk (Prod.ext h1.symm h2.symm)
            by_cases h1 : a0 = k.1 <;> by_cases h2 : a1 = k.2 <;> simp_all
          · intro h; exact absurd (Finset.mem_univ _) h
        have hR : ∑ k : Q2 d,
            A (a0, a1) k *
            ((if k.1 = b0 then if k.1 = x then Complex.I else 1 else 0) *
             (if k.2 = b1 then if k.2 = x then Complex.I else 1 else 0)) =
            A (a0, a1) (b0, b1) * ((if b0 = x then Complex.I else 1) * (if b1 = x then Complex.I else 1)) := by
          rw [Finset.sum_eq_single (b0, b1)]
          · simp
          · intro k _ hk
            have : ¬ (k.1 = b0 ∧ k.2 = b1) := fun ⟨h1, h2⟩ => hk (Prod.ext h1 h2)
            by_cases h1 : k.1 = b0 <;> by_cases h2 : k.2 = b1 <;> simp_all
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hL, hR] at hcomm
        exact hcomm
      have hdiff : ∃ x : Fin d,
          (if a0 = x then Complex.I else 1) * (if a1 = x then Complex.I else 1) ≠
          (if b0 = x then Complex.I else 1) * (if b1 = x then Complex.I else 1) := by
        by_cases ha : a0 = a1
        · refine ⟨a0, ?_⟩
          subst ha
          have hnb : ¬ (b0 = a0 ∧ b1 = a0) := fun ⟨h1, h2⟩ => hne (Or.inl ⟨h1.symm, h2.symm⟩)
          by_cases h1 : b0 = a0 <;> by_cases h2 : b1 = a0
          · exact absurd ⟨h1, h2⟩ hnb
          · simp [h1, h2, Complex.I_mul_I]; exact fun h => by have := congrArg Complex.re h; norm_num at this
          · simp [h1, h2, Complex.I_mul_I]; exact fun h => by have := congrArg Complex.re h; norm_num at this
          · simp [h1, h2, Complex.I_mul_I]; norm_num
        · by_cases h1 : b0 = a0
          · by_cases h2 : b1 = a0
            · refine ⟨a0, ?_⟩
              simp [ha, Ne.symm ha, h1, h2, Complex.I_mul_I]
              exact fun h => by have := congrArg Complex.re h; norm_num at this
            · have hb1 : b1 ≠ a1 := fun h => hne (Or.inl ⟨h1.symm, h.symm⟩)
              refine ⟨a1, ?_⟩
              simp [ha, h1, hb1]
              exact fun h => by have := congrArg Complex.im h; norm_num at this
          · by_cases h2 : b1 = a0
            · have hb0 : b0 ≠ a1 := fun h => hne (Or.inr ⟨h2.symm, h.symm⟩)
              refine ⟨a1, ?_⟩
              simp [ha, h2, hb0]
              exact fun h => by have := congrArg Complex.im h; norm_num at this
            · refine ⟨a0, ?_⟩
              simp [ha, Ne.symm ha, h1, h2]
              exact fun h => by have := congrArg Complex.im h; norm_num at this
      rcases hdiff with ⟨x, hx⟩
      have hp := hphase x
      have hmul : ((if a0 = x then Complex.I else 1) * (if a1 = x then Complex.I else 1) -
          (if b0 = x then Complex.I else 1) * (if b1 = x then Complex.I else 1)) * A (a0, a1) (b0, b1) = 0 := by
        linear_combination hp
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hx)
    -- Step 2: Permutation unitaries
    have hperm : ∀ (σ : Equiv.Perm (Fin d)) (a0 a1 b0 b1 : Fin d),
        A (σ a0, σ a1) (σ b0, σ b1) = A (a0, a1) (b0, b1) := by
      intro σ a0 a1 b0 b1
      let P : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => if σ j = i then 1 else 0
      have hP : IsUnitaryMat P := by
        constructor
        · ext r s
          simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
          rw [Finset.sum_eq_single (σ.symm r)]
          · simp [eq_comm]
          · intro k _ hk
            have : σ k ≠ r := fun h => hk (by rw [← h]; simp)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · ext r s
          simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
          rw [Finset.sum_eq_single (σ r)]
          · simp [σ.injective.eq_iff, eq_comm]
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ _) h
      have hcomm := congrFun (congrFun (hA P hP) (σ a0, σ a1)) (b0, b1)
      simp only [Matrix.mul_apply, kron2, P, Matrix.of_apply] at hcomm
      have hL : ∑ k : Q2 d,
          ((if σ k.1 = σ a0 then (1 : ℂ) else 0) * (if σ k.2 = σ a1 then 1 else 0)) * A k (b0, b1) =
          A (a0, a1) (b0, b1) := by
        rw [Finset.sum_eq_single (a0, a1)]
        · simp
        · intro k _ hk
          have : ¬ (k.1 = a0 ∧ k.2 = a1) := fun ⟨h1, h2⟩ => hk (Prod.ext h1 h2)
          by_cases h1 : k.1 = a0 <;> by_cases h2 : k.2 = a1 <;> simp_all [σ.injective.eq_iff]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hR : ∑ k : Q2 d,
          A (σ a0, σ a1) k * ((if σ b0 = k.1 then (1 : ℂ) else 0) * (if σ b1 = k.2 then 1 else 0)) =
          A (σ a0, σ a1) (σ b0, σ b1) := by
        rw [Finset.sum_eq_single (σ b0, σ b1)]
        · simp
        · intro k _ hk
          have : ¬ (σ b0 = k.1 ∧ σ b1 = k.2) := fun ⟨h1, h2⟩ => hk (Prod.ext h1.symm h2.symm)
          by_cases h1 : σ b0 = k.1 <;> by_cases h2 : σ b1 = k.2 <;> simp_all
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hL, hR] at hcomm
      exact hcomm.symm
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    set α : ℂ := A (i0, i1) (i0, i1)
    set β : ℂ := A (i0, i1) (i1, i0)
    set γ : ℂ := A (i0, i0) (i0, i0)
    have hdiag : ∀ a : Fin d, A (a, a) (a, a) = γ := by
      intro a
      have h := hperm (Equiv.swap i0 a) i0 i0 i0 i0
      simpa using h
    have hex_perm : ∀ a b : Fin d, a ≠ b → ∃ σ : Equiv.Perm (Fin d), σ i0 = a ∧ σ i1 = b := by
      intro a b hab
      by_cases ha : a = i1
      · subst ha
        by_cases hb : b = i0
        · subst hb; exact ⟨Equiv.swap i0 i1, by simp, by simp⟩
        · refine ⟨Equiv.swap i0 b * Equiv.swap i0 i1, ?_, ?_⟩
          · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
            exact Equiv.swap_apply_of_ne_of_ne hi01.symm hab
          · simp
      · by_cases hb : b = i0
        · subst hb
          refine ⟨Equiv.swap i1 a * Equiv.swap i0 i1, ?_, ?_⟩
          · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
          · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right]
            exact Equiv.swap_apply_of_ne_of_ne hi01 hab.symm
        · refine ⟨Equiv.swap i1 b * Equiv.swap i0 a, ?_, ?_⟩
          · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
            exact Equiv.swap_apply_of_ne_of_ne ha hab
          · simp only [Equiv.Perm.coe_mul, Function.comp_apply]
            rw [Equiv.swap_apply_of_ne_of_ne hi01.symm (Ne.symm ha), Equiv.swap_apply_left]
    have hoff_eq : ∀ a b : Fin d, a ≠ b → A (a, b) (a, b) = α ∧ A (a, b) (b, a) = β := by
      intro a b hab
      obtain ⟨σ, h0, h1⟩ := hex_perm a b hab
      exact ⟨by simpa [h0, h1] using hperm σ i0 i1 i0 i1,
             by simpa [h0, h1] using hperm σ i0 i1 i1 i0⟩
    -- Step 3: 2x2 Hadamard unitary on `{i0, i1}` kills `γ - α - β`
    let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    have hs2_sq : s2 * s2 = (2 : ℂ)⁻¹ := by
      have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
      dsimp only [s2]
      field_simp [hne]
      linear_combination h2.symm
    have hs2_star : star s2 = s2 := by simp [s2]
    let H : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun r c =>
      if r = i0 ∧ c = i0 then s2
      else if r = i0 ∧ c = i1 then s2
      else if r = i1 ∧ c = i0 then s2
      else if r = i1 ∧ c = i1 then -s2
      else if r = c then 1 else 0
    have hH_sym : Hᴴ = H := by
      ext r c
      simp only [Matrix.conjTranspose_apply, H, Matrix.of_apply]
      by_cases hr0 : r = i0
      · subst hr0; by_cases hc0 : c = i0
        · subst hc0; simp [hs2_star]
        · by_cases hc1 : c = i1
          · subst hc1; simp [hi01, hi01.symm, hs2_star]
          · simp [hc0, hc1, Ne.symm hc0, Ne.symm hc1, hi01, hi01.symm]
      · by_cases hr1 : r = i1
        · subst hr1; by_cases hc0 : c = i0
          · subst hc0; simp [hi01, hi01.symm, hs2_star]
          · by_cases hc1 : c = i1
            · subst hc1; simp [hi01, hi01.symm, hs2_star]
            · simp [hc0, hc1, Ne.symm hc0, Ne.symm hc1, hi01, hi01.symm]
        · by_cases hc0 : c = i0
          · subst hc0; simp [hr0, hr1, Ne.symm hr0, Ne.symm hr1]
          · by_cases hc1 : c = i1
            · subst hc1; simp [hr0, hr1, Ne.symm hr0, Ne.symm hr1]
            · by_cases hrc : r = c
              · subst hrc; simp [hr0, hr1]
              · simp [hr0, hr1, hc0, hc1, hrc, Ne.symm hrc]
    have hH_mul : H * H = 1 := by
      ext r c
      simp only [Matrix.mul_apply, Matrix.one_apply]
      by_cases hr0 : r = i0
      · subst hr0
        rw [Finset.sum_eq_add i0 i1 hi01]
        · by_cases hc0 : c = i0
          · subst hc0; simp only [H, Matrix.of_apply, hi01, Ne.symm hi01, and_self, and_false,
              false_and, ↓reduceIte, mul_neg]; linear_combination 2 * hs2_sq
          · by_cases hc1 : c = i1
            · subst hc1; simp only [H, Matrix.of_apply, hi01, Ne.symm hi01, and_self, and_false,
                false_and, ↓reduceIte, mul_neg]; ring
            · simp [H, hi01, Ne.symm hi01, hc0, hc1, Ne.symm hc0, Ne.symm hc1]
        · intro k _ hk
          have h1 : k ≠ i0 := hk.1
          have h2 : k ≠ i1 := hk.2
          simp [H, h1, h2, h1.symm, h2.symm, hi01, hi01.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases hr1 : r = i1
        · subst hr1
          rw [Finset.sum_eq_add i0 i1 hi01]
          · by_cases hc0 : c = i0
            · subst hc0; simp only [H, Matrix.of_apply, hi01, Ne.symm hi01, and_self, and_false,
                false_and, ↓reduceIte, neg_mul]; ring
            · by_cases hc1 : c = i1
              · subst hc1; simp only [H, Matrix.of_apply, hi01, Ne.symm hi01, and_self, and_false,
                  false_and, ↓reduceIte, neg_mul, mul_neg, neg_neg]; linear_combination 2 * hs2_sq
              · simp [H, hi01, Ne.symm hi01, hc0, hc1, Ne.symm hc0, Ne.symm hc1]
          · intro k _ hk
            have h1 : k ≠ i0 := hk.1
            have h2 : k ≠ i1 := hk.2
            simp [H, h1, h2, h1.symm, h2.symm, hi01, hi01.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_single r]
          · by_cases hrc : r = c
            · subst hrc; simp [H, hr0, hr1]
            · simp [H, hr0, hr1, hrc]
          · intro k _ hkr; simp [H, hr0, hr1, Ne.symm hkr]
          · intro h; exact absurd (Finset.mem_univ _) h
    have hH_unit : IsUnitaryMat H := ⟨by rw [hH_sym, hH_mul], by rw [hH_sym, hH_mul]⟩
    -- Let `B = A - α • 1 - β • swapOp d`, supported only on `(a, a), (a, a)` with value `γ - α - β`
    let B : Matrix (Q2 d) (Q2 d) ℂ := A - α • 1 - β • swapOp d
    have hB_entry : ∀ a b : Q2 d,
        B a b = if a.1 = a.2 ∧ a.1 = b.1 ∧ a.1 = b.2 then γ - α - β else 0 := by
      rintro ⟨a0, a1⟩ ⟨b0, b1⟩
      simp only [B, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, swapOp, Matrix.of_apply,
        smul_eq_mul]
      by_cases h : a0 = a1 ∧ a0 = b0 ∧ a0 = b1
      · rcases h with ⟨rfl, rfl, rfl⟩
        simp [hdiag a0]
      · simp only [h, ↓reduceIte]
        by_cases h1 : a0 = b0 ∧ a1 = b1
        · rcases h1 with ⟨rfl, rfl⟩
          have hab : a0 ≠ a1 := fun h0 => h ⟨h0, rfl, h0⟩
          have := (hoff_eq a0 a1 hab).1
          simp [hab, Ne.symm hab, this]
        · by_cases h2 : a0 = b1 ∧ a1 = b0
          · rcases h2 with ⟨rfl, rfl⟩
            have hab : a0 ≠ a1 := fun h0 => h ⟨h0, h0, rfl⟩
            have := (hoff_eq a0 a1 hab).2
            simp [hab, Ne.symm hab, this]
          · have hz := hsupp a0 a1 b0 b1 (fun hc => hc.elim h1 h2)
            have hp1 : (a0, a1) ≠ (b0, b1) := fun hp => h1 ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
            simp [hz, hp1, h2]
    have hB_comm : kron2 H H * B = B * kron2 H H := by
      have h1 := hA H hH_unit
      have h2 := kron2_mul_swapOp H
      dsimp only [B]
      rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.one_mul, h1, h2]
    have h01 := congrFun (congrFun hB_comm (i0, i1)) (i0, i0)
    simp only [Matrix.mul_apply, kron2, Matrix.of_apply, hB_entry] at h01
    have hL01 : ∑ x : Q2 d,
        H i0 x.1 * H i1 x.2 * (if x.1 = x.2 ∧ x.1 = i0 ∧ x.1 = i0 then γ - α - β else 0) =
        s2 * s2 * (γ - α - β) := by
      rw [Finset.sum_eq_single (i0, i0)]
      · simp [H, hi01, Ne.symm hi01]
      · intro x _ hx
        have hnot : ¬ (x.1 = x.2 ∧ x.1 = i0 ∧ x.1 = i0) := by
          rintro ⟨h1, h2, _⟩; exact hx (Prod.ext h2 (h1.symm.trans h2))
        rw [if_neg hnot, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR01 : ∑ x : Q2 d,
        (if i0 = i1 ∧ i0 = x.1 ∧ i0 = x.2 then γ - α - β else 0) * (H x.1 i0 * H x.2 i0) = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp [hi01]
    rw [hL01, hR01, hs2_sq] at h01
    have hγ : γ - α - β = 0 := by
      have hne : (2 : ℂ)⁻¹ ≠ 0 := by norm_num
      exact (mul_eq_zero.mp h01).resolve_left hne
    refine ⟨α + β, α - β, ?_⟩
    ext ⟨a0, a1⟩ ⟨b0, b1⟩
    have hB0 : B (a0, a1) (b0, b1) = 0 := by rw [hB_entry, hγ]; simp
    simp only [B, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hB0
    simp only [Matrix.add_apply, Matrix.smul_apply, projSym, projAnti, Matrix.sub_apply, smul_eq_mul]
    linear_combination hB0
  · rintro ⟨c0, c1, rfl⟩ U _
    have hsw := kron2_mul_swapOp U
    unfold projSym projAnti
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, Matrix.one_mul, hsw]

lemma ptCopy1_invol {d : ℕ} (A : Matrix (Q2 d) (Q2 d) ℂ) : ptCopy1 (ptCopy1 A) = A := by
  ext ⟨a0, a1⟩ ⟨b0, b1⟩; rfl

lemma isLocalUUbarInv_iff_ptCopy1 {d : ℕ} (A : Matrix (Q2 d) (Q2 d) ℂ) :
    IsLocalUUbarInv A ↔ IsLocalUUInv (ptCopy1 A) := by
  have hstep : ∀ (U : Matrix (Fin d) (Fin d) ℂ), IsUnitaryMat U →
      (kron2 U (U.map star) * A = A * kron2 U (U.map star) ↔
       kron2 U U * ptCopy1 A = ptCopy1 A * kron2 U U) := by
    intro U hU
    have hK_bar : kron2 U (U.map star) * kron2 Uᴴ (U.map star)ᴴ = 1 ∧
        kron2 Uᴴ (U.map star)ᴴ * kron2 U (U.map star) = 1 := by
      constructor
      · ext ⟨a0, a1⟩ ⟨b0, b1⟩
        simp only [Matrix.mul_apply, kron2, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
        rw [Fintype.sum_prod_type]
        have hfac : ∑ x : Fin d, ∑ y : Fin d,
            (U a0 x * (U.map star) a1 y) * (Uᴴ x b0 * (U.map star)ᴴ y b1) =
            (∑ x : Fin d, U a0 x * Uᴴ x b0) * (∑ y : Fin d, (U.map star) a1 y * (U.map star)ᴴ y b1) := by
          rw [Finset.sum_mul_sum]
          apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _; ring
        have h1 := congrFun (congrFun hU.1 a0) b0
        have h1s : ∑ y : Fin d, (U.map star) a1 y * (U.map star)ᴴ y b1 = if a1 = b1 then 1 else 0 := by
          have := congrArg star (congrFun (congrFun hU.1 a1) b1)
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, star_sum,
            star_mul', mul_comm] using this
        rw [hfac, h1s]; simp only [Matrix.mul_apply, Matrix.one_apply] at h1; rw [h1]; split_ifs <;> simp_all
      · ext ⟨a0, a1⟩ ⟨b0, b1⟩
        simp only [Matrix.mul_apply, kron2, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
        rw [Fintype.sum_prod_type]
        have hfac : ∑ x : Fin d, ∑ y : Fin d,
            (Uᴴ a0 x * (U.map star)ᴴ a1 y) * (U x b0 * (U.map star) y b1) =
            (∑ x : Fin d, Uᴴ a0 x * U x b0) * (∑ y : Fin d, (U.map star)ᴴ a1 y * (U.map star) y b1) := by
          rw [Finset.sum_mul_sum]
          apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _; ring
        have h2 := congrFun (congrFun hU.2 a0) b0
        have h2s : ∑ y : Fin d, (U.map star)ᴴ a1 y * (U.map star) y b1 = if a1 = b1 then 1 else 0 := by
          have := congrArg star (congrFun (congrFun hU.2 a1) b1)
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, star_sum,
            star_mul', mul_comm] using this
        rw [hfac, h2s]; simp only [Matrix.mul_apply, Matrix.one_apply] at h2; rw [h2]; split_ifs <;> simp_all
    have hK_uu : kron2 U U * kron2 Uᴴ Uᴴ = 1 ∧ kron2 Uᴴ Uᴴ * kron2 U U = 1 := by
      constructor
      · ext ⟨a0, a1⟩ ⟨b0, b1⟩
        simp only [Matrix.mul_apply, kron2, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
        rw [Fintype.sum_prod_type]
        have h1 := congrFun (congrFun hU.1 a0) b0
        have h1' := congrFun (congrFun hU.1 a1) b1
        simp only [Matrix.mul_apply, Matrix.one_apply] at h1 h1'
        have hf : ∑ x : Fin d, ∑ y : Fin d, (U a0 x * U a1 y) * (Uᴴ x b0 * Uᴴ y b1) =
            (∑ x, U a0 x * Uᴴ x b0) * (∑ y, U a1 y * Uᴴ y b1) := by
          rw [Finset.sum_mul_sum]; apply Finset.sum_congr rfl; intro x _;
          apply Finset.sum_congr rfl; intro y _; ring
        rw [hf, h1, h1']; split_ifs <;> simp_all
      · ext ⟨a0, a1⟩ ⟨b0, b1⟩
        simp only [Matrix.mul_apply, kron2, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
        rw [Fintype.sum_prod_type]
        have h2 := congrFun (congrFun hU.2 a0) b0
        have h2' := congrFun (congrFun hU.2 a1) b1
        simp only [Matrix.mul_apply, Matrix.one_apply] at h2 h2'
        have hf : ∑ x : Fin d, ∑ y : Fin d, (Uᴴ a0 x * Uᴴ a1 y) * (U x b0 * U y b1) =
            (∑ x, Uᴴ a0 x * U x b0) * (∑ y, Uᴴ a1 y * U y b1) := by
          rw [Finset.sum_mul_sum]; apply Finset.sum_congr rfl; intro x _;
          apply Finset.sum_congr rfl; intro y _; ring
        rw [hf, h2, h2']; split_ifs <;> simp_all
    have hmul_iff : (kron2 U (U.map star) * A = A * kron2 U (U.map star)) ↔
        (kron2 U (U.map star) * A * kron2 Uᴴ (U.map star)ᴴ = A) := by
      constructor
      · intro h; rw [h, Matrix.mul_assoc, hK_bar.1, Matrix.mul_one]
      · intro h
        calc kron2 U (U.map star) * A
            = (kron2 U (U.map star) * A) * (kron2 Uᴴ (U.map star)ᴴ * kron2 U (U.map star)) := by
              rw [hK_bar.2, Matrix.mul_one]
          _ = (kron2 U (U.map star) * A * kron2 Uᴴ (U.map star)ᴴ) * kron2 U (U.map star) := by
              simp only [Matrix.mul_assoc]
          _ = A * kron2 U (U.map star) := by rw [h]
    have hmul_iff2 : (kron2 U U * ptCopy1 A = ptCopy1 A * kron2 U U) ↔
        (kron2 U U * ptCopy1 A * kron2 Uᴴ Uᴴ = ptCopy1 A) := by
      constructor
      · intro h; rw [h, Matrix.mul_assoc, hK_uu.1, Matrix.mul_one]
      · intro h
        calc kron2 U U * ptCopy1 A
            = (kron2 U U * ptCopy1 A) * (kron2 Uᴴ Uᴴ * kron2 U U) := by
              rw [hK_uu.2, Matrix.mul_one]
          _ = (kron2 U U * ptCopy1 A * kron2 Uᴴ Uᴴ) * kron2 U U := by
              simp only [Matrix.mul_assoc]
          _ = ptCopy1 A * kron2 U U := by rw [h]
    rw [hmul_iff, hmul_iff2]
    have hpt_conj : ptCopy1 (kron2 U (U.map star) * A * kron2 Uᴴ (U.map star)ᴴ) =
        kron2 U U * ptCopy1 A * kron2 Uᴴ Uᴴ := by
      ext ⟨a0, a1⟩ ⟨b0, b1⟩
      simp only [ptCopy1, Matrix.mul_apply, kron2, Matrix.of_apply, Matrix.conjTranspose_apply,
        Matrix.map_apply, star_star]
      simp_rw [Finset.sum_mul, Fintype.sum_prod_type]
      -- LHS: ∑ x0 x1 y0 y1, U a0 y0 * star (U b1 y1) * A (y0, y1) (x0, x1) * (star (U b0 x0) * U a1 x1)
      -- RHS: ∑ x0 x1 y0 y1, U a0 y0 * U a1 y1 * A (y0, x1) (x0, y1) * (star (U b0 x0) * star (U b1 x1))
      -- Swap `x1 ↔ y1` on LHS!
      calc ∑ x0 : Fin d, ∑ x1 : Fin d, ∑ y0 : Fin d, ∑ y1 : Fin d,
            U a0 y0 * star (U b1 y1) * A (y0, y1) (x0, x1) * (star (U b0 x0) * U a1 x1)
          = ∑ x0 : Fin d, ∑ y0 : Fin d, ∑ x1 : Fin d, ∑ y1 : Fin d,
            U a0 y0 * star (U b1 y1) * A (y0, y1) (x0, x1) * (star (U b0 x0) * U a1 x1) := by
            apply Finset.sum_congr rfl; intro x0 _; exact Finset.sum_comm
        _ = ∑ x0 : Fin d, ∑ y0 : Fin d, ∑ y1 : Fin d, ∑ x1 : Fin d,
            U a0 y0 * star (U b1 y1) * A (y0, y1) (x0, x1) * (star (U b0 x0) * U a1 x1) := by
            apply Finset.sum_congr rfl; intro x0 _; apply Finset.sum_congr rfl; intro y0 _; exact Finset.sum_comm
        _ = ∑ x0 : Fin d, ∑ y1 : Fin d, ∑ y0 : Fin d, ∑ x1 : Fin d,
            U a0 y0 * U a1 x1 * A (y0, y1) (x0, x1) * (star (U b0 x0) * star (U b1 y1)) := by
            apply Finset.sum_congr rfl; intro x0 _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro y1 _; apply Finset.sum_congr rfl; intro y0 _
            apply Finset.sum_congr rfl; intro x1 _; ring
        _ = ∑ x0 : Fin d, ∑ x1 : Fin d, ∑ y0 : Fin d, ∑ y1 : Fin d,
            U a0 y0 * U a1 y1 * A (y0, x1) (x0, y1) * (star (U b0 x0) * star (U b1 x1)) := rfl
    constructor
    · intro h; rw [← hpt_conj, h]
    · intro h
      have h1 := congrArg ptCopy1 h
      rw [← hpt_conj, ptCopy1_invol, ptCopy1_invol] at h1
      exact h1
  constructor
  · intro h U hU; exact (hstep U hU).mp (h U hU)
  · intro h U hU; exact (hstep U hU).mpr (h U hU)

/-- Single-qudit commutant of `{U ⊗ Ū : U ∈ U(d)}` for all `d ≥ 2`. -/
theorem local_UUbar_commutant {d : ℕ} (hd : 2 ≤ d) (A : Matrix (Q2 d) (Q2 d) ℂ) :
    IsLocalUUbarInv A ↔ ∃ c0 c1 : ℂ, A = c0 • projBell d + c1 • projBellCompl d := by
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [isLocalUUbarInv_iff_ptCopy1, local_UU_commutant hd]
  have hpt1 : ptCopy1 (1 : Matrix (Q2 d) (Q2 d) ℂ) = 1 := by
    ext ⟨a0, a1⟩ ⟨b0, b1⟩; simp [ptCopy1, Matrix.one_apply, eq_comm]
  have hpt_swap : ptCopy1 (swapOp d) = (d : ℂ) • projBell d := by
    ext ⟨a0, a1⟩ ⟨b0, b1⟩
    simp only [ptCopy1, swapOp, projBell, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : a0 = a1 ∧ b0 = b1
    · rcases h with ⟨h1, h2⟩; simp [h1, h2, mul_inv_cancel₀ hd_ne]
    · have h' : ¬ (a0 = a1 ∧ b1 = b0) := fun ⟨h1, h2⟩ => h ⟨h1, h2.symm⟩
      simp [h, h']
  have hpt_add : ∀ X Y : Matrix (Q2 d) (Q2 d) ℂ, ptCopy1 (X + Y) = ptCopy1 X + ptCopy1 Y := by
    intro X Y; ext ⟨a0, a1⟩ ⟨b0, b1⟩; rfl
  have hpt_sub : ∀ X Y : Matrix (Q2 d) (Q2 d) ℂ, ptCopy1 (X - Y) = ptCopy1 X - ptCopy1 Y := by
    intro X Y; ext ⟨a0, a1⟩ ⟨b0, b1⟩; rfl
  have hpt_smul : ∀ (c : ℂ) (X : Matrix (Q2 d) (Q2 d) ℂ), ptCopy1 (c • X) = c • ptCopy1 X := by
    intro c X; ext ⟨a0, a1⟩ ⟨b0, b1⟩; rfl
  constructor
  · rintro ⟨a, b, h⟩
    have hA : A = ptCopy1 (a • projSym d + b • projAnti d) := by rw [← h, ptCopy1_invol]
    refine ⟨(a + b) / 2 + (a - b) / 2 * d, (a + b) / 2, ?_⟩
    rw [hA, hpt_add, hpt_smul, hpt_smul]
    simp only [projSym, projAnti, projBellCompl, hpt_smul, hpt_add, hpt_sub, hpt1, hpt_swap]
    ext ⟨r0, r1⟩ ⟨s0, s1⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · rintro ⟨c0, c1, rfl⟩
    have hpt_bell : ptCopy1 (projBell d) = (d : ℂ)⁻¹ • swapOp d := by
      have h := congrArg ptCopy1 hpt_swap
      rw [ptCopy1_invol, hpt_smul] at h
      calc ptCopy1 (projBell d) = (d : ℂ)⁻¹ • ((d : ℂ) • ptCopy1 (projBell d)) := by
            rw [smul_smul, inv_mul_cancel₀ hd_ne, one_smul]
        _ = (d : ℂ)⁻¹ • swapOp d := by rw [← h]
    refine ⟨c1 + (c0 - c1) / d, c1 - (c0 - c1) / d, ?_⟩
    rw [hpt_add, hpt_smul, hpt_smul, projBellCompl, hpt_sub, hpt1, hpt_bell]
    ext ⟨r0, r1⟩ ⟨s0, s1⟩
    simp only [projSym, projAnti, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hd_ne]
    ring

/-! ### Part 2: General `n`-Party Commutant & PSD-Cone Generation -/

/-- Tensor product of `n` single-qudit two-copy operators on `Fin n → Q2 d`. -/
def tensorQ2 {n d : ℕ} (M : Fin n → Matrix (Q2 d) (Q2 d) ℂ) :
    Matrix (Fin n → Q2 d) (Fin n → Q2 d) ℂ :=
  Matrix.of fun x y => ∏ j : Fin n, M j (x j) (y j)

/-- `n`-party `U(d)^{⊗ n}`-invariance on `(ℂ^d)^{⊗ 2n}`. -/
def IsNPartyUUInv {n d : ℕ} (A : Matrix (Fin n → Q2 d) (Fin n → Q2 d) ℂ) : Prop :=
  ∀ (U : Fin n → Matrix (Fin d) (Fin d) ℂ), (∀ j, IsUnitaryMat (U j)) →
    tensorQ2 (fun j => kron2 (U j) (U j)) * A = A * tensorQ2 (fun j => kron2 (U j) (U j))

/-- `n`-party `(U(d) ⊗ Ū(d))^{⊗ n}`-invariance on `(ℂ^d)^{⊗ 2n}`. -/
def IsNPartyUUbarInv {n d : ℕ} (A : Matrix (Fin n → Q2 d) (Fin n → Q2 d) ℂ) : Prop :=
  ∀ (U : Fin n → Matrix (Fin d) (Fin d) ℂ), (∀ j, IsUnitaryMat (U j)) →
    tensorQ2 (fun j => kron2 (U j) ((U j).map star)) * A =
    A * tensorQ2 (fun j => kron2 (U j) ((U j).map star))

/-- Minimal `U(d)^{⊗ n}`-invariant orthogonal projector `Π_-^{⊗ T} ⊗ Π_+^{⊗ Tᶜ}`. -/
def rainsProj {n d : ℕ} (T : Finset (Fin n)) : Matrix (Fin n → Q2 d) (Fin n → Q2 d) ℂ :=
  tensorQ2 (fun j => if j ∈ T then projAnti d else projSym d)

/-- Minimal `(U(d) ⊗ Ū(d))^{⊗ n}`-invariant orthogonal projector `Q_0^{⊗ Sᶜ} ⊗ Q_1^{⊗ S}`. -/
def bellProj {n d : ℕ} (S : Finset (Fin n)) : Matrix (Fin n → Q2 d) (Fin n → Q2 d) ℂ :=
  tensorQ2 (fun j => if j ∈ S then projBellCompl d else projBell d)

/-- Projector `Q_0^{⊗ K} ⊗ I^{⊗ Kᶜ}` used in Eq. (14). -/
def bellProjK {n d : ℕ} (K : Finset (Fin n)) : Matrix (Fin n → Q2 d) (Fin n → Q2 d) ℂ :=
  tensorQ2 (fun j => if j ∈ K then projBell d else 1)

/-- Single-qudit projector-pair algebraic properties for `(P0, P1)`. -/
structure LocalProjPair (d : ℕ) where
  P0 : Matrix (Q2 d) (Q2 d) ℂ
  P1 : Matrix (Q2 d) (Q2 d) ℂ
  hH0 : P0.IsHermitian
  hH1 : P1.IsHermitian
  hidem0 : P0 * P0 = P0
  hidem1 : P1 * P1 = P1
  horth : P0 * P1 = 0
  hsum : P0 + P1 = 1
  v0 : Q2 d → ℂ
  v1 : Q2 d → ℂ
  hv0_mem : P0.mulVec v0 = v0
  hv1_mem : P1.mulVec v1 = v1
  hv0_ne : ∑ x, star (v0 x) * v0 x ≠ 0
  hv1_ne : ∑ x, star (v1 x) * v1 x ≠ 0

private lemma swapOp_sq (d : ℕ) : swapOp d * swapOp d = 1 := by
  ext ⟨a0, a1⟩ ⟨b0, b1⟩
  simp only [Matrix.mul_apply, swapOp, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single (a1, a0)]
  · simp [eq_comm, and_comm]
  · intro x _ hx
    have : ¬ (a0 = x.2 ∧ a1 = x.1) := fun ⟨h1, h2⟩ => hx (Prod.ext h2.symm h1.symm)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

def projSym_pair {d : ℕ} (hd : 2 ≤ d) : LocalProjPair d where
  P0 := projSym d
  P1 := projAnti d
  hH0 := by
    ext ⟨a0, a1⟩ ⟨b0, b1⟩
    simp only [Matrix.conjTranspose_apply, projSym, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, swapOp, Matrix.of_apply, smul_eq_mul, star_mul', star_add, Prod.mk.injEq]
    have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by norm_num
    rw [h2]; congr 1; congr 1
    · by_cases h : b0 = a0 ∧ b1 = a1
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h' : ¬ (a0 = b0 ∧ a1 = b1) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩; simp [h, h']
    · by_cases h : b0 = a1 ∧ b1 = a0
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h' : ¬ (a0 = b1 ∧ a1 = b0) := fun ⟨h1, h2⟩ => h ⟨h2.symm, h1.symm⟩; simp [h, h']
  hH1 := by
    ext ⟨a0, a1⟩ ⟨b0, b1⟩
    simp only [Matrix.conjTranspose_apply, projAnti, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, swapOp, Matrix.of_apply, smul_eq_mul, star_mul', star_sub, Prod.mk.injEq]
    have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by norm_num
    rw [h2]; congr 1; congr 1
    · by_cases h : b0 = a0 ∧ b1 = a1
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h' : ¬ (a0 = b0 ∧ a1 = b1) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩; simp [h, h']
    · by_cases h : b0 = a1 ∧ b1 = a0
      · rcases h with ⟨rfl, rfl⟩; simp
      · have h' : ¬ (a0 = b1 ∧ a1 = b0) := fun ⟨h1, h2⟩ => h ⟨h2.symm, h1.symm⟩; simp [h, h']
  hidem0 := by
    ext a b
    simp only [projSym, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_one, Matrix.one_mul, swapOp_sq, smul_smul, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  hidem1 := by
    ext a b
    simp only [projAnti, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_one, Matrix.one_mul, swapOp_sq, smul_smul, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  horth := by
    ext a b
    simp only [projSym, projAnti, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_sub,
      Matrix.mul_one, Matrix.one_mul, swapOp_sq, smul_smul, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  hsum := by
    ext a b
    simp only [projSym, projAnti, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  v0 := fun x => if x = (⟨0, by omega⟩, ⟨0, by omega⟩) then 1 else 0
  v1 := fun x =>
    if x = (⟨0, by omega⟩, ⟨1, by omega⟩) then 1
    else if x = (⟨1, by omega⟩, ⟨0, by omega⟩) then -1 else 0
  hv0_mem := by
    let i0 : Fin d := ⟨0, by omega⟩
    ext ⟨a0, a1⟩
    simp only [Matrix.mulVec, dotProduct, projSym, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, swapOp, Matrix.of_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (i0, i0)]
    · by_cases h : (a0, a1) = (i0, i0)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp only [↓reduceIte, and_self, mul_one]; norm_num
      · have h' : ¬ (a0 = i0 ∧ a1 = i0) := fun ⟨h1, h2⟩ => h (Prod.ext h1 h2)
        change (2 : ℂ)⁻¹ * ((if (a0, a1) = (i0, i0) then 1 else 0) + (if a0 = i0 ∧ a1 = i0 then 1 else 0)) *
            (if (i0, i0) = (i0, i0) then 1 else 0) = if (a0, a1) = (i0, i0) then 1 else 0
        simp [h, h']
    · intro k _ hk; change _ * (if k = (i0, i0) then (1 : ℂ) else 0) = 0; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  hv1_mem := by
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    have hp : (i0, i1) ≠ (i1, i0) := fun h => hi01 (congrArg Prod.fst h)
    ext ⟨a0, a1⟩
    simp only [Matrix.mulVec, dotProduct, projAnti, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, swapOp, Matrix.of_apply, smul_eq_mul]
    rw [Finset.sum_eq_add (i0, i1) (i1, i0) hp]
    · change (2 : ℂ)⁻¹ * ((if (a0, a1) = (i0, i1) then 1 else 0) - (if a0 = i1 ∧ a1 = i0 then 1 else 0)) *
          (if (i0, i1) = (i0, i1) then 1 else if (i0, i1) = (i1, i0) then -1 else 0) +
        (2 : ℂ)⁻¹ * ((if (a0, a1) = (i1, i0) then 1 else 0) - (if a0 = i0 ∧ a1 = i1 then 1 else 0)) *
          (if (i1, i0) = (i0, i1) then 1 else if (i1, i0) = (i1, i0) then -1 else 0) =
        if (a0, a1) = (i0, i1) then 1 else if (a0, a1) = (i1, i0) then -1 else 0
      by_cases h1 : (a0, a1) = (i0, i1)
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        simp [hp, Ne.symm hp, hi01, Ne.symm hi01]; norm_num
      · by_cases h2 : (a0, a1) = (i1, i0)
        · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
          simp [hp, Ne.symm hp, hi01, Ne.symm hi01]; norm_num
        · have h1' : ¬ (a0 = i0 ∧ a1 = i1) := fun ⟨ha, hb⟩ => h1 (Prod.ext ha hb)
          have h2' : ¬ (a0 = i1 ∧ a1 = i0) := fun ⟨ha, hb⟩ => h2 (Prod.ext ha hb)
          simp [h1, h2, h1', h2']
    · intro k _ hk
      change _ * (if k = (i0, i1) then (1 : ℂ) else if k = (i1, i0) then -1 else 0) = 0
      simp [hk.1, hk.2]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  hv0_ne := by
    let i0 : Fin d := ⟨0, by omega⟩
    rw [Finset.sum_eq_single (i0, i0)]
    · change star (if (i0, i0) = (i0, i0) then (1 : ℂ) else 0) * (if (i0, i0) = (i0, i0) then 1 else 0) ≠ 0
      simp
    · intro k _ hk
      change star (if k = (i0, i0) then (1 : ℂ) else 0) * (if k = (i0, i0) then 1 else 0) = 0
      simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  hv1_ne := by
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    have hp : (i0, i1) ≠ (i1, i0) := fun h => hi01 (congrArg Prod.fst h)
    rw [Finset.sum_eq_add (i0, i1) (i1, i0) hp]
    · change star (if (i0, i1) = (i0, i1) then (1 : ℂ) else if (i0, i1) = (i1, i0) then -1 else 0) *
          (if (i0, i1) = (i0, i1) then 1 else if (i0, i1) = (i1, i0) then -1 else 0) +
        star (if (i1, i0) = (i0, i1) then (1 : ℂ) else if (i1, i0) = (i1, i0) then -1 else 0) *
          (if (i1, i0) = (i0, i1) then 1 else if (i1, i0) = (i1, i0) then -1 else 0) ≠ 0
      simp only [↓reduceIte, Ne.symm hp, star_one, star_neg, mul_one, mul_neg, neg_neg]; norm_num
    · intro k _ hk
      change star (if k = (i0, i1) then (1 : ℂ) else if k = (i1, i0) then -1 else 0) *
        (if k = (i0, i1) then 1 else if k = (i1, i0) then -1 else 0) = 0
      simp [hk.1, hk.2]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma projBell_sq {d : ℕ} (hd : 1 ≤ d) : projBell d * projBell d = projBell d := by
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  ext ⟨a0, a1⟩ ⟨b0, b1⟩
  simp only [Matrix.mul_apply, projBell, Matrix.of_apply]
  by_cases h : a0 = a1 ∧ b0 = b1
  · rcases h with ⟨h1, h2⟩
    simp only [h1, h2, true_and, and_true, ↓reduceIte]
    rw [Fintype.sum_prod_type]
    have hs : ∑ x : Fin d, ∑ y : Fin d, (if x = y then (d : ℂ)⁻¹ else 0) * (if x = y then (d : ℂ)⁻¹ else 0) =
        ∑ _x : Fin d, (d : ℂ)⁻¹ * (d : ℂ)⁻¹ := by
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    change ∑ x : Fin d, ∑ y : Fin d, (if x = y then (d : ℂ)⁻¹ else 0) * (if x = y then (d : ℂ)⁻¹ else 0) = _
    rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd_ne]
  · simp only [h, ↓reduceIte]
    apply Finset.sum_eq_zero; intro x _
    by_cases ha : a0 = a1 <;> by_cases hb : b0 = b1 <;> simp_all

def projBell_pair {d : ℕ} (hd : 2 ≤ d) : LocalProjPair d where
  P0 := projBell d
  P1 := projBellCompl d
  hH0 := by
    ext ⟨a0, a1⟩ ⟨b0, b1⟩
    simp only [Matrix.conjTranspose_apply, projBell, Matrix.of_apply]
    by_cases h : b0 = b1 ∧ a0 = a1
    · simp [h.1, h.2]
    · have h' : ¬ (a0 = a1 ∧ b0 = b1) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
      simp [h, h']
  hH1 := by
    have h0 : (projBell d)ᴴ = projBell d := by
      ext ⟨a0, a1⟩ ⟨b0, b1⟩
      simp only [Matrix.conjTranspose_apply, projBell, Matrix.of_apply]
      by_cases h : b0 = b1 ∧ a0 = a1
      · simp [h.1, h.2]
      · have h' : ¬ (a0 = a1 ∧ b0 = b1) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩; simp [h, h']
    simp [Matrix.IsHermitian, projBellCompl, h0]
  hidem0 := projBell_sq (d := d) (by omega)
  hidem1 := by simp [projBellCompl, Matrix.sub_mul, Matrix.mul_sub, projBell_sq (d := d) (by omega)]
  horth := by simp [projBellCompl, Matrix.mul_sub, projBell_sq (d := d) (by omega)]
  hsum := by simp [projBellCompl]
  v0 := fun x => if x.1 = x.2 then 1 else 0
  v1 := fun x => if x = (⟨0, by omega⟩, ⟨1, by omega⟩) then 1 else 0
  hv0_mem := by
    have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    ext ⟨a0, a1⟩
    simp only [Matrix.mulVec, dotProduct, projBell, Matrix.of_apply]
    by_cases ha : a0 = a1
    · simp only [ha, true_and, ↓reduceIte]
      rw [Fintype.sum_prod_type]
      have hs : ∑ x : Fin d, ∑ y : Fin d, (if x = y then (d : ℂ)⁻¹ else 0) * (if x = y then (1 : ℂ) else 0) =
          ∑ _x : Fin d, (d : ℂ)⁻¹ := by
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      change ∑ x : Fin d, ∑ y : Fin d, (if x = y then (d : ℂ)⁻¹ else 0) * (if x = y then (1 : ℂ) else 0) = _
      rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hd_ne]
    · simp only [ha, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  hv1_mem := by
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    ext ⟨a0, a1⟩
    simp only [Matrix.mulVec, dotProduct, projBellCompl, Matrix.sub_apply, Matrix.one_apply,
      projBell, Matrix.of_apply]
    rw [Finset.sum_eq_single (i0, i1)]
    · change ((if (a0, a1) = (i0, i1) then (1 : ℂ) else 0) - (if a0 = a1 ∧ i0 = i1 then (d : ℂ)⁻¹ else 0)) *
          (if (i0, i1) = (i0, i1) then 1 else 0) = if (a0, a1) = (i0, i1) then 1 else 0
      simp [hi01]
    · intro k _ hk; change _ * (if k = (i0, i1) then (1 : ℂ) else 0) = 0; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  hv0_ne := by
    rw [Fintype.sum_prod_type]
    have hs : ∑ x : Fin d, ∑ y : Fin d, star (if x = y then (1 : ℂ) else 0) * (if x = y then 1 else 0) =
        (d : ℂ) := by
      have : ∀ x : Fin d, ∑ y : Fin d, star (if x = y then (1 : ℂ) else 0) * (if x = y then 1 else 0) = 1 := by
        intro x; rw [Finset.sum_eq_single x] <;> simp (config := { contextual := true }) [Ne.symm]
      simp_rw [this]; simp
    change ∑ x : Fin d, ∑ y : Fin d, star (if x = y then (1 : ℂ) else 0) * (if x = y then 1 else 0) ≠ 0
    rw [hs]
    exact_mod_cast (by omega : d ≠ 0)
  hv1_ne := by
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    rw [Finset.sum_eq_single (i0, i1)]
    · change star (if (i0, i1) = (i0, i1) then (1 : ℂ) else 0) * (if (i0, i1) = (i0, i1) then 1 else 0) ≠ 0
      simp
    · intro k _ hk
      change star (if k = (i0, i1) then (1 : ℂ) else 0) * (if k = (i0, i1) then 1 else 0) = 0
      simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Tensor projector family `P_S := ⊗_{j ∈ S} P1 ⊗ ⊗_{j ∉ S} P0`. -/
def pairTensorProj {n d : ℕ} (P : LocalProjPair d) (S : Finset (Fin n)) :
    Matrix (Fin n → Q2 d) (Fin n → Q2 d) ℂ :=
  tensorQ2 (fun j => if j ∈ S then P.P1 else P.P0)

lemma pairTensorProj_mul {n d : ℕ} (P : LocalProjPair d) (S T : Finset (Fin n)) :
    pairTensorProj P S * pairTensorProj P T = if S = T then pairTensorProj P S else 0 := by
  have horth10 : P.P1 * P.P0 = 0 := by
    have := congrArg Matrix.conjTranspose P.horth
    simpa [Matrix.conjTranspose_mul, P.hH0.eq, P.hH1.eq] using this
  ext x y
  simp only [Matrix.mul_apply, pairTensorProj, tensorQ2, Matrix.of_apply]
  have hprod : ∑ z : Fin n → Q2 d,
      (∏ j : Fin n, (if j ∈ S then P.P1 else P.P0) (x j) (z j)) *
      (∏ j : Fin n, (if j ∈ T then P.P1 else P.P0) (z j) (y j)) =
      ∏ j : Fin n, ((if j ∈ S then P.P1 else P.P0) * (if j ∈ T then P.P1 else P.P0)) (x j) (y j) := by
    symm
    simp_rw [Matrix.mul_apply]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl; intro z _
    rw [Finset.prod_mul_distrib]
  rw [hprod]
  by_cases hST : S = T
  · subst hST
    simp only [↓reduceIte]
    apply Finset.prod_congr rfl; intro j _
    by_cases hj : j ∈ S <;> simp [hj, P.hidem0, P.hidem1]
  · simp only [hST, ↓reduceIte, Matrix.zero_apply]
    have hex : ∃ j : Fin n, (j ∈ S ∧ j ∉ T) ∨ (j ∉ S ∧ j ∈ T) := by
      by_contra hall; push Not at hall
      exact hST (Finset.ext fun j => ⟨fun h => (hall j).1 h, fun h => by_contra fun hn => (hall j).2 hn h⟩)
    rcases hex with ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · apply Finset.prod_eq_zero (Finset.mem_univ j); simp [h1, h2, horth10]
    · apply Finset.prod_eq_zero (Finset.mem_univ j); simp [h1, h2, P.horth]

lemma pairTensorProj_hermitian {n d : ℕ} (P : LocalProjPair d) (S : Finset (Fin n)) :
    (pairTensorProj P S).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pairTensorProj, tensorQ2, Matrix.of_apply, star_prod]
  apply Finset.prod_congr rfl; intro j _
  by_cases hj : j ∈ S
  · simp only [hj, ↓reduceIte]
    exact congrFun (congrFun P.hH1.eq (x j)) (y j)
  · simp only [hj, ↓reduceIte]
    exact congrFun (congrFun P.hH0.eq (x j)) (y j)

/-- Exact PSD-cone characterization for any `LocalProjPair`:
`∑ S, c S • P_S` is PSD iff every coefficient `c S` is real and non-negative. -/
theorem pairTensorProj_posSemidef_iff {n d : ℕ} (P : LocalProjPair d) (c : Finset (Fin n) → ℂ) :
    (∑ S : Finset (Fin n), c S • pairTensorProj P S).PosSemidef ↔
      ∀ S : Finset (Fin n), (c S).im = 0 ∧ 0 ≤ (c S).re := by
  have horth10 : P.P1 * P.P0 = 0 := by
    have := congrArg Matrix.conjTranspose P.horth
    simpa [Matrix.conjTranspose_mul, P.hH0.eq, P.hH1.eq] using this
  have hP0v1 : P.P0.mulVec P.v1 = 0 := by
    rw [← P.hv1_mem, Matrix.mulVec_mulVec, P.horth, Matrix.zero_mulVec]
  have hP1v0 : P.P1.mulVec P.v0 = 0 := by
    rw [← P.hv0_mem, Matrix.mulVec_mulVec, horth10, Matrix.zero_mulVec]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro hpsd S
    let w : (Fin n → Q2 d) → ℂ := fun x => ∏ j : Fin n, (if j ∈ S then P.v1 else P.v0) (x j)
    have hmul : ∀ T : Finset (Fin n),
        (pairTensorProj P T).mulVec w = if T = S then w else 0 := by
      intro T
      ext x
      simp only [Matrix.mulVec, dotProduct, pairTensorProj, tensorQ2, Matrix.of_apply, w]
      have hprod : ∑ y : Fin n → Q2 d,
          (∏ j : Fin n, (if j ∈ T then P.P1 else P.P0) (x j) (y j)) *
          (∏ j : Fin n, (if j ∈ S then P.v1 else P.v0) (y j)) =
          ∏ j : Fin n, ((if j ∈ T then P.P1 else P.P0).mulVec (if j ∈ S then P.v1 else P.v0)) (x j) := by
        symm
        simp_rw [Matrix.mulVec, dotProduct]
        rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl; intro y _
        rw [Finset.prod_mul_distrib]
      rw [hprod]
      by_cases hTS : T = S
      · subst hTS; simp only [↓reduceIte]
        apply Finset.prod_congr rfl; intro j _
        by_cases hj : j ∈ T <;> simp [hj, P.hv0_mem, P.hv1_mem]
      · simp only [hTS, ↓reduceIte, Pi.zero_apply]
        have hex : ∃ j : Fin n, (j ∈ T ∧ j ∉ S) ∨ (j ∉ T ∧ j ∈ S) := by
          by_contra hall; push Not at hall
          exact hTS (Finset.ext fun j => ⟨fun h => (hall j).1 h, fun h => by_contra fun hn => (hall j).2 hn h⟩)
        rcases hex with ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · apply Finset.prod_eq_zero (Finset.mem_univ j); simp [h1, h2, hP1v0]
        · apply Finset.prod_eq_zero (Finset.mem_univ j); simp [h1, h2, hP0v1]
    have hquad : star w ⬝ᵥ (∑ T : Finset (Fin n), c T • pairTensorProj P T).mulVec w =
        c S * (star w ⬝ᵥ w) := by
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul, hmul]
      rw [Finset.sum_eq_single S]
      · simp
      · intro T _ hTS; simp [hTS]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hnorm_pos : 0 < (star w ⬝ᵥ w).re ∧ (star w ⬝ᵥ w).im = 0 := by
      have hww : star w ⬝ᵥ w = ∏ j : Fin n,
          ∑ q : Q2 d, star ((if j ∈ S then P.v1 else P.v0) q) * (if j ∈ S then P.v1 else P.v0) q := by
        symm; rw [Fintype.prod_sum]
        simp only [dotProduct, Pi.star_apply, w, star_prod, Finset.prod_mul_distrib]
      rw [hww]
      have hterm : ∀ j : Fin n,
          0 < (∑ q : Q2 d, star ((if j ∈ S then P.v1 else P.v0) q) * (if j ∈ S then P.v1 else P.v0) q).re ∧
          (∑ q : Q2 d, star ((if j ∈ S then P.v1 else P.v0) q) * (if j ∈ S then P.v1 else P.v0) q).im = 0 := by
        intro j
        have hnn : ∀ v : Q2 d → ℂ, (∑ q, star (v q) * v q ≠ 0) →
            0 < (∑ q, star (v q) * v q).re ∧ (∑ q, star (v q) * v q).im = 0 := by
          intro v hne
          have him : (∑ q, star (v q) * v q).im = 0 := by
            rw [Complex.im_sum]
            apply Finset.sum_eq_zero; intro q _
            simp only [RCLike.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
          have hre_nn : 0 ≤ (∑ q, star (v q) * v q).re := by
            rw [Complex.re_sum]
            apply Finset.sum_nonneg; intro q _
            simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
            nlinarith [sq_nonneg (v q).re, sq_nonneg (v q).im]
          have hre_ne : (∑ q, star (v q) * v q).re ≠ 0 := by
            intro h0; exact hne (Complex.ext h0 him)
          exact ⟨lt_of_le_of_ne hre_nn (Ne.symm hre_ne), him⟩
        by_cases hj : j ∈ S
        · simp only [hj, ↓reduceIte]; exact hnn P.v1 P.hv1_ne
        · simp only [hj, ↓reduceIte]; exact hnn P.v0 P.hv0_ne
      have hprod_pos : ∀ (s : Finset (Fin n)) (f : Fin n → ℂ),
          (∀ j ∈ s, 0 < (f j).re ∧ (f j).im = 0) →
          0 < (∏ j ∈ s, f j).re ∧ (∏ j ∈ s, f j).im = 0 := by
        intro s f hf
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons]
          have h1 := hf a (Finset.mem_cons_self a s)
          have h2 := ih (fun j hj => hf j (Finset.mem_cons_of_mem hj))
          refine ⟨?_, ?_⟩
          · simp [Complex.mul_re, h1.2, h2.2, mul_pos h1.1 h2.1]
          · simp [Complex.mul_im, h1.2, h2.2]
      exact hprod_pos Finset.univ _ (fun j _ => hterm j)
    have hnn := hpsd.2 w
    rw [hquad] at hnn
    have hre : (c S * (star w ⬝ᵥ w)).re = (c S).re * (star w ⬝ᵥ w).re := by
      simp [Complex.mul_re, hnorm_pos.2]
    have him : (c S * (star w ⬝ᵥ w)).im = (c S).im * (star w ⬝ᵥ w).re := by
      simp [Complex.mul_im, hnorm_pos.2]
    have hquad_real : (star w ⬝ᵥ (∑ T : Finset (Fin n), c T • pairTensorProj P T).mulVec w).im = 0 := by
      have hst : star (star w ⬝ᵥ (∑ T : Finset (Fin n), c T • pairTensorProj P T).mulVec w) =
          star w ⬝ᵥ (∑ T : Finset (Fin n), c T • pairTensorProj P T).mulVec w := by
        have hH := hpsd.1
        calc star (star w ⬝ᵥ (∑ T, c T • pairTensorProj P T).mulVec w)
            = star ((∑ T, c T • pairTensorProj P T).mulVec w) ⬝ᵥ w := by
              simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
              apply Finset.sum_congr rfl; intro x _; ring
          _ = (star w ᵥ* (∑ T, c T • pairTensorProj P T)ᴴ) ⬝ᵥ w := by
              rw [Matrix.star_mulVec]
          _ = star w ⬝ᵥ (∑ T, c T • pairTensorProj P T).mulVec w := by
              rw [hH.eq, Matrix.dotProduct_mulVec]
      have hconj := congrArg Complex.im hst
      simp only [RCLike.star_def, Complex.conj_im] at hconj
      linarith
    rw [hquad, him] at hquad_real
    have hc_im : (c S).im = 0 := (mul_eq_zero.mp hquad_real).resolve_right (ne_of_gt hnorm_pos.1)
    have hc_re : 0 ≤ (c S).re := by
      have : 0 ≤ (c S).re * (star w ⬝ᵥ w).re := by
        rw [← hre]; exact (Complex.le_def.mp hnn).1
      exact nonneg_of_mul_nonneg_left this hnorm_pos.1
    exact ⟨hc_im, hc_re⟩
  · intro hc
    constructor
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      apply Finset.sum_congr rfl; intro S _
      rw [Matrix.conjTranspose_smul, (pairTensorProj_hermitian P S).eq]
      congr 1
      exact Complex.ext (by simp) (by simp [(hc S).1])
    · intro w
      have hsum : star w ⬝ᵥ (∑ S : Finset (Fin n), c S • pairTensorProj P S).mulVec w =
          ∑ S : Finset (Fin n), c S * (star ((pairTensorProj P S).mulVec w) ⬝ᵥ (pairTensorProj P S).mulVec w) := by
        simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
        apply Finset.sum_congr rfl; intro S _
        congr 1
        have hid : pairTensorProj P S * pairTensorProj P S = pairTensorProj P S := by
          simpa using pairTensorProj_mul P S S
        calc star w ⬝ᵥ (pairTensorProj P S).mulVec w
            = star w ⬝ᵥ ((pairTensorProj P S * pairTensorProj P S).mulVec w) := by rw [hid]
          _ = (star w ᵥ* pairTensorProj P S) ⬝ᵥ (pairTensorProj P S).mulVec w := by
              rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
          _ = star ((pairTensorProj P S).mulVec w) ⬝ᵥ (pairTensorProj P S).mulVec w := by
              rw [Matrix.star_mulVec, (pairTensorProj_hermitian P S).eq]
      rw [hsum, Complex.le_def]
      constructor
      · rw [Complex.re_sum, Complex.zero_re]
        apply Finset.sum_nonneg; intro S _
        have hvv_im : (star ((pairTensorProj P S).mulVec w) ⬝ᵥ (pairTensorProj P S).mulVec w).im = 0 := by
          simp only [dotProduct, Complex.im_sum]
          apply Finset.sum_eq_zero; intro x _
          simp only [Pi.star_apply, RCLike.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
        have hvv_re : 0 ≤ (star ((pairTensorProj P S).mulVec w) ⬝ᵥ (pairTensorProj P S).mulVec w).re := by
          simp only [dotProduct, Complex.re_sum]
          apply Finset.sum_nonneg; intro x _
          simp only [Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
          nlinarith [sq_nonneg (((pairTensorProj P S).mulVec w) x).re, sq_nonneg (((pairTensorProj P S).mulVec w) x).im]
        rw [Complex.mul_re, (hc S).1, hvv_im, mul_zero, sub_zero]
        exact mul_nonneg (hc S).2 hvv_re
      · rw [Complex.im_sum, Complex.zero_im]
        symm; apply Finset.sum_eq_zero; intro S _
        have hvv_im : (star ((pairTensorProj P S).mulVec w) ⬝ᵥ (pairTensorProj P S).mulVec w).im = 0 := by
          simp only [dotProduct, Complex.im_sum]
          apply Finset.sum_eq_zero; intro x _
          simp only [Pi.star_apply, RCLike.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
        rw [Complex.mul_im, (hc S).1, hvv_im]; ring

/-- General `n`-party commutant expansion: if every single-party slice lies in `span {P0, P1}`,
then the full `n`-party matrix is a linear combination of `pairTensorProj P S`. -/
theorem nparty_commutant_span {n d : ℕ} (hd : 1 ≤ d) (P : LocalProjPair d)
    (htr0 : P.P0.trace ≠ 0) (htr1 : P.P1.trace ≠ 0)
    (A : Matrix (Fin n → Q2 d) (Fin n → Q2 d) ℂ)
    (hslice : ∀ (j : Fin n) (x y : Fin n → Q2 d),
      ∃ c0 c1 : ℂ,
        Matrix.of (fun p q : Q2 d => A (Function.update x j p) (Function.update y j q)) =
          c0 • P.P0 + c1 • P.P1) :
    ∃ c : Finset (Fin n) → ℂ, A = ∑ S : Finset (Fin n), c S • pairTensorProj P S := by
  have horth10 : P.P1 * P.P0 = 0 := by
    have := congrArg Matrix.conjTranspose P.horth
    simpa [Matrix.conjTranspose_mul, P.hH0.eq, P.hH1.eq] using this
  let q0 : Q2 d := (⟨0, by omega⟩, ⟨0, by omega⟩)
  induction n with
  | zero =>
    refine ⟨fun _ => A Fin.elim0 Fin.elim0, ?_⟩
    ext x y
    have hx : x = Fin.elim0 := funext fun j => j.elim0
    have hy : y = Fin.elim0 := funext fun j => j.elim0
    subst hx; subst hy
    simp [pairTensorProj, tensorQ2]
  | succ n ih =>
    let slice0 (x' y' : Fin n → Q2 d) : Matrix (Q2 d) (Q2 d) ℂ :=
      Matrix.of fun p q => A (Fin.cons p x') (Fin.cons q y')
    let A0 : Matrix (Fin n → Q2 d) (Fin n → Q2 d) ℂ :=
      Matrix.of fun x' y' => (P.P0.trace)⁻¹ * (P.P0 * slice0 x' y').trace
    let A1 : Matrix (Fin n → Q2 d) (Fin n → Q2 d) ℂ :=
      Matrix.of fun x' y' => (P.P1.trace)⁻¹ * (P.P1 * slice0 x' y').trace
    have hsplit : ∀ x' y' : Fin n → Q2 d,
        slice0 x' y' = A0 x' y' • P.P0 + A1 x' y' • P.P1 := by
      intro x' y'
      obtain ⟨c0, c1, hc⟩ := hslice 0 (Fin.cons q0 x') (Fin.cons q0 y')
      have hupd : slice0 x' y' =
          Matrix.of (fun p q : Q2 d =>
            A (Function.update (Fin.cons (α := fun _ => Q2 d) q0 x') 0 p)
              (Function.update (Fin.cons (α := fun _ => Q2 d) q0 y') 0 q)) := by
        ext p q
        simp only [slice0, Matrix.of_apply]
        have h1 : Fin.cons (α := fun _ => Q2 d) p x' = Function.update (Fin.cons (α := fun _ => Q2 d) q0 x') 0 p := by
          funext k; cases k using Fin.cases with
          | zero => simp
          | succ m => simp [Fin.succ_ne_zero]
        have h2 : Fin.cons (α := fun _ => Q2 d) q y' = Function.update (Fin.cons (α := fun _ => Q2 d) q0 y') 0 q := by
          funext k; cases k using Fin.cases with
          | zero => simp
          | succ m => simp [Fin.succ_ne_zero]
        rw [h1, h2]
      have hsc : slice0 x' y' = c0 • P.P0 + c1 • P.P1 := hupd.trans hc
      have hc0 : A0 x' y' = c0 := by
        simp only [A0, Matrix.of_apply, hsc, Matrix.mul_add, Matrix.mul_smul, P.hidem0, P.horth,
          smul_zero, add_zero, Matrix.trace_smul, smul_eq_mul]
        field_simp [htr0]
      have hc1 : A1 x' y' = c1 := by
        simp only [A1, Matrix.of_apply, hsc, Matrix.mul_add, Matrix.mul_smul, P.hidem1, horth10,
          smul_zero, zero_add, Matrix.trace_smul, smul_eq_mul]
        field_simp [htr1]
      rw [hc0, hc1, hsc]
    have hslice_sub : ∀ (M : Matrix (Q2 d) (Q2 d) ℂ),
        let B : Matrix (Fin n → Q2 d) (Fin n → Q2 d) ℂ :=
          Matrix.of fun x' y' => (M.trace)⁻¹ * (M * slice0 x' y').trace
        ∀ (j : Fin n) (x' y' : Fin n → Q2 d),
          ∃ c0 c1 : ℂ,
            Matrix.of (fun p q : Q2 d => B (Function.update x' j p) (Function.update y' j q)) =
              c0 • P.P0 + c1 • P.P1 := by
      intro M B j x' y'
      have hterm : ∀ a b : Q2 d, ∃ c0 c1 : ℂ,
          Matrix.of (fun p q : Q2 d =>
            A (Fin.cons b (Function.update x' j p)) (Fin.cons a (Function.update y' j q))) =
            c0 • P.P0 + c1 • P.P1 := by
        intro a b
        obtain ⟨c0, c1, hc⟩ := hslice j.succ (Fin.cons b x') (Fin.cons a y')
        refine ⟨c0, c1, ?_⟩
        rw [← hc]
        ext p q
        simp only [Matrix.of_apply]
        have h1 : Fin.cons (α := fun _ => Q2 d) b (Function.update x' j p) =
            Function.update (Fin.cons (α := fun _ => Q2 d) b x') j.succ p := by
          funext k; cases k using Fin.cases with
          | zero => simp [Ne.symm (Fin.succ_ne_zero j)]
          | succ m => by_cases hm : m = j <;> simp [hm, Fin.succ_inj]
        have h2 : Fin.cons (α := fun _ => Q2 d) a (Function.update y' j q) =
            Function.update (Fin.cons (α := fun _ => Q2 d) a y') j.succ q := by
          funext k; cases k using Fin.cases with
          | zero => simp [Ne.symm (Fin.succ_ne_zero j)]
          | succ m => by_cases hm : m = j <;> simp [hm, Fin.succ_inj]
        rw [h1, h2]
      choose f0 f1 hf using hterm
      refine ⟨(M.trace)⁻¹ * ∑ a : Q2 d, ∑ b : Q2 d, M a b * f0 a b,
              (M.trace)⁻¹ * ∑ a : Q2 d, ∑ b : Q2 d, M a b * f1 a b, ?_⟩
      ext p q
      simp only [B, slice0, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have htr_eq : ∑ a : Q2 d, ∑ b : Q2 d, M a b *
          A (Fin.cons b (Function.update x' j p)) (Fin.cons a (Function.update y' j q)) =
          (∑ a : Q2 d, ∑ b : Q2 d, M a b * f0 a b) * P.P0 p q +
          (∑ a : Q2 d, ∑ b : Q2 d, M a b * f1 a b) * P.P1 p q := by
        simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        have hab := congrFun (congrFun (hf a b) p) q
        simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hab
        rw [hab]; ring
      rw [htr_eq]; ring
    obtain ⟨c0, hc0⟩ := ih A0 (hslice_sub P.P0)
    obtain ⟨c1, hc1⟩ := ih A1 (hslice_sub P.P1)
    let c : Finset (Fin (n + 1)) → ℂ := fun S =>
      let S' : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.succ ∈ S)
      if (0 : Fin (n + 1)) ∈ S then c1 S' else c0 S'
    refine ⟨c, ?_⟩
    ext x y
    have hxy : A x y = slice0 (Fin.tail x) (Fin.tail y) (x 0) (y 0) := by
      simp only [slice0, Matrix.of_apply, Fin.cons_self_tail]
    rw [hxy, hsplit, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
        hc0, hc1]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    let emb0 : Finset (Fin n) ↪ Finset (Fin (n + 1)) :=
      ⟨fun S' => S'.map ⟨Fin.succ, Fin.succ_injective n⟩,
       fun S₁ S₂ h => Finset.map_injective _ h⟩
    let emb1 : Finset (Fin n) ↪ Finset (Fin (n + 1)) :=
      ⟨fun S' => insert (0 : Fin (n + 1)) (S'.map ⟨Fin.succ, Fin.succ_injective n⟩),
       fun S₁ S₂ h => by
         have h0 : ∀ S : Finset (Fin n), (0 : Fin (n + 1)) ∉ S.map ⟨Fin.succ, Fin.succ_injective n⟩ := by
           intro S hm; rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩; exact Fin.succ_ne_zero j hj
         have herase := congrArg (fun T => T.erase (0 : Fin (n + 1))) h
         simp only [Finset.erase_insert (h0 S₁), Finset.erase_insert (h0 S₂)] at herase
         exact Finset.map_injective _ herase⟩
    have hpart : (Finset.univ : Finset (Finset (Fin (n + 1)))) =
        Finset.univ.map emb0 ∪ Finset.univ.map emb1 := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
      let S' : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.succ ∈ S)
      by_cases h0 : (0 : Fin (n + 1)) ∈ S
      · right; refine ⟨S', ?_⟩
        ext k; cases k using Fin.cases with
        | zero =>
          change (0 : Fin (n + 1)) ∈ insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective n⟩) ↔ (0 : Fin (n + 1)) ∈ S
          simp [h0]
        | succ j =>
          change j.succ ∈ insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective n⟩) ↔ j.succ ∈ S
          simp [S', Fin.succ_ne_zero]
      · left; refine ⟨S', ?_⟩
        ext k; cases k using Fin.cases with
        | zero =>
          change (0 : Fin (n + 1)) ∈ S'.map ⟨Fin.succ, Fin.succ_injective n⟩ ↔ (0 : Fin (n + 1)) ∈ S
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, h0, iff_false, not_exists, not_and]
          exact fun j _ => Fin.succ_ne_zero j
        | succ j =>
          change j.succ ∈ S'.map ⟨Fin.succ, Fin.succ_injective n⟩ ↔ j.succ ∈ S
          simp [S']
    have hdisj : Disjoint (Finset.univ.map emb0) (Finset.univ.map emb1) := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      rcases Finset.mem_map.mp h1 with ⟨S₁, _, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨S₂, _, heq⟩
      have hmem : (0 : Fin (n + 1)) ∈ emb1 S₂ := Finset.mem_insert_self _ _
      rw [heq] at hmem
      rcases Finset.mem_map.mp hmem with ⟨j, _, hj⟩
      exact Fin.succ_ne_zero j hj
    rw [hpart, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl; intro S' _
      have h0not : (0 : Fin (n + 1)) ∉ emb0 S' := by
        intro hm; rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩; exact Fin.succ_ne_zero j hj
      have hfilt : Finset.univ.filter (fun j : Fin n => j.succ ∈ emb0 S') = S' := by
        ext j
        rw [Finset.mem_filter]
        change (j ∈ Finset.univ ∧ j.succ ∈ S'.map ⟨Fin.succ, Fin.succ_injective n⟩) ↔ j ∈ S'
        simp
      simp only [c, h0not, ↓reduceIte, hfilt, pairTensorProj, tensorQ2, Matrix.of_apply,
        Fin.prod_univ_succ, Fin.tail]
      have hprod : ∏ i : Fin n, (if i.succ ∈ emb0 S' then P.P1 else P.P0) (x i.succ) (y i.succ) =
          ∏ i : Fin n, (if i ∈ S' then P.P1 else P.P0) (x i.succ) (y i.succ) := by
        apply Finset.prod_congr rfl; intro i _
        have hm : i.succ ∈ emb0 S' ↔ i ∈ S' := by
          change i.succ ∈ S'.map ⟨Fin.succ, Fin.succ_injective n⟩ ↔ i ∈ S'; simp
        simp [hm]
      rw [hprod]; ring
    · apply Finset.sum_congr rfl; intro S' _
      have h0in : (0 : Fin (n + 1)) ∈ emb1 S' := Finset.mem_insert_self _ _
      have hfilt : Finset.univ.filter (fun j : Fin n => j.succ ∈ emb1 S') = S' := by
        ext j
        rw [Finset.mem_filter]
        change (j ∈ Finset.univ ∧ j.succ ∈ insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective n⟩)) ↔ j ∈ S'
        simp [Fin.succ_ne_zero]
      simp only [c, h0in, ↓reduceIte, hfilt, pairTensorProj, tensorQ2, Matrix.of_apply,
        Fin.prod_univ_succ, Fin.tail]
      have hprod : ∏ i : Fin n, (if i.succ ∈ emb1 S' then P.P1 else P.P0) (x i.succ) (y i.succ) =
          ∏ i : Fin n, (if i ∈ S' then P.P1 else P.P0) (x i.succ) (y i.succ) := by
        apply Finset.prod_congr rfl; intro i _
        have hm : i.succ ∈ emb1 S' ↔ i ∈ S' := by
          change i.succ ∈ insert 0 (S'.map ⟨Fin.succ, Fin.succ_injective n⟩) ↔ i ∈ S'
          simp [Fin.succ_ne_zero]
        simp [hm]
      rw [hprod]; ring

private lemma single_party_slice_of_nparty {n d : ℕ}
    (act : Matrix (Fin d) (Fin d) ℂ → Matrix (Q2 d) (Q2 d) ℂ)
    (hact1 : act 1 = 1)
    (A : Matrix (Fin n → Q2 d) (Fin n → Q2 d) ℂ)
    (hA : ∀ (U : Fin n → Matrix (Fin d) (Fin d) ℂ), (∀ j, IsUnitaryMat (U j)) →
      tensorQ2 (fun j => act (U j)) * A = A * tensorQ2 (fun j => act (U j)))
    (j : Fin n) (x y : Fin n → Q2 d) (U : Matrix (Fin d) (Fin d) ℂ) (hU : IsUnitaryMat U) :
    act U * Matrix.of (fun p q : Q2 d => A (Function.update x j p) (Function.update y j q)) =
    Matrix.of (fun p q : Q2 d => A (Function.update x j p) (Function.update y j q)) * act U := by
  let Uvec : Fin n → Matrix (Fin d) (Fin d) ℂ := Function.update (fun _ => 1) j U
  have hUvec : ∀ k, IsUnitaryMat (Uvec k) := by
    intro k
    by_cases hk : k = j
    · subst hk; simpa [Uvec] using hU
    · simp only [Uvec, Function.update_of_ne hk]; exact ⟨by simp, by simp⟩
  ext p q
  have hcomm := congrFun (congrFun (hA Uvec hUvec) (Function.update x j p)) (Function.update y j q)
  simp only [Matrix.mul_apply, tensorQ2, Matrix.of_apply] at hcomm ⊢
  have hL : ∑ z : Fin n → Q2 d,
      (∏ k : Fin n, act (Uvec k) (Function.update x j p k) (z k)) * A z (Function.update y j q) =
      ∑ r : Q2 d, act U p r * A (Function.update x j r) (Function.update y j q) := by
    let emb : Q2 d ↪ (Fin n → Q2 d) :=
      ⟨fun r => Function.update x j r, fun r₁ r₂ h => by simpa using congrFun h j⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      apply Finset.sum_congr rfl; intro r _
      congr 1
      rw [Finset.prod_eq_single j]
      · change act (Uvec j) (Function.update x j p j) (Function.update x j r j) = act U p r
        simp [Uvec]
      · intro k _ hkj
        change act (Uvec k) (Function.update x j p k) (Function.update x j r k) = 1
        simp [Uvec, Function.update_of_ne hkj, hact1]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro z _ hz
      have hne : ∃ k : Fin n, k ≠ j ∧ x k ≠ z k := by
        by_contra hall; push Not at hall
        apply hz
        rw [Finset.mem_map]
        refine ⟨z j, Finset.mem_univ _, ?_⟩
        funext k
        change Function.update x j (z j) k = z k
        by_cases hk : k = j
        · subst hk; simp
        · simp [Function.update_of_ne hk, hall k hk]
      rcases hne with ⟨k, hkj, hxz⟩
      have h0 : ∏ m : Fin n, act (Uvec m) (Function.update x j p m) (z m) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ k)
        simp only [Uvec, Function.update_of_ne hkj, hact1, Matrix.one_apply, hxz, ↓reduceIte]
      rw [h0, zero_mul]
  have hR : ∑ z : Fin n → Q2 d,
      A (Function.update x j p) z * (∏ k : Fin n, act (Uvec k) (z k) (Function.update y j q k)) =
      ∑ r : Q2 d, A (Function.update x j p) (Function.update y j r) * act U r q := by
    let emb : Q2 d ↪ (Fin n → Q2 d) :=
      ⟨fun r => Function.update y j r, fun r₁ r₂ h => by simpa using congrFun h j⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      apply Finset.sum_congr rfl; intro r _
      congr 1
      rw [Finset.prod_eq_single j]
      · change act (Uvec j) (Function.update y j r j) (Function.update y j q j) = act U r q
        simp [Uvec]
      · intro k _ hkj
        change act (Uvec k) (Function.update y j r k) (Function.update y j q k) = 1
        simp [Uvec, Function.update_of_ne hkj, hact1]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro z _ hz
      have hne : ∃ k : Fin n, k ≠ j ∧ z k ≠ y k := by
        by_contra hall; push Not at hall
        apply hz
        rw [Finset.mem_map]
        refine ⟨z j, Finset.mem_univ _, ?_⟩
        funext k
        change Function.update y j (z j) k = z k
        by_cases hk : k = j
        · subst hk; simp
        · simp [Function.update_of_ne hk, hall k hk]
      rcases hne with ⟨k, hkj, hzy⟩
      have h0 : ∏ m : Fin n, act (Uvec m) (z m) (Function.update y j q m) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ k)
        simp only [Uvec, Function.update_of_ne hkj, hact1, Matrix.one_apply, hzy, ↓reduceIte]
      rw [h0, mul_zero]
  rw [hL, hR] at hcomm
  exact hcomm

private lemma projSym_trace_ne_zero {d : ℕ} (hd : 2 ≤ d) : (projSym d).trace ≠ 0 := by
  have htr : (projSym d).trace = ((d * (d + 1) : ℕ) : ℂ) / 2 := by
    simp only [Matrix.trace, Matrix.diag, projSym, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, swapOp, Matrix.of_apply, smul_eq_mul, Fintype.sum_prod_type]
    have h1 : ∑ a : Fin d, ∑ b : Fin d, (2 : ℂ)⁻¹ * (1 + if a = b ∧ b = a then 1 else 0) =
        (2 : ℂ)⁻¹ * (∑ a : Fin d, ∑ b : Fin d, (1 : ℂ) + ∑ a : Fin d, ∑ b : Fin d, if a = b then (1 : ℂ) else 0) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1; congr 1
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
      by_cases h : a = b <;> simp [h]
    have htr_lhs : ∑ a : Fin d, ∑ b : Fin d,
        (2 : ℂ)⁻¹ * ((if True then (1 : ℂ) else 0) + if a = b ∧ b = a then 1 else 0) =
        ∑ a : Fin d, ∑ b : Fin d, (2 : ℂ)⁻¹ * (1 + if a = b ∧ b = a then 1 else 0) := by
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; simp
    change ∑ a : Fin d, ∑ b : Fin d,
        (2 : ℂ)⁻¹ * ((if True then (1 : ℂ) else 0) + if a = b ∧ b = a then 1 else 0) = _
    rw [htr_lhs, h1]
    have hdiag : ∑ a : Fin d, ∑ b : Fin d, (if a = b then (1 : ℂ) else 0) = (d : ℂ) := by
      have : ∀ a : Fin d, ∑ b : Fin d, (if a = b then (1 : ℂ) else 0) = 1 := by
        intro a; rw [Finset.sum_eq_single a] <;> simp (config := { contextual := true }) [Ne.symm]
      simp_rw [this]; simp
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hdiag]
    push_cast; ring
  rw [htr]
  exact div_ne_zero (by exact_mod_cast ne_of_gt (Nat.mul_pos (by omega : 0 < d) (by omega : 0 < d + 1))) (by norm_num)

private lemma projAnti_trace_ne_zero {d : ℕ} (hd : 2 ≤ d) : (projAnti d).trace ≠ 0 := by
  have htr : (projAnti d).trace = ((d * (d - 1) : ℕ) : ℂ) / 2 := by
    simp only [Matrix.trace, Matrix.diag, projAnti, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, swapOp, Matrix.of_apply, smul_eq_mul, Fintype.sum_prod_type]
    have h1 : ∑ a : Fin d, ∑ b : Fin d, (2 : ℂ)⁻¹ * (1 - if a = b ∧ b = a then 1 else 0) =
        (2 : ℂ)⁻¹ * (∑ a : Fin d, ∑ b : Fin d, (1 : ℂ) - ∑ a : Fin d, ∑ b : Fin d, if a = b then (1 : ℂ) else 0) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1; congr 1
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
      by_cases h : a = b <;> simp [h]
    have htr_lhs : ∑ a : Fin d, ∑ b : Fin d,
        (2 : ℂ)⁻¹ * ((if True then (1 : ℂ) else 0) - if a = b ∧ b = a then 1 else 0) =
        ∑ a : Fin d, ∑ b : Fin d, (2 : ℂ)⁻¹ * (1 - if a = b ∧ b = a then 1 else 0) := by
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; simp
    change ∑ a : Fin d, ∑ b : Fin d,
        (2 : ℂ)⁻¹ * ((if True then (1 : ℂ) else 0) - if a = b ∧ b = a then 1 else 0) = _
    rw [htr_lhs, h1]
    have hdiag : ∑ a : Fin d, ∑ b : Fin d, (if a = b then (1 : ℂ) else 0) = (d : ℂ) := by
      have : ∀ a : Fin d, ∑ b : Fin d, (if a = b then (1 : ℂ) else 0) = 1 := by
        intro a; rw [Finset.sum_eq_single a] <;> simp (config := { contextual := true }) [Ne.symm]
      simp_rw [this]; simp
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hdiag]
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
  rw [htr]
  exact div_ne_zero (by exact_mod_cast ne_of_gt (Nat.mul_pos (by omega : 0 < d) (by omega : 0 < d - 1))) (by norm_num)

private lemma projBell_trace_eq_one {d : ℕ} (hd : 1 ≤ d) : (projBell d).trace = 1 := by
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  simp only [Matrix.trace, Matrix.diag, projBell, Matrix.of_apply, Fintype.sum_prod_type]
  have h1 : ∀ a : Fin d, ∑ b : Fin d, (if a = b ∧ a = b then (d : ℂ)⁻¹ else 0) = (d : ℂ)⁻¹ := by
    intro a; rw [Finset.sum_eq_single a] <;> simp (config := { contextual := true }) [Ne.symm]
  change ∑ a : Fin d, ∑ b : Fin d, (if a = b ∧ a = b then (d : ℂ)⁻¹ else 0) = 1
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ hd_ne

private lemma projBellCompl_trace_ne_zero {d : ℕ} (hd : 2 ≤ d) : (projBellCompl d).trace ≠ 0 := by
  have h1 : (1 : Matrix (Q2 d) (Q2 d) ℂ).trace = ((d * d : ℕ) : ℂ) := by
    simp [Matrix.trace, Fintype.card_prod]
  have h4 : 4 ≤ d * d := by nlinarith
  have hsub : (projBellCompl d).trace = ((d * d - 1 : ℕ) : ℂ) := by
    rw [projBellCompl, Matrix.trace_sub, h1, projBell_trace_eq_one (by omega),
        Nat.cast_sub (by omega : 1 ≤ d * d), Nat.cast_one]
  rw [hsub]
  exact_mod_cast ne_of_gt (by omega : 0 < d * d - 1)

/-- **Corollary 1 (`U(d)^{⊗ n}` PSD cone)**: Every `U(d)^{⊗ n}`-invariant PSD operator `Y`
on `(ℂ^d)^{⊗ 2n}` (`d ≥ 2`) is a non-negative real linear combination of the `2^n` minimal
orthogonal projectors `Π_-^{⊗ T} ⊗ Π_+^{⊗ Tᶜ}`. -/
theorem nparty_UU_psd_cone {n d : ℕ} (hd : 2 ≤ d)
    (Y : Matrix (Fin n → Q2 d) (Fin n → Q2 d) ℂ) :
    (IsNPartyUUInv Y ∧ Y.PosSemidef) ↔
      ∃ c : Finset (Fin n) → ℝ, (∀ T, 0 ≤ c T) ∧
        Y = ∑ T : Finset (Fin n), (c T : ℂ) • rainsProj T := by
  have hkron1 : kron2 (1 : Matrix (Fin d) (Fin d) ℂ) 1 = 1 := by
    ext ⟨a0, a1⟩ ⟨b0, b1⟩
    simp only [kron2, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : a0 = b0 <;> by_cases h2 : a1 = b1 <;> simp [h1, h2]
  constructor
  · rintro ⟨hinv, hpsd⟩
    have hslice : ∀ (j : Fin n) (x y : Fin n → Q2 d),
        ∃ c0 c1 : ℂ,
          Matrix.of (fun p q : Q2 d => Y (Function.update x j p) (Function.update y j q)) =
            c0 • (projSym_pair hd).P0 + c1 • (projSym_pair hd).P1 := by
      intro j x y
      exact (local_UU_commutant hd _).mp (fun U hU =>
        single_party_slice_of_nparty (fun V => kron2 V V) hkron1 Y hinv j x y U hU)
    obtain ⟨cC, hcC⟩ := nparty_commutant_span (by omega) (projSym_pair hd)
      (projSym_trace_ne_zero hd) (projAnti_trace_ne_zero hd) Y hslice
    have hnn := (pairTensorProj_posSemidef_iff (projSym_pair hd) cC).mp (hcC ▸ hpsd)
    refine ⟨fun T => (cC T).re, fun T => (hnn T).2, ?_⟩
    rw [hcC]
    apply Finset.sum_congr rfl; intro T _
    have hreal : cC T = ((cC T).re : ℂ) := Complex.ext rfl (hnn T).1
    rw [hreal]; rfl
  · rintro ⟨c, hc, rfl⟩
    constructor
    · intro U hU
      rw [Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl; intro T _
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      ext x y
      simp only [Matrix.mul_apply, rainsProj, tensorQ2, Matrix.of_apply]
      have hL : ∑ z : Fin n → Q2 d,
          (∏ j : Fin n, kron2 (U j) (U j) (x j) (z j)) *
          (∏ j : Fin n, (if j ∈ T then projAnti d else projSym d) (z j) (y j)) =
          ∏ j : Fin n, (kron2 (U j) (U j) * (if j ∈ T then projAnti d else projSym d)) (x j) (y j) := by
        symm; simp_rw [Matrix.mul_apply]; rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl; intro z _; rw [Finset.prod_mul_distrib]
      have hR : ∑ z : Fin n → Q2 d,
          (∏ j : Fin n, (if j ∈ T then projAnti d else projSym d) (x j) (z j)) *
          (∏ j : Fin n, kron2 (U j) (U j) (z j) (y j)) =
          ∏ j : Fin n, ((if j ∈ T then projAnti d else projSym d) * kron2 (U j) (U j)) (x j) (y j) := by
        symm; simp_rw [Matrix.mul_apply]; rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl; intro z _; rw [Finset.prod_mul_distrib]
      rw [hL, hR]
      apply Finset.prod_congr rfl; intro j _
      have hcomm : kron2 (U j) (U j) * (if j ∈ T then projAnti d else projSym d) =
          (if j ∈ T then projAnti d else projSym d) * kron2 (U j) (U j) := by
        split_ifs
        · exact (local_UU_commutant hd _).mpr ⟨0, 1, by simp⟩ (U j) (hU j)
        · exact (local_UU_commutant hd _).mpr ⟨1, 0, by simp⟩ (U j) (hU j)
      rw [hcomm]
    · exact (pairTensorProj_posSemidef_iff (projSym_pair hd) (fun T => (c T : ℂ))).mpr
        (fun T => ⟨Complex.ofReal_im _, by simpa using hc T⟩)

/-- **Corollary 1 (`(U(d) ⊗ Ū(d))^{⊗ n}` PSD cone)**: Every `(U(d) ⊗ Ū(d))^{⊗ n}`-invariant
PSD operator `Z` on `(ℂ^d)^{⊗ 2n}` (`d ≥ 2`) is a non-negative real linear combination of the `2^n`
minimal orthogonal projectors `Q_0^{⊗ Sᶜ} ⊗ Q_1^{⊗ S}`. -/
theorem nparty_UUbar_psd_cone {n d : ℕ} (hd : 2 ≤ d)
    (Z : Matrix (Fin n → Q2 d) (Fin n → Q2 d) ℂ) :
    (IsNPartyUUbarInv Z ∧ Z.PosSemidef) ↔
      ∃ c : Finset (Fin n) → ℝ, (∀ S, 0 ≤ c S) ∧
        Z = ∑ S : Finset (Fin n), (c S : ℂ) • bellProj S := by
  have hkron1 : kron2 (1 : Matrix (Fin d) (Fin d) ℂ) ((1 : Matrix (Fin d) (Fin d) ℂ).map star) = 1 := by
    ext ⟨a0, a1⟩ ⟨b0, b1⟩
    simp only [kron2, Matrix.of_apply, Matrix.map_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : a0 = b0 <;> by_cases h2 : a1 = b1 <;> simp [h1, h2]
  constructor
  · rintro ⟨hinv, hpsd⟩
    have hslice : ∀ (j : Fin n) (x y : Fin n → Q2 d),
        ∃ c0 c1 : ℂ,
          Matrix.of (fun p q : Q2 d => Z (Function.update x j p) (Function.update y j q)) =
            c0 • (projBell_pair hd).P0 + c1 • (projBell_pair hd).P1 := by
      intro j x y
      exact (local_UUbar_commutant hd _).mp (fun U hU =>
        single_party_slice_of_nparty (fun V => kron2 V (V.map star)) hkron1 Z hinv j x y U hU)
    obtain ⟨cC, hcC⟩ := nparty_commutant_span (by omega) (projBell_pair hd)
      (by change (projBell d).trace ≠ 0; rw [projBell_trace_eq_one (by omega)]; norm_num)
      (projBellCompl_trace_ne_zero hd) Z hslice
    have hnn := (pairTensorProj_posSemidef_iff (projBell_pair hd) cC).mp (hcC ▸ hpsd)
    refine ⟨fun S => (cC S).re, fun S => (hnn S).2, ?_⟩
    rw [hcC]
    apply Finset.sum_congr rfl; intro S _
    have hreal : cC S = ((cC S).re : ℂ) := Complex.ext rfl (hnn S).1
    rw [hreal]; rfl
  · rintro ⟨c, hc, rfl⟩
    constructor
    · intro U hU
      rw [Matrix.mul_sum, Matrix.sum_mul]
      apply Finset.sum_congr rfl; intro S _
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      ext x y
      simp only [Matrix.mul_apply, bellProj, tensorQ2, Matrix.of_apply]
      have hL : ∑ z : Fin n → Q2 d,
          (∏ j : Fin n, kron2 (U j) ((U j).map star) (x j) (z j)) *
          (∏ j : Fin n, (if j ∈ S then projBellCompl d else projBell d) (z j) (y j)) =
          ∏ j : Fin n, (kron2 (U j) ((U j).map star) * (if j ∈ S then projBellCompl d else projBell d)) (x j) (y j) := by
        symm; simp_rw [Matrix.mul_apply]; rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl; intro z _; rw [Finset.prod_mul_distrib]
      have hR : ∑ z : Fin n → Q2 d,
          (∏ j : Fin n, (if j ∈ S then projBellCompl d else projBell d) (x j) (z j)) *
          (∏ j : Fin n, kron2 (U j) ((U j).map star) (z j) (y j)) =
          ∏ j : Fin n, ((if j ∈ S then projBellCompl d else projBell d) * kron2 (U j) ((U j).map star)) (x j) (y j) := by
        symm; simp_rw [Matrix.mul_apply]; rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl; intro z _; rw [Finset.prod_mul_distrib]
      rw [hL, hR]
      apply Finset.prod_congr rfl; intro j _
      have hcomm : kron2 (U j) ((U j).map star) * (if j ∈ S then projBellCompl d else projBell d) =
          (if j ∈ S then projBellCompl d else projBell d) * kron2 (U j) ((U j).map star) := by
        split_ifs
        · exact (local_UUbar_commutant hd _).mpr ⟨0, 1, by simp⟩ (U j) (hU j)
        · exact (local_UUbar_commutant hd _).mpr ⟨1, 0, by simp⟩ (U j) (hU j)
      rw [hcomm]
    · exact (pairTensorProj_posSemidef_iff (projBell_pair hd) (fun S => (c S : ℂ))).mpr
        (fun S => ⟨Complex.ofReal_im _, by simpa using hc S⟩)

/-! ### Part 3: Pure-State Two-Copy Index Contractions (`ρ ⊗ ρ` and `ρ ⊗ ρ^*`) -/

/-- Two-copy pure state `ρ ⊗ ρ` on `Fin n → Q2 d` for `ρ = |ψ⟩⟨ψ|`. -/
def rhoTensorRho {n d : ℕ} (ψ : (Fin n → Fin d) → ℂ) :
    Matrix (Fin n → Q2 d) (Fin n → Q2 d) ℂ :=
  Matrix.of fun a b =>
    ψ (fun j => (a j).1) * star (ψ (fun j => (b j).1)) *
    (ψ (fun j => (a j).2) * star (ψ (fun j => (b j).2)))

/-- Two-copy conjugate pure state `ρ ⊗ ρ^*` on `Fin n → Q2 d` for `ρ = |ψ⟩⟨ψ|`. -/
def rhoTensorRhoStar {n d : ℕ} (ψ : (Fin n → Fin d) → ℂ) :
    Matrix (Fin n → Q2 d) (Fin n → Q2 d) ℂ :=
  Matrix.of fun a b =>
    ψ (fun j => (a j).1) * star (ψ (fun j => (b j).1)) *
    (star (ψ (fun j => (a j).2)) * ψ (fun j => (b j).2))

/-- Canonical equivalence `(Fin n → Q2 d) ≃ (Fin n → Fin d) × (Fin n → Fin d)`. -/
def q2FunEquiv (n d : ℕ) : (Fin n → Q2 d) ≃ (Fin n → Fin d) × (Fin n → Fin d) where
  toFun x := (fun j => (x j).1, fun j => (x j).2)
  invFun p j := (p.1 j, p.2 j)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact index contraction for `Tr((Π_-^{⊗ T} ⊗ Π_+^{⊗ Tᶜ}) (ρ ⊗ ρ))` (Eq. (5)). -/
theorem trace_rainsProj_rho_rho {n d : ℕ} (ψ : (Fin n → Fin d) → ℂ) (T : Finset (Fin n)) :
    (rainsProj T * rhoTensorRho ψ).trace =
      (2 : ℂ)⁻¹ ^ n * ∑ S : Finset (Fin n), (-1 : ℂ) ^ (S ∩ T).card * twoCopySwapTrace ψ S := by
  have hexp : rainsProj T =
      (2 : ℂ)⁻¹ ^ n • ∑ S : Finset (Fin n), (-1 : ℂ) ^ (S ∩ T).card •
        tensorQ2 (fun j => if j ∈ S then swapOp d else 1) := by
    ext x y
    simp only [rainsProj, tensorQ2, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have hfac : ∏ j : Fin n, (if j ∈ T then projAnti d else projSym d) (x j) (y j) =
        (2 : ℂ)⁻¹ ^ n * ∏ j : Fin n,
          (((if j ∈ T then (-1 : ℂ) else 1) * swapOp d (x j) (y j)) +
           (1 : Matrix (Q2 d) (Q2 d) ℂ) (x j) (y j)) := by
      have hterm : ∀ j : Fin n,
          (if j ∈ T then projAnti d else projSym d) (x j) (y j) =
          (2 : ℂ)⁻¹ * (((if j ∈ T then (-1 : ℂ) else 1) * swapOp d (x j) (y j)) +
            (1 : Matrix (Q2 d) (Q2 d) ℂ) (x j) (y j)) := by
        intro j; split_ifs <;> simp [projAnti, projSym, sub_eq_add_neg, add_comm]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hfac]
    congr 1
    rw [Fintype.prod_add]
    apply Finset.sum_congr rfl; intro S _
    rw [Finset.prod_mul_distrib]
    have hsign : ∏ j ∈ S, (if j ∈ T then (-1 : ℂ) else 1) = (-1 : ℂ) ^ (S ∩ T).card := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun j => j ∈ T)]
      have hf1 : S.filter (fun j => j ∈ T) = S ∩ T := by ext j; simp
      rw [hf1]
      have hp1 : ∏ j ∈ S ∩ T, (if j ∈ T then (-1 : ℂ) else 1) = (-1 : ℂ) ^ (S ∩ T).card := by
        calc ∏ j ∈ S ∩ T, (if j ∈ T then (-1 : ℂ) else 1)
            = ∏ _j ∈ S ∩ T, (-1 : ℂ) := Finset.prod_congr rfl (fun j hj => by simp [(Finset.mem_inter.mp hj).2])
          _ = (-1 : ℂ) ^ (S ∩ T).card := Finset.prod_const _
      have hp2 : ∏ j ∈ S.filter (fun j => j ∉ T), (if j ∈ T then (-1 : ℂ) else 1) = 1 := by
        apply Finset.prod_eq_one; intro j hj; simp [(Finset.mem_filter.mp hj).2]
      rw [hp1, hp2, mul_one]
    have hprod_all : ∏ j : Fin n, (if j ∈ S then swapOp d else 1) (x j) (y j) =
        (∏ j ∈ S, swapOp d (x j) (y j)) * (∏ j ∈ Sᶜ, (1 : Matrix (Q2 d) (Q2 d) ℂ) (x j) (y j)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j ∈ S)]
      have h1 : Finset.univ.filter (fun j => j ∈ S) = S := by ext j; simp
      have h2 : Finset.univ.filter (fun j => j ∉ S) = Sᶜ := by ext j; simp
      rw [h1, h2]
      congr 1
      · apply Finset.prod_congr rfl; intro j hj; simp [hj]
      · apply Finset.prod_congr rfl; intro j hj; rw [Finset.mem_compl] at hj; simp [hj]
    rw [hsign, hprod_all]; ring
  rw [hexp, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl; intro S _
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorQ2, rhoTensorRho, Matrix.of_apply]
  rw [← Equiv.sum_comp (q2FunEquiv n d).symm, Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp (q2FunEquiv n d).symm, Fintype.sum_prod_type]
  unfold twoCopySwapTrace
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  rw [Finset.sum_eq_single (splice S y x)]
  · rw [Finset.sum_eq_single (splice S x y)]
    · have hprod1 : ∏ j : Fin n, (if j ∈ S then swapOp d else 1) (x j, y j) (splice S y x j, splice S x y j) = 1 := by
        apply Finset.prod_eq_one; intro j _
        unfold splice; by_cases hj : j ∈ S <;> simp [hj, swapOp, Matrix.one_apply]
      simp only [q2FunEquiv, Equiv.coe_fn_symm_mk]
      rw [hprod1]; ring
    · intro v _ hv
      have hne : ∃ j : Fin n, v j ≠ splice S x y j := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      rcases hne with ⟨j, hj⟩
      have h0 : (if j ∈ S then swapOp d else 1) (x j, y j) (splice S y x j, v j) = 0 := by
        unfold splice at hj ⊢
        by_cases hS : j ∈ S
        · simp [hS, swapOp, Ne.symm (by simpa [hS] using hj)]
        · simp [hS, Matrix.one_apply, Prod.mk.injEq, Ne.symm (by simpa [hS] using hj)]
      simp only [q2FunEquiv, Equiv.coe_fn_symm_mk]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu
    apply Finset.sum_eq_zero; intro v _
    have hne : ∃ j : Fin n, u j ≠ splice S y x j := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    rcases hne with ⟨j, hj⟩
    have h0 : (if j ∈ S then swapOp d else 1) (x j, y j) (u j, v j) = 0 := by
      unfold splice at hj
      by_cases hS : j ∈ S
      · simp [hS, swapOp, Ne.symm (by simpa [hS] using hj)]
      · simp [hS, Matrix.one_apply, Prod.mk.injEq, Ne.symm (by simpa [hS] using hj)]
    simp only [q2FunEquiv, Equiv.coe_fn_symm_mk]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact index contraction for `Tr((Q_0^{⊗ K} ⊗ I^{⊗ Kᶜ}) (ρ ⊗ ρ^*)) = d^{-|K|} Tr(ρ_K^2)`. -/
theorem trace_bellProjK_rho_rhostar {n d : ℕ} (ψ : (Fin n → Fin d) → ℂ) (K : Finset (Fin n)) :
    (bellProjK K * rhoTensorRhoStar ψ).trace =
      ((d : ℂ) ^ K.card)⁻¹ * twoCopySwapTrace ψ K := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, bellProjK, tensorQ2, rhoTensorRhoStar,
    Matrix.of_apply]
  rw [← Equiv.sum_comp (q2FunEquiv n d).symm, Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp (q2FunEquiv n d).symm, Fintype.sum_prod_type]
  -- Reorder sums: outer over `x = a.1` and `y = b.2`, inner over `a2 = a.2` and `b1 = b.1`!
  conv_lhs =>
    arg 2; ext x
    rw [Finset.sum_comm]
    arg 2; ext b1; rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext x; rw [Finset.sum_comm]
  unfold twoCopySwapTrace
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y _
  rw [Finset.sum_eq_single (splice K y x)]
  · rw [Finset.sum_eq_single (splice K x y)]
    · have hprod : ∏ j : Fin n, (if j ∈ K then projBell d else 1) (x j, splice K x y j) (splice K y x j, y j) =
          ((d : ℂ) ^ K.card)⁻¹ := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j ∈ K)]
        have h1 : Finset.univ.filter (fun j => j ∈ K) = K := by ext j; simp
        have h2 : Finset.univ.filter (fun j => j ∉ K) = Kᶜ := by ext j; simp
        rw [h1, h2]
        have hp1 : ∏ j ∈ K, (if j ∈ K then projBell d else 1) (x j, splice K x y j) (splice K y x j, y j) =
            ((d : ℂ) ^ K.card)⁻¹ := by
          calc ∏ j ∈ K, (if j ∈ K then projBell d else 1) (x j, splice K x y j) (splice K y x j, y j)
              = ∏ _j ∈ K, (d : ℂ)⁻¹ := Finset.prod_congr rfl (fun j hj => by simp [hj, projBell, splice])
            _ = ((d : ℂ)⁻¹) ^ K.card := Finset.prod_const _
            _ = ((d : ℂ) ^ K.card)⁻¹ := by rw [inv_pow]
        have hp2 : ∏ j ∈ Kᶜ, (if j ∈ K then projBell d else 1) (x j, splice K x y j) (splice K y x j, y j) = 1 := by
          apply Finset.prod_eq_one; intro j hj; rw [Finset.mem_compl] at hj
          simp [hj, Matrix.one_apply, splice]
        rw [hp1, hp2, mul_one]
      simp only [q2FunEquiv, Equiv.coe_fn_symm_mk]
      rw [hprod]; ring
    · intro a2 _ ha2
      have hne : ∃ j : Fin n, a2 j ≠ splice K x y j := by
        by_contra hall; push Not at hall; exact ha2 (funext hall)
      rcases hne with ⟨j, hj⟩
      have h0 : (if j ∈ K then projBell d else 1) (x j, a2 j) (splice K y x j, y j) = 0 := by
        unfold splice at hj ⊢
        by_cases hK : j ∈ K
        · simp [hK, projBell, Ne.symm (by simpa [hK] using hj)]
        · simp [hK, Matrix.one_apply, Prod.mk.injEq, by simpa [hK] using hj]
      simp only [q2FunEquiv, Equiv.coe_fn_symm_mk]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b1 _ hb1
    apply Finset.sum_eq_zero; intro a2 _
    have hne : ∃ j : Fin n, b1 j ≠ splice K y x j := by
      by_contra hall; push Not at hall; exact hb1 (funext hall)
    rcases hne with ⟨j, hj⟩
    have h0 : (if j ∈ K then projBell d else 1) (x j, a2 j) (b1 j, y j) = 0 := by
      unfold splice at hj
      by_cases hK : j ∈ K
      · simp [hK, projBell, by simpa [hK] using hj]
      · simp [hK, Matrix.one_apply, Prod.mk.injEq, Ne.symm (by simpa [hK] using hj)]
    simp only [q2FunEquiv, Equiv.coe_fn_symm_mk]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Eq. (14)**: Exact index contraction for `Tr((Q_0^{⊗ Sᶜ} ⊗ Q_1^{⊗ S}) (ρ ⊗ ρ^*))`
for any pure state `ψ` and any subset `S ⊆ Fin n`. -/
theorem trace_bellProj_rho_rhostar {n d : ℕ} (hd : 1 ≤ d) (ψ : (Fin n → Fin d) → ℂ)
    (S : Finset (Fin n)) :
    (bellProj S * rhoTensorRhoStar ψ).trace =
      (d : ℂ)⁻¹ ^ n * ∑ J ∈ S.powerset,
        (-1 : ℂ) ^ (S.card - J.card) * (d : ℂ) ^ J.card * twoCopySwapTrace ψ Jᶜ := by
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hexp : bellProj (d := d) S =
      ∑ J ∈ S.powerset, (-1 : ℂ) ^ (S.card - J.card) • bellProjK (d := d) Jᶜ := by
    ext x y
    simp only [bellProj, bellProjK, tensorQ2, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j ∈ S)]
    have h1 : Finset.univ.filter (fun j => j ∈ S) = S := by ext j; simp
    have h2 : Finset.univ.filter (fun j => j ∉ S) = Sᶜ := by ext j; simp
    rw [h1, h2]
    have hSc : ∏ j ∈ Sᶜ, (if j ∈ S then projBellCompl d else projBell d) (x j) (y j) =
        ∏ j ∈ Sᶜ, projBell d (x j) (y j) := by
      apply Finset.prod_congr rfl; intro j hj; rw [Finset.mem_compl] at hj; simp [hj]
    have hS : ∏ j ∈ S, (if j ∈ S then projBellCompl d else projBell d) (x j) (y j) =
        ∏ j ∈ S, ((1 : Matrix (Q2 d) (Q2 d) ℂ) (x j) (y j) + (-projBell d (x j) (y j))) := by
      apply Finset.prod_congr rfl; intro j hj; simp [hj, projBellCompl, sub_eq_add_neg]
    rw [hSc, hS, Finset.prod_add, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro J hJ
    rw [Finset.mem_powerset] at hJ
    have hneg : ∏ j ∈ S \ J, (-projBell d (x j) (y j)) =
        (-1 : ℂ) ^ (S.card - J.card) * ∏ j ∈ S \ J, projBell d (x j) (y j) := by
      have : ∀ j ∈ S \ J, -projBell d (x j) (y j) = (-1 : ℂ) * projBell d (x j) (y j) := fun _ _ => by ring
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_sdiff_of_subset hJ]
    have hJc : Jᶜ = (S \ J) ∪ Sᶜ := by
      ext j; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
      by_cases hj : j ∈ S <;> simp [hj]; exact fun h => hj (hJ h)
    have hdisj : Disjoint (S \ J) Sᶜ := by
      rw [Finset.disjoint_left]; intro j h1 h2
      rw [Finset.mem_sdiff] at h1; rw [Finset.mem_compl] at h2; exact h2 h1.1
    have hprod_Jc : ∏ j : Fin n, (if j ∈ Jᶜ then projBell d else 1) (x j) (y j) =
        (∏ j ∈ Jᶜ, projBell d (x j) (y j)) * (∏ j ∈ J, (1 : Matrix (Q2 d) (Q2 d) ℂ) (x j) (y j)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j ∈ Jᶜ)]
      have hf1 : Finset.univ.filter (fun j => j ∈ Jᶜ) = Jᶜ := by ext j; simp
      have hf2 : Finset.univ.filter (fun j => j ∉ Jᶜ) = J := by ext j; simp
      rw [hf1, hf2]
      congr 1
      · apply Finset.prod_congr rfl; intro j hj; simp [hj]
      · apply Finset.prod_congr rfl; intro j hj; simp [hj]
    rw [hneg, hprod_Jc, hJc, Finset.prod_union hdisj]
    ring
  rw [hexp, Matrix.sum_mul, Matrix.trace_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro J hJ
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_bellProjK_rho_rhostar]
  have hJc_card : Jᶜ.card = n - J.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hJle : J.card ≤ n := by simpa using Finset.card_le_univ J
  rw [hJc_card]
  have hpow : (d : ℂ)⁻¹ ^ n * (d : ℂ) ^ J.card = ((d : ℂ) ^ (n - J.card))⁻¹ := by
    have h1 : (d : ℂ) ^ n = (d : ℂ) ^ (n - J.card) * (d : ℂ) ^ J.card := by
      rw [← pow_add, Nat.sub_add_cancel hJle]
    have hne1 : (d : ℂ) ^ (n - J.card) ≠ 0 := pow_ne_zero _ hd_ne
    have hne2 : (d : ℂ) ^ J.card ≠ 0 := pow_ne_zero _ hd_ne
    rw [inv_pow, h1]; field_simp [hne1, hne2]
  calc (-1 : ℂ) ^ (S.card - J.card) * (((d : ℂ) ^ (n - J.card))⁻¹ * twoCopySwapTrace ψ Jᶜ)
      = (-1 : ℂ) ^ (S.card - J.card) * ((d : ℂ)⁻¹ ^ n * (d : ℂ) ^ J.card * twoCopySwapTrace ψ Jᶜ) := by
        rw [hpow]
    _ = (d : ℂ)⁻¹ ^ n * ((-1 : ℂ) ^ (S.card - J.card) * (d : ℂ) ^ J.card * twoCopySwapTrace ψ Jᶜ) := by ring

/-- When `ψ` is `AME(n, d)`, `Tr((Π_-^{⊗ T} ⊗ Π_+^{⊗ Tᶜ})(ρ ⊗ ρ)) = 2^{-n} S_T(n, d)`. -/
theorem trace_rainsProj_isAME {n d : ℕ} (hd : 1 ≤ d) {ψ : (Fin n → Fin d) → ℂ}
    (hAME : IsAME n d ψ) (T : Finset (Fin n)) :
    (rainsProj T * rhoTensorRho ψ).trace =
      (((2 : ℝ)⁻¹ ^ n * rainsShadow n d T : ℝ) : ℂ) := by
  rw [trace_rainsProj_rho_rho]
  unfold rainsShadow
  push_cast
  congr 1
  apply Finset.sum_congr rfl; intro S _
  rw [isAME_twoCopySwapTrace hd hAME S]

/-- When `ψ` is `AME(n, d)`, `Tr((Q_0^{⊗ Sᶜ} ⊗ Q_1^{⊗ S})(ρ ⊗ ρ^*)) = twoCopyRhoRhoStarExp n d S`. -/
theorem trace_bellProj_isAME {n d : ℕ} (hd : 1 ≤ d) {ψ : (Fin n → Fin d) → ℂ}
    (hAME : IsAME n d ψ) (S : Finset (Fin n)) :
    (bellProj S * rhoTensorRhoStar ψ).trace = (twoCopyRhoRhoStarExp n d S : ℂ) := by
  rw [trace_bellProj_rho_rhostar hd]
  unfold twoCopyRhoRhoStarExp
  push_cast
  congr 1
  apply Finset.sum_congr rfl; intro J _
  rw [isAME_twoCopySwapTrace hd hAME Jᶜ]
  have hJc : Jᶜ.card = n - J.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hJle : J.card ≤ n := by simpa using Finset.card_le_univ J
  rw [hJc, Nat.sub_sub_self hJle]

/-! ### Part 4: Full Operator-Level Corollary 1 (`cor:2copy-barrier`) -/

/-- Exact AME(n, d) functional on `U(d)^{⊗ n}`-invariant operators `Y`. -/
def ameTwoCopyFunctionalUU {n d : ℕ} (Y : Matrix (Fin n → Q2 d) (Fin n → Q2 d) ℂ) : ℝ :=
  ∑ T : Finset (Fin n),
    (((rainsProj (d := d) T * Y).trace / (rainsProj (d := d) T).trace).re) * (2 : ℝ)⁻¹ ^ n * rainsShadow n d T

/-- Exact AME(n, d) functional on `(U(d) ⊗ Ū(d))^{⊗ n}`-invariant operators `Z`. -/
def ameTwoCopyFunctionalUUbar {n d : ℕ} (Z : Matrix (Fin n → Q2 d) (Fin n → Q2 d) ℂ) : ℝ :=
  ∑ S : Finset (Fin n),
    (((bellProj (d := d) S * Z).trace / (bellProj (d := d) S).trace).re) * twoCopyRhoRhoStarExp n d S

private lemma pairTensorProj_trace_ne_zero {n d : ℕ} (P : LocalProjPair d)
    (htr0 : P.P0.trace ≠ 0) (htr1 : P.P1.trace ≠ 0) (S : Finset (Fin n)) :
    (pairTensorProj P S).trace ≠ 0 := by
  have htr : (pairTensorProj P S).trace = ∏ j : Fin n, (if j ∈ S then P.P1 else P.P0).trace := by
    symm; simp only [Matrix.trace, Matrix.diag, pairTensorProj, tensorQ2, Matrix.of_apply]
    rw [Fintype.prod_sum]
  rw [htr]
  apply Finset.prod_ne_zero_iff.mpr; intro j _
  split_ifs <;> assumption

private lemma pairTensorProj_coeff_extract {n d : ℕ} (P : LocalProjPair d)
    (htr0 : P.P0.trace ≠ 0) (htr1 : P.P1.trace ≠ 0)
    (c : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    ((pairTensorProj P S * ∑ T : Finset (Fin n), (c T : ℂ) • pairTensorProj P T).trace /
      (pairTensorProj P S).trace).re = c S := by
  rw [Matrix.mul_sum, Matrix.trace_sum]
  have hsum : ∑ T : Finset (Fin n), (pairTensorProj P S * (c T : ℂ) • pairTensorProj P T).trace =
      (c S : ℂ) * (pairTensorProj P S).trace := by
    rw [Finset.sum_eq_single S]
    · rw [Matrix.mul_smul, pairTensorProj_mul, if_pos rfl, Matrix.trace_smul, smul_eq_mul]
    · intro T _ hTS
      rw [Matrix.mul_smul, pairTensorProj_mul, if_neg (Ne.symm hTS), smul_zero, Matrix.trace_zero]
    · intro h; exact absurd (Finset.mem_univ S) h
  rw [hsum, mul_div_cancel_right₀ _ (pairTensorProj_trace_ne_zero P htr0 htr1 S), Complex.ofReal_re]

/-- **Corollary 1 (`cor:2copy-barrier`, full operator-level statement)**:
For all integers `n ≥ 2` and `d ≥ 6`:
1. For any genuine `AME(n, d)` pure state `ψ`, the operator-level traces `Tr(Y (ρ ⊗ ρ))` and
   `Tr(Z (ρ ⊗ ρ^*))` of any `U(d)^{⊗ n}`-invariant `Y` (resp. `(U(d) ⊗ Ū(d))^{⊗ n}`-invariant `Z`)
   agree identically with `ameTwoCopyFunctionalUU Y` and `ameTwoCopyFunctionalUUbar Z`.
2. The entire operator-level two-copy LU-invariant PSD positivity system on `(ℂ^d)^{⊗ 2n}` holds
   for the `AME(n, d)` marginals if and only if `(n, d)` satisfies Scott's bound. -/
theorem corollary1_operator_two_copy_barrier (n d : ℕ) (hn : 2 ≤ n) (hd : 6 ≤ d) :
    (∀ (ψ : (Fin n → Fin d) → ℂ), IsAME n d ψ →
      (∀ Y : Matrix (Fin n → Q2 d) (Fin n → Q2 d) ℂ, IsNPartyUUInv Y → Y.PosSemidef →
        (Y * rhoTensorRho ψ).trace = (ameTwoCopyFunctionalUU Y : ℂ)) ∧
      (∀ Z : Matrix (Fin n → Q2 d) (Fin n → Q2 d) ℂ, IsNPartyUUbarInv Z → Z.PosSemidef →
        (Z * rhoTensorRhoStar ψ).trace = (ameTwoCopyFunctionalUUbar Z : ℂ))) ∧
    (((∀ Y : Matrix (Fin n → Q2 d) (Fin n → Q2 d) ℂ,
          IsNPartyUUInv Y → Y.PosSemidef → 0 ≤ ameTwoCopyFunctionalUU Y) ∧
      (∀ Z : Matrix (Fin n → Q2 d) (Fin n → Q2 d) ℂ,
          IsNPartyUUbarInv Z → Z.PosSemidef → 0 ≤ ameTwoCopyFunctionalUUbar Z)) ↔
      if Even n then n ≤ 2 * (d ^ 2 - 1) else n ≤ 2 * d * (d + 1) - 1) := by
  have hd2 : 2 ≤ d := by omega
  have hfunc_UU : ∀ c : Finset (Fin n) → ℝ,
      ameTwoCopyFunctionalUU (d := d) (∑ T : Finset (Fin n), (c T : ℂ) • rainsProj (d := d) T) =
      ∑ T : Finset (Fin n), c T * (2 : ℝ)⁻¹ ^ n * rainsShadow n d T := by
    intro c; unfold ameTwoCopyFunctionalUU
    apply Finset.sum_congr rfl; intro T _
    have h := pairTensorProj_coeff_extract (projSym_pair hd2)
      (projSym_trace_ne_zero hd2) (projAnti_trace_ne_zero hd2) c T
    change (((rainsProj (d := d) T * ∑ U, (c U : ℂ) • rainsProj (d := d) U).trace / (rainsProj (d := d) T).trace).re) = c T at h
    rw [h]
  have hfunc_UUbar : ∀ c : Finset (Fin n) → ℝ,
      ameTwoCopyFunctionalUUbar (d := d) (∑ S : Finset (Fin n), (c S : ℂ) • bellProj (d := d) S) =
      ∑ S : Finset (Fin n), c S * twoCopyRhoRhoStarExp n d S := by
    intro c; unfold ameTwoCopyFunctionalUUbar
    apply Finset.sum_congr rfl; intro S _
    have h := pairTensorProj_coeff_extract (projBell_pair hd2)
      (by change (projBell d).trace ≠ 0; rw [projBell_trace_eq_one (by omega)]; norm_num)
      (projBellCompl_trace_ne_zero hd2) c S
    change (((bellProj (d := d) S * ∑ U, (c U : ℂ) • bellProj (d := d) U).trace / (bellProj (d := d) S).trace).re) = c S at h
    rw [h]
  constructor
  · intro ψ hAME
    constructor
    · intro Y hinv hpsd
      obtain ⟨c, _, rfl⟩ := (nparty_UU_psd_cone hd2 Y).mp ⟨hinv, hpsd⟩
      rw [hfunc_UU, Matrix.sum_mul, Matrix.trace_sum]
      push_cast
      apply Finset.sum_congr rfl; intro T _
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_rainsProj_isAME (by omega) hAME T]
      push_cast; ring
    · intro Z hinv hpsd
      obtain ⟨c, _, rfl⟩ := (nparty_UUbar_psd_cone hd2 Z).mp ⟨hinv, hpsd⟩
      rw [hfunc_UUbar, Matrix.sum_mul, Matrix.trace_sum]
      push_cast
      apply Finset.sum_congr rfl; intro S _
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_bellProj_isAME (by omega) hAME S]
  · rw [← two_copy_barrier_ge_six n d hn hd]
    constructor
    · rintro ⟨hY, hZ⟩
      constructor
      · intro c hc
        rw [← hfunc_UU c]
        have h := (nparty_UU_psd_cone hd2 (∑ T, (c T : ℂ) • rainsProj T)).mpr ⟨c, hc, rfl⟩
        exact hY _ h.1 h.2
      · intro c hc
        rw [← hfunc_UUbar c]
        have h := (nparty_UUbar_psd_cone hd2 (∑ S, (c S : ℂ) • bellProj S)).mpr ⟨c, hc, rfl⟩
        exact hZ _ h.1 h.2
    · rintro ⟨h1, h2⟩
      constructor
      · intro Y hinv hpsd
        obtain ⟨c, hc, rfl⟩ := (nparty_UU_psd_cone hd2 Y).mp ⟨hinv, hpsd⟩
        rw [hfunc_UU c]; exact h1 c hc
      · intro Z hinv hpsd
        obtain ⟨c, hc, rfl⟩ := (nparty_UUbar_psd_cone hd2 Z).mp ⟨hinv, hpsd⟩
        rw [hfunc_UUbar c]; exact h2 c hc

end

end InfoTheory.PaperProofs.AmeStatesInvariantBarriers