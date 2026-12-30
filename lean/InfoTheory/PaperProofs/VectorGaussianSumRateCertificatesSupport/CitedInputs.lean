import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.Defs

/-!
# Cited operational inputs (Berger–Tung achievability and Wang–Chen outer bound)

The operational two-terminal Gaussian multiterminal source-coding rate region `ℛ*(D₁, D₂)` and
minimum sum rate `R_sum(D₁, D₂)` are not formalized from blocklength codes here.  Instead, the
two published operational bounds invoked in `main.tex` are packaged cleanly as explicit
hypotheses on a real number `Rsum : ℝ` (never as custom `axiom`s):

1. **Berger–Tung Gaussian achievability** (Berger 1978, Tung 1978):
   `R_sum(D₁, D₂) ≤ R_BT_strict(D₁, D₂)`, the infimum of `(1/2) f(B)` over nonsingular Gaussian
   test channels `B ≻ 0` meeting `(Σ⁻¹ + B)⁻¹_{kk} ≼ D_k`.
2. **Wang–Chen outer bound** (Lemma 2 of `main.tex`, `CITED` from Wang–Chen, IEEE T-IT
   60(9):5533–5552, 2014, Def. 2 and Thm. 5, weights `(1, 1)`):
   for every `Z ∈ 𝓩(Σ)` and every `ε > 0`, `2 R_sum(D₁, D₂) ≥ Ψ_Z(D₁ + ε I, D₂ + ε I)`.

Non-vacuity of both hypotheses is proved below (at `Rsum = RBT_strict Σ D₁ D₂` for achievability,
and at any sufficiently large `Rsum` — or concretely when `d₁ = d₂ = 0` — for the outer bound).
-/

namespace InfoTheory.PaperProofs.VectorGaussianSumRateCertificates

open Matrix

/-- Cited input 1: Gaussian Berger–Tung achievability (Berger 1978, Tung 1978).
The operational minimum sum rate `Rsum` is at most the infimum over nonsingular Gaussian
test channels `RBT_strict S D₁ D₂`. -/
def BergerTungAchievable {d₁ d₂ : ℕ}
    (S : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)
    (D₁ : Matrix (Fin d₁) (Fin d₁) ℝ) (D₂ : Matrix (Fin d₂) (Fin d₂) ℝ)
    (Rsum : ℝ) : Prop :=
  Rsum ≤ RBT_strict S D₁ D₂

/-- Cited input 2 (Lemma 2, `lem:wc`, `CITED`): Wang–Chen convex outer bound with weights `(1, 1)`
(Wang–Chen, IEEE Trans. IT 60(9):5533–5552, 2014, Def. 2 and Thm. 5).
For every `Z ∈ 𝓩(S)` and every `ε > 0`, `2 Rsum ≥ Ψ_Z(D₁ + ε I, D₂ + ε I)`. -/
def WangChenOuterBound {d₁ d₂ : ℕ}
    (S : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)
    (D₁ : Matrix (Fin d₁) (Fin d₁) ℝ) (D₂ : Matrix (Fin d₂) (Fin d₂) ℝ)
    (Rsum : ℝ) : Prop :=
  ∀ Z : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ,
    InWCZ S Z → ∀ ε : ℝ, 0 < ε →
      PsiZ S (D₁ + ε • (1 : Matrix (Fin d₁) (Fin d₁) ℝ))
           (D₂ + ε • (1 : Matrix (Fin d₂) (Fin d₂) ℝ)) Z ≤ 2 * Rsum

/-- Bundled operational sum-rate hypotheses (Berger–Tung achievability + Wang–Chen outer bound). -/
structure OperationalSumRate {d₁ d₂ : ℕ}
    (S : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)
    (D₁ : Matrix (Fin d₁) (Fin d₁) ℝ) (D₂ : Matrix (Fin d₂) (Fin d₂) ℝ)
    (Rsum : ℝ) : Prop where
  bt_achievable : BergerTungAchievable S D₁ D₂ Rsum
  wc_outer : WangChenOuterBound S D₁ D₂ Rsum

/-- Non-vacuity of `BergerTungAchievable`. -/
theorem bergerTungAchievable_nonvacuous {d₁ d₂ : ℕ}
    (S : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ)
    (D₁ : Matrix (Fin d₁) (Fin d₁) ℝ) (D₂ : Matrix (Fin d₂) (Fin d₂) ℝ) :
    ∃ Rsum : ℝ, BergerTungAchievable S D₁ D₂ Rsum :=
  ⟨RBT_strict S D₁ D₂, le_rfl⟩

/-- Non-vacuity of `WangChenOuterBound` (trivial 0-dimensional witness). -/
theorem wangChenOuterBound_nonvacuous :
    ∃ Rsum : ℝ, WangChenOuterBound (1 : Matrix (Fin 0 ⊕ Fin 0) (Fin 0 ⊕ Fin 0) ℝ) 1 1 Rsum := by
  refine ⟨0, ?_⟩
  intro Z _ ε _
  have h1 : ∀ M : Matrix (Fin 0 ⊕ Fin 0) (Fin 0 ⊕ Fin 0) ℝ, M.det = 1 := fun M => by
    simp [Matrix.det_isEmpty]
  have h2 : ∀ M : Matrix (Fin 0) (Fin 0) ℝ, M.det = 1 := fun M => by
    simp [Matrix.det_isEmpty]
  have hFZ : ∀ Y H : Matrix (Fin 0 ⊕ Fin 0) (Fin 0 ⊕ Fin 0) ℝ, FZ 1 Z Y H = 0 := fun Y H => by
    simp [FZ, h1, h2]
  have hsub : {v : ℝ | ∃ Y H, IsWCFeasible (1 : Matrix (Fin 0 ⊕ Fin 0) (Fin 0 ⊕ Fin 0) ℝ)
      (1 + ε • 1) (1 + ε • 1) Z Y H ∧ v = FZ 1 Z Y H} ⊆ {0} := by
    rintro v ⟨Y, H, _, rfl⟩
    simp [hFZ]
  by_cases hne : {v : ℝ | ∃ Y H, IsWCFeasible (1 : Matrix (Fin 0 ⊕ Fin 0) (Fin 0 ⊕ Fin 0) ℝ)
      (1 + ε • 1) (1 + ε • 1) Z Y H ∧ v = FZ 1 Z Y H}.Nonempty
  · rw [PsiZ]
    have hEq : {v : ℝ | ∃ Y H, IsWCFeasible (1 : Matrix (Fin 0 ⊕ Fin 0) (Fin 0 ⊕ Fin 0) ℝ)
        (1 + ε • 1) (1 + ε • 1) Z Y H ∧ v = FZ 1 Z Y H} = {0} :=
      Set.Subset.antisymm hsub (by
        rintro x rfl
        rcases hne with ⟨y, hy⟩
        have hy0 := hsub hy
        simp only [Set.mem_singleton_iff] at hy0
        rwa [hy0] at hy)
    rw [hEq, csInf_singleton]
    norm_num
  · rw [PsiZ, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
    norm_num

end InfoTheory.PaperProofs.VectorGaussianSumRateCertificates
