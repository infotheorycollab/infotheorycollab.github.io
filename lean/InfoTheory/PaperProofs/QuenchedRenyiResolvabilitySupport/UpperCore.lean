import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.Basic
import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.Bregman

/-!
# Rosenthal-type moment bound by telescoping (upper bound core)

For i.i.d. nonnegative `u(X_i)` with mean `μ ≤ 1` and `T = M⁻¹ ∑ u(X_i)`, we bound
`E[f(T)]` where `f(t) = t^α - 1 - α (t-1)`.
-/

open scoped BigOperators
open Finset Real

namespace InfoTheory.PaperProofs.QuenchedRenyiResolvability

variable {X : Type*} [Fintype X]

theorem iidExp_sum_comm (P : X → ℝ) (k : ℕ) {ι : Type*} (s : Finset ι)
    (g : ι → (Fin k → X) → ℝ) :
    iidExp P k (fun c => ∑ j ∈ s, g j c) = ∑ j ∈ s, iidExp P k (g j) := by
  unfold iidExp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Partially revealed empirical mean. -/
noncomputable def partialMean (u : X → ℝ) (μ : ℝ) (M k : ℕ) (c : Fin k → X) : ℝ :=
  (∑ i, u (c i) + ((M : ℝ) - k) * μ) / M

theorem partialMean_nonneg (u : X → ℝ) (hu : ∀ x, 0 ≤ u x) {μ : ℝ} (hμ : 0 ≤ μ)
    {M k : ℕ} (hk : k ≤ M) (c : Fin k → X) : 0 ≤ partialMean u μ M k c := by
  unfold partialMean
  apply div_nonneg _ (Nat.cast_nonneg M)
  have : (0:ℝ) ≤ (M : ℝ) - k := by
    have : (k:ℝ) ≤ M := by exact_mod_cast hk
    linarith
  exact add_nonneg (Finset.sum_nonneg fun i _ => hu _) (mul_nonneg this hμ)

/-- One-step recursion of the moment along the telescoping chain. -/
theorem partialMean_step (P : X → ℝ) (u : X → ℝ) (μ : ℝ) (M k : ℕ) (hM : 0 < M) (G : ℝ → ℝ) :
    iidExp P (k + 1) (fun c => G (partialMean u μ M (k + 1) c)) =
      iidExp P k (fun c => ∑ x, P x * G (partialMean u μ M k c + (u x - μ) / M)) := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have h := iidExp_sum_succ P k u (fun t => G ((t + ((M : ℝ) - ((k + 1 : ℕ) : ℝ)) * μ) / M))
  unfold partialMean
  rw [h, iidExp_sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [iidExp_const_mul]
  congr 2; ext c; congr 1
  push_cast
  field_simp
  ring

theorem partialMean_zero (u : X → ℝ) (μ : ℝ) (M : ℕ) (hM : 0 < M) (c : Fin 0 → X) :
    partialMean u μ M 0 c = μ := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold partialMean; simp; field_simp

theorem partialMean_full (u : X → ℝ) (μ : ℝ) (M : ℕ) (c : Fin M → X) :
    partialMean u μ M M c = (∑ i, u (c i)) / M := by
  unfold partialMean; simp

section Moments

variable (P : X → ℝ) (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
  (u : X → ℝ) (hu : ∀ x, 0 ≤ u x)

include hP hP1 hu

/-- Jensen along the chain: the `α`th moment increases with `k`. -/
theorem moment_mono {α : ℝ} (hα : 1 ≤ α) {M k : ℕ} (hM : 0 < M) (hk : k + 1 ≤ M) :
    iidExp P k (fun c => (partialMean u (∑ x, P x * u x) M k c) ^ α) ≤
      iidExp P (k + 1) (fun c => (partialMean u (∑ x, P x * u x) M (k + 1) c) ^ α) := by
  set μ := ∑ x, P x * u x with hμ
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (hu x)
  rw [partialMean_step P u μ M k hM (fun t => t ^ α)]
  apply iidExp_mono P hP
  intro c
  set s := partialMean u μ M k c
  have hs : 0 ≤ s := partialMean_nonneg u hu hμ0 (by omega) c
  have hnn : ∀ x, 0 ≤ s + (u x - μ) / M := by
    intro x
    have h1 := partialMean_nonneg u hu hμ0 hk (Fin.cons x c)
    have h2 := partialMean_step P u μ M k hM id
    -- direct: s + (u x - μ)/M = partialMean ... (k+1) (cons x c)
    have : s + (u x - μ) / M = partialMean u μ M (k + 1) (Fin.cons x c) := by
      have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      simp only [s, partialMean, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      push_cast; field_simp; ring
    rw [this]; exact h1
  have hconv := (convexOn_rpow hα).map_sum_le (t := Finset.univ) (w := P) (p := fun x => s + (u x - μ) / M)
    (fun x _ => hP x) hP1 (fun x _ => hnn x)
  have hmean : ∑ x, P x • (s + (u x - μ) / M) = s := by
    simp only [smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hP1, one_mul]
    have : ∑ x, P x * ((u x - μ) / M) = 0 := by
      have e : ∀ x, P x * ((u x - μ) / M) = (1 / (M:ℝ)) * (P x * u x) - (μ / M) * P x := by
        intro x; ring
      simp_rw [e]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP1, ← hμ]
      ring
    rw [this, add_zero]
  rw [hmean] at hconv
  simpa [smul_eq_mul] using hconv

theorem moment_mono_le {α : ℝ} (hα : 1 ≤ α) {M : ℕ} (hM : 0 < M) :
    ∀ k, k ≤ M → iidExp P k (fun c => (partialMean u (∑ x, P x * u x) M k c) ^ α) ≤
      iidExp P M (fun c => (partialMean u (∑ x, P x * u x) M M c) ^ α) := by
  intro k hk
  induction hk' : M - k generalizing k with
  | zero =>
    have : k = M := by omega
    subst this; exact le_rfl
  | succ j ih =>
    have h1 := moment_mono P hP hP1 u hu hα hM (k := k) (by omega)
    have h2 := ih (k + 1) (by omega) (by omega)
    linarith

end Moments

end InfoTheory.PaperProofs.QuenchedRenyiResolvability
