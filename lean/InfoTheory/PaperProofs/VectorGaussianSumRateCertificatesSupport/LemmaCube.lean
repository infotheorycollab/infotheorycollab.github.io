import InfoTheory.PaperProofs.VectorGaussianSumRateCertificatesSupport.Defs
import Mathlib.Topology.Order.Compact

/-!
# Lemma 5 (`lem:cube`): Exact cubic factorization and `δ(σ) < 1`

Matches Lemma 5 and Appendix B of `paper/vector-gaussian-sum-rate-certificates/main.tex`.
-/

namespace InfoTheory.PaperProofs.VectorGaussianSumRateCertificates

/-- Denominator `1 - s + s² ℓ` is strictly positive for `s ∈ [0, 1)` and `ℓ ≥ 0`. -/
lemma denom_pos {s l : ℝ} (hs1 : s < 1) (hl0 : 0 ≤ l) :
    0 < 1 - s + s ^ 2 * l := by
  have h1 : 0 < 1 - s := sub_pos.mpr hs1
  have h2 : 0 ≤ s ^ 2 * l := mul_nonneg (sq_nonneg s) hl0
  linarith

/-- Nonnegativity of `ψ_s(ℓ)` on `s ∈ [0, 1)`, `ℓ ∈ [0, 1/(1+s)]`. -/
lemma psiS_nonneg {s l : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1 / (1 + s)) : 0 ≤ psiS s l := by
  unfold psiS
  have hden : 0 < 1 - s + s ^ 2 * l := denom_pos hs1 hl0
  have h1s : 0 < 1 + s := by linarith
  have hfac : 0 ≤ 1 - (1 + s) * l := by
    have : (1 + s) * l ≤ 1 := by
      have := (le_div_iff₀' h1s).mp hl1
      linarith
    linarith
  have hnum : 0 ≤ s * (1 - s) * l * (1 - (1 + s) * l) := by
    have h1ms : 0 ≤ 1 - s := by linarith
    positivity
  exact div_nonneg hnum hden.le

/-- Nonnegativity of `f_s(ℓ)` on `s ∈ [0, 1)`, `ℓ ∈ [0, 1/(1+s)]`. -/
lemma fS_nonneg {s l : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1 / (1 + s)) : 0 ≤ fS s l := by
  unfold fS
  have h1 : 0 ≤ s * (1 - (1 - s) * l) ^ 2 := mul_nonneg hs0 (sq_nonneg _)
  have h2 : 0 ≤ psiS s l := psiS_nonneg hs0 hs1 hl0 hl1
  linarith

/-- Exact cubic factorization identity (Lemma 5, part 1, and Appendix B):
`1 - g_s(ℓ) = (1 - s)² (1 - s ℓ)³ / (1 - s + s² ℓ)`. -/
theorem one_sub_gS_eq {s l : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hl0 : 0 ≤ l) :
    1 - gS s l = (1 - s) ^ 2 * (1 - s * l) ^ 3 / (1 - s + s ^ 2 * l) := by
  have hden : 1 - s + s ^ 2 * l ≠ 0 := (denom_pos hs1 hl0).ne'
  unfold gS psiS
  field_simp [hden]
  ring

/-- Positivity of `1 - g_s(ℓ)` on `s ∈ [0, 1)`, `ℓ ∈ [0, 1/(1+s)]`. -/
theorem one_sub_gS_pos {s l : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1 / (1 + s)) : 0 < 1 - gS s l := by
  rw [one_sub_gS_eq hs0 hs1 hl0]
  have hden : 0 < 1 - s + s ^ 2 * l := denom_pos hs1 hl0
  have h1ms : 0 < 1 - s := sub_pos.mpr hs1
  have h1ps : 0 < 1 + s := by linarith
  have hsl : s * l < 1 := by
    have hle : (1 + s) * l ≤ 1 := by
      have := (le_div_iff₀' h1ps).mp hl1
      linarith
    nlinarith
  have h1sl : 0 < 1 - s * l := sub_pos.mpr hsl
  positivity

/-- Relation `f_s(ℓ) = g_s(ℓ) - 4 s (1 - s) ℓ` (Lemma 5, part 2). -/
theorem fS_eq_gS_sub (s l : ℝ) :
    fS s l = gS s l - 4 * s * (1 - s) * l := by
  unfold fS gS
  ring

/-- `f_s(ℓ) ≤ g_s(ℓ)` for `s ∈ [0, 1)`, `ℓ ≥ 0`. -/
theorem fS_le_gS {s l : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hl0 : 0 ≤ l) :
    fS s l ≤ gS s l := by
  rw [fS_eq_gS_sub]
  have h1ms : 0 ≤ 1 - s := by linarith
  have : 0 ≤ 4 * s * (1 - s) * l := by positivity
  linarith

/-- Strict bound `g_s(ℓ) < 1` (Lemma 5). -/
theorem gS_lt_one {s l : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1 / (1 + s)) : gS s l < 1 := by
  linarith [one_sub_gS_pos hs0 hs1 hl0 hl1]

/-- Strict bound `f_s(ℓ) < 1` (Lemma 5). -/
theorem fS_lt_one {s l : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1 / (1 + s)) : fS s l < 1 :=
  lt_of_le_of_lt (fS_le_gS hs0 hs1 hl0) (gS_lt_one hs0 hs1 hl0 hl1)

/-- Continuity of `ℓ ↦ √(f_s(ℓ))` on `[0, 1/(1+s)]`. -/
lemma continuousOn_sqrt_fS {s : ℝ} (hs1 : s < 1) :
    ContinuousOn (fun l => Real.sqrt (fS s l)) (Set.Icc 0 (1 / (1 + s))) := by
  refine ContinuousOn.sqrt ?_
  unfold fS psiS
  have hc1 : ContinuousOn (fun l : ℝ => s * (1 - (1 - s) * l) ^ 2) (Set.Icc 0 (1 / (1 + s))) :=
    (continuous_const.mul ((continuous_const.sub (continuous_const.mul continuous_id)).pow 2)).continuousOn
  have hc2 : ContinuousOn (fun l : ℝ => s * (1 - s) * l * (1 - (1 + s) * l)) (Set.Icc 0 (1 / (1 + s))) :=
    ((continuous_const.mul continuous_id).mul
      (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
  have hc3 : ContinuousOn (fun l : ℝ => 1 - s + s ^ 2 * l) (Set.Icc 0 (1 / (1 + s))) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  refine hc1.add (hc2.div hc3 fun l hl => (denom_pos hs1 hl.1).ne')

/-- Lemma 5 (`lem:cube`): for `σ ∈ [0, 1)`, `δ(σ) < 1`. -/
theorem deltaSigma_lt_one {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    deltaSigma σ < 1 := by
  unfold deltaSigma
  refine max_lt hσ1 ?_
  set s := σ ^ 2
  have hs0 : 0 ≤ s := sq_nonneg σ
  have hs1 : s < 1 := by nlinarith
  have h1ps : 0 < 1 + s := by linarith
  have hne : (Set.Icc (0 : ℝ) (1 / (1 + s))).Nonempty :=
    ⟨0, Set.left_mem_Icc.mpr (by positivity)⟩
  have hcomp : IsCompact (Set.Icc (0 : ℝ) (1 / (1 + s))) := isCompact_Icc
  have hcont : ContinuousOn (fun l => Real.sqrt (fS s l)) (Set.Icc 0 (1 / (1 + s))) :=
    continuousOn_sqrt_fS hs1
  obtain ⟨l₀, hl₀, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  have hsup_le : sSup ((fun l => Real.sqrt (fS s l)) '' Set.Icc 0 (1 / (1 + s))) ≤
      Real.sqrt (fS s l₀) := by
    refine csSup_le (hne.image _) ?_
    rintro y ⟨l, hl, rfl⟩
    exact hmax hl
  have hl₀_lt : Real.sqrt (fS s l₀) < 1 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
    norm_num
    exact fS_lt_one hs0 hs1 hl₀.1 hl₀.2
  exact lt_of_le_of_lt hsup_le hl₀_lt

/-- Pointwise bound `√(f_{σ²}(ℓ)) ≤ δ(σ)` for `ℓ ∈ [0, 1/(1+σ²)]`. -/
theorem sqrt_fS_le_deltaSigma {σ l : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1 / (1 + σ ^ 2)) :
    Real.sqrt (fS (σ ^ 2) l) ≤ deltaSigma σ := by
  unfold deltaSigma
  refine le_trans ?_ (le_max_right _ _)
  set s := σ ^ 2
  have hs0 : 0 ≤ s := sq_nonneg σ
  have hs1 : s < 1 := by nlinarith
  have hbdd : BddAbove ((fun l => Real.sqrt (fS s l)) '' Set.Icc 0 (1 / (1 + s))) := by
    refine ⟨1, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr (by
      norm_num; exact fS_lt_one hs0 hs1 ht.1 ht.2) |>.le
  exact le_csSup hbdd ⟨l, ⟨hl0, hl1⟩, rfl⟩

/-- `σ ≤ δ(σ)`. -/
theorem le_deltaSigma (σ : ℝ) : σ ≤ deltaSigma σ := le_max_left _ _

end InfoTheory.PaperProofs.VectorGaussianSumRateCertificates
