import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! A uniform Lyapunov gap from a power branch of an erasure-polarizing kernel. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- A single nontrivial power branch, together with mean conservation,
    gives a strictly positive gap uniformly over all interior erasure rates. -/
theorem kernelErasure_uniform_contraction_from_power {l d : ℕ} (hl : 2 ≤ l) (hd : 2 ≤ d) (hdl : d ≤ l)
    {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) (T : Fin l → ℝ)
    (hT : ∀ i, T i ∈ Set.Icc (0 : ℝ) 1) (hMean : ∑ i, T i = (l : ℝ) * z)
    (i₀ : Fin l) (hPower : T i₀ = z ^ d) :
    (∑ i, Real.sqrt (T i * (1 - T i) / (z * (1 - z)))) / (l : ℝ) ≤
      1 - 1 / (128 * (l : ℝ) ^ 3) := by
  classical
  let L : ℝ := l
  let u := z * (1 - z)
  let δ := 1 / (8 * L)
  let r (i : Fin l) := Real.sqrt (T i * (1 - T i) / u)
  let V := ∑ i, (T i - z) ^ 2
  have hL₂ : 2 ≤ L := by dsimp [L]; exact_mod_cast hl
  have hL : 0 < L := by linarith only [hL₂]
  have hu : 0 < u := mul_pos hz.1 (sub_pos.mpr hz.2)
  have hδ : 0 < δ := by positivity
  have hδ₄ : δ ≤ 1 / 4 := (div_le_iff₀ (by positivity : 0 < 8 * L)).mpr (by linarith only [hL₂])
  have hSq (i : Fin l) : r i ^ 2 = T i * (1 - T i) / u :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (hT i).1 (sub_nonneg.mpr (hT i).2)) hu.le)
  have hSum : (∑ i, r i ^ 2) = L - V / u := by
    simp_rw [hSq]
    rw [← Finset.sum_div, eq_sub_iff_add_eq, ← add_div, div_eq_iff hu.ne']
    change (∑ i, T i * (1 - T i)) + (∑ i, (T i - z) ^ 2) = _
    rw [← Finset.sum_add_distrib]
    have hTerm (i : Fin l) : T i * (1 - T i) + (T i - z) ^ 2 = (1 - 2 * z) * T i + z ^ 2 := by ring
    simp only [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum, hMean, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [L, u]
    ring
  have hv₀ : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSumLe : (∑ i, r i ^ 2) ≤ L := hSum.le.trans (sub_le_self _ (div_nonneg hv₀ hu.le))
  have hExpand : (∑ i, (r i - 1) ^ 2) = (∑ i, r i ^ 2) - 2 * (∑ i, r i) + L := by
    have hTerm (i : Fin l) : (r i - 1) ^ 2 = r i ^ 2 - 2 * r i + 1 := by ring
    simp [hTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, L]
  have hEdge (h : δ ^ 2 ≤ (r i₀ - 1) ^ 2) : (∑ i, r i) ≤ L - δ ^ 2 / 2 := by
    have h₁ := h.trans (Finset.single_le_sum (fun i _ => sq_nonneg (r i - 1)) (Finset.mem_univ i₀))
    rw [hExpand] at h₁
    linarith only [h₁, hSumLe]
  let A := ∑ j ∈ Finset.range d, z ^ j
  have hGeom : r i₀ ^ 2 = z ^ (d - 1) * A := by
    rw [hSq, hPower, ← geom_sum_mul_neg z d, show z ^ d = z ^ (d - 1) * z by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]]
    dsimp [A, u]
    field_simp [hz.1.ne', (sub_pos.mpr hz.2).ne']
  have hBound : (∑ i, r i) ≤ L - δ ^ 2 / 2 := by
    by_cases hSmall : z ≤ δ
    · have hA : A ≤ (d : ℝ) := by
        calc
          _ ≤ ∑ _j ∈ Finset.range d, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ => pow_le_one₀ hz.1.le hz.2.le
          _ = _ := by simp
      have hA₀ : 0 ≤ A := Finset.sum_nonneg fun j _ => pow_nonneg hz.1.le j
      have hdR : (d : ℝ) ≤ L := by dsimp [L]; exact_mod_cast hdl
      have hzPow : z ^ (d - 1) ≤ z := by
        simpa using pow_le_pow_of_le_one hz.1.le hz.2.le (show 1 ≤ d - 1 by omega)
      have hδL : δ * L = 1 / 8 := by dsimp [δ]; field_simp [hL.ne']
      have hr : r i₀ ≤ 1 / 2 := by
        apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
        rw [hGeom]
        have hh := mul_le_mul (hzPow.trans hSmall) (hA.trans hdR) hA₀ hδ.le
        linarith only [hh, hδL]
      apply hEdge
      rw [← neg_sq (r i₀ - 1)]
      exact pow_le_pow_left₀ hδ.le (by linarith only [hr, hδ₄]) 2
    · by_cases hLarge : 1 - z ≤ δ
      · have hz₈ : 7 / 8 ≤ z := by
          have hδ₈ : δ ≤ 1 / 8 :=
            (div_le_iff₀ (by positivity : 0 < 8 * L)).mpr (by linarith only [hL₂])
          linarith only [hLarge, hδ₈]
        have hA : 1 + z ≤ A := by
          calc
            _ = ∑ j ∈ Finset.range 2, z ^ j := by simp [Finset.sum_range_succ]
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hd) (fun j _ _ => pow_nonneg hz.1.le j)
        have hPow : 7 / 8 ≤ z ^ (d - 1) := by
          have hBernoulli := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ z by linarith only [hz.1]) (d - 1)
          have hCount : ((d - 1 : ℕ) : ℝ) ≤ L := by dsimp [L]; exact_mod_cast (Nat.sub_le d 1).trans hdl
          have hLoss := mul_le_mul hCount hLarge (sub_nonneg.mpr hz.2.le) hL.le
          have hδL : L * δ = 1 / 8 := by dsimp [δ]; field_simp [hL.ne']
          nlinarith only [hBernoulli, hLoss, hδL]
        have hr : 5 / 4 ≤ r i₀ := by
          apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
          rw [hGeom]
          have hA' : 15 / 8 ≤ A := by linarith only [hA, hz₈]
          have h₁ := mul_le_mul hPow hA' (by norm_num : (0 : ℝ) ≤ 15 / 8) (pow_nonneg hz.1.le _)
          linarith only [h₁]
        exact hEdge (pow_le_pow_left₀ hδ.le (by linarith only [hr, hδ₄]) 2)
      · have hCenter : δ ^ 2 ≤ u := by
          rw [pow_two]
          exact mul_le_mul (not_le.mp hSmall).le (not_le.mp hLarge).le hδ.le hz.1.le
        have hT₀ : T i₀ ≤ z ^ 2 := by
          rw [hPower]
          exact pow_le_pow_of_le_one hz.1.le hz.2.le hd
        have hDef : u ≤ -(T i₀ - z) := by dsimp [u]; nlinarith only [hT₀]
        have hGap : u ^ 2 ≤ V := by
          apply le_trans _ (Finset.single_le_sum (fun i _ => sq_nonneg (T i - z)) (Finset.mem_univ i₀))
          rw [← neg_sq (T i₀ - z)]
          exact pow_le_pow_left₀ hu.le hDef 2
        have hGap' : δ ^ 2 ≤ V / u := hCenter.trans ((le_div_iff₀ hu).mpr (by simpa only [pow_two] using hGap))
        have hN : 0 ≤ ∑ i, (r i - 1) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [hExpand, hSum] at hN
        linarith only [hGap', hN]
  change (∑ i, r i) / L ≤ _
  apply (div_le_iff₀ hL).mpr
  refine hBound.trans_eq ?_
  dsimp [δ]
  field_simp [hL.ne'] <;> ring

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
