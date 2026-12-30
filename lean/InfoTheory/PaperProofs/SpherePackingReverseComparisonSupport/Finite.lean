import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Retention
import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Outer

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real

def penalty (n : ℕ) (s : ℝ) := (1/retention n s)^((n:ℝ)⁻¹)
def factor (n : ℕ) (s : ℝ) := penalty n s / shrink n

variable {n : ℕ} {s d : ℝ}

theorem retention_pos (n : ℕ) (s : ℝ) : 0 < retention n s := by
  have h : 0 < bands n := by unfold bands shrink; positivity
  exact h.trans_le (le_max_left _ _)

theorem factor_pos (hn : 2 ≤ n) (s : ℝ) : 0 < factor n s := by
  have hh := retention_pos n s
  exact div_pos (rpow_pos_of_pos (by positivity) _) (shrink_pos hn)

theorem penalty_bound (hn : 2 ≤ n) (s : ℝ) :
    penalty n s ≤ (4*(1+4*n/√(2*π)))^((n:ℝ)⁻¹) := by
  have hp := retention_pos n s
  unfold penalty
  apply rpow_le_rpow (by positivity) _ (by positivity)
  have hb : 0 < bands n := by unfold bands shrink; positivity
  apply (one_div_le_one_div_of_le hb (le_max_left (bands n) (middle n s))).trans
  rw [bands,one_div_one_div]
  have ht := shrink_lt hn
  have he : 4*shrink n*n ≤ 4*(n:ℝ) := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  linarith [div_le_div_of_nonneg_right he (sqrt_nonneg (2*π))]

theorem recover_B (hn : 2 ≤ n) (s : ℝ) :
    factor n s * (shrink n*s*(retention n s * M n s)^((n:ℝ)⁻¹)) = B n s := by
  have hp := retention_pos n s
  have hq := shrink_pos hn
  unfold factor penalty B
  have he : (1/retention n s)^((n:ℝ)⁻¹)*(retention n s * M n s)^((n:ℝ)⁻¹)
      = (M n s:ℝ)^((n:ℝ)⁻¹) := by
    rw [← mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [← he]
  field_simp

theorem reverse_cost {m : ℕ} (hs : 0 < s) (hu : s < 1) (K : ℝ → ℝ)
    (hk : ∀ t, 0 ≤ t → t < 1 → cap (m+2) t ≤ K t ∧ K t ≤ half (m+2) t) :
    let n := m+2
    B n s ≤ factor n s * sInf (costs n (D n) (shrink n*s) K) ∧
    factor n s * sInf (costs n (D n) (shrink n*s) K) ≤
      factor n s * (2:ℝ)^((n:ℝ)⁻¹) * F (D n) (shrink n*s) := by
  intro n
  have hn : 2 ≤ n := by unfold n; omega
  have hq := shrink_pos hn
  have hp := retention_pos n s
  have hd := minkowski_density (n:=n)
  have ha := mul_pos hq hs
  obtain ⟨S,hb,hsep,hcard⟩ := retain m hs hu
  have hh := cost_chain (Nat.succ_ne_zero (m+1)) hd (a:=shrink n*s)
    (fun t h₁ h₂ => (hk t h₁ h₂).2)
    (b:=shrink n*s*(retention n s * M n s)^((n:ℝ)⁻¹))
    (fun t h₁ h₂ h₃ => by
      have h := cluster_cost (m:=m+1) ha h₁ h₂ S hb hsep (hk t h₁ h₂).1
      apply le_trans _ h
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h₃.le)
      rw [mul_pow, rpow_inv_natCast_pow (by positivity) (Nat.succ_ne_zero (m+1)),mul_comm]
      exact mul_le_mul_of_nonneg_right hcard (pow_nonneg ha.le _))
  constructor
  · rw [← recover_B hn s]
    exact mul_le_mul_of_nonneg_left hh.1 (factor_pos hn s).le
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hh.2 (factor_pos hn s).le

open Lean in
run_cmd do
  for result in [``retention_pos, ``factor_pos, ``penalty_bound, ``recover_B, ``reverse_cost] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
