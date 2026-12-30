import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.NestedSize

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators

open InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed


variable {a m J : ℕ} {δ : ℝ}

lemma small_pass (P : Pass a m) (ht : P.t ∈ Icc (0:ℝ) (1/2))
    (hδ : (rank P.V:ℝ) ≤ (c P.t - δ)*m) (hJ : 2 ≤ J*δ) :
    (Fintype.card (Config P J):ℝ) * prob m J ≤ ((2:ℝ)^m)⁻¹ := by
  apply le_trans (mul_le_mul_of_nonneg_right (config_bound P J ht) (by unfold prob; positivity))
  have := ln2
  unfold prob
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow,log_exp,log_pow,log_inv,log_pow,log_inv,log_pow]
  unfold c h at hδ
  field_simp at hδ
  linarith [mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg J : (0:ℝ) ≤ J),
    mul_le_mul_of_nonneg_right hJ (by positivity : 0 ≤ (m:ℝ)*log 2)]

lemma small_kernel (ha : a < m) :
    (Fintype.card (Nonzero a):ℝ)*prob m 1 ≤ 1/2 := by
  rw [prob,pow_one,inv_pow,← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h : Fintype.card (Nonzero a)*2 ≤ 2^m :=
    (Nat.mul_le_mul_right _ (nonzero_bound a)).trans
      (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) ha)
  exact_mod_cast h

variable {K : Type} [Fintype K] (P : K → Pass a m)

/-- All integral cutoffs are explicit, including the number of thresholds. -/
theorem budget_lt (ha : a < m) (hk : 2*Fintype.card K < 2^m)
    (ht : ∀ k, (P k).t ∈ Icc (0:ℝ) (1/2))
    (hδ : ∀ k, (rank (P k).V:ℝ) ≤ (c (P k).t - δ)*m)
    (hJ : 2 ≤ J*δ) : budget P J < 1 := by
  have h : (Fintype.card K:ℝ)*((2:ℝ)^m)⁻¹ < 1/2 := by
    rw [← div_eq_mul_inv,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast hk
  have hh := Finset.sum_le_sum (s:=Finset.univ)
    (fun k _ => small_pass (P k) (ht k) (hδ k) hJ)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  unfold budget
  linarith [small_kernel ha]

theorem deterministic (rows : List (BitVector a)) (hl : ∀ v, v ∈ rows)
    (ha : a < m) (hk : 2*Fintype.card K < 2^m)
    (ht : ∀ k, (P k).t ∈ Icc (0:ℝ) (1/2))
    (hδ : ∀ k, (rank (P k).V:ℝ) ≤ (c (P k).t - δ)*m)
    (hJ : 2 ≤ J*δ) : good P J (construct P J rows) :=
  construct_good P rows hl (budget_lt P ha hk ht hδ hJ)


open Lean in
run_cmd do
  for n in #[``small_pass, ``small_kernel, ``budget_lt, ``deterministic] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
end
