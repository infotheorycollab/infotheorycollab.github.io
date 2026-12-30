import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.EqualZeroScale

/-! Theorem 3(2). The converse needs only first-order optimality.
The quantile convention gives Φ⁻¹(1−ε) = Q⁻¹(ε). -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem equalZero_coeff {ε A V : ℝ} (hε : 0 < ε) (hε' : ε < 1) (ha : 0 < A) :
    √(A*V) * max (gaussQinv ε) 0 = max (-(√V * gaussQinv (1-ε)) * √A) 0 := by
  have he : gaussQinv ε = -gaussQinv (1-ε) := by
    apply multiTesting_cdf_strict.injective
    have hz : stdNormalCDF (gaussQinv (1-ε)) = 1 - (1-ε) :=
      gaussQinv_cdf (by linarith) (by linarith)
    rw [show stdNormalCDF (gaussQinv ε) = 1-ε from gaussQinv_cdf hε hε',
      show stdNormalCDF (-gaussQinv (1-ε)) = 1 - stdNormalCDF (gaussQinv (1-ε))
        from normalCDF_neg _,hz]
    ring
  rw [he,sqrt_mul ha.le,show -(√V * gaussQinv (1-ε)) * √A =
    √A * √V * -gaussQinv (1-ε) by ring]
  rcases le_total 0 (-gaussQinv (1-ε)) with h|h
  · rw [max_eq_left h,max_eq_left (mul_nonneg (by positivity) h)]
  · rw [max_eq_right h,max_eq_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) h),mul_zero]

universe v

theorem equalZero_converse {Z : Type v} [Fintype Z]
    (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (he : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hv : binaryVariance W = 0) {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    {g : FixedKeyMetric} (hg : g.valid δ) :
    let A := g.shift δ / √(chiSqDivergence (dmcRow W true) (dmcRow W false))
    let D := klNats (dmcRow B true) (dmcRow B false)
    ∀ c < √(A*binaryVariance B) * max (gaussQinv ε) 0,
      ∃ r < A*D, ∀ᶠ n : ℕ in atTop, ∀ M K : ℕ,
        fixedKeyMeasure B W ε n (g.allowed δ (iidDist (dmcRow W false) n)) M K →
        r * √n ≤ log M → c * (n:ℝ)^(1/4:ℝ) ≤ log K := by
  intro A D c hc
  have hχ := chi_pos_of_ne _ _ hw hne
  have hs := (FixedKeyMetric.parameters hg).1
  have ha : 0 < A := by unfold A; positivity
  by_cases hn : 0 ≤ c
  · rw [equalZero_coeff hε hε' ha] at hc
    have h := (lt_max_iff.mp hc).resolve_right hn.not_gt
    obtain ⟨d,p,hp,ht⟩ := FixedKeyMetric.miss.{v} hg
    obtain ⟨C,hC⟩ := equalZero_shortfall B W hw hv he.symm (d := d)
      (weightShortfall petrov_berryEsseen_finite B hb hD hε hε') hp
    obtain ⟨r,hr,hu⟩ := equalZero_scale hD ha C hn h
    refine ⟨r,hr,?_⟩
    filter_upwards [hu] with n hh M K hcode hm
    apply hh _ _ hm
    apply hC hcode
    intro R hR S hS
    refine ht _ R ?_ hR S hS
    intro z
    change 0 < ∏ i, W.trans false (z i)
    exact prod_pos fun _ _ => hw _
  refine ⟨0,mul_pos ha hD,Eventually.of_forall ?_⟩
  rintro n M K ⟨_,hK,_⟩ _
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn) (by positivity)).trans
    (log_nonneg (by exact_mod_cast Nat.succ_le_iff.mpr hK))

end
open Lean in
run_cmd do
  for decl in [``equalZero_coeff,
      ``equalZero_converse] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
