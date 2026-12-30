import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelBRationalAlgebra
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelBFunctionalEquation
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelBCoefficientLaw
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.SignedPowerSeriesUniqueness
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaInvariantUniqueness
import Lean.Util.CollectAxioms

/-! The rational Channel B law is the unique invariant law of its actual
autonomous queue kernel. -/

open Set unitInterval
open scoped ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

/-- A bivariate probability law is determined by its PGF on the open unit square. -/
theorem channel_b_pgf_injective (ν π : PMF (ℕ × ℕ))
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, mprPairPGF ν x y = mprPairPGF π x y) :
    ν = π := by
  let f := fun z => (ν z).toReal - (π z).toReal
  have hν := (ENNReal.hasSum_toReal ν.tsum_coe_ne_top).summable
  have hπ := (ENNReal.hasSum_toReal π.tsum_coe_ne_top).summable
  have hf : Summable (fun z => ‖f z‖) := (hν.add hπ).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun z => by
      exact (norm_sub_le _ _).trans_eq (by simp [Real.norm_eq_abs, abs_of_nonneg, ENNReal.toReal_nonneg]))
  have hz (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      (∑' z : ℕ × ℕ, f z * (x^z.1*y^z.2)) = 0 := by
    have hbound (z : ℕ × ℕ) : x^z.1*y^z.2 ≤ 1 :=
      mul_le_one₀ (pow_le_one₀ hx.1.le hx.2.le) (pow_nonneg hy.1.le _) (pow_le_one₀ hy.1.le hy.2.le)
    have hsum (P : PMF (ℕ × ℕ)) : Summable (fun z : ℕ × ℕ => (P z).toReal * (x^z.1*y^z.2)) :=
      (ENNReal.hasSum_toReal P.tsum_coe_ne_top).summable.of_nonneg_of_le
        (fun z => mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (pow_nonneg hx.1.le _) (pow_nonneg hy.1.le _)))
        (fun z => mul_le_of_le_one_right ENNReal.toReal_nonneg (hbound z))
    simp only [f, sub_mul]
    rw [(hsum ν).tsum_sub (hsum π)]
    exact sub_eq_zero.mpr (h x hx y hy)
  ext q
  apply (ENNReal.toReal_eq_toReal_iff' (ν.apply_ne_top q) (π.apply_ne_top q)).mp
  exact sub_eq_zero.mp (mpr_signed_bivariate_power_series_zero f hf hz q)

/-- All invariant probability laws of the half-capture pair coincide. -/
theorem channelBHalf_invariant_unique (lam₂ lam₃ : I)
    (h₂ : (lam₂ : ℝ) < 1) (h₃ : (lam₃ : ℝ) < 1)
    (ν π : PMF (ℕ × ℕ))
    (hν : ν.bind (channelBHalfKernel lam₂ lam₃) = ν)
    (hπ : π.bind (channelBHalfKernel lam₂ lam₃) = π) : ν = π := by
  apply SlottedAlohaThreeUserStability.aloha_invariant_unique_of_common_state
    (channelBHalfKernel lam₂ lam₃) (0,0) _ ν π hν hπ
  intro μ hm
  have hA : (false,false) ∈ (mprIndependentPair (mprBernoulli lam₂) (mprBernoulli lam₃)).support := by
    rw [PMF.mem_support_iff, mpr_independent_pair_apply, mpr_bernoulli_apply, mpr_bernoulli_apply]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr (sub_pos.mpr h₂)).ne'
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr h₃)).ne'
  have hD₁ : (true,false) ∈ channelBHalfMarks.support :=
    (PMF.mem_support_map_iff _ _ _).mpr
      ⟨true, by norm_num [PMF.mem_support_iff, mpr_bernoulli_apply], rfl⟩
  have hD₂ : (false,true) ∈ channelBHalfMarks.support :=
    (PMF.mem_support_map_iff _ _ _).mpr
      ⟨false, by norm_num [PMF.mem_support_iff, mpr_bernoulli_apply], rfl⟩
  have hd {q : ℕ × ℕ} (hq : q ∈ μ.support) (d : Bool × Bool) (hd : d ∈ channelBHalfMarks.support) :
      (mprGeoGeoUpdate q.1 d.1 false, mprGeoGeoUpdate q.2 d.2 false) ∈ μ.support := by
    rw [← hm]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨q, hq,
      (PMF.mem_support_bind_iff _ _ _).mpr ⟨d, hd,
        (PMF.mem_support_map_iff _ _ _).mpr ⟨(false,false), hA, rfl⟩⟩⟩
  have hLeft (n m : ℕ) (h : (n,m) ∈ μ.support) : (0,m) ∈ μ.support := by
    induction n with
    | zero => exact h
    | succ n ih =>
      exact ih (by simpa [mprGeoGeoUpdate] using hd h (true,false) hD₁)
  have hRight (m : ℕ) (h : (0,m) ∈ μ.support) : (0,0) ∈ μ.support := by
    induction m with
    | zero => exact h
    | succ m ih =>
      exact ih (by simpa [mprGeoGeoUpdate] using hd h (false,true) hD₂)
  obtain ⟨⟨n,m⟩, h⟩ := μ.support_nonempty
  exact hRight m (hLeft n m h)

/-- The displayed rational PGF is realized by the unique invariant physical
capture-queue law at service one half and persistent ordinary access. -/
theorem channel_b_half_actual_stationary (lam₂ lam₃ : I)
    (hl₂ : 0 < (lam₂ : ℝ)) (hh₂ : (lam₂ : ℝ) < 1/2)
    (hl₃ : 0 < (lam₃ : ℝ)) (hh₃ : (lam₃ : ℝ) < 1/2) :
    ∃! ν : PMF (ℕ × ℕ), ν.bind (channelBHalfKernel lam₂ lam₃) = ν ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        mprPairPGF ν x y = channelB_PGF lam₂ lam₃ x y := by
  let r := (1 - (lam₂ : ℝ)) / lam₂
  let s := (1 - (lam₃ : ℝ)) / lam₃
  obtain ⟨⟨hr, hs, hR⟩, _, hfeq, _, _⟩ := theorem2_part1_rational_pgf hl₂ hh₂ hl₃ hh₃
  let π := channelBCoefficientPMF r s hr hs
  have hpgf (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      mprPairPGF π x y = channelB_PGF lam₂ lam₃ x y :=
    channel_b_coefficient_pmf_pgf hr hs hx.1 hx.2 hy.1 hy.2
  have hinv : π.bind (channelBHalfKernel lam₂ lam₃) = π := by
    apply channel_b_pgf_injective
    intro x hx y hy
    have hx' := Ioo_subset_Icc_self hx
    have hy' := Ioo_subset_Icc_self hy
    have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hh := channel_b_half_forward_pgf π lam₂ lam₃ hx' hy'
    rw [hpgf x hx' y hy', hpgf x hx' 0 h₀, hpgf 0 h₀ y hy'] at hh
    have hRational := hfeq x y (hx.2.trans hr).ne (hy.2.trans hs).ne
      (hx.2.trans hR).ne (hy.2.trans hR).ne
    have ha : arrivalPGF lam₂ lam₃ x y = mprBernoulliPairPGF lam₂ lam₃ x y := rfl
    rw [ha] at hRational
    rw [hpgf x hx' y hy']
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hx.1.ne') hy.1.ne')
    linear_combination hh - hRational
  refine ⟨π, ⟨hinv, hpgf⟩, ?_⟩
  intro ν hν
  exact channelBHalf_invariant_unique _ _ (hh₂.trans (by norm_num)) (hh₃.trans (by norm_num)) ν π hν.1 hinv

open Lean Elab Command in
run_cmd do
  for n in [``channel_b_pgf_injective, ``channelBHalf_invariant_unique,
      ``channel_b_half_actual_stationary] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
