import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BisoConcavity
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.PrunedRateBound
import Lean.Util.CollectAxioms

/-! # Energy-minimizing codebooks attain both matched reliability exponents -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Filter Set
open scoped Topology

private theorem mlExponent_bddAbove {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {R : ℝ} (hR : 0 < R) (hz : 0 < W.zCoeff) (hz₁ : W.zCoeff < 1) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ => -(1 / (n : ℝ)) * log2 (PeStar W n (Mn n R))) := by
  let r := R / 2
  let c := bParam W.zCoeff + r + 1
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  obtain ⟨hκ₀, hκ₁⟩ := kappaW_bounds W hz hz₁
  apply isBoundedUnder_of_eventually_le (a := max c (W.kappaW * (c + r)) + 1)
  filter_upwards [eventually_pruned_log_bound W hr hrR hz hz₁ hκ₀ hκ₁,
    (tendsto_pruning_penalty (Fintype.card Y)).eventually
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_gt_atTop (0 : ℕ)] with n hE hErr hn
  have hF : -(1 / (n : ℝ)) * log2 (SzStar W.zCoeff n (Mn n r)) ≤ c :=
    (normalized_SzStar_bounds hz hz₁.le hr hn).2
  exact hE.trans (add_le_add (max_le_max hF
    (mul_le_mul_of_nonneg_left (add_le_add hF le_rfl) (by linarith))) hErr.le)

theorem reliability_exponents_order {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {R : ℝ} (hR : 0 < R) (hz : 0 < W.zCoeff) (hz₁ : W.zCoeff < 1) :
    E_minus W R ≤ E_plus W R := by
  refine liminf_le_limsup (mlExponent_bddAbove W hR hz hz₁) ?_
  apply isBoundedUnder_of_eventually_ge (a := 0)
  obtain ⟨hκ₀, hκ₁⟩ := kappaW_bounds W hz hz₁
  filter_upwards [eventual_PeStar_positive W (half_pos hR) (half_lt_self hR) hz hz₁ hκ₀ hκ₁]
    with n hn
  obtain ⟨C, hC⟩ := PeStar_attained W n (Mn n R)
  have hLe : PeStar W n (Mn n R) ≤ 1 := hC ▸ Pe_le_one W C
  have hLog : log2 (PeStar W n (Mn n R)) ≤ 0 := by
    simpa only [log2_one] using log2_le_log2 hn hLe
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) hLog

/-- Whenever both optimal energy exponents agree with the ML exponents, every
energy-minimizing indexed codebook sequence attains the actual ML exponents. -/
theorem energy_minimizers_attain_reliability {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {R : ℝ} (hR : 0 < R) (hz : 0 < W.zCoeff) (hz₁ : W.zCoeff < 1)
    (C : ∀ n : ℕ, Codebook n (Mn n R))
    (hC : ∀ n, Sz W.zCoeff (C n) = SzStar W.zCoeff n (Mn n R))
    (hMinus : E_minus W R = F_minus W.zCoeff R)
    (hPlus : E_plus W R = F_plus W.zCoeff R) :
    liminf (fun n : ℕ => -(1 / (n : ℝ)) * log2 (Pe W (C n))) atTop = E_minus W R ∧
      limsup (fun n : ℕ => -(1 / (n : ℝ)) * log2 (Pe W (C n))) atTop = E_plus W R := by
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  obtain ⟨hκ₀, hκ₁⟩ := kappaW_bounds W hz hz₁
  let e (n : ℕ) := -(1 / (n : ℝ)) * log2 (PeStar W n (Mn n R))
  let f (n : ℕ) := -(1 / (n : ℝ)) * log2 (SzStar W.zCoeff n (Mn n R))
  let g (n : ℕ) := -(1 / (n : ℝ)) * log2 (Pe W (C n))
  have hChain : ∀ᶠ n : ℕ in atTop, f n ≤ g n ∧ g n ≤ e n := by
    filter_upwards [eventual_PeStar_positive W hr hrR hz hz₁ hκ₀ hκ₁] with n hn
    have hLower : PeStar W n (Mn n R) ≤ Pe W (C n) :=
      csInf_le ((Set.finite_range _).bddBelow) ⟨C n, rfl⟩
    have hUpper : Pe W (C n) ≤ SzStar W.zCoeff n (Mn n R) :=
      (Pe_le_Sz W (C n)).trans_eq (hC n)
    have hSign : -(1 / (n : ℝ)) ≤ 0 := neg_nonpos.mpr (by positivity)
    exact ⟨mul_le_mul_of_nonpos_left (log2_le_log2 (hn.trans_le hLower) hUpper) hSign,
      mul_le_mul_of_nonpos_left (log2_le_log2 hn hLower) hSign⟩
  have hfLo : IsBoundedUnder (· ≥ ·) atTop f := by
    apply isBoundedUnder_of_eventually_ge (a := -(R + 1))
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (normalized_SzStar_bounds hz hz₁.le hR hn).1
  have heHi : IsBoundedUnder (· ≤ ·) atTop e := mlExponent_bddAbove W hR hz hz₁
  have hgLo : IsBoundedUnder (· ≥ ·) atTop g := hfLo.mono_ge (hChain.mono fun _ h => h.1)
  have hgHi : IsBoundedUnder (· ≤ ·) atTop g := heHi.mono_le (hChain.mono fun _ h => h.2)
  have hfg := hChain.mono fun _ h => h.1
  have hge := hChain.mono fun _ h => h.2
  exact ⟨le_antisymm (liminf_le_liminf hge hgLo heHi.isCobounded_flip)
      (hMinus.le.trans (liminf_le_liminf hfg hfLo hgHi.isCobounded_flip)),
    le_antisymm (limsup_le_limsup hge hgLo.isCobounded_flip heHi)
      (hPlus.le.trans (limsup_le_limsup hfg hfLo.isCobounded_flip hgHi))⟩

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in #[``reliability_exponents_order, ``energy_minimizers_attain_reliability] do
    let extra := (← collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
