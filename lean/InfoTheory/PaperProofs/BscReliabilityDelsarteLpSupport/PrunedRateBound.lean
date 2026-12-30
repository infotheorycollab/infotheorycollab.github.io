import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.EnergyExponentBounds
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.FiniteRateTransfer
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! # Pointwise reliability bounds after pruning to a lower rate -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Filter
open scoped Topology

private theorem limits_le_of_eventually_le_add_vanishing {u v err : ℕ → ℝ}
    (huLo : IsBoundedUnder (· ≥ ·) atTop u)
    (hvLo : IsBoundedUnder (· ≥ ·) atTop v) (hvHi : IsBoundedUnder (· ≤ ·) atTop v)
    (he : Tendsto err atTop (𝓝 0)) (h : ∀ᶠ n : ℕ in atTop, u n ≤ v n + err n) :
    liminf u atTop ≤ liminf v atTop ∧ limsup u atTop ≤ limsup v atTop := by
  have heLo := he.isBoundedUnder_ge
  have heHi := he.isBoundedUnder_le
  have hLo := liminf_le_liminf (u := err + v) (v := u) (h.mono (fun n hn => by
    change u n ≤ err n + v n
    rwa [add_comm]))
    huLo (isBoundedUnder_le_add heHi hvHi).isCobounded_flip
  have hHi := limsup_le_limsup (v := v + err) h huLo.isCobounded_flip (isBoundedUnder_le_add hvHi heHi)
  have hLimLo := liminf_add_le heLo heHi hvLo hvHi.isCobounded_flip
  have hLimHi := limsup_add_le hvLo hvHi heLo.isCobounded_flip heHi
  rw [he.limsup_eq, zero_add] at hLimLo
  rw [he.limsup_eq, add_zero] at hLimHi
  exact ⟨hLo.trans hLimLo, hHi.trans hLimHi⟩

theorem eventual_PeStar_positive {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {r R : ℝ} (hr : 0 < r) (hR : r < R) (hz : 0 < W.zCoeff) (hz₁ : W.zCoeff < 1)
    (hκ₀ : (1 / 2 : ℝ) ≤ W.kappaW) (hκ₁ : W.kappaW ≤ 1) :
    ∀ᶠ n : ℕ in atTop, 0 < PeStar W n (Mn n R) := by
  filter_upwards [eventually_Mn_le_pruned_size hr hR, eventually_ge_atTop (1 : ℕ)] with n hsize hn
  have hL := Mn_ge_two (by omega : 0 < n) hr
  have hM := Mn_ge_two (by omega : 0 < n) (hr.trans hR)
  have hL' : (0 : ℝ) < Mn n r := Nat.cast_pos.mpr (by omega)
  have hS : 0 < SzStar W.zCoeff n (Mn n r) :=
    (div_pos (pow_pos hz n) hL').trans_le (SzStar_lower hz hz₁.le hL)
  exact (mul_pos (by positivity) (lt_min hS (Real.rpow_pos_of_pos (div_pos hS hL') _))).trans_le
    (PeStar_lower_of_pruned_size W (by omega) hL hsize hz hz₁ hκ₀ hκ₁)

theorem eventually_pruned_log_bound {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {r R : ℝ} (hr : 0 < r) (hR : r < R) (hz : 0 < W.zCoeff) (hz₁ : W.zCoeff < 1)
    (hκ₀ : (1 / 2 : ℝ) ≤ W.kappaW) (hκ₁ : W.kappaW ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      -(1 / (n : ℝ)) * log2 (PeStar W n (Mn n R)) ≤
        max (-(1 / (n : ℝ)) * log2 (SzStar W.zCoeff n (Mn n r)))
          (W.kappaW * (-(1 / (n : ℝ)) * log2 (SzStar W.zCoeff n (Mn n r)) + r)) +
            (log2 (4 * (1 + ((n / 2 : ℕ) : ℝ)) ^ (2 * (Fintype.card Y - 1))) + 1) / (n : ℝ) := by
  filter_upwards [eventually_Mn_le_pruned_size hr hR, eventually_ge_atTop (1 : ℕ)] with n hsize hn
  let S := SzStar W.zCoeff n (Mn n r)
  let L : ℝ := Mn n r
  let P := PeStar W n (Mn n R)
  let d := 4 * (1 + ((n / 2 : ℕ) : ℝ)) ^ (2 * (Fintype.card Y - 1))
  have hL := Mn_ge_two (by omega : 0 < n) hr
  have hM := Mn_ge_two (by omega : 0 < n) (hr.trans hR)
  have hL' : 0 < L := Nat.cast_pos.mpr (by omega)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd : 0 < d := by unfold d; positivity
  have hS : 0 < S := (div_pos (pow_pos hz n) hL').trans_le (SzStar_lower hz hz₁.le hL)
  have hP : min S ((S / L) ^ W.kappaW) / d ≤ P := by
    rw [← one_div_mul_eq_div]
    exact PeStar_lower_of_pruned_size W (by omega) hL hsize hz hz₁ hκ₀ hκ₁
  have hLog := log2_rate_bound_of_error_lower hS hL' hd hn' hP
  have hLR := (log2_Mn_bounds n hr.le).2
  have hDiv : log2 L / (n : ℝ) ≤ r + 1 / (n : ℝ) := by
    apply (div_le_iff₀ hn').mpr
    rw [add_mul, one_div_mul_cancel hn'.ne']
    simpa only [L, mul_comm r (n : ℝ)] using hLR
  let x := -(1 / (n : ℝ)) * log2 S
  have hComp : W.kappaW * (x + log2 L / (n : ℝ)) ≤ W.kappaW * (x + r) + 1 / (n : ℝ) := by
    calc
      _ ≤ W.kappaW * (x + (r + 1 / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hDiv) (by linarith)
      _ = W.kappaW * (x + r) + W.kappaW * (1 / (n : ℝ)) := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left (by positivity) hκ₁)
  change -(1 / (n : ℝ)) * log2 P ≤ max x (W.kappaW * (x + r)) + (log2 d + 1) / (n : ℝ)
  have hMax : max x (W.kappaW * (x + log2 L / (n : ℝ))) ≤ max x (W.kappaW * (x + r)) + 1 / (n : ℝ) :=
    max_le ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity)))
      (hComp.trans (add_le_add (le_max_right _ _) le_rfl))
  rw [add_div]
  linarith

/-- The asymptotic upper bounds at any strict lower rate, before removing
the rate loss by puncturing. -/
theorem pruned_rate_asymptotic {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {r R : ℝ} (hr : 0 < r) (hR : r < R) (hz : 0 < W.zCoeff) (hz₁ : W.zCoeff < 1)
    (hκ₀ : (1 / 2 : ℝ) ≤ W.kappaW) (hκ₁ : W.kappaW ≤ 1) :
    E_minus W R ≤ max (F_minus W.zCoeff r) (W.kappaW * (F_minus W.zCoeff r + r)) ∧
      E_plus W R ≤ max (F_plus W.zCoeff r) (W.kappaW * (F_plus W.zCoeff r + r)) := by
  let u (n : ℕ) := -(1 / (n : ℝ)) * log2 (PeStar W n (Mn n R))
  let v (n : ℕ) := -(1 / (n : ℝ)) * log2 (SzStar W.zCoeff n (Mn n r))
  let f (x : ℝ) := max x (W.kappaW * (x + r))
  have hMono : Monotone f := fun _ _ h => max_le_max h (mul_le_mul_of_nonneg_left (add_le_add h le_rfl) (by linarith))
  have hCont : Continuous f := continuous_id.max (continuous_const.mul (continuous_id.add continuous_const))
  have huLo : IsBoundedUnder (· ≥ ·) atTop u := by
    apply isBoundedUnder_of_eventually_ge (a := 0)
    filter_upwards [eventual_PeStar_positive W hr hR hz hz₁ hκ₀ hκ₁] with n hP
    obtain ⟨C, hC⟩ := PeStar_attained W n (Mn n R)
    have hle : PeStar W n (Mn n R) ≤ 1 := hC ▸ Pe_le_one W C
    have hlog : log2 (PeStar W n (Mn n R)) ≤ 0 := by simpa only [log2_one] using log2_le_log2 hP hle
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) hlog
  have hvBoth : ∀ᶠ n : ℕ in atTop, -(r + 1) ≤ v n ∧ v n ≤ bParam W.zCoeff + r + 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact normalized_SzStar_bounds hz hz₁.le hr hn
  have hvLo := isBoundedUnder_of_eventually_ge (hvBoth.mono (fun _ h => h.1))
  have hvHi := isBoundedUnder_of_eventually_le (hvBoth.mono (fun _ h => h.2))
  have hfLo := isBoundedUnder_of_eventually_ge (hvBoth.mono (fun _ h => hMono h.1))
  have hfHi := isBoundedUnder_of_eventually_le (hvBoth.mono (fun _ h => hMono h.2))
  have hBound := limits_le_of_eventually_le_add_vanishing (v := f ∘ v) huLo hfLo hfHi
    (tendsto_pruning_penalty (Fintype.card Y)) (eventually_pruned_log_bound W hr hR hz hz₁ hκ₀ hκ₁)
  rw [← hMono.map_liminf_of_continuousAt v hCont.continuousAt hvHi.isCobounded_flip hvLo,
    ← hMono.map_limsup_of_continuousAt v hCont.continuousAt hvHi hvLo.isCobounded_flip] at hBound
  exact hBound

theorem pair_energy_exponents_le_reliability {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {R : ℝ} (hR : 0 < R) (hz : 0 < W.zCoeff) (hz₁ : W.zCoeff < 1)
    (hκ₀ : (1 / 2 : ℝ) ≤ W.kappaW) (hκ₁ : W.kappaW ≤ 1) :
    F_minus W.zCoeff R ≤ E_minus W R ∧ F_plus W.zCoeff R ≤ E_plus W R := by
  let r := R / 2
  have hr : 0 < r := by unfold r; positivity
  have hRate : r < R := by unfold r; linarith
  let e (n : ℕ) := -(1 / (n : ℝ)) * log2 (PeStar W n (Mn n R))
  let f (n : ℕ) := -(1 / (n : ℝ)) * log2 (SzStar W.zCoeff n (Mn n R))
  have hPoint : ∀ᶠ n : ℕ in atTop, f n ≤ e n := by
    filter_upwards [eventual_PeStar_positive W hr hRate hz hz₁ hκ₀ hκ₁] with n hP
    exact mul_le_mul_of_nonpos_left (log2_le_log2 hP (PeStar_le_SzStar W)) (neg_nonpos.mpr (by positivity))
  have hfLo : IsBoundedUnder (· ≥ ·) atTop f := by
    apply isBoundedUnder_of_eventually_ge (a := -(R + 1))
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (normalized_SzStar_bounds hz hz₁.le hR hn).1
  let c := bParam W.zCoeff + r + 1
  have hErr := (tendsto_pruning_penalty (Fintype.card Y)).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have heHi : IsBoundedUnder (· ≤ ·) atTop e := by
    apply isBoundedUnder_of_eventually_le (a := max c (W.kappaW * (c + r)) + 1)
    filter_upwards [eventually_pruned_log_bound W hr hRate hz hz₁ hκ₀ hκ₁, hErr,
      eventually_gt_atTop (0 : ℕ)] with n hE he hn
    have hF : -(1 / (n : ℝ)) * log2 (SzStar W.zCoeff n (Mn n r)) ≤ c :=
      (normalized_SzStar_bounds hz hz₁.le hr hn).2
    exact hE.trans (add_le_add (max_le_max hF
      (mul_le_mul_of_nonneg_left (add_le_add hF le_rfl) (by linarith))) he.le)
  exact ⟨liminf_le_liminf hPoint hfLo heHi.isCobounded_flip,
    limsup_le_limsup hPoint hfLo.isCobounded_flip heHi⟩

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp
