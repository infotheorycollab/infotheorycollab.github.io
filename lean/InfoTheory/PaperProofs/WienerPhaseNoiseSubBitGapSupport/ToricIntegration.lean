import InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGapSupport.PsiCore

/-! Integration of the adjacent-cut Fisher bounds along the variance parameter. -/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap

/-- The conditional entropy balance and cut estimates before integration in Theorem 1.

`cutFisher k v` is the expected conditional Fisher information of output-angle increment `k`
at heat time `v`. The first bound is the forward/backward Riccati estimate averaged over the
adjacent endpoint energies. The second is the cut estimate retaining only the wrapped noise.
The entropy identities are the still-separate polar reduction and de Bruijn obligations. -/
structure ToricBlockHeat (W : WienerChannelData) (n : ℕ) (P : ℝ) where
  cutFisher : Fin (n - 1) → ℝ → ℝ
  wrappedFisher : ℝ → ℝ
  cut_integrable : ∀ k {t : ℝ}, 0 < t → IntervalIntegrable (cutFisher k) volume 0 t
  wrapped_integrable : ∀ {t₀ t : ℝ}, 0 < t₀ → t₀ ≤ t → IntervalIntegrable wrappedFisher volume t₀ t
  zero_drift : (n : ℝ) * B_awgn P - Real.log (1 + (n : ℝ) * P) ≤ W.I_Gauss_n n P 0
  polar_entropy_balance : ∀ {t : ℝ}, 0 < t →
    W.I_Gauss_n n P 0 - W.I_Gauss_n n P t =
      (1 / 2 : ℝ) * ∑ k, ∫ v in (0 : ℝ)..t, cutFisher k v
  wrapped_entropy_balance : ∀ {t₀ t : ℝ}, 0 < t₀ → t₀ ≤ t →
    W.h_W t - W.h_W t₀ = (1 / 2 : ℝ) * ∫ v in t₀..t, wrappedFisher v
  cut_riccati : ∀ k {v : ℝ}, 0 < v → cutFisher k v ≤ P * psiAvg (P * v)
  cut_wrapped : ∀ k {v : ℝ}, 0 < v → cutFisher k v ≤ wrappedFisher v

namespace ToricBlockHeat

private theorem scaled_psi_intervalIntegrable {P t : ℝ} (hP : 0 < P) (ht : 0 < t) :
    IntervalIntegrable (fun v => P * psiAvg (P * v)) volume 0 t := by
  have hψ : IntervalIntegrable psiAvg volume 0 (P * t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (mul_nonneg hP.le ht.le)).mpr
      (integrableOn_psiAvg_Ioc (mul_pos hP ht))
  simpa [hP.ne'] using (hψ.comp_mul_left (c := P)).const_mul P

private theorem half_integral_scaled_psi {P t : ℝ} (hP : 0 < P) (ht : 0 < t) :
    (1 / 2 : ℝ) * (∫ v in (0 : ℝ)..t, P * psiAvg (P * v)) = Psi_fun (P * t) := by
  rw [intervalIntegral.integral_const_mul]
  change (1 / 2 : ℝ) * (P • (∫ v in (0 : ℝ)..t, psiAvg (P * v))) = _
  rw [intervalIntegral.smul_integral_comp_mul_left, mul_zero,
    intervalIntegral.integral_of_le (mul_nonneg hP.le ht.le)]
  rfl

private theorem half_integral_cut_le_psi {W : WienerChannelData} {n : ℕ} {P t : ℝ}
    (H : ToricBlockHeat W n P) (hP : 0 < P) (ht : 0 < t) (k : Fin (n - 1)) :
    (1 / 2 : ℝ) * (∫ v in (0 : ℝ)..t, H.cutFisher k v) ≤ Psi_fun (P * t) := by
  rw [← half_integral_scaled_psi hP ht]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact intervalIntegral.integral_mono_on_of_le_Ioo ht.le (H.cut_integrable k ht)
    (scaled_psi_intervalIntegrable hP ht) (fun _ hv => H.cut_riccati k hv.1)

private theorem half_integral_cut_tail {W : WienerChannelData} {n : ℕ} {P t₀ t : ℝ}
    (H : ToricBlockHeat W n P) (ht₀ : 0 < t₀) (horder : t₀ ≤ t) (k : Fin (n - 1)) :
    (1 / 2 : ℝ) * (∫ v in t₀..t, H.cutFisher k v) ≤ W.h_W t - W.h_W t₀ := by
  rw [H.wrapped_entropy_balance ht₀ horder]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact intervalIntegral.integral_mono_on horder
    ((H.cut_integrable k ht₀).symm.trans (H.cut_integrable k (ht₀.trans_le horder)))
    (H.wrapped_integrable ht₀ horder) (fun _ hv => H.cut_wrapped k (ht₀.trans_le hv.1))

/-- Integrate the Riccati bound up to `t₀` and the wrapped-noise bound from `t₀` to `t`. -/
theorem split_psi {W : WienerChannelData} {n : ℕ} {P t₀ t : ℝ}
    (H : ToricBlockHeat W n P) (hn : 1 ≤ n) (hP : 0 < P) (ht₀ : 0 < t₀) (horder : t₀ ≤ t) :
    (n : ℝ) * B_awgn P - Real.log (1 + (n : ℝ) * P) -
      ((n : ℝ) - 1) * (Psi_fun (P * t₀) + W.h_W t - W.h_W t₀) ≤ W.I_Gauss_n n P t := by
  have ht := ht₀.trans_le horder
  have hcut (k : Fin (n - 1)) : (1 / 2 : ℝ) * (∫ v in (0 : ℝ)..t, H.cutFisher k v) ≤
      Psi_fun (P * t₀) + W.h_W t - W.h_W t₀ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (H.cut_integrable k ht₀)
      ((H.cut_integrable k ht₀).symm.trans (H.cut_integrable k ht)), mul_add]
    linarith [H.half_integral_cut_le_psi hP ht₀ k, H.half_integral_cut_tail ht₀ horder k]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hcut k)
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub hn, Nat.cast_one, ← H.polar_entropy_balance ht] at hsum
  linarith [H.zero_drift]

/-- The unsplit finite-block `Ψ` bound. -/
theorem psi {W : WienerChannelData} {n : ℕ} {P t : ℝ}
    (H : ToricBlockHeat W n P) (hn : 1 ≤ n) (hP : 0 < P) (ht : 0 < t) :
    (n : ℝ) * B_awgn P - Real.log (1 + (n : ℝ) * P) - ((n : ℝ) - 1) * Psi_fun (P * t) ≤
      W.I_Gauss_n n P t := by
  simpa only [add_sub_cancel_right] using H.split_psi hn hP ht (le_refl t)

/-- Replace the `Ψ` penalty by its closed-form upper bound `Φ_Ric` in the heat split. -/
theorem split_phi {W : WienerChannelData} {n : ℕ} {P t₀ t : ℝ}
    (H : ToricBlockHeat W n P) (hn : 1 ≤ n) (hP : 0 < P) (ht₀ : 0 < t₀) (horder : t₀ ≤ t) :
    (n : ℝ) * B_awgn P - Real.log (1 + (n : ℝ) * P) -
      ((n : ℝ) - 1) * (phiRic (P * t₀) + W.h_W t - W.h_W t₀) ≤ W.I_Gauss_n n P t := by
  refine le_trans ?_ (H.split_psi hn hP ht₀ horder)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  gcongr
  exact Psi_fun_le_phiRic (mul_pos hP ht₀)

/-- The unsplit finite-block closed-form bound. -/
theorem phi {W : WienerChannelData} {n : ℕ} {P t : ℝ}
    (H : ToricBlockHeat W n P) (hn : 1 ≤ n) (hP : 0 < P) (ht : 0 < t) :
    (n : ℝ) * B_awgn P - Real.log (1 + (n : ℝ) * P) - ((n : ℝ) - 1) * phiRic (P * t) ≤
      W.I_Gauss_n n P t := by
  simpa only [add_sub_cancel_right] using H.split_phi hn hP ht (le_refl t)

end ToricBlockHeat
end InfoTheory.PaperProofs.WienerPhaseNoiseSubBitGap
