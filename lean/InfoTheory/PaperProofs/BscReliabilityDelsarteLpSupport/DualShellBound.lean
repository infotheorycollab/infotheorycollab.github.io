import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SalmonConditional
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.BinomialEntropyBounds

/-! # Uniform weighted-shell bound for hard-distance Delsarte certificates -/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

private theorem log2_binomWeight_lower {n : ℕ} (hn : 0 < n) (i : Fin (n + 1)) :
    (n : ℝ) * (h2 ((i.1 : ℝ) / (n : ℝ)) - 1) - log2 ((n : ℝ) + 1) ≤
      log2 (binomWeight n i.1) := by
  have hi : i.1 ≤ n := Nat.le_of_lt_succ i.2
  have hchoose : 0 < (n.choose i.1 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hi)
  have hLog := log2_choose_lower hn hi
  rw [binomWeight, log2_div hchoose.ne' (by positivity), log2_pow, log2_two, mul_one]
  linarith only [hLog]

/-- Use the Chernoff estimate up to the inverse-rate distance and use the full
binomial norm for the remaining positive sub-cutoff shells. -/
theorem hard_dual_shell_ratio_le {n : ℕ} (hn : 0 < n) (H : SalmonHypothesisH1)
    {z r d : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hqd : qParam z ≤ H.dInv r) (hrd : H.dInv r ≤ d) (hd : d < 1 / 2)
    (hW : ∀ σ : ℝ, 0 ≤ σ → H.W r σ ≤
      Real.log (Real.cosh σ + (1 - 2 * H.dInv r) * Real.sinh σ))
    (c : Fin (n + 1) → ℝ) (hc0 : c 0 = 1) (hc : ∀ j, 0 ≤ c j)
    (i : Fin (n + 1)) (hi0 : 0 < i.1) (hid : (i.1 : ℝ) < (n : ℝ) * d) :
    let g : Fin (n + 1) → ℝ := fun u => ∑ j, c j * krawtchoukNorm n j.1 u.1
    let L : ℝ := ∑ u, binomWeight n u.1 * |g u|
    0 < L → (1 / (n : ℝ)) * log2 (g 0 / L) ≤ r →
    |g i| / z ^ i.1 ≤ ((n : ℝ) + 1) * L * (2 : ℝ) ^ ((n : ℝ) * Gz z d) := by
  intro g L hL hRate
  let x : ℝ := (i.1 : ℝ) / (n : ℝ)
  let a := H.dInv r
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx0 : 0 < x := div_pos (Nat.cast_pos.mpr hi0) hn'
  have hxd : x < d := (div_lt_iff₀ hn').mpr (by linarith)
  have ha1 : a < 1 / 2 := (H.dInv_mem r hr0 hr1).2
  have hw : 0 < binomWeight n i.1 :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ i.2))) (by positivity)
  have hzpow : 0 < z ^ i.1 := pow_pos hz0 _
  have hnx : (n : ℝ) * x = i.1 := by dsimp [x]; field_simp
  have hBinom := log2_binomWeight_lower hn i
  change (n : ℝ) * (h2 x - 1) - log2 ((n : ℝ) + 1) ≤ log2 (binomWeight n i.1) at hBinom
  by_cases hg : g i = 0
  · rw [hg, abs_zero, zero_div]
    positivity
  have hAbs : 0 < |g i| := abs_pos.mpr hg
  have hExp : log2 (binomWeight n i.1 * |g i|) + (n : ℝ) *
      (1 - h2 x + bParam z * x) ≤ log2 L + (n : ℝ) * Gz z d := by
    have hMono := (Gz_strictMonoOn_right hz0 hz1).monotoneOn
    by_cases hx : x < a
    · let σ := (1 / 2) * Real.log (((1 - x) * a) / (x * (1 - a)))
      have hOpt := bern_chernoff_exact hx0 hx.le ha1
      change 0 ≤ σ ∧ Real.log (Real.cosh σ + (1 - 2 * a) * Real.sinh σ) -
        σ * (1 - 2 * x) = -D2 x a * Real.log 2 at hOpt
      have hFourier : binomWeight n i.1 * |g i| ≤ L * Real.exp
          ((n : ℝ) * (H.W r σ - σ * (1 - 2 * (i.1 : ℝ) / (n : ℝ)))) :=
        fourier_extraction_bound H hn hr0 hr1 c hc0 hc hL hRate (σ := σ) hOpt.1 i
      have hFrequency : 1 - 2 * (i.1 : ℝ) / (n : ℝ) = 1 - 2 * x := by
        dsimp only [x]
        rw [mul_div_assoc]
      rw [hFrequency] at hFourier
      have hPotential := hW σ hOpt.1
      change H.W r σ ≤ Real.log (Real.cosh σ + (1 - 2 * a) * Real.sinh σ) at hPotential
      have hComparison : H.W r σ - σ * (1 - 2 * x) ≤ -D2 x a * Real.log 2 :=
        (sub_le_sub_right hPotential _).trans_eq hOpt.2
      have hReal := hFourier.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hComparison hn'.le)) hL.le)
      have hLog := log2_le_log2 (mul_pos hw hAbs) hReal
      rw [log2_mul hL.ne' (Real.exp_pos _).ne'] at hLog
      have hlogExp : log2 (Real.exp ((n : ℝ) * (-D2 x a * Real.log 2))) =
          -(n : ℝ) * D2 x a := by
        unfold log2
        rw [Real.log_exp]
        field_simp [log2_pos_log2.ne']
      rw [hlogExp] at hLog
      have hShell := dual_shell_ratio_le_Gz hz0 hz1 hx0 hx ha1 hqd
      have haD := hMono ⟨hqd, ha1.le⟩ ⟨hqd.trans hrd, hd.le⟩ hrd
      nlinarith only [hLog, mul_le_mul_of_nonneg_left hShell hn'.le,
        mul_le_mul_of_nonneg_left haD hn'.le]
    · have hTerm : binomWeight n i.1 * |g i| ≤ L := by
        exact Finset.single_le_sum (s := Finset.univ)
          (f := fun u : Fin (n + 1) => binomWeight n u.1 * |g u|)
          (fun u _ => mul_nonneg (by unfold binomWeight; positivity) (abs_nonneg _))
          (Finset.mem_univ i)
      have hxq : qParam z ≤ x := hqd.trans (le_of_not_gt hx)
      have hG := hMono ⟨hxq, hxd.le.trans hd.le⟩ ⟨hxq.trans hxd.le, hd.le⟩ hxd.le
      change Gz z x ≤ Gz z d at hG
      have hxFormula : 1 - h2 x + bParam z * x = Gz z x := by unfold Gz; ring
      rw [hxFormula]
      exact add_le_add (log2_le_log2 (mul_pos hw hAbs) hTerm) (mul_le_mul_of_nonneg_left hG hn'.le)
  rw [log2_mul hw.ne' hAbs.ne'] at hExp
  have hRatio : log2 (|g i| / z ^ i.1) ≤ log2 (((n : ℝ) + 1) * L *
      (2 : ℝ) ^ ((n : ℝ) * Gz z d)) := by
    have hs : 0 < (n : ℝ) + 1 := by positivity
    have hpow : 0 < (2 : ℝ) ^ ((n : ℝ) * Gz z d) := Real.rpow_pos_of_pos (by norm_num) _
    rw [log2_div hAbs.ne' hzpow.ne', log2_pow, log2_mul (mul_pos hs hL).ne' hpow.ne',
      log2_mul hs.ne' hL.ne', log2_rpow (by norm_num), log2_two, mul_one]
    have hb : (n : ℝ) * (bParam z * x) = -(i.1 : ℝ) * log2 z := by
      rw [bParam, mul_comm (-log2 z) x, ← mul_assoc, hnx]
      ring
    nlinarith only [hExp, hBinom, hb]
  by_contra! h
  exact (not_lt_of_ge hRatio) (log2_lt_log2 (by positivity) h)

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  let axioms ← collectAxioms ``hard_dual_shell_ratio_le
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "hard_dual_shell_ratio_le depends on disallowed axioms: {extra}"
