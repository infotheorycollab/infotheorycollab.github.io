import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryProfileDerivative
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryWidthComparison
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthGaussianContrastSlope

/-! # Uniform derivative bound for the stationary binary weight -/

open Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- The endpoint-stationary weight has a uniformly bounded width derivative
on a compact interval of strictly positive widths. -/
theorem centered_poisson_binary_stationary_weight_slope_bound {a₀ A D : ℝ}
    (ha₀ : 0 < a₀) (haA : a₀ ≤ A) (hD : 0 ≤ D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {a b p' : ℝ} {p : ℝ → ℝ}, a ∈ Icc a₀ A →
      2 * A + 2 ≤ b → p a ∈ Icc (1 / 4 : ℝ) (3 / 4) → |p a - 1 / 2| ≤ D / b →
      HasDerivAt p p' a → (∀ᶠ x in 𝓝 a, centeredPoissonBinaryEndpointDifference b x (p x) = 0) →
      |p'| ≤ M := by
  have hA := ha₀.le.trans haA
  let W := fun x : ℝ × ℝ => deriv (fun u => symBinaryGaussDiv u x.2) x.1
  let S := fun x : ℝ × ℝ => deriv (symBinaryGaussDiv x.1) x.2
  let Q := Icc a₀ A ×ˢ Icc (-A) A
  let J := fun q => |W q| + |S q|
  have hJ : ContinuousOn J Q := by
    intro q hq
    have hw : ContinuousAt W q := symBinaryGaussDiv_width_slope_continuousAt (ha₀.trans_le hq.1.1)
    have hs : ContinuousAt S q := symBinaryGaussDiv_slope_joint_continuous.continuousAt
    exact (hw.abs.add hs.abs).continuousWithinAt
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQne : Q.Nonempty := ⟨(a₀, 0), ⟨le_rfl, haA⟩, ⟨by linarith only [hA], hA⟩⟩
  obtain ⟨q, hq, hqmax⟩ := hQ.exists_isMaxOn hQne hJ
  let L := J q
  have hL : 0 ≤ L := add_nonneg (abs_nonneg _) (abs_nonneg _)
  obtain ⟨Cw, hCw, hw⟩ := centered_poisson_binary_width_derivative_comparison ha₀ haA hD
  obtain ⟨Cs, Cv, hCs, _, hs⟩ := centered_poisson_binary_curve_comparison ha₀ haA hD
  let m := 2 * (1 - Real.exp (-(a₀ ^ 2) / 2))
  have hm : 0 < m := mul_pos (by norm_num)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith only [sq_pos_of_pos ha₀])))
  let M := (4 * L + 2 * Cw + 2 * Cs) / m
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨M, hM, fun {a b p' p} ha hb hp hpnear hdp hstat => ?_⟩
  have ha' : 0 < a := ha₀.trans_le ha.1
  have hb' : 0 < b := by linarith only [hb, hA]
  have hb₁ : 1 ≤ b := by linarith only [hb, hA]
  have hp₀ : 0 < p a := by linarith only [hp.1]
  have hp₁ : p a < 1 := by linarith only [hp.2]
  let P := 2 * b * a + a ^ 2
  let f := centeredBinaryTestingDiv b
  let w := fun x => deriv (fun v => f v (p a) x) a
  let s := deriv (f a (p a))
  let E := centeredPoissonBinaryEndpointDifference b a
  have hEq := centeredBinaryEndpointDifference_hasDerivAt_path hb' ha' hp₀ hp₁ hdp
  have hZ := (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq hstat
  have hEq' : w a - w (-a) + s a + s (-a) + p' * deriv E (p a) = 0 := hEq.unique hZ
  have hG (t : ℝ) (ht : |t| ≤ a) : |W (a, t)| + |S (a, t)| ≤ L :=
    hqmax (show (a, t) ∈ Q from ⟨ha, abs_le.mp (ht.trans ha.2)⟩)
  have hWB (t : ℝ) (ht : |t| ≤ a) : |w t| ≤ L + Cw := by
    have hg := (le_add_of_nonneg_right (abs_nonneg (S (a, t)))).trans (hG t ht)
    have he := hw ha hb hp hpnear ht
    change |w t - W (a, t)| ≤ Cw / b at he
    rw [show w t = W (a, t) + (w t - W (a, t)) by ring]
    exact (abs_add_le _ _).trans (add_le_add hg (he.trans (div_le_self hCw hb₁)))
  have hSB (t : ℝ) (ht : |t| ≤ a) : |s t| ≤ L + Cs := by
    have hg := (le_add_of_nonneg_left (abs_nonneg (W (a, t)))).trans (hG t ht)
    have he := (hs ha hb hp hpnear t (abs_le.mp ht)).1
    change |s t - S (a, t)| ≤ Cs / b at he
    rw [show s t = S (a, t) + (s t - S (a, t)) by ring]
    exact (abs_add_le _ _).trans (add_le_add hg (he.trans (div_le_self hCs hb₁)))
  have hu : |a| ≤ a := (abs_of_pos ha').le
  have hl : |-a| ≤ a := by simpa only [abs_neg] using hu
  have hF : |p' * deriv E (p a)| ≤ 4 * L + 2 * Cw + 2 * Cs := by
    rw [show p' * deriv E (p a) = -(w a - w (-a) + s a + s (-a)) by linarith only [hEq'], abs_neg]
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add (hWB a hu) (hWB (-a) hl))) (hSB a hu)))
      (hSB (-a) hl))).trans_eq (by ring)
  have hP : 0 < P := by unfold P; positivity
  have hEqA : b ^ 2 + P = (b + a) ^ 2 := by unfold P; ring
  have hEd := (hasDerivAt_poisson_binary_endpoint_difference (sq_pos_of_pos hb') hP
    (show p a ∈ Ioo (1 / 8 : ℝ) (7 / 8) from ⟨by linarith only [hp.1], by linarith only [hp.2]⟩)).deriv
  simp only [hEqA] at hEd
  change deriv E (p a) = _ at hEd
  have hm' : m ≤ |deriv E (p a)| := by
    have hG := (centered_poisson_binary_gram_ge ha' hb' hp.1 hp.2).2
    have hmono : m ≤ 2 * (1 - Real.exp (-(a ^ 2) / 2)) := by
      unfold m
      have hpow := pow_le_pow_left₀ ha₀.le ha.1 2
      have h := Real.exp_le_exp.mpr (show -(a ^ 2) / 2 ≤ -(a₀ ^ 2) / 2 by linarith only [hpow])
      linarith only [h]
    rw [hEd, abs_neg]
    simp only [twoPointQ, hEqA]
    exact (hmono.trans hG).trans (le_abs_self _)
  rw [abs_mul] at hF
  exact (le_div_iff₀ hm).2 ((mul_le_mul_of_nonneg_left hm' (abs_nonneg _)).trans hF)

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.centered_poisson_binary_stationary_weight_slope_bound
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
