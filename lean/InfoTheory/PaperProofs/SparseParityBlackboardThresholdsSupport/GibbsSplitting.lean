import InfoTheory.Bridge.MrsGerber
import InfoTheory.Bridge.CoverThomas
import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.FiniteLaw

/-! Lemma 3 (Appendix B): Convexity of `f(u) = ln 2 - h_e((1 - √u)/2)`,
Pinsker's inequality for finite/binary distributions, and the chain-rule
correlation bound for Gibbs-tilted distributions on `A × A`. -/

open Finset Real InfoTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.SparseParityBlackboardThresholds

noncomputable section

/-! ### Part 1: Properties of `gibbsF` and its inverse `gibbsFInv` (Lemma 3(1)) -/

/-- `f(u) = ln 2 - h_e((1 - √u)/2)` on `[0, 1]`. -/
def gibbsF (u : ℝ) : ℝ := log 2 - binaryEntropyNats ((1 - Real.sqrt u) / 2)

/-- Explicit inverse `f⁻¹(y) = (1 - 2 H₂⁻¹(1 - y / ln 2))²` on `[0, ln 2]`. -/
def gibbsFInv (y : ℝ) : ℝ := (1 - 2 * invBinaryEntropy (1 - y / log 2)) ^ 2

@[simp] theorem gibbsF_zero : gibbsF 0 = 0 := by
  unfold gibbsF binaryEntropyNats
  simp only [Real.sqrt_zero, sub_zero]
  norm_num
  rw [Real.log_div one_ne_zero (by norm_num), Real.log_one]; ring

@[simp] theorem gibbsF_one : gibbsF 1 = log 2 := by
  unfold gibbsF binaryEntropyNats
  simp

private theorem binaryEntropyNats_eq_bits {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    binaryEntropyNats p = log 2 * binaryEntropy p := by
  have h (x : ℝ) (hx : 0 ≤ x) : -x * log x = log 2 * negPLogP x := by
    rcases hx.eq_or_lt with he | hpos
    · simp [← he, negPLogP]
    · rw [negPLogP, if_neg hpos.not_ge]
      unfold log2
      field_simp [(log_pos (by norm_num : (1 : ℝ) < 2)).ne']
      <;> ring
  unfold binaryEntropyNats binaryEntropy
  rw [sub_eq_add_neg, ← neg_mul, h p hp.1, h (1 - p) (sub_nonneg.mpr hp.2), mul_add]

theorem gibbsF_eq_bits {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    gibbsF u = log 2 * (1 - binaryEntropy ((1 - Real.sqrt u) / 2)) := by
  have hsq : Real.sqrt u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg u, Real.sqrt_le_one.mpr hu.2⟩
  unfold gibbsF
  rw [binaryEntropyNats_eq_bits ⟨by linarith [hsq.2], by linarith [hsq.1]⟩]
  ring

theorem gibbsF_strictMonoOn : StrictMonoOn gibbsF (Set.Icc 0 1) := by
  intro u hu v hv huv
  rw [gibbsF_eq_bits hu, gibbsF_eq_bits hv]
  have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hsq : Real.sqrt u < Real.sqrt v := Real.sqrt_lt_sqrt hu.1 huv
  have hpv : (1 - Real.sqrt v) / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [Real.sqrt_le_one.mpr hv.2], by linarith [Real.sqrt_nonneg v]⟩
  have hpu : (1 - Real.sqrt u) / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [Real.sqrt_le_one.mpr hu.2], by linarith [Real.sqrt_nonneg u]⟩
  have hH : binaryEntropy ((1 - Real.sqrt v) / 2) < binaryEntropy ((1 - Real.sqrt u) / 2) :=
    Bridge.binaryEntropy_strictMonoOn hpv hpu (by linarith)
  nlinarith

theorem gibbsF_continuousOn : ContinuousOn gibbsF (Set.Icc 0 1) := by
  have heq : Set.EqOn gibbsF (fun u => log 2 * (1 - binaryEntropy ((1 - Real.sqrt u) / 2))) (Set.Icc 0 1) :=
    fun u hu => gibbsF_eq_bits hu
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_const.mul (continuousOn_const.sub ?_)
  refine Bridge.binaryEntropy_continuousOn.comp
    ((continuousOn_const.sub continuous_sqrt.continuousOn).div_const 2) ?_
  intro u hu
  exact ⟨by linarith [Real.sqrt_le_one.mpr hu.2], by linarith [Real.sqrt_nonneg u]⟩

theorem gibbsFInv_gibbsF {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    gibbsFInv (gibbsF u) = u := by
  rw [gibbsF_eq_bits hu]
  unfold gibbsFInv
  have hlog2 : log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [mul_div_cancel_left₀ _ hlog2, sub_sub_cancel]
  have hp0 : 0 ≤ (1 - Real.sqrt u) / 2 := by linarith [Real.sqrt_le_one.mpr hu.2]
  have hp1 : (1 - Real.sqrt u) / 2 ≤ 1 / 2 := by linarith [Real.sqrt_nonneg u]
  rw [Bridge.invBinaryEntropy_binaryEntropy hp0 hp1]
  have h1 : 1 - 2 * ((1 - Real.sqrt u) / 2) = Real.sqrt u := by ring
  rw [h1, Real.sq_sqrt hu.1]

theorem gibbsF_gibbsFInv {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) (log 2)) :
    gibbsF (gibbsFInv y) = y := by
  have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
  have h1y0 : 0 ≤ 1 - y / log 2 := by rw [sub_nonneg, div_le_one hlog2]; exact hy.2
  have h1y1 : 1 - y / log 2 ≤ 1 := by linarith [div_nonneg hy.1 hlog2.le]
  have hinv := Bridge.invBinaryEntropy_mem_Icc h1y0 h1y1
  have hmu0 : 0 ≤ 1 - 2 * invBinaryEntropy (1 - y / log 2) := by linarith [hinv.2]
  have hmu1 : 1 - 2 * invBinaryEntropy (1 - y / log 2) ≤ 1 := by linarith [hinv.1]
  have hu : gibbsFInv y ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by unfold gibbsFInv; nlinarith⟩
  rw [gibbsF_eq_bits hu]
  unfold gibbsFInv
  rw [Real.sqrt_sq hmu0]
  have harg : (1 - (1 - 2 * invBinaryEntropy (1 - y / log 2))) / 2 =
      invBinaryEntropy (1 - y / log 2) := by ring
  rw [harg, Bridge.binaryEntropy_invBinaryEntropy h1y0 h1y1]
  field_simp [hlog2.ne']; ring

theorem gibbsFInv_continuousOn : ContinuousOn gibbsFInv (Set.Icc 0 (log 2)) := by
  unfold gibbsFInv
  have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
  refine (ContinuousOn.sub continuousOn_const (continuousOn_const.mul ?_)).pow 2
  refine Bridge.invBinaryEntropy_continuousOn.comp
    (continuousOn_const.sub (continuousOn_id.div_const (log 2))) ?_
  intro y hy
  exact ⟨by rw [sub_nonneg, div_le_one hlog2]; exact hy.2, by linarith [div_nonneg hy.1 hlog2.le]⟩

theorem gibbsFInv_mono : MonotoneOn gibbsFInv (Set.Icc 0 (log 2)) := by
  intro y₁ hy₁ y₂ hy₂ hle
  by_contra! hgt
  have hu₁ : gibbsFInv y₁ ∈ Set.Icc (0 : ℝ) 1 := by
    have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
    have hinv := Bridge.invBinaryEntropy_mem_Icc (u := 1 - y₁ / log 2)
      (by rw [sub_nonneg, div_le_one hlog2]; exact hy₁.2)
      (by linarith [div_nonneg hy₁.1 hlog2.le])
    unfold gibbsFInv; exact ⟨sq_nonneg _, by nlinarith [hinv.1, hinv.2]⟩
  have hu₂ : gibbsFInv y₂ ∈ Set.Icc (0 : ℝ) 1 := by
    have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
    have hinv := Bridge.invBinaryEntropy_mem_Icc (u := 1 - y₂ / log 2)
      (by rw [sub_nonneg, div_le_one hlog2]; exact hy₂.2)
      (by linarith [div_nonneg hy₂.1 hlog2.le])
    unfold gibbsFInv; exact ⟨sq_nonneg _, by nlinarith [hinv.1, hinv.2]⟩
  have hlt := gibbsF_strictMonoOn hu₂ hu₁ hgt
  rw [gibbsF_gibbsFInv hy₁, gibbsF_gibbsFInv hy₂] at hlt
  linarith

/-- Derivative of `gibbsF` on `(0, 1)` is `log((1 + √u)/(1 - √u)) / (4 √u)`, which is
strictly increasing, proving `StrictConvexOn ℝ (Set.Icc 0 1) gibbsF` (Lemma 3(1)). -/
theorem gibbsF_strictConvexOn : StrictConvexOn ℝ (Set.Icc 0 1) gibbsF := by
  have hd : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt gibbsF (log ((1 + Real.sqrt u) / (1 - Real.sqrt u)) / (4 * Real.sqrt u)) u := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hsq0 : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
    have hsq1 : Real.sqrt u < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith [hu.2]
    have h1m : 0 < 1 - Real.sqrt u := by linarith
    have h1p : 0 < 1 + Real.sqrt u := by linarith
    have hd_sq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := Real.hasDerivAt_sqrt hu0.ne'
    have hp : HasDerivAt (fun x => (1 - Real.sqrt x) / 2) (-(1 / (4 * Real.sqrt u))) u :=
      (((hasDerivAt_const u (1 : ℝ)).sub hd_sq).div_const 2).congr_deriv
        (by field_simp [hsq0.ne']; ring)
    have hq : HasDerivAt (fun x => 1 - (1 - Real.sqrt x) / 2) (1 / (4 * Real.sqrt u)) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub hp).congr_deriv (by ring)
    have h1 := ((hp.mul (hp.log (div_pos h1m (by norm_num)).ne')).neg).sub
      (hq.mul (hq.log (by have : 1 - (1 - Real.sqrt u) / 2 = (1 + Real.sqrt u) / 2 := by ring
                          rw [this]; exact (div_pos h1p (by norm_num)).ne')))
    have htot := (hasDerivAt_const u (log 2)).sub h1
    have hgibbs_fn : gibbsF = fun x => log 2 - (-(((1 - Real.sqrt x) / 2) * log ((1 - Real.sqrt x) / 2)) -
        (1 - (1 - Real.sqrt x) / 2) * log (1 - (1 - Real.sqrt x) / 2)) := by
      ext x; unfold gibbsF binaryEntropyNats; ring
    rw [hgibbs_fn]
    refine htot.congr_deriv ?_
    have heq : 1 - (1 - Real.sqrt u) / 2 = (1 + Real.sqrt u) / 2 := by ring
    rw [heq, Real.log_div h1p.ne' h1m.ne', Real.log_div h1p.ne' (by norm_num),
      Real.log_div h1m.ne' (by norm_num)]
    field_simp [hsq0.ne', h1m.ne', h1p.ne']; ring
  -- Show t ↦ log((1+t)/(1-t)) / t is strictly increasing on (0, 1)
  have hslope_strict : StrictMonoOn (fun t : ℝ => log ((1 + t) / (1 - t)) / t) (Set.Ioo 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
    · refine (ContinuousOn.log ?_ ?_).div continuousOn_id (fun t ht => ht.1.ne')
      · exact (continuousOn_const.add continuousOn_id).div (continuousOn_const.sub continuousOn_id)
          (fun t ht => (sub_pos.mpr ht.2).ne')
      · intro t ht; exact (div_pos (by linarith [ht.1]) (by linarith [ht.2])).ne'
    · intro t ht
      rw [interior_Ioo] at ht
      have h1m : 0 < 1 - t := by linarith [ht.2]
      have h1p : 0 < 1 + t := by linarith [ht.1]
      have hd1 : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x))
          (((0 + 1) * (1 - t) - (1 + t) * (0 - 1)) / (1 - t) ^ 2) t :=
        ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).div
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)) h1m.ne'
      have hd_log : HasDerivAt (fun x : ℝ => log ((1 + x) / (1 - x)))
          ((((0 + 1) * (1 - t) - (1 + t) * (0 - 1)) / (1 - t) ^ 2) / ((1 + t) / (1 - t))) t :=
        hd1.log (div_pos h1p h1m).ne'
      have hd_q : HasDerivAt (fun x : ℝ => log ((1 + x) / (1 - x)) / x)
          (((((0 + 1) * (1 - t) - (1 + t) * (0 - 1)) / (1 - t) ^ 2 / ((1 + t) / (1 - t)) * t -
            log ((1 + t) / (1 - t)) * 1)) / t ^ 2) t :=
        hd_log.div (hasDerivAt_id t) ht.1.ne'
      rw [hd_q.deriv]
      -- Numerator is 2t/(1 - t^2) - log((1+t)/(1-t)) > 0 on (0, 1)
      have hnum_pos : log ((1 + t) / (1 - t)) < 2 * t / (1 - t ^ 2) := by
        -- d/dx [2x/(1-x^2) - log((1+x)/(1-x))] = 4x^2 / (1-x^2)^2 > 0 on (0, 1)
        have hcont : ContinuousOn (fun x : ℝ => 2 * x / (1 - x ^ 2) - log ((1 + x) / (1 - x))) (Set.Icc 0 t) := by
          have hc1 : ContinuousOn (fun x : ℝ => 2 * x / (1 - x ^ 2)) (Set.Icc 0 t) :=
            (continuousOn_const.mul continuousOn_id).div
              (continuousOn_const.sub (continuousOn_id.pow 2))
              (fun x hx => (show 0 < 1 - x ^ 2 by nlinarith [hx.1, hx.2, ht.2]).ne')
          have hc2 : ContinuousOn (fun x : ℝ => log ((1 + x) / (1 - x))) (Set.Icc 0 t) :=
            ContinuousOn.log
              ((continuousOn_const.add continuousOn_id).div (continuousOn_const.sub continuousOn_id)
                (fun x hx => (show 0 < 1 - x by linarith [hx.2, ht.2]).ne'))
              (fun x hx => (div_pos (by linarith [hx.1]) (by linarith [hx.2, ht.2])).ne')
          exact hc1.sub hc2
        have hsm : StrictMonoOn (fun x : ℝ => 2 * x / (1 - x ^ 2) - log ((1 + x) / (1 - x))) (Set.Icc 0 t) := by
          apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont
          intro x hx
          rw [interior_Icc] at hx
          have hx1m : 0 < 1 - x := by linarith [hx.2, ht.2]
          have hx1p : 0 < 1 + x := by linarith [hx.1]
          have hx12 : 0 < 1 - x ^ 2 := by nlinarith [hx1m, hx1p]
          have hda : HasDerivAt (fun y : ℝ => 2 * y / (1 - y ^ 2))
              ((2 * 1 * (1 - x ^ 2) - 2 * x * (0 - 2 * x ^ (2 - 1))) / (1 - x ^ 2) ^ 2) x :=
            ((hasDerivAt_id x).const_mul 2).div
              ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)) hx12.ne'
          have hdb : HasDerivAt (fun y : ℝ => log ((1 + y) / (1 - y)))
              (((0 + 1) * (1 - x) - (1 + x) * (0 - 1)) / (1 - x) ^ 2 / ((1 + x) / (1 - x))) x :=
            (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).div
              ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)) hx1m.ne').log (div_pos hx1p hx1m).ne'
          have hsub : HasDerivAt (fun y : ℝ => 2 * y / (1 - y ^ 2) - log ((1 + y) / (1 - y)))
              ((2 * 1 * (1 - x ^ 2) - 2 * x * (0 - 2 * x ^ (2 - 1))) / (1 - x ^ 2) ^ 2 -
                ((0 + 1) * (1 - x) - (1 + x) * (0 - 1)) / (1 - x) ^ 2 / ((1 + x) / (1 - x))) x :=
            hda.sub hdb
          rw [hsub.deriv]
          have hcalc : (2 * 1 * (1 - x ^ 2) - 2 * x * (0 - 2 * x ^ (2 - 1))) / (1 - x ^ 2) ^ 2 -
              ((0 + 1) * (1 - x) - (1 + x) * (0 - 1)) / (1 - x) ^ 2 / ((1 + x) / (1 - x)) =
              4 * x ^ 2 / (1 - x ^ 2) ^ 2 := by
            field_simp [hx1m.ne', hx1p.ne', hx12.ne']; ring
          rw [hcalc]
          exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos hx.1)) (sq_pos_of_pos hx12)
        have hval := hsm ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
        simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, zero_div, add_zero, div_one, log_one] at hval
        linarith
      have hcalc : (((0 + 1) * (1 - t) - (1 + t) * (0 - 1)) / (1 - t) ^ 2 / ((1 + t) / (1 - t)) * t -
          log ((1 + t) / (1 - t)) * 1) / t ^ 2 =
          (2 * t / (1 - t ^ 2) - log ((1 + t) / (1 - t))) / t ^ 2 := by
        have h12 : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith [h1m, h1p]
        field_simp [h1m.ne', h1p.ne', h12, ht.1.ne']; ring
      rw [hcalc]
      exact div_pos (by linarith) (sq_pos_of_pos ht.1)
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 1) gibbsF_continuousOn
  rw [interior_Icc]
  intro u hu v hv huv
  rw [(hd u hu).deriv, (hd v hv).deriv]
  have hsq_u : Real.sqrt u ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hu.1, by rw [Real.sqrt_lt' (by norm_num)]; linarith [hu.2]⟩
  have hsq_v : Real.sqrt v ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hv.1, by rw [Real.sqrt_lt' (by norm_num)]; linarith [hv.2]⟩
  have hlt := hslope_strict hsq_u hsq_v (Real.sqrt_lt_sqrt hu.1.le huv)
  have h1 : log ((1 + Real.sqrt u) / (1 - Real.sqrt u)) / (4 * Real.sqrt u) =
      (1 / 4 : ℝ) * (log ((1 + Real.sqrt u) / (1 - Real.sqrt u)) / Real.sqrt u) := by ring
  have h2 : log ((1 + Real.sqrt v) / (1 - Real.sqrt v)) / (4 * Real.sqrt v) =
      (1 / 4 : ℝ) * (log ((1 + Real.sqrt v) / (1 - Real.sqrt v)) / Real.sqrt v) := by ring
  linarith

/-! ### Part 2: Pinsker's inequality for binary and finite distributions -/

/-- Binary Pinsker inequality: `2 (p - q)² ≤ d_KL(p ‖ q)` for `p ∈ [0, 1]` and `q ∈ (0, 1)`. -/
theorem binary_pinsker {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    2 * (p - q) ^ 2 ≤ binaryDivergence p q := by
  let g (t : ℝ) : ℝ := binaryDivergence t q - 2 * (t - q) ^ 2
  have hgq : g q = 0 := by
    unfold g binaryDivergence
    rw [div_self hq.1.ne', div_self (sub_pos.mpr hq.2).ne', log_one, sub_self]; ring
  have hd_g : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g (log (t / q) - log ((1 - t) / (1 - q)) - 4 * (t - q)) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have hq0 : 0 < q := hq.1
    have hq1 : 0 < 1 - q := by linarith [hq.2]
    have h1 : HasDerivAt (fun x => x * log (x / q)) (log (t / q) + 1) t :=
      ((hasDerivAt_id t).mul (((hasDerivAt_id t).div_const q).log (div_pos ht0 hq0).ne')).congr_deriv
        (by simp only [id_eq]; field_simp [ht0.ne', hq0.ne'])
    have h2 : HasDerivAt (fun x => (1 - x) * log ((1 - x) / (1 - q)))
        (-(log ((1 - t) / (1 - q)) + 1)) t := by
      have hs : HasDerivAt (fun x => 1 - x) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have hl := (hs.div_const (1 - q)).log (div_pos ht1 hq1).ne'
      exact (hs.mul hl).congr_deriv (by field_simp [ht1.ne', hq1.ne']; ring)
    have h3 : HasDerivAt (fun x => 2 * (x - q) ^ 2) (4 * (t - q)) t :=
      ((((hasDerivAt_id t).sub_const q).pow 2).const_mul 2).congr_deriv (by simp only [id_eq]; ring)
    show HasDerivAt (fun x => x * log (x / q) + (1 - x) * log ((1 - x) / (1 - q)) - 2 * (x - q) ^ 2) _ t
    exact ((h1.add h2).sub h3).congr_deriv (by ring)
  -- g' is nondecreasing on (0, 1) since g''(t) = 1/t + 1/(1-t) - 4 = (1 - 2t)^2 / (t(1-t)) ≥ 0
  have hg'_mono : MonotoneOn (fun t => log (t / q) - log ((1 - t) / (1 - q)) - 4 * (t - q)) (Set.Ioo 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    · have hc1 : ContinuousOn (fun t : ℝ => log (t / q)) (Set.Ioo 0 1) :=
        ContinuousOn.log (continuousOn_id.div_const q) (fun t ht => (div_pos ht.1 hq.1).ne')
      have hc2 : ContinuousOn (fun t : ℝ => log ((1 - t) / (1 - q))) (Set.Ioo 0 1) :=
        ContinuousOn.log ((continuousOn_const.sub continuousOn_id).div_const (1 - q))
          (fun t ht => (div_pos (sub_pos.mpr ht.2) (sub_pos.mpr hq.2)).ne')
      have hc3 : ContinuousOn (fun t : ℝ => 4 * (t - q)) (Set.Ioo 0 1) :=
        continuousOn_const.mul (continuousOn_id.sub continuousOn_const)
      exact (hc1.sub hc2).sub hc3
    · intro t ht
      rw [interior_Ioo] at ht
      have h1 : HasDerivAt (fun x : ℝ => log (x / q)) (1 / q / (t / q)) t :=
        ((hasDerivAt_id t).div_const q).log (div_pos ht.1 hq.1).ne'
      have h2 : HasDerivAt (fun x : ℝ => log ((1 - x) / (1 - q))) ((0 - 1) / (1 - q) / ((1 - t) / (1 - q))) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).div_const (1 - q)).log
          (div_pos (sub_pos.mpr ht.2) (sub_pos.mpr hq.2)).ne'
      have h3 : HasDerivAt (fun x : ℝ => 4 * (x - q)) (4 * 1) t :=
        ((hasDerivAt_id t).sub_const q).const_mul 4
      exact ((h1.sub h2).sub h3).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      have ht0 : 0 < t := ht.1
      have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
      have h1 : HasDerivAt (fun x : ℝ => log (x / q)) (1 / q / (t / q)) t :=
        ((hasDerivAt_id t).div_const q).log (div_pos ht0 hq.1).ne'
      have h2 : HasDerivAt (fun x : ℝ => log ((1 - x) / (1 - q))) ((0 - 1) / (1 - q) / ((1 - t) / (1 - q))) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).div_const (1 - q)).log
          (div_pos ht1 (sub_pos.mpr hq.2)).ne'
      have h3 : HasDerivAt (fun x : ℝ => 4 * (x - q)) (4 * 1) t :=
        ((hasDerivAt_id t).sub_const q).const_mul 4
      have htot : HasDerivAt (fun x : ℝ => log (x / q) - log ((1 - x) / (1 - q)) - 4 * (x - q))
          (1 / q / (t / q) - (0 - 1) / (1 - q) / ((1 - t) / (1 - q)) - 4 * 1) t :=
        (h1.sub h2).sub h3
      rw [htot.deriv]
      have hcalc : 1 / q / (t / q) - (0 - 1) / (1 - q) / ((1 - t) / (1 - q)) - 4 * 1 =
          (1 - 2 * t) ^ 2 / (t * (1 - t)) := by
        field_simp [ht0.ne', ht1.ne', hq.1.ne', (show 1 - q ≠ 0 by linarith [hq.2])]; ring
      rw [hcalc]; positivity
  have hg'_q : log (q / q) - log ((1 - q) / (1 - q)) - 4 * (q - q) = 0 := by
    rw [div_self hq.1.ne', div_self (sub_pos.mpr hq.2).ne', log_one, sub_self]; ring
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    have heq : Set.EqOn g (fun t => -binaryEntropyNats t - t * log q - (1 - t) * log (1 - q) - 2 * (t - q) ^ 2)
        (Set.Icc 0 1) := by
      intro t _
      unfold g binaryDivergence binaryEntropyNats
      have h1 (a b : ℝ) (hb : 0 < b) : a * log (a / b) = a * log a - a * log b := by
        by_cases h0 : a = 0
        · simp [h0]
        · rw [Real.log_div h0 hb.ne', mul_sub]
      rw [h1 t q hq.1, h1 (1 - t) (1 - q) (by linarith [hq.2])]; ring
    refine ContinuousOn.congr ?_ heq
    have he2 : Set.EqOn binaryEntropyNats (fun t => log 2 * binaryEntropy t) (Set.Icc 0 1) :=
      fun t ht => binaryEntropyNats_eq_bits ht
    have hcontH : ContinuousOn binaryEntropyNats (Set.Icc 0 1) :=
      (continuousOn_const.mul Bridge.binaryEntropy_continuousOn).congr he2
    exact (((hcontH.neg.sub (continuousOn_id.mul continuousOn_const)).sub
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)).sub
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)))
  have hge0 : 0 ≤ g p := by
    rw [← hgq]
    rcases le_total q p with hqp | hpq
    · have hmono : MonotoneOn g (Set.Icc q p) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hg_cont.mono (fun t ht => ⟨hq.1.le.trans ht.1, ht.2.trans hp.2⟩))
        · intro t ht; rw [interior_Icc] at ht
          exact (hd_g t ⟨hq.1.trans ht.1, ht.2.trans_le hp.2⟩).differentiableAt.differentiableWithinAt
        · intro t ht; rw [interior_Icc] at ht
          have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq.1.trans ht.1, ht.2.trans_le hp.2⟩
          rw [(hd_g t ht').deriv, ← hg'_q]
          exact hg'_mono hq ht' ht.1.le
      exact hmono ⟨le_rfl, hqp⟩ ⟨hqp, le_rfl⟩ hqp
    · have hanti : AntitoneOn g (Set.Icc p q) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hg_cont.mono (fun t ht => ⟨hp.1.trans ht.1, ht.2.trans hq.2.le⟩))
        · intro t ht; rw [interior_Icc] at ht
          exact (hd_g t ⟨hp.1.trans_lt ht.1, ht.2.trans hq.2⟩).differentiableAt.differentiableWithinAt
        · intro t ht; rw [interior_Icc] at ht
          have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1.trans_lt ht.1, ht.2.trans hq.2⟩
          rw [(hd_g t ht').deriv, ← hg'_q]
          exact hg'_mono ht' hq ht.2.le
      exact hanti ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq
  dsimp [g] at hge0; linarith

/-- General finite Pinsker inequality in nats:
`(∑ x, |P x - Q x|)² ≤ 2 * finiteDivergence P Q` whenever `P ≪ Q`. -/
theorem finite_pinsker {α : Type*} [Fintype α] (P Q : ProbDist α) (hac : AbsCont P Q) :
    (∑ x : α, |P.pmf x - Q.pmf x|) ^ 2 ≤ 2 * finiteDivergence P.pmf Q.pmf := by
  classical
  let E : α → Bool := fun x => decide (Q.pmf x ≤ P.pmf x)
  let p : ℝ := (P.map E).pmf true
  let q : ℝ := (Q.map E).pmf true
  have hL1 : ∑ x : α, |P.pmf x - Q.pmf x| = 2 * (p - q) := by
    have hsplit (f : α → ℝ) :
        (∑ x : α, f x) = (∑ x ∈ univ.filter (fun x => E x = true), f x) +
          ∑ x ∈ univ.filter (fun x => E x = false), f x := by
      have hdisj : Disjoint (univ.filter (fun x => E x = true)) (univ.filter (fun x => E x = false)) := by
        rw [Finset.disjoint_filter]; intro x _ h1 h2; rw [h1] at h2; exact absurd h2 (by decide)
      have hunion : univ.filter (fun x => E x = true) ∪ univ.filter (fun x => E x = false) = univ := by
        ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]; cases E x <;> simp
      conv_lhs => rw [← hunion, Finset.sum_union hdisj]
    have hp_eq : p = ∑ x ∈ univ.filter (fun x => E x = true), P.pmf x := by
      dsimp only [p, ProbDist.map]; rw [sum_filter]
      exact sum_congr rfl fun x _ => by by_cases h : E x = true <;> simp [h]
    have hq_eq : q = ∑ x ∈ univ.filter (fun x => E x = true), Q.pmf x := by
      dsimp only [q, ProbDist.map]; rw [sum_filter]
      exact sum_congr rfl fun x _ => by by_cases h : E x = true <;> simp [h]
    have hpos_sum : ∑ x ∈ univ.filter (fun x => E x = true), |P.pmf x - Q.pmf x| = p - q := by
      have : ∀ x ∈ univ.filter (fun x => E x = true), |P.pmf x - Q.pmf x| = P.pmf x - Q.pmf x := by
        intro x hx; apply abs_of_nonneg
        have h := (mem_filter.mp hx).2; simp [E] at h; linarith
      rw [sum_congr rfl this, sum_sub_distrib, hp_eq, hq_eq]
    have hneg_sum : ∑ x ∈ univ.filter (fun x => E x = false), |P.pmf x - Q.pmf x| = p - q := by
      have : ∀ x ∈ univ.filter (fun x => E x = false), |P.pmf x - Q.pmf x| = Q.pmf x - P.pmf x := by
        intro x hx; rw [abs_sub_comm]; apply abs_of_nonneg
        have h := (mem_filter.mp hx).2; simp [E] at h; linarith
      rw [sum_congr rfl this, sum_sub_distrib]
      have hP1 := P.sum_one; rw [hsplit] at hP1
      have hQ1 := Q.sum_one; rw [hsplit] at hQ1
      linarith
    rw [hsplit, hpos_sum, hneg_sum]; ring
  rw [hL1]
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := (P.map E).sum_one; rw [Fintype.sum_bool] at h1
    exact ⟨(P.map E).nonneg true, by linarith [(P.map E).nonneg false]⟩
  have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := (Q.map E).sum_one; rw [Fintype.sum_bool] at h1
    exact ⟨(Q.map E).nonneg true, by linarith [(Q.map E).nonneg false]⟩
  have hd_dp : finiteDivergence (P.map E).pmf (Q.map E).pmf ≤ finiteDivergence P.pmf Q.pmf := by
    have hbits (R S : ProbDist α) : finiteDivergence R.pmf S.pmf = log 2 * klDivergence R S := by
      unfold finiteDivergence klDivergence; rw [mul_sum]; apply sum_congr rfl; intro x _
      by_cases h : R.pmf x = 0; · simp [h]
      · rw [if_neg (not_le.mpr (lt_of_le_of_ne (R.nonneg x) (Ne.symm h)))]
        unfold log2; field_simp [(log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    have hbits2 (R S : ProbDist Bool) : finiteDivergence R.pmf S.pmf = log 2 * klDivergence R S := by
      unfold finiteDivergence klDivergence; rw [mul_sum]; apply sum_congr rfl; intro x _
      by_cases h : R.pmf x = 0; · simp [h]
      · rw [if_neg (not_le.mpr (lt_of_le_of_ne (R.nonneg x) (Ne.symm h)))]
        unfold log2; field_simp [(log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    rw [hbits, hbits2]
    exact mul_le_mul_of_nonneg_left (Bridge.klDivergence_map_le E P Q hac) (log_nonneg (by norm_num))
  -- Handle boundary cases q = 0 or q = 1 (then p = q by AbsCont!)
  by_cases hq0 : q = 0
  · have hp0 : p = 0 := by
      have hQ0 : ∀ x, E x = true → Q.pmf x = 0 := by
        intro x hx
        have hle : Q.pmf x ≤ q := by
          have hq' : q = ∑ y ∈ univ.filter (fun y => E y = true), Q.pmf y := by
            dsimp only [q, ProbDist.map]; rw [sum_filter]
            exact sum_congr rfl fun y _ => by by_cases h : E y = true <;> simp [h]
          rw [hq']
          exact single_le_sum (fun y _ => Q.nonneg y) (mem_filter.mpr ⟨mem_univ _, hx⟩)
        exact le_antisymm (hq0 ▸ hle) (Q.nonneg x)
      have hp' : p = ∑ x ∈ univ.filter (fun x => E x = true), P.pmf x := by
        dsimp only [p, ProbDist.map]; rw [sum_filter]
        exact sum_congr rfl fun x _ => by by_cases h : E x = true <;> simp [h]
      rw [hp']
      exact Finset.sum_eq_zero fun x hx => hac x (hQ0 x (mem_filter.mp hx).2)
    rw [hp0, hq0, sub_self, mul_zero, zero_pow (by norm_num)]
    have hkl_nn : 0 ≤ klDivergence P Q := Bridge.klDivergence_nonneg P Q hac
    have hbits : finiteDivergence P.pmf Q.pmf = log 2 * klDivergence P Q := by
      unfold finiteDivergence klDivergence; rw [mul_sum]; apply sum_congr rfl; intro x _
      by_cases h : P.pmf x = 0; · simp [h]
      · rw [if_neg (not_le.mpr (lt_of_le_of_ne (P.nonneg x) (Ne.symm h)))]
        unfold log2; field_simp [(log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    rw [hbits]; exact mul_nonneg (by norm_num) (mul_nonneg (log_nonneg (by norm_num)) hkl_nn)
  by_cases hq1 : q = 1
  · have hp1 : p = 1 := by
      have hQ1 := (Q.map E).sum_one; rw [Fintype.sum_bool] at hQ1
      have hQf : (Q.map E).pmf false = 0 := by change q + (Q.map E).pmf false = 1 at hQ1; linarith
      have hQ0 : ∀ x, E x = false → Q.pmf x = 0 := by
        intro x hx
        have hle : Q.pmf x ≤ (Q.map E).pmf false := by
          have hqf' : (Q.map E).pmf false = ∑ y ∈ univ.filter (fun y => E y = false), Q.pmf y := by
            dsimp only [ProbDist.map]; rw [sum_filter]
            exact sum_congr rfl fun y _ => by by_cases h : E y = false <;> simp [h]
          rw [hqf']
          exact single_le_sum (fun y _ => Q.nonneg y) (mem_filter.mpr ⟨mem_univ _, hx⟩)
        exact le_antisymm (hQf ▸ hle) (Q.nonneg x)
      have hPf : (P.map E).pmf false = 0 := by
        have hpf' : (P.map E).pmf false = ∑ x ∈ univ.filter (fun x => E x = false), P.pmf x := by
          dsimp only [ProbDist.map]; rw [sum_filter]
          exact sum_congr rfl fun x _ => by by_cases h : E x = false <;> simp [h]
        rw [hpf']
        exact Finset.sum_eq_zero fun x hx => hac x (hQ0 x (mem_filter.mp hx).2)
      have hP1 := (P.map E).sum_one; rw [Fintype.sum_bool] at hP1
      change p + (P.map E).pmf false = 1 at hP1; linarith
    rw [hp1, hq1, sub_self, mul_zero, zero_pow (by norm_num)]
    have hkl_nn : 0 ≤ klDivergence P Q := Bridge.klDivergence_nonneg P Q hac
    have hbits : finiteDivergence P.pmf Q.pmf = log 2 * klDivergence P Q := by
      unfold finiteDivergence klDivergence; rw [mul_sum]; apply sum_congr rfl; intro x _
      by_cases h : P.pmf x = 0; · simp [h]
      · rw [if_neg (not_le.mpr (lt_of_le_of_ne (P.nonneg x) (Ne.symm h)))]
        unfold log2; field_simp [(log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    rw [hbits]; exact mul_nonneg (by norm_num) (mul_nonneg (log_nonneg (by norm_num)) hkl_nn)
  have hq_open : q ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hq_mem.1 (Ne.symm hq0), lt_of_le_of_ne hq_mem.2 hq1⟩
  have hbin_eq : finiteDivergence (P.map E).pmf (Q.map E).pmf = binaryDivergence p q := by
    have hP1 := (P.map E).sum_one; rw [Fintype.sum_bool] at hP1
    have hQ1 := (Q.map E).sum_one; rw [Fintype.sum_bool] at hQ1
    have hPf : (P.map E).pmf false = 1 - p := by change p + _ = 1 at hP1; linarith
    have hQf : (Q.map E).pmf false = 1 - q := by change q + _ = 1 at hQ1; linarith
    rw [finiteDivergence, Fintype.sum_bool, hPf, hQf]; rfl
  have hbp := binary_pinsker hp_mem hq_open
  rw [← hbin_eq] at hbp
  nlinarith [hbp, hd_dp]

/-- Binary covariance Pinsker bound: for any `law : ProbDist (Bool × Bool)`,
`|Cov_π(sign U, sign U')| ≤ √(2 * log 2 * mutualInfo law)`. -/
theorem binary_cov_le_sqrt_two_mi (law : ProbDist (Bool × Bool)) :
    |(∑ ab : Bool × Bool, law.pmf ab * (sign ab.1 * sign ab.2)) -
      (∑ a : Bool, law.fst.pmf a * sign a) * (∑ b : Bool, law.snd.pmf b * sign b)| ≤
      Real.sqrt (2 * (log 2 * mutualInfo law)) := by
  let Pprod : ProbDist (Bool × Bool) := law.fst.prod law.snd
  have hac : AbsCont law Pprod := by
    intro ab hab
    change law.fst.pmf ab.1 * law.snd.pmf ab.2 = 0 at hab
    rcases mul_eq_zero.mp hab with h1 | h2
    · have hle : law.pmf ab ≤ law.fst.pmf ab.1 := by
        unfold ProbDist.fst
        exact single_le_sum (fun b _ => law.nonneg (ab.1, b)) (mem_univ ab.2)
      exact le_antisymm (h1 ▸ hle) (law.nonneg ab)
    · have hle : law.pmf ab ≤ law.snd.pmf ab.2 := by
        unfold ProbDist.snd
        exact single_le_sum (fun a _ => law.nonneg (a, ab.2)) (mem_univ ab.1)
      exact le_antisymm (h2 ▸ hle) (law.nonneg ab)
  have hcov_eq :
      (∑ ab : Bool × Bool, law.pmf ab * (sign ab.1 * sign ab.2)) -
        (∑ a : Bool, law.fst.pmf a * sign a) * (∑ b : Bool, law.snd.pmf b * sign b) =
      ∑ ab : Bool × Bool, (law.pmf ab - Pprod.pmf ab) * (sign ab.1 * sign ab.2) := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_sub_distrib]
    apply sum_congr rfl; intro a _
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro b _
    dsimp [Pprod, ProbDist.prod]; ring
  have hcov_le_L1 :
      |∑ ab : Bool × Bool, (law.pmf ab - Pprod.pmf ab) * (sign ab.1 * sign ab.2)| ≤
        ∑ ab : Bool × Bool, |law.pmf ab - Pprod.pmf ab| := by
    calc
      _ ≤ ∑ ab : Bool × Bool, |(law.pmf ab - Pprod.pmf ab) * (sign ab.1 * sign ab.2)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ab : Bool × Bool, |law.pmf ab - Pprod.pmf ab| := by
        apply sum_congr rfl; intro ab _
        rw [abs_mul, abs_mul]
        cases ab.1 <;> cases ab.2 <;> norm_num [sign]
  have hdiv_mi : finiteDivergence law.pmf Pprod.pmf = log 2 * mutualInfo law := by
    have hmi_kl : mutualInfo law = klDivergence law Pprod :=
      Bridge.mutualInfo_eq_klDivergence law
    rw [hmi_kl]
    unfold finiteDivergence klDivergence; rw [mul_sum]; apply sum_congr rfl; intro x _
    by_cases h : law.pmf x = 0; · simp [h]
    · rw [if_neg (not_le.mpr (lt_of_le_of_ne (law.nonneg x) (Ne.symm h)))]
      unfold log2; field_simp [(log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have hpinsk := finite_pinsker law Pprod hac
  rw [hdiv_mi] at hpinsk
  rw [hcov_eq]
  calc
    _ ≤ ∑ ab : Bool × Bool, |law.pmf ab - Pprod.pmf ab| := hcov_le_L1
    _ ≤ Real.sqrt (2 * (log 2 * mutualInfo law)) := by
      rw [Real.le_sqrt (sum_nonneg fun _ _ => abs_nonneg _)
        (mul_nonneg (by norm_num) (mul_nonneg (log_nonneg (by norm_num)) (Bridge.mutualInfo_nonneg law)))]
      exact hpinsk

/-! ### Part 3: Chain-rule correlation bound (Lemma 3(2)) -/

private theorem probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ x, P.pmf x = Q.pmf x) : P = Q := by
  cases P; cases Q; congr; exact funext h

private theorem probDist_fst_eq_map {α β : Type*} [Fintype α] [Fintype β]
    (R : ProbDist (α × β)) : R.fst = R.map Prod.fst := by
  classical
  apply probDist_ext; intro a
  dsimp only [ProbDist.fst, ProbDist.map]
  rw [Fintype.sum_prod_type]
  have h1 : (∑ a' : α, ∑ b : β, if a' = a then R.pmf (a', b) else 0) =
      ∑ a' : α, if a' = a then ∑ b : β, R.pmf (a', b) else 0 := by
    apply sum_congr rfl; intro a' _
    by_cases h : a' = a <;> simp [h]
  rw [h1, sum_ite_eq' univ a]; simp

private theorem probDist_snd_eq_map {α β : Type*} [Fintype α] [Fintype β]
    (R : ProbDist (α × β)) : R.snd = R.map Prod.snd := by
  classical
  apply probDist_ext; intro b
  dsimp only [ProbDist.snd, ProbDist.map]
  rw [Fintype.sum_prod_type_right]
  have h1 : (∑ b' : β, ∑ a : α, if b' = b then R.pmf (a, b') else 0) =
      ∑ b' : β, if b' = b then ∑ a : α, R.pmf (a, b') else 0 := by
    apply sum_congr rfl; intro b' _
    by_cases h : b' = b <;> simp [h]
  rw [h1, sum_ite_eq' univ b]; simp

private theorem probDist_map_comp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (R : ProbDist α) (f : α → β) (g : β → γ) :
    (R.map f).map g = R.map (g ∘ f) := by
  classical
  apply probDist_ext; intro c
  dsimp only [ProbDist.map, Function.comp_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ => mem_univ _)
    (fun a => if g (f a) = c then R.pmf a else 0)]
  apply sum_congr rfl; intro b _
  by_cases hgb : g b = c
  · rw [if_pos hgb, ← sum_filter]
    symm
    apply sum_congr rfl; intro a ha
    rw [(mem_filter.mp ha).2, if_pos hgb]
  · rw [if_neg hgb]
    symm
    apply sum_eq_zero; intro a ha
    rw [(mem_filter.mp ha).2, if_neg hgb]

private theorem shannonEntropy_map_injective {α β : Type*} [Fintype α] [Fintype β]
    (R : ProbDist α) (f : α → β) (hf : Function.Injective f) :
    shannonEntropy (R.map f) = shannonEntropy R := by
  classical
  unfold shannonEntropy
  rw [← Finset.sum_subset (s₁ := univ.image f) (s₂ := univ) (subset_univ _)]
  · rw [Finset.sum_image (fun a _ b _ h => hf h)]
    apply sum_congr rfl; intro a _
    dsimp only [ProbDist.map]
    have h1 : (∑ x : α, if f x = f a then R.pmf x else 0) = R.pmf a := by
      have : ∀ x : α, (if f x = f a then R.pmf x else 0) = (if x = a then R.pmf x else 0) :=
        fun x => by simp [hf.eq_iff]
      simp_rw [this]
      rw [sum_ite_eq']
      simp
    rw [h1]
  · intro b _ hb
    dsimp only [ProbDist.map]
    have h0 : (∑ x : α, if f x = b then R.pmf x else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => if_neg fun h => hb (mem_image.mpr ⟨x, mem_univ _, h⟩)
    rw [h0]; simp [negPLogP]

private theorem condEntropy_decomp {γ δ : Type*} [Fintype γ] [Fintype δ] (R : ProbDist (γ × δ))
    (cLaw : ∀ d : δ, 0 < R.snd.pmf d → ProbDist γ)
    (hc : ∀ d (hd : 0 < R.snd.pmf d) g, (cLaw d hd).pmf g = R.pmf (g, d) / R.snd.pmf d) :
    condEntropy R = ∑ d : δ, if h : 0 < R.snd.pmf d then R.snd.pmf d * shannonEntropy (cLaw d h) else 0 := by
  unfold condEntropy shannonEntropy
  rw [Fintype.sum_prod_type_right]
  have hpt (d : δ) :
      (∑ g : γ, negPLogP (R.pmf (g, d))) - negPLogP (R.snd.pmf d) =
        if h : 0 < R.snd.pmf d then R.snd.pmf d * ∑ g : γ, negPLogP ((cLaw d h).pmf g) else 0 := by
    by_cases hd : 0 < R.snd.pmf d
    · rw [dif_pos hd, mul_sum]
      have hsum_g : ∑ g : γ, R.pmf (g, d) = R.snd.pmf d := rfl
      have hterm (g : γ) :
          negPLogP (R.pmf (g, d)) =
            R.snd.pmf d * negPLogP ((cLaw d hd).pmf g) - R.pmf (g, d) * log2 (R.snd.pmf d) := by
        rw [hc d hd g]
        by_cases hg : R.pmf (g, d) ≤ 0
        · have hge : R.pmf (g, d) = 0 := le_antisymm hg (R.nonneg _)
          simp [hge, negPLogP]
        · push Not at hg
          have hdiv_pos : 0 < R.pmf (g, d) / R.snd.pmf d := div_pos hg hd
          unfold negPLogP
          rw [if_neg hg.not_ge, if_neg hdiv_pos.not_ge]
          unfold log2
          rw [Real.log_div hg.ne' hd.ne']
          field_simp [hd.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']; ring
      simp_rw [hterm, sum_sub_distrib, ← sum_mul, hsum_g]
      unfold negPLogP; rw [if_neg hd.not_ge]; ring
    · rw [dif_neg hd]
      have hd0 : R.snd.pmf d = 0 := le_antisymm (not_lt.mp hd) (R.snd.nonneg d)
      have hzero : ∀ g : γ, R.pmf (g, d) = 0 := by
        intro g
        have hle : R.pmf (g, d) ≤ R.snd.pmf d :=
          single_le_sum (fun x _ => R.nonneg (x, d)) (mem_univ g)
        exact le_antisymm (hd0 ▸ hle) (R.nonneg _)
      simp [hzero, hd0, negPLogP]
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun d _ => hpt d

/-- Prefix of a Boolean vector up to coordinate `i`. -/
def boolPrefix {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin i.val → Bool :=
  fun j => x ⟨j.val, j.isLt.trans i.isLt⟩

/-- Chain rule for Shannon entropy of a vector `Fin n → α`:
`H(X) = ∑_{i : Fin n} H(X_i | X_{<i})`. -/
private theorem shannonEntropy_vec_chain {α : Type*} [Fintype α] :
    ∀ {n : ℕ} (P : ProbDist (Fin n → α)),
      shannonEntropy P =
        ∑ i : Fin n, condEntropy (P.map (fun x => (x i, fun j : Fin i.val => x ⟨j.val, j.isLt.trans i.isLt⟩))) := by
  intro n
  induction n with
  | zero =>
    intro P
    simp only [Finset.univ_eq_empty, sum_empty]
    -- Unique element in Fin 0 → α, so P is a point mass and shannonEntropy P = 0
    have huniq : Unique (Fin 0 → α) := ⟨⟨Fin.elim0⟩, fun f => funext fun i => i.elim0⟩
    have h1 : P.pmf default = 1 := by
      have := P.sum_one; rwa [Fintype.sum_unique] at this
    unfold shannonEntropy
    rw [Fintype.sum_unique, h1, negPLogP]
    simp [log2]
  | succ m ih =>
    intro P
    -- Split Fin (m+1) → α into (x_m : α) × (x_{<m} : Fin m → α)
    let splitLast : (Fin (m + 1) → α) ≃ (α × (Fin m → α)) :=
      { toFun := fun x => (x (Fin.last m), fun j => x j.castSucc)
        invFun := fun p => Fin.snoc p.2 p.1
        left_inv := fun x => by
          ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        right_inv := fun p => by ext <;> simp }
    have hcr := Bridge.shannonEntropy_chain_rule (P.map splitLast)
    rw [Bridge.shannonEntropy_map_equiv splitLast P] at hcr
    have hsnd : (P.map splitLast).snd = P.map (fun x (j : Fin m) => x j.castSucc) := by
      rw [probDist_snd_eq_map, probDist_map_comp]; rfl
    rw [hsnd, ih] at hcr
    rw [hcr, Fin.sum_univ_castSucc]
    congr 1
    · apply sum_congr rfl; intro i _
      congr 1
      rw [probDist_map_comp]; rfl

/-- Conditional chain rule: `H(X | Y) = ∑_{i : Fin n} H(X_i | X_{<i}, Y)`. -/
private theorem condEntropy_vec_chain {α β : Type*} [Fintype α] [Fintype β] {n : ℕ}
    (P : ProbDist ((Fin n → α) × β)) :
    condEntropy P =
      ∑ i : Fin n, condEntropy (P.map (fun xy =>
        (xy.1 i, (fun j : Fin i.val => xy.1 ⟨j.val, j.isLt.trans i.isLt⟩, xy.2)))) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, sum_empty]
    unfold condEntropy
    have huniq : Unique (Fin 0 → α) := ⟨⟨Fin.elim0⟩, fun f => funext fun i => i.elim0⟩
    have heq : shannonEntropy P = shannonEntropy P.snd := by
      let e : ((Fin 0 → α) × β) ≃ β :=
        { toFun := Prod.snd, invFun := fun b => (default, b),
          left_inv := fun p => Prod.ext (Subsingleton.elim _ _) rfl, right_inv := fun _ => rfl }
      rw [← Bridge.shannonEntropy_map_equiv e P, probDist_snd_eq_map]; rfl
    linarith
  | succ m ih =>
    let splitLast : ((Fin (m + 1) → α) × β) ≃ (α × ((Fin m → α) × β)) :=
      { toFun := fun xy => (xy.1 (Fin.last m), (fun j => xy.1 j.castSucc, xy.2))
        invFun := fun p => (Fin.snoc p.2.1 p.1, p.2.2)
        left_inv := fun xy => Prod.ext (by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp) rfl
        right_inv := fun p => Prod.ext (by simp) (Prod.ext (by ext j; simp) rfl) }
    have hcr := Bridge.shannonEntropy_chain_rule (P.map splitLast)
    rw [Bridge.shannonEntropy_map_equiv splitLast P] at hcr
    let Pprev : ProbDist ((Fin m → α) × β) := P.map (fun xy => (fun j : Fin m => xy.1 j.castSucc, xy.2))
    have hsnd : (P.map splitLast).snd = Pprev := by
      rw [probDist_snd_eq_map, probDist_map_comp]; rfl
    have hPprev_snd : Pprev.snd = P.snd := by
      dsimp only [Pprev]
      rw [probDist_snd_eq_map, probDist_snd_eq_map, probDist_map_comp]; rfl
    have hcond_eq : condEntropy P = condEntropy Pprev + condEntropy (P.map splitLast) := by
      rw [hsnd] at hcr
      unfold condEntropy at hcr ⊢
      rw [hPprev_snd]
      linarith
    rw [hcond_eq, ih Pprev, Fin.sum_univ_castSucc]
    refine congrArg₂ (· + ·) ?_ rfl
    apply sum_congr rfl; intro i _
    congr 1
    dsimp only [Pprev]
    rw [probDist_map_comp]; rfl

/-- Conditioning on more variables reduces conditional entropy:
`H(X | (Y, Z)) ≤ H(X | Y)`. -/
private theorem condEntropy_le_condEntropy_proj {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × (β × γ))) :
    condEntropy P ≤ condEntropy (P.map (fun p => (p.1, p.2.1))) := by
  -- Use Bridge: H(X | Y) - H(X | Y, Z) = I(X; Z | Y) ≥ 0, or simply:
  -- H(X, Y, Z) - H(Y, Z) ≤ H(X, Y) - H(Y) ↔ H(X, Y, Z) + H(Y) ≤ H(X, Y) + H(Y, Z) (strong subadditivity!)
  -- Even simpler: check Bridge.CoverThomas! `condEntropy_pair_le` or `klDivergence_nonneg`!
  -- Actually: let P_XY = P.map (x, y), P_YZ = P.snd, P_Y = P_YZ.fst.
  -- Consider Q(x, y, z) = P_XY(x, y) * P_YZ(y, z) / P_Y(y) (Markov chain X - Y - Z)!
  -- Then 0 ≤ D(P ‖ Q) = -H(X, Y, Z) + H(X, Y) + H(Y, Z) - H(Y) = H(X | Y) - H(X | Y, Z)!
  -- Let's prove it directly via `Bridge.klDivergence_nonneg` in 12 lines!
  classical
  let P_XY : ProbDist (α × β) := P.map (fun p => (p.1, p.2.1))
  let P_YZ : ProbDist (β × γ) := P.snd
  let P_Y : ProbDist β := P_YZ.fst
  let Qpmf (p : α × (β × γ)) : ℝ :=
    if P_Y.pmf p.2.1 = 0 then 0 else P_XY.pmf (p.1, p.2.1) * P_YZ.pmf p.2 / P_Y.pmf p.2.1
  have hQ_nn : ∀ p, 0 ≤ Qpmf p := fun p => by
    dsimp [Qpmf]; split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (P_XY.nonneg _) (P_YZ.nonneg _)) (P_Y.nonneg _)
  have hQ_sum : ∑ p : α × (β × γ), Qpmf p = 1 := by
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type]
    have hinner (y : β) (z : γ) :
        ∑ x : α, Qpmf (x, (y, z)) = P_YZ.pmf (y, z) := by
      dsimp [Qpmf]
      by_cases hy : P_Y.pmf y = 0
      · simp only [hy, ↓reduceIte, sum_const_zero]
        have hle : P_YZ.pmf (y, z) ≤ P_Y.pmf y := by
          unfold P_Y ProbDist.fst
          exact single_le_sum (fun w _ => P_YZ.nonneg (y, w)) (mem_univ z)
        exact (le_antisymm (hy ▸ hle) (P_YZ.nonneg _)).symm
      · simp only [hy, ↓reduceIte, ← sum_div, ← sum_mul]
        have hsum_x : ∑ x : α, P_XY.pmf (x, y) = P_Y.pmf y := by
          have hPXY_snd : P_XY.snd = P_Y := by
            rw [probDist_snd_eq_map, probDist_map_comp]
            dsimp [P_Y, P_YZ]
            rw [probDist_fst_eq_map, probDist_snd_eq_map, probDist_map_comp]; rfl
          exact congrArg (fun R : ProbDist β => R.pmf y) hPXY_snd
        rw [hsum_x, mul_div_cancel_left₀ _ hy]
    simp_rw [hinner]
    rw [← Fintype.sum_prod_type]; exact P_YZ.sum_one
  let Q : ProbDist (α × (β × γ)) := ⟨Qpmf, hQ_nn, hQ_sum⟩
  have hac : AbsCont P Q := by
    intro p hp
    dsimp [Q, Qpmf] at hp
    by_cases hy : P_Y.pmf p.2.1 = 0
    · have hle : P.pmf p ≤ P_Y.pmf p.2.1 := by
        have h1 : P.pmf p ≤ P_YZ.pmf p.2 := by
          unfold P_YZ ProbDist.snd; exact single_le_sum (fun x _ => P.nonneg (x, p.2)) (mem_univ p.1)
        have h2 : P_YZ.pmf p.2 ≤ P_Y.pmf p.2.1 := by
          unfold P_Y ProbDist.fst; exact single_le_sum (fun z _ => P_YZ.nonneg (p.2.1, z)) (mem_univ p.2.2)
        exact h1.trans h2
      exact le_antisymm (hy ▸ hle) (P.nonneg p)
    · simp only [hy, ↓reduceIte, div_eq_zero_iff, mul_eq_zero] at hp
      rcases hp with (hxy | hyz) | hy0
      · have hle : P.pmf p ≤ P_XY.pmf (p.1, p.2.1) := by
          dsimp only [P_XY, ProbDist.map]
          have := single_le_sum (f := fun w : α × (β × γ) => if (w.1, w.2.1) = (p.1, p.2.1) then P.pmf w else 0)
            (fun w _ => by split_ifs; exact P.nonneg w; exact le_rfl) (mem_univ p)
          simpa using this
        exact le_antisymm (hxy ▸ hle) (P.nonneg p)
      · have hle : P.pmf p ≤ P_YZ.pmf p.2 := by
          unfold P_YZ ProbDist.snd; exact single_le_sum (fun x _ => P.nonneg (x, p.2)) (mem_univ p.1)
        exact le_antisymm (hyz ▸ hle) (P.nonneg p)
      · exact False.elim hy0
  have hkl := Bridge.klDivergence_nonneg P Q hac
  -- Expand klDivergence P Q = -H(P) + H(P_XY) + H(P_YZ) - H(P_Y)
  have hexp : klDivergence P Q =
      shannonEntropy P_XY + shannonEntropy P_YZ - shannonEntropy P - shannonEntropy P_Y := by
    unfold klDivergence shannonEntropy negPLogP
    have hpt (p : α × (β × γ)) :
        (if P.pmf p ≤ 0 then 0 else P.pmf p * log2 (P.pmf p / Q.pmf p)) =
          -(if P.pmf p ≤ 0 then 0 else -(P.pmf p * log2 (P.pmf p))) +
          P.pmf p * (if P_XY.pmf (p.1, p.2.1) ≤ 0 then 0 else -log2 (P_XY.pmf (p.1, p.2.1))) +
          P.pmf p * (if P_YZ.pmf p.2 ≤ 0 then 0 else -log2 (P_YZ.pmf p.2)) -
          P.pmf p * (if P_Y.pmf p.2.1 ≤ 0 then 0 else -log2 (P_Y.pmf p.2.1)) := by
      by_cases hp0 : P.pmf p ≤ 0
      · have hpe : P.pmf p = 0 := le_antisymm hp0 (P.nonneg p)
        simp [hp0, hpe]
      · push Not at hp0
        have hxy_pos : 0 < P_XY.pmf (p.1, p.2.1) :=
          hp0.trans_le (by
            dsimp only [P_XY, ProbDist.map]
            have := single_le_sum (f := fun w : α × (β × γ) => if (w.1, w.2.1) = (p.1, p.2.1) then P.pmf w else 0)
              (fun w _ => by split_ifs; exact P.nonneg w; exact le_rfl) (mem_univ p)
            simpa using this)
        have hyz_pos : 0 < P_YZ.pmf p.2 :=
          hp0.trans_le (by unfold P_YZ ProbDist.snd; exact single_le_sum (fun x _ => P.nonneg (x, p.2)) (mem_univ p.1))
        have hy_pos : 0 < P_Y.pmf p.2.1 :=
          hyz_pos.trans_le (by unfold P_Y ProbDist.fst; exact single_le_sum (fun z _ => P_YZ.nonneg (p.2.1, z)) (mem_univ p.2.2))
        simp only [hp0.not_ge, hxy_pos.not_ge, hyz_pos.not_ge, hy_pos.not_ge, ↓reduceIte, Q, Qpmf,
          hy_pos.ne']
        unfold log2
        rw [Real.log_div hp0.ne' (div_pos (mul_pos hxy_pos hyz_pos) hy_pos).ne',
          Real.log_div (mul_pos hxy_pos hyz_pos).ne' hy_pos.ne',
          Real.log_mul hxy_pos.ne' hyz_pos.ne']
        ring
    simp_rw [hpt, sum_sub_distrib, sum_add_distrib, Finset.sum_neg_distrib]
    have hS_XY : ∑ p : α × (β × γ), P.pmf p *
        (if P_XY.pmf (p.1, p.2.1) ≤ 0 then 0 else -log2 (P_XY.pmf (p.1, p.2.1))) =
        ∑ xy : α × β, if P_XY.pmf xy ≤ 0 then 0 else -(P_XY.pmf xy * log2 (P_XY.pmf xy)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : α × (β × γ) => (p.1, p.2.1)) (fun _ _ => mem_univ _)]
      apply sum_congr rfl; intro xy _
      have : ∀ p ∈ univ.filter (fun p : α × (β × γ) => (p.1, p.2.1) = xy),
          P.pmf p * (if P_XY.pmf (p.1, p.2.1) ≤ 0 then 0 else -log2 (P_XY.pmf (p.1, p.2.1))) =
          P.pmf p * (if P_XY.pmf xy ≤ 0 then 0 else -log2 (P_XY.pmf xy)) := by
        intro p hp; rw [(mem_filter.mp hp).2]
      rw [sum_congr rfl this, ← sum_mul, sum_filter]
      have hPXY_eq : (∑ p : α × (β × γ), if (p.1, p.2.1) = xy then P.pmf p else 0) = P_XY.pmf xy := by
        dsimp only [P_XY, ProbDist.map]
        exact sum_congr rfl fun p _ => by by_cases h : (p.1, p.2.1) = xy <;> simp [h]
      rw [hPXY_eq]
      split_ifs <;> ring
    have hS_YZ : ∑ p : α × (β × γ), P.pmf p *
        (if P_YZ.pmf p.2 ≤ 0 then 0 else -log2 (P_YZ.pmf p.2)) =
        ∑ yz : β × γ, if P_YZ.pmf yz ≤ 0 then 0 else -(P_YZ.pmf yz * log2 (P_YZ.pmf yz)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : α × (β × γ) => p.2) (fun _ _ => mem_univ _)]
      apply sum_congr rfl; intro yz _
      have : ∀ p ∈ univ.filter (fun p : α × (β × γ) => p.2 = yz),
          P.pmf p * (if P_YZ.pmf p.2 ≤ 0 then 0 else -log2 (P_YZ.pmf p.2)) =
          P.pmf p * (if P_YZ.pmf yz ≤ 0 then 0 else -log2 (P_YZ.pmf yz)) := by
        intro p hp; rw [(mem_filter.mp hp).2]
      rw [sum_congr rfl this, ← sum_mul, sum_filter]
      have hPYZ_eq : (∑ p : α × (β × γ), if p.2 = yz then P.pmf p else 0) = P_YZ.pmf yz := by
        dsimp only [P_YZ]; rw [probDist_snd_eq_map]; dsimp only [ProbDist.map]
        exact sum_congr rfl fun p _ => by by_cases h : p.2 = yz <;> simp [h]
      rw [hPYZ_eq]
      split_ifs <;> ring
    have hS_Y : ∑ p : α × (β × γ), P.pmf p *
        (if P_Y.pmf p.2.1 ≤ 0 then 0 else -log2 (P_Y.pmf p.2.1)) =
        ∑ y : β, if P_Y.pmf y ≤ 0 then 0 else -(P_Y.pmf y * log2 (P_Y.pmf y)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : α × (β × γ) => p.2.1) (fun _ _ => mem_univ _)]
      apply sum_congr rfl; intro y _
      have : ∀ p ∈ univ.filter (fun p : α × (β × γ) => p.2.1 = y),
          P.pmf p * (if P_Y.pmf p.2.1 ≤ 0 then 0 else -log2 (P_Y.pmf p.2.1)) =
          P.pmf p * (if P_Y.pmf y ≤ 0 then 0 else -log2 (P_Y.pmf y)) := by
        intro p hp; rw [(mem_filter.mp hp).2]
      rw [sum_congr rfl this, ← sum_mul, sum_filter]
      have hPY_eq : (∑ p : α × (β × γ), if p.2.1 = y then P.pmf p else 0) = P_Y.pmf y := by
        dsimp only [P_Y, P_YZ]
        rw [probDist_fst_eq_map, probDist_snd_eq_map, probDist_map_comp]; dsimp only [ProbDist.map]
        exact sum_congr rfl fun p _ => by by_cases h : p.2.1 = y <;> simp [h]
      rw [hPY_eq]
      split_ifs <;> ring
    rw [hS_XY, hS_YZ, hS_Y]; ring
  have hPXY_snd : P_XY.snd = P_Y := by
    rw [probDist_snd_eq_map, probDist_map_comp]
    dsimp [P_Y, P_YZ]
    rw [probDist_fst_eq_map, probDist_snd_eq_map, probDist_map_comp]; rfl
  unfold condEntropy
  rw [hPXY_snd]
  dsimp [P_XY, P_YZ] at hexp
  linarith [hkl, hexp]

/-- Uniform distribution on a nonempty subset `A ⊆ (Fin n → Bool)`. -/
def unifSubset {n : ℕ} (A : Finset (Fin n → Bool)) (hA : A.Nonempty) : ProbDist (Fin n → Bool) where
  pmf x := if x ∈ A then 1 / (A.card : ℝ) else 0
  nonneg x := by split_ifs <;> positivity
  sum_one := by
    rw [← sum_filter]
    have : univ.filter (fun x => x ∈ A) = A := by ext x; simp
    rw [this, sum_const, nsmul_eq_mul]
    have hpos : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
    field_simp [hpos]

set_option maxHeartbeats 800000 in
/-- Lemma 3(2) (Chain-rule correlation bound):
Let `A ⊆ {-1, +1}^n` be nonempty of mass `p = |A|/2^n`, `P = Unif(A)`, and let `V` be any
symmetric probability distribution on `A × A` with `D(V ‖ P²) ≤ n z` (`z > 0`, `n ≥ 1`).
Then `(1/n) ∑_i E_V[X_i X'_i] ≤ f⁻¹(min(ln 2, ln(1/p)/n + z)) + √(2z)`. -/
theorem gibbs_correlation_bound {n : ℕ} (hn : 1 ≤ n) (A : Finset (Fin n → Bool)) (hA : A.Nonempty)
    (V : ProbDist ((Fin n → Bool) × (Fin n → Bool)))
    (hsym : ∀ x x', V.pmf (x, x') = V.pmf (x', x))
    (hac : AbsCont V ((unifSubset A hA).prod (unifSubset A hA)))
    {z : ℝ} (hz : 0 < z)
    (hdiv : finiteDivergence V.pmf ((unifSubset A hA).prod (unifSubset A hA)).pmf ≤ (n : ℝ) * z) :
    (1 / (n : ℝ)) * ∑ i : Fin n, ∑ w : (Fin n → Bool) × (Fin n → Bool),
        V.pmf w * (sign (w.1 i) * sign (w.2 i)) ≤
      gibbsFInv (min (log 2) (log (1 / ((A.card : ℝ) / (2 : ℝ) ^ n)) / (n : ℝ) + z)) +
        Real.sqrt (2 * z) := by
  classical
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
  let p : ℝ := (A.card : ℝ) / (2 : ℝ) ^ n
  have hp_pos : 0 < p := div_pos (by exact_mod_cast hA.card_pos) (by positivity)
  have hAcard_pos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  -- Step 1: Entropy identities in nats (H_nats = log 2 * shannonEntropy)
  have hbits_V : finiteDivergence V.pmf ((unifSubset A hA).prod (unifSubset A hA)).pmf =
      2 * log (A.card : ℝ) - log 2 * shannonEntropy V := by
    unfold finiteDivergence shannonEntropy negPLogP
    have htot_log : 2 * log (A.card : ℝ) = ∑ w : (Fin n → Bool) × (Fin n → Bool),
        V.pmf w * (2 * log (A.card : ℝ)) := by rw [← sum_mul, V.sum_one, one_mul]
    rw [htot_log, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro w _
    by_cases hw0 : V.pmf w = 0
    · simp [hw0]
    · have hw_pos : 0 < V.pmf w := lt_of_le_of_ne (V.nonneg w) (Ne.symm hw0)
      have hw_mem : w.1 ∈ A ∧ w.2 ∈ A := by
        by_contra! hnot
        have hP0 : ((unifSubset A hA).prod (unifSubset A hA)).pmf w = 0 := by
          unfold ProbDist.prod unifSubset
          by_cases h1 : w.1 ∈ A
          · simp [h1, hnot h1]
          · simp [h1]
        exact hw0 (hac w hP0)
      have hP_val : ((unifSubset A hA).prod (unifSubset A hA)).pmf w = 1 / (A.card : ℝ) ^ 2 := by
        unfold ProbDist.prod unifSubset
        simp only [hw_mem.1, hw_mem.2, ↓reduceIte]; ring
      rw [hP_val, if_neg hw_pos.not_ge]
      unfold log2
      rw [Real.log_div hw_pos.ne' (by positivity), Real.log_div one_ne_zero (by positivity),
        Real.log_one, Real.log_pow]
      field_simp [hlog2.ne']; ring
  -- Marginals supported on A have entropy ≤ log |A|
  have hH_fst : log 2 * shannonEntropy V.fst ≤ log (A.card : ℝ) := by
    have hac1 : AbsCont V.fst (unifSubset A hA) := by
      intro x hx
      unfold unifSubset at hx
      have hnotA : x ∉ A := by
        intro hmem; simp [hmem, hAcard_pos.ne'] at hx
      unfold ProbDist.fst
      refine Finset.sum_eq_zero fun y _ => ?_
      apply hac (x, y)
      unfold ProbDist.prod unifSubset
      simp [hnotA]
    have hkl := Bridge.klDivergence_nonneg V.fst (unifSubset A hA) hac1
    have h1 : log 2 * klDivergence V.fst (unifSubset A hA) =
        log (A.card : ℝ) - log 2 * shannonEntropy V.fst := by
      unfold klDivergence shannonEntropy negPLogP
      rw [mul_sum, mul_sum]
      have htot : log (A.card : ℝ) = ∑ x : Fin n → Bool, V.fst.pmf x * log (A.card : ℝ) := by
        rw [← sum_mul, V.fst.sum_one, one_mul]
      rw [htot, ← sum_sub_distrib]
      apply sum_congr rfl; intro x _
      by_cases hx0 : V.fst.pmf x ≤ 0
      · have hxe : V.fst.pmf x = 0 := le_antisymm hx0 (V.fst.nonneg x)
        simp [hx0, hxe]
      · push Not at hx0
        have hxA : x ∈ A := by
          by_contra hnot
          have h0 : (unifSubset A hA).pmf x = 0 := by dsimp only [unifSubset]; rw [if_neg hnot]
          linarith [hac1 x h0]
        dsimp only [unifSubset]
        rw [if_neg hx0.not_ge, if_neg hx0.not_ge, if_pos hxA]
        unfold log2
        rw [Real.log_div hx0.ne' (one_div_pos.mpr hAcard_pos).ne', Real.log_div one_ne_zero hAcard_pos.ne', Real.log_one]
        field_simp [hlog2.ne']; ring
    have : 0 ≤ log 2 * klDivergence V.fst (unifSubset A hA) := mul_nonneg hlog2.le hkl
    linarith
  have hH_snd : shannonEntropy V.snd = shannonEntropy V.fst := by
    have heq : V.snd = V.fst := by
      apply probDist_ext; intro x
      unfold ProbDist.snd ProbDist.fst
      apply sum_congr rfl; intro y _
      exact hsym y x
    rw [heq]
  have hH_joint : 2 * log (A.card : ℝ) - (n : ℝ) * z ≤ log 2 * shannonEntropy V := by linarith
  have hMI_le : log 2 * mutualInfo V ≤ (n : ℝ) * z := by
    unfold mutualInfo; rw [hH_snd]; linarith [hH_fst, hH_joint]
  have hCond_ge : log (A.card : ℝ) - (n : ℝ) * z ≤ log 2 * condEntropy V := by
    unfold condEntropy; rw [hH_snd]; linarith [hH_fst, hH_joint]
  -- Step 2: Chain-rule entropy and mutual-information bounds across W_{<i} = (X_{<i}, X'_{<i})
  let Wi (i : Fin n) (w : (Fin n → Bool) × (Fin n → Bool)) :=
    (boolPrefix i w.1, boolPrefix i w.2)
  have hchain_ent :
      log (A.card : ℝ) - (n : ℝ) * z ≤
        ∑ i : Fin n, log 2 * condEntropy (V.map (fun w => (w.1 i, Wi i w))) := by
    rw [← mul_sum]
    refine hCond_ge.trans (mul_le_mul_of_nonneg_left ?_ hlog2.le)
    rw [condEntropy_vec_chain V]
    refine sum_le_sum fun i _ => ?_
    let Q := V.map (fun w => (w.1 i, (Wi i w, w.2)))
    have h1 := condEntropy_le_condEntropy_proj Q
    have hQ_eq : condEntropy Q = condEntropy (V.map (fun w => (w.1 i, (boolPrefix i w.1, w.2)))) := by
      let f1 : (Bool × ((Fin i.val → Bool) × (Fin n → Bool))) →
          (Bool × (((Fin i.val → Bool) × (Fin i.val → Bool)) × (Fin n → Bool))) :=
        fun p => (p.1, ((p.2.1, boolPrefix i p.2.2), p.2.2))
      let f2 : ((Fin i.val → Bool) × (Fin n → Bool)) →
          (((Fin i.val → Bool) × (Fin i.val → Bool)) × (Fin n → Bool)) :=
        fun p => ((p.1, boolPrefix i p.2), p.2)
      have hf1_inj : Function.Injective f1 := by
        intro p₁ p₂ h
        have h1' := congrArg Prod.fst h
        have h2' := congrArg (fun q => q.2.1.1) h
        have h3' := congrArg (fun q => q.2.2) h
        exact Prod.ext h1' (Prod.ext h2' h3')
      have hf2_inj : Function.Injective f2 := by
        intro p₁ p₂ h
        exact Prod.ext (congrArg (fun q => q.1.1) h) (congrArg (fun q => q.2) h)
      have hQ_map : Q = (V.map (fun w => (w.1 i, (boolPrefix i w.1, w.2)))).map f1 := by
        rw [probDist_map_comp]; rfl
      have hQsnd_map : Q.snd = ((V.map (fun w => (w.1 i, (boolPrefix i w.1, w.2)))).snd).map f2 := by
        rw [hQ_map, probDist_snd_eq_map, probDist_snd_eq_map, probDist_map_comp, probDist_map_comp,
          probDist_map_comp, probDist_map_comp]; rfl
      unfold condEntropy
      rw [hQsnd_map, hQ_map, shannonEntropy_map_injective _ f1 hf1_inj, shannonEntropy_map_injective _ f2 hf2_inj]
    have hQ_proj : Q.map (fun p => (p.1, p.2.1)) = V.map (fun w => (w.1 i, Wi i w)) := by
      rw [probDist_map_comp]; rfl
    rw [hQ_eq, hQ_proj] at h1
    exact h1
  -- Step 3: Conditional mutual information chain rule: ∑_i I(X_i; X'_i | W_{<i}) ≤ I(X; X')
  have hchain_mi :
      ∑ i : Fin n, log 2 *
        (condEntropy (V.map (fun w => (w.1 i, Wi i w))) +
         condEntropy (V.map (fun w => (w.2 i, Wi i w))) -
         condEntropy (V.map (fun w => ((w.1 i, w.2 i), Wi i w)))) ≤ (n : ℝ) * z := by
    have hsum_X : ∑ i : Fin n, condEntropy (V.map (fun w => (w.1 i, Wi i w))) ≤ shannonEntropy V.fst := by
      rw [shannonEntropy_vec_chain V.fst]
      refine sum_le_sum fun i _ => ?_
      have h := condEntropy_le_condEntropy_proj (V.map (fun w => (w.1 i, (boolPrefix i w.1, boolPrefix i w.2))))
      have hR : (V.map (fun w => (w.1 i, (boolPrefix i w.1, boolPrefix i w.2)))).map (fun p => (p.1, p.2.1)) =
          V.fst.map (fun x => (x i, boolPrefix i x)) := by
        rw [probDist_fst_eq_map, probDist_map_comp, probDist_map_comp]; rfl
      rw [hR] at h; exact h
    have hsum_X' : ∑ i : Fin n, condEntropy (V.map (fun w => (w.2 i, Wi i w))) ≤ shannonEntropy V.snd := by
      rw [shannonEntropy_vec_chain V.snd]
      refine sum_le_sum fun i _ => ?_
      have h := condEntropy_le_condEntropy_proj (V.map (fun w => (w.2 i, (boolPrefix i w.2, boolPrefix i w.1))))
      have hL : condEntropy (V.map (fun w => (w.2 i, (boolPrefix i w.2, boolPrefix i w.1)))) =
          condEntropy (V.map (fun w => (w.2 i, Wi i w))) := by
        let e1 : (Bool × ((Fin i.val → Bool) × (Fin i.val → Bool))) ≃
            (Bool × ((Fin i.val → Bool) × (Fin i.val → Bool))) :=
          Equiv.prodCongr (Equiv.refl Bool) (Equiv.prodComm _ _)
        let e2 : ((Fin i.val → Bool) × (Fin i.val → Bool)) ≃
            ((Fin i.val → Bool) × (Fin i.val → Bool)) := Equiv.prodComm _ _
        have h1 : V.map (fun w => (w.2 i, Wi i w)) =
            (V.map (fun w => (w.2 i, (boolPrefix i w.2, boolPrefix i w.1)))).map e1 := by
          rw [probDist_map_comp]; rfl
        have h2 : (V.map (fun w => (w.2 i, Wi i w))).snd =
            ((V.map (fun w => (w.2 i, (boolPrefix i w.2, boolPrefix i w.1)))).snd).map e2 := by
          rw [probDist_snd_eq_map, probDist_snd_eq_map, probDist_map_comp, probDist_map_comp, probDist_map_comp]; rfl
        unfold condEntropy
        rw [h2, h1, Bridge.shannonEntropy_map_equiv e1, Bridge.shannonEntropy_map_equiv e2]
      have hR : (V.map (fun w => (w.2 i, (boolPrefix i w.2, boolPrefix i w.1)))).map (fun p => (p.1, p.2.1)) =
          V.snd.map (fun x => (x i, boolPrefix i x)) := by
        rw [probDist_snd_eq_map, probDist_map_comp, probDist_map_comp]; rfl
      rw [hL, hR] at h; exact h
    have hsum_XX' : ∑ i : Fin n, condEntropy (V.map (fun w => ((w.1 i, w.2 i), Wi i w))) = shannonEntropy V := by
      let ePair : ((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin n → Bool × Bool) :=
        { toFun := fun w i => (w.1 i, w.2 i)
          invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Bridge.shannonEntropy_map_equiv ePair V, shannonEntropy_vec_chain (V.map ePair)]
      apply sum_congr rfl; intro i _
      let ePref : (Fin i.val → Bool × Bool) ≃ ((Fin i.val → Bool) × (Fin i.val → Bool)) :=
        { toFun := fun f => (fun j => (f j).1, fun j => (f j).2)
          invFun := fun p j => (p.1 j, p.2 j)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let eAll : ((Bool × Bool) × (Fin i.val → Bool × Bool)) ≃
          ((Bool × Bool) × ((Fin i.val → Bool) × (Fin i.val → Bool))) :=
        Equiv.prodCongr (Equiv.refl _) ePref
      have h1 : V.map (fun w => ((w.1 i, w.2 i), Wi i w)) =
          ((V.map ePair).map (fun x => (x i, fun j : Fin i.val => x ⟨j.val, j.isLt.trans i.isLt⟩))).map eAll := by
        rw [probDist_map_comp, probDist_map_comp]; rfl
      have h2 : (V.map (fun w => ((w.1 i, w.2 i), Wi i w))).snd =
          (((V.map ePair).map (fun x => (x i, fun j : Fin i.val => x ⟨j.val, j.isLt.trans i.isLt⟩))).snd).map ePref := by
        rw [probDist_snd_eq_map, probDist_snd_eq_map, probDist_map_comp, probDist_map_comp, probDist_map_comp, probDist_map_comp]; rfl
      unfold condEntropy
      rw [h2, h1, Bridge.shannonEntropy_map_equiv eAll, Bridge.shannonEntropy_map_equiv ePref]
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left ?_ hlog2.le).trans hMI_le
    rw [sum_sub_distrib, sum_add_distrib, hsum_XX']
    unfold mutualInfo; linarith [hsum_X, hsum_X']
  -- Step 4: Conditional distribution given W_{<i} = u, Jensen for gibbsF, and binary Pinsker
  -- For each i : Fin n and u : (Fin i.val → Bool) × (Fin i.val → Bool), let P_W(u) = (V.map (Wi i)).pmf u
  -- On support P_W(u) > 0, define the conditional law π_{i, u} : ProbDist (Bool × Bool) of (X_i, X'_i) | W_{<i} = u.
  let PW (i : Fin n) : ProbDist ((Fin i.val → Bool) × (Fin i.val → Bool)) := V.map (Wi i)
  let condLaw (i : Fin n) (u : (Fin i.val → Bool) × (Fin i.val → Bool)) (hu : 0 < (PW i).pmf u) :
      ProbDist (Bool × Bool) :=
    { pmf := fun ab => (V.map (fun w => ((w.1 i, w.2 i), Wi i w))).pmf (ab, u) / (PW i).pmf u
      nonneg := fun ab => div_nonneg (ProbDist.nonneg _ _) hu.le
      sum_one := by
        rw [← sum_div, div_eq_one_iff_eq hu.ne']
        unfold PW ProbDist.map
        rw [sum_comm]
        apply sum_congr rfl; intro w _
        by_cases h : Wi i w = u
        · rw [if_pos h]
          have : ∑ ab : Bool × Bool, (if (w.1 i, w.2 i) = ab ∧ Wi i w = u then V.pmf w else 0) =
              V.pmf w := by
            simp only [h, and_true]
            rw [sum_ite_eq]; simp
          simpa [Prod.mk.injEq] using this
        · rw [if_neg h]
          apply sum_eq_zero; intro ab _; simp [Prod.mk.injEq, h] }
  -- For each i and u with PW i u > 0, define conditional means c(i,u), c'(i,u)
  let cMean (i : Fin n) (u : (Fin i.val → Bool) × (Fin i.val → Bool)) : ℝ :=
    if h : 0 < (PW i).pmf u then ∑ a : Bool, (condLaw i u h).fst.pmf a * sign a else 0
  let cMean' (i : Fin n) (u : (Fin i.val → Bool) × (Fin i.val → Bool)) : ℝ :=
    if h : 0 < (PW i).pmf u then ∑ b : Bool, (condLaw i u h).snd.pmf b * sign b else 0
  -- Identity: ∑_w V(w) X_i X'_i = ∑_u PW(u) (c c' + Cov(X_i, X'_i | W=u))
  have hcorr_decomp (i : Fin n) :
      (∑ w : (Fin n → Bool) × (Fin n → Bool), V.pmf w * (sign (w.1 i) * sign (w.2 i))) ≤
        (∑ u, (PW i).pmf u * (cMean i u * cMean' i u)) +
        ∑ u, if h : 0 < (PW i).pmf u then
          (PW i).pmf u * Real.sqrt (2 * (log 2 * mutualInfo (condLaw i u h)))
        else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Wi i) (fun _ _ => mem_univ _), ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    by_cases hu : 0 < (PW i).pmf u
    · rw [dif_pos hu]
      have hLHS : ∑ w ∈ univ.filter (fun w => Wi i w = u), V.pmf w * (sign (w.1 i) * sign (w.2 i)) =
          (PW i).pmf u * ∑ ab : Bool × Bool, (condLaw i u hu).pmf ab * (sign ab.1 * sign ab.2) := by
        rw [mul_sum]
        have hfib : ∑ w ∈ univ.filter (fun w => Wi i w = u), V.pmf w * (sign (w.1 i) * sign (w.2 i)) =
            ∑ ab : Bool × Bool, ∑ w ∈ (univ.filter (fun w => Wi i w = u)).filter (fun w => (w.1 i, w.2 i) = ab),
              V.pmf w * (sign (w.1 i) * sign (w.2 i)) :=
          (Finset.sum_fiberwise_of_maps_to (g := fun w : (Fin n → Bool) × (Fin n → Bool) => (w.1 i, w.2 i))
            (fun _ _ => mem_univ _) _).symm
        rw [hfib]
        apply sum_congr rfl; intro ab _
        have hconst : ∑ w ∈ (univ.filter (fun w => Wi i w = u)).filter (fun w => (w.1 i, w.2 i) = ab),
            V.pmf w * (sign (w.1 i) * sign (w.2 i)) =
            (∑ w ∈ univ.filter (fun w => ((w.1 i, w.2 i), Wi i w) = (ab, u)), V.pmf w) *
              (sign ab.1 * sign ab.2) := by
          rw [sum_mul]
          have hf_eq : (univ.filter (fun w => Wi i w = u)).filter (fun w => (w.1 i, w.2 i) = ab) =
              univ.filter (fun w => ((w.1 i, w.2 i), Wi i w) = (ab, u)) := by
            ext w; simp [Prod.mk.injEq, and_comm]
          rw [hf_eq]
          apply sum_congr rfl; intro w hw
          have := (mem_filter.mp hw).2
          have hab : (w.1 i, w.2 i) = ab := congrArg Prod.fst this
          have h1 : w.1 i = ab.1 := congrArg Prod.fst hab
          have h2 : w.2 i = ab.2 := congrArg Prod.snd hab
          rw [h1, h2]
        rw [hconst]
        dsimp only [condLaw, ProbDist.map]
        conv_rhs => rw [← mul_assoc, mul_div_cancel₀ _ hu.ne']
        congr 1
        rw [sum_filter]
        exact sum_congr rfl fun w _ => by by_cases h : ((w.1 i, w.2 i), Wi i w) = (ab, u) <;> simp [h]
      rw [hLHS]
      have hcov := binary_cov_le_sqrt_two_mi (condLaw i u hu)
      have hle := (abs_le.mp hcov).2
      dsimp only [cMean, cMean']; rw [dif_pos hu, dif_pos hu]
      nlinarith [hu]
    · rw [dif_neg hu]
      have hu0 : (PW i).pmf u = 0 := le_antisymm (not_lt.mp hu) ((PW i).nonneg u)
      have hzero : ∀ w ∈ univ.filter (fun w => Wi i w = u), V.pmf w = 0 := by
        intro w hw
        have hle : V.pmf w ≤ (PW i).pmf u := by
          dsimp only [PW, ProbDist.map]
          have := single_le_sum (f := fun x => if Wi i x = u then V.pmf x else 0)
            (fun x _ => by split_ifs; exact V.nonneg x; exact le_rfl) (mem_univ w)
          rw [if_pos (mem_filter.mp hw).2] at this
          convert this
        exact le_antisymm (hu0 ▸ hle) (V.nonneg w)
      have hsum0 : ∑ w ∈ univ.filter (fun w => Wi i w = u), V.pmf w * (sign (w.1 i) * sign (w.2 i)) = 0 :=
        Finset.sum_eq_zero fun w hw => by rw [hzero w hw, zero_mul]
      rw [hsum0, hu0, zero_mul, add_zero]
  -- Symmetry: ∑_u PW(u) c'(i,u)^2 = ∑_u PW(u) c(i,u)^2
  have hsym_c (i : Fin n) :
      ∑ u, (PW i).pmf u * cMean' i u ^ 2 = ∑ u, (PW i).pmf u * cMean i u ^ 2 := by
    let swapU : ((Fin i.val → Bool) × (Fin i.val → Bool)) ≃
        ((Fin i.val → Bool) × (Fin i.val → Bool)) := Equiv.prodComm _ _
    refine Fintype.sum_equiv swapU _ _ (fun u => ?_)
    have hPW_swap : (PW i).pmf (swapU u) = (PW i).pmf u := by
      dsimp only [PW, ProbDist.map]
      refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun w => ?_)
      have hiff : Wi i w = swapU u ↔ Wi i ((Equiv.prodComm _ _) w) = u := by
        dsimp only [Wi, swapU, Equiv.prodComm_apply, Prod.swap]
        constructor <;> rintro h
        · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      by_cases hw : Wi i w = swapU u
      · rw [if_pos hw, if_pos (hiff.mp hw)]; exact hsym w.1 w.2
      · rw [if_neg hw, if_neg (mt hiff.mpr hw)]
    rw [hPW_swap]
    by_cases hu : 0 < (PW i).pmf u
    · have hu' : 0 < (PW i).pmf (swapU u) := hPW_swap.symm ▸ hu
      dsimp only [cMean, cMean']; rw [dif_pos hu, dif_pos hu']
      congr 2
      apply sum_congr rfl; intro b _
      congr 1
      -- (condLaw i u hu).snd.pmf b = (condLaw i (swapU u) hu').fst.pmf b
      dsimp only [ProbDist.snd, ProbDist.fst, condLaw]
      simp only [hPW_swap]
      rw [← sum_div, ← sum_div]
      congr 1
      apply sum_congr rfl; intro a _
      dsimp only [ProbDist.map]
      refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun w => ?_)
      have hiff : ((w.1 i, w.2 i), Wi i w) = ((a, b), u) ↔
          ((((Equiv.prodComm _ _) w).1 i, ((Equiv.prodComm _ _) w).2 i), Wi i ((Equiv.prodComm _ _) w)) = ((b, a), swapU u) := by
        dsimp only [Wi, swapU, Equiv.prodComm_apply, Prod.swap]
        constructor <;> rintro h
        · have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          exact Prod.ext (Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1))
            (Prod.ext (congrArg Prod.snd h2) (congrArg Prod.fst h2))
        · have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          exact Prod.ext (Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1))
            (Prod.ext (congrArg Prod.snd h2) (congrArg Prod.fst h2))
      by_cases hw : ((w.1 i, w.2 i), Wi i w) = ((a, b), u)
      · rw [if_pos hw, if_pos (hiff.mp hw)]; exact hsym w.1 w.2
      · rw [if_neg hw, if_neg (mt hiff.mpr hw)]
    · rw [le_antisymm (not_lt.mp hu) ((PW i).nonneg u), zero_mul, zero_mul]
  -- Cauchy-Schwarz: ∑_u PW(u) c c' ≤ ∑_u PW(u) c^2
  have hcs_mean (i : Fin n) :
      ∑ u, (PW i).pmf u * (cMean i u * cMean' i u) ≤ ∑ u, (PW i).pmf u * cMean i u ^ 2 := by
    have h1 : ∀ u, (PW i).pmf u * (cMean i u * cMean' i u) ≤
        (1 / 2 : ℝ) * ((PW i).pmf u * cMean i u ^ 2 + (PW i).pmf u * cMean' i u ^ 2) := by
      intro u; nlinarith [sq_nonneg (cMean i u - cMean' i u), (PW i).nonneg u]
    calc
      ∑ u, (PW i).pmf u * (cMean i u * cMean' i u)
          ≤ ∑ u, (1 / 2 : ℝ) * ((PW i).pmf u * cMean i u ^ 2 + (PW i).pmf u * cMean' i u ^ 2) :=
        sum_le_sum fun u _ => h1 u
      _ = (1 / 2 : ℝ) * ((∑ u, (PW i).pmf u * cMean i u ^ 2) + ∑ u, (PW i).pmf u * cMean' i u ^ 2) := by
        rw [← mul_sum, sum_add_distrib]
      _ = ∑ u, (PW i).pmf u * cMean i u ^ 2 := by rw [hsym_c i]; ring
  -- Part A: Bound (1/n) ∑_i ∑_u PW(u) c(i, u)^2 ≤ gibbsFInv (min (log 2) (log(1/p)/n + z))
  have hmean_bound :
      (1 / (n : ℝ)) * ∑ i : Fin n, ∑ u, (PW i).pmf u * cMean i u ^ 2 ≤
        gibbsFInv (min (log 2) (log (1 / p) / (n : ℝ) + z)) := by
    let avgC2 : ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, ∑ u, (PW i).pmf u * cMean i u ^ 2
    have hc_mem (i : Fin n) (u : (Fin i.val → Bool) × (Fin i.val → Bool)) :
        cMean i u ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨sq_nonneg _, ?_⟩
      dsimp only [cMean]
      split_ifs with hu
      · have h1 : |∑ a : Bool, (condLaw i u hu).fst.pmf a * sign a| ≤ 1 := by
          calc
            _ ≤ ∑ a : Bool, |(condLaw i u hu).fst.pmf a * sign a| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ a : Bool, (condLaw i u hu).fst.pmf a := by
              apply sum_congr rfl; intro a _
              rw [abs_mul, abs_of_nonneg ((condLaw i u hu).fst.nonneg a)]
              cases a <;> norm_num [sign]
            _ = 1 := (condLaw i u hu).fst.sum_one
        have ⟨hlo, hhi⟩ := abs_le.mp h1
        nlinarith
      · norm_num
    have havg_mem : avgC2 ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact mul_nonneg (by positivity) (sum_nonneg fun i _ => sum_nonneg fun u _ =>
          mul_nonneg ((PW i).nonneg u) (sq_nonneg _))
      · calc
          avgC2 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, ∑ u, (PW i).pmf u * 1 :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun u _ =>
              mul_le_mul_of_nonneg_left (hc_mem i u).2 ((PW i).nonneg u)) (by positivity)
          _ = 1 := by
            simp_rw [mul_one, (PW _).sum_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
    -- For each (i, u) with hu : PW i u > 0, gibbsF (cMean i u ^ 2) = log 2 - log 2 * H((condLaw i u hu).fst)
    have hgibbs_eq (i : Fin n) (u : (Fin i.val → Bool) × (Fin i.val → Bool)) (hu : 0 < (PW i).pmf u) :
        gibbsF (cMean i u ^ 2) = log 2 - log 2 * shannonEntropy (condLaw i u hu).fst := by
      let q1 := (condLaw i u hu).fst.pmf true
      let q0 := (condLaw i u hu).fst.pmf false
      have hq_sum : q0 + q1 = 1 := by
        have := (condLaw i u hu).fst.sum_one; rw [Fintype.sum_bool] at this; linarith
      have hc_val : cMean i u = q0 - q1 := by
        dsimp only [cMean]; rw [dif_pos hu, Fintype.sum_bool]; dsimp only [q0, q1]; simp [sign]; ring
      have hsq : Real.sqrt (cMean i u ^ 2) = |q0 - q1| := by rw [hc_val, Real.sqrt_sq_eq_abs]
      have hH_eq : log 2 * shannonEntropy (condLaw i u hu).fst = binaryEntropyNats q1 := by
        rw [binaryEntropyNats_eq_bits ⟨(condLaw i u hu).fst.nonneg true, by linarith [(condLaw i u hu).fst.nonneg false]⟩]
        congr 1
        unfold shannonEntropy binaryEntropy
        rw [Fintype.sum_bool]
        have hq0_eq : q0 = 1 - q1 := by linarith
        dsimp only [q0, q1] at hq0_eq ⊢; rw [hq0_eq]
      rw [hH_eq]
      unfold gibbsF; rw [hsq]
      congr 1
      rcases le_total q1 q0 with hle | hge
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        have : (1 - (q0 - q1)) / 2 = q1 := by linarith
        rw [this]
      · rw [abs_of_nonpos (sub_nonpos.mpr hge)]
        have : (1 - -(q0 - q1)) / 2 = 1 - q1 := by linarith
        rw [this]
        unfold binaryEntropyNats; rw [show 1 - (1 - q1) = q1 by ring]; ring
    -- Apply Jensen for convex gibbsF over (i, u)
    have hjensen_i (i : Fin n) :
        gibbsF (∑ u, (PW i).pmf u * cMean i u ^ 2) ≤
          log 2 - log 2 * condEntropy (V.map (fun w => (w.1 i, Wi i w))) := by
      have hconv := gibbsF_strictConvexOn.convexOn
      have hj := hconv.map_sum_le (fun u _ => (PW i).nonneg u) (PW i).sum_one (fun u _ => hc_mem i u)
      simp only [smul_eq_mul] at hj
      have hcond_i : condEntropy (V.map (fun w => (w.1 i, Wi i w))) =
          ∑ u, if h : 0 < (PW i).pmf u then (PW i).pmf u * shannonEntropy (condLaw i u h).fst else 0 := by
        have hsnd_eq : (V.map (fun w => (w.1 i, Wi i w))).snd = PW i := by
          rw [probDist_snd_eq_map, probDist_map_comp]; rfl
        have hcd := condEntropy_decomp (V.map (fun w => (w.1 i, Wi i w)))
          (fun u hu => (condLaw i u (by rwa [← hsnd_eq])).fst)
          (fun u hu a => by
            conv_rhs => rw [hsnd_eq]
            dsimp only [ProbDist.fst, ProbDist.map, condLaw]
            rw [← sum_div]
            congr 1
            rw [sum_comm]
            apply sum_congr rfl; intro x _
            rw [Fintype.sum_bool]
            rcases Bool.eq_false_or_eq_true (x.2 i) with h2 | h2 <;> simp [h2, Prod.mk.injEq])
        rw [hcd]
        apply sum_congr rfl; intro u _
        by_cases hu : 0 < (PW i).pmf u
        · have hu' : 0 < (V.map (fun w => (w.1 i, Wi i w))).snd.pmf u := by rwa [hsnd_eq]
          rw [dif_pos hu', dif_pos hu]
          exact congrArg (· * shannonEntropy (condLaw i u hu).fst) (congrArg (fun R : ProbDist _ => R.pmf u) hsnd_eq)
        · have hu' : ¬ 0 < (V.map (fun w => (w.1 i, Wi i w))).snd.pmf u := by rwa [hsnd_eq]
          rw [dif_neg hu', dif_neg hu]
      calc
        gibbsF (∑ u, (PW i).pmf u * cMean i u ^ 2)
            ≤ ∑ u, (PW i).pmf u * gibbsF (cMean i u ^ 2) := hj
        _ = ∑ u, if h : 0 < (PW i).pmf u then
              (PW i).pmf u * (log 2 - log 2 * shannonEntropy (condLaw i u h).fst) else 0 := by
            apply sum_congr rfl; intro u _
            by_cases hu : 0 < (PW i).pmf u
            · rw [dif_pos hu, hgibbs_eq i u hu]
            · rw [dif_neg hu, le_antisymm (not_lt.mp hu) ((PW i).nonneg u), zero_mul]
        _ = log 2 - log 2 * condEntropy (V.map (fun w => (w.1 i, Wi i w))) := by
            rw [hcond_i, mul_sum]
            have htot : log 2 = ∑ u, if 0 < (PW i).pmf u then (PW i).pmf u * log 2 else 0 := by
              have h1 : log 2 = ∑ u, (PW i).pmf u * log 2 := by rw [← sum_mul, (PW i).sum_one, one_mul]
              conv_lhs => rw [h1]
              apply sum_congr rfl; intro u _
              by_cases hu : 0 < (PW i).pmf u
              · rw [if_pos hu]
              · rw [if_neg hu, le_antisymm (not_lt.mp hu) ((PW i).nonneg u), zero_mul]
            conv_rhs => lhs; rw [htot]
            rw [← sum_sub_distrib]
            apply sum_congr rfl; intro u _
            by_cases hu : 0 < (PW i).pmf u
            · simp only [hu, ↓reduceIte, ↓reduceDIte]; ring
            · simp only [hu, ↓reduceIte, ↓reduceDIte]; ring
    have hjensen_all : gibbsF avgC2 ≤ log (1 / p) / (n : ℝ) + z := by
      have hconv := gibbsF_strictConvexOn.convexOn
      have hw_nn : ∀ _i ∈ (univ : Finset (Fin n)), 0 ≤ (1 : ℝ) / n := fun _ _ => by positivity
      have hw_sum : ∑ _i ∈ (univ : Finset (Fin n)), (1 : ℝ) / n = 1 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne']
      have hi_mem : ∀ i ∈ (univ : Finset (Fin n)), ∑ u, (PW i).pmf u * cMean i u ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
        intro i _
        refine ⟨sum_nonneg fun u _ => mul_nonneg ((PW i).nonneg u) (sq_nonneg _), ?_⟩
        calc
          _ ≤ ∑ u, (PW i).pmf u * 1 := sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hc_mem i u).2 ((PW i).nonneg u)
          _ = 1 := by simp [(PW i).sum_one]
      have hj := hconv.map_sum_le hw_nn hw_sum hi_mem
      simp only [smul_eq_mul, ← mul_sum] at hj
      have hlogp : log (1 / p) = (n : ℝ) * log 2 - log (A.card : ℝ) := by
        dsimp [p]
        rw [one_div_div, Real.log_div (by positivity) hAcard_pos.ne', Real.log_pow]
      calc
        gibbsF avgC2
            ≤ (1 / (n : ℝ)) * ∑ i : Fin n, gibbsF (∑ u, (PW i).pmf u * cMean i u ^ 2) := hj
        _ ≤ (1 / (n : ℝ)) * ∑ i : Fin n, (log 2 - log 2 * condEntropy (V.map (fun w => (w.1 i, Wi i w)))) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hjensen_i i) (by positivity)
        _ = log 2 - (1 / (n : ℝ)) * ∑ i : Fin n, log 2 * condEntropy (V.map (fun w => (w.1 i, Wi i w))) := by
          rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
          field_simp [hn_pos.ne']
        _ ≤ log 2 - (1 / (n : ℝ)) * (log (A.card : ℝ) - (n : ℝ) * z) := by
          have := mul_le_mul_of_nonneg_left hchain_ent (by positivity : 0 ≤ 1 / (n : ℝ))
          linarith
        _ = log (1 / p) / (n : ℝ) + z := by rw [hlogp]; field_simp [hn_pos.ne']; ring
    -- Apply gibbsFInv_mono to gibbsF avgC2 ≤ min (log 2) (log(1/p)/n + z)
    have hfg_le_log2 : gibbsF avgC2 ≤ log 2 := by
      rw [← gibbsF_one]
      exact gibbsF_strictMonoOn.monotoneOn havg_mem ⟨by norm_num, le_rfl⟩ havg_mem.2
    have hfg_ge0 : 0 ≤ gibbsF avgC2 := by
      rw [← gibbsF_zero]
      exact gibbsF_strictMonoOn.monotoneOn ⟨le_rfl, by norm_num⟩ havg_mem havg_mem.1
    have hmin_mem : min (log 2) (log (1 / p) / (n : ℝ) + z) ∈ Set.Icc (0 : ℝ) (log 2) :=
      ⟨hfg_ge0.trans (le_min hfg_le_log2 hjensen_all), min_le_left _ _⟩
    have hmono := gibbsFInv_mono ⟨hfg_ge0, hfg_le_log2⟩ hmin_mem (le_min hfg_le_log2 hjensen_all)
    rwa [gibbsFInv_gibbsF havg_mem] at hmono
  -- Part B: Bound (1/n) ∑_i ∑_u PW(u) √(2 log 2 * I(X_i; X'_i | W=u)) ≤ √(2z) by Cauchy-Schwarz!
  have hcov_bound :
      (1 / (n : ℝ)) * ∑ i : Fin n, ∑ u,
        (if h : 0 < (PW i).pmf u then
          (PW i).pmf u * Real.sqrt (2 * (log 2 * mutualInfo (condLaw i u h)))
        else 0) ≤ Real.sqrt (2 * z) := by
    -- By Cauchy-Schwarz: (∑_i ∑_u (PW i u / n) * √(2 log 2 I_{i,u}))^2 ≤ (1/n) ∑_i ∑_u PW i u * (2 log 2 I_{i,u}) ≤ 2 z
    have hcs_i (i : Fin n) :
        (∑ u, if h : 0 < (PW i).pmf u then
            (PW i).pmf u * Real.sqrt (2 * (log 2 * mutualInfo (condLaw i u h)))
          else 0) ^ 2 ≤
          ∑ u, if h : 0 < (PW i).pmf u then
            (PW i).pmf u * (2 * (log 2 * mutualInfo (condLaw i u h)))
          else 0 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ
        (fun u => Real.sqrt ((PW i).pmf u))
        (fun u => if h : 0 < (PW i).pmf u then
          Real.sqrt ((PW i).pmf u) * Real.sqrt (2 * (log 2 * mutualInfo (condLaw i u h))) else 0)
      have h1 : (∑ u, Real.sqrt ((PW i).pmf u) *
          (if h : 0 < (PW i).pmf u then
            Real.sqrt ((PW i).pmf u) * Real.sqrt (2 * (log 2 * mutualInfo (condLaw i u h))) else 0)) =
          ∑ u, if h : 0 < (PW i).pmf u then
            (PW i).pmf u * Real.sqrt (2 * (log 2 * mutualInfo (condLaw i u h))) else 0 := by
        apply sum_congr rfl; intro u _
        split_ifs with hu
        · rw [← mul_assoc, Real.mul_self_sqrt ((PW i).nonneg u)]
        · simp
      have h2 : ∑ u, Real.sqrt ((PW i).pmf u) ^ 2 = 1 := by
        simp_rw [Real.sq_sqrt ((PW i).nonneg _), (PW i).sum_one]
      have h3 : ∑ u, (if h : 0 < (PW i).pmf u then
            Real.sqrt ((PW i).pmf u) * Real.sqrt (2 * (log 2 * mutualInfo (condLaw i u h))) else 0) ^ 2 =
          ∑ u, if h : 0 < (PW i).pmf u then
            (PW i).pmf u * (2 * (log 2 * mutualInfo (condLaw i u h))) else 0 := by
        apply sum_congr rfl; intro u _
        split_ifs with hu
        · rw [mul_pow, Real.sq_sqrt ((PW i).nonneg u),
            Real.sq_sqrt (mul_nonneg (by norm_num) (mul_nonneg hlog2.le (Bridge.mutualInfo_nonneg _)))]
        · simp
      rw [h1, h2, one_mul, h3] at hcs; exact hcs
    -- Relate ∑_u PW(u) mutualInfo(condLaw i u h) to H(X_i|W) + H(X'_i|W) - H(X_i, X'_i|W)
    have hmi_i (i : Fin n) :
        ∑ u, (if h : 0 < (PW i).pmf u then (PW i).pmf u * mutualInfo (condLaw i u h) else 0) =
          condEntropy (V.map (fun w => (w.1 i, Wi i w))) +
          condEntropy (V.map (fun w => (w.2 i, Wi i w))) -
          condEntropy (V.map (fun w => ((w.1 i, w.2 i), Wi i w))) := by
      have h1 : condEntropy (V.map (fun w => (w.1 i, Wi i w))) =
          ∑ u, if h : 0 < (PW i).pmf u then (PW i).pmf u * shannonEntropy (condLaw i u h).fst else 0 := by
        have hsnd_eq : (V.map (fun w => (w.1 i, Wi i w))).snd = PW i := by
          rw [probDist_snd_eq_map, probDist_map_comp]; rfl
        have hcd := condEntropy_decomp (V.map (fun w => (w.1 i, Wi i w)))
          (fun u hu => (condLaw i u (by rwa [← hsnd_eq])).fst)
          (fun u hu a => by
            conv_rhs => rw [hsnd_eq]
            dsimp only [ProbDist.fst, ProbDist.map, condLaw]
            rw [← sum_div]; congr 1
            rw [sum_comm]; apply sum_congr rfl; intro x _
            rw [Fintype.sum_bool]; rcases Bool.eq_false_or_eq_true (x.2 i) with h2 | h2 <;> simp [h2, Prod.mk.injEq])
        rw [hcd]; apply sum_congr rfl; intro u _
        by_cases hu : 0 < (PW i).pmf u
        · have hu' : 0 < (V.map (fun w => (w.1 i, Wi i w))).snd.pmf u := by rwa [hsnd_eq]
          rw [dif_pos hu', dif_pos hu]
          exact congrArg (· * shannonEntropy (condLaw i u hu).fst) (congrArg (fun R : ProbDist _ => R.pmf u) hsnd_eq)
        · have hu' : ¬ 0 < (V.map (fun w => (w.1 i, Wi i w))).snd.pmf u := by rwa [hsnd_eq]
          rw [dif_neg hu', dif_neg hu]
      have h2 : condEntropy (V.map (fun w => (w.2 i, Wi i w))) =
          ∑ u, if h : 0 < (PW i).pmf u then (PW i).pmf u * shannonEntropy (condLaw i u h).snd else 0 := by
        have hsnd_eq : (V.map (fun w => (w.2 i, Wi i w))).snd = PW i := by
          rw [probDist_snd_eq_map, probDist_map_comp]; rfl
        have hcd := condEntropy_decomp (V.map (fun w => (w.2 i, Wi i w)))
          (fun u hu => (condLaw i u (by rwa [← hsnd_eq])).snd)
          (fun u hu b => by
            conv_rhs => rw [hsnd_eq]
            dsimp only [ProbDist.snd, ProbDist.map, condLaw]
            rw [← sum_div]; congr 1
            rw [sum_comm]; apply sum_congr rfl; intro x _
            rw [Fintype.sum_bool]; rcases Bool.eq_false_or_eq_true (x.1 i) with h1' | h1' <;> simp [h1', Prod.mk.injEq])
        rw [hcd]; apply sum_congr rfl; intro u _
        by_cases hu : 0 < (PW i).pmf u
        · have hu' : 0 < (V.map (fun w => (w.2 i, Wi i w))).snd.pmf u := by rwa [hsnd_eq]
          rw [dif_pos hu', dif_pos hu]
          exact congrArg (· * shannonEntropy (condLaw i u hu).snd) (congrArg (fun R : ProbDist _ => R.pmf u) hsnd_eq)
        · have hu' : ¬ 0 < (V.map (fun w => (w.2 i, Wi i w))).snd.pmf u := by rwa [hsnd_eq]
          rw [dif_neg hu', dif_neg hu]
      have h3 : condEntropy (V.map (fun w => ((w.1 i, w.2 i), Wi i w))) =
          ∑ u, if h : 0 < (PW i).pmf u then (PW i).pmf u * shannonEntropy (condLaw i u h) else 0 := by
        have hsnd_eq : (V.map (fun w => ((w.1 i, w.2 i), Wi i w))).snd = PW i := by
          rw [probDist_snd_eq_map, probDist_map_comp]; rfl
        have hcd := condEntropy_decomp (V.map (fun w => ((w.1 i, w.2 i), Wi i w)))
          (fun u hu => condLaw i u (by rwa [← hsnd_eq]))
          (fun u hu ab => by conv_rhs => rw [hsnd_eq]; rfl)
        rw [hcd]; apply sum_congr rfl; intro u _
        by_cases hu : 0 < (PW i).pmf u
        · have hu' : 0 < (V.map (fun w => ((w.1 i, w.2 i), Wi i w))).snd.pmf u := by rwa [hsnd_eq]
          rw [dif_pos hu', dif_pos hu]
          exact congrArg (· * shannonEntropy (condLaw i u hu)) (congrArg (fun R : ProbDist _ => R.pmf u) hsnd_eq)
        · have hu' : ¬ 0 < (V.map (fun w => ((w.1 i, w.2 i), Wi i w))).snd.pmf u := by rwa [hsnd_eq]
          rw [dif_neg hu', dif_neg hu]
      rw [h1, h2, h3, ← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl; intro u _
      by_cases hu : 0 < (PW i).pmf u
      · rw [dif_pos hu, dif_pos hu, dif_pos hu, dif_pos hu]; unfold mutualInfo; ring
      · rw [dif_neg hu, dif_neg hu, dif_neg hu, dif_neg hu]; ring
    -- Apply Cauchy-Schwarz over i : Fin n
    let Si (i : Fin n) : ℝ := ∑ u, if h : 0 < (PW i).pmf u then
      (PW i).pmf u * Real.sqrt (2 * (log 2 * mutualInfo (condLaw i u h))) else 0
    have hSi_nn : ∀ i, 0 ≤ Si i := fun i => sum_nonneg fun u _ => by
      split_ifs
      · exact mul_nonneg ((PW i).nonneg u) (Real.sqrt_nonneg _)
      · exact le_rfl
    have hcs_n := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) (fun _ => (1 : ℝ)) Si
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs_n
    have hsum_sq : ∑ i : Fin n, Si i ^ 2 ≤ 2 * ((n : ℝ) * z) := by
      calc
        ∑ i : Fin n, Si i ^ 2
            ≤ ∑ i : Fin n, ∑ u, if h : 0 < (PW i).pmf u then
                (PW i).pmf u * (2 * (log 2 * mutualInfo (condLaw i u h))) else 0 :=
              sum_le_sum fun i _ => hcs_i i
        _ = 2 * ∑ i : Fin n, log 2 *
              ∑ u, (if h : 0 < (PW i).pmf u then (PW i).pmf u * mutualInfo (condLaw i u h) else 0) := by
              rw [mul_sum]
              apply sum_congr rfl; intro i _
              rw [mul_sum, mul_sum]
              apply sum_congr rfl; intro u _
              split_ifs <;> ring
        _ = 2 * ∑ i : Fin n, log 2 *
              (condEntropy (V.map (fun w => (w.1 i, Wi i w))) +
               condEntropy (V.map (fun w => (w.2 i, Wi i w))) -
               condEntropy (V.map (fun w => ((w.1 i, w.2 i), Wi i w)))) := by
              congr 1; apply sum_congr rfl; intro i _; rw [hmi_i i]
        _ ≤ 2 * ((n : ℝ) * z) := mul_le_mul_of_nonneg_left hchain_mi (by norm_num)
    have hLHS_nn : 0 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, Si i :=
      mul_nonneg (by positivity) (sum_nonneg fun i _ => hSi_nn i)
    rw [Real.le_sqrt hLHS_nn (by positivity)]
    rw [mul_pow, one_div_pow, one_div, inv_mul_le_iff₀ (sq_pos_of_pos hn_pos)]
    have h1 : (∑ i : Fin n, Si i) ^ 2 ≤ (n : ℝ) * (2 * ((n : ℝ) * z)) :=
      hcs_n.trans (mul_le_mul_of_nonneg_left hsum_sq hn_pos.le)
    nlinarith [h1]
  -- Combine hcorr_decomp, hcs_mean, hmean_bound, hcov_bound!
  calc
    (1 / (n : ℝ)) * ∑ i : Fin n, ∑ w, V.pmf w * (sign (w.1 i) * sign (w.2 i))
        ≤ (1 / (n : ℝ)) * ∑ i : Fin n,
            ((∑ u, (PW i).pmf u * (cMean i u * cMean' i u)) +
             ∑ u, if h : 0 < (PW i).pmf u then
               (PW i).pmf u * Real.sqrt (2 * (log 2 * mutualInfo (condLaw i u h))) else 0) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hcorr_decomp i) (by positivity)
    _ = ((1 / (n : ℝ)) * ∑ i : Fin n, ∑ u, (PW i).pmf u * (cMean i u * cMean' i u)) +
        ((1 / (n : ℝ)) * ∑ i : Fin n, ∑ u, if h : 0 < (PW i).pmf u then
          (PW i).pmf u * Real.sqrt (2 * (log 2 * mutualInfo (condLaw i u h))) else 0) := by
          rw [sum_add_distrib, mul_add]
    _ ≤ ((1 / (n : ℝ)) * ∑ i : Fin n, ∑ u, (PW i).pmf u * cMean i u ^ 2) +
        Real.sqrt (2 * z) :=
          add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hcs_mean i) (by positivity)) hcov_bound
    _ ≤ gibbsFInv (min (log 2) (log (1 / p) / (n : ℝ) + z)) + Real.sqrt (2 * z) :=
          add_le_add hmean_bound le_rfl

end

end InfoTheory.PaperProofs.SparseParityBlackboardThresholds
