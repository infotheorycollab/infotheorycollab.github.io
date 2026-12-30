import InfoTheory.PaperProofs.QubitPrivateQuantumGapSupport.RankTwo
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The entropy of a qubit state is a monotone concave function of its determinant. -/

noncomputable section
namespace InfoTheory.PaperProofs.QubitPrivateQuantumGap
open Matrix InfoTheory.PaperProofs.SuperactivationQubitChannels
open scoped Matrix ComplexOrder ComplexConjugate

/-- Binary entropy in bits. -/
def hb (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2

lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma negPLogP_eq {x : ℝ} (hx : 0 ≤ x) : negPLogP x = Real.negMulLog x / Real.log 2 := by
  rcases hx.eq_or_lt with h | h
  · simp [← h, negPLogP]
  · simp only [negPLogP, if_neg (not_le.mpr h), log2, Real.negMulLog]
    ring

lemma hb_eq {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : hb p = negPLogP p + negPLogP (1 - p) := by
  rw [negPLogP_eq h0, negPLogP_eq (by linarith), hb, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

lemma hb_symm (p : ℝ) : hb (1 - p) = hb p := by rw [hb, hb, Real.binEntropy_one_sub]

lemma hb_half : hb (1/2) = 1 := by
  have h : Real.binEntropy (1/2) = Real.log 2 := by
    simpa [one_div] using Real.binEntropy_two_inv
  rw [hb, h, div_self log2_pos.ne']

lemma hb_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ hb p :=
  div_nonneg (Real.binEntropy_nonneg h0 h1) log2_pos.le

lemma hb_le_one (p : ℝ) : hb p ≤ 1 := by
  rw [hb, div_le_one log2_pos]; exact Real.binEntropy_le_log_two

lemma hb_mono {p q : ℝ} (h0 : 0 ≤ p) (h : p ≤ q) (h1 : q ≤ 1/2) : hb p ≤ hb q := by
  apply div_le_div_of_nonneg_right _ log2_pos.le
  exact Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by rw [← one_div]; linarith⟩
    ⟨h0.trans h, by rw [← one_div]; exact h1⟩ h

lemma hb_cont : Continuous hb := Real.binEntropy_continuous.div_const _

/-- Entropy of a qubit state as a function of four times its determinant. -/
def phi (y : ℝ) : ℝ := hb ((1 - Real.sqrt (1 - y)) / 2)

lemma phi_param {x : ℝ} (h : x ≤ 1/2) : phi (4 * (x * (1 - x))) = hb x := by
  have hs : Real.sqrt (1 - 4 * (x * (1 - x))) = 1 - 2 * x := by
    rw [show 1 - 4 * (x * (1 - x)) = (1 - 2 * x)^2 by ring]
    exact Real.sqrt_sq (by linarith)
  rw [phi, hs]; congr 1; ring

lemma phi_one : phi 1 = 1 := by
  have := hb_half
  rw [phi, sub_self, Real.sqrt_zero, sub_zero]; exact this

lemma phi_le_one (y : ℝ) : phi y ≤ 1 := hb_le_one _

lemma phi_mono {y z : ℝ} (h0 : 0 ≤ y) (h : y ≤ z) : phi y ≤ phi z := by
  have h1 := Real.sqrt_le_sqrt (show 1 - z ≤ 1 - y by linarith)
  have h2 : Real.sqrt (1 - y) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith
  have h3 := Real.sqrt_nonneg (1 - z)
  exact hb_mono (by linarith) (by linarith) (by linarith)

lemma log_ratio_mono {s t : ℝ} (hs : 0 < s) (h : s ≤ t) (ht : t < 1) :
    (Real.log (1 + s) - Real.log (1 - s)) / s ≤ (Real.log (1 + t) - Real.log (1 - t)) / t := by
  have ht0 : 0 < t := hs.trans_le h
  have key (u : ℝ) (h0 : 0 < u) (h1 : u < 1) :
      HasSum (fun k : ℕ => 2 * (1 / (2 * (k:ℝ) + 1)) * u^(2*k))
        ((Real.log (1 + u) - Real.log (1 - u)) / u) := by
    have := (Real.hasSum_log_sub_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, h1⟩)).div_const u
    have e : (fun k : ℕ => 2 * (1 / (2 * (k:ℝ) + 1)) * u^(2*k)) =
        fun k : ℕ => 2 * (1 / (2 * (k:ℝ) + 1)) * u^(2*k+1) / u := by
      funext k
      rw [pow_succ, ← mul_assoc, mul_div_assoc, div_self h0.ne', mul_one]
    rw [e]; exact this
  refine hasSum_le (fun k => ?_) (key s hs (h.trans_lt ht)) (key t ht0 ht)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le h _) (by positivity)

lemma phi_deriv {y : ℝ} (h : y ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt phi ((Real.log (1 + Real.sqrt (1 - y)) - Real.log (1 - Real.sqrt (1 - y))) /
      Real.sqrt (1 - y) / (4 * Real.log 2)) y := by
  have hy : 0 < 1 - y := by linarith [h.2]
  have hs := Real.sqrt_pos.mpr hy
  have hs1 : Real.sqrt (1 - y) < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith [h.1]
  have hd : HasDerivAt (fun y : ℝ => (1 - Real.sqrt (1 - y)) / 2)
      (1 / (4 * Real.sqrt (1 - y))) y := by
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub 1
    have h2 := ((h1.sqrt hy.ne').const_sub 1).div_const 2
    convert h2 using 1
    field_simp; ring
  have he := Real.hasDerivAt_binEntropy (p := (1 - Real.sqrt (1 - y)) / 2)
    (by intro hh; linarith) (by intro hh; linarith)
  have hc := (he.comp y hd).div_const (Real.log 2)
  have hl : Real.log (1 - (1 - Real.sqrt (1 - y)) / 2) - Real.log ((1 - Real.sqrt (1 - y)) / 2) =
      Real.log (1 + Real.sqrt (1 - y)) - Real.log (1 - Real.sqrt (1 - y)) := by
    rw [show 1 - (1 - Real.sqrt (1 - y)) / 2 = (1 + Real.sqrt (1 - y)) / 2 by ring,
      Real.log_div (by linarith) (by norm_num), Real.log_div (by linarith) (by norm_num)]
    ring
  rw [hl] at hc
  refine hc.congr_deriv ?_
  field_simp

lemma phi_concave : ConcaveOn ℝ (Set.Icc 0 1) phi := by
  have hcont : Continuous phi := by unfold phi; exact hb_cont.comp (by fun_prop)
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1) hcont.continuousOn ?_ ?_
  · rw [interior_Icc]
    exact fun y hy => (phi_deriv hy).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro y hy z hz hyz
    rw [(phi_deriv hy).deriv, (phi_deriv hz).deriv]
    apply div_le_div_of_nonneg_right _ (by have := log2_pos; positivity)
    apply log_ratio_mono (Real.sqrt_pos.mpr (by linarith [hz.2]))
      (Real.sqrt_le_sqrt (by linarith))
    rw [Real.sqrt_lt' one_pos]; linarith [hy.1]

lemma S_qubit {ρ : Op Qb} (h : IsState ρ) : S ρ = phi (4 * ρ.det.re) := by
  have hs := h.spectrum.sum_one
  have hdet : ρ.det.re = h.spectrum.pmf 0 * h.spectrum.pmf 1 := by
    have := h.1.isHermitian.det_eq_prod_eigenvalues
    rw [this, Fin.prod_univ_two]
    simp [IsState.spectrum]
  have h0 := h.spectrum.nonneg 0
  have h1 := h.spectrum.nonneg 1
  rw [Fin.sum_univ_two] at hs
  rw [S_eq h, shannonEntropy, Fin.sum_univ_two, hdet]
  generalize h.spectrum.pmf 0 = a at *
  generalize h.spectrum.pmf 1 = b at *
  obtain rfl : b = 1 - a := by linarith
  rw [← hb_eq h0 (by linarith)]
  rcases le_total a (1/2) with ha | ha
  · rw [phi_param ha]
  · rw [show a * (1 - a) = (1 - a) * (1 - (1 - a)) by ring, phi_param (by linarith), hb_symm]

lemma qubit_entries {ρ : Op Qb} (h : IsState ρ) :
    ρ.det.re = (ρ 0 0).re * (1 - (ρ 0 0).re) - Complex.normSq (ρ 0 1) ∧
    (ρ * ρ).trace.re = 1 - 2 * ρ.det.re ∧ (ρ 1 1).re = 1 - (ρ 0 0).re := by
  have h10 : ρ 1 0 = conj (ρ 0 1) := (h.1.isHermitian.apply 1 0).symm
  have i0 : (ρ 0 0).im = 0 := by
    have := congrArg Complex.im (h.1.isHermitian.apply 0 0); simp at this; linarith
  have i1 : (ρ 1 1).im = 0 := by
    have := congrArg Complex.im (h.1.isHermitian.apply 1 1); simp at this; linarith
  have ht : (ρ 0 0).re + (ρ 1 1).re = 1 := by
    have := congrArg Complex.re h.2
    simpa [Matrix.trace, Fin.sum_univ_two] using this
  have ht' : (ρ 1 1).re = 1 - (ρ 0 0).re := by linarith
  refine ⟨?_, ?_, ht'⟩
  · rw [Matrix.det_fin_two, h10]
    simp [Complex.mul_re, i0, i1, ht', Complex.normSq_apply]
  · rw [Matrix.det_fin_two, h10]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, h10]
    simp [Complex.mul_re, i0, i1, ht']
    ring

lemma det_le {ρ : Op Qb} (h : IsState ρ) : 4 * ρ.det.re ≤ 1 := by
  rw [(qubit_entries h).1]
  nlinarith [Complex.normSq_nonneg (ρ 0 1), sq_nonneg (2 * (ρ 0 0).re - 1)]

lemma det_nonneg {ρ : Op Qb} (h : IsState ρ) : 0 ≤ ρ.det.re :=
  (Complex.nonneg_iff.mp h.1.det_nonneg).1

lemma state_mix {X : Type} [Fintype X] {ρ τ : Op X} (h : IsState ρ) (k : IsState τ)
    {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    IsState ((w:ℂ) • ρ + ((1-w:ℝ):ℂ) • τ) := by
  refine ⟨(h.1.smul (Complex.zero_le_real.mpr h0)).add
    (k.1.smul (Complex.zero_le_real.mpr (by linarith))), ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h.2, k.2]
  simp

/-- Concavity of the entropy for qubit states. -/
lemma S_mix {ρ τ : Op Qb} (h : IsState ρ) (k : IsState τ) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    w * S ρ + (1 - w) * S τ ≤ S ((w:ℂ) • ρ + ((1-w:ℝ):ℂ) • τ) := by
  have hm := state_mix h k h0 h1
  have hd : w * (4 * ρ.det.re) + (1 - w) * (4 * τ.det.re) ≤
      4 * ((w:ℂ) • ρ + ((1-w:ℝ):ℂ) • τ).det.re := by
    rw [(qubit_entries h).1, (qubit_entries k).1, (qubit_entries hm).1]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    have hw := mul_nonneg h0 (sub_nonneg.mpr h1)
    nlinarith [mul_nonneg hw (sq_nonneg ((ρ 0 0).re - (τ 0 0).re)),
      mul_nonneg hw (sq_nonneg ((ρ 0 1).re - (τ 0 1).re)),
      mul_nonneg hw (sq_nonneg ((ρ 0 1).im - (τ 0 1).im))]
  rw [S_qubit h, S_qubit k, S_qubit hm]
  have hc := phi_concave.2 (x := 4 * ρ.det.re) ⟨by linarith [det_nonneg h], det_le h⟩
    (y := 4 * τ.det.re) ⟨by linarith [det_nonneg k], det_le k⟩ h0 (sub_nonneg.mpr h1) (by ring)
  simp only [smul_eq_mul] at hc
  exact hc.trans (phi_mono (by
    have := mul_nonneg h0 (det_nonneg h)
    have := mul_nonneg (sub_nonneg.mpr h1) (det_nonneg k)
    linarith) hd)

end InfoTheory.PaperProofs.QubitPrivateQuantumGap
