import InfoTheory.PaperProofs.DepolarizingSideChannelPositivitySupport.EntropyTools
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.RelativeEntropyDPI

/-! Joint convexity and the reference-state Holevo bound needed for the perturbation branches. -/

namespace InfoTheory.PaperProofs.DepolarizingSideChannelPositivity

open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped BigOperators Matrix ComplexOrder

variable {I X L : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype L]

omit [DecidableEq I] in
/-- Every positive-weight member of a positive mixture is supported on the mixture. -/
theorem suppIncluded_positive_weight {p : X → ℝ} {ρ : X → Matrix I I ℂ}
    (hp : ∀ x, 0 ≤ p x) (hρ : ∀ x, (ρ x).PosSemidef) {i : X} (hi : 0 < p i) :
    suppIncluded (ρ i) (∑ x, (p x : ℂ) • ρ x) := by
  intro v hv
  have hsum :
      star v ⬝ᵥ (∑ x, (p x : ℂ) • ρ x).mulVec v =
        ∑ x, (p x : ℂ) * (star v ⬝ᵥ (ρ x).mulVec v) := by
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  rw [hv, dotProduct_zero] at hsum
  have hre := congrArg Complex.re hsum.symm
  simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.zero_re] at hre
  have hnonneg (x : X) : 0 ≤ p x * (star v ⬝ᵥ (ρ x).mulVec v).re :=
    mul_nonneg (hp x) ((hρ x).re_dotProduct_nonneg v)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hnonneg x).1 hre i (Finset.mem_univ i)
  have hreal : (star v ⬝ᵥ (ρ i).mulVec v).re = 0 := (mul_eq_zero.mp hz).resolve_left hi.ne'
  have himag : (star v ⬝ᵥ (ρ i).mulVec v).im = 0 := by
    simpa using (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hρ i)).2 v)).2.symm
  exact ((hρ i).dotProduct_mulVec_zero_iff).1 (Complex.ext hreal himag)

/-- Joint convexity of the natural-logarithm relative entropy over a finite branch mixture. -/
theorem relEntNat_convex_sum (w : L → ℝ) (ρ σ : L → Matrix I I ℂ)
    (hw : ∀ j, 0 ≤ w j) (hρ : ∀ j, (ρ j).PosSemidef) (hσ : ∀ j, (σ j).PosSemidef)
    (hsupport : ∀ j, suppIncluded (ρ j) (σ j)) :
    relEntNat (∑ j, (w j : ℂ) • ρ j) (∑ j, (w j : ℂ) • σ j) ≤
      ∑ j, w j * relEntNat (ρ j) (σ j) := by
  have h := qRelEnt_convex_sum Finset.univ w ρ σ
    (fun j _ => hw j) (fun j _ => hρ j) (fun j _ => hσ j) (fun j _ => hsupport j)
  unfold relEntNat
  have hbound := mul_le_mul_of_nonneg_left h ((Real.log_pos (show (1 : ℝ) < 2 by norm_num)).le)
  rw [Finset.mul_sum] at hbound
  simpa only [mul_left_comm (Real.log 2)] using hbound

/-- Holevo information of the output of a channel mixture is bounded by the average
of the Holevo information of its branches. -/
theorem holevoNat_mixture_le (p : X → ℝ) (w : L → ℝ) (ρ : L → X → Matrix I I ℂ)
    (hp : ∀ x, 0 ≤ p x) (hw : ∀ l, 0 ≤ w l) (hρ : ∀ l x, (ρ l x).PosSemidef) :
    holevoNat p (fun x => ∑ l, (w l : ℂ) • ρ l x) ≤ ∑ l, w l * holevoNat p (ρ l) := by
  let μ : L → Matrix I I ℂ := fun l => ∑ y, (p y : ℂ) • ρ l y
  have hμ (l : L) : (μ l).PosSemidef :=
    posSemidef_sum Finset.univ _ fun x _ => (hρ l x).smul (Complex.zero_le_real.mpr (hp x))
  have hcomm :
      (∑ y, (p y : ℂ) • ∑ l, (w l : ℂ) • ρ l y) = ∑ l, (w l : ℂ) • μ l := by
    simp only [μ, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun y _ => ?_
    rw [mul_comm]
  unfold holevoNat
  rw [hcomm]
  calc
    _ ≤ ∑ x, p x * ∑ l, w l * relEntNat (ρ l x) (μ l) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rcases eq_or_lt_of_le (hp x) with hzero | hpos
      · simp [← hzero]
      · exact mul_le_mul_of_nonneg_left
          (relEntNat_convex_sum w (fun l => ρ l x) μ hw
            (fun l => hρ l x) hμ (fun l => suppIncluded_positive_weight hp (hρ l) hpos)) hpos.le
    _ = _ := by
      simp only [Finset.mul_sum, μ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => ?_
      ring

/-- Isometric extensions of the output space preserve finite-ensemble Holevo information. -/
theorem holevoNat_isometry_conj {J : Type*} [Fintype J] [DecidableEq J]
    (p : X → ℝ) (ρ : X → Matrix I I ℂ) (hp : ∀ x, 0 ≤ p x)
    (hρ : ∀ x, (ρ x).PosSemidef) {V : Matrix J I ℂ} (hV : Vᴴ * V = 1) :
    holevoNat p (fun x => V * ρ x * Vᴴ) = holevoNat p ρ := by
  let σ := ∑ x, (p x : ℂ) • ρ x
  have hσ : σ.PosSemidef :=
    posSemidef_sum Finset.univ _ fun x _ => (hρ x).smul (Complex.zero_le_real.mpr (hp x))
  have hAvg : (∑ x, (p x : ℂ) • (V * ρ x * Vᴴ)) = V * σ * Vᴴ := by
    simp only [σ, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  unfold holevoNat
  rw [hAvg]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases eq_or_lt_of_le (hp x) with hzero | hpos
  · simp [← hzero]
  · rw [relEntNat, relEntNat, qRelEnt_isometry_conj hV (hρ x) hσ
      (suppIncluded_positive_weight hp hρ hpos)]

/-- Every finite density-matrix ensemble has nonnegative Holevo information. -/
theorem holevoNat_nonneg_density (p : X → ℝ) (ρ : X → Matrix I I ℂ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    0 ≤ holevoNat p ρ := by
  let σ := ∑ x, (p x : ℂ) • ρ x
  have hσ : σ.PosSemidef :=
    posSemidef_sum Finset.univ _ fun x _ => (hρ x).1.smul (Complex.zero_le_real.mpr (hp x))
  have hTrace (x : X) : (ρ x).trace = 1 := (hρ x).2
  have hσtr : σ.trace = 1 := by
    unfold σ
    rw [Matrix.trace_sum]
    simp only [Matrix.trace_smul, smul_eq_mul, hTrace, mul_one]
    rw [← Complex.ofReal_sum, hp1, Complex.ofReal_one]
  unfold holevoNat
  refine Finset.sum_nonneg fun x _ => ?_
  rcases eq_or_lt_of_le (hp x) with hzero | hpos
  · simp [← hzero]
  · refine mul_nonneg hpos.le ?_
    unfold relEntNat
    exact mul_nonneg (Real.log_pos one_lt_two).le
      (qRelEnt_nonneg (hρ x).1 hσ (suppIncluded_positive_weight hp (fun y => (hρ y).1) hpos)
        ((hρ x).2.trans hσtr.symm))

private theorem relEntNat_against_reference {ρ τ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) (hτ : IsStrictlyPos τ) :
    relEntNat ρ τ = -vnEntropyNat ρ - (ρ * matLogNat τ).trace.re := by
  rw [relEntNat_eq_trace_log hρ hτ.posSemidef (suppIncluded_of_isStrictlyPos ρ hτ),
    vnEntropyNat_eq_neg_trace_mul_log hρ.isHermitian, Matrix.mul_sub, Matrix.trace_sub,
    Complex.sub_re, neg_neg]

/-- Donald's identity for a faithful reference state, followed by the nonnegative relative
entropy of the ensemble average to the reference. -/
theorem holevoNat_le_average_reference (p : X → ℝ) (ρ : X → Matrix I I ℂ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hρ : ∀ x, IsDensityMatrix (ρ x))
    {τ : Matrix I I ℂ} (hτ : IsStrictlyPos τ) (hτtrace : τ.trace = 1) :
    holevoNat p ρ ≤ ∑ x, p x * relEntNat (ρ x) τ := by
  let μ := ∑ x, (p x : ℂ) • ρ x
  have hμ : μ.PosSemidef :=
    posSemidef_sum Finset.univ _ fun x _ => (hρ x).1.smul (Complex.zero_le_real.mpr (hp x))
  have hμtrace : μ.trace = 1 := by
    simp only [μ, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, fun x => (hρ x).2, mul_one,
      ← Complex.ofReal_sum, hp1, Complex.ofReal_one]
  have hnonneg : 0 ≤ relEntNat μ τ := by
    unfold relEntNat
    exact mul_nonneg (Real.log_pos (by norm_num)).le
      (qRelEnt_nonneg hμ hτ.posSemidef (suppIncluded_of_isStrictlyPos μ hτ)
        (hμtrace.trans hτtrace.symm))
  have hsplit : (μ * matLogNat τ).trace.re =
      ∑ x, p x * (ρ x * matLogNat τ).trace.re := by
    simp only [μ, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hHolevo := holevoNat_eq_vnEntropyNat hp (fun x => (hρ x).1)
  change holevoNat p ρ = vnEntropyNat μ - ∑ x, p x * vnEntropyNat (ρ x) at hHolevo
  have hReference (x : X) := relEntNat_against_reference (hρ x).1 hτ
  have hidentity : (∑ x, p x * relEntNat (ρ x) τ) = holevoNat p ρ + relEntNat μ τ := by
    simp_rw [hReference, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [hHolevo, relEntNat_against_reference hμ hτ, hsplit]
    ring
  rw [hidentity]
  linarith

private theorem vnEntropyNat_density_nonneg {ρ : Matrix I I ℂ} (hρ : IsDensityMatrix ρ) :
    0 ≤ vnEntropyNat ρ := by
  have hH := hρ.1.isHermitian
  have hsumC := hH.trace_eq_sum_eigenvalues
  rw [hρ.2] at hsumC
  have hsum : ∑ i, hH.eigenvalues i = 1 := by
    simpa [Complex.re_sum] using congrArg Complex.re hsumC.symm
  unfold vnEntropyNat
  rw [dite_eq_left hH]
  apply neg_nonneg.mpr
  refine Finset.sum_nonpos fun i _ => ?_
  split_ifs with hpos
  · have hle : hH.eigenvalues i ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun j _ => hρ.1.eigenvalues_nonneg j) (Finset.mem_univ i)
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le hle)
  · exact le_rfl

private theorem strictlyPos_of_scalar_floor {τ : Matrix I I ℂ} {μ : ℝ} (hμ : 0 < μ)
    (hfloor : (τ - (μ : ℂ) • 1).PosSemidef) : IsStrictlyPos τ := by
  simpa only [sub_add_cancel] using posSemidef_add_smul_one_strictlyPos hfloor hμ

/-- A scalar receiver floor bounds every eigenvalue and gives a faithful output. -/
theorem scalar_floor_strictlyPos_and_eigenvalues {τ : Matrix I I ℂ} {μ : ℝ} (hμ : 0 < μ)
    (hfloor : (τ - (μ : ℂ) • 1).PosSemidef) :
    ∃ hτ : IsStrictlyPos τ, ∀ i, μ ≤ hτ.1.1.eigenvalues i := by
  refine ⟨strictlyPos_of_scalar_floor hμ hfloor, fun i => ?_⟩
  let hH := (strictlyPos_of_scalar_floor hμ hfloor).1.1
  let v : I → ℂ := fun j => (hH.eigenvectorUnitary : Matrix I I ℂ) j i
  have hv : star v ⬝ᵥ v = 1 := eigenvec_norm_one hH i
  have hMv : τ.mulVec v = (hH.eigenvalues i : ℂ) • v := eigenvec_mulVec hH i
  have h := hfloor.re_dotProduct_nonneg v
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hMv, dotProduct_sub,
    dotProduct_smul, hv, smul_eq_mul, mul_one] at h
  exact sub_nonneg.mp h

/-- The scalar floor of the reference state bounds relative entropy to it. -/
theorem relEntNat_le_log_inv_of_scalar_floor {ρ τ : Matrix I I ℂ}
    (hρ : IsDensityMatrix ρ) (hτ : IsDensityMatrix τ) {μ : ℝ} (hμ : 0 < μ)
    (hfloor : (τ - (μ : ℂ) • 1).PosSemidef) :
    relEntNat ρ τ ≤ Real.log (1 / μ) := by
  have hIdentity : IsStrictlyPos ((μ : ℂ) • (1 : Matrix I I ℂ)) := by
    simpa only [zero_add] using
      posSemidef_add_smul_one_strictlyPos (Matrix.PosSemidef.zero (n := I) (R := ℂ)) hμ
  have hmono := qRelEnt_mono_right hρ.1 hIdentity.posSemidef hτ.1
    (suppIncluded_of_isStrictlyPos ρ hIdentity) hfloor
  calc
    relEntNat ρ τ ≤ relEntNat ρ ((μ : ℂ) • 1) :=
      mul_le_mul_of_nonneg_left hmono (Real.log_pos one_lt_two).le
    _ = -vnEntropyNat ρ - Real.log μ := by
      rw [relEntNat_against_reference hρ.1 hIdentity, matLogNat_smul_one hμ, Matrix.mul_smul,
        Matrix.mul_one, Matrix.trace_smul, hρ.2, smul_eq_mul, mul_one, Complex.ofReal_re]
    _ ≤ Real.log (1 / μ) := by
      rw [one_div, Real.log_inv]
      linarith [vnEntropyNat_density_nonneg hρ]

/-- The single reference letter may be omitted from the entropy floor bound. This gives the
factor `1 - p m` in the finite-block coherent-information perturbation bound. -/
theorem holevoNat_le_scalar_floor_reference (p : X → ℝ) (ρ : X → Matrix I I ℂ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hρ : ∀ x, IsDensityMatrix (ρ x))
    (m : X) {μ : ℝ} (hμ : 0 < μ) (hfloor : (ρ m - (μ : ℂ) • 1).PosSemidef) :
    holevoNat p ρ ≤ (1 - p m) * Real.log (1 / μ) := by
  classical
  have hRef : IsStrictlyPos (ρ m) := strictlyPos_of_scalar_floor hμ hfloor
  have hself : relEntNat (ρ m) (ρ m) = 0 := by
    rw [relEntNat_eq_trace_log (hρ m).1 (hρ m).1 (fun _ hv => hv), sub_self,
      Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  have hmass : ∑ i ∈ Finset.univ.erase m, p i = 1 - p m := by
    have h := Finset.sum_erase_add Finset.univ p (Finset.mem_univ m)
    rw [hp1] at h
    linarith
  calc
    holevoNat p ρ ≤ ∑ i, p i * relEntNat (ρ i) (ρ m) :=
      holevoNat_le_average_reference p ρ hp hp1 hρ hRef (hρ m).2
    _ = ∑ i ∈ Finset.univ.erase m, p i * relEntNat (ρ i) (ρ m) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ m), hself, mul_zero, add_zero]
    _ ≤ ∑ i ∈ Finset.univ.erase m, p i * Real.log (1 / μ) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (relEntNat_le_log_inv_of_scalar_floor (hρ i) (hρ m) hμ hfloor) (hp i)
    _ = _ := by rw [← Finset.sum_mul, hmass]

/-- The reference branch retains its Holevo information. All other branches
contribute at most the spectral-ensemble defect times the logarithm of the
inverse receiver floor. -/
theorem holevoNat_mixture_reference_bound (p : X → ℝ) (w : L → ℝ)
    (ρ : L → X → Matrix I I ℂ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hw : ∀ l, 0 ≤ w l) (hw1 : ∑ l, w l = 1)
    (hρ : ∀ l x, IsDensityMatrix (ρ l x)) (l₀ : L) (m : X) {μ : ℝ} (hμ : 0 < μ)
    (hfloor : ∀ l, l ≠ l₀ → (ρ l m - (μ : ℂ) • 1).PosSemidef) :
    holevoNat p (fun x => ∑ l, (w l : ℂ) • ρ l x) ≤
      w l₀ * holevoNat p (ρ l₀) + (1 - w l₀) * (1 - p m) * Real.log (1 / μ) := by
  classical
  have hmix := holevoNat_mixture_le p w ρ hp hw fun l x => (hρ l x).1
  rw [← Finset.sum_erase_add Finset.univ (fun l => w l * holevoNat p (ρ l))
    (Finset.mem_univ l₀)] at hmix
  have hmass : (∑ l ∈ Finset.univ.erase l₀, w l) = 1 - w l₀ := by
    have h := Finset.sum_erase_add Finset.univ w (Finset.mem_univ l₀)
    rw [hw1] at h
    linarith
  have hothers : (∑ l ∈ Finset.univ.erase l₀, w l * holevoNat p (ρ l)) ≤
      ∑ l ∈ Finset.univ.erase l₀, w l * ((1 - p m) * Real.log (1 / μ)) :=
    Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left
      (holevoNat_le_scalar_floor_reference p (ρ l) hp hp1 (hρ l) m hμ
        (hfloor l (Finset.mem_erase.mp hl).1)) (hw l)
  rw [← Finset.sum_mul, hmass] at hothers
  nlinarith only [hmix, hothers]

run_cmd do
  for result in #[``suppIncluded_positive_weight, ``holevoNat_mixture_le,
      ``holevoNat_isometry_conj, ``holevoNat_nonneg_density,
      ``scalar_floor_strictlyPos_and_eigenvalues, ``holevoNat_mixture_reference_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DepolarizingSideChannelPositivity
