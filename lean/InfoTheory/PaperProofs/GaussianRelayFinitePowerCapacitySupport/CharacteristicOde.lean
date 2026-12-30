import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic.LinearCombination

/-! The characteristic-function equation in the Gaussian-input argument. -/

noncomputable section

open Complex Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

/-- The two characteristic-function equations in Appendix A determine the
centered Gaussian function on the full real line, including potential zeros. -/
theorem gaussian_of_characteristic_odes (g g' g'' : ℝ → ℂ) (v : ℝ)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : ∀ t, HasDerivAt g' (g'' t) t)
    (hZero : g 0 = 1) (hMean : g' 0 = 0)
    (hFirst : ∀ t, g' t * star (g t) = g t * star (g' t))
    (hSecond : ∀ t, -g'' t * star (g t) - g t * star (g'' t) + 2 * (g' t * star (g' t)) =
      2 * (v : ℂ) * (g t * star (g t))) :
    ∀ t, g t = Complex.exp (-(v : ℂ) * (t : ℂ) ^ 2 / 2) := by
  let s : Set ℝ := {t | g t ≠ 0}
  let I := connectedComponentIn s 0
  let q : ℝ → ℂ := fun t ↦ g' t / g t
  let d : ℝ → ℂ := fun t ↦ (g'' t * g t - g' t * g' t) / g t ^ 2
  have hContinuous : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hg t).continuousAt
  have hs : IsOpen s := (isClosed_eq hContinuous continuous_const).isOpen_compl
  have h0s : 0 ∈ s := by simp [s, hZero]
  have hI : IsOpen I := hs.connectedComponentIn
  have hPre : IsPreconnected I := isPreconnected_connectedComponentIn
  have h0I : 0 ∈ I := mem_connectedComponentIn h0s
  have hSub : I ⊆ s := connectedComponentIn_subset s 0
  have hd (t : ℝ) (ht : t ∈ I) : HasDerivAt q (d t) t :=
    (hg' t).fun_div (hg t) (hSub ht)
  have hReal (t : ℝ) (ht : t ∈ I) : q t = star (q t) := by
    have hNe : g t ≠ 0 := hSub ht
    have hStar : star (g t) ≠ 0 := by simpa using hNe
    dsimp only [q]
    rw [star_div₀, div_eq_div_iff hNe hStar, mul_comm (star (g' t)) (g t)]
    exact hFirst t
  have hRealDeriv (t : ℝ) (ht : t ∈ I) : d t = star (d t) := by
    have hMem : ∀ᶠ z in nhds t, z ∈ I := hI.mem_nhds ht
    have hLocal : (fun z ↦ star (q z)) =ᶠ[nhds t] q :=
      hMem.mono fun z hz ↦ (hReal z hz).symm
    exact (hd t ht).unique ((hd t ht).star.congr_of_eventuallyEq hLocal.symm)
  have hODE (t : ℝ) (ht : t ∈ I) : d t = -(v : ℂ) := by
    have hNe : g t ≠ 0 := hSub ht
    have hStar : star (g t) ≠ 0 := by simpa using hNe
    have hdSum : d t + star (d t) = -2 * (v : ℂ) := by
      have hSame := hFirst t
      have hSecond' := hSecond t
      dsimp only [d]
      rw [star_div₀, star_sub, star_mul, star_mul, star_pow]
      field_simp [hNe, hStar]
      linear_combination -(g t * star (g t)) * hSecond' -
        (g' t * star (g t) - g t * star (g' t)) * hSame
    rw [← hRealDeriv t ht] at hdSum
    linear_combination hdSum / 2
  have hq (t : ℝ) (ht : t ∈ I) : q t = -(v : ℂ) * (t : ℂ) := by
    let l : ℝ → ℂ := fun z ↦ -(v : ℂ) * (z : ℂ)
    have hl (z : ℝ) : HasDerivAt l (-(v : ℂ)) z := by
      simpa only [id, l, Complex.ofReal_one, mul_one] using
        (hasDerivAt_id z).ofReal_comp.const_mul (-(v : ℂ))
    apply hI.eqOn_of_deriv_eq hPre (fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z _ ↦ (hl z).differentiableAt.differentiableWithinAt) _ h0I _ ht
    · intro z hz
      rw [(hd z hz).deriv, (hl z).deriv, hODE z hz]
    · simp [q, l, hZero, hMean]
  let f : ℝ → ℂ := fun t ↦ Complex.exp (-(v : ℂ) * (t : ℂ) ^ 2 / 2)
  have hf (t : ℝ) : HasDerivAt f (f t * (-(v : ℂ) * (t : ℂ))) t := by
    have hRealToComplex : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 t :=
      by simpa only [id, Complex.ofReal_one] using (hasDerivAt_id t).ofReal_comp
    have he : HasDerivAt (fun t : ℝ ↦ -(v : ℂ) * (t : ℂ) ^ 2 / 2)
        (-(v : ℂ) * (t : ℂ)) t := by
      convert ((hRealToComplex.pow 2).const_mul (-(v : ℂ))).div_const 2 using 1
      norm_num <;> ring
    simpa only [f, mul_comm] using he.cexp
  have hfNe (t : ℝ) : f t ≠ 0 := Complex.exp_ne_zero _
  have hEq : I.EqOn g f := by
    let r : ℝ → ℂ := fun t ↦ g t / f t
    have hr (t : ℝ) (ht : t ∈ I) : HasDerivAt r 0 t := by
      have h := (hg t).fun_div (hf t) (hfNe t)
      have hDeriv : g' t = g t * (-(v : ℂ) * (t : ℂ)) := by
        exact ((div_eq_iff (hSub ht)).mp (hq t ht)).trans (mul_comm _ _)
      have hNum : g' t * f t - g t * (f t * (-(v : ℂ) * (t : ℂ))) = 0 := by
        rw [hDeriv]
        ring
      rw [hNum, zero_div] at h
      exact h
    have hR : I.EqOn r (fun _ ↦ (1 : ℂ)) := hI.eqOn_of_deriv_eq hPre
      (fun t ht ↦ (hr t ht).differentiableAt.differentiableWithinAt) (differentiableOn_const 1)
      (fun t ht ↦ by rw [(hr t ht).deriv, deriv_const]) h0I (by simp [r, f, hZero])
    intro t ht
    exact (div_eq_one_iff_eq (hfNe t)).mp (hR ht)
  have hClosure : closure I ⊆ {t | g t = f t} := closure_minimal hEq
    (isClosed_eq hContinuous (continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt))
  have hClosureSub : closure I ⊆ s := by
    intro t ht
    change g t ≠ 0
    rw [hClosure ht]
    exact hfNe t
  have hClosed : IsClosed I := closure_eq_iff_isClosed.mp (subset_antisymm
    (hPre.closure.subset_connectedComponentIn (subset_closure h0I) hClosureSub) subset_closure)
  have hUniv := IsClopen.eq_univ ⟨hClosed, hI⟩ ⟨0, h0I⟩
  exact fun t ↦ hEq (hUniv.symm ▸ Set.mem_univ t)

/-- For a probability law, the characteristic-function conclusion identifies the Gaussian law. -/
theorem gaussian_law_of_characteristic_odes (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ≥0)
    (g' g'' : ℝ → ℂ) (hg : ∀ t, HasDerivAt (charFun μ) (g' t) t)
    (hg' : ∀ t, HasDerivAt g' (g'' t) t) (hMean : g' 0 = 0)
    (hFirst : ∀ t, g' t * star (charFun μ t) = charFun μ t * star (g' t))
    (hSecond : ∀ t, -g'' t * star (charFun μ t) - charFun μ t * star (g'' t) +
      2 * (g' t * star (g' t)) = 2 * ((v : ℝ) : ℂ) * (charFun μ t * star (charFun μ t))) :
    μ = gaussianReal 0 v := by
  apply Measure.ext_of_charFun
  funext t
  rw [gaussian_of_characteristic_odes (charFun μ) g' g'' v hg hg' (by simp) hMean hFirst hSecond,
    charFun_gaussianReal]
  congr 1
  push_cast
  ring

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
