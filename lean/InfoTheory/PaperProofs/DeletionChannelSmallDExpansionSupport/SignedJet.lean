import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.WeightedJet
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.AffineGrowth
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RightTaylor

/-! Translate the right derivatives of the prefactored series to signed complex Taylor coefficients indexed by actual run length. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open Set Gevrey

def byLength (f : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => fun _ => 1
  | k+1 => f k

variable {f : ℕ → ℂ → ℂ} {s : Set ℝ} {J : ℕ} {K L r : ℝ} {G A : ℂ → ℂ}

theorem signed_trace (hv : UniqueDiffOn ℝ s) (hx : (0:ℝ) ∈ s)
    (ha : ∀ y ∈ s, AnalyticAt ℂ A y) (j : ℕ) :
    signedCoeff A j = ((-1:ℝ)^j/j.factorial)*iteratedDerivWithin j (traceReal A) s 0 := by
  rw [trace_deriv hv hx A ha,signedCoeff,coefficient,Complex.ofReal_zero,
    ← Complex.ofReal_natCast,← Complex.ofReal_inv,
    show (-1:ℂ)^j = (((-1:ℝ)^j:ℝ):ℂ) by simp,Complex.mul_re,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,div_eq_mul_inv]
  ring

theorem KLBounds.contributions_sum (h : KLBounds f s (J+1) K L r)
    (hs : Convex ℝ s) (hv : UniqueDiffOn ℝ s) (hx : (0:ℝ) ∈ s)
    (hg : ∀ y ∈ s, AnalyticAt ℂ G y) (hr : ∀ y ∈ s, (G y).im = 0) :
    (∑' k, contributions G (byLength f) J k) =
      ((-1:ℝ)^J/J.factorial)*iteratedDerivWithin J (traceReal G * totalKL f) s 0 := by
  have ht := h.weighted_series hs hv hx (g:=traceReal G)
    (hg 0 hx).contDiffAt.real_of_complex.contDiffWithinAt
  have he (k : ℕ) : contributions G (byLength f) J (k+1) =
      ((-1:ℝ)^J/J.factorial)*iteratedDerivWithin J
        (traceReal G * jet (normalizedKL f) 0 k) s 0 := by
    let P := weighted G (f k) ((1/2:ℝ)^(k+1))
    have ha (y) (hy : y ∈ s) : AnalyticAt ℂ P y :=
      (hg y hy).mul (h.estimate k y hy).1
    have hw : EqOn (traceReal P) (traceReal G * jet (normalizedKL f) 0 k) s := by
      intro y hy
      simp [traceReal,P,weighted,jet,normalizedKL,klTerm,Complex.mul_re,hr y hy]
    exact (signed_trace hv hx ha J).trans (congrArg _ (iteratedDerivWithin_congr hw hx))
  have hh : HasSum (fun k => contributions G (byLength f) J (k+1))
      (((-1:ℝ)^J/J.factorial)*iteratedDerivWithin J (traceReal G * totalKL f) s 0) := by
    simp_rw [he]
    exact ht.mul_left _
  have hz : contributions G (byLength f) J 0 = 0 := by
    have hw : weighted G (byLength f 0) ((1/2:ℝ)^0) = 0 := by
      ext z; simp [weighted,byLength]
    rw [contributions,hw]
    simp [signedCoeff,coefficient]
  rw [((summable_nat_add_iff 1).mp hh.summable).tsum_eq_zero_add,hz,zero_add,hh.tsum_eq]

open Lean in
run_cmd do
  for nm in #[``signed_trace,``KLBounds.contributions_sum] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
