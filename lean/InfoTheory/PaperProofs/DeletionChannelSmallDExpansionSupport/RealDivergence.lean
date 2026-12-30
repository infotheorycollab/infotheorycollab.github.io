import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.EntropyWindow
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.OutputFactor
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PathEmbedding

/-! Identify the complex logarithmic series with the actual output run divergence for real deletion probabilities. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Filter
open Set hiding center
open scoped Topology

variable {T A : ℂ → ℂ} {t : ℝ → ℝ} {X : StationaryLaw} {p q : RunLaw} {d μ ν : ℝ}

theorem divergence_real (ht : T d = (t d:ℂ)) (hm : Matches (affine center) (t d) p)
    (h : Residual X p μ) (hd : 0 ≤ d) (hu : d < 1)
    (hq : Residual (X.thinned hd hu) q ν) : totalKL (ratio T) d = q.divergence := by
  apply tsum_congr
  intro n
  have hp := q.nonneg n
  have hg : (1/2:ℝ)^(n+1)*(q.mass n * 2^(n+1)) = q.mass n := by
    rw [mul_left_comm,← mul_pow]
    norm_num
  have hh : q.mass n / ((1/2:ℝ)^(n+1)) = q.mass n * 2^(n+1) := by
    simp [div_eq_mul_inv]
  rw [jet,iteratedDeriv_zero,normalizedKL,klTerm,ratio_real ht hm h hd hu hq,
    ← Complex.ofReal_log (by positivity),← Complex.ofReal_mul,← Complex.ofReal_mul,
    Complex.ofReal_re,hg,hh]

def pathExcess (T A : ℂ → ℂ) (d : ℝ) : ℝ :=
  -d + ((A d).re - (factor T d).re * totalKL (ratio T) d)/log 2

theorem excess_real (ht : T d = (t d:ℂ)) (ha : A d = (X.A d:ℂ))
    (hd : 0 ≤ d) (hu : d < 1) (hx : Source (t d) X) :
    ∃ I : ℝ, Tendsto (fun n => deletionChannelMI d n (X.dist n) / n) atTop (𝓝 I) ∧
      pathExcess T A d = I-(1-binaryEntropy d) := by
  obtain ⟨p,μ,hm,_,h⟩ := hx
  obtain ⟨q,ν,hq⟩ := h.output hd hu
  obtain ⟨I,hI,he⟩ := (stationary_variational hd hu).1 X
  rw [output_rate hd hu hq] at he
  refine ⟨I,hI,?_⟩
  rw [pathExcess,ha,factor_real ht hm h hd hu hq,divergence_real ht hm h hd hu hq,
    Complex.ofReal_re,Complex.ofReal_re]
  have hp : 0 < log 2 := log_pos (by norm_num)
  apply mul_right_cancel₀ hp.ne'
  rw [add_mul,div_mul_cancel₀ _ hp.ne']
  linarith

open Lean in
run_cmd do
  for nm in #[``divergence_real,``excess_real] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
