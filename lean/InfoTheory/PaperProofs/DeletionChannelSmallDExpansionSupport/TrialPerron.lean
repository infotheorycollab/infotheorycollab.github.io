import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TrialGibbs
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TrialCompare

/-! For each fixed real potential the Perron score identity continues as a linear identity on the signed cylinders. Their positive finite window gives the pressure upper bound. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Context Matrix
variable {W : ℂ → List Bool → ℂ} {τ c R d : ℝ} {m : ℕ}

theorem BenchmarkFamily.score (h : BenchmarkFamily W τ c) (hd : |d| < τ)
    (v : Word m → ℝ) {t : ℝ} {r : Word m → ℝ} (ht : 0 < t) (hr : ∀ i, 0 < r i) :
    trialScore (trialLaw W d)
        (forecast (m:=m) (n:=1) (doob shift (base v) t r)) =
      trialMean (trialLaw W d) v - log 2 - log t := by
  let q := forecast (m:=m) (n:=1) (doob shift (base v) t r)
  have ha (x : ℝ) (hx : x ∈ Metric.ball (0:ℝ) τ) (w) :
      AnalyticAt ℝ (fun y => trialLaw W y w) x :=
    (h.analytic w (z:=x) (by simpa using hx)).re_ofReal
  refine right_identity (f:=fun x => trialScore (trialLaw W x) q)
    (g:=fun x => trialMean (trialLaw W x) v - log 2 - log t) h.pos ?_ ?_ ?_ hd
  · intro x hx
    exact Finset.analyticAt_fun_sum univ (fun i _ =>
      Finset.analyticAt_fun_sum univ (fun j _ =>
        (ha x hx (List.ofFn i ++ List.ofFn j)).mul analyticAt_const))
  · intro x hx
    exact ((Finset.analyticAt_fun_sum univ (fun i _ =>
      (ha x hx (List.ofFn i)).mul analyticAt_const)).sub analyticAt_const).sub analyticAt_const
  filter_upwards [h.real_source] with x hx
  obtain ⟨Y,hY⟩ := hx
  rw [show trialLaw W x = Y.prob by ext w; simp [trialLaw,hY,cylinders]]
  have hh := Y.score_mean v ht hr m 1 le_rfl
  rw [Nat.cast_one,one_mul] at hh
  exact hh

theorem TrialDisk.perron (h : TrialDisk W τ c R (m+1)) (hd : |d| ≤ R)
    (v : Word m → ℝ) {t : ℝ} {r : Word m → ℝ} (ht : 0 < t) (hr : ∀ i, 0 < r i)
    (he : transition shift (base v) *ᵥ r = t • r) :
    trialH (trialLaw W d) (m+1) - trialH (trialLaw W d) m +
      trialMean (trialLaw W d) v ≤ log 2 + log t := by
  have hu : |d| < τ := by linarith [h.narrow,h.pos]
  have hrow (i : Word m) : doob shift (base v) t r i false +
      doob shift (base v) t r i true = 1 := by
    rw [← transition_rows shift]
    exact doob_rows ht hr he i
  have hg := trial_gibbs (m:=m) (h.real_axis hu).1 (h.positive hd)
    (q:=forecast (doob shift (base v) t r))
    (fun i j => path_pos (doob_pos v ht hr) _ _) (fun i => path_total hrow _ _)
  rw [h.score hu v ht hr] at hg
  linarith

open Lean in
run_cmd do
  for nm in #[``BenchmarkFamily.score,``TrialDisk.perron] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
