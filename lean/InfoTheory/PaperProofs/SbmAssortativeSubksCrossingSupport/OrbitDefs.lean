import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FieldSimp

open MeasureTheory Finset
noncomputable section
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing

abbrev Posterior (q : ℕ) := ↥(stdSimplex ℝ (Fin q))
variable {q : ℕ}

def permute (π : Equiv.Perm (Fin q)) (p : Posterior q) : Posterior q :=
  ⟨fun i => p.val (π i), fun i => p.property.1 _, (Equiv.sum_comp π p.val).trans p.property.2⟩

def sqNorm (p : Posterior q) := ∑ i, p.val i ^ 2
def overlap (p r : Posterior q) := ∑ i, p.val i * r.val i
def orbitRatio (p r : Posterior q) :=
  (∑ i, p.val i ^ 2 * r.val i ^ 2) / overlap p r

def jointPost (p r : Posterior q) : Posterior q :=
  if h : 0 < overlap p r then
    ⟨fun i => p.val i * r.val i / overlap p r,
      fun i => div_nonneg (mul_nonneg (p.property.1 _) (r.property.1 _)) h.le,
      by rw [← sum_div]; exact div_self h.ne'⟩
  else p

def jointLaw (μ ν : Measure (Posterior q)) : Measure (Posterior q) :=
  ((μ.prod ν).withDensity (fun z => ENNReal.ofReal (q * overlap z.1 z.2))).map
    (fun z => jointPost z.1 z.2)

def UniformMean (μ : Measure (Posterior q)) : Prop :=
  ∀ i, (∫ p, p.val i ∂μ) = 1 / (q : ℝ)

def ColorSymmetric (μ : Measure (Posterior q)) : Prop :=
  ∀ π : Equiv.Perm (Fin q), MeasurePreserving (permute π) μ μ


run_cmd do
  for result in #[``permute, ``sqNorm, ``overlap, ``orbitRatio, ``jointPost, ``jointLaw, ``UniformMean, ``ColorSymmetric] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing

