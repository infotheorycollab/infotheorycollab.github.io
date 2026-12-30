import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiTestingUpper
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellTestingBook

/-! Theorem 1, operational conventions for TV, randomized MD and
deterministic MD. All three use the same deterministic converse test. -/
open InfoTheory InfoTheory.Bridge Real MeasureTheory Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section


inductive MultiTestingMetric
  | tv
  | randomized (α : ℝ)
  | deterministic (α : ℝ)

namespace MultiTestingMetric

def valid (m : MultiTestingMetric) (δ : ℝ) : Prop :=
  match m with
  | .tv => 0 < δ ∧ δ < 1
  | .randomized α | .deterministic α => 0 < α ∧ 0 < δ ∧ δ < 1-α

def level (m : MultiTestingMetric) : ℝ :=
  match m with
  | .tv => 1/2
  | .randomized α | .deterministic α => α

def shift (m : MultiTestingMetric) (δ : ℝ) : ℝ :=
  match m with
  | .tv => 2 * gaussQinv ((1-δ)/2)
  | .randomized α | .deterministic α => gaussQinv α - gaussQinv (α+δ)

def threshold (m : MultiTestingMetric) (δ : ℝ) : ℝ :=
  match m with
  | .tv => m.shift δ / 2
  | .randomized α | .deterministic α => gaussQinv α

variable {Ω : Type*} [Fintype Ω]

def allowed (m : MultiTestingMetric) (δ : ℝ) (N R : ProbDist Ω) : Prop :=
  match m with
  | .tv => finiteTV R.pmf N.pmf ≤ δ
  | .randomized α => 1-α-δ ≤ randomizedBeta α N R
  | .deterministic α => 1-α-δ ≤ betaAlpha α N.pmf R.pmf

theorem parameters {m : MultiTestingMetric} {δ : ℝ} (h : m.valid δ) :
    0 < m.shift δ ∧ 0 < m.level ∧ m.level < 1 := by
  cases m with
  | tv =>
    obtain ⟨hd,hd'⟩ := h
    exact ⟨(multiShell_tv_threshold hd hd').1,by norm_num [level],by norm_num [level]⟩
  | randomized α | deterministic α =>
    obtain ⟨ha,hd,hd'⟩ := h
    exact ⟨(multiShell_md_threshold ha hd hd').1,ha,show α < 1 by linarith⟩

theorem allowed_of_joint {m : MultiTestingMetric} {δ : ℝ} (h : m.valid δ)
    (N R : ProbDist Ω)
    (hTV : finiteTV R.pmf N.pmf ≤ 2*stdNormalCDF (m.shift δ/2)-1)
    (hR : stdNormalCDF (gaussQinv m.level - m.shift δ) ≤ randomizedBeta m.level N R)
    (hD : stdNormalCDF (gaussQinv m.level - m.shift δ) ≤ betaAlpha m.level N.pmf R.pmf) :
    m.allowed δ N R := by
  cases m with
  | tv =>
    obtain ⟨hd,hd'⟩ := h
    exact hTV.trans_eq (multiShell_tv_threshold hd hd').2
  | randomized α =>
    obtain ⟨ha,hd,hd'⟩ := h
    exact (multiShell_md_threshold ha hd hd').2.symm.le.trans hR
  | deterministic α =>
    obtain ⟨ha,hd,hd'⟩ := h
    exact (multiShell_md_threshold ha hd hd').2.symm.le.trans hD

theorem cover {m : MultiTestingMetric} {δ : ℝ} (h : m.valid δ)
    (N R : ProbDist Ω) (hR : m.allowed δ N R) :
    multiTestingCover N R (m.threshold δ) (m.shift δ) := by
  cases m with
  | tv =>
    obtain ⟨hd,hd'⟩ := h
    apply multiTestingCover_tv
    exact le_trans hR (multiShell_tv_threshold hd hd').2.symm.le
  | randomized α =>
    obtain ⟨ha,hd,hd'⟩ := h
    apply multiTestingCover_md N R ha (by linarith)
    exact (multiShell_md_threshold ha hd hd').2.le.trans
      (le_trans hR (randomizedBeta_le_deterministic α N R ha.le))
  | deterministic α =>
    obtain ⟨ha,hd,hd'⟩ := h
    apply multiTestingCover_md N R ha (by linarith)
    exact (multiShell_md_threshold ha hd hd').2.le.trans hR

end MultiTestingMetric

variable {I Y Z : Type*} [Fintype I] [Fintype Y] [Fintype Z]

/-- Actual positive message counts for the indicated set of permitted
key cardinalities. Both message and key are uniform and independent. -/
def multiTestingSizes (P : Option I → ProbDist Y) (Q : Option I → ProbDist Z)
    (ε : ℝ) (metric : MultiTestingMetric) (δ : ℝ) (A : Set ℕ) (n : ℕ) : Set ℕ :=
  {r | ∃ (k m : ℕ), k+1 ∈ A ∧ r = m+1 ∧
      ∃ (enc : Fin (k+1) → Fin (m+1) → Fin n → Option I)
        (dec : Fin (k+1) → (Fin n → Y) → Fin (m+1)),
        (∀ a j, (∑ y, if dec a y ≠ j then (trueWordLaw (P ∘ enc a j)).pmf y else 0) ≤ ε) ∧
        metric.allowed δ (iidDist (Q none) n) (multiWardenMixture Q (Function.uncurry enc))}

end
open Lean in
run_cmd do
  for decl in [``MultiTestingMetric.valid,
      ``MultiTestingMetric.level,
      ``MultiTestingMetric.shift,
      ``MultiTestingMetric.threshold,
      ``MultiTestingMetric.allowed,
      ``MultiTestingMetric.parameters,
      ``MultiTestingMetric.allowed_of_joint,
      ``MultiTestingMetric.cover,
      ``multiTestingSizes] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

