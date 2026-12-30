import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.EqualZeroShortfall
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiTestingMetric

/-! Theorem 3. A uniform nonzero miss probability for the four operational constraints. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

inductive FixedKeyMetric
  | kl
  | test (m : MultiTestingMetric)

namespace FixedKeyMetric

def valid (g : FixedKeyMetric) (δ : ℝ) : Prop :=
  match g with
  | .kl => 0 < δ
  | .test m => m.valid δ

def shift (g : FixedKeyMetric) (δ : ℝ) : ℝ :=
  match g with
  | .kl => √(2*δ)
  | .test m => m.shift δ

def level (g : FixedKeyMetric) : ℝ :=
  match g with
  | .kl => 1/2
  | .test m => m.level

def allowed (g : FixedKeyMetric) (δ : ℝ) (N R : ProbDist Z) : Prop :=
  match g with
  | .kl => klNats R N ≤ δ
  | .test m => m.allowed δ N R

variable {g : FixedKeyMetric} {δ : ℝ}

theorem parameters (hg : g.valid δ) :
    0 < g.shift δ ∧ 0 < g.level ∧ g.level < 1 := by
  cases g with
  | kl =>
    change 0 < δ at hg
    exact ⟨Real.sqrt_pos.mpr (by positivity),by norm_num [level],by norm_num [level]⟩
  | test m => exact MultiTestingMetric.parameters (m := m) hg

theorem of_budgets (hg : g.valid δ) (W : DMC Bool Z) (R : ProbDist (Fin n → Z))
    (h : keylessBudgets W (g.shift δ) g.level R) :
    g.allowed δ (iidDist (dmcRow W false) n) R := by
  cases g with
  | kl =>
    have hd : 0 < δ := hg
    exact h.1.trans_eq (show (√(2*δ))^2/2 = δ by rw [sq_sqrt (by positivity)]; ring)
  | test m =>
    exact MultiTestingMetric.allowed_of_joint (m := m) hg _ _ h.2.1 h.2.2.1 h.2.2.2

private theorem complement (P : ProbDist Z) (S : Finset Z) :
    multiChance P (↑S : Set Z)ᶜ = 1 - eventMass P S := by
  rw [eq_sub_iff_add_eq,← P.sum_one,multiChance,eventMass]
  have he : (univ.filter fun z => z ∈ S) = S := by ext; simp
  conv_lhs => rhs; rw [← he,sum_filter]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : z ∈ S <;> simp [h]

private theorem thresholds {m : MultiTestingMetric} (h : m.valid δ) :
    stdNormalCDF (m.threshold δ) < 1 ∧ 0 < stdNormalCDF (m.threshold δ - m.shift δ) := by
  cases m with
  | tv =>
    obtain ⟨hd,hd'⟩ := h
    let s := 2 * gaussQinv ((1-δ)/2)
    have ht : 2 * stdNormalCDF (s/2) - 1 = δ := (multiShell_tv_threshold hd hd').2
    change stdNormalCDF (s/2) < 1 ∧ 0 < stdNormalCDF (s/2-s)
    rw [show s/2-s = -(s/2) by ring,show stdNormalCDF (-(s/2)) =
      1 - stdNormalCDF (s/2) from normalCDF_neg _]
    constructor <;> linarith
  | randomized α | deterministic α =>
    obtain ⟨ha,hd,hd'⟩ := h
    exact ⟨(show stdNormalCDF (gaussQinv α) = 1-α from gaussQinv_cdf ha (by linarith)).trans_lt
      (by linarith), (show 0 < 1-α-δ by linarith).trans_eq (multiShell_md_threshold ha hd hd').2.symm⟩

theorem miss.{u} (hg : g.valid δ) :
    ∃ d : ℝ, ∃ p > 0, ∀ {Ω : Type u} [Fintype Ω] (N R : ProbDist Ω), (∀ z, 0 < N.pmf z) →
      g.allowed δ N R → ∀ S, eventMass N S ≤ exp (-d) → p ≤ 1 - eventMass R S := by
  cases g with
  | kl =>
    have hd : 0 < δ := hg
    refine ⟨2*(δ+log 2),1/2,by norm_num,?_⟩
    intro Ω inst N R hN hr S hs
    have hk := (klNats_ge_event_binary R N hN S _ hs).trans (show klNats R N ≤ δ from hr)
    have hh : binEntropy (eventMass R S) ≤ log 2 := binEntropy_le_log_two
    have hp : 0 < δ+log 2 := add_pos hd (log_pos (by norm_num))
    apply le_of_not_gt
    intro h
    nlinarith only [hk,hh,mul_pos (show 0 < eventMass R S - 1/2 by linarith) hp]
  | test m =>
    obtain ⟨ht,hp⟩ := thresholds (m := m) (δ := δ) hg
    refine ⟨-log (1 - stdNormalCDF (m.threshold δ)),_,hp,?_⟩
    intro Ω inst N R _ hr S hs
    rw [neg_neg,exp_log (sub_pos.mpr ht)] at hs
    rw [← complement]
    apply MultiTestingMetric.cover (m := m) (δ := δ) hg N R hr
    rw [complement]
    linarith

end FixedKeyMetric

end
open Lean in
run_cmd do
  for decl in [``FixedKeyMetric.valid,
      ``FixedKeyMetric.shift,
      ``FixedKeyMetric.level,
      ``FixedKeyMetric.allowed,
      ``FixedKeyMetric.parameters,
      ``FixedKeyMetric.of_budgets,
      ``FixedKeyMetric.miss] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
