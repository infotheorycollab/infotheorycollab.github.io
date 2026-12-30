import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FloorUnion

/-! Theorem 4(1). Uniform boundedness below the detection floor for TV and both testing conventions. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem keyless_below_floor.{v} {Z : Type v} [Fintype Z] (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (he : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hv : 0 < binaryVariance W) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    {m : MultiTestingMetric} {δ : ℝ} (hg : m.valid δ)
    (hd : δ < m.floor (stdNormalCDF (√(binaryVariance B)*gaussQinv (1-ε)/√(binaryVariance W)))) :
    ∃ C : ℕ, ∀ n : ℕ,
      (∀ M : ℕ, KeylessMeasure B W ε n (m.allowed δ (iidDist (dmcRow W false) n)) M → M ≤ C) ∧
      sSup {M : ℕ | KeylessMeasure B W ε n (m.allowed δ (iidDist (dmcRow W false) n)) M} ≤ C := by
  obtain ⟨η,hη,u,hu,ht⟩ := floor_cover.{v} hg (multiTesting_range _).1 hd
  obtain ⟨N,hN⟩ := eventually_atTop.mp (floor_atoms W hw hne hη)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (floor_union B W hb hw hD he hv hε hε' hu (-log η))
  let C := max J ((Fintype.card Y+1)^N)
  refine ⟨C,fun n => ?_⟩
  suffices h : ∀ M : ℕ, KeylessMeasure B W ε n (m.allowed δ (iidDist (dmcRow W false) n)) M → M ≤ C by
    exact ⟨h,csSup_le' fun M hm => h M hm⟩
  intro M hm
  by_cases hn : N ≤ n
  · by_cases hj : J ≤ M
    · obtain ⟨R,hcov,S,hS,hu'⟩ := hJ M hj n _ hm
      rw [neg_neg,exp_log hη] at hS
      exact (hu'.not_ge (ht _ R (hN n hn) hcov S hS)).elim
    exact (not_le.mp hj).le.trans (le_max_left _ _)
  exact (floor_message_bound hε' hm).trans ((Nat.pow_le_pow_left (Nat.le_succ _) n).trans
    ((Nat.pow_le_pow_right (by omega) (not_le.mp hn).le).trans (le_max_right _ _)))

end
open Lean in
run_cmd do
  for decl in [``keyless_below_floor] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
