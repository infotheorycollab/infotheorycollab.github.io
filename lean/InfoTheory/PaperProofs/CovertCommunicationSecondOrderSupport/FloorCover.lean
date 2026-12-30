import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FloorPadding

/-! Below the detection floor, every low-null event leaves strictly more than the Gaussian self-likelihood survival mass. Deterministic padding is valid on any sufficiently diffuse null law. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

def MultiTestingMetric.floor (m : MultiTestingMetric) (a : ℝ) : ℝ :=
  match m with
  | .tv => 1-a
  | .randomized α | .deterministic α => (1-α)*(1-a)

private theorem missPadding.{u} {α δ a : ℝ} (hα : 0 < α) (hα' : α < 1)
    (ha : 0 < a) (hd : δ < (1-α)*(1-a)) :
    ∃ η > 0, ∃ u > a, ∀ {Ω : Type u} [Fintype Ω] (N R : ProbDist Ω), (∀ z, N.pmf z ≤ η) →
      (∀ T : Finset Ω, 1-α ≤ eventMass N T → 1-α-δ ≤ eventMass R T) →
      ∀ U : Finset Ω, 1-η ≤ eventMass N U → u ≤ eventMass R U := by
  let p := 1-α
  let q := 1-α-δ
  have hp : 0 < p := sub_pos.mpr hα'
  have hg : p*a < q := by unfold p q; linarith
  have hq := (mul_pos hp ha).trans hg
  obtain ⟨u,hu,hu'⟩ := exists_between ((lt_div_iff₀ hp).mpr
    (show a*p < q by linarith only [hg]))
  have hu0 := ha.trans hu
  have hgap := (lt_div_iff₀ hp).mp hu'
  let η := min α ((q-u*p)/(q+u))
  have he : 0 < η := lt_min hα (div_pos (sub_pos.mpr hgap) (add_pos hq hu0))
  refine ⟨η,he,u,hu,?_⟩
  intro Z _ N R hN hR U hU
  have hle : η ≤ α := min_le_left _ _
  have hsmall := (le_div_iff₀ (add_pos hq hu0)).mp
    (show η ≤ (q-u*p)/(q+u) from min_le_right _ _)
  obtain ⟨T,_,ht,h⟩ := floor_padding N R U hp (by unfold p; linarith) hN
  have hbound := mul_le_mul (show q ≤ eventMass R T from hR _ ht) hU
    (show 0 ≤ 1-η by linarith) (show 0 ≤ eventMass R T from sum_nonneg fun _ _ => R.nonneg _)
  apply (mul_le_mul_iff_right₀ (add_pos hp he)).mp
  linarith only [hsmall,hbound,h]

theorem floor_cover.{u} {m : MultiTestingMetric} {a δ : ℝ} (hg : m.valid δ)
    (ha : 0 < a) (hd : δ < m.floor a) :
    ∃ η > 0, ∃ u > a, ∀ {Ω : Type u} [Fintype Ω] (N R : ProbDist Ω), (∀ z, N.pmf z ≤ η) → m.allowed δ N R →
      ∀ S : Finset Ω, eventMass N S ≤ η → u ≤ 1-eventMass R S := by
  have hc {Z : Type u} [Fintype Z] (N : ProbDist Z) (S : Finset Z) : eventMass N Sᶜ = 1-eventMass N S := by
    rw [eq_sub_iff_add_eq,eventMass,eventMass,add_comm,sum_add_sum_compl,N.sum_one]
  cases m with
  | tv =>
    change δ < 1-a at hd
    let η := (1-a-δ)/2
    have he : 0 < η := by unfold η; linarith
    refine ⟨η,he,a+η,by linarith,?_⟩
    intro Z _ N R _ hR S hS
    have hu : eventMass N Sᶜ - eventMass R Sᶜ ≤ δ := by
      change finiteTV R.pmf N.pmf ≤ δ at hR
      rw [finiteTV_eq_null_shortfall] at hR
      rw [eventMass,eventMass,← sum_sub_distrib]
      refine le_trans ?_ hR
      exact le_trans (sum_le_sum fun z _ => le_max_left _ (0:ℝ))
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => le_max_right _ _))
    rw [hc,hc] at hu
    unfold η at *
    linarith only [hS,hu]
  | randomized α | deterministic α =>
    obtain ⟨hα,hδ,hδ'⟩ := hg
    obtain ⟨η,hη,u,hu,h⟩ := missPadding.{u} hα (show α < 1 by linarith) ha
      (show δ < (1-α)*(1-a) from hd)
    refine ⟨η,hη,u,hu,?_⟩
    intro Z _ N R hN hR S hS
    rw [← hc]
    refine h N R hN ?_ _ (by rw [hc]; linarith)
    intro T ht
    have hh : 1-α-δ ≤ betaAlpha α N.pmf R.pmf := by
      first | exact hR | exact (show 1-α-δ ≤ randomizedBeta α N R from hR).trans (randomizedBeta_le_deterministic _ _ _ hα.le)
    have he : ∀ P : ProbDist Z, eventMass P T = ∑ z, if z ∈ T then P.pmf z else 0 := by
      intro P
      rw [eventMass,← sum_filter,show univ.filter (fun z => z ∈ T) = T by ext; simp]
    refine hh.trans (csInf_le ?_ ?_)
    · refine ⟨0,?_⟩
      rintro _ ⟨f,_,rfl⟩
      exact sum_nonneg fun z _ => by split <;> first | exact R.nonneg _ | exact le_rfl
    · refine ⟨fun z => decide (z ∈ T),?_,?_⟩
      · have hh' := hc N T
        have hle : eventMass N Tᶜ ≤ α := by linarith only [hh',ht]
        rw [eventMass,show Tᶜ = univ.filter (fun z => z ∉ T) by ext; simp,sum_filter] at hle
        simpa only [decide_eq_true_eq,ite_not] using hle
      · simpa only [decide_eq_true_eq] using he R

end
open Lean in
run_cmd do
  for decl in [``MultiTestingMetric.floor,
      ``floor_cover] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
