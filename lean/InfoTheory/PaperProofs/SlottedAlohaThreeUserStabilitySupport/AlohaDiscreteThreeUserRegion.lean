import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaDiscreteAlgebraicEnclosure

/-! Relabel the physical dominant subsystem and apply the cited
three-user stability characterization. -/

open MeasureTheory Filter Set unitInterval
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

theorem aloha_hatLambda_reindex {n : ℕ} (e : Equiv.Perm (Fin n))
    {x p : Fin n → ℝ} (h : x ∈ hatLambda p) : x ∘ e ∈ hatLambda (p ∘ e) := by
  obtain ⟨hx, q, hq, hle⟩ := h
  refine ⟨fun i => hx (e i), q ∘ e, fun i => hq (e i), ?_⟩
  intro i
  have he : (Finset.univ.erase i).map e.toEmbedding = Finset.univ.erase (e i) := by
    rw [Finset.map_erase, Finset.map_univ_equiv e]
    rfl
  have hout : alohaThroughput (q ∘ e) i = alohaThroughput q (e i) := by
    unfold alohaThroughput
    simp only [Function.comp_apply]
    have hprod := Finset.prod_map (Finset.univ.erase i) e.toEmbedding (fun j => 1-q j)
    rw [he] at hprod
    exact congrArg (q (e i) * ·) hprod.symm
  rw [hout]
  exact hle (e i)

/-- A labeled dominant-region witness with the actual stationary law
and exact arrival PGFs. -/
def AlohaAlgebraicDominantWitness (law : ArrivalLaw) (p₁ : I) (p : Fin 2 → I)
    (x : Fin 3 → ℝ) : Prop :=
  ∃ (A : Fin 2 → PMF ℕ) (π : ProbabilityMeasure AlohaDiscreteDominantQueues) (lam : ℝ),
    Tendsto (alohaDiscreteDominantEmptyLaw A p₁ p) atTop (𝓝 π) ∧
    (∀ j, Integrable (fun n : ℕ => (n : ℝ)) (A j).toMeasure) ∧
    (∀ j (z : ℂ), ‖z‖ ≤ 1 →
      complexArrivalPgf (A j) z = arrivalPGF law (priorityArrivalMean (A j)) z) ∧
    AlohaDiscreteAlgebraicBranchInput A p₁ p ∧
    0 ≤ lam ∧
    lam < alohaDiscreteDominantService
      (alohaDiscreteDominantQueueBatch A (π : Measure AlohaDiscreteDominantQueues).toPMF) p₁ p Prod.fst ∧
    x = priorityArrivalVector lam (A 0) (A 1)

/-- The physical regions in the cited characterization each admit a
witness in the coordinate order with the dominant user first. -/
def AlohaAlgebraicDominanceModel (law : ArrivalLaw) (Dom : SzpankowskiDominanceInput 3) : Prop :=
  ∀ (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (k : Fin 3)
    (x : Fin 3 → ℝ), x ∈ Dom.R_dom k p →
      ∃ e : Equiv.Perm (Fin 3), e 0 = k ∧
        AlohaAlgebraicDominantWitness law ⟨p (e 0), hp (e 0)⟩
          (fun i : Fin 2 => ⟨p (e i.succ), hp (e i.succ)⟩) (x ∘ e)

theorem aloha_discrete_three_exact_regions (law : ArrivalLaw) (Dom : SzpankowskiDominanceInput 3)
    (hModel : AlohaAlgebraicDominanceModel law Dom) :
    (∀ (p : Fin 3 → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
      Dom.Lambda p ⊆ hatLambda p ∧ hatLambda p ⊆ regionM 3) ∧
    regionSALOHA Dom = regionM 3 := by
  apply thm1_parts2_and_3 Dom
  intro p hp k x hx
  obtain ⟨e, _, A, π, lam, hWeak, hInt, hPGF, hB, hn, hs, hx'⟩ := hModel p hp k x hx
  have h := aloha_discrete_algebraic_dominant_enclosure law A _ _ π hWeak hInt hPGF hB hn hs
  rw [← hx'] at h
  have hPv : alohaDiscreteDominantAccessVector ⟨p (e 0), hp (e 0)⟩
      (fun i : Fin 2 => ⟨p (e i.succ), hp (e i.succ)⟩) = p ∘ e := by
    funext i
    fin_cases i <;> rfl
  rw [hPv] at h
  have h' := aloha_hatLambda_reindex e.symm h
  have hxp : (x ∘ e) ∘ e.symm = x := by funext i; simp
  have hpp : (p ∘ e) ∘ e.symm = p := by funext i; simp
  rwa [hxp, hpp] at h'

open Lean Elab Command in
run_cmd do
  for n in [``aloha_hatLambda_reindex, ``aloha_discrete_three_exact_regions] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
