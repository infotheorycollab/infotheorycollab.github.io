import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.AlohaDiscreteThreeUserRegion

/-! The cited dominance enclosure with the zero arrival vector included
independently of the strict dominant-service tests. -/

open MeasureTheory Filter Set unitInterval
open scoped Topology

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- The physical stability region includes the zero arrival vector from empty
queues, even when all service probabilities vanish. -/
structure AlohaDiscreteDominanceInputWithOrigin where
  Lambda : (Fin 3 → ℝ) → Set (Fin 3 → ℝ)
  R_dom : Fin 3 → (Fin 3 → ℝ) → Set (Fin 3 → ℝ)
  origin_mem : ∀ p, (∀ i, 0 ≤ p i ∧ p i ≤ 1) → 0 ∈ Lambda p
  szpankowski_lower : ∀ p, (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
    (⋃ k : Fin 3, R_dom k p) ⊆ Lambda p
  szpankowski_upper : ∀ p, (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
    Lambda p ⊆ closure (insert 0 (⋃ k : Fin 3, R_dom k p))
  persistent_dom : ∀ q lam : Fin 3 → ℝ,
    (∀ i, 0 ≤ q i ∧ q i ≤ 1) →
    (∀ i, 0 ≤ lam i ∧ lam i < alohaThroughput q i) → lam ∈ Lambda q

/-- Adjoining the origin to each labeled region preserves the actual stability set. -/
def AlohaDiscreteDominanceInputWithOrigin.toSzpankowski (Dom : AlohaDiscreteDominanceInputWithOrigin) :
    SzpankowskiDominanceInput 3 where
  Lambda := Dom.Lambda
  R_dom := fun k p => insert 0 (Dom.R_dom k p)
  szpankowski_lower := by
    intro p hp x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    rcases mem_insert_iff.mp hk with rfl | hk
    · exact Dom.origin_mem p hp
    · exact Dom.szpankowski_lower p hp (mem_iUnion_of_mem k hk)
  szpankowski_upper := by
    intro p hp
    refine (Dom.szpankowski_upper p hp).trans (closure_mono (insert_subset_iff.mpr ⟨?_, ?_⟩))
    · exact mem_iUnion_of_mem (0 : Fin 3) (mem_insert _ _)
    · exact iUnion_mono fun k => subset_insert _ _
  persistent_dom := Dom.persistent_dom

/-- The labeled strict regions supply physical dominant-system witnesses
at every nonzero arrival vector. -/
def AlohaAlgebraicDominanceModelWithOrigin (law : ArrivalLaw)
    (Dom : AlohaDiscreteDominanceInputWithOrigin) : Prop :=
  ∀ (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (k : Fin 3)
    (x : Fin 3 → ℝ), x ∈ Dom.R_dom k p → x ≠ 0 →
      ∃ e : Equiv.Perm (Fin 3), e 0 = k ∧
        AlohaAlgebraicDominantWitness law ⟨p (e 0), hp (e 0)⟩
          (fun i : Fin 2 => ⟨p (e i.succ), hp (e i.succ)⟩) (x ∘ e)

theorem aloha_discrete_three_exact_regions_with_origin (law : ArrivalLaw)
    (Dom : AlohaDiscreteDominanceInputWithOrigin) (hModel : AlohaAlgebraicDominanceModelWithOrigin law Dom) :
    (∀ (p : Fin 3 → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
      Dom.Lambda p ⊆ hatLambda p ∧ hatLambda p ⊆ regionM 3) ∧
    closure (⋃ (p : Fin 3 → ℝ) (_ : ∀ i, 0 ≤ p i ∧ p i ≤ 1), Dom.Lambda p) = regionM 3 := by
  change (∀ (p : Fin 3 → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
    Dom.toSzpankowski.Lambda p ⊆ hatLambda p ∧ hatLambda p ⊆ regionM 3) ∧
      regionSALOHA Dom.toSzpankowski = regionM 3
  apply thm1_parts2_and_3
  intro p hp k x hx
  by_cases hzero : x = 0
  · subst x
    refine ⟨fun i => le_rfl, 0, (fun i => ⟨le_rfl, (hp i).1⟩), ?_⟩
    intro i
    simp [alohaThroughput]
  obtain ⟨e, _, A, π, lam, hWeak, hInt, hPGF, hB, hn, hs, hx'⟩ :=
    hModel p hp k x (mem_of_mem_insert_of_ne hx hzero) hzero
  have h := aloha_discrete_algebraic_dominant_enclosure law A _ _ π hWeak hInt hPGF hB hn hs
  rw [← hx'] at h
  have hPv : alohaDiscreteDominantAccessVector ⟨p (e 0), hp (e 0)⟩
      (fun i : Fin 2 => ⟨p (e i.succ), hp (e i.succ)⟩) = p ∘ e := by
    funext i
    fin_cases i <;> rfl
  rw [hPv] at h
  have h' := aloha_hatLambda_reindex e.symm h
  have hx' : (x ∘ e) ∘ e.symm = x := by funext i; simp
  have hp' : (p ∘ e) ∘ e.symm = p := by funext i; simp
  rwa [hx', hp'] at h'

open Lean Elab Command in
run_cmd do
  for n in [``AlohaDiscreteDominanceInputWithOrigin, ``AlohaDiscreteDominanceInputWithOrigin.toSzpankowski,
      ``AlohaAlgebraicDominanceModelWithOrigin, ``aloha_discrete_three_exact_regions_with_origin] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
