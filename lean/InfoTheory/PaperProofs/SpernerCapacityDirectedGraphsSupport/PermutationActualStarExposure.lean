import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationStarExposure
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationConditionalBound

/-! The exposure estimate for subsets of actual incident demands. -/

noncomputable section

open scoped Classical
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private theorem demand_arc_shape {V : Type*} [Fintype V] {H : DiGraph V} {v : V} {a : V × V}
    (ha : a ∈ incidentDemands H v) :
    demandLeaf v a ≠ v ∧
      (a.1 = v → a = (v, demandLeaf v a)) ∧
      (a.1 ≠ v → a = (demandLeaf v a, v)) := by
  have ⟨hEdge, hInc⟩ := (Finset.mem_filter.mp ha).2
  by_cases h : a.1 = v
  · have hLeaf : demandLeaf v a = a.2 := by simp [demandLeaf, h]
    refine ⟨?_, fun _ => Prod.ext h hLeaf.symm, fun hn => (hn h).elim⟩
    intro he
    exact H.irrefl v (by simpa only [h, ← hLeaf, he] using hEdge)
  · have hv := hInc.resolve_left h
    have hLeaf : demandLeaf v a = a.1 := by simp [demandLeaf, h]
    exact ⟨fun he => h (hLeaf.symm.trans he), fun he => (h he).elim, fun _ => Prod.ext hLeaf.symm hv⟩

/-- After restricting to zero or one assigned image, a prescribed set of
incident demands with distinct leaves has miss probability at most
`(C/(n-(j+1)))^j` in a single permutation. -/
theorem singlePermProb_actual_star_le {n : ℕ} {T H : DiGraph (Fin n)} (hT : IsTournament T)
    (v : Fin n) (S : Finset (Fin n × Fin n)) (hS : S ⊆ incidentDemands H v)
    (hInj : Set.InjOn (demandLeaf v) (S : Set (Fin n × Fin n))) (hSize : S.card + 1 < n)
    (base : Equiv.Perm (Fin n)) (D : Finset (Fin n)) (hD : D.card ≤ 1)
    {C : ℝ} (hC : 0 ≤ C)
    (hOut : ∀ y, ((Finset.univ.filter (T.edge y)).card : ℝ) ≤ C)
    (hIn : ∀ y, ((Finset.univ.filter (fun z => T.edge z y)).card : ℝ) ≤ C) :
    singlePermProb n (fun σ => (∀ a ∈ S, ¬ T.edge (σ a.1) (σ a.2)) ∧ σ ∈ agreementPerms base D) /
        singlePermProb n (fun σ => σ ∈ agreementPerms base D) ≤
      (C / ((n - (S.card + 1) : ℕ) : ℝ)) ^ S.card := by
  let L := S.image (demandLeaf v)
  let direction (x : Fin n) : Bool := decide (∃ a ∈ S, demandLeaf v a = x ∧ a.1 = v)
  let U := agreementPerms base D
  let miss (σ : Equiv.Perm (Fin n)) := ∀ a ∈ S, ¬ T.edge (σ a.1) (σ a.2)
  let reverse (σ : Equiv.Perm (Fin n)) :=
    ∀ x ∈ L, σ x ∈ starReverseLabels T direction (σ v) x
  have hCard : L.card = S.card := Finset.card_image_of_injOn hInj
  have hv : v ∉ L := by
    intro h
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp h
    exact (demand_arc_shape (hS ha)).1 he
  have hMiss (σ : Equiv.Perm (Fin n)) (h : miss σ) : reverse σ := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hne, hOutArc, hInArc⟩ := demand_arc_shape (hS ha)
    apply (mem_starReverseLabels_iff_missed hT direction (demandLeaf v a)
      (σ v) (σ (demandLeaf v a)) (fun he => hne ((σ.injective he).symm))).mpr
    by_cases hAv : a.1 = v
    · have hd : direction (demandLeaf v a) = true :=
        decide_eq_true_eq.mpr ⟨a, ha, rfl, hAv⟩
      rw [ite_eq_left hd]
      simpa only [congrArg Prod.fst (hOutArc hAv), congrArg Prod.snd (hOutArc hAv)] using h a ha
    · have hd : ¬ direction (demandLeaf v a) = true := by
        simp only [direction, decide_eq_true_eq]
        rintro ⟨b, hb, he, hbv⟩
        exact hAv ((hInj hb ha he) ▸ hbv)
      rw [ite_eq_right hd]
      simpa only [congrArg Prod.fst (hInArc hAv), congrArg Prod.snd (hInArc hAv)] using h a ha
  have hExposure := perm_oriented_star_filter_le T base D L v hD hv
    (by simpa only [Fintype.card_fin, hCard] using hSize) direction hC hOut hIn
  have hSub : U.filter miss ⊆ U.filter reverse := by
    intro σ h
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, hMiss σ (Finset.mem_filter.mp h).2⟩
  have hCount : ((U.filter miss).card : ℝ) ≤ (C / ((n - (S.card + 1) : ℕ) : ℝ)) ^ S.card * (U.card : ℝ) := by
    have hCompare : ((U.filter miss).card : ℝ) ≤ ((U.filter reverse).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hSub
    refine hCompare.trans ?_
    dsimp only at hExposure
    rw [Fintype.card_fin, hCard] at hExposure
    refine (le_of_eq ?_).trans hExposure
    apply congrArg (fun A : Finset (Equiv.Perm (Fin n)) => (A.card : ℝ))
    ext σ
    simp only [U, reverse, Finset.mem_filter]
  have hU : U.Nonempty := ⟨base, by simp [U, agreementPerms]⟩
  have hUpos : 0 < (U.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hU
  let den := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hDen : den ≠ 0 := by
    change (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Equiv.Perm (Fin n)) ≠ 0)
  have hNum (h : DecidablePred (fun σ => miss σ ∧ σ ∈ U)) :
      @Finset.filter _ (fun σ => miss σ ∧ σ ∈ U) h Finset.univ = U.filter miss := by
    ext σ
    simp [and_comm]
  have hCond (h : DecidablePred (fun σ => σ ∈ U)) :
      @Finset.filter _ (fun σ => σ ∈ U) h Finset.univ = U := by
    ext σ
    simp
  change (singlePermProb n (fun σ => miss σ ∧ σ ∈ U) /
    singlePermProb n (fun σ => σ ∈ U)) ≤ _
  unfold singlePermProb
  rw [hNum, hCond, div_div_div_cancel_right₀ hDen]
  exact (div_le_iff₀ hUpos).mpr hCount


/-- The miss bound for actual incident demands holds for independent
permutations after conditioning on coordinatewise image restrictions. -/
theorem permProb_actual_star_le {n k : ℕ} {T H : DiGraph (Fin n)} (hT : IsTournament T)
    (hk : 0 < k) (v : Fin n) (S : Finset (Fin n × Fin n)) (hS : S ⊆ incidentDemands H v)
    (hSize : S.card + 1 < n) (base : Fin k → Equiv.Perm (Fin n)) (D : Fin k → Finset (Fin n))
    (hD : ∀ i, (D i).card ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hOut : ∀ y, ((Finset.univ.filter (T.edge y)).card : ℝ) ≤ C)
    (hIn : ∀ y, ((Finset.univ.filter (fun z => T.edge z y)).card : ℝ) ≤ C) :
    let E (π : Fin k → Equiv.Perm (Fin n)) := ∀ i, π i ∈ agreementPerms (base i) (D i)
    permProb n k (fun π => E π ∧ ∀ a ∈ S, ∀ i, ¬ T.edge (π i a.1) (π i a.2)) /
      permProb n k E ≤ (C / ((n - (S.card + 1) : ℕ) : ℝ)) ^ (k * S.card) := by
  intro E
  let P (_ : Fin k) (σ : Equiv.Perm (Fin n)) := ∀ a ∈ S, ¬ T.edge (σ a.1) (σ a.2)
  let A (i : Fin k) (σ : Equiv.Perm (Fin n)) := σ ∈ agreementPerms (base i) (D i)
  by_cases hInj : Set.InjOn (demandLeaf v) (S : Set (Fin n × Fin n))
  · have hEq : (fun π : Fin k → Equiv.Perm (Fin n) =>
        E π ∧ ∀ a ∈ S, ∀ i, ¬ T.edge (π i a.1) (π i a.2)) =
        (fun π => (∀ i, P i (π i)) ∧ (∀ i, A i (π i))) := by
      funext π
      apply propext
      exact ⟨fun h => ⟨fun i a ha => h.2 a ha i, h.1⟩,
        fun h => ⟨h.2, fun a ha i => h.1 i a ha⟩⟩
    rw [hEq]
    exact permProb_conditional_forall_le_star P A fun i =>
      singlePermProb_actual_star_le hT v S hS hInj hSize (base i) (D i) (hD i) hC hOut hIn
  · let bad (π : Fin k → Equiv.Perm (Fin n)) :=
      E π ∧ ∀ a ∈ S, ∀ i, ¬ T.edge (π i a.1) (π i a.2)
    have hEmpty (h : DecidablePred bad) : @Finset.filter _ bad h Finset.univ = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro π _ hπ
      exact hInj (demandLeaf_injOn_of_all_missed hk hT v π S hS hπ.2)
    have hZero : permProb n k bad = 0 := by simp only [permProb, hEmpty, Finset.card_empty, Nat.cast_zero, zero_div]
    change permProb n k bad / permProb n k E ≤ _
    rw [hZero, zero_div]
    positivity

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
