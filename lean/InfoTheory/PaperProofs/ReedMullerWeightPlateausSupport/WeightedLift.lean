import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ReedMullerLattice

/-! Disjoint substitutions realize monomial cost as ordinary squarefree degree. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open Finset Function
open scoped BigOperators

def monomialCost {b : ℕ} (cost : Fin b → ℕ) (s : Finset (Fin b)) : ℕ :=
  ∑ i ∈ s, cost i

def weightedDegreeAtMost {b : ℕ} (cost : Fin b → ℕ)
    (s : Finset (Finset (Fin b))) (d : ℕ) : Prop :=
  ∀ T ∈ s, monomialCost cost T ≤ d

theorem monomial_block_union_injective {b m : ℕ} (B : Fin b → Finset (Fin m))
    (hne : ∀ i, (B i).Nonempty) (hdis : Pairwise (Disjoint on B)) :
    Function.Injective (fun S : Finset (Fin b) => S.biUnion B) := by
  have hsub {S T : Finset (Fin b)} (hST : S.biUnion B = T.biUnion B) : S ⊆ T := by
    intro i hi
    obtain ⟨x,hx⟩ := hne i
    have hxS := Finset.mem_biUnion.2 ⟨i,hi,hx⟩
    have hxT : x ∈ T.biUnion B := hST ▸ hxS
    obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.1 hxT
    have he : i=j := by
      by_contra! hij
      exact Finset.disjoint_left.1 (hdis hij) hx hxj
    simpa [he] using hj
  exact fun _ _ hST => Finset.Subset.antisymm (hsub hST) (hsub hST.symm)

noncomputable def liftMonomials {b m : ℕ} (B : Fin b → Finset (Fin m))
    (hne : ∀ i, (B i).Nonempty) (hdis : Pairwise (Disjoint on B))
    (s : Finset (Finset (Fin b))) : Finset (Finset (Fin m)) :=
  s.map ⟨fun S => S.biUnion B, monomial_block_union_injective B hne hdis⟩

theorem liftMonomials_eval {b m : ℕ} (B : Fin b → Finset (Fin m))
    (hne : ∀ i, (B i).Nonempty) (hdis : Pairwise (Disjoint on B))
    (s : Finset (Finset (Fin b))) (x : Fin m → ZMod 2) :
    xorMonomialSum (liftMonomials B hne hdis s) x =
      xorMonomialSum s (fun i => ∏ j ∈ B i, x j) := by
  classical
  unfold xorMonomialSum liftMonomials
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro T _
  exact Finset.prod_biUnion (fun _ _ _ _ hij => hdis hij)

theorem liftMonomials_degree_iff {b m : ℕ} (B : Fin b → Finset (Fin m)) (cost : Fin b → ℕ)
    (hcost : ∀ i, (B i).card = cost i)
    (hne : ∀ i, (B i).Nonempty) (hdis : Pairwise (Disjoint on B))
    (s : Finset (Finset (Fin b))) (d : ℕ) :
    (∀ T ∈ liftMonomials B hne hdis s, T.card ≤ d) ↔ weightedDegreeAtMost cost s d := by
  have hcard (T : Finset (Fin b)) : (T.biUnion B).card = monomialCost cost T := by
    unfold monomialCost
    rw [Finset.card_biUnion (fun _ _ _ _ hij => hdis hij)]
    exact Finset.sum_congr rfl fun i _ => hcost i
  constructor
  · intro h T hT
    rw [← hcard T]
    exact h _ (Finset.mem_map.2 ⟨T,hT,rfl⟩)
  · intro h T hT
    obtain ⟨U,hU,rfl⟩ := Finset.mem_map.1 hT
    dsimp only [Function.Embedding.coeFn_mk]
    rw [hcard]
    exact h U hU

private theorem monomial_sum_at_indicator {m : ℕ} (s : Finset (Finset (Fin m)))
    (U : Finset (Fin m)) :
    xorMonomialSum s (fun i => if i ∈ U then 1 else 0) =
      ∑ V ∈ U.powerset, if V ∈ s then (1 : ZMod 2) else 0 := by
  classical
  have h (V : Finset (Fin m)) :
      (∏ i ∈ V, if i ∈ U then (1:ZMod 2) else 0) = if V ⊆ U then 1 else 0 := by
    split_ifs with hs
    · exact prod_eq_one fun i hi => if_pos (hs hi)
    · obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp hs
      exact Finset.prod_eq_zero hi (if_neg hn)
  have he : s.filter (fun V => V ⊆ U) = U.powerset.filter (fun V => V ∈ s) := by
    ext V
    simp [and_comm]
  unfold xorMonomialSum
  simp_rw [h]
  rw [← Finset.sum_filter, he, Finset.sum_filter]

theorem xorMonomialSum_injective (m : ℕ) :
    Function.Injective (xorMonomialSum (m := m)) := by
  classical
  intro s t hst
  have hpartial (U : Finset (Fin m)) :
      (∑ V ∈ U.powerset, if V ∈ s then (1:ZMod 2) else 0) =
        ∑ V ∈ U.powerset, if V ∈ t then (1:ZMod 2) else 0 := by
    rw [← monomial_sum_at_indicator s U, ← monomial_sum_at_indicator t U, hst]
  have hm (n : ℕ) : ∀ U : Finset (Fin m), U.card = n → (U ∈ s ↔ U ∈ t) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hn
      have hrest :
          (∑ V ∈ U.powerset.erase U, if V ∈ s then (1:ZMod 2) else 0) =
            ∑ V ∈ U.powerset.erase U, if V ∈ t then (1:ZMod 2) else 0 := by
        apply sum_congr rfl
        intro V hV
        have hv := Finset.mem_erase.1 hV
        have hsub := Finset.mem_powerset.1 hv.2
        have hcard := Finset.card_lt_card (ssubset_of_subset_of_ne hsub hv.1)
        rw [hn] at hcard
        exact if_congr (ih V.card hcard V rfl) rfl rfl
      have hs := sum_erase_add U.powerset (fun V => if V∈s then (1:ZMod 2) else 0)
        (show U ∈ U.powerset by simp)
      have ht := sum_erase_add U.powerset (fun V => if V∈t then (1:ZMod 2) else 0)
        (show U ∈ U.powerset by simp)
      have hbit : (if U∈s then (1:ZMod 2) else 0) = if U∈t then 1 else 0 := by
        apply add_left_cancel (a := ∑ V ∈ U.powerset.erase U, if V∈s then (1:ZMod 2) else 0)
        rw [hs, hrest, ht, hpartial]
      by_cases hu : U ∈ s <;> by_cases hv : U ∈ t <;> simp_all
  ext U
  exact hm U.card U rfl

theorem weighted_lift_reedMuller_membership_iff {b m : ℕ}
    (B : Fin b → Finset (Fin m)) (cost : Fin b → ℕ)
    (hcost : ∀ i, (B i).card = cost i)
    (hne : ∀ i, (B i).Nonempty) (hdis : Pairwise (Disjoint on B))
    (s : Finset (Finset (Fin b))) (d : ℕ) :
    (fun x => xorMonomialSum s (fun i => ∏ j ∈ B i, x j)) ∈ reedMullerCode m d ↔
      weightedDegreeAtMost cost s d := by
  classical
  rw [← show xorMonomialSum (liftMonomials B hne hdis s) =
    (fun x => xorMonomialSum s (fun i => ∏ j ∈ B i, x j)) from
      funext (liftMonomials_eval B hne hdis s)]
  rw [← liftMonomials_degree_iff B cost hcost hne hdis s d]
  constructor
  · intro hf
    obtain ⟨T,hT,hf'⟩ := reedMuller_has_monomial_expansion hf
    rwa [xorMonomialSum_injective m hf']
  · intro h
    have he : xorMonomialSum (liftMonomials B hne hdis s) =
        ∑ T ∈ liftMonomials B hne hdis s, rmMonomial m T := by
      funext x
      simp [xorMonomialSum,rmMonomial,Finset.sum_apply]
    rw [he]
    exact Submodule.sum_mem _ (fun T hT => Submodule.subset_span ⟨T,h T hT,rfl⟩)

open Lean in
run_cmd do
  for name in #[``monomial_block_union_injective, ``liftMonomials_eval,
      ``liftMonomials_degree_iff, ``xorMonomialSum_injective, ``weighted_lift_reedMuller_membership_iff] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
