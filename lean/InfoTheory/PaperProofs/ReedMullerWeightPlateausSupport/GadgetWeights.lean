import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ReedMullerLattice
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.DirectionalSampling

/-! The correction gadget with exactly one factor of two in its weight. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc ReedMullerGeneralDmc Finset

private theorem pair_powerset_erase_empty {α : Type*} [DecidableEq α] (a b : α) :
    ({a,b} : Finset α).powerset.erase ∅ = {{a},{b},{a,b}} := by
  have hb : ({b} : Finset α).powerset = {∅,{b}} := by
    ext U
    simp [Finset.subset_singleton_iff]
  rw [Finset.powerset_insert, hb, Finset.image_insert, Finset.image_singleton, Finset.insert_empty]
  ext U
  simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  aesop

private theorem monomial_pair_weight_cast {m : ℕ} {S T : Finset (Fin m)} (hST : S ≠ T)
    (hfull : S∪T = Finset.univ) :
    (xorMonomialWeight {S,T} : ℤ) =
      (2:ℤ)^(m-S.card)+(2:ℤ)^(m-T.card)-2 := by
  have h := xor_monomial_weight_expansion ({S,T} : Finset (Finset (Fin m)))
  rw [pair_powerset_erase_empty] at h
  have hneq : ({S} : Finset (Finset (Fin m))) ≠ {T} := by
    intro he
    exact hST (Finset.mem_singleton.1 (he ▸ Finset.mem_singleton_self S))
  have hneq' : ({S} : Finset (Finset (Fin m))) ≠ {S,T} := by
    intro he
    have hm : T ∈ ({S} : Finset (Finset (Fin m))) := he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self T)
    exact hST (Finset.mem_singleton.1 hm).symm
  have hS : ({S} : Finset (Finset (Fin m))) ∉ ({{T},{S,T}} : Finset (Finset (Finset (Fin m)))) := by
    simp [hneq,hneq']
  have hT : ({T} : Finset (Finset (Fin m))) ≠ {S,T} := by
    intro he
    have hm : S ∈ ({T} : Finset (Finset (Fin m))) := he.symm ▸ Finset.mem_insert_self S {T}
    exact hST (Finset.mem_singleton.1 hm)
  rw [Finset.sum_insert hS, Finset.sum_pair hT] at h
  simp only [Finset.card_singleton, Finset.singleton_biUnion, id_eq, Finset.card_pair hST,
    Finset.biUnion_insert, hfull, Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one,
    pow_one] at h
  linarith

/-- The number of nonzero evaluations is the Reed–Muller word weight
because the alphabet is binary. -/
theorem xorMonomialSum_rmWordWeight {m : ℕ} (S : Finset (Finset (Fin m))) :
    rmWordWeight (xorMonomialSum S) = xorMonomialWeight S := by
  classical
  unfold rmWordWeight xorMonomialWeight
  congr 1
  ext x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun h => by rw [h]; decide,fun h =>
    (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ h⟩

/-- The word weight of two complementary cylinder indicators is at most
the total size of the cylinders. -/
theorem two_cylinder_gadget_weight_upper {m : ℕ} {S T : Finset (Fin m)}
    (hST : S ≠ T) (hfull : S∪T = Finset.univ) :
    rmWordWeight (xorMonomialSum {S,T}) ≤ 2^(m-S.card)+2^(m-T.card) := by
  rw [xorMonomialSum_rmWordWeight]
  have h := monomial_pair_weight_cast hST hfull
  have hZ : (xorMonomialWeight {S,T}:ℤ) ≤ (2:ℤ)^(m-S.card)+(2:ℤ)^(m-T.card) := by
    omega
  exact_mod_cast hZ

/-- The XOR of two complementary cylinders has weight congruent to two
modulo four when each cylinder leaves at least two variables free. -/
theorem two_cylinder_gadget_weight {m : ℕ} {S T : Finset (Fin m)} (hST : S ≠ T)
    (hfull : S∪T = Finset.univ) (hS : 2 ≤ m-S.card) (hT : 2 ≤ m-T.card) :
    2 ∣ xorMonomialWeight {S,T} ∧ ¬ 4 ∣ xorMonomialWeight {S,T} := by
  have h := monomial_pair_weight_cast hST hfull
  obtain ⟨a,ha⟩ : (4:ℤ) ∣ (2:ℤ)^(m-S.card) := by
    simpa using pow_dvd_pow (2:ℤ) hS
  obtain ⟨b,hb⟩ : (4:ℤ) ∣ (2:ℤ)^(m-T.card) := by
    simpa using pow_dvd_pow (2:ℤ) hT
  constructor
  · have he : (2:ℤ) ∣ (xorMonomialWeight {S,T}:ℤ) := ⟨2*a+2*b-1,by omega⟩
    exact_mod_cast he
  · intro he
    obtain ⟨c,hc⟩ : (4:ℤ) ∣ (xorMonomialWeight {S,T}:ℤ) := by exact_mod_cast he
    omega

theorem two_cylinder_gadget_mem {m r : ℕ} {S T : Finset (Fin m)}
    (hS : S.card ≤ r) (hT : T.card ≤ r) :
    xorMonomialSum {S,T} ∈ reedMullerCode m r := by
  classical
  have he : xorMonomialSum {S,T} = ∑ A ∈ ({S,T} : Finset (Finset (Fin m))), rmMonomial m A := by
    funext x
    simp [xorMonomialSum, rmMonomial, Finset.sum_apply]
  rw [he]
  refine Submodule.sum_mem _ fun A hA => Submodule.subset_span ⟨A,?_,rfl⟩
  rcases Finset.mem_insert.1 hA with rfl | hA
  · exact hS
  · rwa [Finset.mem_singleton.1 hA]

theorem two_cylinder_gadget_zero {m : ℕ} {S T : Finset (Fin m)} (x : Fin m → ZMod 2)
    (hS : ∃ i ∈ S, x i = 0) (hT : ∃ i ∈ T, x i = 0) : xorMonomialSum {S,T} x = 0 := by
  classical
  unfold xorMonomialSum
  apply Finset.sum_eq_zero
  intro A hA
  obtain ⟨i,hi,hix⟩ : ∃ i ∈ A, x i = 0 := by
    rcases Finset.mem_insert.1 hA with h | h
    · simpa [h] using hS
    · simpa [Finset.mem_singleton.1 h] using hT
  exact Finset.prod_eq_zero hi hix

open Lean in
run_cmd do
  for name in #[``xorMonomialSum_rmWordWeight, ``two_cylinder_gadget_weight_upper,
      ``two_cylinder_gadget_weight, ``two_cylinder_gadget_mem, ``two_cylinder_gadget_zero] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
