import InfoTheory.Known.Entropy
import InfoTheory.Known.EntropyRegion
import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.SwapRegisters

/-! ## Shannon entropies in the five-register swap channel -/

open InfoTheory InfoTheory.Bridge
open scoped BigOperators

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

/-- Each register is a uniform bit string. The joint law is uniform on their product. -/
abbrev SwapInput := (r : Fin 5) → (Fin (swapRegBits r) → Bool)

abbrev RegisterOutput (S : Finset (Fin 5)) :=
  (r : {r // r ∈ S}) → (Fin (swapRegBits r) → Bool)

def restrictRegisters (S : Finset (Fin 5)) (x : SwapInput) : RegisterOutput S :=
  fun r => x r

noncomputable def swapInputLaw : ProbDist SwapInput := ProbDist.uniform

private lemma swap_map_equiv_uniform {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (e : A ≃ B) :
    (ProbDist.uniform : ProbDist A).map e = ProbDist.uniform := by
  classical
  apply probDist_ext
  intro b
  simp only [ProbDist.map, ProbDist.uniform]
  rw [Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a _ ha
    have h : e a ≠ b := fun he => ha ((e.eq_symm_apply).mpr he)
    simp [h]
  · simp

private lemma swap_uniform_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] :
    (ProbDist.uniform : ProbDist (A × B)).map Prod.fst = ProbDist.uniform := by
  classical
  apply probDist_ext
  intro a
  simp only [ProbDist.map, ProbDist.uniform, Fintype.sum_prod_type, Fintype.card_prod]
  rw [Finset.sum_eq_single a]
  · simp only [ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := B))]
  · intro a' _ h
    simp [h]
  · simp

private lemma swap_uniform_restriction (S : Finset (Fin 5)) :
    swapInputLaw.map (restrictRegisters S) = ProbDist.uniform := by
  let e := Equiv.piEquivPiSubtypeProd (fun r => r ∈ S)
    (fun r => Fin (swapRegBits r) → Bool)
  change swapInputLaw.map (Prod.fst ∘ e) = ProbDist.uniform
  rw [← map_comp_eq, swapInputLaw, swap_map_equiv_uniform, swap_uniform_fst]

lemma swap_register_entropy (S : Finset (Fin 5)) :
    shannonEntropy (swapInputLaw.map (restrictRegisters S)) = regEntropy S := by
  classical
  have hcard : Fintype.card (RegisterOutput S) = 2 ^ regEntropy S := by
    rw [Fintype.card_pi]
    simp_rw [Fintype.card_pi_const, Fintype.card_bool]
    exact (Finset.prod_subtype S (fun _ => Iff.rfl) (fun r => 2 ^ swapRegBits r)).symm.trans
      (Finset.prod_pow_eq_pow_sum S swapRegBits 2)
  rw [swap_uniform_restriction, Known.shannonEntropy_uniform, hcard, Nat.cast_pow, Nat.cast_ofNat]
  unfold log2
  rw [Real.log_pow, mul_div_cancel_right₀ _ (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))]

private lemma swap_map_fst {A U : Type*} [Fintype A] [Fintype U] (Q : ProbDist (A × U)) :
    Q.map Prod.fst = Q.fst := by
  classical
  apply probDist_ext
  intro a
  simp only [ProbDist.map, ProbDist.fst, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ h
    simp [h]
  · simp

private lemma swap_map_snd {A U : Type*} [Fintype A] [Fintype U] (Q : ProbDist (A × U)) :
    Q.map Prod.snd = Q.snd := by
  classical
  apply probDist_ext
  intro u
  simp only [ProbDist.map, ProbDist.snd, Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single u]
  · simp
  · intro u' _ h
    simp [h]
  · simp

lemma swap_register_cond_entropy (S U : Finset (Fin 5)) :
    condEntropy (swapInputLaw.mapPair (restrictRegisters S) (restrictRegisters U)) =
      condRegEntropy S U := by
  classical
  have hJoint :
      shannonEntropy (swapInputLaw.mapPair (restrictRegisters S) (restrictRegisters U)) =
        shannonEntropy (swapInputLaw.map (restrictRegisters (S ∪ U))) := by
    apply Known.MapEntropy.entropy_map_eq_of_ker
    intro x y
    simp only [Prod.mk.injEq, funext_iff, restrictRegisters]
    constructor
    · intro h
      exact ⟨fun r => h ⟨r, Finset.mem_union_left U r.property⟩,
        fun r => h ⟨r, Finset.mem_union_right S r.property⟩⟩
    · rintro ⟨hS, hU⟩ r
      rcases Finset.mem_union.mp r.property with hr | hr
      · exact hS ⟨r, hr⟩
      · exact hU ⟨r, hr⟩
  have hMarg : (swapInputLaw.mapPair (restrictRegisters S) (restrictRegisters U)).snd =
      swapInputLaw.map (restrictRegisters U) := by
    rw [← swap_map_snd, ProbDist.mapPair, map_comp_eq]
    rfl
  have hSum : regEntropy (S ∪ U) = condRegEntropy S U + regEntropy U := by
    simp only [condRegEntropy, regEntropy]
    have hDisjoint : Disjoint (S \ U) U := Finset.sdiff_disjoint
    rw [← Finset.sum_union hDisjoint, Finset.sdiff_union_self_eq_union]
  rw [condEntropy, hJoint, hMarg, swap_register_entropy, swap_register_entropy, hSum, Nat.cast_add]
  ring

/-- The average conditional value of `g` for three deterministic outputs. -/
noncomputable def swapConditionalG {U : Type*} [Fintype U]
    (Q : ProbDist (SwapInput × U)) (Y₁ Z Y₂ : Finset (Fin 5)) : ℝ :=
  condEntropy (Q.map fun x => (restrictRegisters Y₁ x.1, x.2)) +
    condEntropy (Q.map fun x => (restrictRegisters Z x.1, x.2)) -
    2 * condEntropy (Q.map fun x => (restrictRegisters Y₂ x.1, x.2))

/-- Upper concave envelope at the uniform input law, expressed as a supremum over
finite auxiliary mixtures with the given input marginal. -/
noncomputable def swapUpperEnvelope (Y₁ Z Y₂ : Finset (Fin 5)) : ℝ :=
  sSup {t | ∃ (n : ℕ) (Q : ProbDist (SwapInput × Fin n)),
    Q.fst = swapInputLaw ∧ swapConditionalG Q Y₁ Z Y₂ = t}

noncomputable def swapObserve (U : Finset (Fin 5)) :
    ProbDist (SwapInput × Fin (Fintype.card (RegisterOutput U))) :=
  swapInputLaw.map fun x => (x, Fintype.equivFin (RegisterOutput U) (restrictRegisters U x))

private lemma swap_map_id {A : Type*} [Fintype A] (P : ProbDist A) : P.map id = P := by
  classical
  apply probDist_ext
  intro x
  simp only [ProbDist.map, id_eq]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ h
    simp [h]
  · simp

private lemma swapObserve_fst (U : Finset (Fin 5)) :
    (swapObserve U).fst = swapInputLaw := by
  rw [← swap_map_fst, swapObserve, map_comp_eq]
  exact swap_map_id _

private lemma swap_observed_entropy (S U : Finset (Fin 5)) :
    condEntropy ((swapObserve U).map fun x => (restrictRegisters S x.1, x.2)) =
      condRegEntropy S U := by
  let e := Fintype.equivFin (RegisterOutput U)
  let Q := swapInputLaw.mapPair (restrictRegisters S) (restrictRegisters U)
  have hObserve :
      ((swapObserve U).map fun x => (restrictRegisters S x.1, x.2)) = Q.map (Equiv.prodCongr (.refl _) e) := by
    unfold swapObserve Q ProbDist.mapPair
    rw [map_comp_eq, map_comp_eq]
    rfl
  rw [hObserve, condEntropy, shannonEntropy_map_equiv, ← swap_map_snd, map_comp_eq]
  change shannonEntropy Q - shannonEntropy (Q.map (e ∘ Prod.snd)) = _
  rw [← map_comp_eq, shannonEntropy_map_equiv, swap_map_snd, ← condEntropy]
  exact swap_register_cond_entropy S U

private lemma swap_envelope_ge_observed (Y₁ Z Y₂ U : Finset (Fin 5)) :
    swapConditionalG (swapObserve U) Y₁ Z Y₂ ≤ swapUpperEnvelope Y₁ Z Y₂ := by
  apply le_csSup
  · refine ⟨log2 (Fintype.card (RegisterOutput Y₁)) + log2 (Fintype.card (RegisterOutput Z)), ?_⟩
    rintro _ ⟨n, Q, _, rfl⟩
    unfold swapConditionalG
    have hY₁ := condEntropy_le_log2_card (Q.map fun x => (restrictRegisters Y₁ x.1, x.2))
    have hZ := condEntropy_le_log2_card (Q.map fun x => (restrictRegisters Z x.1, x.2))
    have hY₂ := condEntropy_nonneg (Q.map fun x => (restrictRegisters Y₂ x.1, x.2))
    linarith
  · exact ⟨_, _, swapObserve_fst U, rfl⟩

private lemma swapConditionalG₁_eq (U : Finset (Fin 5)) :
    swapConditionalG (swapObserve U) regY1_1 regZ_1 regY2_1 = swapG1 U := by
  simp only [swapConditionalG, swap_observed_entropy, swapG1, Int.cast_add, Int.cast_sub,
    Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]

private lemma swapConditionalG₂_eq (U : Finset (Fin 5)) :
    swapConditionalG (swapObserve U) regY1_2 regZ_2 regY2_2 = swapG2 U := by
  simp only [swapConditionalG, swap_observed_entropy, swapG2, Int.cast_add, Int.cast_sub,
    Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]

/-- Proposition 3 in Shannon entropy on the five independent uniform bit strings.
The second coordinate's channel outputs use the swapped registers. -/
theorem prop3_swap_obstruction_shannon :
    (shannonEntropy (swapInputLaw.map (restrictRegisters (regY1_1 ∪ regY1_2))) +
      shannonEntropy (swapInputLaw.map (restrictRegisters (regZ_1 ∪ regZ_2))) -
      2 * shannonEntropy (swapInputLaw.map (restrictRegisters (regY2_1 ∪ regY2_2))) = 39) ∧
    (∀ m1 m2 : Fin 3 → Bool,
      swapConditionalG (swapObserve (crossSubset1 m1)) regY1_1 regZ_1 regY2_1 +
      swapConditionalG (swapObserve (crossSubset2 m2)) regY1_2 regZ_2 regY2_2 ≤ 38) ∧
    (∀ m1 m2 : Fin 3 → Bool,
      (∃ i, m1 i = true) → (∃ j, m2 j = true) →
      swapConditionalG (swapObserve (crossSubset1 m1)) regY1_1 regZ_1 regY2_1 +
      swapConditionalG (swapObserve (crossSubset2 m2)) regY1_2 regZ_2 regY2_2 ≤ 36) ∧
    (swapConditionalG (swapObserve regY2_1) regY1_1 regZ_1 regY2_1 = 22) ∧
    (swapConditionalG (swapObserve regY2_2) regY1_2 regZ_2 regY2_2 = 22) ∧
    (44 ≤ swapUpperEnvelope regY1_1 regZ_1 regY2_1 +
      swapUpperEnvelope regY1_2 regZ_2 regY2_2) := by
  have hSelf₁ : swapConditionalG (swapObserve regY2_1) regY1_1 regZ_1 regY2_1 = 22 := by
    rw [swapConditionalG₁_eq]
    exact_mod_cast (show swapG1 regY2_1 = 22 by decide)
  have hSelf₂ : swapConditionalG (swapObserve regY2_2) regY1_2 regZ_2 regY2_2 = 22 := by
    rw [swapConditionalG₂_eq]
    exact_mod_cast (show swapG2 regY2_2 = 22 by decide)
  refine ⟨?_, ?_, ?_, hSelf₁, hSelf₂, ?_⟩
  · simp only [swap_register_entropy]
    exact_mod_cast prop3_swap_obstruction.1
  · intro m1 m2
    rw [swapConditionalG₁_eq, swapConditionalG₂_eq]
    exact_mod_cast prop3_swap_obstruction.2.1 m1 m2
  · intro m1 m2 h1 h2
    rw [swapConditionalG₁_eq, swapConditionalG₂_eq]
    exact_mod_cast prop3_swap_obstruction.2.2.1 m1 m2 h1 h2
  · have h1 := swap_envelope_ge_observed regY1_1 regZ_1 regY2_1 regY2_1
    have h2 := swap_envelope_ge_observed regY1_2 regZ_2 regY2_2 regY2_2
    linarith

run_cmd do
  for result in #[``swap_register_entropy, ``swap_register_cond_entropy,
      ``prop3_swap_obstruction_shannon] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
