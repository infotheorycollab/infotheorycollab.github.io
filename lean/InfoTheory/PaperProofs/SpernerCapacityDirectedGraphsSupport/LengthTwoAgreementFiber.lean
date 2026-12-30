import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoAgreementDecomposition

/-! Encode candidates grouped by overlap and agreement size. -/

noncomputable section

open scoped Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

def lengthTwoAgreementFiber {n m : ℕ} (a : lengthTwoSupports n m × Equiv.Perm (Fin m)) (s d : ℕ) :
    Finset (lengthTwoSupports n m × Equiv.Perm (Fin m)) :=
  (lengthTwoCandidates n m).filter fun b => (a.1.1 ∩ b.1.1).card = s ∧ (lengthTwoAgreement a b).card = d

private abbrev AgreementFiberData {n m : ℕ} (a : lengthTwoSupports n m × Equiv.Perm (Fin m)) (s d : ℕ) :=
  a.1.1.powersetCard (m - d) × a.1.1.powersetCard (s - d) ×
    (Finset.univ : Finset (Fin n)).powersetCard (m - s) × Equiv.Perm (Fin (m - d))

private def lengthTwoAgreementFiberEncode {n m : ℕ} (a : lengthTwoSupports n m × Equiv.Perm (Fin m))
    (ha : a ∈ lengthTwoCandidates n m) (s d : ℕ) (b : lengthTwoAgreementFiber a s d) :
    AgreementFiberData a s d := by
  obtain ⟨hb, hs, hd⟩ := Finset.mem_filter.mp b.property
  let D := lengthTwoAgreement a b.val
  let I := a.1.1 ∩ b.val.1.1
  have hId : D ⊆ I := lengthTwoAgreement_subset_inter a b.val
  have hDa : D ⊆ a.1.1 := hId.trans Finset.inter_subset_left
  have hA := (Finset.mem_powersetCard.mp a.1.property).2
  have hB := (Finset.mem_powersetCard.mp b.val.1.property).2
  have hPart₁ : (a.1.1 \ D).card = m - d := by rw [Finset.card_sdiff_of_subset hDa, hA, hd]
  have hPart₂ : (I \ D).card = s - d := by rw [Finset.card_sdiff_of_subset hId, hs, hd]
  have hPart₃ : (b.val.1.1 \ a.1.1).card = m - s := by
    have h := Finset.card_sdiff_add_card_inter b.val.1.1 a.1.1
    rw [Finset.inter_comm, hs, hB] at h
    omega
  have hResid : (b.val.1.1 \ D).card = m - d := (lengthTwoAgreement_residual_card a b.val).trans (by rw [hd])
  exact
    (⟨a.1.1 \ D, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, hPart₁⟩⟩,
      ⟨I \ D, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans Finset.inter_subset_left, hPart₂⟩⟩,
      ⟨b.val.1.1 \ a.1.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hPart₃⟩⟩,
      lengthTwoAgreement_residualPerm a b.val ha hb hResid)

private theorem lengthTwoAgreementFiberEncode_injective {n m : ℕ}
    (a : lengthTwoSupports n m × Equiv.Perm (Fin m)) (ha : a ∈ lengthTwoCandidates n m) (s d : ℕ) :
    Function.Injective (lengthTwoAgreementFiberEncode a ha s d) := by
  intro b c h
  let D := lengthTwoAgreement a b.val
  let E := lengthTwoAgreement a c.val
  have h₁ : a.1.1 \ D = a.1.1 \ E := congrArg (fun x : AgreementFiberData a s d => x.1.val) h
  have h₂ : (a.1.1 ∩ b.val.1.1) \ D = (a.1.1 ∩ c.val.1.1) \ E :=
    congrArg (fun x : AgreementFiberData a s d => x.2.1.val) h
  have h₃ : b.val.1.1 \ a.1.1 = c.val.1.1 \ a.1.1 :=
    congrArg (fun x : AgreementFiberData a s d => x.2.2.1.val) h
  have hD : D = E := by
    have hDb : D ⊆ a.1.1 := (lengthTwoAgreement_subset_inter a b.val).trans Finset.inter_subset_left
    have hEc : E ⊆ a.1.1 := (lengthTwoAgreement_subset_inter a c.val).trans Finset.inter_subset_left
    ext x
    by_cases hx : x ∈ a.1.1
    · have hDiff := congrArg (fun S : Finset (Fin n) => x ∈ S) h₁
      simpa [hx] using not_congr (Iff.of_eq hDiff)
    · exact iff_of_false (fun hb => hx (hDb hb)) (fun hc => hx (hEc hc))
  have hSupport : b.val.1.1 = c.val.1.1 := by
    rw [← lengthTwoAgreement_support_partition a b.val, ← lengthTwoAgreement_support_partition a c.val]
    change D ∪ _ ∪ _ = E ∪ _ ∪ _
    rw [h₂, h₃, hD]
  have hbS : b.val.1 = c.val.1 := Subtype.ext hSupport
  have hb₀ := (Finset.mem_filter.mp b.property).1
  have hc₀ := (Finset.mem_filter.mp c.property).1
  have hbD : D.card = d := (Finset.mem_filter.mp b.property).2.2
  have hcD : E.card = d := (Finset.mem_filter.mp c.property).2.2
  have hbLen : (b.val.1.1 \ D).card = m - d := (lengthTwoAgreement_residual_card a b.val).trans (by rw [hbD])
  have hcLen : (c.val.1.1 \ E).card = m - d := (lengthTwoAgreement_residual_card a c.val).trans (by rw [hcD])
  have hPerm : lengthTwoAgreement_residualPerm a b.val ha hb₀ hbLen =
      lengthTwoAgreement_residualPerm a c.val ha hc₀ hcLen :=
    congrArg (fun x : AgreementFiberData a s d => x.2.2.2) h
  have hAct (u : Fin n) (hu : u ∈ b.val.1.1) :
      lengthTwoCandidateAction b.val u = lengthTwoCandidateAction c.val u := by
    by_cases hx : u ∈ D
    · have hy : u ∈ E := hD ▸ hx
      exact (Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2
    · have hRes : b.val.1.1 \ D = c.val.1.1 \ E := by rw [hSupport, hD]
      let e := (b.val.1.1 \ D).orderEmbOfFin hbLen
      let f := (c.val.1.1 \ E).orderEmbOfFin hcLen
      have hIso : e = f := by
        dsimp [e, f]
        congr 1
      have huR : u ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_sdiff.mpr ⟨hu, hx⟩
      obtain ⟨j, rfl⟩ := huR
      have he := lengthTwoAgreement_residualPerm_action a b.val ha hb₀ hbLen j
      have hf := lengthTwoAgreement_residualPerm_action a c.val ha hc₀ hcLen j
      change e (lengthTwoAgreement_residualPerm a b.val ha hb₀ hbLen j) = lengthTwoCandidateAction b.val (e j) at he
      change f (lengthTwoAgreement_residualPerm a c.val ha hc₀ hcLen j) = lengthTwoCandidateAction c.val (f j) at hf
      rw [hIso, hPerm] at he
      rw [hIso]
      exact he.symm.trans hf
  apply Subtype.ext
  refine Prod.ext hbS ?_
  apply lengthTwoCandidateAction_eq_of_on_support b.val.1
  intro u hu
  have hRight : (b.val.1, c.val.2) = c.val := Prod.ext hbS rfl
  rw [hRight]
  exact hAct u hu

/-- Counting the three selected sets and the residual permutation gives an
upper bound for the fiber with fixed overlap and agreement sizes. -/
theorem lengthTwoAgreementFiber_card_le {n m : ℕ}
    (a : lengthTwoSupports n m × Equiv.Perm (Fin m)) (ha : a ∈ lengthTwoCandidates n m) (s d : ℕ) :
    (lengthTwoAgreementFiber a s d).card ≤ m.choose (m - d) * m.choose (s - d) *
      n.choose (m - s) * (m - d).factorial := by
  have h := Fintype.card_le_of_injective (lengthTwoAgreementFiberEncode a ha s d)
    (lengthTwoAgreementFiberEncode_injective a ha s d)
  have haCard := (Finset.mem_powersetCard.mp a.1.property).2
  simpa only [AgreementFiberData, Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard, haCard,
    Finset.card_univ, Fintype.card_fin, Fintype.card_perm, Nat.mul_assoc] using h

/-- The elementary high-agreement counting bound used in the second moment. -/
theorem lengthTwoAgreementFiber_card_le_powers {n m : ℕ}
    (a : lengthTwoSupports n m × Equiv.Perm (Fin m)) (ha : a ∈ lengthTwoCandidates n m)
    {s d : ℕ} (hsm : s ≤ m) (hm : 1 ≤ m) :
    (lengthTwoAgreementFiber a s d).card ≤ n ^ (m - s) * m ^ (3 * (m - d)) := by
  let t := m - d
  have hA := Nat.choose_le_pow m t
  have hB : m.choose (s - d) ≤ m ^ t :=
    (Nat.choose_le_pow m (s - d)).trans (Nat.pow_le_pow_right hm (Nat.sub_le_sub_right hsm d))
  have hC := Nat.choose_le_pow n (m - s)
  have hD : t.factorial ≤ m ^ t :=
    t.factorial_le_pow.trans (Nat.pow_le_pow_left (Nat.sub_le m d) t)
  refine (lengthTwoAgreementFiber_card_le a ha s d).trans ?_
  change m.choose t * m.choose (s - d) * n.choose (m - s) * t.factorial ≤ n ^ (m - s) * m ^ (3 * t)
  calc
    _ ≤ m ^ t * m ^ t * n ^ (m - s) * m ^ t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hA hB) hC) hD
    _ = _ := by rw [Nat.mul_comm 3 t, pow_mul]; ring

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
