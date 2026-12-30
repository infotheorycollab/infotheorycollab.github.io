import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MultipoleDyadicUpward
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MultipoleInteractionCircuits
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MultipoleDownwardCircuit

/-! Gate-level accumulation of all interactions and downward local translations. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

theorem reedSolomonDyadic_local_circuit {B D : ℕ} (p : ℕ) (hB : 0 < B)
    (S : Set ((Fin (dyadicLevelBoxes D * B) → ℂ) → ℂ)) (hZero : (fun _ => (0 : ℂ)) ∈ S)
    (hMoment : ∀ j ≤ D, ∀ a : Fin (dyadicLevelBoxes j), ∀ s : Fin p,
      reedSolomonDyadicMoment hB j a s.val ∈ S) :
    ∃ n ≤ 5 * (∑ j ∈ Finset.range (D + 1), dyadicLevelBoxes j) * p ^ 2,
      ∃ T, MultiplyAddSteps S n T ∧
        ∀ j ≤ D, ∀ a : Fin (dyadicLevelBoxes j), ∀ r : Fin p,
          (fun v => reedSolomonDyadicLocal p hB v j a r.val) ∈ T := by
  classical
  let I := Fin (dyadicLevelBoxes D * B)
  let L (j : ℕ) : Set ((I → ℂ) → ℂ) := Set.range
    (fun z : Fin (dyadicLevelBoxes j) × Fin p => fun v => reedSolomonDyadicLocal p hB v j z.1 z.2.val)
  let cost (j : ℕ) := 5 * dyadicLevelBoxes j * p ^ 2
  have hLayer (j : ℕ) (hj : j < D + 1) (U : Set ((I → ℂ) → ℂ)) (hS : S ⊆ U) :
      ∃ n ≤ cost j, ∃ V, MultiplyAddSteps U n V ∧ L j ⊆ V := by
    have hjD := Nat.le_of_lt_succ hj
    have hCount (i : Fin (dyadicLevelBoxes j)) : (dyadicLevelPartners j i).card ≤ 5 :=
      dyadicLevelInteraction_card_le j i
    obtain ⟨n, hBudget, V, hV, hOut⟩ := multipole_interaction_circuit (p := p) U
      (dyadicLevelPartners j) hCount (dyadicCircleBoxCenter j)
      (fun z => reedSolomonDyadicMoment hB j z.1 z.2.val) (hS hZero)
      (fun z => hS (hMoment j hjD z.1 z.2))
    refine ⟨n,by simpa only [cost, Fintype.card_fin] using hBudget,V,hV,?_⟩
    rintro f ⟨⟨i,r⟩,rfl⟩
    have he : (fun v : I → ℂ => reedSolomonDyadicLocal p hB v j i r.val) =
        (fun v => ∑ b ∈ dyadicLevelPartners j i, ∑ s : Fin p,
          multipoleTranslationCoefficient (dyadicCircleBoxCenter j i - dyadicCircleBoxCenter j b) r.val s.val *
            reedSolomonDyadicMoment hB j b s.val v) := by
      funext v
      simp only [reedSolomonDyadicLocal, reedSolomonDyadicMoment, dite_eq_left hjD, dyadicLevelLocal]
      apply Finset.sum_congr rfl
      intro b _
      exact (Fin.sum_univ_eq_sum_range _ p).symm
    change (fun v : I → ℂ => reedSolomonDyadicLocal p hB v j i r.val) ∈ V
    rw [he]
    exact hOut i r
  obtain ⟨n,hn,T,hT,hOut⟩ := MultiplyAddSteps.boundedLayers S L cost (D + 1)
    (fun j hj U hS _ => hLayer j hj U hS)
  refine ⟨n, hn.trans_eq ?_, T, hT, ?_⟩
  · simp only [cost, ← Finset.sum_mul, ← Finset.mul_sum]
  · intro j hj a r
    exact hOut j (Nat.lt_succ_of_le hj) ⟨(a,r),rfl⟩

/-- The downward signals represent evaluations of the exact translated
    local coefficient vector, with the interaction terms already present. -/
noncomputable def reedSolomonDyadicAccumulated {B D : ℕ} (p : ℕ) (hB : 0 < B)
    (j : ℕ) (i : Fin (dyadicLevelBoxes j)) (r : ℕ) (v : Fin (dyadicLevelBoxes D * B) → ℂ) : ℂ :=
  dyadicAccumulatedLocal p dyadicCircleBoxCenter (reedSolomonDyadicLocal p hB v) j i r

private theorem reedSolomonDyadicAccumulated_layer {B D : ℕ} (p : ℕ) (hB : 0 < B) (j : ℕ)
    (S : Set ((Fin (dyadicLevelBoxes D * B) → ℂ) → ℂ))
    (hParent : ∀ i : Fin (dyadicLevelBoxes j), ∀ r : Fin p,
      reedSolomonDyadicAccumulated p hB j i r.val ∈ S)
    (hDirect : ∀ i : Fin (dyadicLevelBoxes (j + 1)), ∀ r : Fin p,
      (fun v => reedSolomonDyadicLocal p hB v (j + 1) i r.val) ∈ S) :
    ∃ T, MultiplyAddSteps S (dyadicLevelBoxes j * (p * (p + 1))) T ∧
      ∀ i : Fin (dyadicLevelBoxes (j + 1)), ∀ r : Fin p,
        reedSolomonDyadicAccumulated p hB (j + 1) i r.val ∈ T := by
  classical
  let Parent (c : Fin (dyadicLevelBoxes (j + 1))) :=
    dyadicBoxParent (Fin.cast (dyadicLevelBoxes_succ j) c)
  let shift (z : Fin (dyadicLevelBoxes j) × Bool) :=
    dyadicCircleBoxCenter (j + 1) (dyadicBoxChild z.1 z.2) - dyadicCircleBoxCenter j z.1
  obtain ⟨T,hT,hOut⟩ := multipole_downward_circuit (p := p) S shift
    (fun z => reedSolomonDyadicAccumulated p hB j z.1 z.2.val)
    (fun z v => reedSolomonDyadicLocal p hB v (j + 1) (dyadicBoxChild z.1.1 z.1.2) z.2.val)
    (fun z => hParent z.1 z.2) (fun z => hDirect (dyadicBoxChild z.1.1 z.1.2) z.2)
  refine ⟨T,by simpa only [Fintype.card_fin] using hT,?_⟩
  intro c r
  let i := Parent c
  let b := decide (c.val % 2 = 1)
  have heChild : dyadicBoxChild i b = c := by
    apply Fin.ext
    change 2 * (c.val / 2) + b.toNat = c.val
    by_cases h : c.val % 2 = 1
    · have hb : b = true := by simp [b,h]
      rw [hb, Bool.toNat_true]
      omega
    · have hb : b = false := by simp [b,h]
      rw [hb, Bool.toNat_false]
      omega
  have he : reedSolomonDyadicAccumulated (D := D) p hB (j + 1) c r.val =
      (fun v : Fin (dyadicLevelBoxes D * B) → ℂ => (∑ s ∈ Finset.univ.filter (fun s : Fin p => r ≤ s),
          ((s.val.choose r.val : ℂ) * shift (i,b) ^ (s.val - r.val)) *
            reedSolomonDyadicAccumulated p hB j i s.val v) +
        reedSolomonDyadicLocal p hB v (j + 1) (dyadicBoxChild i b) r.val) := by
    funext v
    rw [reedSolomonDyadicAccumulated, dyadicAccumulatedLocal, heChild, Finset.sum_filter]
    let δ := dyadicCircleBoxCenter (j + 1) c - dyadicCircleBoxCenter j i
    have hShift : shift (i,b) = δ := by
      change dyadicCircleBoxCenter (j + 1) (dyadicBoxChild i b) - dyadicCircleBoxCenter j i = δ
      rw [heChild]
    rw [hShift]
    let parentCoeff (s : ℕ) := reedSolomonDyadicAccumulated p hB j i s v
    let term (s : ℕ) := if r.val ≤ s then ((s.choose r.val : ℂ) * δ ^ (s - r.val)) * parentCoeff s else 0
    change _ = (∑ s : Fin p, term s.val) + _
    rw [Fin.sum_univ_eq_sum_range term p]
    have hSum : (∑ s ∈ Finset.range p, if r.val ≤ s then
        parentCoeff s * (s.choose r.val : ℂ) * δ ^ (s - r.val) else 0) = ∑ s ∈ Finset.range p, term s := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : r.val ≤ s <;> simp only [term, hs, ite_true, ite_false]
      ring
    exact congrArg (fun x : ℂ => x + reedSolomonDyadicLocal p hB v (j + 1) c r.val) hSum
  rw [he]
  exact hOut i b r

/-- The downward pass uses a triangular coefficient update for each child
    and returns the final leaf coefficient vectors. -/
theorem reedSolomonDyadic_downward_circuit {B D : ℕ} (p : ℕ) (hB : 0 < B)
    (S : Set ((Fin (dyadicLevelBoxes D * B) → ℂ) → ℂ))
    (hDirect : ∀ j ≤ D, ∀ i : Fin (dyadicLevelBoxes j), ∀ r : Fin p,
      (fun v => reedSolomonDyadicLocal p hB v j i r.val) ∈ S) :
    ∃ n ≤ (∑ j ∈ Finset.range D, dyadicLevelBoxes j) * (p * (p + 1)),
      ∃ T, MultiplyAddSteps S n T ∧
        ∀ i : Fin (dyadicLevelBoxes D), ∀ r : Fin p, reedSolomonDyadicAccumulated p hB D i r.val ∈ T := by
  let I := Fin (dyadicLevelBoxes D * B)
  let L (j : ℕ) : Set ((I → ℂ) → ℂ) := Set.range
    (fun z : Fin (dyadicLevelBoxes (j + 1)) × Fin p =>
      reedSolomonDyadicAccumulated p hB (j + 1) z.1 z.2.val)
  let cost (j : ℕ) := dyadicLevelBoxes j * (p * (p + 1))
  have hLayer (j : ℕ) (hj : j < D) (U : Set ((I → ℂ) → ℂ)) (hS : S ⊆ U)
      (hPrev : ∀ l < j, L l ⊆ U) :
      ∃ n ≤ cost j, ∃ V, MultiplyAddSteps U n V ∧ L j ⊆ V := by
    have hP (i : Fin (dyadicLevelBoxes j)) (r : Fin p) : reedSolomonDyadicAccumulated p hB j i r.val ∈ U := by
      cases j with
      | zero => exact hS (hDirect 0 (Nat.zero_le D) i r)
      | succ l => exact hPrev l (Nat.lt_succ_self _) ⟨(i,r),rfl⟩
    obtain ⟨V,hV,hOut⟩ := reedSolomonDyadicAccumulated_layer p hB j U hP
      (fun i r => hS (hDirect (j + 1) hj i r))
    refine ⟨cost j, le_rfl, V, hV, ?_⟩
    rintro f ⟨⟨i,r⟩,rfl⟩
    exact hOut i r
  obtain ⟨n,hn,T,hT,hOut⟩ := MultiplyAddSteps.boundedLayers S L cost D hLayer
  refine ⟨n, hn.trans_eq (by simp only [cost, ← Finset.sum_mul]), T, hT, ?_⟩
  intro i r
  cases D with
  | zero => exact hT.available (hDirect 0 le_rfl i r)
  | succ d => exact hOut d (Nat.lt_succ_self _) ⟨(i,r),rfl⟩

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
