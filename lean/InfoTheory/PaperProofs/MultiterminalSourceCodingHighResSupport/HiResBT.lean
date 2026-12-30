import InfoTheory.PaperProofs.MultiterminalSourceCodingHighResSupport.FanoSlack

/-!
# Theorem 2 (`thm:hires-bt`): Exact High-Resolution First-Order Berger–Tung Sum Rate

Proves:
1. **Non-asymptotic upper bound**: Independent BSC quantizers give
   `R_sum^{BT}(D₁, D₂) ≤ 1 + h(p ★ D₁ ★ D₂) - h(D₁) - h(D₂) ≤ SLB(D₁, D₂) + c_BT(p)(D₁ + D₂)`.
2. **Matching asymptotic lower bound**: For every `ε > 0`, there exists `D₀(p, ε) > 0` such that
   for all `(D₁, D₂) ∈ [0, D₀]²`,
   `R_sum^{BT}(D₁, D₂) ≥ SLB(D₁, D₂) + (c_BT(p) - ε)(D₁ + D₂)`.
-/

open scoped BigOperators
open Real Set InfoTheory InfoTheory.Bridge InfoTheory.Known InfoTheory.Problems.MultiterminalSourceCoding

namespace InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes

/-! ### 1. General Corner-Point Lemma & Independent BSC Achievability (Part 1) -/

/-- Any long-Markov-chain BT test channel `Q` achieves the sum-rate corner point
    `r₁ = I(X₁; U₁ | U₂)`, `r₂ = I(X₂; U₂)` with `r₁ + r₂ = I(X₁, X₂; U₁, U₂)`. -/
theorem mem_bergerTungInnerBound_corner {X₁ X₂ Xh₁ Xh₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Xh₁] [Fintype Xh₂]
    (P : ProbDist (X₁ × X₂)) (d₁ : Distortion X₁ Xh₁) (d₂ : Distortion X₂ Xh₂)
    {kU₁ kU₂ : ℕ} (Q : ProbDist (X₁ × X₂ × Fin kU₁ × Fin kU₂))
    (g₁ : Fin kU₁ × Fin kU₂ → Xh₁) (g₂ : Fin kU₁ × Fin kU₂ → Xh₂)
    (hmarg : Q.map (fun t => (t.1, t.2.1)) = P)
    (hmk1 : condMutualInfo (Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) = 0)
    (hmk2 : condMutualInfo (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) = 0)
    {D₁ D₂ : ℝ}
    (hd₁ : (∑ t, Q.pmf t * d₁.dist t.1 (g₁ (t.2.2.1, t.2.2.2))) ≤ D₁)
    (hd₂ : (∑ t, Q.pmf t * d₂.dist t.2.1 (g₂ (t.2.2.1, t.2.2.2))) ≤ D₂) :
    (condMutualInfo (Q.map (fun t => (t.1, t.2.2.1, t.2.2.2))),
     mutualInfo (Q.map (fun t => (t.2.1, t.2.2.2)))) ∈
      bergerTungInnerBound P d₁ d₂ D₁ D₂ ∧
    condMutualInfo (Q.map (fun t => (t.1, t.2.2.1, t.2.2.2))) +
      mutualInfo (Q.map (fun t => (t.2.1, t.2.2.2))) =
      mutualInfo (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) := by
  -- First prove the chain rule identity `I(X₁; U₁ | U₂) + I(X₂; U₂) = I(X₁, X₂; U₁, U₂)`:
  -- From `hmk1` (`U₁ - X₁ - (X₂, U₂)`), `I(X₁; U₁ | U₂) = I(X₁, X₂; U₁ | U₂) = H(U₁ | U₂) - H(U₁ | X₁) = I(X₁; U₁) - I(U₁; U₂)`.
  -- And `I(X₁, X₂; U₁, U₂) = I(X₁; U₁) + I(X₂; U₂) - I(U₁; U₂)`!
  have hsum_eq : condMutualInfo (Q.map (fun t => (t.1, t.2.2.1, t.2.2.2))) +
      mutualInfo (Q.map (fun t => (t.2.1, t.2.2.2))) =
      mutualInfo (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) := by
    -- We have `I(U₁; U₂ | X₁) = 0` from `hmk1` (marginalizing `X₂`)
    have hmk1_u2 : condMutualInfo (Q.map (fun t => (t.2.2.1, t.2.2.2, t.1))) = 0 := by
      have hge := condMutualInfo_nonneg (Q.map (fun t => (t.2.2.1, t.2.2.2, t.1)))
      let T := Q.map (fun t => (t.2.2.1, t.2.1, (t.2.2.2, t.1)))
      have hTnn := condMutualInfo_nonneg T
      have hdiff : condMutualInfo (Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) -
          condMutualInfo (Q.map (fun t => (t.2.2.1, t.2.2.2, t.1))) = condMutualInfo T := by
        unfold condMutualInfo T; dsimp only
        simp only [map_comp_eq]
        let e1 : (Fin kU₁ × Fin kU₂ × X₁) ≃ (Fin kU₁ × (Fin kU₂ × X₁)) :=
          ⟨fun t => (t.1, (t.2.1, t.2.2)), fun t => (t.1, t.2.1, t.2.2),
           fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
        let e2 : ((X₂ × Fin kU₂) × X₁) ≃ (X₂ × (Fin kU₂ × X₁)) :=
          ⟨fun t => (t.1.1, (t.1.2, t.2)), fun t => ((t.1, t.2.1), t.2.2),
           fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, ⟨_, _⟩⟩ => rfl⟩
        let e3 : (Fin kU₁ × (X₂ × Fin kU₂) × X₁) ≃ (Fin kU₁ × X₂ × (Fin kU₂ × X₁)) :=
          ⟨fun t => (t.1, t.2.1.1, (t.2.1.2, t.2.2)), fun t => (t.1, (t.2.1, t.2.2.1), t.2.2.2),
           fun ⟨_, ⟨_, _⟩, _⟩ => rfl, fun ⟨_, _, ⟨_, _⟩⟩ => rfl⟩
        have h1e : shannonEntropy (Q.map (fun t => (t.2.2.1, (t.2.2.2, t.1)))) =
            shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.2.2, t.1))) := by
          have : Q.map (fun t => (t.2.2.1, (t.2.2.2, t.1))) =
              (Q.map (fun t => (t.2.2.1, t.2.2.2, t.1))).map e1 := by rw [map_comp_eq]; rfl
          rw [this, shannonEntropy_map_equiv e1]
        have h2e : shannonEntropy (Q.map (fun t => (t.2.1, (t.2.2.2, t.1)))) =
            shannonEntropy (Q.map (fun t => ((t.2.1, t.2.2.2), t.1))) := by
          have : Q.map (fun t => (t.2.1, (t.2.2.2, t.1))) =
              (Q.map (fun t => ((t.2.1, t.2.2.2), t.1))).map e2 := by rw [map_comp_eq]; rfl
          rw [this, shannonEntropy_map_equiv e2]
        have h3e : shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.1, (t.2.2.2, t.1)))) =
            shannonEntropy (Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) := by
          have : Q.map (fun t => (t.2.2.1, t.2.1, (t.2.2.2, t.1))) =
              (Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))).map e3 := by rw [map_comp_eq]; rfl
          rw [this, shannonEntropy_map_equiv e3]
        change shannonEntropy (Q.map (fun t => (t.2.2.1, t.1))) +
            shannonEntropy (Q.map (fun t => ((t.2.1, t.2.2.2), t.1))) -
            shannonEntropy (Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) -
            shannonEntropy (Q.map (fun t => t.1)) -
          (shannonEntropy (Q.map (fun t => (t.2.2.1, t.1))) +
            shannonEntropy (Q.map (fun t => (t.2.2.2, t.1))) -
            shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.2.2, t.1))) -
            shannonEntropy (Q.map (fun t => t.1))) =
          shannonEntropy (Q.map (fun t => (t.2.2.1, (t.2.2.2, t.1)))) +
            shannonEntropy (Q.map (fun t => (t.2.1, (t.2.2.2, t.1)))) -
            shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.1, (t.2.2.2, t.1)))) -
            shannonEntropy (Q.map (fun t => (t.2.2.2, t.1)))
        rw [h1e, h2e, h3e]; ring
      linarith
    -- And `I(U₂; X₁ | X₂) = 0` from `hmk2`
    have hmk2_x1 : condMutualInfo (Q.map (fun t => (t.2.2.2, t.1, t.2.1))) = 0 := by
      have hge := condMutualInfo_nonneg (Q.map (fun t => (t.2.2.2, t.1, t.2.1)))
      let T := Q.map (fun t => (t.2.2.2, t.2.2.1, (t.1, t.2.1)))
      have hTnn := condMutualInfo_nonneg T
      have hdiff : condMutualInfo (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) -
          condMutualInfo (Q.map (fun t => (t.2.2.2, t.1, t.2.1))) = condMutualInfo T := by
        unfold condMutualInfo T; dsimp only; simp only [map_comp_eq]
        let e1 : (Fin kU₂ × X₁ × X₂) ≃ (Fin kU₂ × (X₁ × X₂)) :=
          ⟨fun t => (t.1, (t.2.1, t.2.2)), fun t => (t.1, t.2.1, t.2.2),
           fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
        let e2 : ((X₁ × Fin kU₁) × X₂) ≃ (Fin kU₁ × (X₁ × X₂)) :=
          ⟨fun t => (t.1.2, (t.1.1, t.2)), fun t => ((t.2.1, t.1), t.2.2),
           fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, ⟨_, _⟩⟩ => rfl⟩
        let e3 : (Fin kU₂ × (X₁ × Fin kU₁) × X₂) ≃ (Fin kU₂ × Fin kU₁ × (X₁ × X₂)) :=
          ⟨fun t => (t.1, t.2.1.2, (t.2.1.1, t.2.2)), fun t => (t.1, (t.2.2.1, t.2.1), t.2.2.2),
           fun ⟨_, ⟨_, _⟩, _⟩ => rfl, fun ⟨_, _, ⟨_, _⟩⟩ => rfl⟩
        have h1e : shannonEntropy (Q.map (fun t => (t.2.2.2, (t.1, t.2.1)))) =
            shannonEntropy (Q.map (fun t => (t.2.2.2, t.1, t.2.1))) := by
          have : Q.map (fun t => (t.2.2.2, (t.1, t.2.1))) =
              (Q.map (fun t => (t.2.2.2, t.1, t.2.1))).map e1 := by rw [map_comp_eq]; rfl
          rw [this, shannonEntropy_map_equiv e1]
        have h2e : shannonEntropy (Q.map (fun t => (t.2.2.1, (t.1, t.2.1)))) =
            shannonEntropy (Q.map (fun t => ((t.1, t.2.2.1), t.2.1))) := by
          have : Q.map (fun t => (t.2.2.1, (t.1, t.2.1))) =
              (Q.map (fun t => ((t.1, t.2.2.1), t.2.1))).map e2 := by rw [map_comp_eq]; rfl
          rw [this, shannonEntropy_map_equiv e2]
        have h3e : shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.2.1, (t.1, t.2.1)))) =
            shannonEntropy (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) := by
          have : Q.map (fun t => (t.2.2.2, t.2.2.1, (t.1, t.2.1))) =
              (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))).map e3 := by rw [map_comp_eq]; rfl
          rw [this, shannonEntropy_map_equiv e3]
        change shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.1))) +
            shannonEntropy (Q.map (fun t => ((t.1, t.2.2.1), t.2.1))) -
            shannonEntropy (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) -
            shannonEntropy (Q.map (fun t => t.2.1)) -
          (shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.1))) +
            shannonEntropy (Q.map (fun t => (t.1, t.2.1))) -
            shannonEntropy (Q.map (fun t => (t.2.2.2, t.1, t.2.1))) -
            shannonEntropy (Q.map (fun t => t.2.1))) =
          shannonEntropy (Q.map (fun t => (t.2.2.2, (t.1, t.2.1)))) +
            shannonEntropy (Q.map (fun t => (t.2.2.1, (t.1, t.2.1)))) -
            shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.2.1, (t.1, t.2.1)))) -
            shannonEntropy (Q.map (fun t => (t.1, t.2.1)))
        rw [h1e, h2e, h3e]; ring
      linarith
    -- Combine `hmk1`, `hmk1_u2`, `hmk2_x1`!
    unfold condMutualInfo at hmk1 hmk1_u2 hmk2_x1 ⊢
    unfold mutualInfo
    dsimp only at hmk1 hmk1_u2 hmk2_x1 ⊢
    simp only [← map_fst_eq_fst, ← map_snd_eq_snd, map_comp_eq] at hmk1 hmk1_u2 hmk2_x1 ⊢
    -- Align equivalent tuple entropies
    have eqA : shannonEntropy (Q.map (fun t => (t.1, t.2.2.2))) =
        shannonEntropy (Q.map (fun t => (t.2.2.2, t.1))) := by
      have : Q.map (fun t => (t.1, t.2.2.2)) = (Q.map (fun t => (t.2.2.2, t.1))).map (Equiv.prodComm _ _) := by
        rw [map_comp_eq]; rfl
      rw [this, shannonEntropy_map_equiv (Equiv.prodComm _ _)]
    have eqB : shannonEntropy (Q.map (fun t => (t.1, t.2.2.1, t.2.2.2))) =
        shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.2.2, t.1))) := by
      let e : (Fin kU₁ × Fin kU₂ × X₁) ≃ (X₁ × Fin kU₁ × Fin kU₂) :=
        ⟨fun t => (t.2.2, t.1, t.2.1), fun t => (t.2.1, t.2.2, t.1),
         fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
      have : Q.map (fun t => (t.1, t.2.2.1, t.2.2.2)) =
          (Q.map (fun t => (t.2.2.1, t.2.2.2, t.1))).map e := by rw [map_comp_eq]; rfl
      rw [this, shannonEntropy_map_equiv e]
    have eqC : shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.1))) =
        shannonEntropy (Q.map (fun t => (t.2.1, t.2.2.2))) := by
      have : Q.map (fun t => (t.2.2.2, t.2.1)) = (Q.map (fun t => (t.2.1, t.2.2.2))).map (Equiv.prodComm _ _) := by
        rw [map_comp_eq]; rfl
      rw [this, shannonEntropy_map_equiv (Equiv.prodComm _ _)]
    have eqD : shannonEntropy (Q.map (fun t => ((t.2.1, t.2.2.2), t.1))) =
        shannonEntropy (Q.map (fun t => (t.2.2.2, t.1, t.2.1))) := by
      let e : (Fin kU₂ × X₁ × X₂) ≃ ((X₂ × Fin kU₂) × X₁) :=
        ⟨fun t => ((t.2.2, t.1), t.2.1), fun t => (t.1.2, t.2, t.1.1),
         fun ⟨_, _, _⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
      have : Q.map (fun t => ((t.2.1, t.2.2.2), t.1)) =
          (Q.map (fun t => (t.2.2.2, t.1, t.2.1))).map e := by rw [map_comp_eq]; rfl
      rw [this, shannonEntropy_map_equiv e]
    have eqE : shannonEntropy (Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) =
        shannonEntropy (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) := by
      let e : ((X₁ × X₂) × (Fin kU₁ × Fin kU₂)) ≃ (Fin kU₁ × (X₂ × Fin kU₂) × X₁) :=
        ⟨fun t => (t.2.1, (t.1.2, t.2.2), t.1.1), fun t => ((t.2.2, t.2.1.1), (t.1, t.2.1.2)),
         fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl, fun ⟨_, ⟨_, _⟩, _⟩ => rfl⟩
      have : Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1)) =
          (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))).map e := by rw [map_comp_eq]; rfl
      rw [this, shannonEntropy_map_equiv e]
    change shannonEntropy (Q.map (fun t => (t.2.2.1, t.1))) +
        shannonEntropy (Q.map (fun t => ((t.2.1, t.2.2.2), t.1))) -
        shannonEntropy (Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) -
        shannonEntropy (Q.map (fun t => t.1)) = 0 at hmk1
    change shannonEntropy (Q.map (fun t => (t.2.2.1, t.1))) +
        shannonEntropy (Q.map (fun t => (t.2.2.2, t.1))) -
        shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.2.2, t.1))) -
        shannonEntropy (Q.map (fun t => t.1)) = 0 at hmk1_u2
    change shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.1))) +
        shannonEntropy (Q.map (fun t => (t.1, t.2.1))) -
        shannonEntropy (Q.map (fun t => (t.2.2.2, t.1, t.2.1))) -
        shannonEntropy (Q.map (fun t => t.2.1)) = 0 at hmk2_x1
    change (shannonEntropy (Q.map (fun t => (t.1, t.2.2.2))) +
        shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.2.2))) -
        shannonEntropy (Q.map (fun t => (t.1, t.2.2.1, t.2.2.2))) -
        shannonEntropy (Q.map (fun t => t.2.2.2))) +
      (shannonEntropy (Q.map (fun t => t.2.1)) +
        shannonEntropy (Q.map (fun t => t.2.2.2)) -
        shannonEntropy (Q.map (fun t => (t.2.1, t.2.2.2)))) =
      shannonEntropy (Q.map (fun t => (t.1, t.2.1))) +
        shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.2.2))) -
        shannonEntropy (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2))))
    rw [eqD, eqE] at hmk1
    rw [eqC] at hmk2_x1
    rw [eqA, eqB]
    linarith
  -- Also `I(X₂; U₂ | U₁) ≤ I(X₂; U₂)` since `U₂ - X₂ - U₁` (i.e. `I(U₂; U₁ | X₂) = 0`):
  -- `I(X₂; U₂) - I(X₂; U₂ | U₁) = I(U₁; U₂) - I(U₁; U₂ | X₂) = I(U₁; U₂) ≥ 0`!
  have hr2_ge : condMutualInfo (Q.map (fun t => (t.2.1, t.2.2.2, t.2.2.1))) ≤
      mutualInfo (Q.map (fun t => (t.2.1, t.2.2.2))) := by
    have hmk2_u1 : condMutualInfo (Q.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))) = 0 := by
      have hge := condMutualInfo_nonneg (Q.map (fun t => (t.2.2.2, t.2.2.1, t.2.1)))
      let T := Q.map (fun t => (t.2.2.2, t.1, (t.2.2.1, t.2.1)))
      have hTnn := condMutualInfo_nonneg T
      have hdiff : condMutualInfo (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) -
          condMutualInfo (Q.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))) = condMutualInfo T := by
        unfold condMutualInfo T; dsimp only; simp only [map_comp_eq]
        let e1 : (Fin kU₂ × Fin kU₁ × X₂) ≃ (Fin kU₂ × (Fin kU₁ × X₂)) :=
          ⟨fun t => (t.1, (t.2.1, t.2.2)), fun t => (t.1, t.2.1, t.2.2),
           fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
        let e2 : ((X₁ × Fin kU₁) × X₂) ≃ (X₁ × (Fin kU₁ × X₂)) :=
          ⟨fun t => (t.1.1, (t.1.2, t.2)), fun t => ((t.1, t.2.1), t.2.2),
           fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, ⟨_, _⟩⟩ => rfl⟩
        let e3 : (Fin kU₂ × (X₁ × Fin kU₁) × X₂) ≃ (Fin kU₂ × X₁ × (Fin kU₁ × X₂)) :=
          ⟨fun t => (t.1, t.2.1.1, (t.2.1.2, t.2.2)), fun t => (t.1, (t.2.1, t.2.2.1), t.2.2.2),
           fun ⟨_, ⟨_, _⟩, _⟩ => rfl, fun ⟨_, _, ⟨_, _⟩⟩ => rfl⟩
        have h1e : shannonEntropy (Q.map (fun t => (t.2.2.2, (t.2.2.1, t.2.1)))) =
            shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))) := by
          have : Q.map (fun t => (t.2.2.2, (t.2.2.1, t.2.1))) =
              (Q.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))).map e1 := by rw [map_comp_eq]; rfl
          rw [this, shannonEntropy_map_equiv e1]
        have h2e : shannonEntropy (Q.map (fun t => (t.1, (t.2.2.1, t.2.1)))) =
            shannonEntropy (Q.map (fun t => ((t.1, t.2.2.1), t.2.1))) := by
          have : Q.map (fun t => (t.1, (t.2.2.1, t.2.1))) =
              (Q.map (fun t => ((t.1, t.2.2.1), t.2.1))).map e2 := by rw [map_comp_eq]; rfl
          rw [this, shannonEntropy_map_equiv e2]
        have h3e : shannonEntropy (Q.map (fun t => (t.2.2.2, t.1, (t.2.2.1, t.2.1)))) =
            shannonEntropy (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) := by
          have : Q.map (fun t => (t.2.2.2, t.1, (t.2.2.1, t.2.1))) =
              (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))).map e3 := by rw [map_comp_eq]; rfl
          rw [this, shannonEntropy_map_equiv e3]
        change shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.1))) +
            shannonEntropy (Q.map (fun t => ((t.1, t.2.2.1), t.2.1))) -
            shannonEntropy (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) -
            shannonEntropy (Q.map (fun t => t.2.1)) -
          (shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.1))) +
            shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.1))) -
            shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))) -
            shannonEntropy (Q.map (fun t => t.2.1))) =
          shannonEntropy (Q.map (fun t => (t.2.2.2, (t.2.2.1, t.2.1)))) +
            shannonEntropy (Q.map (fun t => (t.1, (t.2.2.1, t.2.1)))) -
            shannonEntropy (Q.map (fun t => (t.2.2.2, t.1, (t.2.2.1, t.2.1)))) -
            shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.1)))
        rw [h1e, h2e, h3e]; ring
      linarith
    have hmi_u : 0 ≤ mutualInfo (Q.map (fun t => (t.2.2.1, t.2.2.2))) := mutualInfo_nonneg _
    unfold condMutualInfo at hmk2_u1 ⊢
    unfold mutualInfo at hmi_u ⊢
    dsimp only at hmk2_u1 hmi_u ⊢
    simp only [← map_fst_eq_fst, ← map_snd_eq_snd, map_comp_eq] at hmk2_u1 hmi_u ⊢
    have eq1 : shannonEntropy (Q.map (fun t => (t.2.1, t.2.2.1))) =
        shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.1))) := by
      have : Q.map (fun t => (t.2.1, t.2.2.1)) = (Q.map (fun t => (t.2.2.1, t.2.1))).map (Equiv.prodComm _ _) := by
        rw [map_comp_eq]; rfl
      rw [this, shannonEntropy_map_equiv (Equiv.prodComm _ _)]
    have eq2 : shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.2.1))) =
        shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.2.2))) := by
      have : Q.map (fun t => (t.2.2.2, t.2.2.1)) = (Q.map (fun t => (t.2.2.1, t.2.2.2))).map (Equiv.prodComm _ _) := by
        rw [map_comp_eq]; rfl
      rw [this, shannonEntropy_map_equiv (Equiv.prodComm _ _)]
    have eq3 : shannonEntropy (Q.map (fun t => (t.2.1, t.2.2.2, t.2.2.1))) =
        shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))) := by
      let e : (Fin kU₂ × Fin kU₁ × X₂) ≃ (X₂ × Fin kU₂ × Fin kU₁) :=
        ⟨fun t => (t.2.2, t.1, t.2.1), fun t => (t.2.1, t.2.2, t.1),
         fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
      have : Q.map (fun t => (t.2.1, t.2.2.2, t.2.2.1)) =
          (Q.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))).map e := by rw [map_comp_eq]; rfl
      rw [this, shannonEntropy_map_equiv e]
    have eq4 : shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.1))) =
        shannonEntropy (Q.map (fun t => (t.2.1, t.2.2.2))) := by
      have : Q.map (fun t => (t.2.2.2, t.2.1)) = (Q.map (fun t => (t.2.1, t.2.2.2))).map (Equiv.prodComm _ _) := by
        rw [map_comp_eq]; rfl
      rw [this, shannonEntropy_map_equiv (Equiv.prodComm _ _)]
    change shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.1))) +
        shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.1))) -
        shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.2.1, t.2.1))) -
        shannonEntropy (Q.map (fun t => t.2.1)) = 0 at hmk2_u1
    change 0 ≤ shannonEntropy (Q.map (fun t => t.2.2.1)) +
        shannonEntropy (Q.map (fun t => t.2.2.2)) -
        shannonEntropy (Q.map (fun t => (t.2.2.1, t.2.2.2))) at hmi_u
    change shannonEntropy (Q.map (fun t => (t.2.1, t.2.2.1))) +
        shannonEntropy (Q.map (fun t => (t.2.2.2, t.2.2.1))) -
        shannonEntropy (Q.map (fun t => (t.2.1, t.2.2.2, t.2.2.1))) -
        shannonEntropy (Q.map (fun t => t.2.2.1)) ≤
      shannonEntropy (Q.map (fun t => t.2.1)) +
        shannonEntropy (Q.map (fun t => t.2.2.2)) -
        shannonEntropy (Q.map (fun t => (t.2.1, t.2.2.2)))
    rw [eq4] at hmk2_u1
    rw [eq1, eq2, eq3]
    linarith
  exact ⟨⟨condMutualInfo_nonneg _, mutualInfo_nonneg _, kU₁, kU₂, Q, g₁, g₂,
    hmarg, hmk1, hmk2, hd₁, hd₂, le_rfl, hr2_ge, hsum_eq.ge⟩, hsum_eq⟩

/-- Independent BSC quantizers achieve sum rate `1 + h(p ★ D₁ ★ D₂) - h(D₁) - h(D₂)`
    inside `bergerTungInnerBound` (hence `InBergerTungClosure`). -/
theorem bsc_quantizers_in_bt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {D₁ D₂ : ℝ} (hD₁0 : 0 ≤ D₁) (hD₁1 : D₁ ≤ 1 / 2) (hD₂0 : 0 ≤ D₂) (hD₂1 : D₂ ≤ 1 / 2) :
    ∃ R₁ R₂ : ℝ,
      (R₁, R₂) ∈ bergerTungInnerBound (dsbsDist p hp0 hp1) binHamming binHamming D₁ D₂ ∧
      R₁ + R₂ = 1 + binaryEntropy (binaryConv (binaryConv p D₁) D₂) -
        binaryEntropy D₁ - binaryEntropy D₂ := by
  let P₁ : ProbDist (Fin 2) := ProbDist.uniform
  let a : Fin 2 → ℝ := fun i => if i = 0 then 1 - 2 * D₁ else -(1 - 2 * D₁)
  let b : Fin 2 → ℝ := fun j => if j = 0 then 1 - 2 * D₂ else -(1 - 2 * D₂)
  have ha : ∀ i, -1 ≤ a i ∧ a i ≤ 1 := fun i => by
    fin_cases i <;> simp [a] <;> constructor <;> linarith
  have hb : ∀ j, -1 ≤ b j ∧ b j ≤ 1 := fun j => by
    fin_cases j <;> simp [b] <;> constructor <;> linarith
  have ha0 : ∑ i : Fin 2, P₁.pmf i * a i = 0 := by
    simp [P₁, ProbDist.uniform, Fin.sum_univ_two, a]; ring
  have hb0 : ∑ j : Fin 2, P₁.pmf j * b j = 0 := by
    simp [P₁, ProbDist.uniform, Fin.sum_univ_two, b]; ring
  let Q := btFromPosteriorMeans hp0 hp1 P₁ P₁ a b ha hb ha0 hb0
  obtain ⟨hmarg, hmk1, hmk2, hU₁, hU₂, haQ, hbQ⟩ :=
    posterior_mean_converse hp0 hp1 P₁ P₁ a b ha hb ha0 hb0
  let g₁ : Fin 2 × Fin 2 → Bool := fun u => decide (u.1 = 1)
  let g₂ : Fin 2 × Fin 2 → Bool := fun u => decide (u.2 = 1)
  have hP1_pos : ∀ i : Fin 2, 0 < P₁.pmf i := fun _ => by simp [P₁, ProbDist.uniform]
  have hd₁ : (∑ t, Q.pmf t * binHamming.dist t.1 (g₁ (t.2.2.1, t.2.2.2))) ≤ D₁ := by
    have hsum1 : ∑ t : Bool × Bool × Fin 2 × Fin 2, Q.pmf t * binHamming.dist t.1 (g₁ (t.2.2.1, t.2.2.2)) =
        ∑ xu : Bool × Fin 2, (Q.map (fun t => (t.1, t.2.2.1))).pmf xu * binHamming.dist xu.1 (decide (xu.2 = 1)) := by
      rw [← sum_pmf_mul_comp Q (fun t => (t.1, t.2.2.1)) (fun xu => binHamming.dist xu.1 (decide (xu.2 = 1)))]
    rw [hsum1, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Fin.sum_univ_two, binHamming, decide_eq_true_eq,
      Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
      mul_zero, mul_one, zero_add, add_zero]
    rw [pmf_X1_U1_eq Q true 0, pmf_X1_U1_eq Q false 1, hU₁, haQ 0 (hP1_pos 0), haQ 1 (hP1_pos 1)]
    norm_num [P₁, ProbDist.uniform, Fintype.card_fin, a, boolSign]; linarith
  have hd₂ : (∑ t, Q.pmf t * binHamming.dist t.2.1 (g₂ (t.2.2.1, t.2.2.2))) ≤ D₂ := by
    have hsum2 : ∑ t : Bool × Bool × Fin 2 × Fin 2, Q.pmf t * binHamming.dist t.2.1 (g₂ (t.2.2.1, t.2.2.2)) =
        ∑ xu : Bool × Fin 2, (Q.map (fun t => (t.2.1, t.2.2.2))).pmf xu * binHamming.dist xu.1 (decide (xu.2 = 1)) := by
      rw [← sum_pmf_mul_comp Q (fun t => (t.2.1, t.2.2.2)) (fun xu => binHamming.dist xu.1 (decide (xu.2 = 1)))]
    rw [hsum2, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Fin.sum_univ_two, binHamming, decide_eq_true_eq,
      Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
      mul_zero, mul_one, zero_add, add_zero]
    rw [pmf_X2_U2_eq Q true 0, pmf_X2_U2_eq Q false 1, hU₂, hbQ 0 (hP1_pos 0), hbQ 1 (hP1_pos 1)]
    norm_num [P₁, ProbDist.uniform, Fintype.card_fin, b, boolSign]; linarith
  obtain ⟨hmem, hsum⟩ := mem_bergerTungInnerBound_corner _ binHamming binHamming Q g₁ g₂
    hmarg hmk1 hmk2 hd₁ hd₂
  refine ⟨_, _, hmem, ?_⟩
  rw [hsum, bt_mutualInfo_X1X2_U1U2 hp0 hp1 Q hmarg hmk1 hmk2, hU₁, hU₂]
  have hphi_sym : ∀ x : ℝ, phiBits (-x) = phiBits x := fun x => by
    unfold phiBits; rw [show (1 + -x) / 2 = 1 - (1 + x) / 2 by ring, ← binaryEntropy_symm]
  have hpsi_pair : ∀ x : ℝ, -1 ≤ x → x ≤ 1 →
      (psiBits x + psiBits (-x)) / 2 = 1 - binaryEntropy ((1 - x) / 2) := by
    intro x hx1 hx2
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have h1 : ∀ y : ℝ, 0 ≤ y → (if y ≤ 0 then (0 : ℝ) else y * log2 y) / 2 =
        y / 2 - negPLogP (y / 2) := by
      intro y hy
      rcases hy.eq_or_lt with rfl | hypos
      · simp [negPLogP]
      have hy2 : 0 < y / 2 := by linarith
      simp only [not_le.mpr hypos, not_le.mpr hy2, ↓reduceIte, negPLogP, log2]
      rw [Real.log_div hypos.ne' two_ne_zero]
      field_simp [hlog2]; ring
    unfold psiBits binaryEntropy
    rw [show 1 - (1 - x) / 2 = (1 + x) / 2 by ring, show 1 + -x = 1 - x by ring, add_div]
    rw [h1 (1 + x) (by linarith), h1 (1 - x) (by linarith)]
    ring
  simp only [Fin.sum_univ_two]
  rw [haQ 0 (hP1_pos 0), haQ 1 (hP1_pos 1), hbQ 0 (hP1_pos 0), hbQ 1 (hP1_pos 1)]
  norm_num [P₁, ProbDist.uniform, Fintype.card_fin, a, b]
  rw [show 2 * D₁ - 1 = -(1 - 2 * D₁) by ring, show 2 * D₂ - 1 = -(1 - 2 * D₂) by ring,
      hphi_sym, hphi_sym]
  set w := rho p * (1 - 2 * D₁) * (1 - 2 * D₂)
  have hw1 : -1 ≤ w := by
    have hρ1 : -1 ≤ rho p := by unfold rho; linarith
    have hρ2 : rho p ≤ 1 := by unfold rho; linarith
    have hd1 : 0 ≤ 1 - 2 * D₁ := by linarith
    have hd2 : 0 ≤ 1 - 2 * D₂ := by linarith
    nlinarith [mul_nonneg hd1 hd2, show (1 - 2 * D₁) * (1 - 2 * D₂) ≤ 1 by nlinarith]
  have hw2 : w ≤ 1 := by
    have hρ2 : rho p ≤ 1 := by unfold rho; linarith
    have hd1 : 0 ≤ 1 - 2 * D₁ := by linarith
    have hd2 : 0 ≤ 1 - 2 * D₂ := by linarith
    nlinarith [mul_nonneg hd1 hd2, show (1 - 2 * D₁) * (1 - 2 * D₂) ≤ 1 by nlinarith]
  have hconv_w : (1 - w) / 2 = binaryConv (binaryConv p D₁) D₂ := by
    dsimp only [w]; unfold rho binaryConv; ring
  have h1a : (1 + (1 - 2 * D₁)) / 2 = 1 - D₁ := by ring
  have h1b : (1 + (1 - 2 * D₂)) / 2 = 1 - D₂ := by ring
  have hsum_psi : (1 / 4 * psiBits (rho p * (1 - 2 * D₁) * (1 - 2 * D₂)) +
      1 / 4 * psiBits (rho p * (1 - 2 * D₁) * -(1 - 2 * D₂))) +
    (1 / 4 * psiBits (rho p * -(1 - 2 * D₁) * (1 - 2 * D₂)) +
      1 / 4 * psiBits (rho p * -(1 - 2 * D₁) * -(1 - 2 * D₂))) =
      (psiBits w + psiBits (-w)) / 2 := by
    have e1 : rho p * (1 - 2 * D₁) * -(1 - 2 * D₂) = -w := by dsimp only [w]; ring
    have e2 : rho p * -(1 - 2 * D₁) * (1 - 2 * D₂) = -w := by dsimp only [w]; ring
    have e3 : rho p * -(1 - 2 * D₁) * -(1 - 2 * D₂) = w := by dsimp only [w]; ring
    rw [e1, e2, e3]; ring
  rw [hsum_psi, hpsi_pair w hw1 hw2, hconv_w]
  unfold phiBits
  rw [h1a, h1b, ← binaryEntropy_symm D₁, ← binaryEntropy_symm D₂]
  ring

/-- **Theorem 2(1)** (Non-asymptotic high-resolution upper bound):
    For `p ∈ (0, 1/2)` and `(D₁, D₂) ∈ [0, 1/2]²`,
    `R_sum^{BT}(D₁, D₂) ≤ 1 + h(p ★ D₁ ★ D₂) - h(D₁) - h(D₂) ≤ SLB(D₁, D₂) + c_BT(p)(D₁ + D₂)`. -/
theorem hires_bt_upper {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    {D₁ D₂ : ℝ} (hD₁0 : 0 ≤ D₁) (hD₁1 : D₁ ≤ 1 / 2) (hD₂0 : 0 ≤ D₂) (hD₂1 : D₂ ≤ 1 / 2) :
    minSumRateBT p hp0.le (by linarith) D₁ D₂ ≤
      1 + binaryEntropy (binaryConv (binaryConv p D₁) D₂) - binaryEntropy D₁ - binaryEntropy D₂ ∧
    1 + binaryEntropy (binaryConv (binaryConv p D₁) D₂) - binaryEntropy D₁ - binaryEntropy D₂ ≤
      slb p D₁ D₂ + cBT p * (D₁ + D₂) := by
  constructor
  · obtain ⟨R₁, R₂, hmem, hsum⟩ := bsc_quantizers_in_bt hp0.le (by linarith) hD₁0 hD₁1 hD₂0 hD₂1
    unfold minSumRateBT
    have hbdd : BddBelow { s : ℝ | ∃ R₁ R₂ : ℝ,
        InBergerTungClosure (dsbsDist p hp0.le (by linarith)) binHamming binHamming R₁ R₂ D₁ D₂ ∧
        s = R₁ + R₂ } := by
      refine ⟨0, ?_⟩
      rintro s ⟨r1, r2, hclos, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨m, w, a1, a2, _, _, hw0, _, hin, hr1, hr2, -, -⟩ := hclos (ε / 2) (half_pos hε)
      have hnn1 : 0 ≤ ∑ i : Fin m, w i * a1 i := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hin i).1
      have hnn2 : 0 ≤ ∑ i : Fin m, w i * a2 i := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hin i).2.1
      linarith
    have hclos : InBergerTungClosure (dsbsDist p hp0.le (by linarith)) binHamming binHamming R₁ R₂ D₁ D₂ := by
      intro ε hε
      exact ⟨1, fun _ => 1, fun _ => R₁, fun _ => R₂, fun _ => D₁, fun _ => D₂,
        fun _ => zero_le_one, by simp, fun _ => hmem,
        by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩
    rw [← hsum]
    exact csInf_le hbdd ⟨R₁, R₂, hclos, rfl⟩
  · -- Tangent bound `h(p ★ (D₁ ★ D₂)) ≤ h(p) + c_BT(p) (D₁ + D₂)`
    set q := binaryConv D₁ D₂
    have hq0 : 0 ≤ q := (binaryConv_mem_Icc_half hD₁0 hD₁1 hD₂0 hD₂1).1
    have hq1 : q ≤ 1 / 2 := (binaryConv_mem_Icc_half hD₁0 hD₁1 hD₂0 hD₂1).2
    have hqle : q ≤ D₁ + D₂ := by unfold q binaryConv; nlinarith
    have hpq0 : 0 ≤ binaryConv p q := (binaryConv_mem_Icc_half hp0.le hp1.le hq0 hq1).1
    have hpq1 : binaryConv p q ≤ 1 := le_trans (binaryConv_mem_Icc_half hp0.le hp1.le hq0 hq1).2 (by norm_num)
    have htan := binaryEntropy_le_tangent_bits hp0 (by linarith) hpq0 hpq1
    have hdiff : binaryConv p q - p = (1 - 2 * p) * q := by unfold binaryConv; ring
    rw [hdiff] at htan
    rw [binaryConv_assoc]
    have hlog_pos : 0 < log2 ((1 - p) / p) := by
      unfold log2
      refine div_pos (Real.log_pos ?_) (Real.log_pos one_lt_two)
      rw [one_lt_div hp0]; linarith
    have hcpos : 0 ≤ cBT p := (cBT_pos hp0 hp1).le
    unfold slb cBT
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - 2 * p) hlog_pos.le]

/-! ### 2. High-Resolution Lower Bound (Theorem 2(2), Steps 1–4) -/

/-- **Step 1 (Pointwise `L¹` concentration)**:
    For all `a, b ∈ [-1, 1]` and `ρ ∈ [0, 1]`, `1 + ρ a b - |a + ρ b| ≥ (1 - ρ)(1 - |a|)`. -/
theorem l1_conc_pointwise {a b ρ : ℝ} (ha1 : -1 ≤ a) (ha2 : a ≤ 1)
    (hb1 : -1 ≤ b) (hb2 : b ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (1 - ρ) * (1 - |a|) ≤ 1 + ρ * a * b - |a + ρ * b| := by
  rcases le_total 0 (a + ρ * b) with h | h
  · rw [abs_of_nonneg h]
    have h1 : 1 + ρ * a * b - (a + ρ * b) = (1 - a) * (1 - ρ * b) := by ring
    rw [h1]
    have h2 : 1 - ρ ≤ 1 - ρ * b := by nlinarith
    have h3 : 1 - |a| ≤ 1 - a := by linarith [le_abs_self a]
    nlinarith
  · rw [abs_of_nonpos h]
    have h1 : 1 + ρ * a * b - -(a + ρ * b) = (1 + a) * (1 + ρ * b) := by ring
    rw [h1]
    have h2 : 1 - ρ ≤ 1 + ρ * b := by nlinarith
    have h3 : 1 - |a| ≤ 1 + a := by linarith [neg_le_abs a]
    nlinarith

/-- **Step 1 (`L¹` concentration of `|A|` and `|B|`)**:
    For any BT component with MAP distortions `(δ₁, δ₂)`,
    `E[1 - |A|] ≤ δ₁ / p` and `E[1 - |B|] ≤ δ₂ / p`. -/
theorem l1_concentration {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (Q : ProbDist (Bool × Bool × U₁ × U₂))
    (hmarg : Q.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0.le (by linarith))
    (hmk1 : condMutualInfo (Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) = 0)
    (hmk2 : condMutualInfo (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) = 0) :
    let δ₁ := expectedMapErr (Q.map (fun t => (t.1, (t.2.2.1, t.2.2.2))))
    let δ₂ := expectedMapErr (Q.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2))))
    (∑ u₁ : U₁, (margU₁ Q).pmf u₁ * (1 - |btPosteriorA Q u₁|)) ≤ δ₁ / p ∧
    (∑ u₂ : U₂, (margU₂ Q).pmf u₂ * (1 - |btPosteriorB Q u₂|)) ≤ δ₂ / p := by
  intro δ₁ δ₂
  have hρ0 : 0 ≤ rho p := by unfold rho; linarith
  have hρ1 : rho p ≤ 1 := by unfold rho; linarith
  -- Express `2 δ₁ = ∑_{u₁, u₂} P(u₁) P(u₂) (1 + ρ a b - |a + ρ b|)`
  have hδ1_eq : 2 * δ₁ = ∑ u₁ : U₁, ∑ u₂ : U₂, (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ *
      (1 + rho p * btPosteriorA Q u₁ * btPosteriorB Q u₂ - |btPosteriorA Q u₁ + rho p * btPosteriorB Q u₂|) := by
    have hmap := (bt_map_distortion_eq hp0.le (by linarith) Q hmarg hmk1 hmk2).1
    have hge := expectedMapErr_le_decoder (Q.map (fun t => (t.1, (t.2.2.1, t.2.2.2))))
      (fun u => decide (btPosteriorA Q u.1 + rho p * btPosteriorB Q u.2 < 0))
    -- Wait: `δ₁ = expectedMapErr P₁` equals the MAP distortion `(1 - E_⊗|A + ρ B|) / 2`!
    -- Show `δ₁ = (1 - E_⊗|A + ρ B|) / 2`:
    have hδ1_val : δ₁ = (1 - ∑ u₁ : U₁, ∑ u₂ : U₂, (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ *
        |btPosteriorA Q u₁ + rho p * btPosteriorB Q u₂|) / 2 := by
      have h1 : (∑ xu : Bool × (U₁ × U₂), (Q.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))).pmf xu *
          binHamming.dist xu.1 (decide (btPosteriorA Q xu.2.1 + rho p * btPosteriorB Q xu.2.2 < 0))) =
          ∑ t : Bool × Bool × U₁ × U₂, Q.pmf t *
            binHamming.dist t.1 (decide (btPosteriorA Q t.2.2.1 + rho p * btPosteriorB Q t.2.2.2 < 0)) := by
        rw [← sum_pmf_mul_comp Q (fun t => (t.1, (t.2.2.1, t.2.2.2)))
          (fun xu => binHamming.dist xu.1 (decide (btPosteriorA Q xu.2.1 + rho p * btPosteriorB Q xu.2.2 < 0)))]
      have hle : δ₁ ≤ (1 - ∑ u₁ : U₁, ∑ u₂ : U₂, (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ *
          |btPosteriorA Q u₁ + rho p * btPosteriorB Q u₂|) / 2 := by
        dsimp only [δ₁]; linarith
      -- And conversely, for every `(u₁, u₂)`, `min(P(false, u), P(true, u)) = (P(u) - |P(false, u) - P(true, u)|) / 2`
      have hge' : (1 - ∑ u₁ : U₁, ∑ u₂ : U₂, (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ *
          |btPosteriorA Q u₁ + rho p * btPosteriorB Q u₂|) / 2 ≤ δ₁ := by
        have hmin_id : ∀ x y : ℝ, min x y = (x + y - |x - y|) / 2 := fun x y => by
          rcases le_total x y with h | h
          · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
          · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
        dsimp only [δ₁]; unfold expectedMapErr condMapErr
        set P₁ := Q.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))
        have hterm : ∀ u : U₁ × U₂,
            P₁.snd.pmf u * (if P₁.snd.pmf u = 0 then 0 else min (P₁.pmf (false, u)) (P₁.pmf (true, u)) / P₁.snd.pmf u) =
              (P₁.snd.pmf u - |P₁.pmf (false, u) - P₁.pmf (true, u)|) / 2 := by
          intro u
          have hsum : P₁.pmf (false, u) + P₁.pmf (true, u) = P₁.snd.pmf u := by
            unfold ProbDist.snd; simp [Fintype.sum_bool, add_comm]
          split_ifs with h0
          · have hf0 : P₁.pmf (false, u) = 0 :=
              le_antisymm (by linarith [P₁.nonneg (true, u)]) (P₁.nonneg (false, u))
            have ht0 : P₁.pmf (true, u) = 0 :=
              le_antisymm (by linarith [P₁.nonneg (false, u)]) (P₁.nonneg (true, u))
            simp [h0, hf0, ht0]
          · rw [mul_div_cancel₀ _ h0, hmin_id, hsum]
        simp_rw [hterm]
        rw [← Finset.sum_div, Finset.sum_sub_distrib, P₁.snd.sum_one, Fintype.sum_prod_type]
        have hdiff_eq : ∀ u₁ u₂, P₁.pmf (false, (u₁, u₂)) - P₁.pmf (true, (u₁, u₂)) =
            (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ * (btPosteriorA Q u₁ + rho p * btPosteriorB Q u₂) := by
          intro u₁ u₂
          have hpmf : ∀ x₁ : Bool, P₁.pmf (x₁, (u₁, u₂)) = ∑ x₂ : Bool, Q.pmf (x₁, x₂, u₁, u₂) := by
            intro x₁
            classical
            dsimp only [P₁]; unfold ProbDist.map; dsimp only
            simp only [Fintype.sum_prod_type]
            rw [Finset.sum_eq_single x₁]
            · refine Finset.sum_congr rfl fun x₂ _ => ?_
              rw [Finset.sum_eq_single u₁]
              · rw [Finset.sum_eq_single u₂]
                · simp
                · intro v₂ _ hv₂; simp [Prod.mk.injEq, hv₂]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro v₁ _ hv₁; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hv₁]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro y₁ _ hy₁
              exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
                simp [Prod.mk.injEq, hy₁]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hnum := (bt_cond_mean_num hp0.le (by linarith) Q hmarg hmk1 hmk2 u₁ u₂).1
          rw [Fintype.sum_bool] at hnum
          simp [boolSign, Finset.sum_neg_distrib] at hnum
          rw [hpmf false, hpmf true, Fintype.sum_bool, Fintype.sum_bool]
          linarith
        have habs_eq : ∀ u₁ u₂, |P₁.pmf (false, (u₁, u₂)) - P₁.pmf (true, (u₁, u₂))| =
            (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ * |btPosteriorA Q u₁ + rho p * btPosteriorB Q u₂| := by
          intro u₁ u₂
          rw [hdiff_eq, abs_mul, abs_of_nonneg (mul_nonneg ((margU₁ Q).nonneg u₁) ((margU₂ Q).nonneg u₂))]
        simp_rw [habs_eq]
        exact le_rfl
      linarith
    rw [hδ1_val]
    have hcross : ∑ u₁ : U₁, ∑ u₂ : U₂, (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ *
        (1 + rho p * btPosteriorA Q u₁ * btPosteriorB Q u₂) = 1 := by
      have : ∀ u₁ u₂, (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ *
          (1 + rho p * btPosteriorA Q u₁ * btPosteriorB Q u₂) =
          (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ +
          rho p * ((margU₁ Q).pmf u₁ * btPosteriorA Q u₁) * ((margU₂ Q).pmf u₂ * btPosteriorB Q u₂) :=
        fun u₁ u₂ => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, (margU₂ Q).sum_one, mul_one,
        (margU₁ Q).sum_one, btPosteriorB_mean_zero hp0.le (by linarith) Q hmarg, mul_zero,
        Finset.sum_const_zero, add_zero]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hcross]; ring
  constructor
  · rw [le_div_iff₀ hp0]
    have h2p : 2 * p = 1 - rho p := by unfold rho; ring
    have hle : (1 - rho p) * (∑ u₁ : U₁, (margU₁ Q).pmf u₁ * (1 - |btPosteriorA Q u₁|)) ≤ 2 * δ₁ := by
      rw [hδ1_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun u₁ _ => ?_
      have h1 : (1 - rho p) * ((margU₁ Q).pmf u₁ * (1 - |btPosteriorA Q u₁|)) =
          ∑ u₂ : U₂, (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ * ((1 - rho p) * (1 - |btPosteriorA Q u₁|)) := by
        have : ∀ u₂ : U₂, (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ * ((1 - rho p) * (1 - |btPosteriorA Q u₁|)) =
            (margU₂ Q).pmf u₂ * ((1 - rho p) * ((margU₁ Q).pmf u₁ * (1 - |btPosteriorA Q u₁|))) := fun _ => by ring
        simp_rw [this, ← Finset.sum_mul, (margU₂ Q).sum_one, one_mul]
      rw [h1]
      refine Finset.sum_le_sum fun u₂ _ => mul_le_mul_of_nonneg_left
        (l1_conc_pointwise (btPosteriorA_mem_Icc Q u₁).1 (btPosteriorA_mem_Icc Q u₁).2
          (btPosteriorB_mem_Icc Q u₂).1 (btPosteriorB_mem_Icc Q u₂).2 hρ0 hρ1)
        (mul_nonneg ((margU₁ Q).nonneg u₁) ((margU₂ Q).nonneg u₂))
    rw [← h2p] at hle; linarith
  · -- Symmetric for `δ₂`: swap `(X₁, U₁) ↔ (X₂, U₂)`
    rw [le_div_iff₀ hp0]
    have h2p : 2 * p = 1 - rho p := by unfold rho; ring
    have hδ2_eq : 2 * δ₂ = ∑ u₁ : U₁, ∑ u₂ : U₂, (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ *
        (1 + rho p * btPosteriorA Q u₁ * btPosteriorB Q u₂ - |rho p * btPosteriorA Q u₁ + btPosteriorB Q u₂|) := by
      have hmin_id : ∀ x y : ℝ, min x y = (x + y - |x - y|) / 2 := fun x y => by
        rcases le_total x y with h | h
        · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
        · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
      have hδ2_val : δ₂ = (1 - ∑ u₁ : U₁, ∑ u₂ : U₂, (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ *
          |rho p * btPosteriorA Q u₁ + btPosteriorB Q u₂|) / 2 := by
        dsimp only [δ₂]; unfold expectedMapErr condMapErr
        set P₂ := Q.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))
        have hterm : ∀ u : U₁ × U₂,
            P₂.snd.pmf u * (if P₂.snd.pmf u = 0 then 0 else min (P₂.pmf (false, u)) (P₂.pmf (true, u)) / P₂.snd.pmf u) =
              (P₂.snd.pmf u - |P₂.pmf (false, u) - P₂.pmf (true, u)|) / 2 := by
          intro u
          have hsum : P₂.pmf (false, u) + P₂.pmf (true, u) = P₂.snd.pmf u := by
            unfold ProbDist.snd; simp [Fintype.sum_bool, add_comm]
          split_ifs with h0
          · have hf0 : P₂.pmf (false, u) = 0 :=
              le_antisymm (by linarith [P₂.nonneg (true, u)]) (P₂.nonneg (false, u))
            have ht0 : P₂.pmf (true, u) = 0 :=
              le_antisymm (by linarith [P₂.nonneg (false, u)]) (P₂.nonneg (true, u))
            simp [h0, hf0, ht0]
          · rw [mul_div_cancel₀ _ h0, hmin_id, hsum]
        simp_rw [hterm]
        rw [← Finset.sum_div, Finset.sum_sub_distrib, P₂.snd.sum_one, Fintype.sum_prod_type]
        have hdiff_eq : ∀ u₁ u₂, P₂.pmf (false, (u₁, u₂)) - P₂.pmf (true, (u₁, u₂)) =
            (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ * (rho p * btPosteriorA Q u₁ + btPosteriorB Q u₂) := by
          intro u₁ u₂
          have hpmf : ∀ x₂ : Bool, P₂.pmf (x₂, (u₁, u₂)) = ∑ x₁ : Bool, Q.pmf (x₁, x₂, u₁, u₂) := by
            intro x₂
            classical
            dsimp only [P₂]; unfold ProbDist.map; dsimp only
            simp only [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [Finset.sum_eq_single x₂]
            · rw [Finset.sum_eq_single u₁]
              · rw [Finset.sum_eq_single u₂]
                · simp
                · intro v₂ _ hv₂; simp [Prod.mk.injEq, hv₂]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro v₁ _ hv₁; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hv₁]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro y₂ _ hy₂
              exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hy₂]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hnum := (bt_cond_mean_num hp0.le (by linarith) Q hmarg hmk1 hmk2 u₁ u₂).2
          rw [Finset.sum_comm, Fintype.sum_bool] at hnum
          simp [boolSign, Finset.sum_neg_distrib] at hnum
          rw [hpmf false, hpmf true, Fintype.sum_bool, Fintype.sum_bool]
          linarith
        have habs_eq : ∀ u₁ u₂, |P₂.pmf (false, (u₁, u₂)) - P₂.pmf (true, (u₁, u₂))| =
            (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ * |rho p * btPosteriorA Q u₁ + btPosteriorB Q u₂| := by
          intro u₁ u₂
          rw [hdiff_eq, abs_mul, abs_of_nonneg (mul_nonneg ((margU₁ Q).nonneg u₁) ((margU₂ Q).nonneg u₂))]
        simp_rw [habs_eq]
      rw [hδ2_val]
      have hcross : ∑ u₁ : U₁, ∑ u₂ : U₂, (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ *
          (1 + rho p * btPosteriorA Q u₁ * btPosteriorB Q u₂) = 1 := by
        have : ∀ u₁ u₂, (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ *
            (1 + rho p * btPosteriorA Q u₁ * btPosteriorB Q u₂) =
            (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ +
            rho p * ((margU₁ Q).pmf u₁ * btPosteriorA Q u₁) * ((margU₂ Q).pmf u₂ * btPosteriorB Q u₂) :=
          fun u₁ u₂ => by ring
        simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, (margU₂ Q).sum_one, mul_one,
          (margU₁ Q).sum_one, btPosteriorB_mean_zero hp0.le (by linarith) Q hmarg, mul_zero,
          Finset.sum_const_zero, add_zero]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hcross]; ring
    have hle : (1 - rho p) * (∑ u₂ : U₂, (margU₂ Q).pmf u₂ * (1 - |btPosteriorB Q u₂|)) ≤ 2 * δ₂ := by
      rw [hδ2_eq, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun u₂ _ => ?_
      have h1 : (1 - rho p) * ((margU₂ Q).pmf u₂ * (1 - |btPosteriorB Q u₂|)) =
          ∑ u₁ : U₁, (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ * ((1 - rho p) * (1 - |btPosteriorB Q u₂|)) := by
        have : ∀ u₁ : U₁, (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ * ((1 - rho p) * (1 - |btPosteriorB Q u₂|)) =
            (margU₁ Q).pmf u₁ * ((1 - rho p) * ((margU₂ Q).pmf u₂ * (1 - |btPosteriorB Q u₂|))) := fun _ => by ring
        simp_rw [this, ← Finset.sum_mul, (margU₁ Q).sum_one, one_mul]
      rw [h1]
      refine Finset.sum_le_sum fun u₁ _ => ?_
      have hpt := l1_conc_pointwise (btPosteriorB_mem_Icc Q u₂).1 (btPosteriorB_mem_Icc Q u₂).2
        (btPosteriorA_mem_Icc Q u₁).1 (btPosteriorA_mem_Icc Q u₁).2 hρ0 hρ1
      have heq : 1 + rho p * btPosteriorB Q u₂ * btPosteriorA Q u₁ -
          |btPosteriorB Q u₂ + rho p * btPosteriorA Q u₁| =
          1 + rho p * btPosteriorA Q u₁ * btPosteriorB Q u₂ -
          |rho p * btPosteriorA Q u₁ + btPosteriorB Q u₂| := by ring_nf
      rw [heq] at hpt
      exact mul_le_mul_of_nonneg_left hpt (mul_nonneg ((margU₁ Q).nonneg u₁) ((margU₂ Q).nonneg u₂))
    rw [← h2p] at hle; linarith

/-- Step 2 helper: affine chord bound for `g(y) = (1 - ρ y) log₂((1 - ρ y) / (1 + ρ y))` on `[-1, 1]`. -/
private lemma chord_bound_g {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) {y : ℝ} (hy1 : -1 ≤ y) (hy2 : y ≤ 1) :
    let ρ := rho p
    let L := log2 ((1 - p) / p)
    let Cp := 2 * L + (1 - 2 * p) / (p * Real.log 2)
    cBT p - L * y - (1 - ρ * y) * log2 ((1 - ρ * y) / (1 + ρ * y)) ≤ Cp * (1 - |y|) := by
  intro ρ L Cp
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hρ0 : 0 < ρ := by unfold ρ rho; linarith
  have hρ1 : ρ < 1 := by unfold ρ rho; linarith
  have h1m : 0 < 1 - ρ := by unfold ρ rho; linarith
  -- Define `h(z) = (c_BT - L z) - (1 - ρ z) log₂((1 - ρ z) / (1 + ρ z))`.
  -- Note `h(1) = 0` and `h(-1) = 0`, and `|h'(z)| ≤ Cp` on `[-1, 1]`.
  let h : ℝ → ℝ := fun z => cBT p - L * z - (1 - ρ * z) * log2 ((1 - ρ * z) / (1 + ρ * z))
  have hh1 : h 1 = 0 := by
    dsimp only [h, cBT, L, ρ, rho]
    have e1 : 1 - (1 - 2 * p) * 1 = 2 * p := by ring
    have e2 : 1 + (1 - 2 * p) * 1 = 2 * (1 - p) := by ring
    rw [e1, e2]
    have hdiv : (2 * p) / (2 * (1 - p)) = p / (1 - p) := by field_simp
    rw [hdiv]
    unfold log2
    rw [Real.log_div hp0.ne' (by linarith), Real.log_div (by linarith) hp0.ne']
    ring
  have hhm1 : h (-1) = 0 := by
    dsimp only [h, cBT, L, ρ, rho]
    have e1 : 1 - (1 - 2 * p) * (-1) = 2 * (1 - p) := by ring
    have e2 : 1 + (1 - 2 * p) * (-1) = 2 * p := by ring
    rw [e1, e2]
    have hdiv : (2 * (1 - p)) / (2 * p) = (1 - p) / p := by field_simp
    rw [hdiv]; ring
  have hderiv : ∀ z ∈ Icc (-1 : ℝ) 1,
      HasDerivAt h (-L + ρ * log2 ((1 - ρ * z) / (1 + ρ * z)) +
        2 * ρ / (Real.log 2 * (1 + ρ * z))) z := by
    intro z hz
    have hpos1 : 0 < 1 - ρ * z := by nlinarith [hz.1, hz.2]
    have hpos2 : 0 < 1 + ρ * z := by nlinarith [hz.1, hz.2]
    have ha : HasDerivAt (fun w => 1 - ρ * w) (-ρ) z := by
      simpa using ((hasDerivAt_id z).const_mul ρ).const_sub (1 : ℝ)
    have hb : HasDerivAt (fun w => 1 + ρ * w) ρ z := by
      simpa using ((hasDerivAt_id z).const_mul ρ).const_add (1 : ℝ)
    have hlog_div : HasDerivAt (fun w => Real.log ((1 - ρ * w) / (1 + ρ * w)))
        ((-ρ) / (1 - ρ * z) - ρ / (1 + ρ * z)) z := by
      have h1 := ha.log hpos1.ne'
      have h2 := hb.log hpos2.ne'
      have hsub := h1.sub h2
      have heq : (fun w => Real.log ((1 - ρ * w) / (1 + ρ * w))) =ᶠ[nhds z]
          (fun w => Real.log (1 - ρ * w) - Real.log (1 + ρ * w)) := by
        have hc1 : Continuous (fun w : ℝ => 1 - ρ * w) := by fun_prop
        have hc2 : Continuous (fun w : ℝ => 1 + ρ * w) := by fun_prop
        have hopen : IsOpen ({w : ℝ | 0 < 1 - ρ * w} ∩ {w : ℝ | 0 < 1 + ρ * w}) :=
          (isOpen_lt continuous_const hc1).inter (isOpen_lt continuous_const hc2)
        filter_upwards [hopen.mem_nhds ⟨hpos1, hpos2⟩] with w hw
        exact Real.log_div hw.1.ne' hw.2.ne'
      exact hsub.congr_of_eventuallyEq heq
    have hlog2_div : HasDerivAt (fun w => log2 ((1 - ρ * w) / (1 + ρ * w)))
        (((-ρ) / (1 - ρ * z) - ρ / (1 + ρ * z)) / Real.log 2) z :=
      hlog_div.div_const (Real.log 2)
    have hprod := ha.mul hlog2_div
    have hlin : HasDerivAt (fun w => cBT p - L * w) (-L) z := by
      simpa using ((hasDerivAt_id z).const_mul L).const_sub (cBT p)
    convert hlin.sub hprod using 1
    field_simp [hpos1.ne', hpos2.ne', hlog2.ne']
    ring
  have hderiv_bound : ∀ z ∈ Icc (-1 : ℝ) 1,
      |-L + ρ * log2 ((1 - ρ * z) / (1 + ρ * z)) + 2 * ρ / (Real.log 2 * (1 + ρ * z))| ≤ Cp := by
    intro z hz
    have hpos1 : 0 < 1 - ρ * z := by nlinarith [hz.1, hz.2]
    have hpos2 : 0 < 1 + ρ * z := by nlinarith [hz.1, hz.2]
    have hLpos : 0 < L := by
      unfold L log2
      refine div_pos (Real.log_pos ?_) hlog2
      rw [one_lt_div hp0]; linarith
    have hrat_hi : (1 - ρ * z) / (1 + ρ * z) ≤ (1 - p) / p := by
      rw [div_le_div_iff₀ hpos2 hp0]
      unfold ρ rho; nlinarith [hz.1]
    have hrat_lo : p / (1 - p) ≤ (1 - ρ * z) / (1 + ρ * z) := by
      rw [div_le_div_iff₀ (by linarith) hpos2]
      unfold ρ rho; nlinarith [hz.2]
    have hlog_abs : |log2 ((1 - ρ * z) / (1 + ρ * z))| ≤ L := by
      rw [abs_le]
      unfold L log2
      constructor
      · have h1 : -Real.log ((1 - p) / p) = Real.log (p / (1 - p)) := by
          rw [Real.log_div (by linarith) hp0.ne', Real.log_div hp0.ne' (by linarith)]; ring
        rw [← neg_div, h1]
        exact div_le_div_of_nonneg_right (Real.log_le_log (div_pos hp0 (by linarith)) hrat_lo) hlog2.le
      · exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hrat_hi) hlog2.le
    have hfrac : 2 * ρ / (Real.log 2 * (1 + ρ * z)) ≤ (1 - 2 * p) / (p * Real.log 2) := by
      have hden : 2 * p ≤ 1 + ρ * z := by unfold ρ rho; nlinarith [hz.1]
      have hnum : 2 * ρ = 2 * (1 - 2 * p) := by unfold ρ rho; ring
      rw [hnum, div_le_div_iff₀ (mul_pos hlog2 hpos2) (mul_pos hp0 hlog2)]
      have hmul := mul_le_mul_of_nonneg_left hden (mul_nonneg (by linarith : 0 ≤ 1 - 2 * p) hlog2.le)
      linarith
    calc |-L + ρ * log2 ((1 - ρ * z) / (1 + ρ * z)) + 2 * ρ / (Real.log 2 * (1 + ρ * z))|
        ≤ |-L + ρ * log2 ((1 - ρ * z) / (1 + ρ * z))| + |2 * ρ / (Real.log 2 * (1 + ρ * z))| := abs_add_le _ _
      _ ≤ |-L| + |ρ * log2 ((1 - ρ * z) / (1 + ρ * z))| + 2 * ρ / (Real.log 2 * (1 + ρ * z)) := by
          rw [abs_of_nonneg (div_nonneg (by positivity) (mul_nonneg hlog2.le hpos2.le))]
          linarith [abs_add_le (-L) (ρ * log2 ((1 - ρ * z) / (1 + ρ * z)))]
      _ = L + ρ * |log2 ((1 - ρ * z) / (1 + ρ * z))| + 2 * ρ / (Real.log 2 * (1 + ρ * z)) := by
          rw [abs_neg, abs_of_pos hLpos, abs_mul, abs_of_pos hρ0]
      _ ≤ L + 1 * L + (1 - 2 * p) / (p * Real.log 2) := by nlinarith
      _ = Cp := by dsimp only [Cp]; ring
  -- Apply MVT on `[y, 1]` (if `y ≥ 0`) or `[-1, y]` (if `y < 0`)!
  rcases le_total 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0]
    rcases hy2.eq_or_lt with rfl | hylt
    · change h 1 ≤ Cp * (1 - 1); rw [hh1]; simp
    have hmvt := exists_hasDerivAt_eq_slope h _ hylt
      (fun z hz => (hderiv z ⟨by linarith [hz.1], hz.2⟩).continuousAt.continuousWithinAt)
      (fun z hz => hderiv z ⟨by linarith [hz.1], hz.2.le⟩)
    obtain ⟨c, hc, hslope⟩ := hmvt
    have hc_mem : c ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hc.1], hc.2.le⟩
    have hbd := hderiv_bound c hc_mem
    have hdiff : h 1 - h y = (1 - y) * (-L + ρ * log2 ((1 - ρ * c) / (1 + ρ * c)) +
        2 * ρ / (Real.log 2 * (1 + ρ * c))) := by
      have hne : (1 : ℝ) - y ≠ 0 := by linarith
      rw [eq_div_iff hne] at hslope
      linarith
    rw [hh1, zero_sub] at hdiff
    have habs : |h y| ≤ Cp * (1 - y) := by
      rw [← abs_neg, hdiff, abs_mul, abs_of_pos (by linarith)]
      nlinarith
    exact le_trans (le_abs_self _) habs
  · rw [abs_of_nonpos hy0]
    rcases hy1.eq_or_lt with rfl | hylt
    · change h (-1) ≤ Cp * (1 - -(-1)); rw [hhm1]; simp
    have hmvt := exists_hasDerivAt_eq_slope h _ hylt
      (fun z hz => (hderiv z ⟨hz.1, by linarith [hz.2]⟩).continuousAt.continuousWithinAt)
      (fun z hz => hderiv z ⟨hz.1.le, by linarith [hz.2]⟩)
    obtain ⟨c, hc, hslope⟩ := hmvt
    have hc_mem : c ∈ Icc (-1 : ℝ) 1 := ⟨hc.1.le, by linarith [hc.2]⟩
    have hbd := hderiv_bound c hc_mem
    have hdiff : h y - h (-1) = (y - (-1)) * (-L + ρ * log2 ((1 - ρ * c) / (1 + ρ * c)) +
        2 * ρ / (Real.log 2 * (1 + ρ * c))) := by
      have hne : y - (-1 : ℝ) ≠ 0 := by linarith
      rw [eq_div_iff hne] at hslope
      linarith
    rw [hhm1, sub_zero] at hdiff
    have habs : |h y| ≤ Cp * (1 + y) := by
      rw [hdiff, abs_mul, abs_of_pos (by linarith)]
      nlinarith
    exact le_trans (le_abs_self _) (by linarith)

set_option maxHeartbeats 600000 in
/-- **Step 2 & Step 3**: Quantitative KL lower bound for a single BT component:
    For any `p ∈ (0, 1/2)`, `α ∈ (0, 2p]`, and BT component `Q` with MAP distortions `(δ₁, δ₂)`
    and `δ₁ > 0`:
    if `K = log₂(p α / δ₁)` and `B = c_BT(p) - (ρ α)/(2 p ln 2) - (C_p / p) δ₂` satisfy
    `K > max 1 B` and `B > 0`, then `KL(Q_{π₁} || P_U) ≥ (1 - 1 / K) * B`. -/
theorem single_comp_kl_lower {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (Q : ProbDist (Bool × Bool × U₁ × U₂))
    (hmarg : Q.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0.le (by linarith))
    (hmk1 : condMutualInfo (Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) = 0)
    (hmk2 : condMutualInfo (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) = 0)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 2 * p)
    (hδ1_pos : 0 < expectedMapErr (Q.map (fun t => (t.1, (t.2.2.1, t.2.2.2))))) :
    let P₁ := Q.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))
    let P₂ := Q.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))
    let δ₁ := expectedMapErr P₁
    let δ₂ := expectedMapErr P₂
    let K := log2 (p * α / δ₁)
    let Cp := 2 * log2 ((1 - p) / p) + (1 - 2 * p) / (p * Real.log 2)
    let B := cBT p - rho p * α / (2 * p * Real.log 2) - (Cp / p) * δ₂
    max 1 B < K → 0 < B →
    (1 - 1 / K) * B ≤ klDivergence (errorTiltedDist P₁ hδ1_pos) P₁.snd := by
  classical
  intro P₁ P₂ δ₁ δ₂ K Cp B hK hB
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hρ0 : 0 < rho p := by unfold rho; linarith
  have hρ1 : rho p < 1 := by unfold rho; linarith
  set Qπ := errorTiltedDist P₁ hδ1_pos
  set PU := P₁.snd
  have hPU_eq : PU = Q.map (fun t => (t.2.2.1, t.2.2.2)) := by
    dsimp only [PU, P₁]; rw [← map_snd_eq_snd, map_comp_eq]; rfl
  -- Marginals on `U₁`
  set Qπ₁ := Qπ.fst
  set PU₁ := PU.fst
  have hPU₁_eq : PU₁ = margU₁ Q := by
    dsimp only [PU₁]; rw [hPU_eq, ← map_fst_eq_fst, map_comp_eq]; rfl
  -- Exact chain rule for KL on `U₁ × U₂`:
  -- `KL(Qπ || PU) = KL(Qπ₁ || PU₁) + ∑_{u₁ : Qπ₁(u₁) > 0} Qπ₁(u₁) KL(Qπ(· | u₁) || PU(· | u₁))`
  -- Since `Qπ ≪ PU`, every term in the conditional KL sum is `≥ 0`, so we can drop non-decisive `u₁`!
  -- Define decisive predicate `dec u₁ := 1 - α ≤ |btPosteriorA Q u₁|`.
  let dec : U₁ → Bool := fun u₁ => decide (1 - α ≤ |btPosteriorA Q u₁|)
  -- First, by data processing `KL(Qπ₁ || PU₁) ≥ KL(Qπ₁.map dec || PU₁.map dec)`.
  have hQπ_ac : AbsCont Qπ PU := fun u hu => by
    dsimp only [Qπ, PU, errorTiltedDist] at hu ⊢; simp [hu]
  have hQπ1_ac : AbsCont Qπ₁ PU₁ := fun u₁ hu₁ => by
    dsimp only [Qπ₁, PU₁] at hu₁ ⊢
    unfold ProbDist.fst at hu₁ ⊢
    exact Finset.sum_eq_zero fun u₂ _ => hQπ_ac (u₁, u₂)
      (le_antisymm (le_trans (Finset.single_le_sum (fun v _ => PU.nonneg (u₁, v)) (Finset.mem_univ u₂)) hu₁.le)
        (PU.nonneg (u₁, u₂)))
  -- Compute `Qπ.pmf (u₁, u₂)` for decisive `u₁`:
  have hdec_factor : ∀ u₁ : U₁, 1 - α ≤ |btPosteriorA Q u₁| → ∀ u₂ : U₂,
      Qπ.pmf (u₁, u₂) = ((margU₁ Q).pmf u₁ * (1 - |btPosteriorA Q u₁|) / (2 * δ₁)) *
        ((margU₂ Q).pmf u₂ * (1 - rho p * (if 0 ≤ btPosteriorA Q u₁ then 1 else -1) * btPosteriorB Q u₂)) := by
    intro u₁ hdec u₂
    have ha_ge_rho : rho p ≤ |btPosteriorA Q u₁| := by unfold rho; linarith
    set s : ℝ := if 0 ≤ btPosteriorA Q u₁ then 1 else -1
    have hs_sq : s ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
    have ha_eq : btPosteriorA Q u₁ = s * |btPosteriorA Q u₁| := by
      dsimp only [s]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · push_neg at h; rw [abs_of_neg h]; ring
    have hb := btPosteriorB_mem_Icc Q u₂
    have hs_nonneg : 0 ≤ |btPosteriorA Q u₁| + rho p * s * btPosteriorB Q u₂ := by
      have : |rho p * s * btPosteriorB Q u₂| ≤ rho p := by
        rw [abs_mul, abs_mul, abs_of_pos hρ0]
        have hs1 : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
        rw [hs1, mul_one]; nlinarith [abs_le.mpr hb]
      linarith [neg_le_of_abs_le this]
    have habs_apb : |btPosteriorA Q u₁ + rho p * btPosteriorB Q u₂| =
        |btPosteriorA Q u₁| + rho p * s * btPosteriorB Q u₂ := by
      have hfact : btPosteriorA Q u₁ + rho p * btPosteriorB Q u₂ =
          s * (|btPosteriorA Q u₁| + rho p * s * btPosteriorB Q u₂) := by
        calc btPosteriorA Q u₁ + rho p * btPosteriorB Q u₂
            = s * |btPosteriorA Q u₁| + rho p * s ^ 2 * btPosteriorB Q u₂ := by
                conv_lhs => rw [ha_eq]
                rw [hs_sq, mul_one]
          _ = s * (|btPosteriorA Q u₁| + rho p * s * btPosteriorB Q u₂) := by ring
      rw [hfact, abs_mul]
      have hs1 : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
      rw [hs1, one_mul, abs_of_nonneg hs_nonneg]
    -- `P₁.snd.pmf (u₁, u₂) * condMapErr P₁ (u₁, u₂) = (P(u₁, u₂) - |P(false, u) - P(true, u)|) / 2`
    have hmin_id : ∀ x y : ℝ, min x y = (x + y - |x - y|) / 2 := fun x y => by
      rcases le_total x y with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    have hnum_eq : P₁.snd.pmf (u₁, u₂) * condMapErr P₁ (u₁, u₂) =
        (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ * (1 - |btPosteriorA Q u₁|) *
          (1 - rho p * s * btPosteriorB Q u₂) / 2 := by
      unfold condMapErr
      have hsum : P₁.pmf (false, (u₁, u₂)) + P₁.pmf (true, (u₁, u₂)) = P₁.snd.pmf (u₁, u₂) := by
        unfold ProbDist.snd; simp [Fintype.sum_bool, add_comm]
      have hPU_val : P₁.snd.pmf (u₁, u₂) = (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ *
          (1 + rho p * btPosteriorA Q u₁ * btPosteriorB Q u₂) := by
        change PU.pmf (u₁, u₂) = _; rw [hPU_eq]
        exact bt_uv_pmf hp0.le (by linarith) Q hmarg hmk1 hmk2 u₁ u₂
      have hdiff_val : P₁.pmf (false, (u₁, u₂)) - P₁.pmf (true, (u₁, u₂)) =
          (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ * (btPosteriorA Q u₁ + rho p * btPosteriorB Q u₂) := by
        have hpmf : ∀ x₁ : Bool, P₁.pmf (x₁, (u₁, u₂)) = ∑ x₂ : Bool, Q.pmf (x₁, x₂, u₁, u₂) := by
          intro x₁; dsimp only [P₁]; unfold ProbDist.map; dsimp only; simp only [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single x₁]
          · refine Finset.sum_congr rfl fun x₂ _ => ?_
            rw [Finset.sum_eq_single u₁]
            · rw [Finset.sum_eq_single u₂]
              · simp
              · intro v₂ _ hv₂; simp [Prod.mk.injEq, hv₂]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro v₁ _ hv₁; exact Finset.sum_eq_zero fun _ _ => by simp [Prod.mk.injEq, hv₁]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro y₁ _ hy₁
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
              simp [Prod.mk.injEq, hy₁]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hnum := (bt_cond_mean_num hp0.le (by linarith) Q hmarg hmk1 hmk2 u₁ u₂).1
        rw [Fintype.sum_bool] at hnum; simp [boolSign, Finset.sum_neg_distrib] at hnum
        rw [hpmf false, hpmf true, Fintype.sum_bool, Fintype.sum_bool]; linarith
      have hres : (P₁.snd.pmf (u₁, u₂) - |P₁.pmf (false, (u₁, u₂)) - P₁.pmf (true, (u₁, u₂))|) / 2 =
          (margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ * (1 - |btPosteriorA Q u₁|) *
            (1 - rho p * s * btPosteriorB Q u₂) / 2 := by
        rw [hPU_val, hdiff_val, abs_mul,
            abs_of_nonneg (mul_nonneg ((margU₁ Q).nonneg u₁) ((margU₂ Q).nonneg u₂)),
            habs_apb]
        have h1 : 1 + rho p * (s * |btPosteriorA Q u₁|) * btPosteriorB Q u₂ -
            (|btPosteriorA Q u₁| + rho p * s * btPosteriorB Q u₂) =
            (1 - |btPosteriorA Q u₁|) * (1 - rho p * s * btPosteriorB Q u₂) := by ring
        rw [← ha_eq] at h1
        linear_combination ((margU₁ Q).pmf u₁ * (margU₂ Q).pmf u₂ / 2) * h1
      split_ifs with h0
      · have hf0 : P₁.pmf (false, (u₁, u₂)) = 0 :=
          le_antisymm (by linarith [P₁.nonneg (true, (u₁, u₂))]) (P₁.nonneg (false, (u₁, u₂)))
        have ht0 : P₁.pmf (true, (u₁, u₂)) = 0 :=
          le_antisymm (by linarith [P₁.nonneg (false, (u₁, u₂))]) (P₁.nonneg (true, (u₁, u₂)))
        rw [← hres, h0, hf0, ht0]; simp
      · rw [mul_div_cancel₀ _ h0, hmin_id, hsum, hres]
    dsimp only [Qπ, errorTiltedDist]
    rw [hnum_eq]
    field_simp [hδ1_pos.ne']
    ring
  -- Summing `hdec_factor` over `u₂` gives `Qπ₁.pmf u₁ = P(u₁) (1 - |a(u₁)|) / (2 δ₁)` for decisive `u₁`!
  have hdec_marg : ∀ u₁ : U₁, 1 - α ≤ |btPosteriorA Q u₁| →
      Qπ₁.pmf u₁ = (margU₁ Q).pmf u₁ * (1 - |btPosteriorA Q u₁|) / (2 * δ₁) := by
    intro u₁ hdec
    unfold Qπ₁ ProbDist.fst; dsimp only
    simp_rw [hdec_factor u₁ hdec, ← Finset.mul_sum]
    have hsum2 : ∑ u₂ : U₂, (margU₂ Q).pmf u₂ *
        (1 - rho p * (if 0 ≤ btPosteriorA Q u₁ then 1 else -1) * btPosteriorB Q u₂) = 1 := by
      have : ∀ u₂ : U₂, (margU₂ Q).pmf u₂ *
          (1 - rho p * (if 0 ≤ btPosteriorA Q u₁ then 1 else -1) * btPosteriorB Q u₂) =
          (margU₂ Q).pmf u₂ -
            (rho p * (if 0 ≤ btPosteriorA Q u₁ then 1 else -1)) * ((margU₂ Q).pmf u₂ * btPosteriorB Q u₂) :=
        fun _ => by ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, (margU₂ Q).sum_one,
        btPosteriorB_mean_zero hp0.le (by linarith) Q hmarg, mul_zero, sub_zero]
    rw [hsum2, mul_one]
  -- Conditional KL lower bound for every decisive `u₁` with `Qπ₁.pmf u₁ > 0`:
  have hcond_lb : ∀ u₁ : U₁, 1 - α ≤ |btPosteriorA Q u₁| → 0 < Qπ₁.pmf u₁ →
      Qπ₁.pmf u₁ * B ≤
        ∑ u₂ : U₂, (if Qπ.pmf (u₁, u₂) ≤ 0 then 0 else
          Qπ.pmf (u₁, u₂) * log2 ((Qπ.pmf (u₁, u₂) / Qπ₁.pmf u₁) / (PU.pmf (u₁, u₂) / PU₁.pmf u₁))) := by
    intro u₁ hdec hQ1_pos
    have hPU1_pos : 0 < PU₁.pmf u₁ := lt_of_le_of_ne (PU₁.nonneg u₁) fun h0 =>
      hQ1_pos.ne' (hQπ1_ac u₁ h0.symm)
    rw [hPU₁_eq] at hPU1_pos
    set s : ℝ := if 0 ≤ btPosteriorA Q u₁ then 1 else -1
    have ha_eq : btPosteriorA Q u₁ = s * |btPosteriorA Q u₁| := by
      dsimp only [s]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · push_neg at h; rw [abs_of_neg h]; ring
    -- Simplify the conditional ratio:
    -- `(Qπ(u₁, u₂) / Qπ₁(u₁)) / (PU(u₁, u₂) / PU₁(u₁)) = (1 - ρ s b(u₂)) / (1 + ρ |a(u₁)| s b(u₂))`
    have hterm_eq : ∀ u₂ : U₂,
        (if Qπ.pmf (u₁, u₂) ≤ 0 then 0 else
          Qπ.pmf (u₁, u₂) * log2 ((Qπ.pmf (u₁, u₂) / Qπ₁.pmf u₁) / (PU.pmf (u₁, u₂) / PU₁.pmf u₁))) =
        Qπ₁.pmf u₁ * ((margU₂ Q).pmf u₂ * (1 - rho p * s * btPosteriorB Q u₂) *
          log2 ((1 - rho p * s * btPosteriorB Q u₂) / (1 + rho p * |btPosteriorA Q u₁| * (s * btPosteriorB Q u₂)))) := by
      intro u₂
      have hb := btPosteriorB_mem_Icc Q u₂
      have hy1 : -1 ≤ s * btPosteriorB Q u₂ := by dsimp only [s]; split_ifs <;> linarith [hb.1, hb.2]
      have hy2 : s * btPosteriorB Q u₂ ≤ 1 := by dsimp only [s]; split_ifs <;> linarith [hb.1, hb.2]
      have h1my : 0 < 1 - rho p * (s * btPosteriorB Q u₂) := by nlinarith
      have h1py : 0 < 1 + rho p * |btPosteriorA Q u₁| * (s * btPosteriorB Q u₂) := by
        have ha1 : |btPosteriorA Q u₁| ≤ 1 := abs_le.mpr (btPosteriorA_mem_Icc Q u₁)
        have ha0 : 0 ≤ |btPosteriorA Q u₁| := abs_nonneg _
        have hρa : rho p * |btPosteriorA Q u₁| ≤ rho p := by nlinarith
        nlinarith [mul_nonneg hρ0.le ha0]
      have hQ_val : Qπ.pmf (u₁, u₂) = Qπ₁.pmf u₁ * ((margU₂ Q).pmf u₂ * (1 - rho p * s * btPosteriorB Q u₂)) := by
        rw [hdec_factor u₁ hdec u₂, hdec_marg u₁ hdec]
      have hP_val : PU.pmf (u₁, u₂) = PU₁.pmf u₁ * ((margU₂ Q).pmf u₂ *
          (1 + rho p * |btPosteriorA Q u₁| * (s * btPosteriorB Q u₂))) := by
        conv_lhs => rw [hPU_eq, bt_uv_pmf hp0.le (by linarith) Q hmarg hmk1 hmk2 u₁ u₂, ha_eq]
        rw [hPU₁_eq]; ring
      by_cases hp2 : (margU₂ Q).pmf u₂ = 0
      · simp [hQ_val, hp2]
      have hp2_pos : 0 < (margU₂ Q).pmf u₂ := lt_of_le_of_ne ((margU₂ Q).nonneg u₂) (Ne.symm hp2)
      have hQ_pos : 0 < Qπ.pmf (u₁, u₂) := by
        rw [hQ_val]; exact mul_pos hQ1_pos (mul_pos hp2_pos (by linarith))
      have hPU1_ne : PU₁.pmf u₁ ≠ 0 := by rw [hPU₁_eq]; exact hPU1_pos.ne'
      rw [if_neg (not_le.mpr hQ_pos), hQ_val, hP_val]
      rw [mul_div_cancel_left₀ _ hQ1_pos.ne', mul_div_cancel_left₀ _ hPU1_ne]
      rw [mul_div_mul_left _ _ hp2_pos.ne']
      ring
    simp_rw [hterm_eq, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hQ1_pos.le
    -- Now bound `∑_{u₂} P(u₂) (1 - ρ y) log₂((1 - ρ y) / (1 + ρ |a| y)) ≥ B` where `y = s b(u₂)`!
    have hpt_y : ∀ u₂ : U₂,
        let y := s * btPosteriorB Q u₂
        cBT p - log2 ((1 - p) / p) * y - Cp * (1 - |y|) -
          (1 - rho p * y) * (rho p * α / (2 * p * Real.log 2)) ≤
        (1 - rho p * y) * log2 ((1 - rho p * y) / (1 + rho p * |btPosteriorA Q u₁| * y)) := by
      intro u₂ y
      have hb := btPosteriorB_mem_Icc Q u₂
      have hy1 : -1 ≤ y := by dsimp only [y, s]; split_ifs <;> linarith [hb.1, hb.2]
      have hy2 : y ≤ 1 := by dsimp only [y, s]; split_ifs <;> linarith [hb.1, hb.2]
      have h1my : 0 < 1 - rho p * y := by nlinarith
      have h1py : 0 < 1 + rho p * y := by nlinarith
      have h1pay : 0 < 1 + rho p * |btPosteriorA Q u₁| * y := by
        have ha1 : |btPosteriorA Q u₁| ≤ 1 := abs_le.mpr (btPosteriorA_mem_Icc Q u₁)
        nlinarith [abs_nonneg (btPosteriorA Q u₁)]
      have hsplit : log2 ((1 - rho p * y) / (1 + rho p * |btPosteriorA Q u₁| * y)) =
          log2 ((1 - rho p * y) / (1 + rho p * y)) -
          log2 ((1 + rho p * |btPosteriorA Q u₁| * y) / (1 + rho p * y)) := by
        unfold log2
        rw [Real.log_div h1my.ne' h1pay.ne', Real.log_div h1my.ne' h1py.ne',
            Real.log_div h1pay.ne' h1py.ne']
        ring
      have hrem : log2 ((1 + rho p * |btPosteriorA Q u₁| * y) / (1 + rho p * y)) ≤
          rho p * α / (2 * p * Real.log 2) := by
        unfold log2
        rw [show rho p * α / (2 * p * Real.log 2) = (rho p * α / (2 * p)) / Real.log 2 by ring]
        refine div_le_div_of_nonneg_right ?_ hlog2.le
        have h1 := Real.log_le_sub_one_of_pos (div_pos h1pay h1py)
        have hdiff : (1 + rho p * |btPosteriorA Q u₁| * y) / (1 + rho p * y) - 1 =
            -(rho p * (1 - |btPosteriorA Q u₁|) * y) / (1 + rho p * y) := by
          field_simp [h1py.ne']; ring
        rw [hdiff] at h1
        have h2p_le : 2 * p ≤ 1 + rho p * y := by unfold rho; nlinarith
        have hnum_le : -(rho p * (1 - |btPosteriorA Q u₁|) * y) ≤ rho p * α := by
          have ha1 : 0 ≤ 1 - |btPosteriorA Q u₁| := by linarith [abs_le.mpr (btPosteriorA_mem_Icc Q u₁)]
          have hle_α : 1 - |btPosteriorA Q u₁| ≤ α := by linarith
          have : -(rho p * (1 - |btPosteriorA Q u₁|) * y) ≤ rho p * (1 - |btPosteriorA Q u₁|) := by
            nlinarith [mul_nonneg hρ0.le ha1]
          nlinarith
        calc Real.log ((1 + rho p * |btPosteriorA Q u₁| * y) / (1 + rho p * y))
            ≤ -(rho p * (1 - |btPosteriorA Q u₁|) * y) / (1 + rho p * y) := h1
          _ ≤ (rho p * α) / (1 + rho p * y) := div_le_div_of_nonneg_right hnum_le h1py.le
          _ ≤ (rho p * α) / (2 * p) := div_le_div_of_nonneg_left (mul_nonneg hρ0.le hα0.le) (by linarith) h2p_le
      have hchord := chord_bound_g hp0 hp1 hy1 hy2
      rw [hsplit, mul_sub]
      nlinarith
    have hsum_ge := Finset.sum_le_sum fun u₂ (_ : u₂ ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpt_y u₂) ((margU₂ Q).nonneg u₂)
    -- Evaluate LHS sum using `E[y] = 0`, `E[1 - |y|] = E[1 - |b|] ≤ δ₂ / p`
    have hEy : ∑ u₂ : U₂, (margU₂ Q).pmf u₂ * (s * btPosteriorB Q u₂) = 0 := by
      have : ∀ u₂, (margU₂ Q).pmf u₂ * (s * btPosteriorB Q u₂) = s * ((margU₂ Q).pmf u₂ * btPosteriorB Q u₂) :=
        fun _ => by ring
      simp_rw [this, ← Finset.mul_sum, btPosteriorB_mean_zero hp0.le (by linarith) Q hmarg, mul_zero]
    have hEabs : ∑ u₂ : U₂, (margU₂ Q).pmf u₂ * (1 - |s * btPosteriorB Q u₂|) ≤ δ₂ / p := by
      have hs1 : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
      simp_rw [abs_mul, hs1, one_mul]
      exact (l1_concentration hp0 hp1 Q hmarg hmk1 hmk2).2
    have hCp_nn : 0 ≤ Cp := by
      dsimp only [Cp]
      have hL : 0 < log2 ((1 - p) / p) := by
        unfold log2; refine div_pos (Real.log_pos ?_) hlog2; rw [one_lt_div hp0]; linarith
      have : 0 < (1 - 2 * p) / (p * Real.log 2) := div_pos (by linarith) (mul_pos hp0 hlog2)
      linarith
    have hlhs : B ≤ ∑ u₂ : U₂, (margU₂ Q).pmf u₂ *
        (cBT p - log2 ((1 - p) / p) * (s * btPosteriorB Q u₂) - Cp * (1 - |s * btPosteriorB Q u₂|) -
          (1 - rho p * (s * btPosteriorB Q u₂)) * (rho p * α / (2 * p * Real.log 2))) := by
      have hexp : (∑ u₂ : U₂, (margU₂ Q).pmf u₂ *
          (cBT p - log2 ((1 - p) / p) * (s * btPosteriorB Q u₂) - Cp * (1 - |s * btPosteriorB Q u₂|) -
            (1 - rho p * (s * btPosteriorB Q u₂)) * (rho p * α / (2 * p * Real.log 2)))) =
          cBT p - Cp * (∑ u₂ : U₂, (margU₂ Q).pmf u₂ * (1 - |s * btPosteriorB Q u₂|)) -
            rho p * α / (2 * p * Real.log 2) := by
        have h1 : ∀ u₂ : U₂, (margU₂ Q).pmf u₂ *
            (cBT p - log2 ((1 - p) / p) * (s * btPosteriorB Q u₂) - Cp * (1 - |s * btPosteriorB Q u₂|) -
              (1 - rho p * (s * btPosteriorB Q u₂)) * (rho p * α / (2 * p * Real.log 2))) =
            (margU₂ Q).pmf u₂ * (cBT p - rho p * α / (2 * p * Real.log 2)) -
            (log2 ((1 - p) / p) - rho p * (rho p * α / (2 * p * Real.log 2))) *
              ((margU₂ Q).pmf u₂ * (s * btPosteriorB Q u₂)) -
            Cp * ((margU₂ Q).pmf u₂ * (1 - |s * btPosteriorB Q u₂|)) := fun _ => by ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          (margU₂ Q).sum_one, one_mul, hEy, mul_zero, sub_zero]
        ring
      rw [hexp]; dsimp only [B]
      have : Cp * (∑ u₂ : U₂, (margU₂ Q).pmf u₂ * (1 - |s * btPosteriorB Q u₂|)) ≤ (Cp / p) * δ₂ := by
        calc Cp * (∑ u₂ : U₂, (margU₂ Q).pmf u₂ * (1 - |s * btPosteriorB Q u₂|))
            ≤ Cp * (δ₂ / p) := mul_le_mul_of_nonneg_left hEabs hCp_nn
          _ = (Cp / p) * δ₂ := by ring
      linarith
    have hmul_assoc : ∀ u₂ : U₂,
        (margU₂ Q).pmf u₂ * ((1 - rho p * (s * btPosteriorB Q u₂)) *
          log2 ((1 - rho p * (s * btPosteriorB Q u₂)) / (1 + rho p * |btPosteriorA Q u₁| * (s * btPosteriorB Q u₂)))) =
        (margU₂ Q).pmf u₂ * (1 - rho p * s * btPosteriorB Q u₂) *
          log2 ((1 - rho p * s * btPosteriorB Q u₂) / (1 + rho p * |btPosteriorA Q u₁| * (s * btPosteriorB Q u₂))) :=
      fun _ => by ring
    simp_rw [← hmul_assoc]
    exact le_trans hlhs hsum_ge
  -- Now apply the KL chain rule on `U₁ × U₂`!
  have hchain : klDivergence Qπ PU = klDivergence Qπ₁ PU₁ +
      ∑ u₁ : U₁, if Qπ₁.pmf u₁ ≤ 0 then 0 else
        ∑ u₂ : U₂, if Qπ.pmf (u₁, u₂) ≤ 0 then 0 else
          Qπ.pmf (u₁, u₂) * log2 ((Qπ.pmf (u₁, u₂) / Qπ₁.pmf u₁) / (PU.pmf (u₁, u₂) / PU₁.pmf u₁)) := by
    unfold klDivergence
    rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    by_cases hQ1 : Qπ₁.pmf u₁ ≤ 0
    · have hQ1_0 : Qπ₁.pmf u₁ = 0 := le_antisymm hQ1 (Qπ₁.nonneg u₁)
      have hzero : ∀ u₂, Qπ.pmf (u₁, u₂) = 0 := fun u₂ =>
        le_antisymm (le_trans (Finset.single_le_sum (fun v _ => Qπ.nonneg (u₁, v)) (Finset.mem_univ u₂)) hQ1_0.le)
          (Qπ.nonneg (u₁, u₂))
      simp [hQ1, hzero]
    · push_neg at hQ1
      have hP1 : 0 < PU₁.pmf u₁ := lt_of_le_of_ne (PU₁.nonneg u₁) fun h0 => hQ1.ne' (hQπ1_ac u₁ h0.symm)
      rw [if_neg (not_le.mpr hQ1), if_neg (not_le.mpr hQ1)]
      have hsplit : Qπ₁.pmf u₁ * log2 (Qπ₁.pmf u₁ / PU₁.pmf u₁) =
          ∑ u₂ : U₂, if Qπ.pmf (u₁, u₂) ≤ 0 then 0 else
            Qπ.pmf (u₁, u₂) * log2 (Qπ₁.pmf u₁ / PU₁.pmf u₁) := by
        have : ∀ u₂ : U₂, (if Qπ.pmf (u₁, u₂) ≤ 0 then 0 else Qπ.pmf (u₁, u₂) * log2 (Qπ₁.pmf u₁ / PU₁.pmf u₁)) =
            Qπ.pmf (u₁, u₂) * log2 (Qπ₁.pmf u₁ / PU₁.pmf u₁) := fun u₂ => by
          split_ifs with h
          · have : Qπ.pmf (u₁, u₂) = 0 := le_antisymm h (Qπ.nonneg _); simp [this]
          · rfl
        simp_rw [this, ← Finset.sum_mul]; rfl
      rw [hsplit, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u₂ _ => ?_
      split_ifs with hQ
      · simp
      · push_neg at hQ
        have hP : 0 < PU.pmf (u₁, u₂) := lt_of_le_of_ne (PU.nonneg _) fun h0 => hQ.ne' (hQπ_ac _ h0.symm)
        unfold log2
        rw [← mul_add, ← add_div, ← Real.log_mul (div_pos hQ1 hP1).ne'
            (div_pos (div_pos hQ hQ1) (div_pos hP hP1)).ne']
        congr 3
        field_simp [hQ1.ne', hP1.ne', hP.ne']
  -- Each conditional KL term is `≥ 0` (Gibbs inequality):
  have hcond_nn : ∀ u₁ : U₁, 0 ≤ if Qπ₁.pmf u₁ ≤ 0 then 0 else
      ∑ u₂ : U₂, if Qπ.pmf (u₁, u₂) ≤ 0 then 0 else
        Qπ.pmf (u₁, u₂) * log2 ((Qπ.pmf (u₁, u₂) / Qπ₁.pmf u₁) / (PU.pmf (u₁, u₂) / PU₁.pmf u₁)) := by
    intro u₁
    split_ifs with hQ1
    · exact le_rfl
    · push_neg at hQ1
      have hP1 : 0 < PU₁.pmf u₁ := lt_of_le_of_ne (PU₁.nonneg u₁) fun h0 => hQ1.ne' (hQπ1_ac u₁ h0.symm)
      let C₁ : ProbDist U₂ :=
        { pmf := fun u₂ => Qπ.pmf (u₁, u₂) / Qπ₁.pmf u₁
          nonneg := fun u₂ => div_nonneg (Qπ.nonneg _) hQ1.le
          sum_one := by rw [← Finset.sum_div]; exact div_self hQ1.ne' }
      let C₂ : ProbDist U₂ :=
        { pmf := fun u₂ => PU.pmf (u₁, u₂) / PU₁.pmf u₁
          nonneg := fun u₂ => div_nonneg (PU.nonneg _) hP1.le
          sum_one := by rw [← Finset.sum_div]; exact div_self hP1.ne' }
      have hac : AbsCont C₁ C₂ := fun u₂ hu₂ => by
        dsimp only [C₁, C₂] at hu₂ ⊢
        have hP0 : PU.pmf (u₁, u₂) = 0 := (div_eq_zero_iff.mp hu₂).resolve_right hP1.ne'
        simp [hQπ_ac (u₁, u₂) hP0]
      have hnn := mul_nonneg hQ1.le (klDivergence_nonneg C₁ C₂ hac)
      have heq : Qπ₁.pmf u₁ * klDivergence C₁ C₂ =
          ∑ u₂ : U₂, if Qπ.pmf (u₁, u₂) ≤ 0 then 0 else
            Qπ.pmf (u₁, u₂) * log2 ((Qπ.pmf (u₁, u₂) / Qπ₁.pmf u₁) / (PU.pmf (u₁, u₂) / PU₁.pmf u₁)) := by
        unfold klDivergence; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u₂ _ => ?_
        dsimp only [C₁, C₂]
        have hiff : Qπ.pmf (u₁, u₂) / Qπ₁.pmf u₁ ≤ 0 ↔ Qπ.pmf (u₁, u₂) ≤ 0 :=
          div_nonpos_iff.trans ⟨fun h => h.elim (fun h => by linarith) (fun h => h.1), fun h => Or.inr ⟨h, hQ1.le⟩⟩
        by_cases h2 : Qπ.pmf (u₁, u₂) ≤ 0
        · rw [if_pos (hiff.mpr h2), if_pos h2, mul_zero]
        · rw [if_neg (mt hiff.mp h2), if_neg h2, ← mul_assoc, mul_div_cancel₀ _ hQ1.ne']
      linarith
  -- Drop non-decisive `u₁` from the conditional sum!
  set m := (Qπ₁.map dec).pmf false
  have hm0 : 0 ≤ m := (Qπ₁.map dec).nonneg false
  have hm1 : m ≤ 1 := by
    have := (Qπ₁.map dec).sum_one
    rw [Fintype.sum_bool] at this
    linarith [(Qπ₁.map dec).nonneg true]
  have h1m : (Qπ₁.map dec).pmf true = 1 - m := by
    have := (Qπ₁.map dec).sum_one; rw [Fintype.sum_bool] at this; linarith
  have hcond_total : (1 - m) * B ≤ ∑ u₁ : U₁, if Qπ₁.pmf u₁ ≤ 0 then 0 else
      ∑ u₂ : U₂, if Qπ.pmf (u₁, u₂) ≤ 0 then 0 else
        Qπ.pmf (u₁, u₂) * log2 ((Qπ.pmf (u₁, u₂) / Qπ₁.pmf u₁) / (PU.pmf (u₁, u₂) / PU₁.pmf u₁)) := by
    have h1m_sum : 1 - m = ∑ u₁ : U₁, if dec u₁ = true then Qπ₁.pmf u₁ else 0 := by
      rw [← h1m]; unfold ProbDist.map; dsimp only; convert rfl
    rw [h1m_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun u₁ _ => ?_
    by_cases hd : dec u₁ = true
    · rw [if_pos hd]
      have hdec_u₁ : 1 - α ≤ |btPosteriorA Q u₁| := of_decide_eq_true hd
      by_cases hQ1 : Qπ₁.pmf u₁ ≤ 0
      · have hQ1_0 : Qπ₁.pmf u₁ = 0 := le_antisymm hQ1 (Qπ₁.nonneg u₁)
        rw [if_pos hQ1, hQ1_0, zero_mul]
      · push_neg at hQ1
        rw [if_neg (not_le.mpr hQ1)]
        exact hcond_lb u₁ hdec_u₁ hQ1
    · rw [if_neg hd, zero_mul]
      exact hcond_nn u₁
  -- Bound `KL(Qπ₁ || PU₁) ≥ max(0, m K - 1)` via Markov's inequality on `PU₁(dec = false)`!
  set q := (PU₁.map dec).pmf false
  have hq_le : q ≤ δ₁ / (p * α) := by
    -- Markov: `α * PU₁(1 - |a| > α) ≤ E[1 - |a|] ≤ δ₁ / p`
    have hmarkov : α * q ≤ ∑ u₁ : U₁, (margU₁ Q).pmf u₁ * (1 - |btPosteriorA Q u₁|) := by
      dsimp only [q]; unfold ProbDist.map; dsimp only
      rw [hPU₁_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun u₁ _ => ?_
      split_ifs with hd
      · have hlt : |btPosteriorA Q u₁| < 1 - α := by
          have : ¬ (1 - α ≤ |btPosteriorA Q u₁|) := of_decide_eq_false hd
          linarith
        nlinarith [(margU₁ Q).nonneg u₁]
      · rw [mul_zero]
        exact mul_nonneg ((margU₁ Q).nonneg u₁) (by linarith [abs_le.mpr (btPosteriorA_mem_Icc Q u₁)])
    have hl1 := (l1_concentration hp0 hp1 Q hmarg hmk1 hmk2).1
    rw [le_div_iff₀ (mul_pos hp0 hα0)]
    have h2 : α * q ≤ δ₁ / p := le_trans hmarkov hl1
    rw [le_div_iff₀ hp0] at h2
    linarith
  have hKL1_ge : max 0 (m * K - 1) ≤ klDivergence Qπ₁ PU₁ := by
    have hdp := klDivergence_map_le dec Qπ₁ PU₁ hQπ1_ac
    -- Express `Qπ₁.map dec` and `PU₁.map dec` as `Bern(m)` and `Bern(q)` (up to `Bool.not`)
    have hq_lt1 : δ₁ / (p * α) < 1 := by
      have hK1 : 1 < K := lt_of_le_of_lt (le_max_left 1 B) hK
      have hgt1 : 1 < p * α / δ₁ := by
        unfold K log2 at hK1
        have : 0 < Real.log (p * α / δ₁) := by rw [lt_div_iff₀ hlog2] at hK1; linarith
        exact (Real.log_pos_iff (div_nonneg (mul_nonneg hp0.le hα0.le) hδ1_pos.le)).mp this
      rw [div_lt_one (mul_pos hp0 hα0)]
      exact (one_lt_div hδ1_pos).mp hgt1
    have hq0 : 0 ≤ q := (PU₁.map dec).nonneg false
    have hq1 : q < 1 := lt_of_le_of_lt hq_le hq_lt1
    by_cases hq_pos : 0 < q
    · have hbern := kl_bernoulli_ge_max hm0 hm1 hq_pos hq1
      have hmap_eq : klDivergence (Qπ₁.map dec) (PU₁.map dec) =
          klDivergence (ProbDist.bernoulli m hm0 hm1) (ProbDist.bernoulli q hq_pos.le hq1.le) := by
        unfold klDivergence ProbDist.bernoulli
        rw [Fintype.sum_bool, Fintype.sum_bool]
        have h1q : (PU₁.map dec).pmf true = 1 - q := by
          have := (PU₁.map dec).sum_one; rw [Fintype.sum_bool] at this; linarith
        simp only [h1m, h1q, ↓reduceIte, Bool.false_eq_true]
        ring
      have hlog_ge : K ≤ log2 (1 / q) := by
        unfold K log2
        refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hlog2.le
        rw [le_div_iff₀ hq_pos, div_mul_eq_mul_div, div_le_one hδ1_pos]
        have := (le_div_iff₀ (mul_pos hp0 hα0)).mp hq_le
        linarith
      have hmK : m * K - 1 ≤ m * log2 (1 / q) - 1 := by nlinarith
      exact le_trans (max_le_max le_rfl hmK) (le_trans hbern (by rw [← hmap_eq]; exact hdp))
    · -- `q = 0` forces `m = 0` by `Qπ₁ ≪ PU₁`!
      have hq_eq0 : q = 0 := le_antisymm (not_lt.mp hq_pos) hq0
      have hm_eq0 : m = 0 := by
        dsimp only [m]; unfold ProbDist.map; dsimp only
        refine Finset.sum_eq_zero fun u₁ _ => ?_
        split_ifs with hd
        · have hP0 : PU₁.pmf u₁ = 0 := by
            have hsum0 : ∑ v : U₁, (if dec v = false then PU₁.pmf v else 0) = 0 := by
              trans q
              · dsimp only [q]; unfold ProbDist.map; dsimp only
                exact Finset.sum_congr rfl fun v _ => by by_cases hv : dec v = false <;> simp [hv]
              · exact hq_eq0
            have := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => by
              split_ifs; exact PU₁.nonneg v; exact le_rfl)).mp hsum0 u₁ (Finset.mem_univ u₁)
            simpa [hd] using this
          exact hQπ1_ac u₁ hP0
        · rfl
      rw [hm_eq0, zero_mul, zero_sub, max_eq_left (by norm_num)]
      exact klDivergence_nonneg Qπ₁ PU₁ hQπ1_ac
  -- Piecewise-linear minimum: `max(0, m K - 1) + (1 - m) B ≥ (1 - 1 / K) B` when `K > max 1 B` and `B > 0`
  have hK_pos : 0 < K := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left 1 B) hK)
  have hKB : B < K := lt_of_le_of_lt (le_max_right 1 B) hK
  have hpw : (1 - 1 / K) * B ≤ max 0 (m * K - 1) + (1 - m) * B := by
    rcases le_total (m * K) 1 with hmk | hmk
    · have hm_le : m ≤ 1 / K := by rw [le_div_iff₀ hK_pos]; linarith
      have : (1 - 1 / K) * B ≤ (1 - m) * B := mul_le_mul_of_nonneg_right (by linarith) hB.le
      linarith [le_max_left (0 : ℝ) (m * K - 1)]
    · have hm_ge : 1 / K ≤ m := by rw [div_le_iff₀ hK_pos]; linarith
      have h1 : (1 - 1 / K) * B ≤ (m * K - 1) + (1 - m) * B := by
        have hdiff : (m * K - 1) + (1 - m) * B - (1 - 1 / K) * B = (K - B) * (m - 1 / K) := by
          field_simp [hK_pos.ne']; ring
        nlinarith
      linarith [le_max_right (0 : ℝ) (m * K - 1)]
  rw [hchain]
  linarith

set_option maxHeartbeats 1200000 in
/-- **Step 3 (Single-component asymptotic bound)**:
    For every `p ∈ (0, 1/2)` and `ε > 0`, there exists `δ₀ > 0` such that every single-letter
    BT component with MAP distortions `(δ₁, δ₂) ∈ [0, δ₀]²` satisfies
    `I(X₁, X₂; U₁, U₂) ≥ SLB(δ₁, δ₂) + (c_BT(p) - ε)(δ₁ + δ₂)`. -/
theorem single_comp_hires_lower {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 2 ∧
      ∀ {kU₁ kU₂ : ℕ} (Q : ProbDist (Bool × Bool × Fin kU₁ × Fin kU₂)),
        Q.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0.le (by linarith) →
        condMutualInfo (Q.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) = 0 →
        condMutualInfo (Q.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) = 0 →
        let P₁ := Q.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))
        let P₂ := Q.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))
        expectedMapErr P₁ ≤ δ₀ → expectedMapErr P₂ ≤ δ₀ →
        slb p (expectedMapErr P₁) (expectedMapErr P₂) +
          (cBT p - ε) * (expectedMapErr P₁ + expectedMapErr P₂) ≤
          mutualInfo (Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))) := by
  have hcpos : 0 < cBT p := cBT_pos hp0 hp1
  by_cases hε_big : cBT p ≤ ε
  · refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
    intro kU₁ kU₂ Q hmarg _ _ P₁ P₂ _ _
    let Q3 := Q.map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))
    have hmarg3 : Q3.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0.le (by linarith) := by
      dsimp only [Q3]; rw [map_comp_eq]; exact hmarg
    have hfs := sum_rate_fano_slack_lower hp0.le (by linarith) Q3 hmarg3
    have hP1 : Q3.map (fun t => (t.1, t.2.2)) = P₁ := by dsimp only [Q3, P₁]; rw [map_comp_eq]; rfl
    have hP2 : Q3.map (fun t => (t.2.1, t.2.2)) = P₂ := by dsimp only [Q3, P₂]; rw [map_comp_eq]; rfl
    have hmi : Q3.map (fun t => ((t.1, t.2.1), t.2.2)) = Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2))) := by
      dsimp only [Q3]; rw [map_comp_eq]; rfl
    rw [hP1, hP2, hmi] at hfs
    have hnn : (cBT p - ε) * (expectedMapErr P₁ + expectedMapErr P₂) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (add_nonneg (expectedMapErr_mem_Icc P₁).1 (expectedMapErr_mem_Icc P₂).1)
    linarith [sizeBiasedKL_nonneg P₁, sizeBiasedKL_nonneg P₂, condMutualInfo_nonneg Q3]
  push_neg at hε_big
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set Cp := 2 * log2 ((1 - p) / p) + (1 - 2 * p) / (p * Real.log 2)
  have hCp_pos : 0 < Cp := by
    dsimp only [Cp]
    have hL : 0 < log2 ((1 - p) / p) := by
      unfold log2; refine div_pos (Real.log_pos ?_) hlog2; rw [one_lt_div hp0]; linarith
    have : 0 < (1 - 2 * p) / (p * Real.log 2) := div_pos (by linarith) (mul_pos hp0 hlog2)
    linarith
  -- Choose `δ₀ > 0` small enough so that with `α = √δ`:
  -- 1. `√δ₀ ≤ 2 p` (i.e. `δ₀ ≤ 4 p²`)
  -- 2. `(ρ √δ₀) / (2 p ln 2) ≤ ε / 4`
  -- 3. `(Cp / p) δ₀ ≤ ε / 4`
  -- 4. `K = log₂(p / √δ) ≥ log₂(p / √δ₀) > max (max 1 (cBT p)) (2 * cBT p / ε)`
  set Ktarget := max (max 1 (cBT p)) (2 * cBT p / ε) + 1
  have hKt_pos : 0 < Ktarget := by
    have : (1 : ℝ) ≤ max (max 1 (cBT p)) (2 * cBT p / ε) := le_trans (le_max_left _ _) (le_max_left _ _)
    linarith
  set δ_a := (2 * p) ^ 2
  set δ_b := (ε * p * Real.log 2 / (2 * rho p)) ^ 2
  set δ_c := ε * p / (4 * Cp)
  set δ_d := (p / (2 : ℝ) ^ Ktarget) ^ 2
  set δ₀ := min (1 / 4) (min δ_a (min δ_b (min δ_c δ_d)))
  have hρpos : 0 < rho p := by unfold rho; linarith
  have hδ₀_pos : 0 < δ₀ := by
    have ha : 0 < δ_a := by positivity
    have hb : 0 < δ_b := by positivity
    have hc : 0 < δ_c := by positivity
    have hd : 0 < δ_d := by positivity
    exact lt_min (by norm_num) (lt_min ha (lt_min hb (lt_min hc hd)))
  have hδ₀_lt : δ₀ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨δ₀, hδ₀_pos, hδ₀_lt, ?_⟩
  intro kU₁ kU₂ Q hmarg hmk1 hmk2 P₁ P₂ hδ1_le hδ2_le
  -- Helper for one coordinate: `sizeBiasedKL P₁ ≥ (cBT p - ε) * δ₁`
  have hcoord : ∀ {m₁ m₂ : ℕ}
      (Q' : ProbDist (Bool × Bool × Fin m₁ × Fin m₂)),
      Q'.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0.le (by linarith) →
      condMutualInfo (Q'.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) = 0 →
      condMutualInfo (Q'.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) = 0 →
      expectedMapErr (Q'.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) ≤ δ₀ →
      expectedMapErr (Q'.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))) ≤ δ₀ →
      (cBT p - ε) * expectedMapErr (Q'.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) ≤
        sizeBiasedKL (Q'.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) := by
    intro m₁ m₂ Q' hmarg' hmk1' hmk2' hd1' hd2'
    set P₁' := Q'.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))
    set d₁ := expectedMapErr P₁'
    set d₂ := expectedMapErr (Q'.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2))))
    unfold sizeBiasedKL
    split_ifs with hd1_pos
    · set α := Real.sqrt d₁
      have hα0 : 0 < α := Real.sqrt_pos.mpr hd1_pos
      have hδ_a : d₁ ≤ δ_a := le_trans hd1' (le_trans (min_le_right _ _) (min_le_left _ _))
      have hα1 : α ≤ 2 * p := by
        rw [← Real.sqrt_sq (show 0 ≤ 2 * p by linarith)]; exact Real.sqrt_le_sqrt hδ_a
      have hδ_b : d₁ ≤ δ_b := le_trans hd1' (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      have hα_b : α ≤ ε * p * Real.log 2 / (2 * rho p) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ ε * p * Real.log 2 / (2 * rho p))]
        exact Real.sqrt_le_sqrt hδ_b
      have hterm1 : rho p * α / (2 * p * Real.log 2) ≤ ε / 4 := by
        rw [div_le_iff₀ (by positivity)]
        have := (le_div_iff₀ (by positivity : 0 < 2 * rho p)).mp hα_b
        linarith
      have hδ_c : d₂ ≤ δ_c := le_trans hd2' (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
      have hterm2 : (Cp / p) * d₂ ≤ ε / 4 := by
        have := mul_le_mul_of_nonneg_left hδ_c (div_nonneg hCp_pos.le hp0.le)
        dsimp only [δ_c] at this
        have heq : Cp / p * (ε * p / (4 * Cp)) = ε / 4 := by field_simp [hp0.ne', hCp_pos.ne']
        linarith
      set B := cBT p - rho p * α / (2 * p * Real.log 2) - (Cp / p) * d₂
      have hB_ge : cBT p - ε / 2 ≤ B := by dsimp only [B]; linarith
      have hB_pos : 0 < B := by linarith
      have hB_le : B ≤ cBT p := by
        dsimp only [B]
        have : 0 ≤ rho p * α / (2 * p * Real.log 2) := by positivity
        have : 0 ≤ (Cp / p) * d₂ := mul_nonneg (div_nonneg hCp_pos.le hp0.le) (expectedMapErr_mem_Icc _).1
        linarith
      have hδ_d : d₁ ≤ δ_d := le_trans hd1' (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
      have hα_d : α ≤ p / (2 : ℝ) ^ Ktarget := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ p / (2 : ℝ) ^ Ktarget)]
        exact Real.sqrt_le_sqrt hδ_d
      set K := log2 (p * α / d₁)
      have hK_ge : Ktarget ≤ K := by
        have hrat : (2 : ℝ) ^ Ktarget ≤ p * α / d₁ := by
          have hd1_sq : d₁ = α * α := (Real.mul_self_sqrt hd1_pos.le).symm
          rw [hd1_sq, mul_div_mul_right _ _ hα0.ne', le_div_iff₀ hα0]
          have := (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ Ktarget)).mp hα_d
          linarith
        unfold K log2
        rw [le_div_iff₀ hlog2]
        calc Ktarget * Real.log 2 = Real.log ((2 : ℝ) ^ Ktarget) := (Real.log_rpow (by norm_num) _).symm
          _ ≤ Real.log (p * α / d₁) := Real.log_le_log (by positivity) hrat
      have hK_gt : max 1 B < K := by
        have h1 : max 1 B ≤ max 1 (cBT p) := max_le_max le_rfl hB_le
        have h2 : max 1 (cBT p) < Ktarget := by dsimp only [Ktarget]; linarith [le_max_left (max 1 (cBT p)) (2 * cBT p / ε)]
        linarith
      have hkl := single_comp_kl_lower hp0 hp1 Q' hmarg' hmk1' hmk2' hα0 hα1 hd1_pos hK_gt hB_pos
      have hK_pos : 0 < K := lt_of_lt_of_le hKt_pos hK_ge
      have hB_div_K : B / K ≤ ε / 2 := by
        rw [div_le_iff₀ hK_pos]
        have hK_ge2 : 2 * cBT p / ε ≤ K := by
          have : 2 * cBT p / ε ≤ Ktarget := by dsimp only [Ktarget]; linarith [le_max_right (max 1 (cBT p)) (2 * cBT p / ε)]
          linarith
        have := (div_le_iff₀ hε).mp hK_ge2
        linarith
      have h1K : cBT p - ε ≤ (1 - 1 / K) * B := by
        rw [sub_mul, one_mul, one_div_mul_eq_div]; linarith
      exact mul_le_mul_of_nonneg_right (le_trans h1K hkl) hd1_pos.le |>.trans_eq (mul_comm _ _)
    · have hd1_0 : d₁ = 0 := le_antisymm (not_lt.mp hd1_pos) (expectedMapErr_mem_Icc P₁').1
      rw [hd1_0, mul_zero]
  -- Apply `hcoord` to `Q` and to its swapped version `Q_swap`!
  have h1 := hcoord Q hmarg hmk1 hmk2 hδ1_le hδ2_le
  let Qswap : ProbDist (Bool × Bool × Fin kU₂ × Fin kU₁) :=
    Q.map (fun t => (t.2.1, t.1, t.2.2.2, t.2.2.1))
  have hmarg_swap : Qswap.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0.le (by linarith) := by
    dsimp only [Qswap]; rw [map_comp_eq]
    have : Q.map (fun t => (t.2.1, t.1)) = (dsbsDist p hp0.le (by linarith)).map Prod.swap := by
      rw [← hmarg, map_comp_eq]; rfl
    rw [show ((fun t : Bool × Bool × Fin kU₂ × Fin kU₁ => (t.1, t.2.1)) ∘
        fun t : Bool × Bool × Fin kU₁ × Fin kU₂ => (t.2.1, t.1, t.2.2.2, t.2.2.1)) =
        (fun t => (t.2.1, t.1)) from rfl, this]
    refine probDist_ext fun xy => ?_
    cases xy with | mk x₁ x₂ => cases x₁ <;> cases x₂ <;> simp [ProbDist.map, dsbsDist, Fintype.sum_prod_type]
  have hmk1_swap : condMutualInfo (Qswap.map (fun t => (t.2.2.1, (t.2.1, t.2.2.2), t.1))) = 0 := by
    dsimp only [Qswap]; rw [map_comp_eq]; exact hmk2
  have hmk2_swap : condMutualInfo (Qswap.map (fun t => (t.2.2.2, (t.1, t.2.2.1), t.2.1))) = 0 := by
    dsimp only [Qswap]; rw [map_comp_eq]; exact hmk1
  -- Relate `P₁(Qswap)` to `P₂(Q)` via `Prod.swap` on `U₁ × U₂`
  have hswap_dist : ∀ (P : ProbDist (Bool × (Fin kU₁ × Fin kU₂))),
      expectedMapErr (P.map (fun t => (t.1, t.2.swap))) = expectedMapErr P ∧
      sizeBiasedKL (P.map (fun t => (t.1, t.2.swap))) = sizeBiasedKL P := by
    intro P
    let e : (Fin kU₁ × Fin kU₂) ≃ (Fin kU₂ × Fin kU₁) := Equiv.prodComm _ _
    let eB : (Bool × (Fin kU₁ × Fin kU₂)) ≃ (Bool × (Fin kU₂ × Fin kU₁)) := Equiv.prodCongr (Equiv.refl Bool) e
    have hpmf : ∀ b u, (P.map (fun t => (t.1, t.2.swap))).pmf (b, u) = P.pmf (b, u.swap) := by
      intro b u; classical
      change (P.map eB).pmf (b, u) = P.pmf (eB.symm (b, u))
      unfold ProbDist.map; dsimp only
      rw [Finset.sum_eq_single (eB.symm (b, u))]
      · simp
      · intro a _ hne
        have : eB a ≠ (b, u) := fun h => hne (eB.symm_apply_eq.mpr h.symm).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsnd : ∀ u, (P.map (fun t => (t.1, t.2.swap))).snd.pmf u = P.snd.pmf u.swap := fun u => by
      unfold ProbDist.snd; simp [Fintype.sum_bool, hpmf]
    have herr : ∀ u, condMapErr (P.map (fun t => (t.1, t.2.swap))) u = condMapErr P u.swap := fun u => by
      unfold condMapErr; simp [hsnd, hpmf]
    have hexp : expectedMapErr (P.map (fun t => (t.1, t.2.swap))) = expectedMapErr P := by
      unfold expectedMapErr
      simp_rw [hsnd, herr]
      exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    refine ⟨hexp, ?_⟩
    unfold sizeBiasedKL
    simp only [hexp]
    split_ifs with hD
    · congr 1
      unfold klDivergence errorTiltedDist
      simp_rw [hsnd, herr, hexp]
      exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    · rfl
  have hP1swap : Qswap.map (fun t => (t.1, (t.2.2.1, t.2.2.2))) = P₂.map (fun t => (t.1, t.2.swap)) := by
    dsimp only [Qswap, P₂]; rw [map_comp_eq, map_comp_eq]; rfl
  have hP2swap : Qswap.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2))) = P₁.map (fun t => (t.1, t.2.swap)) := by
    dsimp only [Qswap, P₁]; rw [map_comp_eq, map_comp_eq]; rfl
  have h2 := hcoord Qswap hmarg_swap hmk1_swap hmk2_swap
    (by rw [hP1swap, (hswap_dist P₂).1]; exact hδ2_le)
    (by rw [hP2swap, (hswap_dist P₁).1]; exact hδ1_le)
  rw [hP1swap, (hswap_dist P₂).1, (hswap_dist P₂).2] at h2
  -- Combine with Theorem 1(3a) (`sum_rate_fano_slack_lower`)!
  let Q3 := Q.map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))
  have hmarg3 : Q3.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0.le (by linarith) := by
    dsimp only [Q3]; rw [map_comp_eq]; exact hmarg
  have hfs := sum_rate_fano_slack_lower hp0.le (by linarith) Q3 hmarg3
  have hQ3_P1 : Q3.map (fun t => (t.1, t.2.2)) = P₁ := by dsimp only [Q3, P₁]; rw [map_comp_eq]; rfl
  have hQ3_P2 : Q3.map (fun t => (t.2.1, t.2.2)) = P₂ := by dsimp only [Q3, P₂]; rw [map_comp_eq]; rfl
  have hQ3_mi : Q3.map (fun t => ((t.1, t.2.1), t.2.2)) = Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2))) := by
    dsimp only [Q3]; rw [map_comp_eq]; rfl
  rw [hQ3_P1, hQ3_P2, hQ3_mi] at hfs
  linarith [condMutualInfo_nonneg Q3]

set_option maxHeartbeats 600000 in
/-- **Theorem 2(2)** (Matching high-resolution asymptotic lower bound over arbitrary alphabets and
    time-sharing closure): For every `p ∈ (0, 1/2)` and `ε > 0`, there exists `D₀ > 0` such that
    for all `(D₁, D₂) ∈ [0, D₀]²`,
    `SLB(D₁, D₂) + (c_BT(p) - ε)(D₁ + D₂) ≤ R_sum^{BT}(D₁, D₂)`. -/
theorem hires_bt_lower {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ : ℝ, 0 < D₀ ∧ D₀ ≤ 1 / 2 ∧
      ∀ D₁ D₂ : ℝ, 0 ≤ D₁ → D₁ ≤ D₀ → 0 ≤ D₂ → D₂ ≤ D₀ →
        slb p D₁ D₂ + (cBT p - ε) * (D₁ + D₂) ≤ minSumRateBT p hp0.le (by linarith) D₁ D₂ := by
  have hcpos : 0 < cBT p := cBT_pos hp0 hp1
  -- WLOG `ε < cBT p` (if `cBT p ≤ ε`, replace `ε` by `cBT p / 2`? Even simpler: use `min ε (cBT p / 2)`!)
  set ε' := min ε (cBT p / 2)
  have hε'_pos : 0 < ε' := lt_min hε (half_pos hcpos)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_lt : ε' < cBT p := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hcpos)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt, hsingle⟩ := single_comp_hires_lower hp0 hp1 hε'_pos
  -- Choose `D₀'` as in Step 4 of `main.tex`:
  -- `D₀' < min (δ₀ / 2) (1 / (1 + 2^(cBT p)))` and `(1/2) log₂((1 - D₀') / D₀') - 1 / δ₀ ≥ 2 cBT p`.
  set E := 2 * (2 * cBT p + 1 / δ₀)
  have hE_pos : 0 < E := by positivity
  set D₀' := min (δ₀ / 4) (min (1 / (2 * (1 + (2 : ℝ) ^ (cBT p)))) (1 / (1 + (2 : ℝ) ^ E)))
  have hD₀'_pos : 0 < D₀' := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hD₀'_lt1 : D₀' < δ₀ / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hD₀'_lt2 : D₀' < 1 / (1 + (2 : ℝ) ^ (cBT p)) := by
    have h1 : D₀' ≤ 1 / (2 * (1 + (2 : ℝ) ^ (cBT p))) :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have hpos : 0 < 1 + (2 : ℝ) ^ (cBT p) := by positivity
    have hlt : 1 / (2 * (1 + (2 : ℝ) ^ (cBT p))) < 1 / (1 + (2 : ℝ) ^ (cBT p)) := by
      rw [div_lt_div_iff₀ (by positivity) hpos]; linarith
    linarith
  have hD₀'_le3 : D₀' ≤ 1 / (1 + (2 : ℝ) ^ E) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hD₀'_lt_half : D₀' < 1 / 2 := by
    have : 1 < (2 : ℝ) ^ (cBT p) := Real.one_lt_rpow one_lt_two hcpos
    have : 1 / (1 + (2 : ℝ) ^ (cBT p)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hslope_D₀' : 2 * cBT p ≤ (1 / 2) * log2 ((1 - D₀') / D₀') - 1 / δ₀ := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hrat : (2 : ℝ) ^ E ≤ (1 - D₀') / D₀' := by
      rw [le_div_iff₀ hD₀'_pos]
      have := (le_div_iff₀ (by positivity : 0 < 1 + (2 : ℝ) ^ E)).mp hD₀'_le3
      linarith
    have hlog : E ≤ log2 ((1 - D₀') / D₀') := by
      unfold log2
      rw [le_div_iff₀ hlog2]
      calc E * Real.log 2 = Real.log ((2 : ℝ) ^ E) := (Real.log_rpow (by norm_num) _).symm
        _ ≤ Real.log ((1 - D₀') / D₀') := Real.log_le_log (by positivity) hrat
    dsimp only [E] at hlog; linarith
  -- Monotonicity of `x ↦ -h(x) + (c_BT(p) - ε') x` on `[0, D₀']`:
  have hanti : AntitoneOn (fun x => -binaryEntropy x + (cBT p - ε') * x) (Icc 0 D₀') := by
    -- Show `h(y) - h(x) ≥ (cBT p - ε')(y - x)` for `0 ≤ x ≤ y ≤ D₀'`, using concavity / tangent at `y`!
    -- Actually `h(y) - h(x) ≥ (y - x) * log₂((1 - y) / y)` by `binaryEntropy_le_tangent_bits`!
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    have hy_pos : 0 < y := lt_of_le_of_lt hx.1 hlt
    have hy_lt1 : y < 1 := lt_trans (lt_of_le_of_lt hy.2 hD₀'_lt_half) (by norm_num)
    have htan := binaryEntropy_le_tangent_bits hy_pos hy_lt1 hx.1 (by linarith [hx.2, hD₀'_lt_half])
    -- `h(x) ≤ h(y) + (x - y) log₂((1 - y)/y)`, so `h(y) - h(x) ≥ (y - x) log₂((1 - y)/y)`
    have hlog_ge : cBT p ≤ log2 ((1 - y) / y) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hrat : (2 : ℝ) ^ (cBT p) ≤ (1 - y) / y := by
        rw [le_div_iff₀ hy_pos]
        have hy_lt : y < 1 / (1 + (2 : ℝ) ^ (cBT p)) := lt_of_le_of_lt hy.2 hD₀'_lt2
        have := (lt_div_iff₀ (by positivity : 0 < 1 + (2 : ℝ) ^ (cBT p))).mp hy_lt
        linarith
      unfold log2; rw [le_div_iff₀ hlog2]
      calc cBT p * Real.log 2 = Real.log ((2 : ℝ) ^ (cBT p)) := (Real.log_rpow (by norm_num) _).symm
        _ ≤ Real.log ((1 - y) / y) := Real.log_le_log (by positivity) hrat
    have : (cBT p - ε') * (y - x) ≤ (y - x) * log2 ((1 - y) / y) := by nlinarith
    linarith
  -- Step 4 core: any convex combination of BT points with `∑ w δ_j ≤ D̂_j ≤ D₀'` satisfies the bound!
  have hconv_bound : ∀ (m : ℕ) (w r₁ r₂ δ₁ δ₂ : Fin m → ℝ) (Dhat₁ Dhat₂ : ℝ),
      (∀ i, 0 ≤ w i) → (∑ i : Fin m, w i = 1) →
      (∀ i, (r₁ i, r₂ i) ∈ bergerTungInnerBound (dsbsDist p hp0.le (by linarith)) binHamming binHamming (δ₁ i) (δ₂ i)) →
      (∑ i : Fin m, w i * δ₁ i) ≤ Dhat₁ → Dhat₁ ≤ D₀' →
      (∑ i : Fin m, w i * δ₂ i) ≤ Dhat₂ → Dhat₂ ≤ D₀' →
      slb p Dhat₁ Dhat₂ + (cBT p - ε') * (Dhat₁ + Dhat₂) ≤
        ∑ i : Fin m, w i * (r₁ i + r₂ i) := by
    intro m w r₁ r₂ δ₁ δ₂ Dhat₁ Dhat₂ hw0 hw1 hmem hδ1_hat hDhat1 hδ2_hat hDhat2
    -- Extract MAP distortions `δ̃₁ i ≤ δ₁ i`, `δ̃₂ i ≤ δ₂ i` for each `i : Fin m`
    have hex : ∀ i : Fin m, ∃ (d1 d2 : ℝ),
        0 ≤ d1 ∧ d1 ≤ 1 / 2 ∧ d1 ≤ δ₁ i ∧
        0 ≤ d2 ∧ d2 ≤ 1 / 2 ∧ d2 ≤ δ₂ i ∧
        slb p d1 d2 ≤ r₁ i + r₂ i ∧
        (d1 ≤ δ₀ → d2 ≤ δ₀ → slb p d1 d2 + (cBT p - ε') * (d1 + d2) ≤ r₁ i + r₂ i) := by
      intro i
      obtain ⟨-, -, kU₁, kU₂, Q, g₁, g₂, hmarg, hmk1, hmk2, hd1, hd2, -, -, hsum⟩ := hmem i
      let P₁ := Q.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))
      let P₂ := Q.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2)))
      have hd1_le : expectedMapErr P₁ ≤ δ₁ i := by
        have h := expectedMapErr_le_decoder P₁ g₁
        have heq : ∑ xu : Bool × (Fin kU₁ × Fin kU₂), P₁.pmf xu * binHamming.dist xu.1 (g₁ xu.2) =
            ∑ t, Q.pmf t * binHamming.dist t.1 (g₁ (t.2.2.1, t.2.2.2)) := by
          dsimp only [P₁]
          rw [← sum_pmf_mul_comp Q (fun t => (t.1, (t.2.2.1, t.2.2.2))) (fun xu => binHamming.dist xu.1 (g₁ xu.2))]
        linarith
      have hd2_le : expectedMapErr P₂ ≤ δ₂ i := by
        have h := expectedMapErr_le_decoder P₂ g₂
        have heq : ∑ xu : Bool × (Fin kU₁ × Fin kU₂), P₂.pmf xu * binHamming.dist xu.1 (g₂ xu.2) =
            ∑ t, Q.pmf t * binHamming.dist t.2.1 (g₂ (t.2.2.1, t.2.2.2)) := by
          dsimp only [P₂]
          rw [← sum_pmf_mul_comp Q (fun t => (t.2.1, (t.2.2.1, t.2.2.2))) (fun xu => binHamming.dist xu.1 (g₂ xu.2))]
        linarith
      let Q3 := Q.map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))
      have hmarg3 : Q3.map (fun t => (t.1, t.2.1)) = dsbsDist p hp0.le (by linarith) := by
        dsimp only [Q3]; rw [map_comp_eq]; exact hmarg
      have hfs := sum_rate_fano_slack_lower hp0.le (by linarith) Q3 hmarg3
      have hQ3_P1 : Q3.map (fun t => (t.1, t.2.2)) = P₁ := by dsimp only [Q3, P₁]; rw [map_comp_eq]; rfl
      have hQ3_P2 : Q3.map (fun t => (t.2.1, t.2.2)) = P₂ := by dsimp only [Q3, P₂]; rw [map_comp_eq]; rfl
      have hQ3_mi : Q3.map (fun t => ((t.1, t.2.1), t.2.2)) = Q.map (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2))) := by
        dsimp only [Q3]; rw [map_comp_eq]; rfl
      rw [hQ3_P1, hQ3_P2, hQ3_mi] at hfs
      refine ⟨expectedMapErr P₁, expectedMapErr P₂,
        (expectedMapErr_mem_Icc P₁).1, (expectedMapErr_mem_Icc P₁).2, hd1_le,
        (expectedMapErr_mem_Icc P₂).1, (expectedMapErr_mem_Icc P₂).2, hd2_le,
        by linarith [sizeBiasedKL_nonneg P₁, sizeBiasedKL_nonneg P₂, condMutualInfo_nonneg Q3],
        fun h1 h2 => le_trans (hsingle Q hmarg hmk1 hmk2 h1 h2) hsum⟩
    choose d1 d2 hd1_0 hd1_h hd1_le hd2_0 hd2_h hd2_le hslb_i hsmall_i using hex
    set Dtil1 := ∑ i : Fin m, w i * d1 i
    set Dtil2 := ∑ i : Fin m, w i * d2 i
    have hDtil1_0 : 0 ≤ Dtil1 := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hd1_0 i)
    have hDtil2_0 : 0 ≤ Dtil2 := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hd2_0 i)
    have hDtil1_le : Dtil1 ≤ Dhat₁ := le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hd1_le i) (hw0 i)) hδ1_hat
    have hDtil2_le : Dtil2 ≤ Dhat₂ := le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hd2_le i) (hw0 i)) hδ2_hat
    -- Tangent-line Jensen excess `Δ_j(x) = h(Dtil_j) + h'(Dtil_j)(x - Dtil_j) - h(x) ≥ 0`
    let Δ : ℝ → ℝ → ℝ := fun Dtil x =>
      if Dtil = 0 then 0 else binaryEntropy Dtil + log2 ((1 - Dtil) / Dtil) * (x - Dtil) - binaryEntropy x
    have hΔ_nn : ∀ Dtil x, 0 ≤ Dtil → Dtil ≤ D₀' → 0 ≤ x → x ≤ 1 / 2 → 0 ≤ Δ Dtil x := by
      intro Dtil x hD0 hD' hx0 hx1
      dsimp only [Δ]
      split_ifs with h0
      · exact le_rfl
      · have hDpos : 0 < Dtil := lt_of_le_of_ne hD0 (Ne.symm h0)
        have hD1 : Dtil < 1 := lt_trans (lt_of_le_of_lt hD' hD₀'_lt_half) (by norm_num)
        have htan := binaryEntropy_le_tangent_bits hDpos hD1 hx0 (by linarith)
        linarith
    have hΔ_sum : ∀ (d : Fin m → ℝ) (Dtil : ℝ),
        Dtil = ∑ i : Fin m, w i * d i →
        (∀ i, 0 ≤ d i ∧ d i ≤ 1 / 2) →
        ∑ i : Fin m, w i * (binaryEntropy Dtil - binaryEntropy (d i)) =
          ∑ i : Fin m, w i * Δ Dtil (d i) := by
      intro d Dtil hDtil hd
      dsimp only [Δ]
      split_ifs with h0
      · subst h0
        have hzero : ∀ i : Fin m, w i * (binaryEntropy 0 - binaryEntropy (d i)) = 0 := by
          intro i
          have hwd0 : w i * d i = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hw0 j) (hd j).1)).mp hDtil.symm i (Finset.mem_univ i)
          rcases mul_eq_zero.mp hwd0 with hw | hdi
          · simp [hw]
          · simp [hdi]
        simp [hzero]
      · have hexp : ∀ i : Fin m, w i * (binaryEntropy Dtil + log2 ((1 - Dtil) / Dtil) * (d i - Dtil) - binaryEntropy (d i)) =
            w i * (binaryEntropy Dtil - binaryEntropy (d i)) +
              log2 ((1 - Dtil) / Dtil) * (w i * d i - w i * Dtil) := fun _ => by ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
          ← Finset.sum_mul, hw1, one_mul, ← hDtil, sub_self, mul_zero, add_zero]
    have hΔ_large : ∀ (Dtil x : ℝ), 0 < Dtil → Dtil ≤ D₀' → δ₀ < x → x ≤ 1 / 2 →
        2 * cBT p * x ≤ Δ Dtil x := by
      intro Dtil x hDpos hD' hx hx1
      dsimp only [Δ]
      rw [if_neg hDpos.ne']
      have hD1 : Dtil < 1 := lt_trans (lt_of_le_of_lt hD' hD₀'_lt_half) (by norm_num)
      have hlog_ge : log2 ((1 - D₀') / D₀') ≤ log2 ((1 - Dtil) / Dtil) := by
        unfold log2
        refine div_le_div_of_nonneg_right (Real.log_le_log (div_pos (by linarith) hD₀'_pos) ?_) (Real.log_pos one_lt_two).le
        rw [div_le_div_iff₀ hD₀'_pos hDpos]; nlinarith
      have hxd : x / 2 ≤ x - Dtil := by linarith
      have hlog_pos : 0 < log2 ((1 - D₀') / D₀') := by
        have h1 : (1 : ℝ) < (1 - D₀') / D₀' := by rw [one_lt_div hD₀'_pos]; linarith
        exact div_pos (Real.log_pos h1) (Real.log_pos one_lt_two)
      have hbinD : 0 ≤ binaryEntropy Dtil := binaryEntropy_nonneg hDpos.le hD1.le
      have hbinx : binaryEntropy x ≤ 1 := binaryEntropy_le_one (by linarith) (by linarith)
      have h1 : (1 / 2) * log2 ((1 - D₀') / D₀') * x - 1 ≤ Δ Dtil x := by
        dsimp only [Δ]; rw [if_neg hDpos.ne']
        have : (1 / 2) * log2 ((1 - D₀') / D₀') * x ≤ log2 ((1 - Dtil) / Dtil) * (x - Dtil) := by
          nlinarith
        linarith
      have h2 : 1 ≤ x / δ₀ := by rw [one_le_div hδ₀_pos]; linarith
      have h3 : 2 * cBT p * x ≤ (1 / 2) * log2 ((1 - D₀') / D₀') * x - x / δ₀ := by
        have hmul := mul_le_mul_of_nonneg_right hslope_D₀' (by linarith : 0 ≤ x)
        have hdiv : (1 / δ₀) * x = x / δ₀ := by ring
        linarith
      dsimp only [Δ] at h1; rw [if_neg hDpos.ne'] at h1
      linarith
    -- Pointwise bound for every `i : Fin m`:
    have hpt_i : ∀ i : Fin m, w i * ((cBT p - ε') * (d1 i + d2 i)) ≤
        w i * (r₁ i + r₂ i - slb p (d1 i) (d2 i) + Δ Dtil1 (d1 i) + Δ Dtil2 (d2 i)) := by
      intro i
      rcases (hw0 i).eq_or_lt with hwi0 | hwi_pos
      · simp [← hwi0]
      refine mul_le_mul_of_nonneg_left ?_ hwi_pos.le
      by_cases hS : d1 i ≤ δ₀ ∧ d2 i ≤ δ₀
      · have hs := hsmall_i i hS.1 hS.2
        have hΔ1 := hΔ_nn Dtil1 (d1 i) hDtil1_0 (le_trans hDtil1_le hDhat1) (hd1_0 i) (hd1_h i)
        have hΔ2 := hΔ_nn Dtil2 (d2 i) hDtil2_0 (le_trans hDtil2_le hDhat2) (hd2_0 i) (hd2_h i)
        linarith
      · have hΔ1_nn := hΔ_nn Dtil1 (d1 i) hDtil1_0 (le_trans hDtil1_le hDhat1) (hd1_0 i) (hd1_h i)
        have hΔ2_nn := hΔ_nn Dtil2 (d2 i) hDtil2_0 (le_trans hDtil2_le hDhat2) (hd2_0 i) (hd2_h i)
        have hsum_Δ : cBT p * (d1 i + d2 i) ≤ Δ Dtil1 (d1 i) + Δ Dtil2 (d2 i) := by
          have h1 : ∀ (d : Fin m → ℝ) (Dtil : ℝ),
              Dtil = ∑ j : Fin m, w j * d j → Dtil ≤ D₀' → (∀ j, 0 ≤ d j ∧ d j ≤ 1 / 2) →
              δ₀ < d i → 2 * cBT p * d i ≤ Δ Dtil (d i) := by
            intro d Dtil hDtil hD' hd hgt
            have hDpos : 0 < Dtil := by
              rw [hDtil]
              exact lt_of_lt_of_le (mul_pos hwi_pos (lt_trans hδ₀_pos hgt))
                (Finset.single_le_sum (fun j _ => mul_nonneg (hw0 j) (hd j).1) (Finset.mem_univ i))
            exact hΔ_large Dtil (d i) hDpos hD' hgt (hd i).2
          by_cases h1gt : δ₀ < d1 i
          · by_cases h2gt : δ₀ < d2 i
            · have ha := h1 d1 Dtil1 rfl (le_trans hDtil1_le hDhat1) (fun j => ⟨hd1_0 j, hd1_h j⟩) h1gt
              have hb := h1 d2 Dtil2 rfl (le_trans hDtil2_le hDhat2) (fun j => ⟨hd2_0 j, hd2_h j⟩) h2gt
              linarith
            · push_neg at h2gt
              have ha := h1 d1 Dtil1 rfl (le_trans hDtil1_le hDhat1) (fun j => ⟨hd1_0 j, hd1_h j⟩) h1gt
              have : d1 i + d2 i ≤ 2 * d1 i := by linarith
              nlinarith
          · push_neg at h1gt
            have h2gt : δ₀ < d2 i := by
              by_contra hle; push_neg at hle; exact hS ⟨h1gt, hle⟩
            have hb := h1 d2 Dtil2 rfl (le_trans hDtil2_le hDhat2) (fun j => ⟨hd2_0 j, hd2_h j⟩) h2gt
            have : d1 i + d2 i ≤ 2 * d2 i := by linarith
            nlinarith
        have hε_nn : 0 ≤ ε' * (d1 i + d2 i) := mul_nonneg hε'_pos.le (add_nonneg (hd1_0 i) (hd2_0 i))
        linarith [hslb_i i]
    -- Sum `hpt_i` over `i : Fin m`:
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt_i i
    have hlhs : ∑ i : Fin m, w i * ((cBT p - ε') * (d1 i + d2 i)) = (cBT p - ε') * (Dtil1 + Dtil2) := by
      have : ∀ i, w i * ((cBT p - ε') * (d1 i + d2 i)) = (cBT p - ε') * (w i * d1 i + w i * d2 i) :=
        fun _ => by ring
      simp_rw [this, ← Finset.mul_sum, Finset.sum_add_distrib]; rfl
    have hrhs : ∑ i : Fin m, w i * (r₁ i + r₂ i - slb p (d1 i) (d2 i) + Δ Dtil1 (d1 i) + Δ Dtil2 (d2 i)) =
        (∑ i : Fin m, w i * (r₁ i + r₂ i)) - slb p Dtil1 Dtil2 := by
      have h1 : ∑ i : Fin m, w i * (r₁ i + r₂ i - slb p (d1 i) (d2 i) + Δ Dtil1 (d1 i) + Δ Dtil2 (d2 i)) =
          (∑ i : Fin m, w i * (r₁ i + r₂ i)) - (∑ i : Fin m, w i * slb p (d1 i) (d2 i)) +
          (∑ i : Fin m, w i * Δ Dtil1 (d1 i)) + (∑ i : Fin m, w i * Δ Dtil2 (d2 i)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, ← hΔ_sum d1 Dtil1 rfl (fun j => ⟨hd1_0 j, hd1_h j⟩),
          ← hΔ_sum d2 Dtil2 rfl (fun j => ⟨hd2_0 j, hd2_h j⟩)]
      have h2 : slb p Dtil1 Dtil2 = ∑ i : Fin m, w i * slb p Dtil1 Dtil2 := by
        rw [← Finset.sum_mul, hw1, one_mul]
      rw [h2]
      have h3 : (∑ i : Fin m, w i * (binaryEntropy Dtil1 - binaryEntropy (d1 i))) +
          (∑ i : Fin m, w i * (binaryEntropy Dtil2 - binaryEntropy (d2 i))) -
          (∑ i : Fin m, w i * slb p (d1 i) (d2 i)) = -(∑ i : Fin m, w i * slb p Dtil1 Dtil2) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by unfold slb; ring
      linarith
    rw [hlhs, hrhs] at hsum_le
    -- Apply `hanti` to replace `(Dtil1, Dtil2)` by `(Dhat₁, Dhat₂)`!
    have hm1 := hanti ⟨hDtil1_0, le_trans hDtil1_le hDhat1⟩ ⟨le_trans hDtil1_0 hDtil1_le, hDhat1⟩ hDtil1_le
    have hm2 := hanti ⟨hDtil2_0, le_trans hDtil2_le hDhat2⟩ ⟨le_trans hDtil2_0 hDtil2_le, hDhat2⟩ hDtil2_le
    unfold slb at hsum_le ⊢
    linarith
  -- Finally set `D₀ := D₀' / 2` and take the closure limit `η ↓ 0`!
  refine ⟨D₀' / 2, half_pos hD₀'_pos, by linarith, fun D₁ D₂ hD₁0 hD₁_le hD₂0 hD₂_le => ?_⟩
  unfold minSumRateBT
  have hne : { s : ℝ | ∃ R₁ R₂ : ℝ,
      InBergerTungClosure (dsbsDist p hp0.le (by linarith)) binHamming binHamming R₁ R₂ D₁ D₂ ∧
      s = R₁ + R₂ }.Nonempty := by
    obtain ⟨R₁, R₂, hmem, _⟩ := bsc_quantizers_in_bt hp0.le (by linarith) hD₁0 (by linarith) hD₂0 (by linarith)
    refine ⟨R₁ + R₂, R₁, R₂, fun δ hδ => ?_, rfl⟩
    exact ⟨1, fun _ => 1, fun _ => R₁, fun _ => R₂, fun _ => D₁, fun _ => D₂,
      fun _ => zero_le_one, by simp, fun _ => hmem,
      by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩
  refine le_csInf hne ?_
  rintro s ⟨R₁, R₂, hclos, rfl⟩
  -- For every `ζ > 0`, show `slb p D₁ D₂ + (cBT p - ε') * (D₁ + D₂) ≤ R₁ + R₂ + ζ`
  suffices hε' : slb p D₁ D₂ + (cBT p - ε') * (D₁ + D₂) ≤ R₁ + R₂ by
    have : (cBT p - ε) * (D₁ + D₂) ≤ (cBT p - ε') * (D₁ + D₂) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  refine le_of_forall_pos_le_add fun ζ hζ => ?_
  have hcont : ContinuousOn (fun x => -binaryEntropy x + (cBT p - ε') * x) (Icc 0 1) :=
    binaryEntropy_continuousOn.neg.add (continuous_const.mul continuous_id).continuousOn
  have hδ₁ : ∃ δ₁ > 0, ∀ x ∈ Icc (0 : ℝ) 1, |x - D₁| < δ₁ →
      (-binaryEntropy D₁ + (cBT p - ε') * D₁) - (-binaryEntropy x + (cBT p - ε') * x) ≤ ζ / 3 := by
    obtain ⟨δ₁, hδ₁, hmap⟩ := (Metric.continuousOn_iff.mp hcont) D₁ ⟨hD₁0, by linarith⟩ (ζ / 3) (by linarith)
    refine ⟨δ₁, hδ₁, fun x hx hdist => ?_⟩
    have := hmap x hx (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
  have hδ₂ : ∃ δ₂ > 0, ∀ x ∈ Icc (0 : ℝ) 1, |x - D₂| < δ₂ →
      (-binaryEntropy D₂ + (cBT p - ε') * D₂) - (-binaryEntropy x + (cBT p - ε') * x) ≤ ζ / 3 := by
    obtain ⟨δ₂, hδ₂, hmap⟩ := (Metric.continuousOn_iff.mp hcont) D₂ ⟨hD₂0, by linarith⟩ (ζ / 3) (by linarith)
    refine ⟨δ₂, hδ₂, fun x hx hdist => ?_⟩
    have := hmap x hx (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hδ₁
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hδ₂
  set η := min (D₀' / 2) (min (ζ / 6) (min (δ₁ / 2) (δ₂ / 2)))
  have hη_pos : 0 < η := lt_min (half_pos hD₀'_pos) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  obtain ⟨m, w, r₁, r₂, δ₁', δ₂', hw0, hw1, hin, hr1, hr2, hd1, hd2⟩ := hclos η hη_pos
  have hη_D : η ≤ D₀' / 2 := min_le_left _ _
  have hcb := hconv_bound m w r₁ r₂ δ₁' δ₂' (D₁ + η) (D₂ + η) hw0 hw1 hin hd1 (by linarith) hd2 (by linarith)
  have hrsum : ∑ i : Fin m, w i * (r₁ i + r₂ i) ≤ R₁ + R₂ + 2 * η := by
    simp_rw [mul_add, Finset.sum_add_distrib]; linarith
  have hc1 := hδ₁ (D₁ + η) ⟨by linarith, by linarith⟩ (by
    rw [show D₁ + η - D₁ = η by ring, abs_of_pos hη_pos]
    have : η ≤ δ₁ / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith)
  have hc2 := hδ₂ (D₂ + η) ⟨by linarith, by linarith⟩ (by
    rw [show D₂ + η - D₂ = η by ring, abs_of_pos hη_pos]
    have : η ≤ δ₂ / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    linarith)
  have hη_ζ : η ≤ ζ / 6 := le_trans (min_le_right _ _) (min_le_left _ _)
  unfold slb at hcb ⊢
  linarith

end InfoTheory.PaperProofs.MultiterminalSourceCodingHighRes
