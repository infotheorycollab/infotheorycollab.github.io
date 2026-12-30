import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.TruncatedSubcode

/-! Number of generator columns omitted by truncation, grouped by mixed prefix. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- The omitted generator has dimension equal to the loss in dimension
between the original and the truncated codes. -/
theorem truncation_finrank_loss_eq_omitted {s t : ℕ} (p : Word (s + t) → Prop)
    [DecidablePred p] [DecidablePred (truncatedInformation p)] :
    (by
      classical
      exact Module.finrank (ZMod 2) (LinearMap.range (polarGenerator p).mulVecLin) -
        Module.finrank (ZMod 2) (LinearMap.range (polarGenerator (truncatedInformation p)).mulVecLin) =
        Module.finrank (ZMod 2) (LinearMap.range (polarGenerator
          (fun w => p w ∧ ¬truncatedInformation p w)).mulVecLin)) := by
  classical
  let omitted : Word (s + t) → Prop := fun w => p w ∧ ¬truncatedInformation p w
  have hretained := Nat.card_congr
    (Equiv.subtypeSubtypeEquivSubtype (p := p) (q := truncatedInformation p)
      (fun h => truncatedInformation_subset h))
  have homitted := Nat.card_congr
    (Equiv.subtypeSubtypeEquivSubtypeInter p (fun w => ¬ truncatedInformation p w))
  have hsplit := Nat.card_congr
    (Equiv.sumCompl (fun w : {w // p w} => truncatedInformation p w.val))
  rw [Nat.card_sum, hretained, homitted] at hsplit
  have hRank (q : Word (s + t) → Prop) [DecidablePred q] :
      Module.finrank (ZMod 2) (LinearMap.range (polarGenerator q).mulVecLin) = Nat.card {w // q w} :=
    (polarGenerator_finrank q).trans Nat.card_eq_fintype_card.symm
  rw [hRank p, hRank (truncatedInformation p), hRank omitted]
  change Nat.card {w // truncatedInformation p w} + Nat.card {w // omitted w} =
    Nat.card {w // p w} at hsplit
  omega

/-- Only columns in mixed prefixes can be lost by truncation. The code
dimension drops by at most the total number of coordinates of those prefixes. -/
theorem truncation_finrank_loss_le {s t : ℕ} (p : Word (s + t) → Prop)
    [DecidablePred p] [DecidablePred (truncatedInformation p)] :
    Module.finrank (ZMod 2) (LinearMap.range (polarGenerator p).mulVecLin) -
      Module.finrank (ZMod 2) (LinearMap.range (polarGenerator (truncatedInformation p)).mulVecLin) ≤
      mixedCount p s * 2 ^ t := by
  classical
  let mixed := MixedPrefix p (Nat.le_add_right s t)
  let omitted : Word (s + t) → Prop := fun w => p w ∧ ¬truncatedInformation p w
  let selection : {w // omitted w} → {u // mixed u} × Word t := fun w =>
    let pair := (joinWords s t).symm w.val
    (⟨pair.1, by
      apply (mixedPrefix_suffix pair.1 p).2
      refine ⟨⟨pair.2, ?_⟩, not_forall.mp w.property.2⟩
      change p (joinWords s t pair)
      simpa [pair] using w.property.1⟩, pair.2)
  have hinj : Function.Injective selection := by
    intro x y heq
    apply Subtype.ext
    apply (joinWords s t).symm.injective
    exact congrArg (fun u : {u // mixed u} × Word t => (u.1.val, u.2)) heq
  have hcount := Fintype.card_le_of_injective selection hinj
  rw [Fintype.card_prod, Fintype.card_subtype mixed,
    ← mixedCount_card p (Nat.le_add_right s t), Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool] at hcount
  rw [truncation_finrank_loss_eq_omitted, polarGenerator_finrank]
  exact hcount

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
