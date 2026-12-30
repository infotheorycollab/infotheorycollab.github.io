import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.OneWayBound

open Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-- The mask and a public tape are available before encoding, after the
schedule has been fixed. A public tape can also supply independent portions
which the encoder of the other party ignores. -/
structure RevealedSimulation (X Y : Type*) (T N : ℕ) where
  schedule : Fin N → Bool
  tapes : ℕ
  law : ProbDist (Fin tapes)
  fixed : Fin tapes → (Fin N → Bool) → OrderedStrategy X Y T N
  schedule_fixed : ∀ r e, (fixed r e).schedule = schedule

noncomputable def RevealedSimulation.error {X Y : Type*} {T N : ℕ}
    (s : RevealedSimulation X Y T N) (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (p : AlternatingProtocol X Y T) (x : X) (y : Y) : ℝ := by
  classical
  let z := p.transcript x y
  exact ∑ a : Fin s.tapes, s.law.pmf a *
    maskExpect ε hε hε' (fun e => if (s.fixed a e).outputs x y e = (z,z) then 0 else 1)

def RevealedAchievable (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (R : ℝ) : Prop :=
  R ∈ Ioc 0 1 ∧ ∀ δ > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀,
    ∃ N : ℕ, (N : ℝ) ≤ T / R ∧
      ∃ s : RevealedSimulation (TreeInput T 0) (TreeInput T 1) T N,
        ∀ x y, s.error ε hε hε' (treeProtocol T) x y ≤ δ

noncomputable def revealedCapacity (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :=
  sSup (insert 0 {R | RevealedAchievable ε hε hε' R})

noncomputable def PrivateSimulation.toRevealed {X Y : Type*} {T N : ℕ}
    (s : PrivateSimulation X Y T N) : RevealedSimulation X Y T N where
  schedule := s.schedule
  tapes := Fintype.card (Fin s.aliceTapes × Fin s.bobTapes)
  law := (s.aliceLaw.prod s.bobLaw).map (Fintype.equivFin _)
  fixed i _ := let (a,b) := (Fintype.equivFin (Fin s.aliceTapes × Fin s.bobTapes)).symm i
    s.fixed a b
  schedule_fixed i e := by rfl

theorem PrivateSimulation.error_toRevealed {X Y : Type*} {T N : ℕ}
    (s : PrivateSimulation X Y T N) (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (p : AlternatingProtocol X Y T) (x : X) (y : Y) :
    s.toRevealed.error ε hε hε' p x y = s.error ε hε hε' p x y := by
  classical
  unfold RevealedSimulation.error PrivateSimulation.error
  dsimp only
  let e := Fintype.equivFin (Fin s.aliceTapes × Fin s.bobTapes)
  conv_lhs =>
    change ∑ a : Fin (Fintype.card (Fin s.aliceTapes × Fin s.bobTapes)),
      s.toRevealed.law.pmf a *
        maskExpect ε hε hε' (fun er => if (s.toRevealed.fixed a er).outputs x y er =
          (p.transcript x y, p.transcript x y) then 0 else 1)
    rw [← e.sum_comp]
  simp [PrivateSimulation.toRevealed, e, map_equiv_pmf, Fintype.sum_prod_type, ProbDist.prod]

theorem private_le_revealed (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) :
    privateCapacity ε hε hε' ≤ revealedCapacity ε hε hε' := by
  apply csSup_le
  · exact insert_nonempty _ _
  · have hb : BddAbove (insert 0 {R | RevealedAchievable ε hε hε' R}) :=
      ⟨1, by rintro r (rfl | hr); exact zero_le_one; exact hr.1.2⟩
    rintro r (rfl | hr)
    · exact le_csSup hb (mem_insert _ _)
    · apply le_csSup hb
      apply mem_insert_of_mem
      refine ⟨hr.1, fun δ hδ => ?_⟩
      obtain ⟨T₀, hT₀⟩ := hr.2 δ hδ
      refine ⟨T₀, fun T hT => ?_⟩
      obtain ⟨N, hN, s, hs⟩ := hT₀ T hT
      exact ⟨N, hN, s.toRevealed, fun x y => by simpa [s.error_toRevealed] using hs x y⟩

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
