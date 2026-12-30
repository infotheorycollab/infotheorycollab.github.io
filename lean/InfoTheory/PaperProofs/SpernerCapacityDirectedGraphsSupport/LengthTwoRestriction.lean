import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoPairInvolution

/-! Uniform restriction to a prescribed support for the length-two candidate count. -/

noncomputable section

open scoped BigOperators Classical
open InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Restricting the uniform bits to any embedded subset again gives the uniform
bit law on that subset. -/
theorem boolProb_restrict_embedding {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ↪ Y) (P : (X → Bool) → Prop) :
    boolProb Y (fun ω => P (fun x => ω (e x))) = boolProb X P := by
  letI : DecidableEq X := Classical.decEq X
  letI : DecidableEq Y := Classical.decEq Y
  let C := {y : Y // y ∉ Set.range e}
  let eS : X ⊕ C ≃ Y := (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range e))
  let eB : (X → Bool) × (C → Bool) ≃ (Y → Bool) := (Equiv.sumArrowEquivProdArrow X C Bool).symm.trans
    (Equiv.arrowCongr eS (Equiv.refl Bool))
  have hS (x : X) : eS (Sum.inl x) = e x := by rfl
  have hB (w : (X → Bool) × (C → Bool)) : (fun x => eB w (e x)) = w.1 := by
    funext x
    rw [← hS]
    simp [eB, Equiv.arrowCongr] <;> rfl
  let ind (A : Prop) : ℝ := @ite ℝ A (Classical.propDecidable A) 1 0
  unfold boolProb boolExpect
  change (∑ ω : Y → Bool, ind (P (fun x => ω (e x)))) / (2 : ℝ) ^ Fintype.card Y =
    (∑ ω : X → Bool, ind (P ω)) / (2 : ℝ) ^ Fintype.card X
  have hsum : (∑ ω : Y → Bool, ind (P (fun x => ω (e x)))) =
      (∑ ω : X → Bool, ind (P ω)) * (2 : ℝ) ^ Fintype.card C := by
    rw [← Equiv.sum_comp eB]
    simp only [Function.comp_apply, hB, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have hCard : Fintype.card Y = Fintype.card X + Fintype.card C :=
    (Fintype.card_congr eS.symm).trans Fintype.card_sum
  rw [hsum, hCard, pow_add, mul_div_mul_right _ _ (by positivity)]

/-- Each unordered edge in an ordered support maps injectively to a global edge. -/
def orderedSupport_edges {m n : ℕ} (i : Fin m ↪o Fin n) :
    {p : Fin m × Fin m // p.1 < p.2} ↪ {p : Fin n × Fin n // p.1 < p.2} where
  toFun p := ⟨(i p.1.1, i p.1.2), i.strictMono p.2⟩
  inj' := fun _ _ h => Subtype.ext (Prod.ext
    (i.injective (congrArg (fun p => p.1.1) h)) (i.injective (congrArg (fun p => p.1.2) h)))

/-- Arc reversal by a prescribed involution of an ordered support has the same
probability in the full tournament as in a fresh random tournament of that order. -/
theorem support_edgeReversal_probability {m n : ℕ} (i : Fin m ↪o Fin n) (σ : Fin m → Fin m)
    (hσ : Function.Involutive σ) (hFixed : ∀ x y, σ x = x → σ y = y → x = y) :
    boolProb {p : Fin n × Fin n // p.1 < p.2} (fun ω =>
      ∀ x y, (tournamentOfBits n ω).edge (i x) (i y) ↔ (tournamentOfBits n ω).edge (i (σ y)) (i (σ x))) =
      (2 : ℝ) ^ (-(lengthTwoR m : ℤ)) := by
  let e := orderedSupport_edges i
  let P (ω : TournamentBits m) :=
    ∀ x y, (tournamentOfBits m ω).edge x y ↔ (tournamentOfBits m ω).edge (σ y) (σ x)
  have hEdge (ω : TournamentBits n) (x y : Fin m) :
      (tournamentOfBits n ω).edge (i x) (i y) ↔
        (tournamentOfBits m (fun p => ω (e p))).edge x y := by
    by_cases hxy : x < y
    · have hi := i.strictMono hxy
      simp [tournamentOfBits, hi, hxy, e, orderedSupport_edges] <;> rfl
    · by_cases hyx : y < x
      · have hi := i.strictMono hyx
        have hi' := not_lt.mpr hi.le
        simp [tournamentOfBits, hi, hi', hxy, hyx, e, orderedSupport_edges] <;> rfl
      · have heq : x = y := le_antisymm (not_lt.mp hyx) (not_lt.mp hxy)
        subst y
        simp [tournamentOfBits]
  have hEq : (fun ω : TournamentBits n => ∀ x y,
      (tournamentOfBits n ω).edge (i x) (i y) ↔ (tournamentOfBits n ω).edge (i (σ y)) (i (σ x))) =
        (fun ω => P (fun p => ω (e p))) := by
    funext ω
    apply propext
    simp only [P, hEdge]
  rw [hEq, boolProb_restrict_embedding]
  exact edgeReversal_probability_exact σ hσ hFixed

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
