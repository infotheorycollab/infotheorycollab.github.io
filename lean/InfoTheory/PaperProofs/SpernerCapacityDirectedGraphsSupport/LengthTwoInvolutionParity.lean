import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.HeteroFinnerLemma

/-! Exact counting for the parity conditions induced by a pair involution. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private theorem bit_xor_twice (x c : Bool) : Bool.xor (Bool.xor x c) c = x := by
  cases x <;> cases c <;> rfl

/-- A parity rule on each orbit of an involution has one free bit per orbit,
provided that the orbit signs agree and the fixed-point signs are zero. -/
def involutionParityEquiv {X : Type*} [LinearOrder X] (σ : X → X)
    (hσ : Function.Involutive σ) (sign : X → Bool)
    (hs : ∀ x, sign (σ x) = sign x) (hFixed : ∀ x, σ x = x → sign x = false) :
    {ω : X → Bool // ∀ x, ω (σ x) = Bool.xor (ω x) (sign x)} ≃
      ({x : X // x ≤ σ x} → Bool) := by
  let extend (b : {x : X // x ≤ σ x} → Bool) (x : X) : Bool :=
    if hx : x ≤ σ x then b ⟨x, hx⟩ else
      Bool.xor (b ⟨σ x, by rw [hσ x]; exact (lt_of_not_ge hx).le⟩) (sign x)
  have hExtend (b : {x : X // x ≤ σ x} → Bool) (x : X) :
      extend b (σ x) = Bool.xor (extend b x) (sign x) := by
    by_cases hx : x ≤ σ x
    · by_cases heq : σ x = x
      · rw [heq, hFixed x heq, Bool.xor_false]
      · have hn : ¬ σ x ≤ σ (σ x) := by
          rw [hσ x]
          exact not_le.mpr (lt_of_le_of_ne hx (Ne.symm heq))
        dsimp only [extend]
        rw [dif_neg hn, dif_pos hx, hs x]
        congr 1
        exact congrArg b (Subtype.ext (hσ x))
    · have hp : σ x ≤ σ (σ x) := by rw [hσ x]; exact (lt_of_not_ge hx).le
      dsimp only [extend]
      rw [dif_pos hp, dif_neg hx, bit_xor_twice]
  refine {
    toFun := fun ω x => ω.1 x
    invFun := fun b => ⟨extend b, hExtend b⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro ω
    apply Subtype.ext
    funext x
    change extend (fun r => ω.1 r) x = ω.1 x
    by_cases hx : x ≤ σ x
    · simp [extend, hx]
    · dsimp only [extend]
      rw [dif_neg hx, ω.2 x, bit_xor_twice]
  · intro b
    funext r
    simp [extend, r.2]

/-- Uniform fair bits satisfy the parity constraints with exactly one free bit
for each fixed point or two-cycle of the involution. -/
theorem involutionParity_pow_probability {X : Type*} [Fintype X] [LinearOrder X]
    (σ : X → X) (hσ : Function.Involutive σ) (sign : X → Bool)
    (hs : ∀ x, sign (σ x) = sign x) (hFixed : ∀ x, σ x = x → sign x = false) :
    boolProb X (fun ω => ∀ x, ω (σ x) = Bool.xor (ω x) (sign x)) =
      (2 : ℝ) ^ Fintype.card {x : X // x ≤ σ x} / (2 : ℝ) ^ Fintype.card X := by
  letI : DecidableEq X := Classical.decEq X
  let P (ω : X → Bool) := ∀ x, ω (σ x) = Bool.xor (ω x) (sign x)
  letI : DecidablePred P := fun ω => Classical.propDecidable (P ω)
  change boolProb X P = _
  unfold boolProb boolExpect
  congr 1
  trans ((Finset.univ.filter P).card : ℝ)
  · exact @Finset.sum_boole (X → Bool) ℝ _ P
      (fun ω => Classical.propDecidable (P ω)) Finset.univ
  have hcard := Fintype.card_congr (involutionParityEquiv σ hσ sign hs hFixed)
  rw [Fintype.card_fun, Fintype.card_bool] at hcard
  have hSet : Fintype.card {ω : X → Bool // P ω} = (Finset.univ.filter P).card :=
    Fintype.card_of_subtype _ (by simp)
  rw [hSet] at hcard
  exact_mod_cast hcard

/-- In an involution, the strict lower and strict upper orbit representatives
are paired, and the remaining elements are fixed points. -/
theorem involution_rep_card {X : Type*} [Fintype X] [LinearOrder X]
    (σ : X → X) (hσ : Function.Involutive σ) :
    (Fintype.card {x : X // x ≤ σ x} = Fintype.card {x : X // x < σ x} +
      Fintype.card {x : X // σ x = x}) ∧
    Fintype.card X = 2 * Fintype.card {x : X // x < σ x} + Fintype.card {x : X // σ x = x} := by
  let lo := {x : X // x < σ x}
  let hi := {x : X // σ x < x}
  let fp := {x : X // σ x = x}
  let reps := {x : X // x ≤ σ x}
  let rev : lo ≃ hi :=
    { toFun := fun x => ⟨σ x.1, by rw [hσ x.1]; exact x.2⟩
      invFun := fun x => ⟨σ x.1, by rw [hσ x.1]; exact x.2⟩
      left_inv := fun x => Subtype.ext (hσ x.1)
      right_inv := fun x => Subtype.ext (hσ x.1) }
  let e : lo ⊕ fp ≃ reps :=
    { toFun := fun a => match a with
        | Sum.inl x => ⟨x.1, x.2.le⟩
        | Sum.inr x => ⟨x.1, x.2.ge⟩
      invFun := fun x => if h : x.1 < σ x.1 then Sum.inl ⟨x.1, h⟩
        else Sum.inr ⟨x.1, le_antisymm (not_lt.mp h) x.2⟩
      left_inv := by
        intro a
        cases a with
        | inl x => simp [x.2]
        | inr x => simp [x.2]
      right_inv := by
        intro x
        dsimp
        split_ifs <;> rfl }
  have hrep : Fintype.card reps = Fintype.card lo + Fintype.card fp := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr e.symm
  let comp : {x : X // ¬ x ≤ σ x} ≃ hi :=
    Equiv.subtypeEquivRight (fun _ => not_le)
  have hcomp : Fintype.card hi = Fintype.card X - Fintype.card reps := by
    rw [← Fintype.card_congr comp, Fintype.card_subtype_compl]
  have hrev := Fintype.card_congr rev
  have hle : Fintype.card reps ≤ Fintype.card X := Fintype.card_subtype_le _
  refine ⟨hrep, ?_⟩
  change Fintype.card X = 2 * Fintype.card lo + Fintype.card fp
  omega

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
