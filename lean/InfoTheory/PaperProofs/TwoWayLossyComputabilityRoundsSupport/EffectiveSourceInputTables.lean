import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBinaryCodecWork

/-! # Materialize the tables parsed from the source bit tape -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ArithmeticWork

private def arrayTable {k l : ℕ} (a : Array ℚ) (z : Fin k × Fin l) : ℚ :=
  a[(finProdFinEquiv z).val]?.getD 0

@[simp] private theorem arrayTable_ofFn {k l : ℕ} (f : Fin k × Fin l → ℚ) (z : Fin k × Fin l) :
    arrayTable (List.ofFn (f ∘ finProdFinEquiv.symm)).toArray z = f z := by
  unfold arrayTable
  rw [List.getElem?_toArray, List.getElem?_ofFn, dif_pos (finProdFinEquiv z).isLt]
  change f (finProdFinEquiv.symm (finProdFinEquiv z)) = f z
  rw [Equiv.symm_apply_apply]

@[simp] private theorem takeTable {n : ℕ} (f : Fin n → ℚ) (tail : List ℚ) :
    (List.ofFn f ++ tail).take n = List.ofFn f := by
  simp

@[simp] private theorem dropTable {n : ℕ} (f : Fin n → ℚ) (tail : List ℚ) :
    (List.ofFn f ++ tail).drop n = tail := by
  simp

/-- Recover the rational input from an already parsed payload. Each table is
materialized once into an array and can then be indexed directly. -/
def sourceInputOfPayload (k l : ℕ) (payload : List ℚ) : RationalTwoWayInput :=
  let p := (payload.take (k * l)).toArray
  let afterP := payload.drop (k * l)
  let d₁ := (afterP.take (k * k)).toArray
  let afterD₁ := afterP.drop (k * k)
  let d₂ := (afterD₁.take (l * l)).toArray
  let scalars := afterD₁.drop (l * l)
  ⟨k, l, arrayTable p,
    fun x x' => arrayTable d₁ (x, x'),
    fun y y' => arrayTable d₂ (y, y'),
    (scalars[0]?.getD 0, scalars[1]?.getD 0), scalars[2]?.getD 0⟩

@[simp] theorem sourceInputOfPayload_exact (I : RationalTwoWayInput) :
    sourceInputOfPayload I.k I.l (sourcePayload I) = I := by
  cases I with
  | mk k l p d₁ d₂ D ε =>
    have hp : arrayTable (List.ofFn (p ∘ finProdFinEquiv.symm)).toArray = p :=
      funext (arrayTable_ofFn p)
    have hd₁ : (fun x x' => arrayTable
        (List.ofFn ((fun z : Fin k × Fin k => d₁ z.1 z.2) ∘ finProdFinEquiv.symm)).toArray
        (x, x')) = d₁ :=
      funext fun x => funext fun x' => arrayTable_ofFn (fun z => d₁ z.1 z.2) (x, x')
    have hd₂ : (fun y y' => arrayTable
        (List.ofFn ((fun z : Fin l × Fin l => d₂ z.1 z.2) ∘ finProdFinEquiv.symm)).toArray
        (y, y')) = d₂ :=
      funext fun y => funext fun y' => arrayTable_ofFn (fun z => d₂ z.1 z.2) (y, y')
    simp only [sourceInputOfPayload, sourcePayload, List.append_assoc, takeTable, dropTable, hp, hd₁, hd₂]
    rfl

/-- Parse the self-delimiting data and make the arrays for subsequent arithmetic.
The six slicing traversals and the table copies are charged by payload length. -/
def sourceInputDecodeWork (bits : List Bool) : ArithmeticWork (Option (RationalTwoWayInput × List Bool)) :=
  let src := sourceDecodeWork bits
  match src.result with
  | none => ⟨none, src.steps + 1⟩
  | some ((k, l, payload), tail) =>
    ⟨some (sourceInputOfPayload k l payload, tail), src.steps + 8 * payload.length + 24⟩

theorem sourceInputDecodeWork_encoded (I : RationalTwoWayInput) (tail : List Bool) :
    let work := sourceInputDecodeWork (I.binaryEncoding ++ tail)
    work.result = some (I, tail) ∧
      work.steps ≤ 3 * I.binaryEncoding.length + 11 * (sourcePayload I).length + 32 := by
  obtain ⟨hvalue, hsteps⟩ := sourceDecodeWork_encoded I tail
  simp only [sourceInputDecodeWork, hvalue, sourceInputOfPayload_exact, true_and]
  omega

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ArithmeticWork
