import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedMullerPruningCost
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedMullerParitySymmetry

/-! The lower Reed–Muller butterfly is the same pruned circuit with
complemented input and output labels. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem pruning_prefixMatch_complement {s m : ℕ} (h : s ≤ m) (w : Word s) (v : Word m) :
    PrefixMatch h w v ↔ PrefixMatch h (wordComplement w) (wordComplement v) := by
  constructor <;> intro hv i
  · exact congrArg Bool.not (hv i)
  · simpa only [wordComplement, Bool.not_not] using congrArg Bool.not (hv i)

private theorem pruning_prefixExists_complement {s m : ℕ} (h : s ≤ m) (p : Word m → Prop) (w : Word s) :
    (∃ v, PrefixMatch h w v ∧ p (wordComplement v)) ↔
      ∃ v, PrefixMatch h (wordComplement w) v ∧ p v := by
  constructor
  · rintro ⟨v, hv, hp⟩
    exact ⟨wordComplement v, (pruning_prefixMatch_complement h w v).mp hv, hp⟩
  · rintro ⟨v, hv, hp⟩
    refine ⟨wordComplement v, ?_, by simpa only [wordComplement_involutive] using hp⟩
    simpa only [wordComplement_involutive] using
      (pruning_prefixMatch_complement h (wordComplement w) v).mp hv

private theorem pruning_mixedCount_complement {m : ℕ} (p : Word m → Prop) (s : ℕ) :
    mixedCount (p ∘ wordComplement) s = mixedCount p s := by
  classical
  by_cases h : s ≤ m
  · simp only [mixedCount, dite_eq_left h]
    conv_rhs => rw [← (wordComplementEquiv s).sum_comp]
    apply Finset.sum_congr rfl
    intro w _
    have hw : MixedPrefix (p ∘ wordComplement) h w ↔ MixedPrefix p h (wordComplement w) := by
      simp only [MixedPrefix, Function.comp_apply, pruning_prefixExists_complement h p w,
        pruning_prefixExists_complement h (fun v => ¬p v) w]
    change (if MixedPrefix (p ∘ wordComplement) h w then 1 else 0) =
      (if MixedPrefix p h (wordComplement w) then 1 else 0)
    rw [hw]
  · simp [mixedCount, h]

private theorem pruning_gates_complement {m : ℕ} (p : Word m → Prop) :
    (PrunedCircuit.compile m (p ∘ wordComplement)).gates = (PrunedCircuit.compile m p).gates := by
  simp only [PrunedCircuit.gates_compile, pruning_mixedCount_complement]

private theorem pruning_zeta_submatrix_complement (m : ℕ) :
    (zeta m).submatrix (wordComplementEquiv m) (wordComplementEquiv m) = upper m := by
  ext x y
  change zeta m (wordComplement x) (wordComplement y) = upper m x y
  simp only [zeta_entry, upper_entry, wordComplement_order]

private theorem pruning_diagonal_submatrix_complement {m : ℕ} (p : Word m → Prop)
    [DecidablePred p] [DecidablePred (p ∘ wordComplement)] :
    (indicatorDiagonal p).submatrix (wordComplementEquiv m) (wordComplementEquiv m) =
      indicatorDiagonal (p ∘ wordComplement) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [indicatorDiagonal, wordComplementEquiv]
  · have h' : wordComplementEquiv m x ≠ wordComplementEquiv m y :=
      fun he => h ((wordComplementEquiv m).injective he)
    simp [indicatorDiagonal, Matrix.diagonal_apply_ne, h, h']

/-- A one-to-one wire relabeling turns the actual upper pruned circuit into
the canonical lower systematic projection, without any extra XOR gates. -/
theorem reedMullerPruned_execution (m r : ℕ) :
    (by
      classical
      exact
        let p : Word m → Prop := reedMullerPruningPredicate (r : ℤ)
        ∃ c : PrunedCircuit m, c.gates = (PrunedCircuit.compile m p).gates ∧
          ∀ x : Word m → ZMod 2, c.eval (x ∘ wordComplement) ∘ wordComplement =
            canonicalProjection (zeta m) p *ᵥ x) := by
  classical
  dsimp only
  let p : Word m → Prop := reedMullerPruningPredicate (r : ℤ)
  let e := wordComplementEquiv m
  have hclosed : ∀ x y : Word m, y ≤ x → p x → p y := by
    intro x y h hpx
    have hcast : (wordWeight y : ℤ) ≤ wordWeight x := by
      exact_mod_cast wordWeight_mono h
    exact le_trans hcast hpx
  refine ⟨PrunedCircuit.compile m (p ∘ wordComplement), pruning_gates_complement p, ?_⟩
  intro x
  have hconj : (canonicalProjection (zeta m) p).submatrix e e = maskedUpper (p ∘ wordComplement) := by
    rw [lower_canonicalProjection p hclosed, ← Matrix.submatrix_mul_equiv _ _ _ e _,
      ← Matrix.submatrix_mul_equiv _ _ _ e _]
    change (zeta m).submatrix (wordComplementEquiv m) (wordComplementEquiv m) *
      (indicatorDiagonal p).submatrix (wordComplementEquiv m) (wordComplementEquiv m) *
      (zeta m).submatrix (wordComplementEquiv m) (wordComplementEquiv m) = _
    rw [pruning_zeta_submatrix_complement, pruning_diagonal_submatrix_complement]
    rfl
  have hmul : maskedUpper (p ∘ wordComplement) *ᵥ (x ∘ wordComplement) =
      (canonicalProjection (zeta m) p *ᵥ x) ∘ wordComplement := by
    rw [← hconj]
    change _ *ᵥ (x ∘ e) = _ ∘ e
    rw [Matrix.submatrix_mulVec_equiv]
    simp [Function.comp_def]
  funext v
  rw [Function.comp_apply, PrunedCircuit.eval_compile, hmul, Function.comp_apply,
    wordComplement_involutive]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
