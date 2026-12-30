import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.FiberInformationBasis
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.TruncatedSubcode
import Mathlib.Algebra.Field.ZMod

/-! Coordinate information sets inside each retained polar-code fiber. -/

open Matrix
open scoped Kronecker

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- An identity suffix factor applies the same outer matrix independently in each fiber. -/
theorem mulVec_kronecker_one {K R C T : Type*} [Semiring K]
    [Fintype C] [Fintype T] [DecidableEq T] (A : Matrix R C K)
    (x : T → C → K) (r : R) (t : T) :
    ((A ⊗ₖ (1 : Matrix T T K)) *ᵥ (fun i => x i.2 i.1)) (r, t) = (A *ᵥ x t) r := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply]
  apply Finset.sum_congr rfl
  intro c _
  simp [Matrix.one_apply, apply_ite]

/-- Every information set for the original code contains a full coordinate basis
for a copy of the outer generator in each suffix fiber. -/
theorem polar_fiber_information_basis {s t : ℕ} (p selected : Word (s + t) → Prop)
    [DecidablePred p] [DecidablePred (goodPrefix p)] [DecidablePred selected]
    (hinfo : ∀ a ∈ Set.range (polarGenerator p).mulVec, ∀ b ∈ Set.range (polarGenerator p).mulVec,
      (∀ w, selected w → a w = b w) → a = b) (v : Word t) :
    ∃ rows : Fin (Fintype.card {w // goodPrefix p w}) ↪ {r // selected (joinWords s t (r, v))},
      Function.Bijective ((polarGenerator (goodPrefix p)).submatrix (fun i => (rows i).val) id).mulVecLin := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let A := polarGenerator (goodPrefix p)
  let word (x : Word t → {w // goodPrefix p w} → ZMod 2) (w : Word (s + t)) :=
    (A *ᵥ x ((joinWords s t).symm w).2) ((joinWords s t).symm w).1
  have hmember (x : Word t → {w // goodPrefix p w} → ZMod 2) :
      word x ∈ Set.range (polarGenerator p).mulVec := by
    apply truncatedCode_subset p
    have h : word x ∘ joinWords s t ∈ Set.range
        (fun y => ((upper (s + t)).submatrix (joinWords s t)
          (fun u => (truncatedColumns p u).val)) *ᵥ y) := by
      rw [truncatedCode_tensor_full p]
      refine ⟨fun i => x i.2 i.1, ?_⟩
      funext w
      rcases w with ⟨r, u⟩
      change ((A ⊗ₖ (1 : Matrix (Word t) (Word t) (ZMod 2))) *ᵥ
        (fun i => x i.2 i.1)) (r, u) = _
      rw [mulVec_kronecker_one]
      simp [word, A]
    obtain ⟨y, hy⟩ := h
    change (polarGenerator (truncatedInformation p)).submatrix (joinWords s t)
      (truncatedColumns p) *ᵥ y = word x ∘ joinWords s t at hy
    rw [Matrix.submatrix_mulVec_equiv] at hy
    refine ⟨y ∘ (truncatedColumns p).symm, ?_⟩
    funext w
    simpa using congrFun hy ((joinWords s t).symm w)
  have hA : Function.Injective A.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    dsimp only [A] at h
    rw [polarGenerator_finrank, Module.finrank_pi] at h
    change Module.finrank (ZMod 2) (LinearMap.ker (polarGenerator (goodPrefix p)).mulVecLin) = 0
    omega
  apply fiber_information_basis A (fun w => selected (joinWords s t w)) _ v
  intro x y hxy
  have hw := hinfo _ (hmember x) _ (hmember y) (fun w hs => by
    let w' : {v : Word s × Word t // selected (joinWords s t v)} :=
      ⟨(joinWords s t).symm w, by simpa using hs⟩
    simpa [word, w'] using congrFun hxy w')
  funext u
  apply hA
  funext r
  simpa [word] using congrFun hw (joinWords s t (r, u))

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
