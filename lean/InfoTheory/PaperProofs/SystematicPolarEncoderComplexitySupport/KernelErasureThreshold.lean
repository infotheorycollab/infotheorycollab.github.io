import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelErasureObservations

/-! The exact erasure event for one Reed–Solomon/MDS synthetic branch. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

def mdsTailPivot {l : ℕ} (i : Fin l) : KernelTailCoordinates l i.val := ⟨i, le_rfl⟩

def mdsTailSuccEquiv {l : ℕ} (i : Fin l) :
    Unit ⊕ KernelTailCoordinates l (i.val + 1) ≃ KernelTailCoordinates l i.val where
  toFun
    | .inl _ => mdsTailPivot i
    | .inr r => ⟨r.val, Nat.le_trans (Nat.le_succ _) r.property⟩
  invFun r := if h : i.val + 1 ≤ r.val.val then .inr ⟨r.val, h⟩ else .inl ()
  left_inv r := by
    cases r with
    | inl u => cases u; simp [mdsTailPivot]
    | inr r => simp [r.property]
  right_inv r := by
    dsimp
    split_ifs with h
    · exact Subtype.ext rfl
    · apply Subtype.ext
      apply Fin.ext
      change i.val = r.val.val
      have := r.property
      omega

/-- A synthetic coefficient is recovered when every difference of two input
    tuples with the same observation is zero on that coordinate. -/
def kernelTailRecovers {F : Type*} [Field F] {l : ℕ} (G : Matrix (Fin l) (Fin l) F)
    (i : Fin l) (R : Finset (Fin l)) : Prop :=
  ∀ x : KernelTailCoordinates l i.val → F, kernelTailReceive G i.val R x = 0 → x (mdsTailPivot i) = 0

/-- The MDS synthetic channel recovers its coefficient precisely when at
    most i positions were erased. This includes the last coefficient and
    the empty observation as a special case. -/
theorem kernelTailRecovers_iff_card {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (hMds : kernelMdsTailDistance G) (i : Fin l) (R : Finset (Fin l)) :
    kernelTailRecovers G i R ↔ l - i.val ≤ R.card := by
  classical
  refine ⟨fun h => ?_, fun h x hx => ?_⟩
  · by_contra hR
    have hSmall : R.card ≤ l - (i.val + 1) := by omega
    let y : ↥R → F := fun j => -G i j.val
    obtain ⟨v, hv⟩ := kernelTailReceive_surjective G hMds (i.val + 1) R hSmall y
    let e := mdsTailSuccEquiv i
    let x : KernelTailCoordinates l i.val → F := Sum.elim (fun _ : Unit => 1) v ∘ e.symm
    have hZero : kernelTailReceive G i.val R x = 0 := by
      funext j
      change (∑ r : KernelTailCoordinates l i.val, G r.val j.val * x r) = 0
      rw [← e.sum_comp, Fintype.sum_sum_type]
      have hPivot : (∑ u : Unit, G (e (Sum.inl u)).val j.val * x (e (Sum.inl u))) = G i j.val := by
        simp [x, e, mdsTailSuccEquiv, mdsTailPivot]
      have hRest : (∑ r : KernelTailCoordinates l (i.val + 1),
          G (e (Sum.inr r)).val j.val * x (e (Sum.inr r))) = kernelTailReceive G (i.val + 1) R v j := by
        change _ = ∑ r, G r.val j.val * v r
        apply Finset.sum_congr rfl
        intro r _
        rw [show (e (Sum.inr r)).val = r.val by rfl]
        simp [x]
      rw [hPivot, hRest, hv]
      exact add_neg_cancel _
    have hOne : x (mdsTailPivot i) = 1 := by
      change x (e (Sum.inl ())) = 1
      simp [x]
    exact one_ne_zero (hOne.symm.trans (h x hZero))
  · have hInj := kernelTailReceive_injective G hMds i.val R h
    have hx₀ : x = 0 := hInj (hx.trans (map_zero _).symm)
    rw [hx₀]
    rfl

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
