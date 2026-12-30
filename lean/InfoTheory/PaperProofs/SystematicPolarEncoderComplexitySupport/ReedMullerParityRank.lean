import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.InvolutionBlockRank
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.ReedMullerParityBlocks
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.SpectralBandCard

/-! The exact rank formula for the self-dual complemented Reed--Muller parity matrix. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def tailWord {m : ℕ} (w : Word (m + 1)) : Word m := fun i => w i.succ

private theorem cons_tailWord {m : ℕ} (w : Word (m + 1)) :
    Fin.cons (w 0) (tailWord w) = w := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem wordWeight_head_tail {m : ℕ} (w : Word (m + 1)) :
    wordWeight w = (if w 0 then 1 else 0) + wordWeight (tailWord w) := by
  calc
    _ = wordWeight (Fin.cons (w 0) (tailWord w)) := congrArg wordWeight (cons_tailWord w).symm
    _ = _ := wordWeight_cons _ _

private def rmHeadExtract (r : ℕ) (u : SelfDualRMInfo r) : RMZeroHead r ⊕ RMOneHead r :=
  if h : u.val 0 = false then .inl ⟨tailWord u.val, by
    have hu := u.property
    rw [wordWeight_head_tail, h] at hu
    simpa using hu⟩
  else .inr ⟨tailWord u.val, by
    have h' : u.val 0 = true := by cases he : u.val 0 <;> simp_all
    have hu := u.property
    rw [wordWeight_head_tail, h'] at hu
    simpa [add_comm] using hu⟩

private def rmHeadSplit (r : ℕ) : RMZeroHead r ⊕ RMOneHead r ≃ SelfDualRMInfo r where
  toFun := Sum.elim (rmHeadZero r) (rmHeadOne r)
  invFun := rmHeadExtract r
  left_inv u := by
    cases u <;> rfl
  right_inv u := by
    apply Subtype.ext
    unfold rmHeadExtract
    split_ifs with h
    · simpa only [h, Sum.elim_inl, rmHeadZero] using cons_tailWord u.val
    · have h' : u.val 0 = true := by cases he : u.val 0 <;> simp_all
      simpa only [h', Sum.elim_inr, rmHeadOne] using cons_tailWord u.val

/-- The rank of `Q + I` is exactly the number of retained one-head columns. -/
theorem complementedParity_rank_add_one_eq_oneHead (r : ℕ) :
    ((complementedParity r) + 1).rank = Fintype.card (RMOneHead r) := by
  classical
  let e := rmHeadSplit r
  let Q := (complementedParity r).submatrix e e
  let A := (complementedParity r).submatrix (rmHeadZero r) (rmHeadZero r)
  let B := (complementedParity r).submatrix (rmHeadZero r) (rmHeadOne r)
  have hOne : (1 : Matrix (SelfDualRMInfo r) (SelfDualRMInfo r) (ZMod 2)).submatrix e e = 1 := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]
  have hQ : Q ^ 2 = 1 := by
    unfold Q
    rw [pow_two, Matrix.submatrix_mul_equiv, complementedParity_involutive, hOne]
  have hblock : Q = fromBlocks A B Bᵀ 0 := by
    ext u v
    cases u with
    | inl u => cases v <;> rfl
    | inr u =>
      cases v with
      | inl v =>
        change complementedParity r (rmHeadOne r u) (rmHeadZero r v) =
          complementedParity r (rmHeadZero r v) (rmHeadOne r u)
        exact congrFun (congrFun (complementedParity_symmetric r) (rmHeadZero r v)) (rmHeadOne r u)
      | inr v => exact complementedParity_oneHead_zero r u v
  have h := rank_add_one_of_involution_blocks A B (complementedParity_zeroHead_idempotent r)
    (by rwa [← hblock])
  rw [← hblock] at h
  have hr := Matrix.rank_submatrix ((complementedParity r) + 1) e e
  change (Q + (1 : Matrix (SelfDualRMInfo r) (SelfDualRMInfo r) (ZMod 2)).submatrix e e).rank = _ at hr
  rw [hOne] at hr
  exact hr.symm.trans h

/-- The cardinality on the right of the parity rank formula is the binomial
dimension of the order-`r - 1` code in depth `2r`, zero when `r = 0`. -/
theorem rmOneHead_card_binomial (r : ℕ) :
    Fintype.card (RMOneHead r) = ∑ j ∈ Finset.range r, (2 * r).choose j := by
  classical
  let e := Equiv.subtypeEquivRight (p := fun w : Word (2 * r) => wordWeight w + 1 ≤ r)
    (q := fun w : Word (2 * r) => wordWeight w ∈ Finset.range r) (fun w => by
      rw [Finset.mem_range]
      omega)
  exact (Fintype.card_congr e).trans (wordBand_fintypeCard (2 * r) (Finset.range r))

theorem complementedParity_rank_add_one (r : ℕ) :
    ((complementedParity r) + 1).rank = ∑ j ∈ Finset.range r, (2 * r).choose j :=
  (complementedParity_rank_add_one_eq_oneHead r).trans (rmOneHead_card_binomial r)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
