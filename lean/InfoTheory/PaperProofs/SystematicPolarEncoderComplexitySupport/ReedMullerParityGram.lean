import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.SpectralReedMullerProjection
import Mathlib.Algebra.CharP.Two

/-! Orthogonality of low-weight Reed--Muller columns and the parity Gram identity. -/

open Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem common_zero_of_weight_sum_lt {m : ℕ} (u v : Word m)
    (h : wordWeight u + wordWeight v < m) : ∃ i, u i = false ∧ v i = false := by
  by_contra! hh
  have hcoord (i : Fin m) : (1 : ℕ) ≤ (if u i then 1 else 0) + (if v i then 1 else 0) := by
    cases hu : u i <;> cases hv : v i <;> simp_all
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hcoord i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_add_distrib] at hs
  change m ≤ wordWeight u + wordWeight v at hs
  exact (not_le_of_gt h) hs

private theorem rm_gram_entry_zero {m : ℕ} (u v : Word m)
    (h : wordWeight u + wordWeight v < m) : ((zeta m)ᵀ * zeta m) u v = 0 := by
  classical
  let g (i : Fin m) (b : Bool) : ZMod 2 :=
    (if u i ≤ b then 1 else 0) * (if v i ≤ b then 1 else 0)
  have hs := Finset.sum_prod_piFinset (Finset.univ : Finset Bool) g
  rw [Fintype.piFinset_univ] at hs
  calc
    _ = ∑ w : Word m, ∏ i, g i (w i) := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro w _
      simp only [Matrix.transpose_apply, zeta_entry_prod, ← Finset.prod_mul_distrib, g]
    _ = ∏ i, ∑ b : Bool, g i b := hs
    _ = 0 := by
      obtain ⟨i, hu, hv⟩ := common_zero_of_weight_sum_lt u v h
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      have htwo : (2 : ZMod 2) = 0 := by decide
      simp [g, hu, hv, htwo]

/-- For degrees strictly below half the ambient depth, the systematic
Reed--Muller parity map has identity Gram matrix. -/
theorem rm_parity_gram_eq_one {m r : ℕ} (hm : 2 * r < m) :
    let p := fun v : Word m => wordWeight v ≤ r
    (parityMap (zeta m) p)ᵀ * parityMap (zeta m) p = 1 := by
  classical
  let p := fun v : Word m => wordWeight v ≤ r
  let A := (zeta m).toBlock p p
  let B := (zeta m).toBlock (fun v => ¬ p v) p
  have hzero := zeta_zero_outside (p := p) (fun x y hxy hx => (wordWeight_mono hxy).trans hx)
  have hA : A * A = 1 := selectedBlock_involutive (zeta m) p (zeta_involutive m) hzero
  have hAt : Aᵀ * Aᵀ = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using
      congrArg Matrix.transpose hA
  have hgram : ((zeta m)ᵀ * zeta m).toBlock p p = 0 := by
    ext u v
    change ((zeta m)ᵀ * zeta m) u.val v.val = 0
    have hu : wordWeight u.val ≤ r := u.property
    have hv : wordWeight v.val ≤ r := v.property
    exact rm_gram_entry_zero u.val v.val (by omega)
  have hsplit : Aᵀ * A + Bᵀ * B = 0 := by
    exact (Matrix.toBlock_mul_eq_add p p p (zeta m)ᵀ (zeta m)).symm.trans hgram
  have hBB : Bᵀ * B = Aᵀ * A := by
    ext i j
    have h := congrFun (congrFun hsplit i) j
    exact (CharTwo.add_eq_zero.mp h).symm
  have hP : parityMap (zeta m) p = B * A :=
    (parityMap_eq_products (zeta m) p (zeta_involutive m) hzero).1
  change (parityMap (zeta m) p)ᵀ * parityMap (zeta m) p = 1
  rw [hP]
  calc
    _ = Aᵀ * (Bᵀ * B) * A := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (Aᵀ * Aᵀ) * (A * A) := by rw [hBB]; simp [Matrix.mul_assoc]
    _ = 1 := by rw [hAt, hA, one_mul]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
