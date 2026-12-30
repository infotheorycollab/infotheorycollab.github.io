module
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum

/-- Proposition 2(4). A singular square minor on disjoint rows and columns
rules out superregularity. Neither symmetry nor orthogonality is needed. -/
theorem singular_minor {K : Type*} [Field K] {k : ℕ} (P : Matrix (Fin k) (Fin k) K)
    (i : K) (h : 2 * (P.rank + 1) ≤ k) :
    ∃ r c : Fin (P.rank + 1) ↪ Fin k, (∀ a b, r a ≠ c b) ∧
      ((i • (1 - (2 : K) • P)).submatrix r c).det = 0 := by
  let r : Fin (P.rank + 1) ↪ Fin k := ⟨fun a => ⟨a.val, by omega⟩,
    fun a b hab => Fin.ext (congrArg (@Fin.val k) hab)⟩
  let c : Fin (P.rank + 1) ↪ Fin k := ⟨fun a => ⟨a.val + (P.rank + 1), by omega⟩,
    fun a b hab => Fin.ext (Nat.add_right_cancel (congrArg (@Fin.val k) hab))⟩
  have hrc (a b) : r a ≠ c b := by
    intro he
    have hh := congrArg Fin.val he
    change a.val = b.val + (P.rank + 1) at hh
    omega
  have hz : (P.submatrix r c).det = 0 := by
    by_contra hn
    have hr := P.rank_submatrix_le r c
    rw [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin] at hr
    omega
  refine ⟨r,c,hrc,?_⟩
  have he : (i • (1 - (2 : K) • P)).submatrix r c = (-(i * 2)) • P.submatrix r c := by
    ext a b
    simp [Matrix.submatrix_apply, hrc, mul_assoc]
  rw [he, Matrix.det_smul, hz, mul_zero]

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum
