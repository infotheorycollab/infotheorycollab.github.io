import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.FrameTrial

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral.Ensemble
open Matrix Measured Set Real Unitary
open scoped Classical Matrix MatrixOrder ComplexOrder
variable {U D : Type} [Fintype U] [Fintype D] [DecidableEq D]

def affineOp (M : Op D) (t : ℝ) := ((1-t:ℝ):ℂ) • (1 : Op D) + (t:ℂ) • M

lemma affine_pos {M : Op D} (h : M.PosSemidef) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (affineOp M t).PosDef :=
  (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (sub_pos.mpr ht.2))).add_posSemidef
    (h.smul (Complex.zero_le_real.mpr ht.1.le))

lemma coordinates (V : unitary (Op D)) (x y : D → ℂ) :
    star (V.valᴴ *ᵥ x) ⬝ᵥ (V.valᴴ *ᵥ y) = star x ⬝ᵥ y := by
  rw [star_mulVec,conjTranspose_conjTranspose,← dotProduct_mulVec,mulVec_mulVec,
    ← Matrix.star_eq_conjTranspose,V.property.2,Matrix.one_mulVec]

lemma cross_coords (V : unitary (Op D)) (x y : D → ℂ) :
    ∑ i, Midpoint.cross ((V.valᴴ *ᵥ x) i) ((V.valᴴ *ᵥ y) i) = (star x ⬝ᵥ y).re := by
  rw [← coordinates V x y]
  simp [dotProduct,Complex.mul_re,Midpoint.cross]

lemma operator_coords {M : Op D} (h : M.IsHermitian) (t : ℝ) (y : D → ℂ) :
    let V := h.eigenvectorUnitary
    ∑ i, Midpoint.den (h.eigenvalues i) t * Midpoint.mass ((V.valᴴ *ᵥ y) i) =
      (star y ⬝ᵥ (affineOp M t *ᵥ y)).re := by
  let V := h.eigenvectorUnitary
  let R : Op D := Matrix.diagonal (RCLike.ofReal ∘ h.eigenvalues)
  have he : V.valᴴ * M = R * V.valᴴ := by
    have h' := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [conjStarAlgAut_star_apply] at h'
    change star V.val * M * V.val = R at h'
    rw [← Matrix.star_eq_conjTranspose,← h',Matrix.mul_assoc _ V.val,V.property.2,Matrix.mul_one]
  have hy : V.valᴴ *ᵥ (affineOp M t *ᵥ y) =
      ((1-t:ℝ):ℂ) • (V.valᴴ *ᵥ y) + (t:ℂ) • (R *ᵥ (V.valᴴ *ᵥ y)) := by
    rw [affineOp,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,mulVec_add,mulVec_smul,
      mulVec_smul,mulVec_mulVec y V.valᴴ M,he,← mulVec_mulVec y R V.valᴴ]
  dsimp only
  rw [← coordinates V y (affineOp M t *ᵥ y),hy,dotProduct,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [-Matrix.mulVec_mulVec,V,R,Matrix.mulVec_diagonal,Midpoint.den,Midpoint.mass,Complex.mul_re,Complex.mul_im]
  <;> ring

variable (E : Ensemble U D)

def test (w : U → ℝ) (x y : D → ℂ) (t : ℝ) :=
  1 - 2*(star x ⬝ᵥ y).re + (star y ⬝ᵥ (affineOp (E.state w) t *ᵥ y)).re

theorem matrix_certificate (z : U → D → ℂ)
    (hz : ∀ u, E.A u = vecMulVec (z u) (star (z u)))
    {w : U → ℝ} (hw : w ∈ laws Finset.univ) (hp : ∀ u, 0 < w u)
    (g : Midpoint.Grid) (y : U → ℕ → D → ℂ) (u : U) :
    entry (E.model.M w) w u ≤
      (∑ j ∈ Finset.range g.m, g.weight j * E.test w (z u) (y u j) (g.t j)) - log (w u) := by
  let V := E.chosen w
  refine (E.certificate z hz hw hp g (fun i j => V.valᴴ *ᵥ y i j) u).trans_eq ?_
  unfold Midpoint.trial test
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show E.chosen w = V from rfl,cross_coords]
  exact congrArg (fun t => g.weight j * (1 - 2*(star (z u) ⬝ᵥ y u j).re + t))
    (operator_coords (E.hermitian w) (g.t j) (y u j))

open Lean in
run_cmd do
  for n in #[``affine_pos,``coordinates,``operator_coords,``matrix_certificate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral.Ensemble
end
