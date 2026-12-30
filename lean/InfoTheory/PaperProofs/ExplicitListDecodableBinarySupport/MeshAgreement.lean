import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.MeshDesign
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.NestedAgreement

/-! Transfer the area certificate to the agreement threshold of a
conditional explicit family. The same slack works at every mesh point. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Mesh
open Real Set Nested

variable {p δ : ℝ} (D : Piece p) {J m k : ℕ}

def Piece.t (i : Fin D.scheme.n) := node D.scheme.w i.val

def Piece.d (i : Fin D.scheme.n) := min (c (D.t i)) D.e - D.b

lemma Piece.width : (D.b:ℝ) < D.e := sub_pos.mp (D.valid.pos.trans D.valid.width)

lemma Piece.product (i : Fin D.scheme.n) : D.scheme.a i * D.d i = D.r := D.scheme.product i

lemma Piece.bounds (i : Fin D.scheme.n) : D.r ≤ D.d i ∧ D.d i ≤ 1 ∧ D.d i ≤ c (D.t i) := by
  have hp := (D.valid.pos.trans D.margin.1).trans_eq (D.product i).symm
  have ha := D.scheme.frac i
  have hd := pos_of_mul_pos_right hp ha.1.le
  refine ⟨(D.product i).ge.trans (mul_le_of_le_one_left hd.le ha.2),?_⟩
  unfold Piece.d
  have h := sub_le_self (min (c (D.t i)) D.e) D.valid.left
  exact ⟨h.trans ((min_le_right _ _).trans D.valid.right),h.trans (min_le_left _ _)⟩

lemma Piece.agreement (hm : 0 < m) (hJ : 0 < J) (hd : (J:ℝ)/m < δ)
    (he : (k:ℝ) = D.e*m) (hδ : (D.R:ℝ)+3*δ ≤ D.r) (i : Fin D.scheme.n) :
    let l := lambda m k J (D.t i) δ D.b D.e
    l ∈ Ico (0:ℝ) 1 ∧ ((D.R:ℝ)/(D.e-D.b))/(1-l)+δ ≤ D.scheme.a i := by
  obtain ⟨hb,hu,hc⟩ := D.bounds i
  have ha := D.scheme.frac i
  have hp := D.valid.pos
  have ht := (by positivity : (0:ℝ) < (J:ℝ)/m).trans hd
  have hs : (D.R:ℝ) < D.d i-2*δ := by linarith
  obtain ⟨hl,hw⟩ := Nested.agreement hm hJ hd (by linarith : δ ≤ c (D.t i)) he
    D.width hp hs
  refine ⟨hl,le_trans (add_le_add_left hw δ) ?_⟩
  rw [← le_sub_iff_add_le]
  apply (div_le_iff₀ (hp.trans hs)).mpr
  change (D.R:ℝ) ≤ (D.scheme.a i-δ)*(D.d i-2*δ)
  linarith [D.product i,mul_le_mul_of_nonneg_left hu ht.le,
    mul_le_mul_of_nonneg_left ha.2 ht.le,sq_nonneg δ]

open Lean in
run_cmd do
  for n in #[``Piece.t, ``Piece.d, ``Piece.width, ``Piece.product, ``Piece.bounds,
      ``Piece.agreement] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Mesh
end
