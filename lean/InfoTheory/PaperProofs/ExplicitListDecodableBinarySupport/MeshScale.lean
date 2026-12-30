import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.MeshAgreement
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.MeshSingle

/-! Exact rate accounting for one level of width w bits. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Mesh
open Real Set Nested Outer

variable {p δ : ℝ} (D : Piece p) {J m k w N : ℕ}

def Piece.rate := (D.R:ℝ)/((D.e:ℝ)-D.b)
def Piece.cap (m k J : ℕ) (δ : ℝ) (i : Fin D.scheme.n) :=
  (2:ℕ)^listExponent m k J (D.t i) δ
def Piece.g (N : ℕ) (i : Fin D.scheme.n) := ⌈D.scheme.a i*N⌉₊
def Piece.total (w N : ℕ) := ((2:ℕ)^w)^⌊D.rate*N⌋₊

lemma Piece.rate_mem : D.rate ∈ Ioo (0:ℝ) 1 :=
  ⟨div_pos D.valid.pos (sub_pos.mpr D.width),
    (div_lt_one (sub_pos.mpr D.width)).mpr D.valid.width⟩

lemma Piece.rate_bound (hm : 0 < m) (hw : (w:ℝ) = ((D.e:ℝ)-D.b)*m) (N : ℕ) :
    log (D.total w N) ≤ (D.R:ℝ)*m*N*log 2 ∧
    (D.R:ℝ)*m*N*log 2 - w*log 2 < log (D.total w N) := by
  rw [Piece.total,log_size]
  have hv : D.rate*w = (D.R:ℝ)*m := by
    rw [hw,Piece.rate,← mul_assoc,div_mul_cancel₀ _ (sub_pos.mpr D.width).ne']
  have ht := mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg D.rate_mem.1.le
    (Nat.cast_nonneg N))) (Nat.cast_nonneg w : (0:ℝ) ≤ w)
  constructor
  · linarith [mul_le_mul_of_nonneg_right (show (⌊D.rate*N⌋₊:ℝ)*w ≤ (D.R:ℝ)*m*N by
      linarith [congrArg (fun x : ℝ => x*N) hv]) ln2.le]
  · have hw' : 0 < w := Nat.cast_pos.mp (show (0:ℝ) < w by rw [hw];exact mul_pos (sub_pos.mpr D.width) (Nat.cast_pos.mpr hm))
    have hs := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (D.rate*N))
      (Nat.cast_pos.mpr hw' : (0:ℝ)<w)
    linarith [mul_lt_mul_of_pos_right (show (D.R:ℝ)*m*N-w < (⌊D.rate*N⌋₊:ℝ)*w by
      linarith [congrArg (fun x : ℝ => x*N) hv]) ln2]

lemma Piece.cap_bound (hm : 0 < m) (hJ : 0 < J) (hd : (J:ℝ)/m < δ)
    (he : (k:ℝ) = (D.e:ℝ)*m) (hδ : (D.R:ℝ)+3*δ ≤ D.r)
    (hw : (w:ℝ) = ((D.e:ℝ)-D.b)*m) (i : Fin D.scheme.n) :
    (D.d i-2*δ)*m*log 2 ≤ log ((2:ℕ)^w:ℕ)-log (D.cap m k J δ i) := by
  have ht := (by positivity : (0:ℝ) < (J:ℝ)/m).trans hd
  have hc : δ ≤ c (D.t i) := by linarith [D.valid.pos,(D.bounds i).1,(D.bounds i).2.2]
  have hu := lambda_gap hm hJ hd hc he D.width
  have hs := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg m)
  have hg : (D.d i-2*δ)*m ≤ (w:ℝ)-listExponent m k J (D.t i) δ := by
    refine hs.trans_eq ?_
    rw [hw,lambda,mul_right_comm, mul_sub,mul_one,
      mul_div_cancel₀ _ (mul_pos (sub_pos.mpr D.width) (Nat.cast_pos.mpr hm)).ne']
  rw [Piece.cap,log_two_pow,log_two_pow,← sub_mul]
  exact mul_le_mul_of_nonneg_right hg ln2.le

open Lean in
run_cmd do
  for n in #[``Piece.rate, ``Piece.cap, ``Piece.g, ``Piece.total, ``Piece.rate_mem,
      ``Piece.rate_bound, ``Piece.cap_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Mesh
end
