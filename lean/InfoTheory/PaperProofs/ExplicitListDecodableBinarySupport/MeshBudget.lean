import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.MeshScale

/-! One level, with one slack budget for both linear and unrestricted
outer constructions. Unrestricted maps use twice the target population. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Mesh
open Real Set Nested Outer

variable {p δ : ℝ} {J m k w N : ℕ}

structure Ready (D : Piece p) (δ : ℝ) (J m k w N : ℕ) : Prop where
  block : 0 < m
  rank : 0 < J
  shift : (J:ℝ)/m < δ
  prefixDim : (k:ℝ) = (D.e:ℝ)*m
  width : (w:ℝ) = ((D.e:ℝ)-D.b)*m
  margin : (D.R:ℝ)+4*δ ≤ D.r
  size : 2*log 2+1 ≤ δ*m*log 2
  large : Outer.Large D.rate D.scheme.n w N

variable {D : Piece p} (h : Ready D δ J m k w N)
include h

lemma Ready.delta : 0 < δ := (div_pos (Nat.cast_pos.mpr h.rank) (Nat.cast_pos.mpr h.block)).trans h.shift

lemma Ready.slack {T : ℕ} (hT : 0 < T) (ht : T ≤ 2*D.total w N) (i : Fin D.scheme.n) :
    Outer.slack (2^w) N T (D.cap m k J δ i) (D.g N i) := by
  have hδ := h.delta
  have hs : (D.R:ℝ)+3*δ ≤ D.r := by linarith [h.margin]
  have he := (D.rate_bound h.block h.width N).1
  have ht' := log_le_log (Nat.cast_pos.mpr hT : (0:ℝ)<T) (Nat.cast_le.mpr ht)
  have hm : 0 < D.total w N := by unfold Piece.total; positivity
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)] at ht'
  have hn : (3:ℝ) ≤ N := by exact_mod_cast h.large.length
  have hb := mul_le_mul_of_nonneg_right h.size (Nat.cast_nonneg N)
  have hc : log T ≤ ((D.R:ℝ)+δ)*m*N*log 2 := by
    linarith [ln2,mul_le_mul_of_nonneg_left hn ln2.le]
  have hw : 2*log 2+1 ≤ (D.r-((D.R:ℝ)+δ)-2*δ)*m*log 2 := by
    refine h.size.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ?_ (Nat.cast_nonneg _)) ln2.le)
    linarith [h.margin]
  exact slack_of_loss D.scheme (D.cap m k J δ) (by positivity) hc hw
    (D.cap_bound h.block h.rank h.shift h.prefixDim hs h.width)
    (by linarith [D.valid.pos]) i

lemma Ready.nonlin :
    nonlinearFailure (2^w) N (2*D.total w N) D.scheme.n < 1 := by
  have hs := h.large
  have hu := Nat.floor_le (mul_nonneg D.rate_mem.1.le (Nat.cast_nonneg N))
  have hw : (1:ℝ) ≤ w := by exact_mod_cast hs.width
  have hq : (1:ℝ) < w := by
    have h₁ := mul_le_of_le_one_left (Nat.cast_nonneg w) D.rate_mem.2.le
    linarith [hs.alphabet]
  unfold Piece.total
  apply nonlinear_budget (by positivity) (by positivity) hs.passes
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity),
    log_size,log_two_pow,show (8:ℝ) = 2^3 by norm_num,log_pow]
  push_cast
  have ht := mul_le_mul_of_nonneg_right
    (show (3:ℝ)+⌊D.rate*N⌋₊ ≤ N by linarith [hs.redundancy]) (Nat.cast_nonneg w)
  have hw' : (2:ℝ) ≤ w := by exact_mod_cast (show 2 ≤ w from by exact_mod_cast hq)
  linarith [mul_le_mul_of_nonneg_right (show (4:ℝ)+⌊D.rate*N⌋₊*w ≤ (N:ℝ)*w by linarith) ln2.le]

open Lean in
run_cmd do
  for n in #[``Ready, ``Ready.delta, ``Ready.slack, ``Ready.nonlin] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Mesh
end
