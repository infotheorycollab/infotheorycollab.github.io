import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.NestedProject

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators

open InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed


/-- Prefix dimension retained when applying the constant-list bound. -/
def cut (m k : ℕ) (t δ : ℝ) := min k ⌊(c t-δ)*m⌋₊

def listExponent (m k J : ℕ) (t δ : ℝ) := J-1+k-cut m k t δ

def lambda (m k J : ℕ) (t δ b e : ℝ) :=
  (listExponent m k J t δ : ℝ) / ((e-b)*m)

variable {m k J : ℕ} {b e t δ : ℝ}

lemma cut_bounds (hd : 0 ≤ δ) (hc : δ ≤ c t) (he : (k:ℝ) = e*m) :
    ((cut m k t δ:ℝ) ≤ (c t-δ)*m) ∧
      min (c t) e * m - δ*m - 1 ≤ (cut m k t δ:ℝ) := by
  rw [cut,Nat.cast_min,he]
  have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  refine ⟨(min_le_right _ _).trans (Nat.floor_le (mul_nonneg (sub_nonneg.mpr hc) hm)),?_⟩
  refine le_min ?_ ?_
  · linarith [mul_le_mul_of_nonneg_right (min_le_right (c t) e) hm,
      mul_nonneg hd hm]
  · linarith [mul_le_mul_of_nonneg_right (min_le_left (c t) e) hm,
      Nat.lt_floor_add_one ((c t-δ)*m)]

lemma lambda_gap (hm : 0 < m) (hJ : 0 < J) (hd : (J:ℝ)/m < δ)
    (hc : δ ≤ c t) (he : (k:ℝ) = e*m) (hb : b < e) :
    min (c t) e - b - 2*δ ≤ (e-b)*(1-lambda m k J t δ b e) := by
  have hp : 0 < (m:ℝ) := by positivity
  have hJ' := (div_lt_iff₀ hp).mp hd
  have hδ : 0 ≤ δ := (by positivity : 0 ≤ (J:ℝ)/m).trans hd.le
  have h := (cut_bounds hδ hc he).2
  have hu : cut m k t δ ≤ k := min_le_left _ _
  have hl : (listExponent m k J t δ:ℝ) =
      (J:ℝ)-1+k-(cut m k t δ:ℝ) := by
    rw [listExponent,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_one]
  rw [lambda,hl,mul_sub,mul_one,show (e-b)*(((J:ℝ)-1+k-(cut m k t δ:ℝ))/((e-b)*m)) =
    ((J:ℝ)-1+k-(cut m k t δ:ℝ))/m by have := sub_pos.mpr hb; field_simp]
  rw [le_sub_comm,div_le_iff₀ hp]
  linarith

lemma lambda_identity {w : ℕ} (hm : 0 < m) (hb : b < e) (hw : (w:ℝ) = (e-b)*m) :
    ((2:ℝ)^w) ^ lambda m k J t δ b e = (2:ℝ)^listExponent m k J t δ := by
  have hp : 0 < (e-b)*m := mul_pos (sub_pos.mpr hb) (by positivity)
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),hw,lambda,
    mul_div_cancel₀ _ hp.ne',Real.rpow_natCast]


open Lean in
run_cmd do
  for n in #[``cut_bounds, ``lambda_gap, ``lambda_identity] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
end
