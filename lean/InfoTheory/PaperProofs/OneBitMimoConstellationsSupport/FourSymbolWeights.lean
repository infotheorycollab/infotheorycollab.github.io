import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.TwoRowCorrelation

/-! Exact reconstruction of the four atom masses from the two antipodal representatives. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Real
open scoped BigOperators

variable {n : ℕ}

/-- Representatives of the two orbits, indexed by their intended receive signs. -/
def fourOrthantPoints (p q : Fin n → ℝ) (y : Bool × Bool) : Fin n → ℝ :=
  if y.1 then (if y.2 then p else q) else (if y.2 then -q else -p)

private theorem fourOrthant_signed_moment_eq {a₁ a₂ p q : Fin n → ℝ} {P r : ℝ} (w : Bool × Bool → ℝ)
    (hMom : ∑ i, w i • reconstructionMoments a₁ a₂ (fourOrthantPoints p q i) = ![P,r,0,0]) :
    let a := gaussianSignMean (rowReadout a₁ p)
    let b := gaussianSignMean (rowReadout a₂ p)
    let c := gaussianSignMean (rowReadout a₁ q)
    let d := -gaussianSignMean (rowReadout a₂ q)
    let u := w (true,true)
    let v := w (false,false)
    let j := w (true,false)
    let k := w (false,true)
    a*b*(u+v) - c*d*(j+k) = r ∧ a*(u-v) + c*(j-k) = 0 ∧ b*(u-v) - d*(j-k) = 0 := by
  have hq := congrFun hMom 1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, twoRowCorrelation_eq,
    Fintype.sum_prod_type, Fintype.sum_bool, fourOrthantPoints, if_true,
    Bool.false_eq_true, if_false, rowReadout_neg, gaussianSignMean_odd,
    Matrix.cons_val_one, Matrix.cons_val_zero] at hq
  have hx := congrFun hMom 2
  have hcoord (x : Fin n → ℝ) : reconstructionMoments a₁ a₂ x 2 = gaussianSignMean (rowReadout a₁ x) := rfl
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcoord, Fintype.sum_prod_type,
    Fintype.sum_bool, fourOrthantPoints, rowReadout_neg, gaussianSignMean_odd] at hx
  have hy := congrFun hMom 3
  have hcoord' (x : Fin n → ℝ) : reconstructionMoments a₁ a₂ x 3 = gaussianSignMean (rowReadout a₂ x) := rfl
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcoord', Fintype.sum_prod_type,
    Fintype.sum_bool, fourOrthantPoints, rowReadout_neg, gaussianSignMean_odd] at hy
  dsimp only
  exact ⟨by nlinarith only [hq], by nlinarith only [hx], by nlinarith only [hy]⟩

/-- The zero sign means and the specified correlation determine all four
input weights on two antipodal orbits. -/
theorem fourOrthantWeights_eq {a₁ a₂ p q : Fin n → ℝ} {P r : ℝ} (w : Bool × Bool → ℝ)
    (ha : 0 < gaussianSignMean (rowReadout a₁ p)) (hb : 0 < gaussianSignMean (rowReadout a₂ p))
    (hc : 0 < gaussianSignMean (rowReadout a₁ q)) (hd : gaussianSignMean (rowReadout a₂ q) < 0)
    (hsum : ∑ i, w i = 1)
    (hMom : ∑ i, w i • reconstructionMoments a₁ a₂ (fourOrthantPoints p q i) = ![P,r,0,0]) :
    let mPos := gaussianSignMean (rowReadout a₁ p) * gaussianSignMean (rowReadout a₂ p)
    let mNeg := gaussianSignMean (rowReadout a₁ q) * gaussianSignMean (rowReadout a₂ q)
    w (true,true) = (r - mNeg) / (2 * (mPos - mNeg)) ∧ w (false,false) = w (true,true) ∧
      w (true,false) = (mPos - r) / (2 * (mPos - mNeg)) ∧ w (false,true) = w (true,false) := by
  let a := gaussianSignMean (rowReadout a₁ p)
  let b := gaussianSignMean (rowReadout a₂ p)
  let c := gaussianSignMean (rowReadout a₁ q)
  let d := -gaussianSignMean (rowReadout a₂ q)
  let u := w (true,true)
  let v := w (false,false)
  let j := w (true,false)
  let k := w (false,true)
  have hd₀ : 0 < d := neg_pos.mpr hd
  have hs : u + v + j + k = 1 := by
    rw [Fintype.sum_prod_type] at hsum
    simp only [Fintype.sum_bool] at hsum
    dsimp [u,v,j,k]
    linarith only [hsum]
  obtain ⟨ hq, hx, hy ⟩ : a*b*(u+v) - c*d*(j+k) = r ∧ a*(u-v) + c*(j-k) = 0 ∧
      b*(u-v) - d*(j-k) = 0 := fourOrthant_signed_moment_eq w hMom
  have hjk : j = k := by
    have h : (b*c + a*d) * (j-k) = 0 := by linear_combination b * hx - a * hy
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
      (add_pos (mul_pos hb hc) (mul_pos ha hd₀)).ne')
  have huv : u = v := by
    rw [hjk, sub_self, mul_zero, add_zero] at hx
    exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left ha.ne')
  have hden : 0 < 2 * (a*b + c*d) := mul_pos (by norm_num) (add_pos (mul_pos ha hb) (mul_pos hc hd₀))
  have hu : u = (r + c*d) / (2 * (a*b + c*d)) := by
    apply (eq_div_iff hden.ne').mpr
    rw [← huv] at hs hq
    linear_combination hq + c*d*hs
  have hj : j = (a*b-r) / (2 * (a*b+c*d)) := by
    apply (eq_div_iff hden.ne').mpr
    rw [← hjk] at hs hq
    linear_combination a*b*hs - hq
  have hmNeg : c * gaussianSignMean (rowReadout a₂ q) = -(c*d) := by simp [d]
  change u = (r - c * gaussianSignMean (rowReadout a₂ q)) /
      (2 * (a*b - c * gaussianSignMean (rowReadout a₂ q))) ∧ v = u ∧
    j = (a*b-r) / (2 * (a*b - c * gaussianSignMean (rowReadout a₂ q))) ∧ k = j
  rw [hmNeg, sub_neg_eq_add, sub_neg_eq_add]
  exact ⟨hu, huv.symm, hj, hjk.symm⟩

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  let axioms ← Lean.collectAxioms ``fourOrthantWeights_eq
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "the four-orthant mass equations depend on disallowed axioms: {extra}"
