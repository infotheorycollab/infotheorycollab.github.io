import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaStationarity
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaAndLocal
import Mathlib.Analysis.Convex.Deriv

/-! # The precise analytic meaning of the certified envelope root equations -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory

private lemma auxiliaryBlend_mem (g₀ g₁ t : ℝ)
    (h₀ : g₀ ∈ Set.Ioo (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : (1 - t) * g₀ + t * g₁ ∈ Set.Ioo (0 : ℝ) 1 :=
  convex_Ioo (0 : ℝ) 1 h₀ h₁ (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)

/-- The single-auxiliary root gives the exact inner tangent and the common
outer tangent through its two contact points. -/
theorem FJStationarity_envelope_tangencies (z : Fin 4 → ℝ)
    (hOpen : ∀ i, z i ∈ Set.Ioo (0 : ℝ) 1) (hRoot : FJStationarity z = 0) :
    let rL := z 1
    let xL := z 2
    let xR := z 3
    let d := fun t => auxiliaryInfo (z 0) (1 - z 0) t - leftReceiverInfo t
    let s := d rL / rL
    let L := fun t => -(d t) / 2 + s * t
    let R := fun t => d t / 2
    HasDerivAt d s rL ∧ HasDerivAt R (deriv L xL) xR ∧
      R xR = L xL + deriv L xL * (xR - xL) := by
  intro rL xL xR d s L R
  have hEq (i : Fin 4) : FJStationarity z i = 0 := congrFun hRoot i
  have hSym : 1 - z 0 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (hOpen 0).2, sub_lt_self _ (hOpen 0).1⟩
  have hd (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :=
    (auxiliaryInfo_hasDerivAt (z 0) (1 - z 0) t
      (auxiliaryBlend_mem _ _ _ (hOpen 0) hSym ht)).sub (leftReceiverInfo_hasDerivAt t ht)
  have hInner : HasDerivAt d s rL := by
    refine (hd rL (hOpen 1)).congr_deriv ?_
    exact sub_eq_zero.mp (by simpa only [FJStationarity, Matrix.cons_val_zero] using hEq 0)
  have hLeft := ((hd xL (hOpen 2)).neg.div_const (2 : ℝ)).add ((hasDerivAt_id xL).const_mul s)
  have hRight := (hd xR (hOpen 3)).div_const (2 : ℝ)
  have hLeftDeriv : deriv L xL = _ := hLeft.deriv
  refine ⟨hInner, ?_, ?_⟩
  · rw [hLeftDeriv]
    refine hRight.congr_deriv ?_
    have hT := hEq 1
    simp [FJStationarity] at hT
    linarith only [hT]
  · rw [hLeftDeriv]
    have hT := hEq 2
    simp [FJStationarity] at hT
    dsimp only [L, R, s, d, rL, xL, xR]
    linarith only [hT]

/-- The first four equations of the two-auxiliary root system give the exact
inner tangent, common outer tangent and chord, and middle tangent ray. -/
theorem FGKStationarity_envelope_tangencies (lam : ℝ) (z : Fin 6 → ℝ)
    (hOpen : ∀ i, z i ∈ Set.Ioo (0 : ℝ) 1) (hRoot : FGKStationarity lam z = 0) :
    let rL := z 2
    let xL := z 3
    let xR := z 4
    let bR := z 5
    let g := auxiliaryInfo (z 0) (z 1)
    let d := fun t => g t - leftReceiverInfo t
    let s := d rL / rL
    let L := fun t => -((1 - lam) / 2) * d t + s * t
    let R := fun t => ((1 + lam) / 2) * d t
    let B := fun t => ((1 - lam) / 2) * g (1 - t) - ((1 + lam) / 2) * g t
    HasDerivAt d s rL ∧ HasDerivAt R (deriv L xL) xR ∧
      R xR = L xL + deriv L xL * (xR - xL) ∧ HasDerivAt B (B bR / bR) bR := by
  intro rL xL xR bR g d s L R B
  have hEq (i : Fin 6) : FGKStationarity lam z i = 0 := congrFun hRoot i
  have hg (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :=
    auxiliaryInfo_hasDerivAt (z 0) (z 1) t (auxiliaryBlend_mem _ _ _ (hOpen 0) (hOpen 1) ht)
  have hd (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) := (hg t ht).sub (leftReceiverInfo_hasDerivAt t ht)
  have hInner : HasDerivAt d s rL := by
    refine (hd rL (hOpen 2)).congr_deriv ?_
    exact sub_eq_zero.mp (by simpa only [FGKStationarity, Matrix.cons_val_zero] using hEq 0)
  have hLeft := ((hd xL (hOpen 3)).const_mul (-((1 - lam) / 2))).add ((hasDerivAt_id xL).const_mul s)
  have hRight := (hd xR (hOpen 4)).const_mul ((1 + lam) / 2)
  have hLeftDeriv : deriv L xL = _ := hLeft.deriv
  have hSlope : HasDerivAt R (deriv L xL) xR := by
    rw [hLeftDeriv]
    refine hRight.congr_deriv ?_
    have hT := hEq 1
    simp [FGKStationarity] at hT
    linarith only [hT]
  have hChord : R xR = L xL + deriv L xL * (xR - xL) := by
    rw [hLeftDeriv]
    have hT := hEq 2
    simp [FGKStationarity] at hT
    dsimp only [L, R, s, d, g, rL, xL, xR]
    linarith only [hT]
  have hb : 1 - bR ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (hOpen 5).2, sub_lt_self _ (hOpen 5).1⟩
  have hFlip : HasDerivAt (fun t : ℝ => 1 - t) (-1) bR := (hasDerivAt_id bR).const_sub 1
  have hB := (((hg (1 - bR) hb).comp_of_eq bR hFlip rfl).const_mul ((1 - lam) / 2)).sub
    ((hg bR (hOpen 5)).const_mul ((1 + lam) / 2))
  have hBcontact : HasDerivAt B (B bR / bR) bR := by
    refine hB.congr_deriv ?_
    have hT := hEq 3
    simp [FGKStationarity] at hT
    have hbne : bR ≠ 0 := (hOpen 5).1.ne'
    apply (eq_div_iff hbne).mpr
    dsimp only [B, g, bR]
    linear_combination hT
  exact ⟨hInner, hSlope, hChord, hBcontact⟩

/-- The exact contact derivative extends the supporting line to the full
interval on which the numerical curvature test proves concavity. -/
theorem concave_le_tangent_of_hasDerivAt {f : ℝ → ℝ} {S : Set ℝ} {a b m : ℝ}
    (hConc : ConcaveOn ℝ S f) (ha : a ∈ S) (hb : b ∈ S) (hD : HasDerivAt f m a) :
    f b ≤ f a + m * (b - a) := by
  rcases lt_trichotomy a b with h | h | h
  · have hs := hConc.neg.le_slope_of_hasDerivAt ha hb h hD.neg
    rw [slope_def_field] at hs
    have hs' := (le_div_iff₀ (sub_pos.mpr h)).mp hs
    simp only [Pi.neg_apply] at hs'
    linarith only [hs']
  · subst b
    simp
  · have hs := hConc.neg.slope_le_of_hasDerivAt hb ha h hD.neg
    rw [slope_def_field] at hs
    have hs' := (div_le_iff₀ (sub_pos.mpr h)).mp hs
    simp only [Pi.neg_apply] at hs'
    linarith only [hs']

/-- The cutoff used in the inner interval check needs no extra positivity test
near the root. The exact tangent and the certified concave tail cover that interval. -/
theorem inner_majorant_of_tangent_and_intervals
    (d : ℝ → ℝ) {r k : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (hk : k ≤ r)
    (hLeft : ∀ t ∈ Set.Icc (0 : ℝ) k, d t ≤ d r / r * t)
    (hTail : ConcaveOn ℝ (Set.Icc k 1) d) (hD : HasDerivAt d (d r / r) r) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (piecewiseMajorant d r (d r / r)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, d t ≤ piecewiseMajorant d r (d r / r) t := by
  have hContact : d r / r * r = d r := div_mul_cancel₀ _ hr₀.ne'
  have hTangent (t : ℝ) (ht : t ∈ Set.Icc k 1) : d t ≤ d r + d r / r * (t - r) :=
    concave_le_tangent_of_hasDerivAt hTail ⟨hk, hr₁.le⟩ ht hD
  have hSub : Set.Icc r 1 ⊆ Set.Icc k 1 := fun _ h => ⟨hk.trans h.1, h.2⟩
  have hRight : ConcaveOn ℝ (Set.Icc r 1) d := by
    refine ⟨convex_Icc r 1, ?_⟩
    intro x hx y hy a b ha hb hab
    exact hTail.2 (hSub hx) (hSub hy) ha hb hab
  apply piecewiseMajorant_concave_and_ge hr₀ hr₁ ?_ hRight
    (fun t ht => hTangent t (hSub ht))
  intro t ht
  by_cases htk : t ≤ k
  · exact hLeft t ⟨ht.1, htk⟩
  · have h := hTangent t ⟨(le_of_not_ge htk), ht.2.trans hr₁.le⟩
    linarith only [h, hContact]

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.FJStationarity_envelope_tangencies,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.FGKStationarity_envelope_tangencies,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.concave_le_tangent_of_hasDerivAt,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.inner_majorant_of_tangent_and_intervals] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
