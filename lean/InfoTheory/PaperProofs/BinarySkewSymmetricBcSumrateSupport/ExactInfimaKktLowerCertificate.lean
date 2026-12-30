import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaKktIntervals

/-! # Uniform KKT minorants from finite scalar subdivision -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory RootInterval

/-- The priors, chord weights, reflection flag, and supporting affine line
of the one-dimensional lower certificate. -/
structure KktLowerData (n : ℕ) where
  priors : Fin n → ℚ
  weights : Fin n → ℚ
  symmetric : Bool
  multiplier₀ : ℚ
  multiplier₁ : ℚ

namespace KktLowerData

variable {n : ℕ}

noncomputable def gap (K : KktLowerData n) (x : ℝ) : ℝ :=
  let f := kktLinearKernel K.priors K.weights
  (if K.symmetric then (f x + f (1 - x)) / 2 else f x) -
    ((K.multiplier₀ : ℝ) * x + (K.multiplier₁ : ℝ) * (1 - x))

private noncomputable def slope (K : KktLowerData n) (x : ℝ) : ℝ :=
  let f := deriv (kktLinearKernel K.priors K.weights)
  (if K.symmetric then (f x - f (1 - x)) / 2 else f x) -
    ((K.multiplier₀ : ℝ) - (K.multiplier₁ : ℝ))

private theorem gap_hasDerivAt (K : KktLowerData n)
    (hp : ∀ j, (K.priors j : ℝ) ∈ Set.Icc 0 1) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt K.gap (K.slope x) x := by
  let f := kktLinearKernel K.priors K.weights
  have hF (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt f (deriv f t) t :=
    (kktLinearKernel_hasDerivAt K.priors K.weights hp ht).differentiableAt.hasDerivAt
  have hAt := hF x hx
  have hFlip : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
  have hAtFlip := (hF (1 - x) ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩).comp x hFlip
  have hAffine : HasDerivAt (fun t : ℝ => (K.multiplier₀ : ℝ) * t + (K.multiplier₁ : ℝ) * (1 - t))
      ((K.multiplier₀ : ℝ) - (K.multiplier₁ : ℝ)) x := by
    refine (((hasDerivAt_id x).const_mul (K.multiplier₀ : ℝ)).add
      (hFlip.const_mul (K.multiplier₁ : ℝ))).congr_deriv ?_
    ring
  cases h : K.symmetric
  · have hGap : K.gap = fun t => f t -
        ((K.multiplier₀ : ℝ) * t + (K.multiplier₁ : ℝ) * (1 - t)) := by
      funext t
      simp only [gap, h, Bool.false_eq_true, ↓reduceIte, f]
    rw [hGap]
    simpa only [slope, h, Bool.false_eq_true, ↓reduceIte, Pi.sub_def, f] using hAt.sub hAffine
  · have hAvg : HasDerivAt (fun t => (f t + f (1 - t)) / 2)
        ((deriv f x - deriv f (1 - x)) / 2) x := by
      have hD := ((hAt.add hAtFlip).div_const 2).congr_deriv (by ring :
        (deriv f x + deriv f (1 - x) * -1) / 2 = (deriv f x - deriv f (1 - x)) / 2)
      simpa only [Pi.add_def, Function.comp_def] using hD
    have hGap : K.gap = fun t => (f t + f (1 - t)) / 2 -
        ((K.multiplier₀ : ℝ) * t + (K.multiplier₁ : ℝ) * (1 - t)) := by
      funext t
      simp only [gap, h, ↓reduceIte, f]
    rw [hGap]
    simpa only [slope, h, ↓reduceIte, Pi.sub_def, f] using hAvg.sub hAffine

private def reflected (X : RootInterval) : RootInterval := (point 1).sub X

private theorem reflected_contains {X : RootInterval} {x : ℝ} (hx : X.Contains x) :
    (reflected X).Contains (1 - x) := by
  simpa only [reflected, Rat.cast_one] using sub_contains (point_contains 1) hx

private def affineInterval (K : KktLowerData n) (X : RootInterval) : RootInterval :=
  ((point K.multiplier₀).mul X).add ((point K.multiplier₁).mul (reflected X))

private theorem affineInterval_contains (K : KktLowerData n) {X : RootInterval} {x : ℝ}
    (hx : X.Contains x) :
    (K.affineInterval X).Contains
      ((K.multiplier₀ : ℝ) * x + (K.multiplier₁ : ℝ) * (1 - x)) :=
  add_contains (mul_contains (point_contains K.multiplier₀) hx)
    (mul_contains (point_contains K.multiplier₁) (reflected_contains hx))

private def averageIntervals (A B : RootInterval) : RootInterval := (A.add B).mul (point (1 / 2))

private theorem averageIntervals_contains {A B : RootInterval} {a b : ℝ}
    (ha : A.Contains a) (hb : B.Contains b) : (averageIntervals A B).Contains ((a + b) / 2) := by
  have hHalf := point_contains (1 / 2)
  push_cast at hHalf
  simpa only [averageIntervals, div_eq_mul_inv, one_mul] using mul_contains (add_contains ha hb) hHalf

/-- Direct value enclosure, valid at the likelihood endpoints whenever the
entropy-term interval calculation succeeds. -/
def valueInterval (K : KktLowerData n) (bits : ℕ) (X : RootInterval) : Option RootInterval := do
  let A ← kktLinearKernelInterval bits K.priors K.weights X
  if K.symmetric then
    let B ← kktLinearKernelInterval bits K.priors K.weights (reflected X)
    return (averageIntervals A B).sub (K.affineInterval X)
  else
    return A.sub (K.affineInterval X)

theorem valueInterval_contains (K : KktLowerData n) (bits : ℕ) {X I : RootInterval} {x : ℝ}
    (hx : X.Contains x) (hI : K.valueInterval bits X = some I) :
    I.Contains (K.gap x) := by
  cases hA : kktLinearKernelInterval bits K.priors K.weights X with
  | none => simp [valueInterval, hA] at hI
  | some A =>
    have hAv := kktLinearKernelInterval_contains bits K.priors K.weights hx hA
    cases hS : K.symmetric
    · simp [valueInterval, hA, hS] at hI
      subst I
      simpa only [gap, hS, Bool.false_eq_true, ↓reduceIte] using sub_contains hAv (K.affineInterval_contains hx)
    · cases hB : kktLinearKernelInterval bits K.priors K.weights (reflected X) with
      | none => simp [valueInterval, hA, hS, hB] at hI
      | some B =>
        simp [valueInterval, hA, hS, hB] at hI
        subst I
        have hBv := kktLinearKernelInterval_contains bits K.priors K.weights (reflected_contains hx) hB
        simpa only [gap, hS, ↓reduceIte] using sub_contains (averageIntervals_contains hAv hBv)
          (K.affineInterval_contains hx)

/-- Derivative enclosure on an interior likelihood interval. -/
def slopeInterval (K : KktLowerData n) (bits : ℕ) (X : RootInterval) : Option RootInterval := do
  let A ← kktLinearKernelSlopeInterval bits K.priors K.weights X
  let M := point (K.multiplier₀ - K.multiplier₁)
  if K.symmetric then
    let B ← kktLinearKernelSlopeInterval bits K.priors K.weights (reflected X)
    return (averageIntervals A B.neg).sub M
  else
    return A.sub M

theorem slopeInterval_contains (K : KktLowerData n) (bits : ℕ) {X I : RootInterval} {x : ℝ}
    (hp : ∀ j, (K.priors j : ℝ) ∈ Set.Icc 0 1) (hx : X.Contains x)
    (hOpen : x ∈ Set.Ioo (0 : ℝ) 1) (hI : K.slopeInterval bits X = some I) :
    I.Contains (deriv K.gap x) := by
  rw [(K.gap_hasDerivAt hp hOpen).deriv]
  have hLine := point_contains (K.multiplier₀ - K.multiplier₁)
  push_cast at hLine
  cases hA : kktLinearKernelSlopeInterval bits K.priors K.weights X with
  | none => simp [slopeInterval, hA] at hI
  | some A =>
    have hAd := kktLinearKernelSlopeInterval_contains bits K.priors K.weights hp hOpen hx hA
    cases hS : K.symmetric
    · simp [slopeInterval, hA, hS] at hI
      subst I
      simpa only [slope, hS, Bool.false_eq_true, ↓reduceIte] using sub_contains hAd hLine
    · cases hB : kktLinearKernelSlopeInterval bits K.priors K.weights (reflected X) with
      | none => simp [slopeInterval, hA, hS, hB] at hI
      | some B =>
        simp [slopeInterval, hA, hS, hB] at hI
        subst I
        have hOpenB : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hOpen.2, sub_lt_self _ hOpen.1⟩
        have hBd := kktLinearKernelSlopeInterval_contains bits K.priors K.weights hp hOpenB
          (reflected_contains hx) hB
        simpa only [slope, hS, ↓reduceIte, sub_eq_add_neg] using
          sub_contains (averageIntervals_contains hAd (neg_contains hBd)) hLine

/-- Prefer the direct enclosure. If it cannot certify positive sign on an
interior interval, use the derivative and the exact rational midpoint. -/
def boxInterval (K : KktLowerData n) (bits : ℕ) (l u : ℚ) : Option RootInterval :=
  let X : RootInterval := ⟨l, u⟩
  let direct := K.valueInterval bits X
  if (direct.map (fun q => decide (0 < q.lower))).getD false then direct
  else if 0 < l ∧ u < 1 ∧ l ≤ u then do
    let m := (l + u) / 2
    let F ← K.valueInterval bits (point m)
    let D ← K.slopeInterval bits X
    return F.add (D.mul (X.sub (point m)))
  else direct

theorem boxInterval_contains (K : KktLowerData n) (bits : ℕ)
    (hp : ∀ j, (K.priors j : ℝ) ∈ Set.Icc 0 1) (l u : ℚ) (I : RootInterval)
    (hI : K.boxInterval bits l u = some I) :
    ∀ x ∈ Set.Icc (l : ℝ) (u : ℝ), I.Contains (K.gap x) := by
  intro x hx
  let X : RootInterval := ⟨l, u⟩
  let m : ℚ := (l + u) / 2
  have hx' : X.Contains x := ⟨hx.1, hx.2⟩
  dsimp only [boxInterval] at hI
  split at hI
  · exact K.valueInterval_contains bits hx' hI
  · split at hI
    · rename_i hDomain
      cases hF : K.valueInterval bits (point m) with
      | none => simp [m, hF] at hI
      | some F =>
        cases hD : K.slopeInterval bits X with
        | none => simp [m, X, hF, hD] at hI
        | some D =>
          simp [m, X, hF, hD] at hI
          subst I
          have hMid : X.Contains (m : ℝ) := by
            have hOrder : (l : ℝ) ≤ (u : ℝ) := by exact_mod_cast hDomain.2.2
            unfold X m RootInterval.Contains
            push_cast
            constructor <;> linarith
          have hInterior (z : ℝ) (hz : X.Contains z) : z ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨(Rat.cast_pos.mpr hDomain.1).trans_le hz.1,
              hz.2.trans_lt (by exact_mod_cast hDomain.2.1)⟩
          have hAt (z : ℝ) (hz : X.Contains z) := K.gap_hasDerivAt hp (hInterior z hz)
          apply meanValue_contains X F D K.gap m hMid (K.valueInterval_contains bits (point_contains m) hF) _ _ _ hx'
          · exact fun z hz => (hAt z ⟨hz.1, hz.2⟩).continuousAt.continuousWithinAt
          · exact fun z hz => (hAt z ⟨hz.1.le, hz.2.le⟩).differentiableAt.differentiableWithinAt
          · exact fun z hz => K.slopeInterval_contains bits hp hz (hInterior z hz) hD
    · exact K.valueInterval_contains bits hx' hI

/-- A successful finite check proves the strict scalar KKT inequality on
the whole specified interval. -/
theorem positive_of_bisection (K : KktLowerData n) (bits : ℕ)
    (hp : ∀ j, (K.priors j : ℝ) ∈ Set.Icc 0 1) {fuel : ℕ} {l u : ℚ}
    (h : positiveByBisection (K.boxInterval bits) fuel l u = true) :
    ∀ x ∈ Set.Icc (l : ℝ) (u : ℝ), 0 < K.gap x :=
  positiveByBisection_sound _ _ (K.boxInterval_contains bits hp) h

end KktLowerData

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  let result := ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.KktLowerData.positive_of_bisection
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"
