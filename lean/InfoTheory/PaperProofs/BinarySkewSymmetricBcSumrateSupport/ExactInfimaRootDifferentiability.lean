import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaStationarity

/-! # Differentiability on the actual optimizer-box domains -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory

private noncomputable def rootEntropySlope (p : ℝ) : ℝ := log2 ((1 - p) / p)

private noncomputable def rootAuxiliaryPriorSlope (a b p : ℝ) : ℝ :=
  (b - a) * rootEntropySlope ((1 - p) * a + p * b) + binaryEntropy a - binaryEntropy b

private noncomputable def rootLeftPriorSlope (p : ℝ) : ℝ := rootEntropySlope (p / 2) / 2 - 1

private theorem rootDifferentiable_sub_const_left {n : ℕ} {z : Fin n → ℝ}
    {f : (Fin n → ℝ) → ℝ} (hf : DifferentiableAt ℝ f z) (c : ℝ) :
    DifferentiableAt ℝ (fun x => c - f x) z :=
  (differentiableAt_const c).sub hf

private theorem rootDifferentiable_div {n : ℕ} {z : Fin n → ℝ}
    {f g : (Fin n → ℝ) → ℝ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (hg₀ : g z ≠ 0) : DifferentiableAt ℝ (fun x => f x / g x) z := by
  have hi := (hasDerivAt_inv hg₀).differentiableAt.comp z hg
  rw [show (fun x => f x / g x) = f * ((fun t : ℝ => t⁻¹) ∘ g) from
    funext (fun x => div_eq_mul_inv (f x) (g x))]
  exact hf.mul hi

private theorem rootDifferentiable_div_const {n : ℕ} {z : Fin n → ℝ}
    {f : (Fin n → ℝ) → ℝ} (hf : DifferentiableAt ℝ f z) (c : ℝ) :
    DifferentiableAt ℝ (fun x => f x / c) z := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹

private theorem rootAuxiliaryProfiles_differentiable {n : ℕ} {z : Fin n → ℝ}
    (a b p : (Fin n → ℝ) → ℝ)
    (hA : DifferentiableAt ℝ a z) (hB : DifferentiableAt ℝ b z) (hP : DifferentiableAt ℝ p z)
    (ha : a z ∈ Set.Ioo (0 : ℝ) 1) (hb : b z ∈ Set.Ioo (0 : ℝ) 1) (hp : p z ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun x => auxiliaryInfo (a x) (b x) (p x) - leftReceiverInfo (p x)) z ∧
    DifferentiableAt ℝ (fun x => rootAuxiliaryPriorSlope (a x) (b x) (p x) - rootLeftPriorSlope (p x)) z ∧
    DifferentiableAt ℝ (fun x => (1 - p x) *
      (rootEntropySlope ((1 - p x) * a x + p x * b x) - rootEntropySlope (a x))) z ∧
    DifferentiableAt ℝ (fun x => p x *
      (rootEntropySlope ((1 - p x) * a x + p x * b x) - rootEntropySlope (b x))) z := by
  let q := fun x => (1 - p x) * a x + p x * b x
  have hOneP : DifferentiableAt ℝ (fun x => 1 - p x) z := rootDifferentiable_sub_const_left hP 1
  have hQ : DifferentiableAt ℝ q z := (hOneP.mul hA).add (hP.mul hB)
  have hq : q z ∈ Set.Ioo (0 : ℝ) 1 :=
    convex_Ioo (0 : ℝ) 1 ha hb (sub_nonneg.mpr hp.2.le) hp.1.le (by ring)
  have hHa := (hasDerivAt_binaryEntropy ha.1 ha.2).differentiableAt.comp z hA
  have hHb := (hasDerivAt_binaryEntropy hb.1 hb.2).differentiableAt.comp z hB
  have hHq := (hasDerivAt_binaryEntropy hq.1 hq.2).differentiableAt.comp z hQ
  have hY := (leftReceiverInfo_hasDerivAt (p z) hp).differentiableAt.comp z hP
  have hpHalf : p z / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hSh := (entropySlope_hasDerivAt hpHalf).differentiableAt.comp z (rootDifferentiable_div_const hP 2)
  have hSa := (entropySlope_hasDerivAt ha).differentiableAt.comp z hA
  have hSb := (entropySlope_hasDerivAt hb).differentiableAt.comp z hB
  have hSq := (entropySlope_hasDerivAt hq).differentiableAt.comp z hQ
  exact ⟨(hHq.sub ((hOneP.mul hHa).add (hP.mul hHb))).sub hY,
    ((((hB.sub hA).mul hSq).add hHa).sub hHb).sub ((rootDifferentiable_div_const hSh 2).sub_const 1),
    hOneP.mul (hSq.sub hSa), hP.mul (hSq.sub hSb)⟩

private theorem rootMirrorProfiles_differentiable {n : ℕ} {z : Fin n → ℝ}
    (a b p : (Fin n → ℝ) → ℝ)
    (hA : DifferentiableAt ℝ a z) (hB : DifferentiableAt ℝ b z) (hP : DifferentiableAt ℝ p z)
    (ha : a z ∈ Set.Ioo (0 : ℝ) 1) (hb : b z ∈ Set.Ioo (0 : ℝ) 1) (hp : p z ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun x => auxiliaryInfo (a x) (b x) (p x)) z ∧
      DifferentiableAt ℝ (fun x => rootAuxiliaryPriorSlope (a x) (b x) (p x)) z := by
  have h := rootAuxiliaryProfiles_differentiable a b p hA hB hP ha hb hp
  have hY := (leftReceiverInfo_hasDerivAt (p z) hp).differentiableAt.comp z hP
  have hpHalf : p z / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hSh := (entropySlope_hasDerivAt hpHalf).differentiableAt.comp z (rootDifferentiable_div_const hP 2)
  have hY' : DifferentiableAt ℝ (fun x => rootLeftPriorSlope (p x)) z :=
    (rootDifferentiable_div_const hSh 2).sub_const 1
  exact ⟨by simpa only [Pi.add_def, Function.comp_def, sub_add_cancel] using h.1.add hY,
    by simpa only [Pi.add_def, sub_add_cancel] using h.2.1.add hY'⟩

private theorem rootSymmetricProfile_differentiable {n : ℕ} {z : Fin n → ℝ}
    (a p : (Fin n → ℝ) → ℝ) (hA : DifferentiableAt ℝ a z) (hP : DifferentiableAt ℝ p z)
    (ha : a z ∈ Set.Ioo (0 : ℝ) 1) (hp : p z ∈ Set.Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun x => (1 - 2 * p x) * rootEntropySlope ((1 - p x) * a x + p x * (1 - a x)) -
      rootEntropySlope (a x)) z := by
  let q := fun x => (1 - p x) * a x + p x * (1 - a x)
  have hB : DifferentiableAt ℝ (fun x => 1 - a x) z := rootDifferentiable_sub_const_left hA 1
  have hb : 1 - a z ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ha.2, sub_lt_self _ ha.1⟩
  have hQ : DifferentiableAt ℝ q z := ((rootDifferentiable_sub_const_left hP 1).mul hA).add (hP.mul hB)
  have hq : q z ∈ Set.Ioo (0 : ℝ) 1 :=
    convex_Ioo (0 : ℝ) 1 ha hb (sub_nonneg.mpr hp.2.le) hp.1.le (by ring)
  have hSa := (entropySlope_hasDerivAt ha).differentiableAt.comp z hA
  have hSq := (entropySlope_hasDerivAt hq).differentiableAt.comp z hQ
  exact ((rootDifferentiable_sub_const_left (hP.const_mul 2) 1).mul hSq).sub hSa

/-- The exact four-dimensional system is differentiable at every point in
the strict probability and contact-order domain of its certified box. -/
theorem FJStationarity_differentiableAt {z : Fin 4 → ℝ}
    (hOpen : ∀ i, z i ∈ Set.Ioo (0 : ℝ) 1) (hOrder : z 2 < z 3) : DifferentiableAt ℝ FJStationarity z := by
  let a := fun x : Fin 4 → ℝ => x 0
  let b := fun x : Fin 4 → ℝ => 1 - x 0
  have hCoord (i : Fin 4) : DifferentiableAt ℝ (fun x : Fin 4 → ℝ => x i) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin _ => ℝ) i).differentiableAt
  have hA : DifferentiableAt ℝ a z := hCoord 0
  have hB : DifferentiableAt ℝ b z := rootDifferentiable_sub_const_left hA 1
  have hBOpen : b z ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr (hOpen 0).2, sub_lt_self _ (hOpen 0).1⟩
  have hProfile (i : Fin 4) :=
    rootAuxiliaryProfiles_differentiable a b (fun x => x i) hA hB (hCoord i) (hOpen 0) hBOpen (hOpen i)
  have hAProfile (i : Fin 4) := rootSymmetricProfile_differentiable a (fun x => x i) hA (hCoord i) (hOpen 0) (hOpen i)
  have hS := rootDifferentiable_div (hProfile 1).1 (hCoord 1) (hOpen 1).1.ne'
  have hL := (rootDifferentiable_div_const (hProfile 2).1.neg 2).add (hS.mul (hCoord 2))
  have hL' := (rootDifferentiable_div_const (hProfile 2).2.1.neg 2).add hS
  have hR := rootDifferentiable_div_const (hProfile 3).1 2
  have hR' := rootDifferentiable_div_const (hProfile 3).2.1 2
  have hDen := (hCoord 3).sub (hCoord 2)
  have hNe : z 3 - z 2 ≠ 0 := (sub_pos.mpr hOrder).ne'
  have hWL := rootDifferentiable_div ((hCoord 3).sub_const (1 / 2 : ℝ)) hDen hNe
  have hNumR : DifferentiableAt ℝ (fun x : Fin 4 → ℝ => 1 / 2 - x 2) z := rootDifferentiable_sub_const_left (hCoord 2) (1 / 2)
  have hWR := rootDifferentiable_div hNumR hDen hNe
  have hUL := rootDifferentiable_div (hCoord 2) (hCoord 1) (hOpen 1).1.ne'
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i
  · exact (hProfile 1).2.1.sub hS
  · exact hL'.sub hR'
  · exact (hL'.mul hDen).sub (hR.sub hL)
  · exact (((hWL.neg.mul (hAProfile 2)).add
      (((hWL.const_mul 2).mul hUL).mul (hAProfile 1))).add (hWR.mul (hAProfile 3)))

/-- At points in either six-dimensional optimizer box, all the quotients
and entropy compositions in the actual two-auxiliary system are differentiable. -/
theorem FGKStationarity_differentiableAt (lam : ℝ) {z : Fin 6 → ℝ}
    (hOpen : ∀ i, z i ∈ Set.Ioo (0 : ℝ) 1) (hOrder : z 3 < z 4) : DifferentiableAt ℝ (FGKStationarity lam) z := by
  let a := fun x : Fin 6 → ℝ => x 0
  let b := fun x : Fin 6 → ℝ => x 1
  let bC := fun x : Fin 6 → ℝ => 1 - x 5
  let wL := fun x : Fin 6 → ℝ => (x 4 - 1 / 2) / (x 4 - x 3)
  let wR := fun x : Fin 6 → ℝ => (1 / 2 - x 3) / (x 4 - x 3)
  let uL := fun x : Fin 6 → ℝ => x 3 / x 2
  let uB := fun x : Fin 6 → ℝ => 1 / (2 * x 5)
  have hCoord (i : Fin 6) : DifferentiableAt ℝ (fun x : Fin 6 → ℝ => x i) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin _ => ℝ) i).differentiableAt
  have hA : DifferentiableAt ℝ a z := hCoord 0
  have hB : DifferentiableAt ℝ b z := hCoord 1
  have hBC : DifferentiableAt ℝ bC z := rootDifferentiable_sub_const_left (hCoord 5) 1
  have hbC : bC z ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr (hOpen 5).2, sub_lt_self _ (hOpen 5).1⟩
  have hProfile (i : Fin 6) :=
    rootAuxiliaryProfiles_differentiable a b (fun x => x i) hA hB (hCoord i) (hOpen 0) (hOpen 1) (hOpen i)
  have hMirror := rootMirrorProfiles_differentiable a b (fun x => x 5) hA hB (hCoord 5) (hOpen 0) (hOpen 1) (hOpen 5)
  have hMirrorC := rootMirrorProfiles_differentiable a b bC hA hB hBC (hOpen 0) (hOpen 1) hbC
  have hS := rootDifferentiable_div (hProfile 2).1 (hCoord 2) (hOpen 2).1.ne'
  have hL := ((hProfile 3).1.const_mul (-((1 - lam) / 2))).add (hS.mul (hCoord 3))
  have hL' := ((hProfile 3).2.1.const_mul (-((1 - lam) / 2))).add hS
  have hR := (hProfile 4).1.const_mul ((1 + lam) / 2)
  have hR' := (hProfile 4).2.1.const_mul ((1 + lam) / 2)
  have hMid := (hMirrorC.1.const_mul ((1 - lam) / 2)).sub (hMirror.1.const_mul ((1 + lam) / 2))
  have hMid' := (hMirrorC.2.const_mul (-((1 - lam) / 2))).sub (hMirror.2.const_mul ((1 + lam) / 2))
  have hDen := (hCoord 4).sub (hCoord 3)
  have hNe : z 4 - z 3 ≠ 0 := (sub_pos.mpr hOrder).ne'
  have hWL : DifferentiableAt ℝ wL z := rootDifferentiable_div ((hCoord 4).sub_const (1 / 2 : ℝ)) hDen hNe
  have hNumR : DifferentiableAt ℝ (fun x : Fin 6 → ℝ => 1 / 2 - x 3) z := rootDifferentiable_sub_const_left (hCoord 3) (1 / 2)
  have hWR : DifferentiableAt ℝ wR z := rootDifferentiable_div hNumR hDen hNe
  have hUL : DifferentiableAt ℝ uL z := rootDifferentiable_div (hCoord 3) (hCoord 2) (hOpen 2).1.ne'
  have hUB : DifferentiableAt ℝ uB z :=
    rootDifferentiable_div (differentiableAt_const 1) ((hCoord 5).const_mul 2) (mul_ne_zero (by norm_num) (hOpen 5).1.ne')
  let dRow := fun (row : Bool) (x : Fin 6 → ℝ) (t : ℝ) =>
    (if row then t else 1 - t) *
      (rootEntropySlope ((1 - t) * x 0 + t * x 1) - rootEntropySlope (if row then x 1 else x 0))
  have hRowProfile (row : Bool) (p : (Fin 6 → ℝ) → ℝ) (hP : DifferentiableAt ℝ p z)
      (hp : p z ∈ Set.Ioo (0 : ℝ) 1) : DifferentiableAt ℝ (fun x => dRow row x (p x)) z := by
    have h := rootAuxiliaryProfiles_differentiable a b p hA hB hP (hOpen 0) (hOpen 1) hp
    cases row
    · exact h.2.2.1
    · exact h.2.2.2
  have hRow (row : Bool) : DifferentiableAt ℝ (fun x => -(1 - lam) * wL x * dRow row x (x 3) +
      2 * wL x * uL x * dRow row x (x 2) + (1 + lam) * wR x * dRow row x (x 4) +
        uB x * ((1 - lam) * dRow row x (bC x) - (1 + lam) * dRow row x (x 5))) z := by
    have h₁ := (hWL.const_mul (-(1 - lam))).mul (hRowProfile row (fun x => x 3) (hCoord 3) (hOpen 3))
    have h₂ := ((hWL.const_mul 2).mul hUL).mul (hRowProfile row (fun x => x 2) (hCoord 2) (hOpen 2))
    have h₃ := (hWR.const_mul (1 + lam)).mul (hRowProfile row (fun x => x 4) (hCoord 4) (hOpen 4))
    have h₄ := hUB.mul (((hRowProfile row bC hBC hbC).const_mul (1 - lam)).sub
      ((hRowProfile row (fun x => x 5) (hCoord 5) (hOpen 5)).const_mul (1 + lam)))
    exact ((h₁.add h₂).add h₃).add h₄
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i
  · exact (hProfile 2).2.1.sub hS
  · exact hL'.sub hR'
  · exact (hL'.mul hDen).sub (hR.sub hL)
  · exact (hMid'.mul (hCoord 5)).sub hMid
  · exact hRow false
  · exact hRow true

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.FJStationarity_differentiableAt,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.FGKStationarity_differentiableAt] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
