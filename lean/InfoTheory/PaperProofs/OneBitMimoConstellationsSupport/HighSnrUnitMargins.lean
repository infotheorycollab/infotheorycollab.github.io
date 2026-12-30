import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.ReceiveInverseGram

/-! The unit-margin quadratic programs that determine high-power sign capacity. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Matrix Real Set

variable {n r : ℕ}

/-- The inputs whose margins are at least one in the specified receive orthant. -/
noncomputable def unitReceiveMarginSet (H : Matrix (Fin r) (Fin n) ℝ)
    (y : Fin r → Bool) : Set (Fin n → ℝ) :=
  {x | ∀ i, 1 ≤ outputSign (y i) * (H *ᵥ x) i}

theorem isClosed_unitReceiveMarginSet (H : Matrix (Fin r) (Fin n) ℝ) (y : Fin r → Bool) :
    IsClosed (unitReceiveMarginSet H y) := by
  rw [show unitReceiveMarginSet H y = ⋂ i : Fin r, {x | 1 ≤ outputSign (y i) * (H *ᵥ x) i} by
    ext x
    simp [unitReceiveMarginSet]]
  refine isClosed_iInter fun i => isClosed_le continuous_const (continuous_const.mul ?_)
  change Continuous (rowReadout (H i))
  unfold rowReadout
  fun_prop

theorem convex_unitReceiveMarginSet (H : Matrix (Fin r) (Fin n) ℝ) (y : Fin r → Bool) :
    Convex ℝ (unitReceiveMarginSet H y) := by
  intro x hx z hz a b ha hb hab i
  have hxi : 1 ≤ outputSign (y i) * (H *ᵥ x) i := hx i
  have hzi : 1 ≤ outputSign (y i) * (H *ᵥ z) i := hz i
  change 1 ≤ outputSign (y i) * (H *ᵥ (a • x + b • z)) i
  simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith only [mul_le_mul_of_nonneg_left hxi ha, mul_le_mul_of_nonneg_left hzi hb, hab]

private theorem strictConvexOn_inputPower (s : Set (Fin n → ℝ)) (hs : Convex ℝ s) :
    StrictConvexOn ℝ s inputPower := by
  refine ⟨hs, ?_⟩
  intro x _ z _ hne a b ha hb hab
  have he (i : Fin n) : ((a • x + b • z) i) ^ 2 =
      a * (x i) ^ 2 + b * (z i) ^ 2 - a * b * ((x - z) i) ^ 2 := by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [show b = 1 - a by linarith only [hab]]
    ring
  have hp : inputPower (a • x + b • z) =
      a * inputPower x + b * inputPower z - a * b * inputPower (x - z) := by
    simp_rw [inputPower, he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hd := mul_pos (mul_pos ha hb) (inputPower_pos_of_nonzero (sub_ne_zero.mpr hne))
  change inputPower (a • x + b • z) < a * inputPower x + b * inputPower z
  linarith only [hp, hd]

/-- The unit-margin problem over inputs has a unique minimizer in every receive orthant. -/
theorem unitReceiveMarginSet_exists_unique_min (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) (y : Fin r → Bool) :
    ∃! x, x ∈ unitReceiveMarginSet H y ∧ IsMinOn inputPower (unitReceiveMarginSet H y) x := by
  let b := fun i => outputSign (y i)
  let w := receiveInverseGram H *ᵥ b
  have hHw := receiveInverseGram_rightInverse H hH b
  have hw : w ∈ unitReceiveMarginSet H y := by
    intro i
    change 1 ≤ outputSign (y i) * (H *ᵥ w) i
    rw [show H *ᵥ w = b from hHw]
    cases hy : y i <;> norm_num [b, hy, outputSign]
  let s := {x : Fin n → ℝ | inputPower x ≤ inputPower w} ∩ unitReceiveMarginSet H y
  have hcompact : IsCompact s :=
    (isCompact_power_sublevel _).inter_right (isClosed_unitReceiveMarginSet H y)
  have hc : Continuous (inputPower (n := n)) := by unfold inputPower; fun_prop
  have hws : w ∈ s := ⟨show inputPower w ≤ inputPower w from le_rfl, hw⟩
  obtain ⟨z, hz, hm⟩ := hcompact.exists_isMinOn ⟨w, hws⟩ hc.continuousOn
  have hzmin : IsMinOn inputPower (unitReceiveMarginSet H y) z := by
    intro x hx
    by_cases hpow : inputPower x ≤ inputPower w
    · exact hm (show x ∈ s from ⟨hpow, hx⟩)
    · exact hz.1.trans (le_of_not_ge hpow)
  refine ⟨z, ⟨hz.2, hzmin⟩, ?_⟩
  rintro x ⟨hx, hxm⟩
  exact (strictConvexOn_inputPower _ (convex_unitReceiveMarginSet H y)).eq_of_isMinOn
    hxm hzmin hx hz.2

/-- Attach the chosen receive signs to a vector of margins. -/
noncomputable def signedReceiveMargins (y : Fin r → Bool) (t : Fin r → ℝ) : Fin r → ℝ :=
  fun i => outputSign (y i) * t i

theorem signedReceiveMargins_involutive (y : Fin r → Bool) (t : Fin r → ℝ) :
    signedReceiveMargins y (signedReceiveMargins y t) = t := by
  funext i
  cases hy : y i <;> norm_num [signedReceiveMargins, outputSign, hy]

/-- The least power needed for prescribed margins in the given receive orthant. -/
noncomputable def receiveMarginPower (H : Matrix (Fin r) (Fin n) ℝ)
    (y : Fin r → Bool) (t : Fin r → ℝ) : ℝ :=
  inputPower (receiveInverseGram H *ᵥ signedReceiveMargins y t)

theorem receiveMarginPower_eq_inverseGram (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) (y : Fin r → Bool) (t : Fin r → ℝ) :
    receiveMarginPower H y t = signedReceiveMargins y t ⬝ᵥ ((H * Hᵀ)⁻¹ *ᵥ signedReceiveMargins y t) :=
  receiveInverseGram_power H hH (signedReceiveMargins y t)

/-- The inverse-Gram quadratic program on the unit-margin orthant has a unique solution. -/
theorem receiveMarginPower_exists_unique_min (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : Function.Surjective H.mulVec) (y : Fin r → Bool) :
    ∃! t, (∀ i, 1 ≤ t i) ∧ IsMinOn (receiveMarginPower H y) {u | ∀ i, 1 ≤ u i} t := by
  let xAt := fun t => receiveInverseGram H *ᵥ signedReceiveMargins y t
  have hAt (t : Fin r → ℝ) : H *ᵥ xAt t = signedReceiveMargins y t :=
    receiveInverseGram_rightInverse H hH _
  have hAtUnit (t : Fin r → ℝ) (ht : ∀ i, 1 ≤ t i) : xAt t ∈ unitReceiveMarginSet H y := by
    intro i
    change 1 ≤ outputSign (y i) * (H *ᵥ xAt t) i
    rw [hAt]
    change 1 ≤ signedReceiveMargins y (signedReceiveMargins y t) i
    rw [signedReceiveMargins_involutive]
    exact ht i
  obtain ⟨x, ⟨hx, hxmin⟩, hxunique⟩ := unitReceiveMarginSet_exists_unique_min H hH y
  let z := signedReceiveMargins y (H *ᵥ x)
  have hz : ∀ i, 1 ≤ z i := hx
  have hzback : signedReceiveMargins y z = H *ᵥ x := signedReceiveMargins_involutive y _
  have hAtZ : H *ᵥ xAt z = H *ᵥ x := (hAt z).trans hzback
  have hmin := receiveInverseGram_minPower_unique H hH hzback.symm
  have hxAt : x = xAt z := hmin.2.mp (le_antisymm hmin.1 (hxmin (hAtUnit z hz)))
  have hpower : receiveMarginPower H y z = inputPower x := congrArg inputPower hxAt.symm
  have hzmin : IsMinOn (receiveMarginPower H y) {t | ∀ i, 1 ≤ t i} z := by
    intro t ht
    rw [hpower]
    exact hxmin (hAtUnit t ht)
  refine ⟨z, ⟨hz, hzmin⟩, ?_⟩
  rintro t ⟨ht, htmin⟩
  have hpow : receiveMarginPower H y t = receiveMarginPower H y z :=
    le_antisymm (htmin hz) (hzmin ht)
  have htx : IsMinOn inputPower (unitReceiveMarginSet H y) (xAt t) := by
    intro w hw
    change receiveMarginPower H y t ≤ inputPower w
    rw [hpow, hpower]
    exact hxmin hw
  have heq := congrArg H.mulVec (hxunique (xAt t) ⟨hAtUnit t ht, htx⟩)
  change H *ᵥ xAt t = H *ᵥ x at heq
  rw [hAt, ← hAtZ, hAt] at heq
  have hsign := congrArg (signedReceiveMargins y) heq
  simpa only [signedReceiveMargins_involutive] using hsign

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``isClosed_unitReceiveMarginSet, ``convex_unitReceiveMarginSet,
      ``unitReceiveMarginSet_exists_unique_min, ``signedReceiveMargins_involutive,
      ``receiveMarginPower_eq_inverseGram, ``receiveMarginPower_exists_unique_min] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
