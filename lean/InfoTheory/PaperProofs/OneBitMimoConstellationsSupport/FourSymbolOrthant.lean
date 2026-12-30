import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolConvexity
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.FourSymbolLocalization

/-! The exact orthant objective and uniqueness inside each receive orthant. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open MeasureTheory Real Set
open scoped BigOperators

/-- Input at the specified signed receive margins. -/
noncomputable def orthantInput (a₁ a₂ : Fin 2 → ℝ) (y : Bool × Bool) (t : ℝ × ℝ) : Fin 2 → ℝ :=
  inputOfMargins a₁ a₂ (outputSign y.1 * t.1, outputSign y.2 * t.2)

private theorem orthantInput_combo (a₁ a₂ : Fin 2 → ℝ) (y : Bool × Bool)
    (x z : ℝ × ℝ) (s t : ℝ) :
    orthantInput a₁ a₂ y (s • x + t • z) = s • orthantInput a₁ a₂ y x + t • orthantInput a₁ a₂ y z := by
  have hfst (k : ℝ) (v : ℝ × ℝ) : (k • v).1 = k * v.1 := rfl
  have hsnd (k : ℝ) (v : ℝ × ℝ) : (k • v).2 = k * v.2 := rfl
  funext i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;>
    simp only [orthantInput, inputOfMargins, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_add,
      Prod.snd_add, hfst, hsnd, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- The power in any fixed orthant is a convex quadratic in its margins. -/
theorem convexOn_orthantInput_power (a₁ a₂ : Fin 2 → ℝ) (y : Bool × Bool) :
    ConvexOn ℝ univ (fun t => inputPower (orthantInput a₁ a₂ y t)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ z _ s t hs ht hst
  change inputPower (orthantInput a₁ a₂ y (s • x + t • z)) ≤
    s * inputPower (orthantInput a₁ a₂ y x) + t * inputPower (orthantInput a₁ a₂ y z)
  rw [orthantInput_combo]
  simp only [inputPower, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let p := orthantInput a₁ a₂ y x i
  let q := orthantInput a₁ a₂ y z i
  change (s * p + t * q) ^ 2 ≤ s * p ^ 2 + t * q ^ 2
  have he : s * p ^ 2 + t * q ^ 2 - (s * p + t * q) ^ 2 = s * t * (p - q) ^ 2 := by
    rw [show t = 1 - s by linarith only [hst]]
    ring
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg (mul_nonneg hs ht) (sq_nonneg (p - q)))

/-- The manuscript's orthant objective, with the power cost expressed in input coordinates. -/
noncomputable def fourSymbolOrthantPayoff (a₁ a₂ : Fin 2 → ℝ) (y : Bool × Bool)
    (β price : ℝ) (t : ℝ × ℝ) : ℝ :=
  fourSymbolEntropyPayoff (β * twoSignProduct y) t + price * inputPower (orthantInput a₁ a₂ y t)

theorem strictConvexOn_fourSymbolOrthantPayoff (a₁ a₂ : Fin 2 → ℝ) (y : Bool × Bool) {β price : ℝ}
    (hβ : |β| ≤ (12/100 : ℝ)) (hp : 0 ≤ price) :
    StrictConvexOn ℝ (Ici (3/2 : ℝ) ×ˢ Ici (3/2 : ℝ)) (fourSymbolOrthantPayoff a₁ a₂ y β price) := by
  have hs : |twoSignProduct y| = 1 := by
    rcases y with ⟨u,v⟩
    cases u <;> cases v <;> norm_num [twoSignProduct, outputSign]
  have hβ' : |β * twoSignProduct y| ≤ (12/100 : ℝ) := by rw [abs_mul, hs, mul_one]; exact hβ
  have hq := ((convexOn_orthantInput_power a₁ a₂ y).smul hp).subset (subset_univ _)
    ((convex_Ici (3/2 : ℝ)).prod (convex_Ici (3/2 : ℝ)))
  exact (strictConvexOn_fourSymbolEntropyPayoff hβ').add_convexOn hq

/-- In every nonzero direction, the orthant objective has curvature strictly
above that of its quadratic power term. -/
theorem fourSymbolOrthantPayoff_line_curvature (a₁ a₂ : Fin 2 → ℝ) (y : Bool × Bool) {β price : ℝ}
    (hβ : |β| ≤ (12/100 : ℝ)) {t d : ℝ × ℝ}
    (ht : t ∈ Ici (3/2 : ℝ) ×ˢ Ici (3/2 : ℝ)) (hd : d ≠ 0) :
    2 * price * inputPower (orthantInput a₁ a₂ y d) <
      deriv (deriv (fun s : ℝ => fourSymbolOrthantPayoff a₁ a₂ y β price (t + s • d))) 0 := by
  let L := fun s : ℝ => (t.1 + d.1 * s, t.2 + d.2 * s)
  let b := β * twoSignProduct y
  let F := fun s : ℝ => fourSymbolEntropyPayoff b (L s)
  let u := orthantInput a₁ a₂ y t
  let v := orthantInput a₁ a₂ y d
  have hparity : |twoSignProduct y| = 1 := by
    rcases y with ⟨a, c⟩
    cases a <;> cases c <;> norm_num [twoSignProduct, outputSign]
  have hb : |b| ≤ (12/100 : ℝ) := by simpa only [b, abs_mul, hparity, mul_one] using hβ
  have hdir : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
    by_contra! h
    exact hd (Prod.ext h.1 h.2)
  have hcurv : 0 < deriv (deriv F) 0 :=
    fourSymbolEntropyPayoff_line_curvature hb (by simpa using ht.1)
      (by simpa using ht.2) hdir
  have hL (s : ℝ) : t + s • d = L s := by
    apply Prod.ext <;> simp [L, mul_comm]
  have hX (s : ℝ) : orthantInput a₁ a₂ y (t + s • d) = u + s • v := by
    simpa only [one_smul, u, v] using orthantInput_combo a₁ a₂ y t d 1 s
  have hQ (s : ℝ) : inputPower (u + s • v) =
      inputPower u + 2 * s * rowReadout u v + s ^ 2 * inputPower v := by
    simp only [inputPower, rowReadout, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hFd (s : ℝ) : DifferentiableAt ℝ F s := by
    have ha : AnalyticAt ℝ L s := by unfold L; fun_prop
    have hG := (analyticAt_marginPayoff 0 0 b 0 (L s)).comp ha
    have he : F = fun u => 2 * log 2 - marginPayoff 0 0 b 0 (L u).1 (L u).2 := by
      funext s
      exact fourSymbolEntropyPayoff_eq b (L s)
    rw [he]
    exact (hG.differentiableAt.hasDerivAt.const_sub (2 * log 2)).differentiableAt
  have he : (fun s : ℝ => fourSymbolOrthantPayoff a₁ a₂ y β price (t + s • d)) =
      fun s => F s + price * (inputPower u + 2 * s * rowReadout u v + s ^ 2 * inputPower v) := by
    funext s
    unfold fourSymbolOrthantPayoff
    rw [hX, hQ, hL]
  have hQd (s : ℝ) : HasDerivAt
      (fun s => inputPower u + 2 * s * rowReadout u v + s ^ 2 * inputPower v)
      (2 * rowReadout u v + 2 * s * inputPower v) s := by
    convert ((((hasDerivAt_id s).const_mul 2).mul_const (rowReadout u v)).const_add
      (inputPower u)).add ((hasDerivAt_pow 2 s).mul_const (inputPower v)) using 1
    funext z
    simp only [Pi.add_apply, id_eq]
    ring
  have hd' : deriv (fun s => F s + price * (inputPower u + 2 * s * rowReadout u v + s ^ 2 * inputPower v)) =
      fun s => deriv F s + price * (2 * rowReadout u v + 2 * s * inputPower v) :=
    funext fun s => ((hFd s).hasDerivAt.add ((hQd s).const_mul price)).deriv
  have hQdd : HasDerivAt (fun s : ℝ => 2 * rowReadout u v + 2 * s * inputPower v)
      (2 * inputPower v) 0 := by
    simpa only [mul_one, id_eq] using ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const
      (inputPower v)).const_add (2 * rowReadout u v))
  have hderiv := (differentiableAt_of_deriv_ne_zero hcurv.ne').hasDerivAt.add (hQdd.const_mul price)
  rw [he, hd']
  change 2 * price * inputPower v <
    deriv (deriv F + fun s => price * (2 * rowReadout u v + 2 * s * inputPower v)) 0
  rw [hderiv.deriv]
  linarith only [hcurv]

private theorem readouts_orthantInput (a₁ a₂ : Fin 2 → ℝ) (hd : twoRowDet a₁ a₂ ≠ 0)
    (y : Bool × Bool) (t : ℝ × ℝ) :
    rowReadout a₁ (orthantInput a₁ a₂ y t) = outputSign y.1 * t.1 ∧
      rowReadout a₂ (orthantInput a₁ a₂ y t) = outputSign y.2 * t.2 := by
  have h := (marginEquiv a₁ a₂ hd).right_inv (outputSign y.1 * t.1, outputSign y.2 * t.2)
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- The orthant objective is the dual payoff subtracted from `2 log 2`. -/
theorem fourSymbolOrthantPayoff_eq_dual (a₁ a₂ : Fin 2 → ℝ) (hd : twoRowDet a₁ a₂ ≠ 0)
    (y : Bool × Bool) (β price : ℝ) (t : ℝ × ℝ) :
    fourSymbolOrthantPayoff a₁ a₂ y β price t =
      2 * log 2 - twoDualPayoff a₁ a₂ β price (orthantInput a₁ a₂ y t) := by
  obtain ⟨hu,hv⟩ := readouts_orthantInput a₁ a₂ hd y t
  have he (s : ℝ) : gaussianDivergence (-s) = gaussianDivergence s := by
    simp only [gaussianDivergence, neg_neg, gaussianPlus_neg, binEntropy_one_sub]
  simp only [fourSymbolOrthantPayoff, fourSymbolEntropyPayoff, gaussianEntropy_eq_log_sub_divergence,
    twoDualPayoff, twoAmplitude, twoRowCorrelation_eq, hu, hv, twoSignProduct]
  rcases y with ⟨y₁,y₂⟩
  cases y₁ <;> cases y₂ <;>
    simp only [outputSign, Bool.false_eq_true, ite_true, ite_false, one_mul, neg_mul, he,
      gaussianSignMean_odd] <;> ring

/-- The signs of the two received margins. -/
noncomputable def receiveSigns (a₁ a₂ x : Fin 2 → ℝ) : Bool × Bool :=
  (decide (0 ≤ rowReadout a₁ x), decide (0 ≤ rowReadout a₂ x))

/-- The absolute values of the two received margins. -/
noncomputable def absoluteMargins (a₁ a₂ x : Fin 2 → ℝ) : ℝ × ℝ :=
  (|rowReadout a₁ x|, |rowReadout a₂ x|)

private theorem outputSign_mul_abs (x : ℝ) : outputSign (decide (0 ≤ x)) * |x| = x := by
  classical
  rcases le_or_gt 0 x with h | h
  · simp [outputSign, h, abs_of_nonneg h]
  · have hn : ¬ (0 : ℝ) ≤ x := not_le.mpr h
    simp [outputSign, hn, abs_of_neg h]

theorem orthantInput_receiveSigns_absoluteMargins (a₁ a₂ : Fin 2 → ℝ) (hd : twoRowDet a₁ a₂ ≠ 0)
    (x : Fin 2 → ℝ) : orthantInput a₁ a₂ (receiveSigns a₁ a₂ x) (absoluteMargins a₁ a₂ x) = x := by
  apply (marginEquiv a₁ a₂ hd).injective
  obtain ⟨hu,hv⟩ := readouts_orthantInput a₁ a₂ hd (receiveSigns a₁ a₂ x) (absoluteMargins a₁ a₂ x)
  change ((rowReadout a₁ _, rowReadout a₂ _) : ℝ × ℝ) = (rowReadout a₁ x, rowReadout a₂ x)
  rw [hu, hv]
  simp only [receiveSigns, absoluteMargins, outputSign_mul_abs]

/-- A global dual maximizer in the large-margin region also minimizes the inner
problem for its received signs. -/
theorem isMinOn_orthantPayoff_of_dual_max {a₁ a₂ : Fin 2 → ℝ} (hd : twoRowDet a₁ a₂ ≠ 0)
    {β price : ℝ} {x : Fin 2 → ℝ}
    (hx : ∀ z, twoDualPayoff a₁ a₂ β price z ≤ twoDualPayoff a₁ a₂ β price x) :
    IsMinOn (fourSymbolOrthantPayoff a₁ a₂ (receiveSigns a₁ a₂ x) β price)
      (Ici (3/2 : ℝ) ×ˢ Ici (3/2 : ℝ)) (absoluteMargins a₁ a₂ x) := by
  intro t _
  change fourSymbolOrthantPayoff a₁ a₂ (receiveSigns a₁ a₂ x) β price (absoluteMargins a₁ a₂ x) ≤
    fourSymbolOrthantPayoff a₁ a₂ (receiveSigns a₁ a₂ x) β price t
  rw [fourSymbolOrthantPayoff_eq_dual a₁ a₂ hd, fourSymbolOrthantPayoff_eq_dual a₁ a₂ hd,
    orthantInput_receiveSigns_absoluteMargins a₁ a₂ hd]
  exact sub_le_sub_left (hx _) _

/-- Any receive orthant contains at most one large-margin dual maximizer. -/
theorem fourSymbol_same_orthant_unique {a₁ a₂ : Fin 2 → ℝ} (hd : twoRowDet a₁ a₂ ≠ 0)
    {β price : ℝ} (hβ : |β| ≤ (12/100 : ℝ)) (hp : 0 ≤ price) {x z : Fin 2 → ℝ}
    (hx : ∀ w, twoDualPayoff a₁ a₂ β price w ≤ twoDualPayoff a₁ a₂ β price x)
    (hz : ∀ w, twoDualPayoff a₁ a₂ β price w ≤ twoDualPayoff a₁ a₂ β price z)
    (hxM : absoluteMargins a₁ a₂ x ∈ Ici (3/2 : ℝ) ×ˢ Ici (3/2 : ℝ))
    (hzM : absoluteMargins a₁ a₂ z ∈ Ici (3/2 : ℝ) ×ˢ Ici (3/2 : ℝ))
    (hSigns : receiveSigns a₁ a₂ x = receiveSigns a₁ a₂ z) : x = z := by
  have hm₁ := isMinOn_orthantPayoff_of_dual_max hd hx
  have hm₂ := isMinOn_orthantPayoff_of_dual_max hd hz
  rw [← hSigns] at hm₂
  have hm := (strictConvexOn_fourSymbolOrthantPayoff a₁ a₂ (receiveSigns a₁ a₂ x) hβ hp).eq_of_isMinOn
    hm₁ hm₂ hxM hzM
  rw [← orthantInput_receiveSigns_absoluteMargins a₁ a₂ hd x,
    ← orthantInput_receiveSigns_absoluteMargins a₁ a₂ hd z, hSigns, hm]

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``convexOn_orthantInput_power, ``strictConvexOn_fourSymbolOrthantPayoff,
      ``fourSymbolOrthantPayoff_line_curvature,
      ``fourSymbolOrthantPayoff_eq_dual, ``orthantInput_receiveSigns_absoluteMargins,
      ``isMinOn_orthantPayoff_of_dual_max, ``fourSymbol_same_orthant_unique] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
