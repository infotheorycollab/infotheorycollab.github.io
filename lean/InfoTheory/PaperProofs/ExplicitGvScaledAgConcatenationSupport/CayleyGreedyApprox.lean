import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyAndWalk
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RationalGreedyApprox

/-! Finite rational score selection for the symmetric Cayley generator list. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

private noncomputable def generatorCos {q : ℕ} (j : ℕ) (g : Fin q) : ℝ :=
  Real.cos (2 * Real.pi * (j : ℝ) * (g.val : ℝ) / (q : ℝ))

/-- The cosh potential after fixing a list of generators. -/
noncomputable def cayleyPrefixPotential {q : ℕ} (degree : ℕ) (tilt : ℝ)
    (generators : List (Fin q)) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (q - 1),
    Real.exp (((degree - generators.length : ℕ) : ℝ) * tilt ^ 2 / 2) *
      Real.cosh (tilt * ((generators.map (generatorCos j)).sum))

/-- The uniform average of the children is bounded by the current potential. -/
theorem cayleyPrefixPotential_average {q degree : ℕ} (tilt : ℝ)
    (generators : List (Fin q)) (hLength : generators.length < degree) :
    (∑ g : Fin q, cayleyPrefixPotential degree tilt (generators ++ [g])) / (q : ℝ) ≤
      cayleyPrefixPotential degree tilt generators := by
  have hSub : ((degree - generators.length : ℕ) : ℝ) =
      ((degree - (generators.length + 1) : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show degree - generators.length = degree - (generators.length + 1) + 1 by omega)
  simp only [cayleyPrefixPotential, List.length_append, List.length_singleton, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, mul_add]
  rw [div_eq_inv_mul, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hj0 := (Finset.mem_Icc.mp hj).1
  have hjq : j < q := by have := (Finset.mem_Icc.mp hj).2; omega
  rw [← Finset.mul_sum, mul_left_comm, hSub, add_mul, add_div, Real.exp_add, one_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (avg_cosh_cos_le hj0 hjq tilt _) (Real.exp_pos _).le

/-- The initial potential has a quarter of the terminal spectral budget. -/
theorem cayleyPrefixPotential_nil {q degree : ℕ} (hq : 2 ≤ q) {tilt : ℝ} (hTilt : 0 < tilt)
    (hDegree : 2 * Real.log (4 * (q : ℝ)) / tilt ^ 2 < (degree : ℝ)) :
    cayleyPrefixPotential (q := q) degree tilt [] <
      Real.exp ((degree : ℝ) * tilt ^ 2) / 4 := by
  have hqPos : (0 : ℝ) < q := by positivity
  let arg := (degree : ℝ) * tilt ^ 2 / 2
  have hExp : 4 * (q : ℝ) < Real.exp arg := by
    rw [div_lt_iff₀ (sq_pos_of_pos hTilt)] at hDegree
    rw [← Real.exp_log (show 0 < 4 * (q : ℝ) by positivity)] at ⊢
    exact Real.exp_lt_exp.mpr (by dsimp only [arg]; linarith)
  have hCard : ((q - 1 : ℕ) : ℝ) < q := by
    exact_mod_cast (show q - 1 < q by omega)
  have hDouble : (degree : ℝ) * tilt ^ 2 = arg + arg := by dsimp only [arg]; ring
  have hScale := mul_lt_mul_of_pos_right (lt_trans (mul_lt_mul_of_pos_left hCard (by norm_num : (0 : ℝ) < 4)) hExp)
    (Real.exp_pos arg)
  have hEmpty : cayleyPrefixPotential (q := q) degree tilt [] = ((q - 1 : ℕ) : ℝ) * Real.exp arg := by
    simp [cayleyPrefixPotential, Finset.sum_const, Nat.card_Icc, arg]
  rw [hEmpty, hDouble, Real.exp_add]
  linarith only [hScale]

/-- Rational greedy choice preserves strict spectral contraction when each score evaluation
uses at most one eighth of the terminal budget divided by the number of choices. -/
theorem cayley_rational_greedy_bound {q degree : ℕ} (hq : 2 ≤ q) (hDegreePos : 0 < degree)
    {tilt error : ℝ} (hTilt : 0 < tilt)
    (hDegree : 2 * Real.log (4 * (q : ℝ)) / tilt ^ 2 < (degree : ℝ))
    (score : List (Fin q) → ℚ)
    (hApprox : ∀ generators : List (Fin q), generators.length ≤ degree →
      |(score generators : ℝ) - cayleyPrefixPotential degree tilt generators| ≤ error)
    (hError : 2 * error * (degree : ℝ) ≤ Real.exp ((degree : ℝ) * tilt ^ 2) / 4) :
    ∃ hLen : (rationalGreedyExtend (show 0 < q by omega) score degree []).length = degree,
      ∀ j ∈ Finset.Icc 1 (q - 1),
        |cayleyEig q degree (fun i => (rationalGreedyExtend (show 0 < q by omega) score degree []).get
          (Fin.cast hLen.symm i)) j| < tilt := by
  let result := rationalGreedyExtend (show 0 < q by omega) score degree []
  obtain ⟨hlen, hScore⟩ := rationalGreedyExtend_approx (show 0 < q by omega) score
    (cayleyPrefixPotential degree tilt) hApprox (cayleyPrefixPotential_average tilt)
    degree [] (by simp)
  have hLen : result.length = degree := by simpa [result] using hlen
  let gs : Fin degree → Fin q := fun i => result.get (Fin.cast hLen.symm i)
  refine ⟨hLen, fun j hj => ?_⟩
  change |cayleyEig q degree gs j| < tilt
  have hInit := cayleyPrefixPotential_nil hq hTilt hDegree
  have hBudget : cayleyPrefixPotential degree tilt result < Real.exp ((degree : ℝ) * tilt ^ 2) / 2 := by
    change cayleyPrefixPotential degree tilt result ≤ _ at hScore
    linarith only [hScore, hInit, hError]
  have hPoint : Real.cosh (tilt * (result.map (generatorCos j)).sum) ≤
      cayleyPrefixPotential degree tilt result := by
    unfold cayleyPrefixPotential
    rw [hLen]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_div, Real.exp_zero, one_mul]
    exact Finset.single_le_sum (fun i _ => (Real.cosh_pos (tilt * (result.map (generatorCos i)).sum)).le) hj
  have hList : List.ofFn gs = result := by
    refine (List.ofFn_congr hLen.symm gs).trans ?_
    simp [gs]
  have hDegreeReal : (0 : ℝ) < degree := by exact_mod_cast hDegreePos
  have hEig : tilt * (degree : ℝ) * cayleyEig q degree gs j =
      tilt * (result.map (generatorCos j)).sum := by
    rw [← hList, List.map_ofFn, List.sum_ofFn]
    simp only [cayleyEig, Function.comp_apply, generatorCos]
    field_simp [hDegreeReal.ne']
  have hCosh : Real.exp (|(tilt * (degree : ℝ)) * cayleyEig q degree gs j|) / 2 ≤
      Real.cosh (tilt * (result.map (generatorCos j)).sum) := by
    rw [← hEig, ← Real.cosh_abs, Real.cosh_eq]
    linarith only [Real.exp_pos (-|(tilt * (degree : ℝ)) * cayleyEig q degree gs j|)]
  have hFinal : Real.exp (|(tilt * (degree : ℝ)) * cayleyEig q degree gs j|) <
      Real.exp ((degree : ℝ) * tilt ^ 2) := by
    linarith only [hCosh, hPoint, hBudget]
  have hExponent := Real.exp_lt_exp.mp hFinal
  rw [abs_mul, abs_of_pos (mul_pos hTilt hDegreeReal)] at hExponent
  refine lt_of_mul_lt_mul_left ?_ (mul_nonneg hTilt.le hDegreeReal.le)
  calc
    _ < (degree : ℝ) * tilt ^ 2 := hExponent
    _ = _ := by ring

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``cayleyPrefixPotential_average, ``cayleyPrefixPotential_nil, ``cayley_rational_greedy_bound] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
