import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.SixLetterBoundary
import InfoTheory.Known.EntropyRegion
import InfoTheory.Known.Operational

/-! Proposition 1(a) identifies the operational average-error region of the path MAC. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.PaperProofs.MacSixLetterSdMac

namespace InfoTheory.PaperProofs.MacMaxErrorSwitching

private def taggedPathOutput (xs : Fin 4 × Fin 2) : Fin 2 ⊕ Fin 3 :=
  if xs.2 = 0 then Sum.inl (p4B xs.1) else Sum.inr (p4C xs.1)

private theorem pathOutput_multiplication {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negPLogP (a * b) = a * negPLogP b + b * negPLogP a := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [negPLogP]
  rcases hb.eq_or_lt with rfl | hb
  · simp [negPLogP]
  simp only [negPLogP, not_le.mpr ha, not_le.mpr hb, not_le.mpr (mul_pos ha hb),
    if_false, log2_mul_pos ha hb]
  ring

private theorem scaledEntropySum {α : Type} [Fintype α] (P : ProbDist α) (q : ℝ)
    (hq : 0 ≤ q) :
    (∑ x, negPLogP (q * P.pmf x)) = q * shannonEntropy P + negPLogP q := by
  simp_rw [pathOutput_multiplication hq (P.nonneg _), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, P.sum_one, one_mul]
  rfl

private theorem pathOutputEntropy (P : ProbDist (Fin 4)) (Q : ProbDist (Fin 2)) :
    shannonEntropy ((P.prod Q).map p4Out) = shannonEntropy Q +
      (Q.pmf 0 * shannonEntropy (P.map p4B) + Q.pmf 1 * shannonEntropy (P.map p4C)) := by
  classical
  rw [Known.MapEntropy.entropy_map_eq_of_ker (P.prod Q)
    (f := taggedPathOutput) (g := p4Out) (by decide)]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h₀ (b : Fin 2) :
      ((P.prod Q).map taggedPathOutput).pmf (Sum.inl b) =
        Q.pmf 0 * (P.map p4B).pmf b := by
    simp only [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hLeft : taggedPathOutput (x, 0) = Sum.inl (p4B x) := by simp [taggedPathOutput]
    have hRight : taggedPathOutput (x, 1) = Sum.inr (p4C x) := by simp [taggedPathOutput, h10]
    rw [hLeft, hRight]
    by_cases hx : p4B x = b <;> simp [hx, mul_comm]
  have h₁ (c : Fin 3) :
      ((P.prod Q).map taggedPathOutput).pmf (Sum.inr c) =
        Q.pmf 1 * (P.map p4C).pmf c := by
    simp only [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hLeft : taggedPathOutput (x, 0) = Sum.inl (p4B x) := by simp [taggedPathOutput]
    have hRight : taggedPathOutput (x, 1) = Sum.inr (p4C x) := by simp [taggedPathOutput, h10]
    rw [hLeft, hRight]
    by_cases hx : p4C x = c <;> simp [hx, mul_comm]
  conv_lhs => unfold shannonEntropy
  rw [Fintype.sum_sum_type]
  simp only [h₀, h₁]
  rw [scaledEntropySum _ _ (Q.nonneg 0), scaledEntropySum _ _ (Q.nonneg 1)]
  have hQ : shannonEntropy Q = negPLogP (Q.pmf 0) + negPLogP (Q.pmf 1) :=
    Fin.sum_univ_two _
  rw [hQ]
  ring

private theorem pathJoint (R : ProbDist (Fin 4 × Fin 2)) :
    p4Mac.joint R = R.map (fun xs => (xs, p4Out xs)) := by
  classical
  apply probDist_ext
  intro ⟨xs, y⟩
  simp only [ProbDist.map, DMC.joint, p4Mac]
  rw [Finset.sum_eq_single xs]
  · by_cases h : y = p4Out xs <;> simp [h, eq_comm]
  · intro us _ h
    simp [h]
  · simp

private theorem pathOutput_reveals_state (xs ys : Fin 4 × Fin 2) :
    p4Out xs = p4Out ys → xs.2 = ys.2 := by
  revert xs ys
  decide

private theorem pathInformations (P : ProbDist (Fin 4)) (Q : ProbDist (Fin 2)) :
    let J := p4Mac.joint (P.prod Q)
    let rate := Q.pmf 0 * shannonEntropy (P.map p4B) + Q.pmf 1 * shannonEntropy (P.map p4C)
    condMutualInfo (J.map fun t => (t.1.1, t.2, t.1.2)) = rate ∧
    condMutualInfo (J.map fun t => (t.1.2, t.2, t.1.1)) = shannonEntropy Q ∧
    mutualInfo J = rate + shannonEntropy Q := by
  let R := P.prod Q
  have hOut := pathOutputEntropy P Q
  have hs : shannonEntropy (R.map Prod.snd) = shannonEntropy Q := by
    rw [Known.Operational.map_snd_eq_snd, Known.shannonEntropy_prod_snd]
  have hx : shannonEntropy (R.map Prod.fst) = shannonEntropy P := by
    rw [Known.Operational.map_fst_eq_fst, Known.shannonEntropy_prod_fst]
  have hR : shannonEntropy R = shannonEntropy P + shannonEntropy Q :=
    shannonEntropy_prod P Q
  have hsOut : shannonEntropy (R.map (fun xs => (p4Out xs, xs.2))) =
      shannonEntropy (R.map p4Out) :=
    (Known.MapEntropy.entropy_map_eq_of_ker R (f := p4Out) (g := fun xs => (p4Out xs, xs.2))
      fun xs ys => ⟨fun h => Prod.ext h (pathOutput_reveals_state xs ys h),
        congrArg Prod.fst⟩)
  have hxOut : Function.Injective (fun xs : Fin 4 × Fin 2 => (p4Out xs, xs.1)) :=
    fun xs ys h => Prod.ext (congrArg Prod.snd h)
      (pathOutput_reveals_state xs ys (congrArg Prod.fst h))
  have hXYS : Function.Injective (fun xs : Fin 4 × Fin 2 => (xs.1, p4Out xs, xs.2)) :=
    fun _ _ h => Prod.ext (congrArg (fun t : Fin 4 × Fin 5 × Fin 2 => t.1) h)
      (congrArg (fun t : Fin 4 × Fin 5 × Fin 2 => t.2.2) h)
  have hSYX : Function.Injective (fun xs : Fin 4 × Fin 2 => (xs.2, p4Out xs, xs.1)) :=
    fun _ _ h => Prod.ext (congrArg (fun t : Fin 2 × Fin 5 × Fin 4 => t.2.2) h)
      (congrArg (fun t : Fin 2 × Fin 5 × Fin 4 => t.1) h)
  have hswap : Function.Injective (fun xs : Fin 4 × Fin 2 => (xs.2, xs.1)) :=
    fun _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  have hgraph : Function.Injective (fun xs : Fin 4 × Fin 2 => (xs, p4Out xs)) :=
    fun _ _ h => congrArg Prod.fst h
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [condMutualInfo, pathJoint, map_comp_eq, Function.comp_def]
    change shannonEntropy (R.map id) + shannonEntropy (R.map fun xs => (p4Out xs, xs.2)) -
      shannonEntropy (R.map fun xs => (xs.1, p4Out xs, xs.2)) -
      shannonEntropy (R.map Prod.snd) = _
    rw [Known.Operational.shannonEntropy_map_of_injective _ Function.injective_id, hsOut,
      Known.Operational.shannonEntropy_map_of_injective _ hXYS, hs, hOut]
    ring
  · simp only [condMutualInfo, pathJoint, map_comp_eq, Function.comp_def]
    change shannonEntropy (R.map fun xs => (xs.2, xs.1)) +
      shannonEntropy (R.map fun xs => (p4Out xs, xs.1)) -
      shannonEntropy (R.map fun xs => (xs.2, p4Out xs, xs.1)) -
      shannonEntropy (R.map Prod.fst) = _
    rw [Known.Operational.shannonEntropy_map_of_injective _ hswap, Known.Operational.shannonEntropy_map_of_injective _ hxOut,
      Known.Operational.shannonEntropy_map_of_injective _ hSYX, hx, hR]
    ring
  · simp only [mutualInfo, pathJoint, ← Known.Operational.map_fst_eq_fst, ← Known.Operational.map_snd_eq_snd,
      map_comp_eq, Function.comp_def]
    change shannonEntropy (R.map id) + shannonEntropy (R.map p4Out) -
      shannonEntropy (R.map fun xs => (xs, p4Out xs)) = _
    rw [Known.Operational.shannonEntropy_map_of_injective _ Function.injective_id,
      Known.Operational.shannonEntropy_map_of_injective _ hgraph, hOut]
    ring

private noncomputable def pathUniformInput : ProbDist (Fin 4) where
  pmf x := if x = 0 ∨ x = 3 then 1 / 3 else 1 / 6
  nonneg := fun x => by split_ifs <;> norm_num
  sum_one := by norm_num [Fin.sum_univ_four]

private theorem pathUniformInput_B : pathUniformInput.map p4B = ProbDist.uniform := by
  apply probDist_ext
  intro y
  fin_cases y <;> norm_num [ProbDist.map, ProbDist.uniform, pathUniformInput, p4B,
    Fin.sum_univ_four, Fintype.card_fin]

private theorem pathUniformInput_C : pathUniformInput.map p4C = ProbDist.uniform := by
  apply probDist_ext
  intro y
  fin_cases y <;> norm_num [ProbDist.map, ProbDist.uniform, pathUniformInput, p4C,
    Fin.sum_univ_four, Fintype.card_fin]

private noncomputable def pathStateRates (s : Fin 2) : ℝ :=
  if s = 0 then 1 else Real.logb 2 3

private theorem pathStateRate_formula (Q : ProbDist (Fin 2)) :
    expectedRate pathStateRates Q = Q.pmf 0 + Q.pmf 1 * Real.logb 2 3 := by
  simp [expectedRate, pathStateRates, Fin.sum_univ_two]

private theorem pathRate_bound (P : ProbDist (Fin 4)) (Q : ProbDist (Fin 2)) :
    Q.pmf 0 * shannonEntropy (P.map p4B) + Q.pmf 1 * shannonEntropy (P.map p4C) ≤
      expectedRate pathStateRates Q := by
  have hB := shannonEntropy_le_log2_card (P.map p4B)
  have hC := shannonEntropy_le_log2_card (P.map p4C)
  rw [Fintype.card_fin, Nat.cast_ofNat, log2, div_self (Real.log_pos one_lt_two).ne'] at hB
  rw [Fintype.card_fin, Nat.cast_ofNat] at hC
  change shannonEntropy (P.map p4C) ≤ Real.logb 2 3 at hC
  rw [pathStateRate_formula]
  simpa only [mul_one] using add_le_add
    (mul_le_mul_of_nonneg_left hB (Q.nonneg 0)) (mul_le_mul_of_nonneg_left hC (Q.nonneg 1))

private theorem pathRate_attainment (Q : ProbDist (Fin 2)) :
    Q.pmf 0 * shannonEntropy (pathUniformInput.map p4B) +
      Q.pmf 1 * shannonEntropy (pathUniformInput.map p4C) = expectedRate pathStateRates Q := by
  rw [pathUniformInput_B, pathUniformInput_C, Known.shannonEntropy_uniform,
    Known.shannonEntropy_uniform, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_ofNat, Nat.cast_ofNat, pathStateRate_formula]
  have h2 : log2 2 = 1 := div_self (Real.log_pos one_lt_two).ne'
  rw [h2, mul_one]
  rfl

private theorem pathController (Q : ProbDist (Fin 2)) :
    Q.pmf 1 = 1 - Q.pmf 0 ∧ shannonEntropy Q = binaryEntropy (Q.pmf 0) := by
  have hsum := Q.sum_one
  rw [Fin.sum_univ_two] at hsum
  have h1 : Q.pmf 1 = 1 - Q.pmf 0 := by linarith
  exact ⟨h1, by rw [shannonEntropy, Fin.sum_univ_two, h1, binaryEntropy]⟩

private theorem pathSwitching_eq_avgRegion : switchingRegion pathStateRates = p4AvgRegion := by
  ext p
  constructor
  · rintro ⟨hp₁, hp₂, Q, hr₁, hr₂⟩
    obtain ⟨h₁, hent⟩ := pathController Q
    rw [pathStateRate_formula, h₁] at hr₁
    rw [hent] at hr₂
    exact ⟨hp₁, hp₂, Q.pmf 0, Q.nonneg 0, by linarith [Q.nonneg 1], hr₁, hr₂⟩
  · rintro ⟨hp₁, hp₂, q, hq₀, hq₁, hr₁, hr₂⟩
    let Q : ProbDist (Fin 2) :=
      { pmf := fun s => if s = 0 then q else 1 - q
        nonneg := fun s => by split_ifs <;> linarith
        sum_one := by simp [Fin.sum_univ_two] }
    have hq : Q.pmf 0 = q := by simp [Q]
    obtain ⟨h₁, hent⟩ := pathController Q
    rw [hq] at h₁ hent
    refine ⟨hp₁, hp₂, Q, ?_, ?_⟩
    · simpa only [pathStateRate_formula, hq, h₁] using hr₁
    · rwa [hent]

/-- Proposition 1(a): the product-input region equals the operational average-error region. -/
theorem p4_operationalRegion_eq_avgRegion : macOperationalRegion p4Mac = p4AvgRegion := by
  rw [← pathSwitching_eq_avgRegion]
  apply Set.Subset.antisymm
  · apply macOperationalRegion_subset_switchingRegion
    · intro P Q
      rw [(pathInformations P Q).1]
      exact pathRate_bound P Q
    · intro P Q
      exact (pathInformations P Q).2.1.le
  · rw [mac_capacity_theorem p4Mac]
    unfold macSingleLetterRegion
    rintro p ⟨hp₁, hp₂, Q, hr₁, hr₂⟩
    refine subset_closure (subset_convexHull ℝ _ ?_)
    refine Set.mem_iUnion.mpr ⟨pathUniformInput, Set.mem_iUnion.mpr ⟨Q, ?_⟩⟩
    obtain ⟨h₁, h₂, h₁₂⟩ := pathInformations pathUniformInput Q
    simp only [pathRate_attainment] at h₁ h₁₂
    refine ⟨hp₁, hp₂, h₁.symm ▸ hr₁, h₂.symm ▸ hr₂, ?_⟩
    exact h₁₂.symm ▸ add_le_add hr₁ hr₂

/-- The average-error region of the original six-letter MAC. -/
theorem six_operationalRegion_eq_avgRegion : macOperationalRegion sixMac = p4AvgRegion :=
  sixMac_eq_p4Mac.2.trans p4_operationalRegion_eq_avgRegion

/-- Proposition 1(c): the maximal-error closure has a sum-rate maximizer,
and its sum-rate is at least the two-letter block-coset rate. -/
theorem six_maximalClosure_sumRate_attainment :
    ∃ p ∈ closure (macMaxErrorRegion sixMac),
      (1 / 2 : ℝ) * Real.logb 2 21 ≤ p.1 + p.2 ∧
      ∀ q ∈ closure (macMaxErrorRegion sixMac), q.1 + q.2 ≤ p.1 + p.2 := by
  let C := closure (macMaxErrorRegion sixMac)
  have hsub : C ⊆ Set.Icc (0 : ℝ) (Real.logb 2 5) ×ˢ Set.Icc (0 : ℝ) (Real.logb 2 5) := by
    intro p hp
    have havg := closure_macMaxErrorRegion_subset_macOperationalRegion sixMac hp
    rw [six_operationalRegion_eq_avgRegion] at havg
    have h₁ := havg.1
    have h₂ := havg.2.1
    have hmax := p4AvgRegion_max_sumRate.1 p havg
    exact ⟨⟨h₁, by linarith⟩, ⟨h₂, by linarith⟩⟩
  have hcompact : IsCompact C :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure hsub
  obtain ⟨q, hq, hrate⟩ := p4_two_letter_sumRate_ge.1
  obtain ⟨p, hp, hmax⟩ := hcompact.exists_isMaxOn ⟨q, hq⟩
    (continuous_fst.add continuous_snd).continuousOn
  have hcompare := isMaxOn_iff.mp hmax
  exact ⟨p, hp, hrate ▸ hcompare q hq, hcompare⟩

run_cmd do
  for result in #[``p4_operationalRegion_eq_avgRegion, ``six_operationalRegion_eq_avgRegion,
      ``six_maximalClosure_sumRate_attainment] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on non-standard axiom {ax}"

end InfoTheory.PaperProofs.MacMaxErrorSwitching
