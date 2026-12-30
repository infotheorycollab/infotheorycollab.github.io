import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.CitedInputs
import InfoTheory.PaperProofs.AwgnReliabilityPairEnergySupport.MomentFeasibility

/-! The Delsarte primal attains the polynomial bound on the truncated interval. -/

open Finset MeasureTheory Set

namespace InfoTheory.PaperProofs.AwgnReliabilityPairEnergy

/-- A hard-feasible measure of total mass `D_poly - 1`. At that fixed mass, each finite
list of moment constraints is feasible by separation. Compactness of the probability
measures on the interval then gives a measure satisfying every constraint. -/
theorem delsarte_optimal_measure (hD : DelsarteGegenbauerInput) {n : ℕ} {s : ℝ} :
    ∃ ν : Measure ℝ, IsHardFeasible (hD.p n) s ν ∧
      D_poly (hD.p n) s ≤ 1 + ν.real (Set.Icc (-1 : ℝ) s) := by
  classical
  by_cases hsmall : D_poly (hD.p n) s ≤ 1
  · refine ⟨0, ⟨inferInstance, by simp, fun j hj => by simp⟩, ?_⟩
    simpa using hsmall
  let K := Set.Icc (-1 : ℝ) s
  let m := D_poly (hD.p n) s - 1
  have hm : 0 < m := sub_pos.mpr (lt_of_not_ge hsmall)
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let q (j : ℕ) : C(K, ℝ) :=
    ⟨fun x => hD.p n (j + 1) x, (hD.p_continuous n (j + 1)).comp continuous_subtype_val⟩
  have hbdd : BddBelow { v : ℝ | ∃ (k : ℕ) (b : Fin k → ℝ), 1 ≤ k ∧
      (∀ j, 0 ≤ b j) ∧ (∀ t ∈ K, 1 + ∑ j : Fin k, b j * hD.p n (j.1 + 1) t ≤ 0) ∧
      v = 1 + ∑ j : Fin k, b j } := by
    refine ⟨1, ?_⟩
    rintro v ⟨k, b, _, hb, _, rfl⟩
    have hb0 : 0 ≤ ∑ j, b j := sum_nonneg (fun j _ => hb j)
    linarith
  let B (k : ℕ) : Set (ProbabilityMeasure K) := ⋂ j : Fin (k + 1),
    {μ | -1 ≤ m * ∫ x, q j.val x ∂μ}
  have hBclosed (k : ℕ) : IsClosed (B k) := isClosed_iInter fun j =>
    isClosed_le continuous_const <| continuous_const.mul
      (ProbabilityMeasure.continuous_integral_continuousMap (q j.val))
  have hBmono (k : ℕ) : B (k + 1) ⊆ B k := by
    intro μ hμ
    exact Set.mem_iInter.mpr fun j => Set.mem_iInter.mp hμ j.castSucc
  have hBnonempty (k : ℕ) : (B k).Nonempty := by
    have hdual (b : Fin (k + 1) → ℝ) (hb : ∀ j, 0 ≤ b j)
        (hcert : ∀ x : K, 1 + ∑ j : Fin (k + 1), b j * q j.val x ≤ 0) :
        m ≤ ∑ j, b j := by
      have hval : D_poly (hD.p n) s ≤ 1 + ∑ j, b j := csInf_le hbdd
        ⟨k + 1, b, by omega, hb, fun t ht => hcert ⟨t, ht⟩, rfl⟩
      dsimp [m]
      linarith
    obtain ⟨μ, hμ⟩ := exists_probabilityMeasure_with_moments
      (fun j : Fin (k + 1) => q j.val) hm hdual
    exact ⟨μ, Set.mem_iInter.mpr hμ⟩
  obtain ⟨μ, hμ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    B hBmono hBnonempty (hBclosed 0).isCompact hBclosed
  let μmap : Measure ℝ := Measure.map ((↑) : K → ℝ) (μ : Measure K)
  let ν : Measure ℝ := ENNReal.ofReal m • μmap
  have hmapSupport : μmap Kᶜ = 0 := by
    dsimp only [μmap]
    rw [Measure.map_apply measurable_subtype_coe measurableSet_Icc.compl]
    have hempty : ((↑) : K → ℝ) ⁻¹' Kᶜ = ∅ := by
      ext x; simp
    rw [hempty, measure_empty]
  have hmapMass : μmap K = 1 := by
    dsimp only [μmap]
    rw [Measure.map_apply measurable_subtype_coe measurableSet_Icc]
    have huniv : ((↑) : K → ℝ) ⁻¹' K = Set.univ := by
      ext x; simp
    rw [huniv, measure_univ]
  have hfinite : IsFiniteMeasure ν := ⟨by
    simp [ν, μmap, smul_eq_mul, Measure.map_apply measurable_subtype_coe]⟩
  have hνsupport : ν Kᶜ = 0 := by
    simp [ν, smul_eq_mul, hmapSupport]
  have hνmass : ν.real K = m := by
    simp [measureReal_def, ν, smul_eq_mul, hmapMass, hm.le]
  have hrestr : μmap.restrict K = μmap :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hmapSupport)
  refine ⟨ν, ⟨hfinite, hνsupport, ?_⟩, ?_⟩
  · intro j hj
    let i : Fin (j - 1 + 1) := ⟨j - 1, Nat.lt_succ_self _⟩
    have hi : i.val + 1 = j := by dsimp [i]; omega
    have hμj : -1 ≤ m * ∫ (x : K), hD.p n j x ∂μ := by
      have h := Set.mem_iInter.mp (Set.mem_iInter.mp hμ (j - 1)) i
      change -1 ≤ m * ∫ (x : K), hD.p n (i.val + 1) x ∂μ at h
      rwa [hi] at h
    change 0 ≤ 1 + ∫ t, hD.p n j t ∂(ν.restrict K)
    dsimp only [ν]
    rw [Measure.restrict_smul, hrestr, integral_smul_measure, ENNReal.toReal_ofReal hm.le,
      smul_eq_mul]
    dsimp only [μmap]
    rw [integral_map measurable_subtype_coe.aemeasurable
      (hD.p_continuous n j).aestronglyMeasurable]
    linarith
  · change D_poly (hD.p n) s ≤ 1 + ν.real K
    rw [hνmass]
    dsimp [m]
    linarith

end InfoTheory.PaperProofs.AwgnReliabilityPairEnergy
