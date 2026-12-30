import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.PriorityFaceService

/-! The independent-region witness at probability-one priority access. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

def priorityAccessVector (P : PriorityFaceAccess) : Fin 3 → ℝ :=
  ![1 - (P.clear : ℝ), 1, (P.contend : ℝ)]

def priorityArrivalVector (lam : ℝ) (A2 A3 : PMF ℕ) : Fin 3 → ℝ :=
  ![lam, priorityArrivalMean A2, priorityArrivalMean A3]

private theorem positive_gap_root {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (hgap : 0 < x - (a + x) * (b + x)) :
    let y := priorityIndependentCollisions a b
    0 ≤ y ∧ y < x ∧ y = (a + y) * (b + y) := by
  let s := 1 - a - b
  let d := s^2 - 4 * a * b
  let y := priorityIndependentCollisions a b
  have hs : 0 < s := pos_of_mul_pos_right
    (show 0 < x * s by
      dsimp only [s]
      nlinarith only [hgap, sq_nonneg x, mul_pos ha hb]) hx
  have hd : 0 < d := by
    dsimp only [d,s]
    nlinarith only [hgap, sq_nonneg (2 * x - (1 - a - b))]
  have hsq := Real.sq_sqrt hd.le
  have hsd : Real.sqrt d ≤ s := by
    by_contra! h
    have hsq' := mul_self_lt_mul_self hs.le h
    dsimp only [d] at hsq
    nlinarith only [hsq, hsq', mul_pos ha hb]
  have hy : y = (s - Real.sqrt d) / 2 := rfl
  have hy₀ : 0 ≤ y := by linarith only [hy, hsd]
  have hyx : y < x := by
    by_contra! h
    have hle : Real.sqrt d ≤ s - 2*x := by linarith only [hy, h]
    have hsq' := mul_self_le_mul_self (Real.sqrt_nonneg d) hle
    dsimp only [d, s] at hsq hsq'
    nlinarith only [hgap, hsq, hsq']
  have hy_eq : y = (a + y) * (b + y) := by
    rw [hy]
    dsimp only [d, s] at hsq ⊢
    nlinarith only [hsq]
  exact ⟨hy₀, hyx, hy_eq⟩

/-- The smaller independent quadratic root gives feasible attempt
probabilities at the actual endpoint and hence the exact outer service
section in the independent region. -/
theorem priority_face_mem_hatLambda (P : PriorityFaceAccess)
    (π : PMF PriorityFaceQueues) (A2 A3 : PMF ℕ) (hinv : priorityInvariant P π A2 A3)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (hmean2 : 0 < priorityArrivalMean A2) (hmean3 : 0 < priorityArrivalMean A3)
    {lam : ℝ} (hlam : 0 ≤ lam) (hupper : lam ≤ priorityIndependentService P A2 A3) :
    priorityArrivalVector lam A2 A3 ∈ hatLambda (priorityAccessVector P) := by
  let c := (P.clear : ℝ)
  let p := (P.contend : ℝ)
  let a := priorityArrivalMean A2 / c
  let b := priorityArrivalMean A3 / c
  let t := π.toMeasure.real alohaQuadrant10
  let u := π.toMeasure.real alohaQuadrant01
  let v := π.toMeasure.real alohaQuadrant11
  let x := p * v
  let y := priorityIndependentCollisions a b
  let q2 := a + y
  let q3 := b + y
  have hc : 0 < c := P.clear_pos
  have hp : 0 < p := P.contend_pos
  obtain ⟨_, hρ3, hlower, hcov⟩ := priority_face_positive_covariance P π A2 A3 hinv h2 h3 hmean2 hmean3
  have hpos := hlower.trans_le hcov
  rw [priority_occupancy_covariance] at hpos
  obtain ⟨hbal2, hbal3⟩ := priority_stationary_quadrant_rates P π A2 A3 hinv h2 h3
  have ha : a = t + (1 - p) * v := by
    apply (div_eq_iff hc.ne').mpr
    linear_combination hbal2
  have hb : b = p * u := by
    apply (div_eq_iff hc.ne').mpr
    linear_combination hbal3
  have ha2 : a + x = t + v := by rw [ha]; dsimp only [x]; ring
  have ha3 : b + x = p * priorityRho3 π := by
    rw [hb, priorityRho3]
    dsimp only [x, u, v]
    ring
  have hgap : 0 < x - (a + x) * (b + x) := by
    rw [ha2, ha3]
    have hf : x - (t + v) * (p * priorityRho3 π) =
        p * (v - (t + v) * priorityRho3 π) := by dsimp only [x]; ring
    rw [hf]
    exact mul_pos hp hpos
  obtain ⟨hy₀, hyx, heq⟩ := positive_gap_root (div_pos hmean2 hc) (div_pos hmean3 hc)
    (mul_nonneg hp.le measureReal_nonneg) hgap
  have hq2 : 0 ≤ q2 := add_nonneg (div_pos hmean2 hc).le hy₀
  have hq3 : 0 ≤ q3 := add_nonneg (div_pos hmean3 hc).le hy₀
  have hq2₁ : q2 ≤ 1 := by
    have ht : t + v ≤ 1 := by
      have h := aloha_quadrants_total π
      have h₀ : 0 ≤ π.toMeasure.real ({(0, 0)} : Set PriorityFaceQueues) := measureReal_nonneg
      have h₁ : 0 ≤ u := measureReal_nonneg
      dsimp only [t, u, v] at *
      linarith only [h, h₀, h₁]
    have hl : q2 ≤ a + x := add_le_add (le_refl a) hyx.le
    rw [ha2] at hl
    exact hl.trans ht
  have hq3p : q3 ≤ p := by
    have hl : q3 ≤ b + x := add_le_add (le_refl b) hyx.le
    rw [ha3] at hl
    exact hl.trans (mul_le_of_le_one_right hp.le hρ3.le)
  have hq2eq : a = q2 * (1 - q3) := by dsimp only [q2,q3,y]; nlinarith only [heq]
  have hq3eq : b = q3 * (1 - q2) := by dsimp only [q2,q3,y]; nlinarith only [heq]
  have hmu : priorityIndependentService P A2 A3 = (1 - c) * (1 - q2) * (1 - q3) := by
    change (1 - c) * (1 - a - b - y) = _
    have he : 1 - a - b - y = (1 - q2) * (1 - q3) := by
      dsimp only [q2,q3,y]
      nlinarith only [heq]
    rw [he]
    ring
  refine ⟨?_, ![1 - c, q2, q3], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [priorityArrivalVector, hlam, hmean2.le, hmean3.le]
  · have hpc : 0 ≤ 1 - c := sub_nonneg.mpr P.clear.property.2
    intro i
    fin_cases i
    · exact ⟨hpc, le_rfl⟩
    · exact ⟨hq2, hq2₁⟩
    · exact ⟨hq3, hq3p⟩
  · intro i
    fin_cases i
    · change lam ≤ ![1 - c, q2, q3] 0 *
        ∏ j ∈ Finset.univ.erase (0 : Fin 3), (1 - ![1 - c, q2, q3] j)
      rw [show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide, Finset.prod_pair (by decide)]
      simpa [hmu, mul_assoc] using hupper
    · change priorityArrivalMean A2 ≤ ![1 - c, q2, q3] 1 *
        ∏ j ∈ Finset.univ.erase (1 : Fin 3), (1 - ![1 - c, q2, q3] j)
      rw [show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide, Finset.prod_pair (by decide)]
      have h2' : priorityArrivalMean A2 = c * (q2 * (1 - q3)) := by
        have he : priorityArrivalMean A2 = a * c := by dsimp only [a]; field_simp [hc.ne']
        rw [he, hq2eq, mul_comm]
      simp
      linarith only [h2']
    · change priorityArrivalMean A3 ≤ ![1 - c, q2, q3] 2 *
        ∏ j ∈ Finset.univ.erase (2 : Fin 3), (1 - ![1 - c, q2, q3] j)
      rw [show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide, Finset.prod_pair (by decide)]
      have h3' : priorityArrivalMean A3 = c * (q3 * (1 - q2)) := by
        have he : priorityArrivalMean A3 = b * c := by dsimp only [b]; field_simp [hc.ne']
        rw [he, hq3eq, mul_comm]
      simp
      linarith only [h3']

/-- A fixed stable priority section has an explicit point in the
independent region above the actual user 1 service. It also belongs
to the Massey–Mathys region. -/
theorem priority_face_region_midpoint (P : PriorityFaceAccess)
    (π : PMF PriorityFaceQueues) (A2 A3 : PMF ℕ) (hinv : priorityInvariant P π A2 A3)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (hmean2 : 0 < priorityArrivalMean A2) (hmean3 : 0 < priorityArrivalMean A3)
    (hp1 : (P.clear : ℝ) < 1) :
    let lam := (priorityService P π + priorityIndependentService P A2 A3) / 2
    priorityService P π < lam ∧ lam < priorityIndependentService P A2 A3 ∧
    priorityArrivalVector lam A2 A3 ∈ hatLambda (priorityAccessVector P) ∧
    priorityArrivalVector lam A2 A3 ∈ regionM 3 := by
  let lam := (priorityService P π + priorityIndependentService P A2 A3) / 2
  have hs := priority_face_strict_service P π A2 A3 hinv h2 h3 hmean2 hmean3 hp1
  have hlo : priorityService P π < lam := by dsimp only [lam]; linarith only [hs]
  have hhi : lam < priorityIndependentService P A2 A3 := by dsimp only [lam]; linarith only [hs]
  have hnonneg : 0 ≤ priorityService P π :=
    mul_nonneg (sub_nonneg.mpr P.clear.property.2)
      (add_nonneg measureReal_nonneg (mul_nonneg (sub_nonneg.mpr P.contend_lt.le) measureReal_nonneg))
  have hmem := priority_face_mem_hatLambda P π A2 A3 hinv h2 h3 hmean2 hmean3
    (hnonneg.trans hlo.le) hhi.le
  have hbox (i : Fin 3) : 0 ≤ priorityAccessVector P i ∧ priorityAccessVector P i ≤ 1 := by
    fin_cases i
    · exact ⟨sub_nonneg.mpr P.clear.property.2, sub_le_self 1 P.clear_pos.le⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨P.contend_pos.le, P.contend_lt.le⟩
  exact ⟨hlo, hhi, hmem, hatLambda_subset_regionM hbox hmem⟩

/-- Any enclosed dominant region with the actual service threshold on
the fixed stable slice is properly contained in both outer regions. -/
theorem priority_face_strict_regions (P : PriorityFaceAccess)
    (π : PMF PriorityFaceQueues) (A2 A3 : PMF ℕ) (hinv : priorityInvariant P π A2 A3)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (hmean2 : 0 < priorityArrivalMean A2) (hmean3 : 0 < priorityArrivalMean A3)
    (hp1 : (P.clear : ℝ) < 1) (R : Set (Fin 3 → ℝ))
    (hR : R ⊆ hatLambda (priorityAccessVector P))
    (hthreshold : ∀ lam, priorityArrivalVector lam A2 A3 ∈ R → lam ≤ priorityService P π) :
    R ⊂ hatLambda (priorityAccessVector P) ∧ R ⊂ regionM 3 := by
  let lam := (priorityService P π + priorityIndependentService P A2 A3) / 2
  obtain ⟨hlo, _, hmem, hmemM⟩ := priority_face_region_midpoint P π A2 A3 hinv h2 h3 hmean2 hmean3 hp1
  have hnot : priorityArrivalVector lam A2 A3 ∉ R := fun h => hlo.not_ge (hthreshold lam h)
  have hbox (i : Fin 3) : 0 ≤ priorityAccessVector P i ∧ priorityAccessVector P i ≤ 1 := by
    fin_cases i
    · exact ⟨sub_nonneg.mpr P.clear.property.2, sub_le_self 1 P.clear_pos.le⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨P.contend_pos.le, P.contend_lt.le⟩
  refine ⟨Set.ssubset_iff_subset_ne.mpr ⟨hR, ?_⟩,
    Set.ssubset_iff_subset_ne.mpr ⟨hR.trans (hatLambda_subset_regionM hbox), ?_⟩⟩
  · intro he
    exact hnot (he.symm ▸ hmem)
  · intro he
    exact hnot (he.symm ▸ hmemM)

/-- On the explicit fixed-rate dominant slice no independent-region
enclosure premise is needed. The actual service threshold and the
smaller-root witness give both strict containments directly. -/
theorem priority_face_strict_threshold_slice (P : PriorityFaceAccess)
    (π : PMF PriorityFaceQueues) (A2 A3 : PMF ℕ) (hinv : priorityInvariant P π A2 A3)
    (h2 : Integrable (fun n : ℕ => (n : ℝ)) A2.toMeasure)
    (h3 : Integrable (fun n : ℕ => (n : ℝ)) A3.toMeasure)
    (hmean2 : 0 < priorityArrivalMean A2) (hmean3 : 0 < priorityArrivalMean A3)
    (hp1 : (P.clear : ℝ) < 1) :
    let R := {w : Fin 3 → ℝ | ∃ lam : ℝ,
      0 ≤ lam ∧ lam < priorityService P π ∧ w = priorityArrivalVector lam A2 A3}
    R ⊂ hatLambda (priorityAccessVector P) ∧ R ⊂ regionM 3 := by
  let R := {w : Fin 3 → ℝ | ∃ lam : ℝ,
    0 ≤ lam ∧ lam < priorityService P π ∧ w = priorityArrivalVector lam A2 A3}
  apply priority_face_strict_regions P π A2 A3 hinv h2 h3 hmean2 hmean3 hp1 R
  · rintro w ⟨lam, hnonneg, hlt, rfl⟩
    have hs := priority_face_strict_service P π A2 A3 hinv h2 h3 hmean2 hmean3 hp1
    exact priority_face_mem_hatLambda P π A2 A3 hinv h2 h3 hmean2 hmean3
      hnonneg (hlt.trans hs).le
  · intro lam hmem
    obtain ⟨l, _, hl, he⟩ := hmem
    have he₀ := congrArg (fun w : Fin 3 → ℝ => w 0) he
    change lam = l at he₀
    rw [he₀]
    exact hl.le

open Lean Elab Command in
run_cmd do
  for n in [``priorityAccessVector, ``priorityArrivalVector, ``priority_face_mem_hatLambda,
      ``priority_face_region_midpoint, ``priority_face_strict_regions, ``priority_face_strict_threshold_slice] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
