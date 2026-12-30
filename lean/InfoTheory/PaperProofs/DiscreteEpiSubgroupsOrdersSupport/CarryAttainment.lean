import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.CarryMaximum
import InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.CarrySeparatedMix

/-!
# Unit-step attainment by two separated uniform intervals
-/

open MeasureTheory Filter Topology

namespace InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport

open GroupPMF

private noncomputable def carryUnitPhase (k : ℕ) (hk : 1 ≤ k) (W : GroupPMF ℤ) (f : ℝ) : ℝ :=
  if h : 0 < f ∧ f < 1 then
    treeChannelMI (carryCondDist k hk f h.1 h.2) (fun j : Fin k => shiftPMF W (j : ℤ))
  else 0

private theorem carryUnitPhase_integral (k : ℕ) (hk : 1 ≤ k) (W : GroupPMF ℤ) :
    (∫ f in Set.Ioo (0 : ℝ) 1, carryUnitPhase k hk W f) = carryJitterOverhead k hk 1 W := by
  simp only [carryUnitPhase, carryJitterOverhead, Nat.cast_one, one_mul]

private theorem carryUnitPhase_uniform_integrable {k L : ℕ} (hk : 2 ≤ k) (hL : 0 < L) :
    IntegrableOn (carryUnitPhase k (by omega) (uniformCarryInterval L hL)) (Set.Ioo 0 1) volume := by
  have hi := integrableOn_carryWindowEntropy hk L
  refine (hi.div_const (L : ℝ)).congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1))]
    with f hf
  unfold carryUnitPhase
  rw [dite_eq_left (Set.mem_Ioo.mp hf)]
  symm
  apply (eq_div_iff (by exact_mod_cast hL.ne' : (L : ℝ) ≠ 0)).mpr
  rw [mul_comm]
  exact uniformCarryInterval_channel_window (by omega) hL (carryCondDist k (by omega) f hf.1 hf.2)
    (fun j => irwinHallPDF k ((j : ℝ) + f)) (by intro v; simp [carryCondDist])
    (irwinHall_grid_support hf.1 hf.2)

private theorem carryUnitPhase_shift (k : ℕ) (hk : 1 ≤ k) (W : GroupPMF ℤ) (s : ℤ) :
    carryUnitPhase k hk (shiftPMF W s) = carryUnitPhase k hk W := by
  funext f
  unfold carryUnitPhase
  split_ifs
  · have hshift : (fun j : Fin k => shiftPMF (shiftPMF W s) (j : ℤ)) =
        fun j : Fin k => shiftPMF (shiftPMF W (j : ℤ)) s := by
      funext j
      apply GroupPMF.ext
      intro x
      change W.pmf (x - (j : ℤ) - s) = W.pmf (x - s - (j : ℤ))
      congr 1
      ring
    rw [hshift, treeChannelMI_shiftOutputs]
  · rfl

private theorem carryUnitPhase_mix (k : ℕ) (hk : 1 ≤ k) (P Q : GroupPMF ℤ)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1) (S : Finset ℤ)
    (hP : ∀ (j : Fin k) y, y ∉ S → P.pmf (y - (j : ℤ)) = 0)
    (hQ : ∀ (j : Fin k) y, y ∉ S → Q.pmf (y - (j : ℤ)) = 0)
    (hsep : ∀ y, (∀ j : Fin k, P.pmf (y - (j : ℤ)) = 0) ∨
      (∀ j : Fin k, Q.pmf (y - (j : ℤ)) = 0)) (f : ℝ) :
    carryUnitPhase k hk (carryPMFMix a ha.le ha'.le P Q) f =
      a * carryUnitPhase k hk P f + (1 - a) * carryUnitPhase k hk Q f := by
  unfold carryUnitPhase
  split_ifs with hf
  · let J := carryCondDist k hk f hf.1 hf.2
    have hrow (j : Fin k) :
        shiftPMF (carryPMFMix a ha.le ha'.le P Q) (j : ℤ) =
          carryPMFMix a ha.le ha'.le (shiftPMF P (j : ℤ)) (shiftPMF Q (j : ℤ)) :=
      GroupPMF.ext fun _ => rfl
    simp_rw [hrow]
    exact treeChannelMI_mix_of_disjoint_outputs J (fun j => shiftPMF P (j : ℤ))
      (fun j => shiftPMF Q (j : ℤ)) ha ha' S hP hQ hsep
  · ring

private theorem carryUnit_uniform_pair {k L : ℕ} (hk : 2 ≤ k) (hL : 0 < L)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    let P := uniformCarryInterval L hL
    let Q := uniformCarryInterval (L + 1) (by omega)
    let s := (L : ℤ) + k + 1
    let W := carryPMFMix a ha.le ha'.le P (shiftPMF Q s)
    shiftTV W 1 = a / (L : ℝ) + (1 - a) / ((L + 1 : ℕ) : ℝ) ∧
      carryJitterOverhead k (by omega) 1 W =
        a * carryJitterOverhead k (by omega) 1 P +
          (1 - a) * carryJitterOverhead k (by omega) 1 Q := by
  dsimp only
  let P := uniformCarryInterval L hL
  let Q := uniformCarryInterval (L + 1) (by omega)
  let s := (L : ℤ) + k + 1
  let S := Finset.Ico 0 (s + k + L + 1)
  have hp_out (y : ℤ) (hy : y < 0 ∨ (L : ℤ) ≤ y) : P.pmf y = 0 := by
    change (if y ∈ Finset.Ico (0 : ℤ) (L : ℤ) then 1 / (L : ℝ) else 0) = 0
    apply ite_eq_right
    simp only [Finset.mem_Ico]
    omega
  have hq_out (y : ℤ) (hy : y < 0 ∨ ((L + 1 : ℕ) : ℤ) ≤ y) : Q.pmf y = 0 := by
    change (if y ∈ Finset.Ico (0 : ℤ) ((L + 1 : ℕ) : ℤ) then 1 / ((L + 1 : ℕ) : ℝ) else 0) = 0
    apply ite_eq_right
    simp only [Finset.mem_Ico]
    omega
  have hTVsep (y : ℤ) :
      (P.pmf y = 0 ∧ P.pmf (y - 1) = 0) ∨
        ((shiftPMF Q s).pmf y = 0 ∧ (shiftPMF Q s).pmf (y - 1) = 0) := by
    by_cases hy : y < s
    · exact Or.inr ⟨hq_out _ (Or.inl (by omega)), hq_out _ (Or.inl (by omega))⟩
    · dsimp only [s] at hy
      exact Or.inl ⟨hp_out _ (Or.inr (by omega)), hp_out _ (Or.inr (by omega))⟩
  have hP (j : Fin k) (y : ℤ) (hy : y ∉ S) : P.pmf (y - (j : ℤ)) = 0 := by
    have hj : (j : ℤ) < (k : ℤ) := by exact_mod_cast j.isLt
    dsimp only [S, s] at hy
    simp only [Finset.mem_Ico] at hy
    exact hp_out _ (by omega)
  have hQ (j : Fin k) (y : ℤ) (hy : y ∉ S) :
      (shiftPMF Q s).pmf (y - (j : ℤ)) = 0 := by
    have hj : (j : ℤ) < (k : ℤ) := by exact_mod_cast j.isLt
    dsimp only [S] at hy
    simp only [Finset.mem_Ico] at hy
    exact hq_out _ (by dsimp only [s] at *; omega)
  have hsep (y : ℤ) : (∀ j : Fin k, P.pmf (y - (j : ℤ)) = 0) ∨
      (∀ j : Fin k, (shiftPMF Q s).pmf (y - (j : ℤ)) = 0) := by
    by_cases hy : y < s
    · exact Or.inr fun j => hq_out _ (Or.inl (by omega))
    · dsimp only [s] at hy
      refine Or.inl fun j => hp_out _ (Or.inr ?_)
      have hj : (j : ℤ) < (k : ℤ) := by exact_mod_cast j.isLt
      omega
  constructor
  · change shiftTV (carryPMFMix a ha.le ha'.le P (shiftPMF Q s)) 1 = _
    rw [shiftTV_carryPMFMix_of_disjoint_shifts P (shiftPMF Q s) ha.le ha'.le 1 hTVsep,
      shiftTV_shiftPMF, show shiftTV P 1 = 1 / (L : ℝ) from shiftTV_uniformCarryInterval hL,
      show shiftTV Q 1 = 1 / ((L + 1 : ℕ) : ℝ) from shiftTV_uniformCarryInterval (by omega)]
    rw [mul_one_div, mul_one_div]
  · change carryJitterOverhead k (by omega) 1 (carryPMFMix a ha.le ha'.le P (shiftPMF Q s)) =
      a * carryJitterOverhead k (by omega) 1 P + (1 - a) * carryJitterOverhead k (by omega) 1 Q
    simp_rw [← carryUnitPhase_integral]
    simp_rw [carryUnitPhase_mix k (by omega) P (shiftPMF Q s) ha ha' S hP hQ hsep]
    rw [carryUnitPhase_shift]
    have hPi : IntegrableOn (carryUnitPhase k (by omega) P) (Set.Ioo 0 1) volume :=
      carryUnitPhase_uniform_integrable hk hL
    have hQi : IntegrableOn (carryUnitPhase k (by omega) Q) (Set.Ioo 0 1) volume :=
      carryUnitPhase_uniform_integrable hk (by omega)
    rw [integral_add (hPi.const_mul a) (hQi.const_mul (1 - a)), integral_const_mul, integral_const_mul]

/-- The two separated intervals used by the attainment construction. At an
endpoint the second interval can have zero mixture weight. -/
noncomputable def carrySeparatedPair (k L : ℕ) (hL : 0 < L) (a : ℝ) (ha : 0 ≤ a)
    (ha' : a ≤ 1) : GroupPMF ℤ :=
  carryPMFMix a ha ha' (uniformCarryInterval L hL)
    (shiftPMF (uniformCarryInterval (L + 1) (by omega)) ((L : ℤ) + k + 1))

/-- For every positive unit shift distance, some mixture of uniform intervals
attains the carry perspective value at that distance. -/
theorem carryJitterPsi_attained_unitStep {k : ℕ} (hk : 2 ≤ k) {θ : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1) :
    ∃ (L : ℕ) (hL : 0 < L) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1),
      let W := carrySeparatedPair k L hL a ha ha'
      shiftTV W 1 = θ ∧ carryJitterOverhead k (by omega) 1 W = carryJitterPsi k θ := by
  let L := ⌊1 / θ⌋₊
  have hL : 0 < L := (Nat.one_le_floor_iff _).mpr
    ((le_div_iff₀ hθ).mpr (by simpa only [one_mul] using hθ₁))
  have hL₀ : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hL₁ : 0 < (L : ℝ) + 1 := by positivity
  have hupper : θ ≤ 1 / (L : ℝ) := by
    apply (le_div_iff₀ hL₀).mpr
    rw [mul_comm]
    exact (le_div_iff₀ hθ).mp (Nat.floor_le (one_div_pos.mpr hθ).le)
  have hlower : 1 / ((L : ℝ) + 1) < θ := by
    apply (div_lt_iff₀ hL₁).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hθ).mp (Nat.lt_floor_add_one (1 / θ))
  rcases eq_or_lt_of_le hupper with heq | hlt
  · let W := carrySeparatedPair k L hL 1 zero_le_one le_rfl
    have hW : W = uniformCarryInterval L hL := by
      apply GroupPMF.ext
      intro y
      simp [W, carrySeparatedPair, carryPMFMix]
    refine ⟨L, hL, 1, zero_le_one, le_rfl, ?_⟩
    change shiftTV W 1 = θ ∧ carryJitterOverhead k (by omega) 1 W = carryJitterPsi k θ
    rw [hW]
    refine ⟨(shiftTV_uniformCarryInterval hL).trans heq.symm, ?_⟩
    rw [carryJitterOverhead_uniformCarryInterval_eq_psi (by omega) hL,
      shiftTV_uniformCarryInterval hL, ← heq]
  let a := (L : ℝ) * (((L : ℝ) + 1) * θ - 1)
  have ha : 0 < a := by
    refine mul_pos hL₀ (sub_pos.mpr ?_)
    rw [mul_comm]
    exact (div_lt_iff₀ hL₁).mp hlower
  have ha' : a < 1 := by
    have h := (lt_div_iff₀ hL₀).mp hlt
    have hscaled := mul_lt_mul_of_pos_left h hL₁
    dsimp only [a]
    nlinarith only [hscaled]
  let P := uniformCarryInterval L hL
  let Q := uniformCarryInterval (L + 1) (by omega)
  let s := (L : ℤ) + k + 1
  let W := carryPMFMix a ha.le ha'.le P (shiftPMF Q s)
  have ⟨htv, hov⟩ := carryUnit_uniform_pair hk hL ha ha'
  have hP : carryJitterOverhead k (by omega) 1 P = carryWindowProfile k L / (L : ℝ) := by
    apply (eq_div_iff hL₀.ne').mpr
    rw [mul_comm]
    exact (carryWindowProfile_eq_uniform_carryJitterOverhead (by omega) hL).symm
  have hQ : carryJitterOverhead k (by omega) 1 Q =
      carryWindowProfile k (L + 1) / ((L + 1 : ℕ) : ℝ) := by
    apply (eq_div_iff (by positivity : ((L + 1 : ℕ) : ℝ) ≠ 0)).mpr
    rw [mul_comm]
    exact (carryWindowProfile_eq_uniform_carryJitterOverhead (by omega) (by omega : 0 < L + 1)).symm
  refine ⟨L, hL, a, ha.le, ha'.le, ?_⟩
  change shiftTV W 1 = θ ∧ carryJitterOverhead k (by omega) 1 W = carryJitterPsi k θ
  constructor
  · change shiftTV W 1 = a / (L : ℝ) + (1 - a) / ((L + 1 : ℕ) : ℝ) at htv
    rw [htv]
    dsimp only [a]
    push_cast
    field_simp [hL₀.ne', hL₁.ne']
    ring
  · change carryJitterOverhead k (by omega) 1 W =
      a * carryJitterOverhead k (by omega) 1 P + (1 - a) * carryJitterOverhead k (by omega) 1 Q at hov
    rw [hov, hP, hQ]
    unfold carryJitterPsi
    rw [carryLengthPerspective_on_reciprocal_segment _ hL hlower.le hlt.le]
    dsimp only [a]
    push_cast
    field_simp [hL₀.ne', hL₁.ne']
    ring

run_cmd do
  for result in #[``carryJitterPsi_attained_unitStep] do
    let extra := (← Lean.collectAxioms result).filter
      (fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax)
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
