import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.UniversalBarrier
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The two asymptotic family-size consequences of the finite barrier in Theorem 7(3). -/

noncomputable section

open Filter InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- At certification probability one half, the finite barrier absorbs its own
constant prefactor when the target is sufficiently below the square-root scale. -/
theorem thm7_family_size_half_probability (hMarton : MartonTransportationInput)
    {n : ℕ} (hn : 2 ≤ n) {ι : Type*} [Fintype ι] (F : ι → SubmultTournamentBound n)
    {B : ℝ} (hB : 1 ≤ B) (hRatio : 8 * B ^ 2 ≤ (n : ℝ))
    (hcert : 1 / 2 ≤ randomTournamentProb n
      (fun ori => ∃ i : ι, (F i).val (InfoTheory.Problems.SpernerCapacityDirectedGraphs.tournamentOfBits n ori) ≤ B)) :
    Real.exp (((n : ℝ) / B ^ 2) ^ 2 / 32) ≤ (Fintype.card ι : ℝ) := by
  let x := (n : ℝ) / B ^ 2
  let y := (n : ℝ) / (4 * ((n : ℝ) - 1))
  have hBpos : 0 < B := by linarith
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 8 ≤ x := (le_div_iff₀ (sq_pos_of_pos hBpos)).mpr hRatio
  have hsmall : B < Real.sqrt (n : ℝ) := by
    apply (Real.lt_sqrt (by positivity)).mpr
    nlinarith [sq_pos_of_pos hBpos]
  have hy : 1 / 4 ≤ y := by
    change (1 / 4 : ℝ) ≤ (n : ℝ) / (4 * ((n : ℝ) - 1))
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  have hPow : x ^ 2 / 16 ≤ y * (x - 1) ^ 2 := by
    have hsq : (x / 2) ^ 2 ≤ (x - 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc
      x ^ 2 / 16 = (1 / 4) * (x / 2) ^ 2 := by ring
      _ ≤ y * (x - 1) ^ 2 := mul_le_mul hy hsq (by positivity) (by linarith)
  have hconst : 2 ≤ Real.exp (x ^ 2 / 32) := by
    have hX1 : 1 ≤ x ^ 2 / 32 := by nlinarith [sq_nonneg (x - 8)]
    exact (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr hX1)
  have hcert' : 1 - (1 / 2 : ℝ) ≤ randomTournamentProb n (fun ori => ∃ i : ι,
      (F i).val (InfoTheory.Problems.SpernerCapacityDirectedGraphs.tournamentOfBits n ori) ≤ B) := by
    norm_num
    exact hcert
  have hfinite := (thm7_part3_family_size_barrier hMarton hn F hB hsmall
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num) hcert').2
  calc
    Real.exp (x ^ 2 / 32) ≤ (1 / 2) * Real.exp (x ^ 2 / 16) := by
      rw [show x ^ 2 / 16 = x ^ 2 / 32 + x ^ 2 / 32 by ring, Real.exp_add]
      nlinarith only [hconst, Real.exp_pos (x ^ 2 / 32),
        mul_nonneg (sub_nonneg.mpr hconst) (Real.exp_pos (x ^ 2 / 32)).le]
    _ ≤ (1 / 2) * Real.exp (y * (x - 1) ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hPow) (by norm_num)
    _ ≤ (Fintype.card ι : ℝ) := by norm_num at hfinite ⊢; exact hfinite

/-- The family-size bound for a fixed logarithmic threshold. -/
theorem thm7_family_size_log_threshold (hMarton : MartonTransportationInput)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {ι : Type*} [Fintype ι] (F : ι → SubmultTournamentBound n),
        (1 / 2 ≤ randomTournamentProb n (fun ori => ∃ i : ι, (F i).val
          (InfoTheory.Problems.SpernerCapacityDirectedGraphs.tournamentOfBits n ori) ≤ c * Real.log (n : ℝ))) →
        Real.exp ((1 / (32 * c ^ 4)) * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 4) ≤ (Fintype.card ι : ℝ) := by
  have hpow : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) zero_lt_one).tendsto_div_nhds_zero
    have hreal : Tendsto (fun x : ℝ => Real.log x ^ (2 : ℕ) / x) atTop (nhds 0) := by
      simpa only [← Real.rpow_natCast, Nat.cast_ofNat, Real.rpow_one] using h
    exact hreal.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => 8 * c ^ 2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)))
      atTop (nhds 0) := by simpa using hpow.const_mul (8 * c ^ 2)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 / c)
  filter_upwards [hlim.eventually_lt_const (show (0 : ℝ) < 1 by norm_num), hlog,
    eventually_ge_atTop 2] with n hratio hlog' hn
  intro ι _ F hcert
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hB : 1 ≤ c * Real.log (n : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp hlog'
  have hRatio : 8 * (c * Real.log (n : ℝ)) ^ 2 ≤ n := by
    rw [← mul_div_assoc, div_lt_one₀ hn0] at hratio
    simpa only [mul_pow, mul_assoc] using hratio.le
  have hfin := thm7_family_size_half_probability hMarton hn F hB hRatio hcert
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hexp : ((n : ℝ) / (c * Real.log (n : ℝ)) ^ 2) ^ 2 / 32 =
      (1 / (32 * c ^ 4)) * (n : ℝ) ^ 2 / (Real.log (n : ℝ)) ^ 4 := by
    field_simp [hc.ne', hlogpos.ne']
  rwa [hexp] at hfin

/-- The family-size bound for a polynomial improvement on the square-root threshold. -/
private theorem thm7_family_size_power_threshold_nontrivial (hMarton : MartonTransportationInput)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {ι : Type*} [Fintype ι] (F : ι → SubmultTournamentBound n),
        (1 / 2 ≤ randomTournamentProb n (fun ori => ∃ i : ι, (F i).val
          (InfoTheory.Problems.SpernerCapacityDirectedGraphs.tournamentOfBits n ori) ≤ (n : ℝ) ^ (1 / 2 - δ))) →
        Real.exp ((n : ℝ) ^ (4 * δ) / 32) ≤ (Fintype.card ι : ℝ) := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 * δ)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < 2 * δ by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop 8, eventually_ge_atTop 2] with n hratio hn
  intro ι _ F hcert
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0 < (n : ℝ) := by linarith
  let B := (n : ℝ) ^ (1 / 2 - δ)
  have hB : 1 ≤ B := Real.one_le_rpow hnR (by linarith)
  have hRatioEq : (n : ℝ) / B ^ 2 = (n : ℝ) ^ (2 * δ) := by
    have hPow : B ^ 2 = (n : ℝ) ^ ((1 / 2 - δ) * 2) := by
      dsimp only [B]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
      norm_num
    rw [hPow]
    calc
      _ = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ ((1 / 2 - δ) * 2) := by
        rw [Real.rpow_one]
      _ = (n : ℝ) ^ (2 * δ) := by
        rw [← Real.rpow_sub hn0]
        congr 1
        ring
  have hRatio : 8 * B ^ 2 ≤ (n : ℝ) := by
    apply (le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hB))).mp
    rwa [hRatioEq]
  have hfinite := thm7_family_size_half_probability hMarton hn F hB hRatio hcert
  rw [hRatioEq, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le] at hfinite
  have he : 2 * δ * (↑(2 : ℕ) : ℝ) = 4 * δ := by norm_num; ring
  rwa [he] at hfinite

/-- The threshold in Alon's conjecture is `c log₂ n`. -/
theorem thm7_family_size_log2_threshold (hMarton : MartonTransportationInput)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {ι : Type*} [Fintype ι] (F : ι → SubmultTournamentBound n),
        (1 / 2 ≤ randomTournamentProb n (fun ori => ∃ i : ι,
          (F i).val (tournamentOfBits n ori) ≤ c * log2 (n : ℝ))) →
        Real.exp ((1 / (32 * (c / Real.log 2) ^ 4)) * (n : ℝ) ^ 2 /
          (Real.log (n : ℝ)) ^ 4) ≤ (Fintype.card ι : ℝ) := by
  have hc' := div_pos hc (Real.log_pos one_lt_two)
  filter_upwards [thm7_family_size_log_threshold hMarton hc'] with n hn
  intro ι _ F hcert
  have hrewrite : c * log2 (n : ℝ) = (c / Real.log 2) * Real.log (n : ℝ) := by unfold log2; ring
  rw [hrewrite] at hcert
  exact hn F hcert

/-- The polynomial improvement statement applies to every positive `δ`. For
`δ > 1/2`, no admissible bound ever certifies the subunit threshold. -/
theorem thm7_family_size_power_threshold (hMarton : MartonTransportationInput)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {ι : Type*} [Fintype ι] (F : ι → SubmultTournamentBound n),
        (1 / 2 ≤ randomTournamentProb n (fun ori => ∃ i : ι,
          (F i).val (tournamentOfBits n ori) ≤ (n : ℝ) ^ (1 / 2 - δ))) →
        Real.exp ((n : ℝ) ^ (4 * δ) / 32) ≤ (Fintype.card ι : ℝ) := by
  by_cases hδ' : δ ≤ 1 / 2
  · exact thm7_family_size_power_threshold_nontrivial hMarton hδ hδ'
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    intro ι _ F hcert
    have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hlt : (n : ℝ) ^ (1 / 2 - δ) < 1 := by
      calc
        _ < (n : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt hnR (sub_neg.mpr (lt_of_not_ge hδ'))
        _ = 1 := Real.rpow_zero _
    have hOne (i : ι) (ori : TournamentBits n) : 1 ≤ (F i).val (tournamentOfBits n ori) := by
      let f : Fin 1 → Fin n := fun _ => ⟨0, by omega⟩
      simpa only [Nat.cast_one] using (F i).clique_ge (tournamentOfBits n ori) f
        (fun u v _ => Subsingleton.elim u v) (fun u v huv => (huv (Subsingleton.elim u v)).elim)
    let P (ori : TournamentBits n) := ∃ i : ι,
      (F i).val (tournamentOfBits n ori) ≤ (n : ℝ) ^ (1 / 2 - δ)
    have hnone (ori : TournamentBits n) : ¬ P ori := by
      rintro ⟨i, hi⟩
      exact (not_le_of_gt hlt) ((hOne i ori).trans hi)
    change 1 / 2 ≤ randomTournamentProb n P at hcert
    unfold randomTournamentProb at hcert
    have hevent : (@Finset.filter (TournamentBits n) P (fun ori => Classical.propDecidable (P ori))
        Finset.univ).card = 0 := by
      apply Finset.card_eq_zero.mpr
      ext ori
      simp [Finset.mem_filter, hnone ori]
    rw [hevent, Nat.cast_zero, zero_div] at hcert
    norm_num at hcert

private def finiteDigraphClass {V : Type} [Fintype V] (D : DiGraph V) : DigraphClass :=
  ⟦⟨Fintype.card V, mapDiGraph (Fintype.equivFin V) D⟩⟧

private theorem finiteDigraphClass_mul {V W : Type} [Fintype V] [Fintype W]
    (D : DiGraph V) (E : DiGraph W) :
    finiteDigraphClass (coNormalProd D E) = finiteDigraphClass D * finiteDigraphClass E := by
  apply Quotient.sound
  refine ⟨_, isDiGraphIso_mapDiGraph (Fintype.equivFin (V × W)) finProdFinEquiv _ _
    (Equiv.prodCongr (Fintype.equivFin V) (Fintype.equivFin W)) ?_⟩
  intro u v
  simp [coNormalProd, mapDiGraph]

/-- Every spectral point is one of the functionals covered by the universal barrier. -/
def spectralPoint_tournamentBound (φ : SpectralPoint digraphStrassenSemiring) (n : ℕ) :
    SubmultTournamentBound n where
  val := fun D => φ.toFun (finiteDigraphClass D)
  nonneg := fun D => φ.nonneg (finiteDigraphClass D)
  clique_ge := fun D m f _ hArc => by
    have hmap (k : ℕ) : φ.toFun (k : DigraphClass) = (k : ℝ) := by
      induction k with
      | zero => simpa using φ.map_zero
      | succ j ih => rw [Nat.cast_succ, φ.map_add, ih, φ.map_one, Nat.cast_succ]
    rw [← hmap m]
    apply φ.mono
    rw [natCast_digraphClass]
    exact ⟨fun u => Fintype.equivFin _ (f u), fun u v h => by simpa [mapDiGraph] using hArc u v h⟩
  submult_tournaments := fun T₁ T₂ _ _ => by
    rw [finiteDigraphClass_mul, φ.map_mul]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
