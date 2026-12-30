import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.BinomialShift
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.LatticeNearHalf

/-! Reference orders and lattice weights for all dimensions. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set ReedMullerGeneralDmc
open scoped Topology

/-- Choosing the first binomial cutoff reaching the target rate realizes
every interior rate in all dimensions. The largest atom controls the
overshoot. -/
theorem exists_reference_reedMuller_orders {R : ℝ} (hR : R ∈ Ioo 0 1) :
    ∃ r : ℕ → ℕ, (∀ m, r m ≤ m) ∧
      Tendsto (fun m => binomialRate m (r m)) atTop (𝓝 R) := by
  classical
  have hExists (m : ℕ) : ∃ r : ℕ, R ≤ binomialRate m r :=
    ⟨m,by simpa only [binomialRate_full] using hR.2.le⟩
  let r (m : ℕ) := Nat.find (hExists m)
  have hr (m : ℕ) : r m ≤ m :=
    Nat.find_min' (hExists m) (by simpa only [binomialRate_full] using hR.2.le)
  have hLow (m : ℕ) : R ≤ binomialRate m (r m) := Nat.find_spec (hExists m)
  have hPow : Tendsto (fun m : ℕ => (2:ℝ)^m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hZero : Tendsto (fun m : ℕ => binomialRate m 0) atTop (𝓝 0) := by
    simpa only [binomialRate,zero_add,Finset.sum_range_one,Nat.choose_zero_right,Nat.cast_one]
      using (tendsto_const_nhds (x := (1:ℝ))).div_atTop hPow
  have hSqrt : Tendsto (fun m : ℕ => Real.sqrt ((m:ℝ)+1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hSmall : Tendsto (fun m : ℕ => 1/Real.sqrt ((m:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hSqrt
  have hUpper : ∀ᶠ m in atTop, binomialRate m (r m) ≤ R+1/Real.sqrt ((m:ℝ)+1) := by
    filter_upwards [hZero.eventually (eventually_lt_nhds hR.1)] with m hm
    have hne : r m ≠ 0 := fun h => (not_le_of_gt hm) (h ▸ hLow m)
    have hmod : r m-1+1 = r m := by omega
    have hPrev : binomialRate m (r m-1) < R :=
      lt_of_not_ge (Nat.find_min (hExists m) (by change r m-1 < r m; omega))
    have hDiff := (binomialRate_cutoff_drift m (r m-1) 1).2
    rw [hmod,Nat.cast_one] at hDiff
    linarith
  refine ⟨r,hr,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun m : ℕ => R+1/Real.sqrt ((m:ℝ)+1)) atTop (𝓝 R) by
      simpa only [add_zero] using (tendsto_const_nhds (x := R)).add hSmall)
    (Eventually.of_forall hLow) hUpper

/-- Reference weights near any positive relative radius can be rounded
down to multiples of four. At an interior rate these weights eventually
belong to the Reed–Muller divisibility lattice. -/
theorem exists_reference_reedMuller_shells {R x : ℝ} (hR : R ∈ Ioo 0 1) (hx : 0 < x) :
    ∃ r w : ℕ → ℕ, Tendsto (fun m => binomialRate m (r m)) atTop (𝓝 R) ∧
      Tendsto (fun m => (w m:ℝ)/(2:ℝ)^m) atTop (𝓝 x) ∧
      (∀ᶠ m in atTop, reedMullerLatticeStep m (r m) ∣ w m) := by
  obtain ⟨r,hr,hRate⟩ := exists_reference_reedMuller_orders hR
  let w (m : ℕ) := 4*⌊x*(2:ℝ)^m/4⌋₊
  have hPow : Tendsto (fun m : ℕ => (2:ℝ)^m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hSmall : Tendsto (fun m : ℕ => 4/(2:ℝ)^m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hPow
  have hLower : Tendsto (fun m : ℕ => x-4/(2:ℝ)^m) atTop (𝓝 x) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := x)).sub hSmall
  have hw : Tendsto (fun m => (w m:ℝ)/(2:ℝ)^m) atTop (𝓝 x) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower tendsto_const_nhds
    · exact Eventually.of_forall fun m => by
        rw [sub_div' (by positivity : (2:ℝ)^m ≠ 0)]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hh := Nat.lt_floor_add_one (x*(2:ℝ)^m/4)
        simp only [w,Nat.cast_mul,Nat.cast_ofNat]
        linarith
    · exact Eventually.of_forall fun m => by
        apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^m)).2
        have hh := Nat.floor_le (by positivity : 0 ≤ x*(2:ℝ)^m/4)
        simp only [w,Nat.cast_mul,Nat.cast_ofNat]
        linarith
  have hLat := reedMuller_lattice_of_rate_limit (m := id) tendsto_id
    (Eventually.of_forall hr) hR hRate
  refine ⟨r,w,hRate,hw,?_⟩
  filter_upwards [hLat] with m hm
  change reedMullerLatticeStep m (r m) = (if m ≤ 2*r m then 2 else 4) at hm
  rw [hm]
  split
  · exact (by decide : 2 ∣ 4).trans (dvd_mul_right 4 _)
  · exact dvd_mul_right 4 _

open Lean in
run_cmd do
  for name in #[``exists_reference_reedMuller_orders, ``exists_reference_reedMuller_shells] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
