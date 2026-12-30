import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ReedMullerLattice
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ReedMullerIndexed
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.RateLocalization
import Mathlib.Topology.Algebra.Order.Field

/-! The two possible lattice spacings when the degree is near half the dimension. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set ReedMullerGeneralDmc
open scoped Topology

theorem reedMuller_lattice_near_half {m r : ℕ} (hr : 0 < r) (hrm : r < m) (hm : m ≤ 3*r) :
    reedMullerLatticeStep m r = if m ≤ 2*r then 2 else 4 := by
  have h₁ : 1 < m ⌈/⌉ r := by
    apply lt_of_not_ge
    intro h
    have h' := (ceilDiv_le_iff_le_mul hr).1 h
    omega
  have h₃ : m ⌈/⌉ r ≤ 3 := (ceilDiv_le_iff_le_mul hr).2 (by omega)
  by_cases h₂ : m ≤ 2*r
  · have h : m ⌈/⌉ r ≤ 2 := (ceilDiv_le_iff_le_mul hr).2 (by omega)
    have he : m ⌈/⌉ r = 2 := by omega
    simp [reedMullerLatticeStep,hr.ne',h₂,he]
  · have h : 2 < m ⌈/⌉ r := by
      apply lt_of_not_ge
      intro hh
      have h' := (ceilDiv_le_iff_le_mul hr).1 hh
      omega
    have he : m ⌈/⌉ r = 3 := by omega
    simp [reedMullerLatticeStep,hr.ne',h₂,he]

theorem reedMuller_lattice_eventually_two_or_four {m r : ℕ → ℕ}
    (hN : Tendsto m atTop atTop)
    (hrate : Tendsto (fun i => (r i:ℝ)/m i) atTop (𝓝 (1/2))) :
    ∀ᶠ i in atTop, reedMullerLatticeStep (m i) (r i) = if m i ≤ 2*r i then 2 else 4 := by
  filter_upwards [hN.eventually_ge_atTop 1,
    hrate.eventually (eventually_gt_nhds (by norm_num : (1/3:ℝ)<1/2)),
    hrate.eventually (eventually_lt_nhds (by norm_num : (1/2:ℝ)<1))] with i hm hl hu
  have hm' : 0 < (m i:ℝ) := by exact_mod_cast hm
  have hl' := (lt_div_iff₀ hm').1 hl
  have hu' := (div_lt_iff₀ hm').1 hu
  have hr' : (0:ℝ) < r i := by linarith
  have hm3 : (m i:ℝ) ≤ 3*r i := by linarith
  exact reedMuller_lattice_near_half (by exact_mod_cast hr') (by exact_mod_cast (show (r i:ℝ)<m i by simpa using hu'))
    (by exact_mod_cast hm3)

/-- Positive interior limiting Reed–Muller rate forces the order to
be asymptotically half the dimension, including along subsequences. -/
theorem reedMuller_degree_ratio_tendsto {m r : ℕ → ℕ} {R : ℝ}
    (hN : Tendsto m atTop atTop) (hr : ∀ᶠ i in atTop, r i ≤ m i)
    (hR : R ∈ Ioo 0 1)
    (hrate : Tendsto (fun i => binomialRate (m i) (r i)) atTop (𝓝 R)) :
    Tendsto (fun i => (r i:ℝ)/m i) atTop (𝓝 (1/2)) := by
  let η := min R (1-R)/2
  have hη : 0 < η := half_pos (lt_min hR.1 (sub_pos.2 hR.2))
  have hηR : η < R := by dsimp [η]; linarith [min_le_left R (1-R),hR.1]
  have hRη : R < 1-η := by dsimp [η]; linarith [min_le_right R (1-R),hR.2]
  obtain ⟨K,_,hWindow⟩ := order_window_of_binomial_rate_bounds hη (hηR.trans hR.2)
  have hsqrt : Tendsto (fun i => Real.sqrt (m i:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hz : Tendsto (fun i => K/Real.sqrt (m i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hN.eventually_ge_atTop 1,hr,hrate.eventually (Ioo_mem_nhds hηR hRη),
    hz.eventually (eventually_lt_nhds hε)] with i hm hri hratei hzi
  have hi : 0 < (m i:ℝ) := by exact_mod_cast hm
  have hsi := Real.sqrt_pos.2 hi
  have hEq : (r i:ℝ)/m i-1/2 = ((r i:ℝ)-(m i:ℝ)/2)/m i := by
    field_simp [hi.ne'] <;> ring
  have hBound := div_le_div_of_nonneg_right
    (hWindow (m i) (r i) hm hri hratei.1.le hratei.2.le) hi.le
  have hCancel : K*Real.sqrt (m i:ℝ)/m i = K/Real.sqrt (m i:ℝ) := by
    apply (div_eq_div_iff hi.ne' hsi.ne').2
    rw [mul_assoc, Real.mul_self_sqrt hi.le]
  rw [Real.dist_eq,hEq,abs_div,abs_of_pos hi]
  exact (hBound.trans_eq hCancel).trans_lt hzi

/-- The actual constant-rate code eventually has lattice spacing two
or four, depending on which side of half its degree lies. -/
theorem reedMuller_lattice_of_rate_limit {m r : ℕ → ℕ} {R : ℝ}
    (hN : Tendsto m atTop atTop) (hr : ∀ᶠ i in atTop, r i ≤ m i)
    (hR : R ∈ Ioo 0 1)
    (hrate : Tendsto (fun i => binomialRate (m i) (r i)) atTop (𝓝 R)) :
    ∀ᶠ i in atTop, reedMullerLatticeStep (m i) (r i) = if m i ≤ 2*r i then 2 else 4 :=
  reedMuller_lattice_eventually_two_or_four hN (reedMuller_degree_ratio_tendsto hN hr hR hrate)

/-- An individual shell outside the Ax–McEliece lattice is empty. -/
theorem indexedReedMuller_weightCount_eq_zero_of_not_dvd (m r w : ℕ)
    (h : ¬ reedMullerLatticeStep m r ∣ w) : weightCount (indexedReedMuller m r) w = 0 := by
  classical
  rw [indexedReedMuller_weightCount, Nat.card_eq_fintype_card]
  haveI : IsEmpty {c : InfoTheory.Problems.ReedMullerCapacityGeneralDmc.reedMullerCode m r //
      rmWordWeight c.val = w} :=
    ⟨fun c => h (c.property ▸ reedMuller_weight_divisible c.val.property)⟩
  exact Fintype.card_eq_zero

open Lean in
run_cmd do
  for name in #[``reedMuller_lattice_near_half, ``reedMuller_lattice_eventually_two_or_four,
      ``reedMuller_degree_ratio_tendsto, ``reedMuller_lattice_of_rate_limit,
      ``indexedReedMuller_weightCount_eq_zero_of_not_dvd] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
