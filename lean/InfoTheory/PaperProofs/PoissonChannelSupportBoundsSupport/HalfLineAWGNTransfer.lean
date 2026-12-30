import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Algebra.Order.Field

/-! Weak-limit and diagonal transfers for the Gaussian half-line theorem. -/

open scoped Classical Topology
open Filter MeasureTheory Set

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-- Each fixed-width test can be approximated at arbitrarily large dark current.
If every resulting Poisson sequence has the same limit, the Gaussian tests do too. -/
theorem tendsto_of_fixed_width_approximations {g : ℕ → ℕ → ℝ}
    {f : ℕ → ℝ} {L : ℝ}
    (hfixed : ∀ n, Tendsto (g n) atTop (𝓝 (f n)))
    (hdiagonal : ∀ k : ℕ → ℕ, Tendsto (fun n => g n (k n)) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hnear (n : ℕ) : ∃ k, dist (g n k) (f n) < ε / 2 := by
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp (hfixed n) (ε / 2) (by positivity)
    exact ⟨k, hk k le_rfl⟩
  choose k hk using hnear
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hdiagonal k) (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  calc
    dist (f n) L ≤ dist (f n) (g n (k n)) + dist (g n (k n)) L := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by simpa only [dist_comm] using hk n) (hN n hn)
    _ = ε := by ring

/-- An open set of positive limiting mass has positive mass eventually. -/
theorem eventually_pos_open_of_probability_tendsto {P : ℕ → ProbabilityMeasure ℝ}
    {Q : ProbabilityMeasure ℝ} (hconv : Tendsto P atTop (𝓝 Q))
    {U : Set ℝ} (hU : IsOpen U) (hpos : 0 < (Q : Measure ℝ) U) :
    ∀ᶠ n in atTop, 0 < (P n : Measure ℝ) U := by
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv hU
  have hbound :
      atTop.IsBoundedUnder (· ≥ ·) (fun n => (P n : Measure ℝ) U) :=
    ⟨0, Eventually.of_forall fun _ => bot_le⟩
  exact eventually_lt_of_lt_liminf (hpos.trans_le hlim) hbound

/-- Distinct limiting atoms in an open window require at least as many source
points in that window. Only finite collections of limiting atoms are needed. -/
theorem eventually_card_le_of_open_atom_survival {Q : Measure ℝ}
    {S : ℕ → Finset ℝ} {W : Set ℝ} (hW : IsOpen W)
    (hsurvive : ∀ U : Set ℝ, IsOpen U → 0 < Q U →
      ∀ᶠ n in atTop, ∃ x ∈ S n, x ∈ U)
    (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ W ∧ 0 < Q {x}) :
    ∀ᶠ n in atTop, s.card ≤ ((S n).filter fun x => x ∈ W).card := by
  classical
  obtain ⟨U, hU, hdisj⟩ := s.finite_toSet.t2_separation
  have hrect : ∀ᶠ n in atTop, ∀ x ∈ s, ∃ y ∈ S n, y ∈ U x ∩ W := by
    rw [Filter.eventually_all_finset]
    intro x hx
    have hsub : ({x} : Set ℝ) ⊆ U x ∩ W :=
      singleton_subset_iff.mpr ⟨(hU x).1, (hs x hx).1⟩
    exact hsurvive _ ((hU x).2.inter hW) ((hs x hx).2.trans_le (measure_mono hsub))
  filter_upwards [hrect] with n hn
  have hchosen (x : ↥s) : ∃ y ∈ S n, y ∈ U x ∩ W := hn x x.property
  choose f hfS hfU using hchosen
  let g : ↥s → ↥((S n).filter fun x => x ∈ W) :=
    fun x => ⟨f x, Finset.mem_filter.mpr ⟨hfS x, (hfU x).2⟩⟩
  have hginj : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    by_contra hne
    have hdisjxy := hdisj x.property y.property hne
    have hfx : f x = f y := congrArg Subtype.val hxy
    exact Set.disjoint_left.mp hdisjxy (hfU x).1 (hfx ▸ (hfU y).1)
  simpa using Fintype.card_le_of_injective g hginj

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
