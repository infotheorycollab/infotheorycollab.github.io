import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.SublinearLists
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-! Compactness converts pointwise partition bounds to uniform weight
and Hamming list bounds. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Filter Set
open scoped Topology
open CssStabilizerGvBarriers

noncomputable def tiltAffine (φ z x : ℝ) : ℝ := φ - x * binaryLog z

theorem eventually_uniform_tilt
    {ι : Type*} {l : Filter ι} {K S : Set ℝ} {F : ℝ → ℝ}
    (hK : IsCompact K) (hF : Continuous F)
    {Φ : ℝ → ℝ} {L : ι → ℝ → ℝ}
    (hPointwise : ∀ z ∈ S, ∀ ε > 0, ∀ᶠ m in l, L m z < Φ z + ε)
    (hApprox : ∀ x ∈ K, ∀ ε > 0, ∃ z ∈ S, tiltAffine (Φ z) z x < F x + ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in l, ∀ x ∈ K, ∃ z ∈ S, tiltAffine (L m z) z x ≤ F x + ε := by
  let U (z : S) := {x : ℝ | tiltAffine (Φ z) z x < F x + ε/2}
  have hU (z : S) : IsOpen (U z) :=
    isOpen_lt (continuous_const.sub (continuous_id.mul continuous_const)) (hF.add continuous_const)
  have hcover : K ⊆ ⋃ z, U z := by
    intro x hx
    obtain ⟨z,hz,ht⟩ := hApprox x hx (ε/2) (half_pos hε)
    exact mem_iUnion.2 ⟨⟨z,hz⟩, ht⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU hcover
  have hb : ∀ᶠ m in l, ∀ z ∈ t, L m z < Φ z + ε/2 :=
    (eventually_all_finset t).2 (fun z _ => hPointwise z z.property (ε/2) (half_pos hε))
  filter_upwards [hb] with m hm
  intro x hx
  obtain ⟨z,hzx⟩ := mem_iUnion.1 (ht hx)
  obtain ⟨hzt,hz⟩ := mem_iUnion.1 hzx
  refine ⟨z,z.property,?_⟩
  have he := hm z hzt
  change tiltAffine (Φ z) z x < F x + ε/2 at hz
  unfold tiltAffine at hz ⊢
  linarith

theorem count_le_of_tilt {n j A : ℕ} (hn : 0 < n)
    (C : BitSubspace n) {z x a : ℝ} (hz : 0 < z)
    (hpart : (A:ℝ) * z^j ≤ binWeightEnum C z)
    (hweight : x * binaryLog z ≤ (j:ℝ) / n * binaryLog z)
    (hupper : tiltAffine (normalizedLogPartition C z) z x ≤ a) :
    (A : ℝ) ≤ (2:ℝ)^((n : ℝ) * a) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hZ : 0 < binWeightEnum C z := zero_lt_one.trans_le (binWeightEnum_ge_one C hz.le)
  have hnorm : (n : ℝ) * normalizedLogPartition C z = binaryLog (binWeightEnum C z) := by
    unfold normalizedLogPartition binaryLog
    field_simp [hn'.ne']
  have hcount : (A : ℝ) ≤ (2:ℝ)^((n : ℝ) * normalizedLogPartition C z - j * binaryLog z) := by
    refine ((le_div_iff₀ (pow_pos hz j)).2 hpart).trans_eq ?_
    rw [Real.rpow_sub (by norm_num), hnorm, two_rpow_binaryLog hZ,
      show (j:ℝ) * binaryLog z = binaryLog z * j by ring,
      Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), two_rpow_binaryLog hz, Real.rpow_natCast]
  refine hcount.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  unfold tiltAffine at hupper
  have hw := mul_le_mul_of_nonneg_left hweight hn'.le
  have he : (n:ℝ) * ((j:ℝ) / n * binaryLog z) = j * binaryLog z := by
    field_simp [hn'.ne']
  rw [he] at hw
  nlinarith [mul_le_mul_of_nonneg_left hupper hn'.le]

theorem uniform_weight_upper_bound
    {N : ℕ → ℕ} {C : ∀ m, BitSubspace (N m)} (hN : Tendsto N atTop atTop)
    {S : Set ℝ} (hS : S ⊆ Ioi 0) {F Φ : ℝ → ℝ} (hF : Continuous F)
    (hPointwise : ∀ z ∈ S, ∀ ε > 0, ∀ᶠ m in atTop,
      normalizedLogPartition (C m) z < Φ z + ε)
    (hApprox : ∀ x ∈ Icc (0:ℝ) 1, ∀ ε > 0,
      ∃ z ∈ S, tiltAffine (Φ z) z x < F x + ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ j ≤ N m,
      (weightCount (C m) j : ℝ) ≤ (2:ℝ)^((N m : ℝ) * (F ((j:ℝ) / N m) + ε)) := by
  filter_upwards [hN.eventually_ge_atTop 1,
    eventually_uniform_tilt isCompact_Icc hF hPointwise hApprox hε] with m hm hb
  intro j hj
  have hm' : 0 < (N m:ℝ) := by exact_mod_cast hm
  have hx : (j:ℝ) / N m ∈ Icc 0 1 :=
    ⟨by positivity, (div_le_one hm').2 (by exact_mod_cast hj)⟩
  obtain ⟨z,hz,he⟩ := hb _ hx
  exact count_le_of_tilt hm (C m) (hS hz) (weightCount_partition_bound (C m) j (hS hz))
    le_rfl he

theorem uniform_list_upper_bound
    {N : ℕ → ℕ} {C : ∀ m, BitSubspace (N m)} (hN : Tendsto N atTop atTop)
    {S : Set ℝ} (hS : S ⊆ Ioc 0 1) {F Φ : ℝ → ℝ} (hF : Continuous F)
    (hPointwise : ∀ z ∈ S, ∀ ε > 0, ∀ᶠ m in atTop,
      normalizedLogPartition (C m) z < Φ z + ε)
    (hApprox : ∀ x ∈ Icc (0:ℝ) (1/2), ∀ ε > 0,
      ∃ z ∈ S, tiltAffine (Φ z) z x < F x + ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ x ∈ Icc (0:ℝ) (1/2),
      (maximalListCount (C m) ⌊x * N m⌋₊ : ℝ) ≤ (2:ℝ)^((N m : ℝ) * (F x + ε)) := by
  filter_upwards [hN.eventually_ge_atTop 1,
    eventually_uniform_tilt isCompact_Icc hF hPointwise hApprox hε] with m hm hb
  intro x hx
  let j := ⌊x * N m⌋₊
  have hm' : 0 < (N m : ℝ) := by exact_mod_cast hm
  obtain ⟨z,hz,he⟩ := hb x hx
  have hz' := hS hz
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty
    (fun y => listCount (C m) y j)
  change maximalListCount (C m) j = listCount (C m) y j at hy
  rw [hy]
  have hj : (j : ℝ) / N m ≤ x := by
    apply (div_le_iff₀ hm').2
    exact Nat.floor_le (mul_nonneg hx.1 (Nat.cast_nonneg _))
  have hzlog : binaryLog z ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hz'.1.le hz'.2) (Real.log_nonneg (by norm_num))
  exact count_le_of_tilt hm (C m) hz'.1
    ((listCount_partition_bound (C m) y j hz'.1 hz'.2).trans
      (translatedPartition_le_zero (C m) y hz'.1 hz'.2))
    (mul_le_mul_of_nonpos_right hj hzlog) he

open Lean in
run_cmd do
  for name in #[``eventually_uniform_tilt, ``count_le_of_tilt,
      ``uniform_weight_upper_bound, ``uniform_list_upper_bound] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
