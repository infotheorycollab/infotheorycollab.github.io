import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.FluidOccupation
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Lean.Util.CollectAxioms

/-! Compactness of the interpolated transmission-occupation paths. -/

noncomputable section

open Set Filter Finset
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- Occupancy is increasing for nonnegative times. -/
theorem mpr_gridOccupation_mono {N : ℕ} (r : ℝ) (hr : 0 < r)
    (Srun : ℕ → Finset (Fin N)) (S : Finset (Fin N)) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    mprGridOccupation r Srun S s ≤ mprGridOccupation r Srun S t := by
  let n := ⌊r * s⌋₊
  let m := ⌊r * t⌋₊
  let h (k : ℕ) : ℝ := if Srun k = S then 1 else 0
  have hnonneg (k : ℕ) : 0 ≤ h k := by
    by_cases hk : Srun k = S <;> simp [h, hk]
  have hle : n ≤ m := Nat.floor_mono (mul_le_mul_of_nonneg_left hst hr.le)
  change ((∑ k ∈ range n, h k) + (r * s - ↑n) * h n) / r ≤
    ((∑ k ∈ range m, h k) + (r * t - ↑m) * h m) / r
  apply div_le_div_of_nonneg_right _ hr.le
  rcases eq_or_lt_of_le hle with he | hlt
  · rw [he]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub_right
      (mul_le_mul_of_nonneg_left hst hr.le) _) (hnonneg m))
  · have hfrac : r * s - ↑n ≤ 1 := by
      dsimp [n]
      linarith only [Nat.lt_floor_add_one (r * s)]
    have hfrac' : 0 ≤ r * t - ↑m :=
      sub_nonneg.mpr (Nat.floor_le (mul_nonneg hr.le (hs.trans hst)))
    calc
      (∑ k ∈ range n, h k) + (r * s - ↑n) * h n ≤
          (∑ k ∈ range n, h k) + h n := by
        have hm : (r * s - ↑n) * h n ≤ h n := by
          simpa using mul_le_mul_of_nonneg_right hfrac (hnonneg n)
        exact add_le_add le_rfl hm
      _ = ∑ k ∈ range (n + 1), h k := (Finset.sum_range_succ h n).symm
      _ ≤ ∑ k ∈ range m, h k :=
        Finset.sum_le_sum_of_subset_of_nonneg (range_mono hlt) (fun _ _ _ => hnonneg _)
      _ ≤ (∑ k ∈ range m, h k) + (r * t - ↑m) * h m :=
        le_add_of_nonneg_right (mul_nonneg hfrac' (hnonneg m))

/-- The finite occupation vector accounts for the entire elapsed time. -/
theorem mpr_gridOccupation_sum {N : ℕ} (r : ℝ) (hr : 0 < r)
    (Srun : ℕ → Finset (Fin N)) (t : ℝ) :
    ∑ S : Finset (Fin N), mprGridOccupation r Srun S t = t := by
  let n := ⌊r * t⌋₊
  change (∑ S : Finset (Fin N),
    ((∑ k ∈ range n, if Srun k = S then (1 : ℝ) else 0) +
      (r * t - ↑n) * (if Srun n = S then 1 else 0)) / r) = t
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum]
  have h (k : ℕ) : (∑ S : Finset (Fin N), if Srun k = S then (1 : ℝ) else 0) = 1 := by
    simp
  simp only [h, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [show (n : ℝ) + (r * t - ↑n) = r * t by ring]
  field_simp [hr.ne']

/-- Coordinatewise monotonicity and conservation of total time make the
occupation vector 1-Lipschitz in the supremum norm. -/
theorem mpr_gridOccupation_lipschitz {N : ℕ} (r : ℝ) (hr : 0 < r)
    (Srun : ℕ → Finset (Fin N)) (T : ℝ) :
    LipschitzOnWith 1 (fun t S => mprGridOccupation r Srun S t) (Set.Icc 0 T) := by
  apply lipschitzOnWith_iff_dist_le_mul.2
  intro s hs t ht
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).2
  intro S
  have hstep (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      mprGridOccupation r Srun S b - mprGridOccupation r Srun S a ≤ b - a := by
    have hsum : (∑ R : Finset (Fin N),
        (mprGridOccupation r Srun R b - mprGridOccupation r Srun R a)) = b - a := by
      rw [Finset.sum_sub_distrib, mpr_gridOccupation_sum r hr Srun b,
        mpr_gridOccupation_sum r hr Srun a]
    rw [← hsum]
    exact Finset.single_le_sum
      (fun j _ => sub_nonneg.mpr (mpr_gridOccupation_mono r hr Srun j ha hab)) (mem_univ S)
  rcases le_total s t with hst | hts
  · rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos
      (sub_nonpos.mpr (mpr_gridOccupation_mono r hr Srun S hs.1 hst)),
      abs_of_nonpos (sub_nonpos.mpr hst)]
    linarith only [hstep s t hs.1 hst]
  · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg
      (sub_nonneg.mpr (mpr_gridOccupation_mono r hr Srun S ht.1 hts)),
      abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hstep t s ht.1 hts

/-- For any sequence of positive scales and transmitting-set paths, the
occupation paths on a bounded time interval admit a uniformly convergent subsequence. -/
theorem mpr_gridOccupation_subseq {N : ℕ} (T : ℝ)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (Srun : ℕ → ℕ → Finset (Fin N)) :
    ∃ (u : Set.Icc 0 T → Finset (Fin N) → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoUniformly (fun n (t : Set.Icc 0 T) S => mprGridOccupation (r (φ n)) (Srun (φ n)) S t)
        u atTop := by
  let D := Set.Icc (0 : ℝ) T
  letI : CompactSpace D := isCompact_iff_compactSpace.mp isCompact_Icc
  let P := Finset (Fin N) → ℝ
  let F (n : ℕ) : BoundedContinuousFunction D P := BoundedContinuousFunction.mkOfCompact {
    toFun := fun t S => mprGridOccupation (r n) (Srun n) S t.val
    continuous_toFun := (mpr_gridOccupation_lipschitz (r n) (hr n) (Srun n) T).continuousOn.domRestrict
  }
  have hLip (n : ℕ) : LipschitzWith 1 (F n : D → P) := by
    intro s t
    exact mpr_gridOccupation_lipschitz (r n) (hr n) (Srun n) T s.2 t.2
  let K : Set P := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) T)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hFK (n : ℕ) (t : D) : F n t ∈ K := by
    intro S _
    change mprGridOccupation (r n) (Srun n) S t ∈ Set.Icc (0 : ℝ) T
    have hnonneg (S' : Finset (Fin N)) : 0 ≤ mprGridOccupation (r n) (Srun n) S' t := by
      have hz : mprGridOccupation (r n) (Srun n) S' 0 = 0 := by simp [mprGridOccupation]
      simpa only [hz] using mpr_gridOccupation_mono (r n) (hr n) (Srun n) S'
        (s := 0) le_rfl t.2.1
    refine ⟨hnonneg S, ?_⟩
    calc
      mprGridOccupation (r n) (Srun n) S t ≤ ∑ R : Finset (Fin N),
          mprGridOccupation (r n) (Srun n) R t :=
        Finset.single_le_sum (fun R _ => hnonneg R) (mem_univ S)
      _ = (t : ℝ) := mpr_gridOccupation_sum (r n) (hr n) (Srun n) t
      _ ≤ T := t.2.2
  have hEq : UniformEquicontinuous ((↑) : Set.range F → D → P) := by
    refine LipschitzWith.uniformEquicontinuous _ 1 ?_
    rintro ⟨f, ⟨n, rfl⟩⟩
    exact hLip n
  have he : Equicontinuous ((↑) : Set.range F → D → P) :=
    hEq.equicontinuous
  have hcompact : IsCompact (closure (Set.range F)) :=
    BoundedContinuousFunction.arzela_ascoli K hK _ (fun _ t hf => by
      obtain ⟨n, rfl⟩ := hf
      exact hFK n t) he
  obtain ⟨u, _, φ, hφ, hlim⟩ := hcompact.tendsto_subseq
    (fun n => subset_closure (Set.mem_range_self n))
  exact ⟨u, φ, hφ, BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim⟩

open Lean Elab Command in
run_cmd do
  for declaration in #[``mpr_gridOccupation_mono, ``mpr_gridOccupation_sum,
      ``mpr_gridOccupation_lipschitz, ``mpr_gridOccupation_subseq] do
    let extra := (← Lean.collectAxioms declaration).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
