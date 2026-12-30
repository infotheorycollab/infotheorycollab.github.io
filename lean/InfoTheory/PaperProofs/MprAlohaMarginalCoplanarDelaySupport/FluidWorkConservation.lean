import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.FluidOccupation
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.MiracleAndMacOpt
import Lean.Util.CollectAxioms

/-! From uniform convergence of actual persistent-access grid paths to the
work-conservation hypothesis used in the fluid drainage argument. -/

noncomputable section

open Set Filter
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- Every nonnegative coordinate is bounded by the queue Lyapunov potential. -/
theorem mpr_lyapV_ge_coordinate {N : ℕ} [NeZero N] (P : MarginalProfile N)
    (q : Fin N → ℝ) (hq : ∀ i, 0 ≤ q i) (i : Fin N) : q i ≤ P.lyapV q := by
  calc
    q i = 1 * q i := (one_mul _).symm
    _ ≤ P.aMat i i * q i := mul_le_mul_of_nonneg_right (P.aMat_diag_ge_one i) (hq i)
    _ ≤ P.L i q := by
      unfold MarginalProfile.L
      exact Finset.single_le_sum (fun j _ => mul_nonneg (P.aMat_nonneg i j) (hq j))
        (Finset.mem_univ i)
    _ ≤ P.lyapV q := by
      unfold MarginalProfile.lyapV
      exact Finset.le_sup' (fun j : Fin N => P.L j q) (Finset.mem_univ i)

/-- Continuity of the finite maximum of the queue linear forms. -/
theorem mpr_continuous_lyapV {N : ℕ} [NeZero N] (P : MarginalProfile N) :
    Continuous P.lyapV := by
  unfold MarginalProfile.lyapV
  refine Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ => ?_
  unfold MarginalProfile.L
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

/-- Scaling a queue vector by a nonnegative scalar scales its potential exactly. -/
theorem mpr_lyapV_smul {N : ℕ} [NeZero N] (P : MarginalProfile N)
    (q : Fin N → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    P.lyapV (c • q) = c * P.lyapV q := by
  have hL (i : Fin N) : P.L i (c • q) = c * P.L i q := by
    unfold MarginalProfile.L
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  unfold MarginalProfile.lyapV
  apply le_antisymm
  · apply Finset.sup'_le
    intro i hi
    rw [hL]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j : Fin N => P.L j q) hi) hc
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => P.L i q)
    rw [hmax, ← hL]
    exact Finset.le_sup' (fun j : Fin N => P.L j (c • q)) hi

/-- The occupation of a set which omits a positive fluid queue has zero derivative. -/
theorem mpr_fluidOccupation_work_conserving {N : ℕ}
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrAtTop : Tendsto r atTop atTop)
    (Srun : ℕ → ℕ → Finset (Fin N)) (Q : ℕ → ℝ → ℝ) (q u : ℝ → ℝ)
    (j : Fin N) (S : Finset (Fin N)) (hj : j ∉ S)
    {T t : ℝ} (ht : t ∈ Set.Ioo 0 T) (hqt : 0 < q t)
    (hcont : ContinuousWithinAt q (Set.Icc 0 T) t)
    (hq : TendstoUniformlyOn Q q atTop (Set.Icc 0 T))
    (hwork : ∀ n (k : ℕ), 0 < Q n ((k : ℝ) / r n) → j ∈ Srun n k)
    (hu : ∀ v ∈ Set.Icc 0 T,
      Tendsto (fun n => mprGridOccupation (r n) (Srun n) S v) atTop (𝓝 (u v))) :
    HasDerivAt u 0 t := by
  let c := q t / 2
  have hc : 0 < c := by dsimp [c]; linarith only [hqt]
  have hct : c < q t := by dsimp [c]; linarith only [hqt]
  have hnear : ∀ᶠ v in 𝓝 t, v ∈ Set.Icc 0 T → c < q v :=
    eventually_nhdsWithin_iff.mp (hcont (Ioi_mem_nhds hct))
  obtain ⟨ε, hε, hεq⟩ := Metric.eventually_nhds_iff.mp hnear
  let δ := min (ε / 2) (min (t / 2) ((T - t) / 2))
  have hδ : 0 < δ := lt_min (by positivity)
    (lt_min (by linarith only [ht.1]) (by linarith only [ht.2]))
  have hδ₁ : δ ≤ ε / 2 := min_le_left _ _
  have hδ₂ : δ ≤ t / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₃ : δ ≤ (T - t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let a := t - δ
  let b := t + δ
  have ha : 0 ≤ a := by dsimp [a]; linarith only [hδ₂, ht.1]
  have hb : b ≤ T := by dsimp [b]; linarith only [hδ₃, ht.2]
  have hsub : Set.Icc a b ⊆ Set.Icc 0 T :=
    fun _ hv => ⟨ha.trans hv.1, hv.2.trans hb⟩
  have hpos : ∀ v ∈ Set.Icc a b, c ≤ q v := by
    intro v hv
    have hv' : dist v t < ε := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> dsimp [a, b] at hv <;> linarith only [hv.1, hv.2, hδ₁, hε]
    exact (hεq hv' (hsub hv)).le
  have ht' : t ∈ Set.Ioo a b := by constructor <;> dsimp [a, b] <;> linarith only [hδ]
  have hflat : u =ᶠ[𝓝 t] (fun _ => u t) := by
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with v hv
    rcases le_total v t with hvt | htv
    · exact mpr_fluidOccupation_constant_of_positive r hr hrAtTop Srun Q q u j S hj
        ha hv.1 hvt ht'.2 hc hpos (hq.mono hsub) hwork
        (fun x hx => hu x (hsub hx))
    · symm
      exact mpr_fluidOccupation_constant_of_positive r hr hrAtTop Srun Q q u j S hj
        ha ht'.1 htv hv.2 hc hpos (hq.mono hsub) hwork
        (fun x hx => hu x (hsub hx))
  exact hflat.hasDerivAt_iff.mpr (hasDerivAt_const t (u t))

/-- A limiting path obeying the balance, scaling, and occupation conditions for
actual persistent-access grid paths satisfies the normalization-to-drain conclusion. -/
theorem mpr_persistent_fluid_path_drains {N : ℕ} [NeZero N] (P : MarginalProfile N)
    (hA : P.CondA) (hB : P.CondB) (lam : Fin N → ℝ)
    (hδ : 0 < 1 - P.lyapV lam)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrAtTop : Tendsto r atTop atTop)
    (Srun : ℕ → ℕ → Finset (Fin N))
    (Q : ℕ → ℝ → Fin N → ℝ) (q : ℝ → Fin N → ℝ)
    (u : ℝ → Finset (Fin N) → ℝ)
    (hinit : P.lyapV (q 0) = 1)
    (hqnonneg : ∀ t ∈ Set.Icc 0 (2 / (1 - P.lyapV lam)), ∀ i, 0 ≤ q t i)
    (humono : ∀ S, MonotoneOn (fun t => u t S) (Set.Icc 0 (2 / (1 - P.lyapV lam))))
    (huzero : ∀ S, u 0 S = 0)
    (husum : ∀ t ∈ Set.Icc 0 (2 / (1 - P.lyapV lam)), ∑ S : Finset (Fin N), u t S = t)
    (hbalance : ∀ t ∈ Set.Icc 0 (2 / (1 - P.lyapV lam)), ∀ i,
      q t i = q 0 i + lam i * t - ∑ S : Finset (Fin N), P.vertex S i * u t S)
    (hqlip : ∃ K, LipschitzOnWith K q (Set.Icc 0 (2 / (1 - P.lyapV lam))))
    (hulip : ∀ S, ∃ K, LipschitzOnWith K (fun t => u t S) (Set.Icc 0 (2 / (1 - P.lyapV lam))))
    (hq : ∀ i, TendstoUniformlyOn (fun n t => Q n t i) (fun t => q t i) atTop
      (Set.Icc 0 (2 / (1 - P.lyapV lam))))
    (hwork : ∀ n (k : ℕ) j, 0 < Q n ((k : ℝ) / r n) j → j ∈ Srun n k)
    (hu : ∀ S t, t ∈ Set.Icc 0 (2 / (1 - P.lyapV lam)) →
      Tendsto (fun n => mprGridOccupation (r n) (Srun n) S t) atTop (𝓝 (u t S))) :
    P.lyapV (q (2 / (1 - P.lyapV lam))) = 0 := by
  let T := 2 / (1 - P.lyapV lam)
  have hqcont : ContinuousOn q (Set.Icc 0 T) := by
    obtain ⟨K, hK⟩ := hqlip
    exact hK.continuousOn
  let fl : FluidLimitTrajectory P lam T := {
    q := q
    u := u
    q_nonneg := hqnonneg
    u_mono := humono
    u_zero := huzero
    u_sum := husum
    fluid_eq := hbalance
    q_lipschitz := hqlip
    u_lipschitz := hulip
    work_conserving := fun t ht j hj S hjS =>
      mpr_fluidOccupation_work_conserving r hr hrAtTop Srun (fun n t => Q n t j)
        (fun t => q t j) (fun t => u t S) j S hjS ht hj
        (((continuous_apply j).comp_continuousOn hqcont).continuousWithinAt
          (Set.Ioo_subset_Icc_self ht))
        (hq j) (fun (n k : ℕ) => hwork n k j) (hu S)
  }
  exact fluid_lyap_drains P hA hB lam hδ fl hinit

open Lean Elab Command in
run_cmd do
  for declaration in #[``mpr_lyapV_ge_coordinate, ``mpr_continuous_lyapV, ``mpr_lyapV_smul,
      ``mpr_fluidOccupation_work_conserving, ``mpr_persistent_fluid_path_drains] do
    let extra := (← Lean.collectAxioms declaration).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
