import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.FluidOccupationCompactness
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.FluidWorkConservation
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.FluidTailTransfer
import Lean.Util.CollectAxioms

/-! Deterministic extraction of a draining subsequence from persistent-access
queue paths with uniformly vanishing cumulative arrival/departure errors. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

private def mpr_serviceForm {N : ℕ} (P : MarginalProfile N) :
    (Finset (Fin N) → ℝ) →L[ℝ] (Fin N → ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u i => ∑ S : Finset (Fin N), P.vertex S i * u S
    map_add' := fun a b => by ext i; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun c a => by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      ring
  }

/-- Every sequence of actual grid paths whose accumulated error vanishes
uniformly has a subsequence with zero limiting terminal potential. -/
theorem mpr_fluid_paths_drain_subseq {N : ℕ} [NeZero N] (P : MarginalProfile N)
    (hA : P.CondA) (hB : P.CondB) (lam : Fin N → ℝ)
    (hδ : 0 < 1 - P.lyapV lam)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrAtTop : Tendsto r atTop atTop)
    (Srun : ℕ → ℕ → Finset (Fin N))
    (Q err : ℕ → ℝ → Fin N → ℝ)
    (hinit : ∀ n, P.lyapV (Q n 0) = 1)
    (hqnonneg : ∀ n t, t ∈ Set.Icc 0 (2 / (1 - P.lyapV lam)) → ∀ i, 0 ≤ Q n t i)
    (hbalance : ∀ n t, t ∈ Set.Icc 0 (2 / (1 - P.lyapV lam)) → ∀ i,
      Q n t i = Q n 0 i + lam i * t -
        (∑ S : Finset (Fin N), P.vertex S i * mprGridOccupation (r n) (Srun n) S t) + err n t i)
    (herr : TendstoUniformlyOn err (fun _ => 0) atTop (Set.Icc 0 (2 / (1 - P.lyapV lam))))
    (hwork : ∀ n (k : ℕ) j, 0 < Q n ((k : ℝ) / r n) j → j ∈ Srun n k)
    (terminal : ℕ → ℝ)
    (hterminal : ∀ n, terminal n ∈ Set.Icc 0 (2 / (1 - P.lyapV lam)))
    (hterminalLim : Tendsto terminal atTop (𝓝 (2 / (1 - P.lyapV lam)))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => P.lyapV (Q (φ n) (terminal (φ n)))) atTop (𝓝 0) := by
  classical
  let T := 2 / (1 - P.lyapV lam)
  let D := Set.Icc (0 : ℝ) T
  have hT : 0 < T := div_pos (by norm_num) hδ
  have h0 : (0 : ℝ) ∈ D := ⟨le_rfl, hT.le⟩
  have hTmem : T ∈ D := ⟨hT.le, le_rfl⟩
  obtain ⟨u₀, φ, hφ, hu₀⟩ := mpr_gridOccupation_subseq T r hr Srun
  have hK : IsCompact (Set.univ.pi (fun _ : Fin N => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hX (n : ℕ) : Q (φ n) 0 ∈ Set.univ.pi (fun _ : Fin N => Set.Icc (0 : ℝ) 1) := by
    intro i _
    exact ⟨hqnonneg (φ n) 0 h0 i,
      (mpr_lyapV_ge_coordinate P _ (hqnonneg (φ n) 0 h0) i).trans_eq (hinit _)⟩
  obtain ⟨x₀, _, ψ, hψ, hx⟩ := hK.tendsto_subseq hX
  let θ := φ ∘ ψ
  have hθ : StrictMono θ := hφ.comp hψ
  have hx' : Tendsto (fun n => Q (θ n) 0) atTop (𝓝 x₀) := hx
  let U (n : ℕ) (t : ℝ) (S : Finset (Fin N)) :=
    mprGridOccupation (r (θ n)) (Srun (θ n)) S t
  let u (t : ℝ) := if ht : t ∈ D then u₀ ⟨t, ht⟩ else 0
  have hu : TendstoUniformlyOn U u atTop D := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hh := hψ.tendsto_atTop.eventually (Metric.tendstoUniformly_iff.mp hu₀ ε hε)
    exact hh.mono fun n hn t ht => by simpa [u, U, θ, ht] using hn ⟨t, ht⟩
  have hUlit : LipschitzOnWith 1 u D := by
    apply lipschitzOnWith_iff_dist_le_mul.2
    intro s hs t ht
    have hlim := (hu.tendsto_at hs).dist (hu.tendsto_at ht)
    exact le_of_tendsto hlim (Eventually.of_forall fun n =>
      (lipschitzOnWith_iff_dist_le_mul.mp
        (mpr_gridOccupation_lipschitz (r (θ n)) (hr _) (Srun (θ n)) T)) s hs t ht)
  have huS (S : Finset (Fin N)) (t : ℝ) (ht : t ∈ D) :
      Tendsto (fun n => U n t S) atTop (𝓝 (u t S)) := (hu.tendsto_at ht).apply_nhds S
  have hUMono (S : Finset (Fin N)) : MonotoneOn (fun t => u t S) D := by
    intro s hs t ht hst
    exact le_of_tendsto_of_tendsto' (huS S s hs) (huS S t ht)
      fun n => mpr_gridOccupation_mono (r (θ n)) (hr _) (Srun (θ n)) S hs.1 hst
  have hu0 : u 0 = 0 := by
    ext S
    have hconst : Tendsto (fun n => U n 0 S) atTop (𝓝 0) := by
      simpa [U, mprGridOccupation] using (tendsto_const_nhds (x := (0 : ℝ)))
    exact tendsto_nhds_unique (huS S 0 h0) hconst
  have husum (t : ℝ) (ht : t ∈ D) : (∑ S : Finset (Fin N), u t S) = t := by
    have h := (continuous_finsetSum Finset.univ fun S _ =>
      (continuous_apply S : Continuous fun x : Finset (Fin N) → ℝ => x S)).continuousAt.tendsto.comp
      (hu.tendsto_at ht)
    have hconst : Tendsto (fun n : ℕ => ∑ S : Finset (Fin N), U n t S) atTop (𝓝 t) := by
      apply (tendsto_const_nhds (x := t)).congr'
      exact Eventually.of_forall fun n =>
        (mpr_gridOccupation_sum (r (θ n)) (hr (θ n)) (Srun (θ n)) t).symm
    exact tendsto_nhds_unique h hconst
  let L := mpr_serviceForm P
  let A := (ContinuousLinearMap.id ℝ ℝ).smulRight lam
  let q (t : ℝ) := x₀ + A t - L (u t)
  have hL : TendstoUniformlyOn (fun n t => L (U n t)) (fun t => L (u t)) atTop D :=
    L.lipschitz.uniformContinuous.comp_tendstoUniformlyOn hu
  have hAconst : TendstoUniformlyOn (fun (_ : ℕ) t => A t) A atTop D := by
    rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε hε => Eventually.of_forall fun _ t _ => by simpa using hε
  have hErr : TendstoUniformlyOn (fun n t => err (θ n) t) (fun _ => 0) atTop D := by
    rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε hε => hθ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp herr ε hε)
  have hQ : TendstoUniformlyOn (fun n t => Q (θ n) t) q atTop D := by
    have h := (((hx'.tendstoUniformlyOn_const D).add hAconst).sub hL).add hErr
    have hh := h.congr (Eventually.of_forall fun n t ht => by
      ext i
      simpa [U, L, A, mpr_serviceForm, Pi.smul_apply, smul_eq_mul, mul_comm] using
        (hbalance (θ n) t ht i).symm)
    apply hh.congr_right
    intro t _
    change x₀ + A t - L (u t) + 0 = q t
    rw [add_zero]
  have hf0 : q 0 = x₀ := by simp [q, hu0]
  have hNorm0 : P.lyapV (q 0) = 1 := by
    rw [hf0]
    have h := (mpr_continuous_lyapV P).continuousAt.tendsto.comp hx'
    exact tendsto_nhds_unique h (by simpa only [Function.comp_def, hinit] using
      (tendsto_const_nhds (x := (1 : ℝ))))
  have hqNN (t : ℝ) (ht : t ∈ D) (i : Fin N) : 0 ≤ q t i := by
    exact ge_of_tendsto ((hQ.tendsto_at ht).apply_nhds i)
      (Eventually.of_forall fun n => hqnonneg (θ n) t ht i)
  have hqBal (t : ℝ) (_ : t ∈ D) (i : Fin N) :
      q t i = q 0 i + lam i * t - ∑ S : Finset (Fin N), P.vertex S i * u t S := by
    rw [hf0]
    simp [q, L, A, mpr_serviceForm, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hqLip : ∃ K, LipschitzOnWith K q D :=
    ⟨_, (((LipschitzWith.const x₀).lipschitzOnWith).add A.lipschitz.lipschitzOnWith).sub
      (L.lipschitz.comp_lipschitzOnWith hUlit)⟩
  have huLip (S : Finset (Fin N)) : ∃ K, LipschitzOnWith K (fun t => u t S) D :=
    ⟨_, (LipschitzWith.eval S).comp_lipschitzOnWith hUlit⟩
  have hqCoord (i : Fin N) :
      TendstoUniformlyOn (fun n t => Q (θ n) t i) (fun t => q t i) atTop D :=
    (LipschitzWith.eval i).uniformContinuous.comp_tendstoUniformlyOn hQ
  have hDrain := mpr_persistent_fluid_path_drains P hA hB lam hδ
    (r ∘ θ) (fun n => hr (θ n)) (hrAtTop.comp hθ.tendsto_atTop)
    (Srun ∘ θ) (Q ∘ θ) q u hNorm0 hqNN hUMono
    (fun S => congrFun hu0 S) husum hqBal hqLip huLip hqCoord
    (fun n k j => hwork (θ n) k j) huS
  have hc : ContinuousOn q D := by
    exact (continuous_const.add A.continuous).continuousOn.sub
      (L.continuous.comp_continuousOn hUlit.continuousOn)
  have hτ : Tendsto (fun n => terminal (θ n)) atTop (𝓝[D] T) :=
    tendsto_nhdsWithin_iff.mpr ⟨hterminalLim.comp hθ.tendsto_atTop,
      Eventually.of_forall fun n => hterminal (θ n)⟩
  have hnear : Tendsto (fun n => q (terminal (θ n))) atTop (𝓝 (q T)) :=
    (hc T hTmem).tendsto.comp hτ
  have hQnear : Tendsto (fun n => Q (θ n) (terminal (θ n))) atTop (𝓝 (q T)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hQ (ε/2) (by positivity),
      Metric.tendsto_nhds.mp hnear (ε/2) (by positivity)] with n h₁ h₂
    have hh := h₁ _ (hterminal (θ n))
    rw [dist_comm] at hh
    exact (dist_triangle _ (q (terminal (θ n))) _).trans_lt (by linarith only [hh, h₂])
  exact ⟨θ, hθ, hDrain ▸ (mpr_continuous_lyapV P).continuousAt.tendsto.comp hQnear⟩

/-- The terminal fluid-scale potential vanishes in probability when the uniform
cumulative arrival and reception errors do so. -/
theorem mpr_fluid_terminal_tail {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] {N : ℕ} [NeZero N] (P : MarginalProfile N)
    (hA : P.CondA) (hB : P.CondB) (lam : Fin N → ℝ)
    (hδ : 0 < 1 - P.lyapV lam)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrAtTop : Tendsto r atTop atTop)
    (Srun : ∀ n, Ω n → ℕ → Finset (Fin N))
    (Q err : ∀ n, Ω n → ℝ → Fin N → ℝ) (error : ∀ n, Ω n → ℝ)
    (good : ∀ n, Ω n → Prop) (hGood : ∀ n, ∀ᵐ z ∂μ n, good n z)
    (hinit : ∀ n z, good n z → P.lyapV (Q n z 0) = 1)
    (hqnonneg : ∀ n z, good n z → ∀ t, t ∈ Set.Icc 0 (2 / (1 - P.lyapV lam)) → ∀ i, 0 ≤ Q n z t i)
    (hbalance : ∀ n z, good n z → ∀ t, t ∈ Set.Icc 0 (2 / (1 - P.lyapV lam)) → ∀ i,
      Q n z t i = Q n z 0 i + lam i * t -
        (∑ S : Finset (Fin N), P.vertex S i * mprGridOccupation (r n) (Srun n z) S t) + err n z t i)
    (hErrorNonneg : ∀ n z, 0 ≤ error n z)
    (hErrBound : ∀ n z t, t ∈ Set.Icc 0 (2 / (1 - P.lyapV lam)) → ‖err n z t‖ ≤ error n z)
    (hError : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (μ n).real {z | ε < error n z}) atTop (𝓝 0))
    (hwork : ∀ n z, good n z → ∀ (k : ℕ) j, 0 < Q n z ((k : ℝ) / r n) j → j ∈ Srun n z k)
    (terminal : ℕ → ℝ)
    (hterminal : ∀ n, terminal n ∈ Set.Icc 0 (2 / (1 - P.lyapV lam)))
    (hterminalLim : Tendsto terminal atTop (𝓝 (2 / (1 - P.lyapV lam)))) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      (μ n).real {z | ε < P.lyapV (Q n z (terminal n))}) atTop (𝓝 0) := by
  apply mpr_fluid_tail_of_ae_pathwise_subsequences μ error _ good hGood hErrorNonneg hError
  intro ns zs hns hgood hErr
  have herr : TendstoUniformlyOn (fun n t => err (ns n) (zs n) t) (fun _ => 0)
      atTop (Set.Icc 0 (2 / (1 - P.lyapV lam))) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hErr.eventually (Iio_mem_nhds hε)] with n hn t ht
    rw [dist_comm, dist_zero_right]
    exact (hErrBound (ns n) (zs n) t ht).trans_lt hn
  exact mpr_fluid_paths_drain_subseq P hA hB lam hδ (r ∘ ns) (fun n => hr (ns n))
    (hrAtTop.comp hns.tendsto_atTop) (fun n => Srun (ns n) (zs n))
    (fun n => Q (ns n) (zs n)) (fun n => err (ns n) (zs n))
    (fun n => hinit (ns n) (zs n) (hgood n)) (fun n => hqnonneg (ns n) (zs n) (hgood n))
    (fun n => hbalance (ns n) (zs n) (hgood n)) herr (fun n => hwork (ns n) (zs n) (hgood n))
    (terminal ∘ ns) (fun n => hterminal (ns n)) (hterminalLim.comp hns.tendsto_atTop)

open Lean Elab Command in
run_cmd do
  for declaration in #[``mpr_fluid_paths_drain_subseq, ``mpr_fluid_terminal_tail] do
    let extra := (← Lean.collectAxioms declaration).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
