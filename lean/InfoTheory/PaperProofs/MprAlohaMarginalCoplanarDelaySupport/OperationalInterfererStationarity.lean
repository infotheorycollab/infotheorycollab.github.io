import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalInterfererProjection
import Lean.Util.CollectAxioms

/-! Projection of actual empty-start stability and invariant laws. -/

open Filter Set
open scoped Topology ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

theorem mpr_pmf_map_tendsto {X Y A : Type*} {F : Filter A}
    (P : A → PMF X) (π : PMF X)
    (h : ∀ x, Tendsto (fun n => (P n x).toReal) F (𝓝 (π x).toReal))
    (f : X → Y) (y : Y) :
    Tendsto (fun n => ((P n).map f y).toReal) F (𝓝 ((π.map f) y).toReal) := by
  classical
  let g (x : X) : ℝ := if y = f x then 1 else 0
  have hg (x : X) : g x ∈ Icc (0 : ℝ) 1 := by
    dsimp only [g]
    split <;> norm_num
  have hform (ν : PMF X) : ((ν.map f) y).toReal = ∑' x, (ν x).toReal * g x := by
    have hh (x : X) : (if y = f x then ν x else 0) ≠ ∞ := by
      split <;> simp [ν.apply_ne_top]
    rw [PMF.map_apply, ENNReal.tsum_toReal_eq hh]
    apply tsum_congr
    intro x
    by_cases hx : y = f x <;> simp [g, hx]
  have hSummable (ν : PMF X) : Summable (fun x => (ν x).toReal * g x) :=
    (ENNReal.summable_toReal ν.tsum_coe_ne_top).of_nonneg_of_le
      (fun x => mul_nonneg ENNReal.toReal_nonneg (hg x).1)
      (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg (hg x).2)
  have hBound (n : A) : ‖((P n).map f y).toReal - ((π.map f) y).toReal‖ ≤
      ∑' x, |(P n x).toReal - (π x).toReal| := by
    rw [hform, hform, ← (hSummable (P n)).tsum_sub (hSummable π)]
    calc
      _ ≤ ∑' x, ‖(P n x).toReal * g x - (π x).toReal * g x‖ :=
        norm_tsum_le_tsum_norm ((hSummable (P n)).sub (hSummable π)).norm
      _ ≤ _ := by
        apply ((hSummable (P n)).sub (hSummable π)).norm.tsum_le_tsum _
          ((ENNReal.summable_toReal (P n).tsum_coe_ne_top).sub (ENNReal.summable_toReal π.tsum_coe_ne_top)).norm
        intro x
        rw [← sub_mul, norm_mul, Real.norm_of_nonneg (hg x).1, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hg x).2
  have hDiff : Tendsto (fun n => ((P n).map f y).toReal - ((π.map f) y).toReal) F (𝓝 0) :=
    squeeze_zero_norm' (Eventually.of_forall hBound)
      (SlottedAlohaThreeUserStability.aloha_pmf_total_variation_of_pointwise P π h)
  simpa only [sub_add_cancel, zero_add] using hDiff.add (tendsto_const_nhds (x := ((π.map f) y).toReal))

theorem mpr_queue_invariant_of_limit {N : ℕ} (C : MprChannel N) (arrivals : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ k, p k ∈ Icc (0 : ℝ) 1) (π : PMF (Fin N → ℕ))
    (hπ : ∀ q, Tendsto (fun n => (mprQueueIterate C arrivals p hp n q).toReal)
      atTop (𝓝 (π q).toReal)) : π.bind (mprQueueKernel C arrivals p hp) = π := by
  ext q
  let K := mprQueueKernel C arrivals p hp
  have hb := SlottedAlohaThreeUserStability.aloha_pmf_bind_tendsto_pointwise
    (mprQueueIterate C arrivals p hp) π (fun _ => K) K hπ (fun _ _ => tendsto_const_nhds) q
  have hc : Tendsto (fun n => ((mprQueueIterate C arrivals p hp n).bind K q).toReal)
      atTop (𝓝 (π q).toReal) := (hπ q).comp (tendsto_add_atTop_nat 1)
  exact (ENNReal.toReal_eq_toReal_iff' ((π.bind K).apply_ne_top q) (π.apply_ne_top q)).mp
    (tendsto_nhds_unique hb hc)

theorem mpr_queue_invariant_pair {N : ℕ} (C : MprChannel N) (arrivals : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ k, p k ∈ Icc (0 : ℝ) 1) (i j : Fin N)
    (K : (ℕ × ℕ) → PMF (ℕ × ℕ))
    (hK : ∀ Q, (mprQueueKernel C arrivals p hp Q).map (mprQueuePair i j) =
      K (mprQueuePair i j Q))
    (π : PMF (Fin N → ℕ)) (hπ : π.bind (mprQueueKernel C arrivals p hp) = π) :
    (π.map (mprQueuePair i j)).bind K = π.map (mprQueuePair i j) := by
  calc
    _ = (π.bind (mprQueueKernel C arrivals p hp)).map (mprQueuePair i j) := by
      rw [PMF.bind_map, PMF.map_bind]
      congr 1
      funext Q
      exact (hK Q).symm
    _ = _ := by rw [hπ]

theorem mpr_queue_stability_pair {N : ℕ} (C : MprChannel N) (arrivals : PMF (Fin N → ℕ))
    (p : Fin N → ℝ) (hp : ∀ k, p k ∈ Icc (0 : ℝ) 1) (i j : Fin N)
    (K : (ℕ × ℕ) → PMF (ℕ × ℕ)) (ν : ℕ → PMF (ℕ × ℕ))
    (hK : ∀ Q, (mprQueueKernel C arrivals p hp Q).map (mprQueuePair i j) =
      K (mprQueuePair i j Q))
    (h₀ : ν 0 = PMF.pure (0, 0)) (hs : ∀ n, ν (n + 1) = (ν n).bind K)
    (hStable : mprStableAt C arrivals p hp) :
    ∃ π : PMF (ℕ × ℕ), π.bind K = π ∧
      ∀ q, Tendsto (fun n => (ν n q).toReal) atTop (𝓝 (π q).toReal) := by
  obtain ⟨π, hπ⟩ := hStable
  let f := mprQueuePair i j
  have hlim (q : ℕ × ℕ) : Tendsto (fun n => (ν n q).toReal) atTop (𝓝 ((π.map f) q).toReal) := by
    have h := mpr_pmf_map_tendsto _ _ hπ f q
    simpa only [f, mpr_queue_iterate_pair C arrivals p hp i j K ν hK h₀ hs] using h
  refine ⟨π.map f, ?_, hlim⟩
  ext q
  have hb := SlottedAlohaThreeUserStability.aloha_pmf_bind_tendsto_pointwise
    ν (π.map f) (fun _ => K) K hlim (fun _ _ => tendsto_const_nhds) q
  have hc := (hlim q).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun n => (ν (n+1) q).toReal) atTop (𝓝 (((π.map f) q).toReal)) at hc
  simp_rw [hs] at hc
  exact (ENNReal.toReal_eq_toReal_iff' (((π.map f).bind K).apply_ne_top q)
    ((π.map f).apply_ne_top q)).mp (tendsto_nhds_unique hb hc)

open Lean Elab Command in
run_cmd do
  for n in [``mpr_pmf_map_tendsto, ``mpr_queue_invariant_of_limit, ``mpr_queue_invariant_pair, ``mpr_queue_stability_pair] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
