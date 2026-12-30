import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Relaxation
import Mathlib.Topology.Order.LeftRightLim

namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance

open InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.Known.Certificates.MultipleDescriptionsGeneral
open InfoTheory.Problems.MultiterminalSourceCoding
open Filter Topology

/-- An operational code is an admissible competitor for the information-only
relaxation once the coding slack has been absorbed into its argument. -/
theorem code_competitor {R₁ R₂ D₀ D₁ D₂ : ℝ}
    (h : IsMDAchievable fair binHamming binHamming binHamming R₁ R₂ D₀ D₁ D₂)
    (hD : 0 ≤ D₀) {γ s : ℝ} (hg : 0 < γ)
    (hs : R₁ + γ + (R₂ + γ) - 1 + binaryEntropy (min (D₀ + γ) (1 / 2)) ≤ s) :
    phi s ≤ D₁ + γ + (D₂ + γ) := by
  obtain ⟨h₁, h₂, ha⟩ := h
  obtain ⟨N, hN⟩ := ha γ hg
  let n := N + 1
  have hn : 0 < n := Nat.succ_pos _
  obtain ⟨e₁,e₂,d₀,d₁,d₂,hd₀,hd₁,hd₂⟩ := hN n (Nat.le_succ _)
  let g := fun x => (x, d₁ (e₁ x), d₂ (e₂ x))
  let J := (iidDist fair n).map g
  have hm := message_budget fair fair_pmf hn (one_le_natMaxFloor _) (one_le_natMaxFloor _)
    e₁ e₂ d₀ d₁ d₂ (card_le h₁ hg le_rfl) (card_le h₂ hg le_rfl) (add_nonneg hD hg.le) hd₀
  have hf : blockCost J ∈ feasibleCosts n s := by
    refine ⟨J, ?_, ?_, rfl⟩
    · unfold J
      rw [← map_fst_eq_fst, map_comp_eq]
      exact map_id_eq _
    · unfold J
      rw [← map_snd_eq_snd, map_comp_eq]
      exact hm.trans (mul_le_mul_of_nonneg_left (hs.trans (le_max_left _ _)) (Nat.cast_nonneg _))
  refine (phi_le_phiN hn s).trans ((csInf_le ⟨0, fun _ he => feasible_nonneg he⟩ hf).trans ?_)
  unfold blockCost J
  rw [← sum_pmf_mul_comp (iidDist fair n) g (fun x =>
    blockDist binHamming x.1 x.2.1 + blockDist binHamming x.1 x.2.2)]
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add hd₁ hd₂

/-- Theorem 1(b), the operational converse at the right limit of Φ.
The proof takes the slack to zero at each fixed larger dependence budget. -/
theorem operational_converse {R₁ R₂ D₀ D₁ D₂ : ℝ}
    (h : IsMDAchievable fair binHamming binHamming binHamming R₁ R₂ D₀ D₁ D₂)
    (hD : 0 ≤ D₀) :
    Function.rightLim phi (max (R₁ + R₂ - 1 + binaryEntropy (min D₀ (1 / 2))) 0)
      ≤ D₁ + D₂ := by
  apply le_of_tendsto (phi_antitone.tendsto_rightLim _)
  filter_upwards [self_mem_nhdsWithin] with s hs
  change max (R₁ + R₂ - 1 + binaryEntropy (min D₀ (1 / 2))) 0 < s at hs
  let f := fun γ : ℝ => R₁ + γ + (R₂ + γ) - 1 +
    Real.binEntropy (min (D₀ + γ) (1 / 2)) / Real.log 2
  have hc : Continuous f := by
    unfold f
    exact (by fun_prop : Continuous (fun γ : ℝ => R₁ + γ + (R₂ + γ) - 1)).add
      ((Real.binEntropy_continuous.comp (by fun_prop : Continuous
        (fun γ : ℝ => min (D₀ + γ) (1 / 2)))).div_const _)
  have hf : f 0 < s := by
    have hh := (lt_of_le_of_lt (le_max_left _ _) hs)
    rw [Known.binaryEntropy_eq_binEntropy (le_min hD (by norm_num))
      ((min_le_right _ _).trans (by norm_num))] at hh
    simpa [f] using hh
  have hl : Tendsto (fun γ : ℝ => D₁ + γ + (D₂ + γ)) (𝓝[>] 0) (𝓝 (D₁ + D₂)) := by
    simpa using (show Continuous (fun γ : ℝ => D₁ + γ + (D₂ + γ)) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0) |>.tendsto
  apply ge_of_tendsto hl
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hc.continuousWithinAt
  filter_upwards [ht.eventually (gt_mem_nhds hf), self_mem_nhdsWithin] with γ hγ hg
  change 0 < γ at hg
  apply code_competitor h hD hg
  rw [Known.binaryEntropy_eq_binEntropy (le_min (add_nonneg hD hg.le) (by norm_num))
    ((min_le_right _ _).trans (by norm_num))]
  exact le_of_lt hγ

run_cmd do
  for result in [``code_competitor, ``operational_converse] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance
