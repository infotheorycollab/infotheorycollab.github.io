import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageGaussian
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageShellTransfer
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageRound
/-! Transfer the sparse-product KL limit to the physical permutation shell. -/
open InfoTheory InfoTheory.Bridge Finset Real Filter
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder
noncomputable section

variable {μ : ℝ}
universe u
variable {Z : Type u} [Fintype Z]

set_option maxHeartbeats 800000 in
theorem averageShell_kl (hBE : PetrovBerryEsseenFiniteIID.{u})
    (W : DMC Bool Z) (hp : ∀ z, 0 < W.trans false z)
    (w : ℕ → ℕ) {a C : ℝ} (ha : 0 < a) (hm : μ ∈ Set.Ioo (0:ℝ) 1)
    (hw : ∀ n, w n ≤ n)
    (hc : ∀ᶠ n : ℕ in atTop, (w n : ℝ) ≤ C * √n)
    (hr : Tendsto (fun n => (w n : ℝ) *
      √(chiSqDivergence (dmcRow W true) (dmcRow W false) / n)) atTop (𝓝 a))
    (ν : ℕ → ℝ) (hv : ∀ n, ν n ∈ Set.Icc (0:ℝ) 1) (hlt : Tendsto ν atTop (𝓝 μ)) :
    Tendsto (fun n => klNats (paddedLaw (iidDist (dmcRow W false) n)
      (binaryShell (dmcRow W false) (dmcRow W true) (hw n)) (hv n))
      (iidDist (dmcRow W false) n))
      atTop (𝓝 (phiMu μ a)) := by
  let P := dmcRow W false
  let Q := dmcRow W true
  let χ := chiSqDivergence Q P
  let B := 2 * √(exp (χ*C^2))
  let K := √(4*χ^2*exp (4*χ*C^2))
  let E (n : ℕ) := K * (C / √n)
  have ht : Tendsto E atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => C / √n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [E] using h.const_mul K
  have hdelta : Tendsto (fun n => ν n-μ) atTop (𝓝 0) := by simpa using hlt.sub_const μ
  have hs := (averageProduct_cdf hBE P Q hp w ha hr 0).1
  apply (averageProduct_kl hBE P Q hp w ha hm hw hc hr).congr_dist
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (paddedModulus_limit B ht hdelta)
  filter_upwards [hs, hc, eventually_gt_atTop 0] with n hn hC hn'
  have hnR : (0:ℝ) < n := Nat.cast_pos.mpr hn'
  obtain ⟨hd, hb, _⟩ := binary_shell_l2 P Q hp hn' (hw n) hC hn
  have h := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at h
  have hq : (w n : ℝ) / n ≤ C / √n := by
    refine (div_le_div_of_nonneg_right hC hnR.le).trans_eq ?_
    rw [div_eq_div_iff hnR.ne' (Real.sqrt_pos.mpr hnR).ne', mul_assoc, Real.mul_self_sqrt hnR.le]
  have hE := ((le_abs_self _).trans h).trans (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _))
  rw [Real.dist_eq, abs_sub_comm]
  simp only [averageProduct, dite_eq_left hn]
  have hN (x : Fin n → Z) : 0 < (iidDist P n).pmf x :=
    Finset.prod_pos (s := univ) fun i _ => hp (x i)
  exact paddedLaw_dist _ _ _ hN (hv n) (μ := μ) ⟨hm.1.le, hm.2.le⟩ hb hE

theorem averageRoundedShell_kl (hBE : PetrovBerryEsseenFiniteIID.{u})
    (W : DMC Bool Z) (hp : ∀ z, 0 < W.trans false z)
    {a χ : ℝ} (ha : 0 < a) (hm : μ ∈ Set.Ioo (0:ℝ) 1)
    (he : χ = chiSqDivergence (dmcRow W true) (dmcRow W false)) (hχ : 0 < χ)
    (ν : ℕ → ℝ) (hv : ∀ n, ν n ∈ Set.Icc (0:ℝ) 1) (hlt : Tendsto ν atTop (𝓝 μ)) :
    Tendsto (fun n => klNats (paddedLaw (iidDist (dmcRow W false) n)
      (binaryShell (dmcRow W false) (dmcRow W true)
        (show averageRoundedWeight a χ n ≤ n from min_le_left _ _)) (hv n))
      (iidDist (dmcRow W false) n)) atTop (𝓝 (phiMu μ a)) := by
  subst χ
  exact averageShell_kl hBE W hp (averageRoundedWeight a _) ha hm (fun _ => min_le_left _ _)
    ((averageRoundedWeight_spec ha hχ).mono fun _ h => h.2.1) (averageRoundedWeight_shift ha hχ)
    ν hv hlt

end
open Lean in
run_cmd do
  for decl in #[``averageShell_kl, ``averageRoundedShell_kl] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
