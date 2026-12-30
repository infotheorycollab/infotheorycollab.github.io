import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthBinaryKKT
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.CitedInputs
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.MomentCompressionConsequences

/-! # Binary capacity and the support cardinality of the Poisson optimizer -/

open Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

private lemma poisson_endpoint_gap_moment {lo A x : ℝ} (hu : 0 ≤ x + lo) :
    HasSum (fun n : ℕ => poissonPmf (x + lo) n *
      (-((n : ℝ) ^ 2) + (1 + 2 * lo + A) * (n : ℝ) - lo * (lo + A))) (x * (A - x)) := by
  let u := x + lo
  have h₀ := (poissonPmf_hasSum_one hu).mul_left (lo * (lo + A))
  have h₁ := (poissonPmf_hasSum_mean hu).mul_left (1 + 2 * lo + A)
  have h₂ := poissonPmf_hasSum_second hu
  have h := (h₁.sub h₂).sub h₀
  have he : (1 + 2 * lo + A) * u - (u ^ 2 + u) - lo * (lo + A) * 1 = x * (A - x) := by
    unfold u
    ring
  change HasSum _ ((1 + 2 * lo + A) * u - (u ^ 2 + u) - lo * (lo + A) * 1) at h
  rw [he] at h
  exact h.congr_fun (fun _ => by ring)

private lemma binary_output_forces_endpoints {lo A p : ℝ}
    (hlo : 0 < lo) (hA : 0 < A) (opt : ShamaiOptimizer lo A)
    (hQ : outputPmf lo opt.pts opt.w = twoPointQ lo A p) :
    ∀ i, opt.pts i = 0 ∨ opt.pts i = A := by
  let f := fun n : ℕ => -((n : ℝ) ^ 2) + (1 + 2 * lo + A) * (n : ℝ) - lo * (lo + A)
  let G := fun i : Fin opt.k => opt.w.pmf i * opt.pts i * (A - opt.pts i)
  have ho : HasSum (fun n => outputPmf lo opt.pts opt.w n * f n) (∑ i, G i) := by
    have h := hasSum_sum (s := Finset.univ) fun (i : Fin opt.k) _ =>
      (poisson_endpoint_gap_moment (A := A) (add_nonneg (opt.pts_mem i).1 hlo.le)).mul_left (opt.w.pmf i)
    convert h using 1
    · funext n
      unfold outputPmf
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by unfold f; ring
    · apply Finset.sum_congr rfl
      intro i _
      unfold G
      ring
  have hb₀ := (poisson_endpoint_gap_moment (x := 0) (A := A)
    (by simpa only [zero_add] using hlo.le)).mul_left (1 - p)
  have hb₁ := (poisson_endpoint_gap_moment (x := A) (A := A)
    (add_nonneg hA.le hlo.le)).mul_left p
  have hzero : HasSum (fun n => twoPointQ lo A p n * f n) 0 := by
    have h := hb₀.add hb₁
    simp only [zero_mul, sub_self, mul_zero, add_zero, zero_add] at h
    refine h.congr_fun fun n => ?_
    unfold twoPointQ f
    rw [add_comm A lo]
    ring
  rw [hQ] at ho
  have hsum : ∑ i, G i = 0 := ho.unique hzero
  intro i
  have hnn (j : Fin opt.k) : 0 ≤ G j :=
    mul_nonneg (mul_nonneg (opt.w.nonneg j) (opt.pts_mem j).1) (sub_nonneg.mpr (opt.pts_mem j).2)
  have hle := Finset.single_le_sum (f := G) (fun j _ => hnn j) (Finset.mem_univ i)
  rw [hsum] at hle
  have hz : G i = 0 := le_antisymm hle (hnn i)
  unfold G at hz
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl ((mul_eq_zero.mp h).resolve_left (opt.w_pos i).ne')
  · exact Or.inr (sub_eq_zero.mp h).symm

private lemma binary_capacity_forces_same_output {lo A p : ℝ}
    (hlo : 0 < lo) (hA : 0 < A) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hstat : poissonKL (lo + A) (twoPointQ lo A p) = poissonKL lo (twoPointQ lo A p))
    (hcap : dtpcCapNats lo A A = binaryMI lo A p)
    (opt : ShamaiOptimizer lo A) : outputPmf lo opt.pts opt.w = twoPointQ lo A p := by
  let Q := twoPointQ lo A p
  let C := poissonKL lo Q
  have hK := (peak_only_binary_optimal_iff_kkt hlo hA hp₀ hp₁ hstat).1 hcap
  have hchain := dtpcMINats_eq_avg_poissonKL_sub_twoPointQ hlo hA hp₀ hp₁ opt.pts
    (fun i => (opt.pts_mem i).1) opt.w
  have hC : dtpcCapNats lo A A = C := by
    rw [hcap, binaryMI_eq_avg_KL hlo hA hp₀ hp₁, hstat]
    unfold C Q
    ring
  have hsum : (∑ i, opt.w.pmf i * poissonKL (opt.pts i + lo) (Q)) ≤ C := calc
    _ ≤ ∑ i, opt.w.pmf i * C := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hK (opt.pts i) (opt.pts_mem i)) (opt.w.nonneg i)
    _ = C := by rw [← Finset.sum_mul, opt.w.sum_one, one_mul]
  have heq : countableRelativeEntropy (outputPmf lo opt.pts opt.w) Q = 0 := by
    have hnn := countableRelativeEntropy_twoPointQ_nonneg hlo hA hp₀ hp₁ opt.pts
      (fun i => (opt.pts_mem i).1) opt.w
    rw [opt.achieves, hC] at hchain
    change 0 ≤ countableRelativeEntropy (outputPmf lo opt.pts opt.w) Q at hnn
    change C = (∑ i, opt.w.pmf i * poissonKL (opt.pts i + lo) Q) -
      countableRelativeEntropy (outputPmf lo opt.pts opt.w) Q at hchain
    linarith only [hsum, hchain, hnn]
  funext n
  by_contra hne
  have hO (y : ℕ) : 0 < outputPmf lo opt.pts opt.w y :=
    opt.optQ_pos hlo.le hA y
  have hQ (y : ℕ) : 0 < Q y := by
    unfold Q
    rw [twoPointQ_eq_mul_exp_psi hlo hA hp₀ hp₁ y]
    exact mul_pos (poissonPmf_pos hlo y) (Real.exp_pos _)
  have hPos := relativeTerm_pos_of_ne (hO n) (hQ n) hne
  have hs := summable_relativeTerm_outputPmf_twoPointQ hlo hA hp₀ hp₁ opt.pts
    (fun i => (opt.pts_mem i).1) opt.w
  have hb := hs.le_tsum n (fun y _ => relativeTerm_nonneg (hO y).le (hQ y))
  change relativeTerm (outputPmf lo opt.pts opt.w n) (Q n) ≤
    countableRelativeEntropy (outputPmf lo opt.pts opt.w) Q at hb
  exact hPos.not_ge (hb.trans_eq heq)

set_option maxHeartbeats 800000 in
/-- Every finite peak-only optimizer has exactly two positive atoms if and only
if the stationary binary signaling law achieves capacity. At the transition the
output moment argument still forces both atoms to lie at the endpoints. -/
theorem shamaiOptimizer_binary_iff_capacity_eq {lo A p : ℝ}
    (hlo : 0 < lo) (hA : 0 < A) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hstat : poissonKL (lo + A) (twoPointQ lo A p) = poissonKL lo (twoPointQ lo A p))
    (opt : ShamaiOptimizer lo A) :
    opt.k = 2 ↔ dtpcCapNats lo A A = binaryMI lo A p := by
  obtain ⟨⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩⟩ := opt.endpoints
  have hne : i₀ ≠ i₁ := by
    intro he
    rw [he, hi₁] at hi₀
    exact hA.ne' hi₀
  let S : Finset (Fin opt.k) := {i₀, i₁}
  have hSc : S.card = 2 := Finset.card_pair hne
  have htwo : 2 ≤ opt.k := by
    have h := Finset.card_le_card (Finset.subset_univ S)
    simpa only [hSc, Finset.card_univ, Fintype.card_fin] using h
  constructor
  · intro hcount
    have hS : S = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ S)
        (by simpa only [Finset.card_univ, Fintype.card_fin, hSc] using hcount.le)
    have hpts (i : Fin opt.k) : opt.pts i = 0 ∨ opt.pts i = A := by
      have h : i ∈ S := hS ▸ Finset.mem_univ i
      rcases (show i = i₀ ∨ i = i₁ from by simpa only [S, Finset.mem_insert, Finset.mem_singleton] using h) with e | e
      · left; rwa [e]
      · right; rwa [e]
    let Q := twoPointQ lo A p
    let C := poissonKL lo Q
    have hC : binaryMI lo A p = C := by
      rw [binaryMI_eq_avg_KL hlo hA hp₀ hp₁, hstat]
      unfold C Q
      ring
    have hsum : ∑ i, opt.w.pmf i * poissonKL (opt.pts i + lo) Q = C := by
      have he (i : Fin opt.k) : poissonKL (opt.pts i + lo) Q = C := by
        rcases hpts i with h | h
        · simp only [h, zero_add, C]
        · rw [h, add_comm A lo]
          exact hstat
      simp_rw [he]
      rw [← Finset.sum_mul, opt.w.sum_one, one_mul]
    have hchain := dtpcMINats_eq_avg_poissonKL_sub_twoPointQ hlo hA hp₀ hp₁ opt.pts
      (fun i => (opt.pts_mem i).1) opt.w
    rw [opt.achieves] at hchain
    change dtpcCapNats lo A A = (∑ i, opt.w.pmf i * poissonKL (opt.pts i + lo) Q) -
      countableRelativeEntropy (outputPmf lo opt.pts opt.w) Q at hchain
    rw [hsum] at hchain
    have hnonneg := countableRelativeEntropy_twoPointQ_nonneg hlo hA hp₀ hp₁ opt.pts
      (fun i => (opt.pts_mem i).1) opt.w
    have hle : dtpcCapNats lo A A ≤ binaryMI lo A p := by
      rw [hC, hchain]
      exact sub_le_self _ hnonneg
    refine le_antisymm hle ?_
    unfold binaryMI
    rw [dite_eq_left ⟨hp₀.le, hp₁.le⟩]
    refine dtpcMINats_le_dtpcCapNats hlo.le (binaryPts A) (binaryProbDist hp₀.le hp₁.le)
      (fun i => ?_) ?_
    · fin_cases i <;> simp [binaryPts, hA.le]
    · simp only [Fin.sum_univ_two, binaryProbDist, binaryPts, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, zero_add]
      exact mul_le_of_le_one_left hA.le hp₁.le
  · intro hcap
    have hQ := binary_capacity_forces_same_output hlo hA hp₀ hp₁ hstat hcap opt
    have hpts := binary_output_forces_endpoints hlo hA opt hQ
    have hS : (Finset.univ : Finset (Fin opt.k)) ⊆ S := by
      intro i _
      rcases hpts i with h | h
      · have hi := opt.pts_inj (h.trans hi₀.symm)
        simp [S, hi]
      · have hi := opt.pts_inj (h.trans hi₁.symm)
        simp [S, hi]
    have h := Finset.card_le_card hS
    simp only [Finset.card_univ, Fintype.card_fin, hSc] at h
    exact le_antisymm h htwo

end InfoTheory.PaperProofs.PoissonChannelSupportBounds

run_cmd do
  let thm := ``InfoTheory.PaperProofs.PoissonChannelSupportBounds.shamaiOptimizer_binary_iff_capacity_eq
  let axioms ← Lean.collectAxioms thm
  let unexpected := axioms.filter (fun ax => ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound)
  unless unexpected.isEmpty do
    throwError "{thm} depends on non-standard axioms: {unexpected}"
