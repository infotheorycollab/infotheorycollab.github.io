import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ProfileCurve
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open InfoTheory Real MeasureTheory ProbabilityTheory Filter Topology
variable {Ω : ℕ → Type} [∀ n, Fintype (Ω n)] {J : Type} [Fintype J] [DecidableEq J]
variable {K : ∀ n, Ω n → ℕ} {T B D : ℝ}
noncomputable section

variable {b m : ℕ} {δ s : ℝ}

theorem l2_to_l1 (Q : ∀ n, ProbDist (Ω n)) (f : ∀ n, Ω n → ℝ)
    (h : Tendsto (fun n => ∑ i, (Q n).pmf i * (f n i)^2) atTop (𝓝 0))
    (hp : ∀ n i, 0 ≤ f n i) :
    Tendsto (fun n => ∑ i, (Q n).pmf i * f n i) atTop (𝓝 0) := by
  have hs := h.sqrt
  rw [sqrt_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun n => Finset.sum_nonneg fun i _ => mul_nonneg ((Q n).nonneg i) (hp n i)) ?_
  intro n
  let a := ∑ i, (Q n).pmf i * f n i
  have ht := Finset.sum_nonneg (s := Finset.univ) fun i _ =>
    mul_nonneg ((Q n).nonneg i) (sq_nonneg (f n i-a))
  simp only [sub_sq,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← mul_assoc ((Q n).pmf _) _ a,mul_left_comm ((Q n).pmf _) 2,
    ← Finset.sum_mul,← Finset.mul_sum,ProbDist.sum_one,one_mul] at ht
  apply le_sqrt_of_sq_le
  unfold a at ht
  linarith

theorem profile_statistic (p : Path) (hT : 0 < T) (hd : 0 < δ) (hs : 0 < s)
    (ht : (b:ℝ)*δ = T) (hB : ((m:ℝ)+1)*s = B)
    (Q : ∀ n, ProbDist (Ω n)) (Z : ∀ n i, Word (K n i)) (P : Profile.Space b m)
    (h : RankMoments p T B Q Z (profileCurve δ s P)) :
    Tendsto (fun n => ∑ i, (Q n).pmf i *
      ‖Profile.signal δ s P - meanStat (modeTest δ s) (timeMesh p T n) (lagMesh p n)
        (p.ρ n) (Z n i)‖) atTop (𝓝 0) := by
  have hi := tendsto_finsetSum (s := Finset.univ) fun u _ =>
    statistic_limit p hT Q Z u (mode_regular hd hs ht hB u)
      (curve_bound hd hs P) (curve_measurable _ _ _) h
  simp only [curve_integral hd hs P,Finset.sum_const_zero] at hi
  apply l2_to_l1 Q _ _ (fun _ _ => norm_nonneg _)
  apply hi.congr
  intro n
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_sub_rev,EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]
  rfl

end

run_cmd do
  for result in #[``l2_to_l1, ``profile_statistic] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
