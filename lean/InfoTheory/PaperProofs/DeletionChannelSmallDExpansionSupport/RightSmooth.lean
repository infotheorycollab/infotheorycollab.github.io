import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RealDivergence

/-! Right regularity for the actual excess rate. A common representative works for every order, and the interval may depend on the requested order. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
open Renewal

variable {n : ℕ}

open _root_.InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Embedding
open Filter Set
open scoped Topology

variable {T A : ℂ → ℂ} {t : ℝ → ℝ} {B : ℝ}

theorem excess_smooth (ht : t 0 = 0) (hb : HasDerivAt t B 0) (hp : 0 < B)
    (ha : AnalyticAt ℂ T 0) (hm : ∀ᶠ x : ℝ in 𝓝 0, T x = (t x:ℂ))
    (he : AnalyticAt ℂ A 0) (J : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ J (pathExcess T A) (Icc 0 r) ∧
      ∀ j ≤ J, ∀ x ∈ Icc 0 r, iteratedDerivWithin j (totalKL (ratio T)) (Icc 0 r) x =
        ∑' n, jet (normalizedKL (ratio T)) j n x := by
  have hz : T 0 = 0 := by simpa [ht] using hm.self_of_nhds
  have hf := factor_analytic hz ha
  have ho : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≥] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt :
      ContinuousWithinAt _ (Ici (0:ℝ)) 0).tendsto
  obtain ⟨s,hs,hu⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (ho.eventually (he.eventually_analyticAt.and hf.eventually_analyticAt))
  obtain ⟨u,K,L,ε,hp',hw⟩ := regularity ht hb hp ha hm (J+1)
  let r := min s u
  have hr : 0 < r := lt_min hs hp'
  have hv := uniqueDiffOn_Icc hr
  have hi : Icc 0 r ⊆ Icc 0 u := Icc_subset_Icc_right (min_le_right _ _)
  have hj : Icc 0 r ⊆ Icc 0 s := Icc_subset_Icc_right (min_le_left _ _)
  have h : KLBounds (ratio T) (Icc 0 r) (J+1) K L ε :=
    ⟨hw.const,hw.base,hw.radius,hw.ratio,fun n x hx => hw.diff n x (hi hx),
      fun n x hx => hw.upper n x (hi hx),fun n x hx => hw.lower n x (hi hx)⟩
  have hA : ContDiffOn ℝ J (fun d : ℝ => (A d).re) (Icc 0 r) := fun x hx =>
    ((hu (hj hx)).1.contDiffAt.real_of_complex).contDiffWithinAt
  have hF : ContDiffOn ℝ J (fun d : ℝ => (factor T d).re) (Icc 0 r) := fun x hx =>
    ((hu (hj hx)).2.contDiffAt.real_of_complex).contDiffWithinAt
  exact ⟨r,hr,contDiffOn_id.neg.add ((hA.sub (hF.mul (h.smooth (convex_Icc _ _) hv))).div_const _),
    fun j hj' => h.series (convex_Icc _ _) hv _ (by omega)⟩

theorem right_smooth (ht : t 0 = 0) (hb : HasDerivAt t B 0) (hp : 0 < B)
    (h : AnalyticAt ℝ t 0) :
    ∃ T A : ℂ → ℂ, AnalyticAt ℂ T 0 ∧ AnalyticAt ℂ A 0 ∧
      (∀ᶠ x : ℝ in 𝓝 0, T x = (t x:ℂ)) ∧
      (∀ᶠ d in 𝓝[≥] (0:ℝ), (∃ X, Source (t d) X) ∧
        ∀ X, Source (t d) X → ∃ I : ℝ,
          Tendsto (fun n => deletionChannelMI d n (X.dist n) / n) atTop (𝓝 I) ∧
            pathExcess T A d = I-(1-binaryEntropy d)) ∧
      ∀ J : ℕ, ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ J (pathExcess T A) (Icc 0 r) ∧
        ∀ j ≤ J, ∀ x ∈ Icc 0 r, iteratedDerivWithin j (totalKL (ratio T)) (Icc 0 r) x =
          ∑' n, jet (normalizedKL (ratio T)) j n x := by
  obtain ⟨T,ha,hm⟩ := extend_real h
  have hz : T 0 = 0 := by simpa [ht] using hm.self_of_nhds
  obtain ⟨A,he,hw⟩ := path_embedding ha hz hm
  refine ⟨T,A,ha,he,hm,?_,excess_smooth ht hb hp ha hm he⟩
  obtain ⟨r,hr,hs⟩ := window_exists ht hb hp hm (by norm_num : (1:ℝ) < 2) zero_lt_one
  filter_upwards [hw,mem_nhdsGE_iff_exists_Icc_subset.mpr ⟨r,hr,Set.Subset.refl _⟩]
    with d hd hu
  have hx := hs d hu
  exact ⟨hx.real_source,fun X hX => excess_real hx.match_t (hd X hX) hx.lo hx.hi hX⟩

open Lean in
run_cmd do
  for nm in #[``excess_smooth,``right_smooth] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Singular
end
