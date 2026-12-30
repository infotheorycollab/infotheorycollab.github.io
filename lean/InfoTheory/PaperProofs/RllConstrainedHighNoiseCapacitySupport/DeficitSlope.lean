import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.StableProfile

/-! Secant estimates for erasure losses. A change of marginal bias d
perturbs the lag deficit by at most εv uniformly in the lag profile v,
after subtracting the one-symbol deficit. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Set
noncomputable section

lemma convex_deficit : ConvexOn ℝ (Icc 0 1) deficit := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨hx,hx'⟩ := hx
  obtain ⟨hy,hy'⟩ := hy
  have h := Real.strictConcave_binEntropy.concaveOn.2
    (show (1-x)/2 ∈ Icc 0 1 by constructor <;> linarith)
    (show (1-y)/2 ∈ Icc 0 1 by constructor <;> linarith) ha hb hab
  simp only [smul_eq_mul,deficit] at h ⊢
  rw [show (1-(a*x+b*y))/2 = a*((1-x)/2)+b*((1-y)/2) by linarith]
  linarith only [h,congrArg (fun z => z*Real.log 2) hab]

lemma deficit_slope_mono : MonotoneOn (fun x => deficit x/x) (Icc 0 1) := by
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with hz|hp
  · simp only [← hz,div_zero]
    exact div_nonneg (profile_bec.nonneg _) hy.1
  simpa only [profile_bec.zero,sub_zero] using convex_deficit.secant_mono
    (left_mem_Icc.mpr zero_le_one) hx hy hp.ne' (hp.trans_le hxy).ne' hxy

lemma deficit_small_lag {d v u δ : ℝ} (hδ : 0 < δ) (hh : δ ≤ 1/2)
    (hd : 0 ≤ d) (hd' : d ≤ δ/4) (hv : 0 ≤ v) (hv' : v ≤ δ/4)
    (hu : 0 ≤ u) (h : u ≤ d+2*v) :
    deficit u ≤ deficit d + 4*δ*v := by
  have hu' : u ≤ δ := by linarith
  rcases le_or_gt u d with hle|hlt
  · exact (profile_bec.mono ⟨hu,by linarith⟩ ⟨hd,by linarith⟩ hle).trans
      (le_add_of_nonneg_right (by positivity))
  have h1 : d < δ := by linarith
  have hm := convex_deficit.secant_mono ⟨hd,by linarith⟩ ⟨hu,by linarith⟩
    ⟨hδ.le,by linarith⟩ hlt.ne' h1.ne' hu'
  have h2 : deficit δ ≤ δ^2 := by
    have ha := deficit_quartic hδ.le hh
    nlinarith [mul_le_mul_of_nonneg_left (show δ^2 ≤ 1/2 by nlinarith) (sq_nonneg δ)]
  have h3 : (deficit δ-deficit d)/(δ-d) ≤ 2*δ := by
    rw [div_le_iff₀ (sub_pos.mpr h1)]
    nlinarith [profile_bec.nonneg d]
  have h4 := (div_le_iff₀ (sub_pos.mpr hlt)).mp (hm.trans h3)
  nlinarith

lemma deficit_lag_modulus {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ d v u : ℝ, 0 ≤ d → d ≤ η → v ∈ Icc 0 1 → u ∈ Icc 0 1 →
      u ≤ d+2*v → |u-v| ≤ 2*d → deficit u ≤ deficit d + (deficit v + ε*v) := by
  let δ := min (1/2) (ε/4)
  have hδ : 0 < δ := by unfold δ; positivity
  have hh : δ ≤ 1/2 := min_le_left _ _
  have hh' : δ ≤ ε/4 := min_le_right _ _
  have hc : Continuous deficit := by unfold deficit; fun_prop
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (hc.continuousOn : ContinuousOn deficit (Icc 0 1))
  obtain ⟨ρ,hρ,h⟩ := Metric.uniformContinuousOn_iff.mp huc (ε*(δ/4)) (by positivity)
  refine ⟨min (δ/4) (ρ/4),by positivity,?_⟩
  intro d v u hd hd' hv hu h1 h2
  obtain ⟨hd1,hd2⟩ := le_min_iff.mp hd'
  rcases le_total v (δ/4) with hv'|hv'
  · refine (deficit_small_lag hδ hh hd hd1 hv.1 hv' hu.1 h1).trans ?_
    nlinarith [profile_bec.nonneg v,hv.1]
  have h3 := h u hu v hv (by rw [Real.dist_eq]; linarith)
  rw [Real.dist_eq] at h3
  linarith [(abs_lt.mp h3).2,profile_bec.nonneg d,mul_le_mul_of_nonneg_left hv' he.le]

end
run_cmd do
  for result in #[``convex_deficit, ``deficit_slope_mono, ``deficit_small_lag, ``deficit_lag_modulus] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
