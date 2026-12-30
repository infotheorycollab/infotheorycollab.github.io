import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SharpBudget

/-! Equality in the scalar short-memory budget forces both parameters. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter MeasureTheory
open scoped Topology
noncomputable section

lemma sharp_identification {J a b : ℝ} (hj : 0 < J)
    (h : 0 ≤ a ∧ 0 ≤ b ∧ b ≤ 2*a ∧ J ≤ b*(profileC J-a^2/2)) :
    a = biasOpt J ∧ b = 2*biasOpt J := by
  obtain ⟨ha,hb,hu,hv⟩ := h
  have hp := (short_optimum hj).1
  have hc : profileC J = 3/2*(biasOpt J)^2 := by
    unfold profileC biasOpt
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ J/2)]
    norm_num
  have h3 : (biasOpt J)^3 = J/2 := by
    unfold biasOpt
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ J/2)]
    norm_num
  have hd := pos_of_mul_pos_right (hj.trans_le hv) hb
  have hh := hv.trans (mul_le_mul_of_nonneg_right hu hd.le)
  have he : a = biasOpt J := by
    by_contra hn
    have ht := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
      (by positivity : 0 < a+2*biasOpt J)
    rw [hc] at hh
    linarith only [ht,hh,h3]
  refine ⟨he,?_⟩
  rw [he] at hu hv hd
  apply hu.antisymm
  apply le_of_mul_le_mul_right _ hd
  rw [hc] at hv ⊢
  linarith only [hv,h3]

variable {ι : Type*} {l : Filter ι} {x Δ : ι → ℝ} {m : ι → ℕ}
  {μ : ι → ProbabilityMeasure Paths} (hs : ∀ i, ShiftStationary (μ i))
  {J : ℝ} {F : ℝ → ℝ}

include hs in
theorem sharp_hazard_limits (hF : ShortProfile F J) (hj : 0 < J)
    (hx : Tendsto x l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < x i)
    (hm : Tendsto (fun i => (m i:ℝ)*x i) l (𝓝 0))
    (hleg : ∀ᶠ i in l, LegalPaths (μ i) ∧ MarkovOrder (μ i) (m i+1))
    (hw : ∀ᶠ i in l, PairWitness (fromPaths (μ i) (hs i)) F ((x i)^3) (Δ i))
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, Δ i ≤ (profileC J+ε)*(x i)^5) :
    Tendsto (fun i => ((x i)⁻¹*(fromPaths (μ i) (hs i)).bias,(x i)⁻¹*contextQ (hs i) (m i)))
      l (𝓝 (biasOpt J,2*biasOpt J)) := by
  let C := 2*(profileC J+2)+1
  have hc : 0 ≤ profileC J := by rw [(short_optimum hj).2]; have := (short_optimum hj).1; positivity
  let g := fun i => ((x i)⁻¹*(fromPaths (μ i) (hs i)).bias,(x i)⁻¹*contextQ (hs i) (m i))
  have hg : ∀ᶠ i in l, g i ∈ Set.Icc (0:ℝ) C ×ˢ Set.Icc (0:ℝ) (3*C) := by
    filter_upwards [hp,hleg,hw,hl 1 zero_lt_one,(hm.mul_const C).eventually
      (gt_mem_nhds (show 0*C < 1/8 by norm_num))] with i hi hi' hw' hl' hm'
    have hu := (scaled_bias_bounded (C := profileC J+2) hi (fromPaths_legal _ (hs i) hi'.1) hw'
      (hl'.trans_lt (mul_lt_mul_of_pos_right (by linarith) (by positivity)))).2
    have hz : m i*(fromPaths (μ i) (hs i)).bias ≤ 1/8 := by
      have he := (mul_le_mul_of_nonneg_left hu.2 (by positivity : 0 ≤ m i*x i)).trans
        (le_of_lt hm')
      exact le_trans (le_of_eq (by field_simp)) he
    obtain ⟨_,_,_,hq,hu',_⟩ := alternating_return (hs i) hi'.1 hi'.2 hz
    refine ⟨hu,mul_nonneg (by positivity) hq,?_⟩
    unfold g contextQ C
    dsimp only
    linarith only [hu.1,hu.2,mul_le_mul_of_nonneg_left hu' (inv_nonneg.mpr hi.le)]
  apply (isCompact_Icc.prod isCompact_Icc).tendsto_nhds_of_unique_mapClusterPt hg
  rintro ⟨a,b⟩ _ hh
  let l' := comap g (𝓝 (a,b)) ⊓ l
  haveI : NeBot l' := by
    change NeBot (𝓝 (a,b) ⊓ map g l) at hh
    rwa [← Filter.push_pull',map_neBot_iff] at hh
  have h' : Tendsto g l' (𝓝 (a,b)) := tendsto_iff_comap.mpr inf_le_left
  have hs' : l' ≤ l := inf_le_right
  rw [nhds_prod_eq] at h'
  have ha := h'.fst
  have hb := h'.snd
  have hs'' := sharp_necessary (a := a) (b := b) hs hF (hx.mono_left hs') (hp.filter_mono hs')
    (hm.mono_left hs') (hleg.filter_mono hs') ha hb (hw.filter_mono hs') hc
    (fun ε he => (hl ε he).filter_mono hs')
  exact Prod.ext (sharp_identification hj hs'').1 (sharp_identification hj hs'').2

end
run_cmd do
  for result in #[``sharp_identification, ``sharp_hazard_limits] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
