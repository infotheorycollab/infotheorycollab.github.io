import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.Mean

namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology MeasureTheory
noncomputable section

open Real
variable {q : ℕ} {c k x : ℝ}

lemma mean_joint (hq : 3 ≤ q) (hc : 0 ≤ c) :
    ContinuousOn (fun z : ℝ × ℝ => meanR q c z.1 z.2) (Ioi 0 ×ˢ Icc 0 1) := by
  refine continuousOn_of_dominated (F := fun z : ℝ × ℝ => expPay q c z.1 z.2)
    (fun z hz => (expPay_cont hq hc hz.2).aestronglyMeasurable)
    (fun z hz => expPay_bound hq hc hz.1 hz.2) (integrableOn_exp_neg_Ioi 0) ?_
  refine Eventually.of_forall fun v => continuousOn_const.mul ?_
  have D : ContinuousOn (fun z : ℝ × ℝ => v/z.1) (Ioi 0 ×ˢ Icc 0 1) :=
    continuousOn_const.div continuousOn_fst (fun z hz => ne_of_gt hz.1)
  exact (R_joint hq hc).comp (f := fun z : ℝ × ℝ => (exp (-(v/z.1)),z.2))
    ((Real.continuous_exp.comp_continuousOn D.neg).prodMk continuousOn_snd) (fun z hz => ⟨mem_univ _,hz.2⟩)

lemma mean_cont (hq : 3 ≤ q) (hc : 0 ≤ c) (hk : 0 < k) :
    ContinuousOn (meanR q c k) (Icc 0 1) :=
  (mean_joint hq hc).comp (f := fun x => (k,x)) (by fun_prop) (fun x hx => ⟨hk,hx⟩)

lemma sup_joint {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun z : ℝ × ℝ => g z.1 z.2) (Ioi 0 ×ˢ Icc 0 1)) :
    ContinuousOn (fun k => sSup (g k '' Icc (0:ℝ) 1)) (Ioi 0) := by
  let K := Icc (0:ℝ) 1
  let f : Ioi (0:ℝ) → K → ℝ := fun p x => g p x
  have hf : Continuous (Function.uncurry f) :=
    hg.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
      (fun z => ⟨z.1.property,z.2.property⟩)
  have hh := (isCompact_univ : IsCompact (univ : Set K)).continuous_sSup (f := f) hf
  apply continuousOn_iff_continuous_restrict.mpr
  refine hh.congr fun p => congrArg sSup ?_
  ext y
  exact ⟨fun ⟨x,_,e⟩ => ⟨x.val,x.property,e⟩,fun ⟨x,hx,e⟩ => ⟨⟨x,hx⟩,mem_univ _,e⟩⟩

theorem peak_cont (hq : 3 ≤ q) (hc : 0 ≤ c) :
    ContinuousOn (peakR q c) (Ioi 0) :=
  sup_joint (g := meanR q c) (mean_joint hq hc)

theorem peak_attained (hq : 3 ≤ q) (hc : 0 ≤ c) (hk : 0 < k) :
    ∃ x ∈ Icc (0:ℝ) 1, meanR q c k x = peakR q c k := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (mean_cont hq hc hk)
  have hmax : IsGreatest (meanR q c k '' Icc (0:ℝ) 1) (meanR q c k x) := by
    refine ⟨mem_image_of_mem _ hx, ?_⟩
    rintro y ⟨z,hz,rfl⟩
    exact hm hz
  exact ⟨x,hx,hmax.csSup_eq.symm⟩

theorem mean_le_peak (hq : 3 ≤ q) (hc : 0 ≤ c) (hk : 0 < k) (hx : x ∈ Icc (0:ℝ) 1) :
    meanR q c k x ≤ peakR q c k :=
  le_csSup (isCompact_Icc.image_of_continuousOn
    (mean_cont hq hc hk)).bddAbove (mem_image_of_mem _ hx)

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
