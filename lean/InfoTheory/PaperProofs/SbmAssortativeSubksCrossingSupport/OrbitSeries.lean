import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.OrbitEdge
import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.OrbitProb

/-! Continuity and strict increase of the optimized path multiplier. -/
noncomputable section
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
open Set Filter Topology Real
variable {q : ℕ} {t c x p d : ℝ}

theorem pathR_prob_joint (hq : 3 ≤ q) (hc : 0 ≤ c) (ht : t ∈ domain q) (hu : t < 1) :
    ContinuousOn (fun z : ℝ × ℝ => pathR q c z.1 t z.2) (Icc 0 1 ×ˢ Icc 0 1) := by
  have hl := (sq_nonneg _).trans (edge_lower hq ht)
  have hs := (summable_geometric_of_lt_one hl (edge_upper hq ht hu)).mul_right (maxR q 0 0 t)
  refine continuousOn_tsum (f := fun k (z : ℝ × ℝ) => z.1^k * R q c (t^(k+1)) z.2)
    ?_ hs ?_
  · intro k
    exact (continuous_fst.pow k).continuousOn.mul ((R_joint hq hc).comp
      (f := fun z : ℝ × ℝ => (t^(k+1),z.2)) (continuous_const.prodMk continuous_snd).continuousOn
      (fun z hz => ⟨mem_univ _,hz.2⟩))
  · intro k z hz
    have hx := unit_domain hq hz.2
    have h := R_nonnegative hq hc (pow_domain hq ht (k+1)) hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hz.1.1 _) h), ← pow_succ]
    exact (mul_le_of_le_one_left h (pow_le_one₀ hz.1.1 hz.1.2)).trans (R_pow_le hq hc ht hx _)

private theorem sup_cont (g : ℝ → ℝ → ℝ)
    (hg : ContinuousOn (fun z : ℝ × ℝ => g z.1 z.2) (Icc 0 1 ×ˢ Icc 0 1)) :
    ContinuousOn (fun p => sSup (g p '' Icc (0:ℝ) 1)) (Icc 0 1) := by
  let K := Icc (0:ℝ) 1
  let f : K → K → ℝ := fun p x => g p x
  have hf : Continuous (Function.uncurry f) :=
    hg.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
      (fun z => ⟨z.1.property,z.2.property⟩)
  have hh := (isCompact_univ : IsCompact (univ : Set K)).continuous_sSup (f := f) hf
  apply continuousOn_iff_continuous_restrict.mpr
  refine hh.congr fun p => congrArg sSup ?_
  ext y
  exact ⟨fun ⟨x,_,e⟩ => ⟨x.val,x.property,e⟩,fun ⟨x,hx,e⟩ => ⟨⟨x,hx⟩,mem_univ _,e⟩⟩

theorem maxR_prob_continuous (hq : 3 ≤ q) (hc : 0 ≤ c) (ht : t ∈ domain q) (hu : t < 1) :
    ContinuousOn (fun p => maxR q c p t) (Icc 0 1) := by
  exact sup_cont (fun p x => pathR q c p t x) (pathR_prob_joint hq hc ht hu)

def pathValue (q : ℕ) (c t d : ℝ) := pathMultiplier q c d (pathProb d) t

theorem pathValue_continuous (hq : 3 ≤ q) (hc : 0 ≤ c) (ht : t ∈ domain q) (hu : t < 1) :
    ContinuousOn (pathValue q c t) (Ici 1) := by
  refine (continuousOn_id.sub pathProb_continuous).mul
    ((maxR_prob_continuous hq hc ht hu).comp pathProb_continuous ?_)
  intro d hd
  rcases (show 1 ≤ d from hd).eq_or_lt with rfl|hd'
  · rw [pathProb_one]; exact right_mem_Icc.mpr zero_le_one
  · exact Ioo_subset_Icc_self (pathProb_mem hd')

theorem pathValue_one : pathValue q c t 1 = 0 := by
  simp [pathValue,pathMultiplier,pathProb_one]

private theorem geom_anti {a : ℕ → ℝ} (ha : ∀ k, a (k+1) ≤ a k) {r s : ℝ}
    (hr : 0 ≤ r) (hrs : r ≤ s)
    (h1 : Summable fun k => r^k * a k) (h2 : Summable fun k => s^k * a k) :
    (1-s) * (∑' k, s^k * a k) ≤ (1-r) * (∑' k, r^k * a k) := by
  let D (u : ℝ) (k : ℕ) := u^(k+1) * (a k - a (k+1))
  have he (u : ℝ) (h : Summable fun k => u^k * a k) :
      Summable (D u) ∧ (∑' k, D u k) = a 0 - (1-u) * (∑' k, u^k * a k) := by
    have e : D u = fun k => u*(u^k*a k) - u^(k+1)*a (k+1) := by
      funext k; unfold D; ring
    have hh := (summable_nat_add_iff 1).mpr h
    rw [e]
    refine ⟨(h.mul_left u).sub hh,?_⟩
    rw [(h.mul_left u).tsum_sub hh, tsum_mul_left]
    have h' := h.tsum_eq_zero_add
    simp only [pow_zero,one_mul] at h'
    linarith
  have hh := (he r h1).1.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hr hrs (k+1)) (sub_nonneg.mpr (ha k))) (he s h2).1
  rw [(he r h1).2,(he s h2).2] at hh
  linarith

theorem pathValue_strict (hq : 3 ≤ q) (hc : 0 ≤ c) (ht : t ∈ domain q) (hu : t < 1)
    (hn : t ≠ 0) : StrictMonoOn (pathValue q c t) (Ioi 1) := by
  intro a ha b hb hab
  have pa := pathProb_mem ha
  have pb := pathProb_mem hb
  obtain ⟨x,hx,hmax⟩ := maxR_attained hq hc pa.1.le pa.2 ht
  have hd := unit_domain hq hx
  have hanti (k : ℕ) : R q c (t^(k+1+1)) x ≤ R q c (t^(k+1)) x := by
    have h := pow_domain hq ht (k+1)
    rw [pow_succ t (k+1), R_comp hq hc h hd]
    exact mul_le_of_le_one_left (R_nonnegative hq hc h hd)
      ((R_le_edge hq hc ht (scale_domain hq h hd)).trans (edge_upper hq ht hu).le)
  have ps := pathProb_anti (show 1 ≤ a from le_of_lt ha) (show 1 ≤ b from le_of_lt hb) hab
  have he : (1-pathProb a)*pathR q c (pathProb a) t x ≤
      (1-pathProb b)*pathR q c (pathProb b) t x :=
    geom_anti (a := fun k => R q c (t^(k+1)) x) hanti pb.1.le ps.le
      (pathR_summable hq hc pb.1.le pb.2 ht hx) (pathR_summable hq hc pa.1.le pa.2 ht hx)
  have he' := he.trans (mul_le_mul_of_nonneg_left
    (pathR_le_maxR hq hc pb.1.le pb.2 ht hx) (sub_nonneg.mpr pb.2.le))
  rw [hmax] at he'
  have hp : 0 < maxR q c (pathProb a) t := by
    rw [← hmax]
    apply (pathR_summable hq hc pa.1.le pa.2 ht hx).tsum_pos (fun k => mul_nonneg (pow_nonneg pa.1.le _)
      (R_nonnegative hq hc (pow_domain hq ht _) hd)) 0
    · simp only [pow_zero,zero_add,pow_one,one_mul]
      exact div_pos (mul_pos (sq_pos_of_ne_zero hn)
        (H_offset_pos hq hc (scale_domain hq ht hd))) (H_offset_pos hq hc hd)
  have hh := mul_lt_mul_of_lt_of_le_of_pos_of_nonneg (branch_strict ha hb hab) he'
    (mul_pos (sub_pos.mpr pa.2) hp) (div_pos (sub_pos.mpr (pb.2.trans hb)) (sub_pos.mpr pb.2)).le
  unfold pathValue pathMultiplier
  rwa [← mul_assoc, div_mul_cancel₀ _ (sub_pos.mpr pa.2).ne',
    ← mul_assoc, div_mul_cancel₀ _ (sub_pos.mpr pb.2).ne'] at hh

set_option maxHeartbeats 500000 in
theorem pathValue_top (hq : 3 ≤ q) (hc : 0 ≤ c) (ht : t ∈ domain q)
    (hn : t ≠ 0) : Tendsto (pathValue q c t) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [eventually_gt_atTop (1:ℝ), eventually_ge_atTop (M / t^2 + 1)] with d hd hM
  refine le_trans (show M ≤ (d - 1) * t^2 from (div_le_iff₀ (sq_pos_of_ne_zero hn)).mp
    (by linarith)) ?_
  have hp := pathProb_mem hd
  have hz := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have he := (pathR_summable hq hc hp.1.le hp.2 ht hz).le_tsum 0
    (fun k _ => mul_nonneg (pow_nonneg hp.1.le k)
      (R_nonnegative hq hc (pow_domain hq ht _) (unit_domain hq hz)))
  conv_lhs at he => simp only [pow_zero,zero_add,pow_one,one_mul,R_zero (show 2 ≤ q by omega) hc]
  change (d - 1) * t^2 ≤ (d - pathProb d) * maxR q c (pathProb d) t
  change t^2 ≤ pathR q c (pathProb d) t 0 at he
  exact mul_le_mul (sub_le_sub_left hp.2.le d)
    (he.trans (pathR_le_maxR hq hc hp.1.le hp.2 ht hz)) (sq_nonneg _)
    (sub_nonneg.mpr (hp.2.trans hd).le)
run_cmd do
  for result in #[``pathValue_top, ``pathValue_strict, ``pathValue_one, ``pathValue_continuous] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
