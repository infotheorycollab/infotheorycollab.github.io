import InfoTheory.PaperProofs.SbmAssortativeSubksCrossingSupport.KernelResults
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Continuity and attainment for geometric path ratios. -/
open Set Filter Topology
namespace InfoTheory.PaperProofs.SbmAssortativeSubksCrossing
noncomputable section

def pathR (q : ℕ) (c p t x : ℝ) := ∑' k : ℕ, p^k * R q c (t^(k+1)) x
def maxR (q : ℕ) (c p t : ℝ) := sSup (pathR q c p t '' Icc (0:ℝ) 1)

variable {q : ℕ} {c p t x : ℝ}

theorem unit_domain (hq : 3 ≤ q) (hx : x ∈ Icc (0:ℝ) 1) : x ∈ domain q := by
  have d := sub_pos.mpr (q_gt (show 2 ≤ q by omega))
  exact ⟨(div_nonpos_of_nonpos_of_nonneg (by norm_num) d.le).trans hx.1,hx.2⟩

theorem domain_abs (hq : 3 ≤ q) (ht : t ∈ domain q) : |t| ≤ 1 := by
  have l := ((domain_iff (show 2 ≤ q by omega)).mp ht).1
  have r : (3:ℝ) ≤ q := by exact_mod_cast hq
  exact abs_le.mpr ⟨by nlinarith,ht.2⟩

theorem pow_domain (hq : 3 ≤ q) (ht : t ∈ domain q) (k : ℕ) : t^k ∈ domain q := by
  have ha := domain_abs hq ht
  have u : t^k ≤ 1 := (le_abs_self (t^k)).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg t) ha)
  rcases le_total 0 t with l|l
  · exact unit_domain hq ⟨pow_nonneg l k,u⟩
  cases k with
  | zero => simpa using (unit_domain hq (show (1:ℝ) ∈ Icc 0 1 by simp))
  | succ k =>
    have b : |t^(k+1)| ≤ -t := by
      rw [abs_pow,pow_succ,← abs_of_nonpos l]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg t) ha)
    exact ⟨ht.1.trans (by linarith [(abs_le.mp b).1]),u⟩

theorem H_offset_pos (hq : 3 ≤ q) (hc : 0 ≤ c) (hx : x ∈ domain q) :
    0 < H q x + c*(q-1)/2 := by
  have h₂ : 2 ≤ q := by omega
  have := sub_pos.mpr (q_gt h₂)
  exact add_pos_of_pos_of_nonneg (H_pos h₂ hx) (by positivity)

theorem R_joint (hq : 3 ≤ q) (hc : 0 ≤ c) :
    ContinuousOn (fun z : ℝ × ℝ => R q c z.1 z.2) (univ ×ˢ Icc (0:ℝ) 1) := by
  have C := H_continuous (show 2 ≤ q by omega)
  unfold R
  refine ContinuousOn.div ?_ ?_ (fun z hz => (H_offset_pos hq hc (unit_domain hq hz.2)).ne')
  · exact (continuous_fst.pow 2).continuousOn.mul
      ((C.comp (continuous_fst.mul continuous_snd)).add continuous_const).continuousOn
  · exact ((C.comp continuous_snd).add continuous_const).continuousOn

theorem R_geo_bound (hq : 3 ≤ q) (hc : 0 ≤ c) (hp : 0 ≤ p) (hp' : p < 1) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ k : ℕ, ∀ t ∈ domain q, ∀ x ∈ Icc (0:ℝ) 1,
      ‖p^k * R q c (t^(k+1)) x‖ ≤ u k := by
  have compact : IsCompact (domain q ×ˢ Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B,hB⟩ := compact.exists_bound_of_continuousOn
    ((R_joint hq hc).mono (fun z hz => ⟨mem_univ _,hz.2⟩))
  refine ⟨fun k => p^k * B,(summable_geometric_of_lt_one hp hp').mul_right B,?_⟩
  intro k t ht x hx
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hp k)]
  exact mul_le_mul_of_nonneg_left (hB (t^(k+1),x) ⟨pow_domain hq ht _,hx⟩) (pow_nonneg hp k)

theorem pathR_summable (hq : 3 ≤ q) (hc : 0 ≤ c) (hp : 0 ≤ p) (hp' : p < 1)
    (ht : t ∈ domain q) (hx : x ∈ Icc (0:ℝ) 1) :
    Summable (fun k : ℕ => p^k * R q c (t^(k+1)) x) := by
  obtain ⟨u,hu,b⟩ := R_geo_bound hq hc hp hp'
  exact Summable.of_norm_bounded hu (fun k => b k t ht x hx)

set_option maxHeartbeats 800000 in
theorem pathR_joint (hq : 3 ≤ q) (hc : 0 ≤ c) (hp : 0 ≤ p) (hp' : p < 1) :
    ContinuousOn (fun z : ℝ × ℝ => pathR q c p z.1 z.2) (domain q ×ˢ Icc (0:ℝ) 1) := by
  obtain ⟨u,hu,b⟩ := R_geo_bound hq hc hp hp'
  refine continuousOn_tsum (f := fun k (z : ℝ × ℝ) => p^k * R q c (z.1^(k+1)) z.2)
    ?_ hu (fun k z hz => b k _ hz.1 _ hz.2)
  intro k
  exact continuousOn_const.mul ((R_joint hq hc).comp (f := fun z : ℝ × ℝ => (z.1^(k+1),z.2))
    ((continuous_fst.pow (k+1)).prodMk continuous_snd).continuousOn
    (fun z hz => ⟨mem_univ _,hz.2⟩))

set_option maxHeartbeats 800000 in
theorem pathR_continuous (hq : 3 ≤ q) (hc : 0 ≤ c) (hp : 0 ≤ p) (hp' : p < 1)
    (ht : t ∈ domain q) : ContinuousOn (pathR q c p t) (Icc (0:ℝ) 1) :=
  (pathR_joint hq hc hp hp').comp (f := fun x : ℝ => (t,x)) (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hx => ⟨ht,hx⟩)

theorem maxR_attained (hq : 3 ≤ q) (hc : 0 ≤ c) (hp : 0 ≤ p) (hp' : p < 1)
    (ht : t ∈ domain q) : ∃ x ∈ Icc (0:ℝ) 1, pathR q c p t x = maxR q c p t := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (pathR_continuous hq hc hp hp' ht)
  have hmax : IsGreatest (pathR q c p t '' Icc (0:ℝ) 1) (pathR q c p t x) := by
    refine ⟨mem_image_of_mem _ hx, ?_⟩
    rintro y ⟨z,hz,rfl⟩
    exact hm hz
  exact ⟨x,hx,hmax.csSup_eq.symm⟩

theorem pathR_le_maxR (hq : 3 ≤ q) (hc : 0 ≤ c) (hp : 0 ≤ p) (hp' : p < 1)
    (ht : t ∈ domain q) (hx : x ∈ Icc (0:ℝ) 1) : pathR q c p t x ≤ maxR q c p t :=
  le_csSup (isCompact_Icc.image_of_continuousOn
    (pathR_continuous hq hc hp hp' ht)).bddAbove (mem_image_of_mem _ hx)

end
end InfoTheory.PaperProofs.SbmAssortativeSubksCrossing

open Lean InfoTheory.PaperProofs.SbmAssortativeSubksCrossing in
run_cmd do
  for n in #[``maxR_attained, ``pathR_le_maxR, ``pathR_summable] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
