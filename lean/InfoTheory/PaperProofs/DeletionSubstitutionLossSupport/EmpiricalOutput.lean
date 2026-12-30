import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.EmpiricalPair
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.MeshAverage
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory Filter Topology MeasureTheory
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Profile (plainSignal signal taperMap)
open Quadratic (idealStat boxTest meanStat Bins lagMesh timeMesh)
variable {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E]
variable {b m : ℕ} {δ s T B u ε : ℝ}

theorem avg_norm_triangle (P : ProbDist ι) (x y z : ι → E) :
    ∑ i, P.pmf i * ‖x i-z i‖ ≤ (∑ i, P.pmf i * ‖x i-y i‖) + ∑ i, P.pmf i * ‖z i-y i‖ := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    rw [← mul_add,norm_sub_rev (z i) (y i)]
    exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (P.nonneg i)

theorem empirical_output (p : Path) (hT : 2 ≤ T) (hB : 0 < B) (hd : 0 < δ) (hs : 0 < s)
    (ht : (b:ℝ)*δ = T) (hB' : ((m:ℝ)+1)*s = B) (hm : 1 ≤ m)
    (hu : 0 < u) (hu' : u^2 ≤ 1/2) (he : u^5 = s) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (hr : p.ρ j ∈ Interior) (hq : p.q j ∈ Interior)
      (P : ProbDist (Word (sites p T j))), blockLoss hr hq P ≤ 100*T →
      Shift.divergence (P.prod (masks hq (sites p T j)))
        (signal δ s ∘ empiricalCell b m (rankSites p T b j) (rankLag p T δ s b j)) ≤
      outputCost hr hq P + 2000*T*B*u + ε := by
  have hT' : 0 < T := by linarith
  have hp : 0 < √(T*B) := by positivity
  have hv (a : Profile.Space b m) : ‖plainSignal δ s a‖ ≤ √(T*B) := by
    rw [← ht,← hB']
    exact Profile.plain_bound hd.le hs.le _
  have hw := Quadratic.output_comparison p hT' hB
    (Quadratic.box_regular hd hs ht hB') (Quadratic.box_noise hd hs)
    (Profile.plain_continuous δ s) hv hp.le (half_pos hε)
  have hg := grid_average p hT hd hs ht hB' hu hu' he
  have hc := Quadratic.mesh_average p hT' hd hs ht hB' (show 0 < ε/2/√(T*B) by positivity)
  filter_upwards [hw,hg,hc] with j hw' hg' hc'
  intro hr hq P hP
  let a := empiricalCell (n := sites p T j) b m (rankSites p T b j) (rankLag p T δ s b j)
  let Q := P.prod (masks hq (sites p T j))
  let y (i : hidden (sites p T j)) := idealStat (b := b) (m := m) δ s (rankSites p T b j)
    (rankLag p T δ s b j) (extract i.2 i.1)
  let z (i : hidden (sites p T j)) := meanStat (boxTest (b := b) (m := m) δ s)
    (timeMesh p T j) (lagMesh p j) (p.ρ j) (extract i.2 i.1)
  obtain ⟨h₁,h₂⟩ := empirical_pair Q hd hs ht hB' hu hT' hm hg'.1 (hg'.2 hr hq P hP)
  have h₃ := (le_div_iff₀' hp).mp (hc' hq P)
  have h₄ := mul_le_mul_of_nonneg_left (avg_norm_triangle Q (plainSignal δ s ∘ a) y z) hp.le
  rw [mul_add] at h₄
  simp only [Function.comp_apply] at h₄
  have h₅ := hw' hr hq P a
  exact h₁.trans (by
    apply le_sub_iff_add_le.mp
    refine h₅.trans ?_
    have hh := h₄.trans (add_le_add h₂ h₃)
    exact le_trans (add_le_add (add_le_add le_rfl hh) le_rfl) (by linarith))

run_cmd do
  for result in #[``avg_norm_triangle, ``empirical_output] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
