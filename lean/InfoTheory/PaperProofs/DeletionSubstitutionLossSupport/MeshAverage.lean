import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.ComparisonLimit
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Outlier
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RankLag
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open Real InfoTheory MeasureTheory Filter Topology
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Translation (rankSites rankLag)
variable {b m : ℕ} {T B δ s ε : ℝ}

theorem averaged_uniform (p : Path) (hT : 0 < T) (he : 0 < ε)
    (g : ℕ → ∀ k : ℕ, Word k → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ᶠ j in atTop, ∀ k z, g j k z ≤ C)
    (hg : ∀ K : ℕ → ℕ, Tendsto (fun j => (K j:ℝ)/((sites p T j:ℝ)*p.q j)) atTop (𝓝 1) →
      ∀ z : ∀ j, Word (K j), Tendsto (fun j => g j (K j) (z j)) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, ∀ (hq : p.q j ∈ Interior) (P : ProbDist (Word (sites p T j))),
      ∑ i, (P.prod (masks hq (sites p T j))).pmf i * g j (count i.2) (extract i.2 i.1)
        ≤ ε := by
  classical
  let c := ε/2/(2*T)
  have hc' : 0 < c := by unfold c; positivity
  let G (j k : ℕ) := ∀ z, g j k z ≤ ε/2
  have hG : ∀ K : ℕ → ℕ, Tendsto (fun j => (K j:ℝ)/((sites p T j:ℝ)*p.q j)) atTop (𝓝 1) →
      ∀ᶠ j in atTop, G j (K j) := by
    intro K hK
    let z : ∀ j, Word (K j) := fun j =>
      if h : ∃ z, ¬ g j (K j) z ≤ ε/2 then h.choose else fun _ => false
    filter_upwards [(hg K hK z).eventually (gt_mem_nhds (show 0 < ε/2 by positivity))] with j hj
    intro w
    by_contra hh
    have hv : ∃ z, ¬ g j (K j) z ≤ ε/2 := ⟨w,hh⟩
    exact hv.choose_spec (by simpa only [z,dif_pos hv] using le_of_lt hj)
  filter_upwards [hb,typical_outlier p hT G hG hc' hc,outlier_mean p hT hc'] with j hj hu hm
  intro hq P
  have hz (u x : Word (sites p T j)) :
      g j (count u) (extract u x) ≤ ε/2 + outlier p T c j (count u) := by
    rcases hu (count u) with h|h
    · exact (h _).trans (le_add_of_nonneg_right (mul_nonneg hc'.le (sq_nonneg _)))
    exact (hj _ _).trans (h.trans (le_add_of_nonneg_left (by positivity)))
  refine le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (hz i.2 i.1) ((P.prod (masks hq _)).nonneg i)) ?_
  rw [Fintype.sum_prod_type]
  simp only [ProbDist.prod,mul_assoc,mul_add,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,ProbDist.sum_one,one_mul]
  have h := hm hq
  rw [show c*(2*T) = ε/2 by unfold c; field_simp] at h
  linarith

theorem mesh_average (p : Path) (hT : 0 < T) (hd : 0 < δ) (hs : 0 < s)
    (ht : (b:ℝ)*δ = T) (hB : ((m:ℝ)+1)*s = B) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (hq : p.q j ∈ Interior) (P : ProbDist (Word (sites p T j))),
      ∑ i, (P.prod (masks hq (sites p T j))).pmf i *
        ‖meanStat (boxTest (b := b) (m := m) δ s) (timeMesh p T j) (lagMesh p j) (p.ρ j)
          (extract i.2 i.1) - idealStat δ s (rankSites p T b j) (rankLag p T δ s b j)
          (extract i.2 i.1)‖ ≤ ε := by
  obtain ⟨hh,hm,_,hsu,hg,hf⟩ := meshes p hT
  have hb : 0 < b := Nat.pos_of_ne_zero (by intro h; subst b; simp at ht; linarith)
  have hr : Tendsto (fun j => (rankSites p T b j:ℝ)/timeMesh p T j) atTop (𝓝 δ) := by
    have h := (Translation.rankSites_limit p hT hb ht).div hsu one_ne_zero
    rw [div_one] at h
    apply h.congr'
    filter_upwards [(physical_scales p).2.eventually (eventually_gt_atTop 0)] with j hj
    exact div_div_div_cancel_right₀ hj.ne' _ _
  have hl := Translation.rankLag_limit p hT hb ht hd hs
  refine averaged_uniform p hT he (fun j _ z =>
    ‖meanStat (boxTest (b := b) (m := m) δ s) (timeMesh p T j) (lagMesh p j) (p.ρ j) z -
      idealStat δ s (rankSites p T b j) (rankLag p T δ s b j) z‖)
    (show 0 ≤ errorCap b m T B δ s from sqrt_nonneg _) ?_ ?_
  · filter_upwards [grid_controls hd hs hh hm hf hr hl] with j hj
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hj
    exact fun _ z => comparison_norm hd hs ht hB h1 h2 h3 h4 h5 h6 z
  intro K hK z
  have hk : Tendsto (fun j => (K j:ℝ)/timeMesh p T j) atTop (𝓝 T) := by
    simpa only [timeMesh,div_div_eq_mul_div,div_mul_eq_mul_div,one_mul] using hK.mul_const T
  exact comparison_limit hd hs ht hB hh hm hg hk hf hr hl z

run_cmd do
  for result in #[``averaged_uniform, ``mesh_average] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
