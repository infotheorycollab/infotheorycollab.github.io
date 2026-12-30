import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedTilt

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


variable {X : Type} [Fintype X] [Nonempty X] (w : X → ℝ)

lemma mean_cont : Continuous (mean w) := by
  unfold mean law
  have hz : Continuous (Z w) := by unfold Z; fun_prop
  exact continuous_finsetSum _ (fun x _ =>
    ((show Continuous (fun θ => exp (-θ*w x)) by fun_prop).div hz
      (fun θ => (Zpos w θ).ne')).mul continuous_const)

lemma mean_zero (hw : ∀ x, 0 ≤ w x) (hz : ∃ x, w x = 0) :
    Tendsto (mean w) atTop (𝓝 0) := by
  obtain ⟨b,hb⟩ := hz
  have hh (θ : ℝ) : 1 ≤ Z w θ := by
    simpa [hb,Z] using (Finset.single_le_sum (s:=Finset.univ)
      (f:=fun x => exp (-θ*w x)) (fun _ _ => (exp_pos _).le) (Finset.mem_univ b))
  have ht (x : X) : Tendsto (fun θ => law w θ x * w x) atTop (𝓝 0) := by
    rcases (hw x).eq_or_lt with e|e
    · simp [← e]
    have hlim : Tendsto (fun θ => exp (-θ * w x) * w x) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.atBot_mul_const e)).mul_const (w x)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun θ => mul_nonneg (div_nonneg (exp_pos _).le (Zpos w θ).le) e.le)
      (fun θ => mul_le_mul_of_nonneg_right (div_le_self (exp_pos _).le (hh θ)) e.le)
  unfold mean; simpa using tendsto_finsetSum Finset.univ (fun x _ => ht x)

lemma mean_slack (hw : ∀ x, 0 ≤ w x) (hz : ∃ x, w x = 0) {p δ : ℝ} (hp : 0 < p)
    (hd : 0 < δ) :
    ∃ θ u : ℝ, 0 ≤ θ ∧ 0 < u ∧ mean w θ + u ≤ p ∧ θ*(p-mean w θ+u) ≤ δ := by
  by_cases he : mean w 0 < p
  · exact ⟨0,p-mean w 0,le_rfl,by linarith,by linarith,by simpa using hd.le⟩
  obtain ⟨B,hB,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((mean_zero w hw hz).eventually (gt_mem_nhds hp))).exists
  let u := min (p-mean w B) (δ/(2*B))
  have hu : 0 < u := lt_min (sub_pos.mpr hb) (by positivity)
  have h1 : mean w B ≤ p-u := by linarith [show u ≤ p-mean w B from min_le_left _ _]
  have h2 : p-u ≤ mean w 0 := by linarith
  obtain ⟨θ,hθ,e⟩ := intermediate_value_Icc' hB.le (mean_cont w).continuousOn
    (show p-u ∈ Icc (mean w B) (mean w 0) from ⟨h1,h2⟩)
  refine ⟨θ,u,hθ.1,hu,by linarith,?_⟩
  have h3 := (le_div_iff₀ (by positivity : 0 < 2*B)).mp
    (show u ≤ δ/(2*B) from min_le_right _ _)
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right hθ.2 hu.le]


open Lean in
run_cmd do
  for n in #[``mean_cont, ``mean_zero, ``mean_slack] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
