import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.SingleFrame
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory Real MeasureTheory Filter Topology
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Profile (Space cells width starts signal alignment bridge atomLaw)
open Quadratic (profileCurve profile_statistic modeTest RankMoments timeMesh lagMesh meanStat labelError)
variable {n k b m h : ℕ} {δ s T B ε ρ q : ℝ}
variable {ι α : Type} [Fintype ι] [Fintype α]
noncomputable section

theorem profile_frames_of_single (h : SingleFrames) : ProfileFrames := by
  intro p T hT ι _ P a ε he
  choose Q hQ using fun i => h p T hT (a i)
  have ht : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hd : 0 < cell T := by unfold cell; positivity
  have hs : 0 < lag T := by unfold lag; positivity
  obtain ⟨h₁,h₂⟩ := Profile.grid_size hT
  let R := √((T:ℝ)*T^2)
  have hR : 0 < R := by unfold R; positivity
  let x := signal (cell T) (lag T) ∘ a
  have hx (i : ι) : ‖x i‖ ≤ R := by
    have hh := Profile.signal_bound hd.le hs.le (a i)
    rw [h₁,h₂] at hh
    exact hh
  have he' : 0 < ε/4 := by positivity
  have he'' : 0 < ε/4/(2*R) := by positivity
  have hl := Quadratic.mix_labels p ht (by positivity : 0 < (T:ℝ)^2)
    (Quadratic.mode_regular hd hs h₁ h₂) (Quadratic.mode_noise hd hs) P x hx hR.le he'
  have hrank := profile_rank_error p ht hd hs h₁ h₂ a P Q (fun i => (hQ i).1) he''
  filter_upwards [hl,hrank,eventually_all.mpr (fun i => (hQ i).2 _ he')] with j hj hj' hall
  intro hr hq
  let L := fun i => Q i j
  let n := sites p T j
  let f : ι → Word n → Word n := fun _ => id
  choose G hG using fun i => (hall i hr hq).2
  refine ⟨ι × Word n,inferInstance,coupled P L,
    (fun k => selectGuess (fun i => G i k)),Function.uncurry f,?_⟩
  rw [select_penalty hr hq P L G f]
  have hu := hj hr hq L f
  have hx' := (le_div_iff₀' (show 0 < 2*R by positivity)).mp (hj' hq)
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (add_le_add (hall i hr hq).1 (hG i)) (P.nonneg i)
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,ProbDist.sum_one,one_mul] at hh
  rw [Shift.information_eq] at hu
  rw [Profile.cost,Profile.objective,Profile.atom_divergence,Profile.atom_integral,
    mul_add (T:ℝ),mul_div_cancel₀ _ ht.ne']
  change _ ≤ Shift.divergence P x + (∑ i, P.pmf i * singleAlignment T (a i)) +
    (T:ℝ)*frameSlack T + ε
  unfold f L x n at *
  simp only [Function.comp_apply] at hu
  linarith only [hu,hh,hx']

end

run_cmd do
  for result in #[``profile_frames_of_single] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
