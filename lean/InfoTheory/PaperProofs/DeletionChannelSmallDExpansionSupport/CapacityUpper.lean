import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Slide
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TraceLimit

/-! For any stationary input the information rate is at most each
finite normalized block optimum, hence at most capacity. -/
noncomputable section
open Real Filter
open scoped Topology
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw

open Block
variable (X : StationaryLaw) {d : ℝ} (hd : 0 ≤ d) (hu : d < 1)

theorem process : Process X.prob := ⟨X.consistent.1,X.nonneg,fun w => (X.consistent.2 w).2⟩

theorem no_shift (m : ℕ) : advance X.prob m = X.prob :=
  funext (X.marginal_left m)

include hd hu

theorem info_subadd : Subadditive (info X.prob d) := by
  intro m n
  simpa only [X.no_shift] using info_split hd hu X.process m n

theorem info_limit {I : ℝ}
    (h : Tendsto (fun n => deletionChannelMI d n (X.dist n) / n) atTop (𝓝 I)) :
    Tendsto (fun n => info X.prob d n / n) atTop (𝓝 (I * log 2)) := by
  refine (h.mul_const (log 2)).congr ?_
  intro n
  rw [info_eq hd hu (X.process.good n),div_mul_eq_mul_div]
  rfl

theorem capacity_upper {I : ℝ}
    (h : Tendsto (fun n => deletionChannelMI d n (X.dist n) / n) atTop (𝓝 I)) :
    I ≤ binaryDeletionCapacity d := by
  have hb : BddBelow (Set.range fun n : ℕ => info X.prob d n / n) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_nonneg (info_nonneg hd hu (X.process.good n)) (by positivity)
  have he := tendsto_nhds_unique (X.info_limit hd hu h) ((X.info_subadd hd hu).tendsto_lim hb)
  apply le_csInf
  · exact ⟨_,1,by decide,rfl⟩
  rintro _ ⟨n,hn,rfl⟩
  apply (mul_le_mul_iff_of_pos_right (log_pos (by norm_num : (1:ℝ) < 2))).mp
  rw [he,div_mul_eq_mul_div]
  refine ((X.info_subadd hd hu).lim_le_div hb hn.ne').trans ?_
  obtain ⟨p,hp,heq,hmax⟩ := max_block hd hu n
  rw [← heq]
  exact div_le_div_of_nonneg_right (hmax _ X.process) (by positivity)

open Lean in
run_cmd do
  for nm in #[``process,``no_shift,``info_subadd,``info_limit,``capacity_upper] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.StationaryLaw
end
