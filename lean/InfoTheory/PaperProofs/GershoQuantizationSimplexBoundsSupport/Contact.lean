import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Perturb
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Nondegenerate

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Set Metric Module

/-- Equidistant sites at a clipped radius. No emptiness assumption is needed. -/
noncomputable def shell (S : Set (Source 3)) (x : Source 3) (w : ℝ) :=
  {p | p ∈ S ∧ ‖p-x‖^2 = w}

variable {S : Set (Source 3)} {x : Source 3} {w : ℝ}

theorem shell_test (hS : LocalPosition S) (hw : w ≤ 49/36) (n : Fin 4)
    {p : Fin ((n.val+1)+1) → Source 3}
    (hp : ∀ i, p i ∈ shell S x w) (hi : Function.Injective p) :
    positionTest (n.val+1) p ≠ 0 := by
  refine hS n p hi (fun i => (hp i).1) ?_
  intro i j
  apply (dist_triangle (p i) x (p j)).trans
  rw [dist_comm x (p j),dist_eq_norm,dist_eq_norm]
  have bound (k) : ‖p k-x‖ ≤ 7/6 := by nlinarith [(hp k).2]
  linarith [bound i,bound j]

theorem shell_bound (hS : LocalPosition S) (hw : w ≤ 49/36) :
    (shell S x w).encard < 5 := by
  by_contra! hm
  obtain ⟨p,hp,hi⟩ := (le_encard_iff_exists_fin_injective (shell S x w) 5).mp hm
  exact test_cosphere (shell_test hS hw 3 hp hi) x w (fun i => (hp i).2)

theorem cutoff_independent {n : Fin 4} (hn : n.val+1 ≤ 3) (hS : LocalPosition S)
    {p : Fin ((n.val+1)+1) → Source 3} (hp : ∀ i, p i ∈ shell S x (49/36))
    (hi : Function.Injective p) : LinearIndependent ℝ (fun i => p i-x) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  by_contra e
  exact test_cutoff hn (shell_test hS le_rfl n hp hi) x (fun i => (hp i).2)
    g (fun h => e (congrFun h i)) hg

theorem shell_cutoff (hS : LocalPosition S) :
    (shell S x (49/36)).encard < 4 := by
  by_contra! hm
  obtain ⟨p,hp,hi⟩ := (le_encard_iff_exists_fin_injective (shell S x (49/36)) 4).mp hm
  have k := (cutoff_independent (n := 2) (by decide) hS hp hi).fintype_card_le_finrank
  norm_num [Source,finrank_euclideanSpace] at k

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
