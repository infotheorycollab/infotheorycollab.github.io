import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.TraceSum

/-! A concatenated observation has at most m+1 possible boundary
positions when the first input block has length m. -/
noncomputable section
open Real Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align

theorem boundary_count (m n : ℕ) (u : List Bool) :
    (∑ y : Out m, ∑ w : Out n,
      if u = wordOf y ++ wordOf w then (1:ℝ) else 0) ≤ m+1 := by
  rw [Fintype.sum_sigma]
  have ht : (∑ _ : Fin (m+1), (1:ℝ)) = m+1 := by simp
  refine le_trans ?_ ht.le
  apply sum_le_sum
  intro k _
  rw [← Fintype.sum_prod_type']
  by_cases h : ∃ p : (Fin k.val → Bool) × Out n, u = List.ofFn p.1 ++ wordOf p.2
  · obtain ⟨p,hp⟩ := h
    rw [sum_eq_single_of_mem p (mem_univ _)]
    · split <;> norm_num
    · intro q _ hq
      refine ite_eq_right (fun he => hq ?_)
      obtain ⟨ha,hb⟩ := List.append_inj (he.symm.trans hp) (by simp [wordOf])
      exact Prod.ext (List.ofFn_injective ha) (wordOf_inj hb)
  · push Not at h
    have hh (p : (Fin k.val → Bool) × Out n) : u ≠ wordOf (n := m) ⟨k,p.1⟩ ++ wordOf p.2 := h p
    simp [hh]

theorem combined_mass {d : ℝ} (hd : 0 ≤ d) (hu : d < 1) (x z : List Bool) :
    (∑ y : Out x.length, ∑ w : Out z.length,
      deletionProb d (x ++ z) (wordOf y ++ wordOf w)) ≤ x.length+1 := by
  have hh := traces_mono (f := fun u => ∑ y : Out x.length, ∑ w : Out z.length,
    if u = wordOf y ++ wordOf w then (1:ℝ) else 0)
    (g := fun _ => (x.length:ℝ)+1) hd hu.le (x ++ z) (fun u _ => boundary_count _ _ u)
  simp only [traces_sum,traces_at,traces_const,mul_one] at hh
  exact hh

open Lean in
run_cmd do
  for nm in #[``boundary_count,``combined_mass] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align
end
