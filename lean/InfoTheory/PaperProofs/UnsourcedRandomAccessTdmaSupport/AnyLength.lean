import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Sphere

/-! The single-user bound at every blocklength. -/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
open scoped RealInnerProductSpace

variable {n K M : ℕ} [NeZero M]

lemma Pc_le_any {A : ℝ} (C : Fin M → Euc n) (hC : ∀ m, ‖C m‖ ^ 2 ≤ A) : Pc C ≤ PcStar M A := by
  rcases le_total (M - 1) n with h | h
  · obtain ⟨ι, u, D, hu, hD, hn⟩ := exists_reduction h C
    have : C = fun m => u + ι (D m) := funext hD
    rw [this, Pc_isometry ι u hu D]
    exact Pc_le_PcStar fun m => (hn m).trans (hC m)
  · obtain ⟨ι, -⟩ := exists_isometry_range h (⊥ : Submodule ℝ (Euc (M - 1))) (by simp)
    rw [← Pc_isometry ι 0 (fun x => inner_zero_left _) C]
    exact Pc_le_PcStar fun m => by rw [zero_add, ι.norm_map]; exact hC m

/-- No user does better than alone, at every blocklength. -/
theorem success_le_PcStar_any {c : Codebooks n K M} {A : ℝ} (hc : PeakEnergy c A) (dec : Decoder n K M) (i : Fin K) :
    success c dec i ≤ PcStar M A := by
  rw [success_eq_Pc_sub]
  linarith [Pc_le_any (c i) (hc i), regret_nonneg c dec i]

end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
