import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Thm3Kernels

/-! The unmarked-kernel commutator argument (Theorem 3, Step 2).

For a nonabelian chief factor `M/L`, the normal subgroups `A ≤ M` with `M ≤ A ⊔ L` (those
surjecting onto `M/L`) are closed under commutators, hence under finite intersections
(`exists_normal_le_unmarked`). Applied to the kernels `ker π_O` of the unmarked orbits, this
gives an element `h ∈ G` that moves `v` and acts trivially on every unmarked orbit
(`exists_lift`). -/

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Equiv

section Generic

variable {F : Type*} [Group F]

/-- `⁅A ⊔ L, B ⊔ L⁆ ≤ ⁅A, B⁆ ⊔ L` for normal `L`. -/
theorem commutator_sup_le (A B L : Subgroup F) [hL : L.Normal] :
    ⁅A ⊔ L, B ⊔ L⁆ ≤ ⁅A, B⁆ ⊔ L := by
  have hk : (QuotientGroup.mk' L).ker = L := QuotientGroup.ker_mk' L
  have hLb : L.map (QuotientGroup.mk' L) = ⊥ := by
    rw [Subgroup.map_eq_bot_iff, hk]
  rw [← hk, ← Subgroup.map_le_map_iff, Subgroup.map_commutator, Subgroup.map_commutator,
    Subgroup.map_sup, Subgroup.map_sup, hk, hLb, sup_bot_eq, sup_bot_eq]

/-- A nonabelian chief factor is perfect: `M ≤ ⁅M, M⁆ ⊔ L`. -/
theorem le_commutator_sup {L M : Subgroup F} (hs : ChiefStep L M) (hna : ¬ ⁅M, M⁆ ≤ L) :
    M ≤ ⁅M, M⁆ ⊔ L := by
  have := hs.normL
  have := hs.normM
  rcases hs.min (⁅M, M⁆ ⊔ L) inferInstance le_sup_right
      (sup_le (Subgroup.commutator_le_left M M) hs.le) with h | h
  · exact absurd (le_sup_left.trans h.le) hna
  · exact h.ge

/-- Two subgroups of `M` that surject onto a nonabelian chief factor `M/L` have a commutator
that still surjects. -/
theorem le_commutator_of_surj {L M A B : Subgroup F} (hs : ChiefStep L M)
    (hna : ¬ ⁅M, M⁆ ≤ L) (hA : M ≤ A ⊔ L) (hB : M ≤ B ⊔ L) : M ≤ ⁅A, B⁆ ⊔ L := by
  have := hs.normL
  calc M ≤ ⁅M, M⁆ ⊔ L := le_commutator_sup hs hna
    _ ≤ ⁅A ⊔ L, B ⊔ L⁆ ⊔ L := sup_le_sup_right (Subgroup.commutator_mono hA hB) L
    _ ≤ (⁅A, B⁆ ⊔ L) ⊔ L := sup_le_sup_right (commutator_sup_le A B L) L
    _ = ⁅A, B⁆ ⊔ L := by rw [sup_assoc, sup_idem]

/-- Modular law: if `M ≤ L ⊔ K` with `K` normal and `L ≤ M`, then `M ≤ (M ⊓ K) ⊔ L`. -/
theorem le_inf_sup_of_le_sup {L M K : Subgroup F} [hK : K.Normal] (hLM : L ≤ M)
    (h : M ≤ L ⊔ K) : M ≤ (M ⊓ K) ⊔ L := by
  intro m hm
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (h hm)
  have hzM : z ∈ M := by
    have : y⁻¹ * (y * z) ∈ M := M.mul_mem (M.inv_mem (hLM hy)) hm
    simpa using this
  rw [sup_comm]
  exact Subgroup.mul_mem_sup hy ⟨hzM, hz⟩

/-- **Unmarked kernels.** If every `K i` (`i ∈ U`) is normal and unmarked (`M ≤ L ⊔ K i`) for
a nonabelian chief factor `M/L`, some normal `N ≤ M` lies in every `K i` and still surjects
onto `M/L`. -/
theorem exists_normal_le_unmarked {L M : Subgroup F} (hs : ChiefStep L M)
    (hna : ¬ ⁅M, M⁆ ≤ L) {ι : Type*} [DecidableEq ι] (K : ι → Subgroup F)
    (hK : ∀ i, (K i).Normal) (U : Finset ι) (hU : ∀ i ∈ U, M ≤ L ⊔ K i) :
    ∃ N : Subgroup F, N.Normal ∧ N ≤ M ∧ (∀ i ∈ U, N ≤ K i) ∧ M ≤ N ⊔ L := by
  have := hs.normL
  have := hs.normM
  induction U using Finset.induction_on with
  | empty => exact ⟨M, hs.normM, le_rfl, by simp, le_sup_left⟩
  | @insert j U hj ih =>
    obtain ⟨N, hN, hNM, hNK, hMN⟩ := ih (fun i hi => hU i (Finset.mem_insert_of_mem hi))
    have := hK j
    have hB : M ≤ (M ⊓ K j) ⊔ L := le_inf_sup_of_le_sup hs.le (hU j (Finset.mem_insert_self j U))
    refine ⟨⁅N, M ⊓ K j⁆, inferInstance,
      (Subgroup.commutator_le_left N _).trans hNM, ?_, le_commutator_of_surj hs hna hMN hB⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (Subgroup.commutator_le_right N _).trans inf_le_right
    · exact (Subgroup.commutator_le_left N _).trans (hNK i hi)

end Generic

section Lift

variable {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)} {v : α → Bool}

/-- The intersection of all orbit kernels: elements of `G` fixing every codeword of `vG`. -/
def codeKerAll (G : Subgroup (Perm α)) (v : α → Bool) : Subgroup G := ⨅ i, codeKer G v i

theorem codeKerAll_normal : (codeKerAll G v).Normal :=
  Subgroup.normal_iInf_normal (fun i => codeKer_normal i)

/-- **Step 2 of Theorem 3.** For a nonabelian chief factor `M/L` of `G` with `M ≰ L ⊔ W`
(`W` the kernel on `vG`), some `h ∈ G` moves `v` and lies in the kernel of every orbit
unmarked by `M/L`. -/
theorem exists_lift {L M : Subgroup G} (hs : ChiefStep L M) (hna : ¬ ⁅M, M⁆ ≤ L)
    (hW : ¬ M ≤ L ⊔ codeKerAll G v) :
    ∃ h : G, (∀ i, M ≤ L ⊔ codeKer G v i → h ∈ codeKer G v i) ∧
      v ∘ (h : Perm α) ≠ v := by
  classical
  have := hs.normL
  have := hs.normM
  have hWn := (codeKerAll_normal (G := G) (v := v))
  obtain ⟨N, hN, hNM, hNK, hMN⟩ := exists_normal_le_unmarked hs hna (codeKer G v)
    (fun i => codeKer_normal i) (Finset.univ.filter (fun i => M ≤ L ⊔ codeKer G v i))
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have hNL : ¬ N ≤ L := fun h => hs.ne (le_antisymm hs.le (hMN.trans (sup_le h le_rfl)))
  obtain ⟨f, hfN, hfL⟩ := SetLike.not_le_iff_exists.mp hNL
  have hMW : M ⊓ codeKerAll G v ≤ L := inf_le_of_marked hs hWn hW
  have hfW : f ∉ codeKerAll G v := fun h => hfL (hMW ⟨hNM hfN, h⟩)
  have : ∃ i, f ∉ codeKer G v i := by
    by_contra hc
    push_neg at hc
    exact hfW (Subgroup.mem_iInf.mpr hc)
  obtain ⟨i, hi⟩ := this
  have : ∃ g a : G, v ((g : Perm α) ((f : Perm α) ((a : Perm α) i))) ≠
      v ((g : Perm α) ((a : Perm α) i)) := by
    by_contra hc
    push_neg at hc
    exact hi hc
  obtain ⟨g, a, hga⟩ := this
  refine ⟨g * f * g⁻¹, fun i' hi' => hNK i' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩)
    (hN.conj_mem f hfN g), fun he => hga ?_⟩
  have := congrFun he ((g : Perm α) ((a : Perm α) i))
  simpa [Perm.mul_apply] using this

end Lift

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
