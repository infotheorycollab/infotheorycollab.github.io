import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.Inclusion

/-!
# The projected face is a closed convex cone (Lemma 3)
-/

open Module Filter Topology

namespace InfoTheory.PaperProofs.LinearRankEntropyRegionN6

universe u v

/-- On the face every coordinate lies between `0` and `4 D`. -/
theorem face_bounds {Φ : FieldClass.{u}} {h : RankSpace 10} (hh : h ∈ face10 Φ)
    (S : Finset (Fin 10)) : 0 ≤ h S ∧ h S ≤ 4 * fD h := by
  have a1 := transfer_face (ev S) (fun K _ W _ _ _ T U M X Y P S' _ => by
    rw [ev_apply, rankVec_apply]; exact rdim_nonneg _) hh.1
  have a2 := transfer_face ((4 : ℝ) • fD - ev S) (fun K _ W _ _ _ T U M X Y P S' _ => by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, fD_packed, ev_apply, rankVec_apply,
      smul_eq_mul, sub_nonneg]
    refine (rdim_le_finrank _).trans (le_of_eq ?_)
    rw [Module.finrank_pi_fintype]; simp) hh.1
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ev_apply] at a1 a2
  exact ⟨a1, by linarith⟩

theorem isClosed_face10 (Φ : FieldClass.{u}) : IsClosed (face10 Φ) := by
  have key (f : RankSpace 10 →ₗ[ℝ] ℝ) : IsClosed {h | f h = 0} :=
    isClosed_eq f.continuous_of_finiteDimensional continuous_const
  have : face10 Φ = closedRankCone Φ 10 ∩ {h | deltaF h = 0} ∩ {h | etaF h = 0} ∩
      {h | thetaF h = 0} ∩ {h | r1 h = 0} ∩ {h | r2 h = 0} ∩ {h | r3 h = 0} ∩ {h | r4 h = 0} ∩
      {h | fc h = 0} ∩ {h | fe h = 0} := by
    ext h; simp only [face10, faceFmt, Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto
  rw [this]
  exact ((((((((((isClosed_closedRankCone Φ 10).inter (key _)).inter (key _)).inter (key _)).inter
    (key _)).inter (key _)).inter (key _)).inter (key _)).inter (key _)).inter (key _))

/-- A sequence in the face with bounded `D` has a subsequence converging in the face. -/
theorem exists_limit {Φ : FieldClass.{u}} (h : ℕ → RankSpace 10) (hh : ∀ t, h t ∈ face10 Φ)
    (M : ℝ) (hM : ∀ t, fD (h t) ≤ M) :
    ∃ x ∈ face10 Φ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (h ∘ φ) atTop (𝓝 x) := by
  have hc : IsCompact (Set.Icc (0 : RankSpace 10) fun _ => 4 * M) := isCompact_Icc
  obtain ⟨x, -, φ, hφ, hx⟩ := hc.tendsto_subseq fun t =>
    ⟨fun S => (face_bounds (hh t) S).1,
      fun S => (face_bounds (hh t) S).2.trans (by have := hM t; simp only; linarith)⟩
  exact ⟨x, (isClosed_face10 Φ).mem_of_tendsto hx (Eventually.of_forall fun t => hh (φ t)), φ, hφ, hx⟩

/-- **Lemma 3.** `π(𝓕₁₀(Φ))` is closed. -/
theorem isClosed_image_face (Φ : FieldClass.{u}) : IsClosed (piF '' face10 Φ) := by
  refine isClosed_of_closure_subset fun y hy => ?_
  obtain ⟨z, hz, hzy⟩ := mem_closure_iff_seq_limit.1 hy
  choose h hh he using hz
  have h0 : Tendsto (fun t => fD (h t)) atTop (𝓝 (y 0)) := by
    have := (tendsto_pi_nhds.1 hzy) 0
    refine this.congr fun t => ?_
    rw [← he t, piF_apply]; rfl
  obtain ⟨M, hM⟩ := h0.bddAbove_range
  obtain ⟨x, hx, φ, hφ, hlim⟩ := exists_limit h hh M fun t => hM ⟨t, rfl⟩
  refine ⟨x, hx, ?_⟩
  have h1 := (piF.continuous_of_finiteDimensional.tendsto x).comp hlim
  have h2 := hzy.comp hφ.tendsto_atTop
  exact tendsto_nhds_unique (h1.congr fun t => he (φ t)) h2

end InfoTheory.PaperProofs.LinearRankEntropyRegionN6
