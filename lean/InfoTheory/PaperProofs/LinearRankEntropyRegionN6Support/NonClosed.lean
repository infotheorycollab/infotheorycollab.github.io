import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.Exact
import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.Extension

/-!
# The conic hull is not closed (Corollary 1)
-/

open Module

namespace InfoTheory.PaperProofs.LinearRankEntropyRegionN6

universe u v

open scoped NNReal

/-- **Parity obstruction** (Sun, arXiv:2612.07556v1, Lemma 3(b)). If `MT = T²M`, `T²𝒫 ⊆ 𝒫` and
`𝒫 ∩ T𝒫 = 0`, then `𝒫 = 0`. -/
theorem parity_zero {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (T M : W ≃ₗ[K] W) (P : Submodule K W) (hMT : M * T = T * T * M)
    (hP : (P.map (T : W →ₗ[K] W)).map (T : W →ₗ[K] W) ≤ P)
    (hPT : P ⊓ P.map (T : W →ₗ[K] W) = ⊥) : P = ⊥ := by
  let t : Module.End K W := (T : W →ₗ[K] W)
  -- conjugation by `M` sends `T` to `T²`
  let φ : Module.End K W ≃ₐ[K] Module.End K W := M.conjAlgEquiv K
  have hφ : φ t = t ^ 2 := by
    refine LinearMap.ext fun x => ?_
    have h := congrArg (fun f : W ≃ₗ[K] W => f (M.symm x)) hMT
    simp only [LinearEquiv.mul_apply, LinearEquiv.apply_symm_apply] at h
    simp only [φ, t, LinearEquiv.conjAlgEquiv_apply, pow_two]
    exact h
  have h1 : (Algebra.adjoin K {t}).map (φ : Module.End K W →ₐ[K] Module.End K W) =
      Algebra.adjoin K {t ^ 2} := by
    rw [AlgHom.map_adjoin, Set.image_singleton]
    congr 2
  have h2 : Algebra.adjoin K {t ^ 2} ≤ Algebra.adjoin K {t} :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2
      (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton K t) 2))
  have h3 : finrank K (Algebra.adjoin K {t ^ 2}) = finrank K (Algebra.adjoin K {t}) := by
    rw [← h1]
    exact (LinearEquiv.finrank_eq ((Algebra.adjoin K {t}).equivMapOfInjective _
      φ.injective).toLinearEquiv).symm
  have h4 : Algebra.adjoin K {t ^ 2} = Algebra.adjoin K {t} :=
    Subalgebra.eq_of_le_of_finrank_eq h2 h3
  have h5 : t ∈ Algebra.adjoin K {t ^ 2} := h4 ▸ Algebra.self_mem_adjoin_singleton K t
  -- every polynomial in `T²` preserves `𝒫`
  have h6 : ∀ f ∈ Algebra.adjoin K {t ^ 2}, ∀ x ∈ P, f x ∈ P := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.1 hy]
      intro x hx
      exact hP (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hx))
    | algebraMap r => intro x hx; exact P.smul_mem r hx
    | add f g _ _ hf hg => intro x hx; exact P.add_mem (hf x hx) (hg x hx)
    | mul f g _ _ hf hg => intro x hx; exact hf _ (hg x hx)
  refine (Submodule.eq_bot_iff P).2 fun x hx => ?_
  have h7 : T x ∈ P ⊓ P.map (T : W →ₗ[K] W) := ⟨h6 t h5 x hx, Submodule.mem_map_of_mem hx⟩
  rw [hPT] at h7
  exact T.map_eq_zero_iff.1 ((Submodule.mem_bot K).1 h7)

/-- A point of the conic hull at which a functional, nonnegative on all rank vectors, vanishes is
a conic combination of rank vectors at which it vanishes. -/
theorem mem_span_of_zero {Φ : FieldClass.{u}} {n : ℕ} (ψ : RankSpace n →ₗ[ℝ] ℝ)
    (hψ : ∀ x, IsRankVector Φ n x → 0 ≤ ψ x) {h : RankSpace n} (hh : h ∈ rankCone Φ n)
    (h0 : ψ h = 0) : h ∈ Submodule.span ℝ≥0 {x | IsRankVector Φ n x ∧ ψ x = 0} := by
  change h ∈ Submodule.span ℝ≥0 _ at hh
  induction hh using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨hy, h0⟩
  | zero => exact Submodule.zero_mem _
  | add a b ha hb iha ihb =>
    have h1 : 0 ≤ ψ a := nonneg_on_closedRankCone ψ hψ (rankCone_subset Φ n ha)
    have h2 : 0 ≤ ψ b := nonneg_on_closedRankCone ψ hψ (rankCone_subset Φ n hb)
    rw [map_add] at h0
    exact Submodule.add_mem _ (iha (by linarith)) (ihb (by linarith))
  | smul c a ha iha =>
    rw [NNReal.smul_def, map_smul, smul_eq_mul, mul_eq_zero] at h0
    rcases h0 with h0 | h0
    · have : c = 0 := by exact_mod_cast h0
      rw [this, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ c (iha h0)

/-- A rank vector on the face with `v = 0` has `P = 0`. -/
theorem fP_eq_zero_of_rankVector {Φ : FieldClass.{u}} {h : RankSpace 10}
    (hr : IsRankVector Φ 10 h) (hf : h ∈ face10 Φ) (hv : fv h = 0) : fP h = 0 := by
  obtain ⟨K, _, W, _, _, _, V, hK, rfl⟩ := hr
  obtain ⟨⟨-, d0, d1, d2⟩, b1, b2, b3, b4, bc, be⟩ := hf
  obtain ⟨-, -, V', hV', hd⟩ := repair_full V
  rw [B3_eq_zero d0 d1 d2] at hd
  have hVV : V = V' := by
    funext i
    refine eq_of_sdist_eq_zero (le_antisymm ?_ (sdist_nonneg _ _))
    exact (Finset.single_le_sum (fun j _ => sdist_nonneg (V j) (V' j)) (Finset.mem_univ i)).trans hd
  subst hVV
  obtain ⟨W', _, _, _, T, U, M, X, Y, P, S, he⟩ := hV'.rankVec_eq
  rw [he] at b1 b2 b3 b4 bc be hv ⊢
  obtain ⟨k1, k2⟩ := defect_bounds T U M X Y P S
  simp only [jF, kF, gF, LinearMap.add_apply, LinearMap.smul_apply, b1, b2, b3, b4, hv,
    smul_zero, add_zero] at k1 k2
  have hB : Config.defB ⟨T, M, S, P⟩ = 0 := le_antisymm k1 (Config.defB_nonneg _)
  have hD : Config.defD ⟨T, M, S, P⟩ = 0 := le_antisymm k2 (Config.defD_nonneg _)
  have zero {U : Submodule K W'} (h : rdim U = 0) : U = ⊥ := by
    apply Submodule.finrank_eq_zero.1
    unfold rdim at h; exact_mod_cast h
  have hMT : M * T = T * T * M := by
    have h1 := LinearMap.range_eq_bot.1 (zero hB)
    ext x
    have h2 := LinearMap.congr_fun h1 x
    exact sub_eq_zero.1 h2
  have hP : (P.map (T : W' →ₗ[K] W')).map (T : W' →ₗ[K] W') ≤ P := by
    have h1 : sdist P (P ⊔ (P.map (T : W' →ₗ[K] W')).map (T : W' →ₗ[K] W')) = 0 := by
      rw [sdist_of_le le_sup_left]; exact hD
    rw [eq_of_sdist_eq_zero h1]
    exact le_trans (Submodule.map_mono (Submodule.map_mono (le_of_eq (eq_of_sdist_eq_zero h1).symm)))
      le_sup_right
  have hPT : P ⊓ P.map (T : W' →ₗ[K] W') = ⊥ := by
    rw [fe_packed] at be; exact zero be
  rw [fP_packed, parity_zero T M P hMT hP hPT, rdim_bot]

/-- **Corollary 1, first part.** No point of the face with `P > 0` and `v = 0` is a finite conic
combination of rank vectors. -/
theorem not_mem_rankCone {Φ : FieldClass.{u}} {h : RankSpace 10} (hf : h ∈ face10 Φ)
    (hP : 0 < fP h) (hv : fv h = 0) : h ∉ rankCone Φ 10 := by
  intro hh
  obtain ⟨ψ, hψ, hψ'⟩ := face10_exposed Φ
  have hvn {x : RankSpace 10} (hx : x ∈ closedRankCone Φ 10) := transfer (Φ := Φ) fv
    (fun K _ W _ _ _ T U M X Y P S _ => fv_packed_nonneg _ _ _ _ _ _ _) hx
  have hψh : ψ h = 0 := by rw [hψ'] at hf; exact hf.2
  have hB : B3 h = 0 := B3_eq_zero hf.1.2.1 hf.1.2.2.1 hf.1.2.2.2
  have h1 := mem_span_of_zero (Φ := Φ) (ψ + (fv + l1norm fv • B3)) (fun x hx => by
    have hx' := rankCone_subset Φ 10 hx.mem_rankCone
    have h2 := hψ x hx'
    have h3 := hvn hx'
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith) hh (by simp [hψh, hv, hB])
  have h2 : fP h = 0 := by
    clear hf hP hv hh hψh hB
    induction h1 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨hx, h0⟩ := hx
      have hx' := rankCone_subset Φ 10 hx.mem_rankCone
      have h2 := hψ x hx'
      have h3 := hvn hx'
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h0
      have h4 : ψ x = 0 := by linarith
      have h5 : x ∈ face10 Φ := by rw [hψ']; exact ⟨hx', h4⟩
      have h6 : B3 x = 0 := B3_eq_zero h5.1.2.1 h5.1.2.2.1 h5.1.2.2.2
      exact fP_eq_zero_of_rankVector hx h5 (by rw [h4, h6] at h0; linarith)
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [NNReal.smul_def, map_smul, ha, smul_zero]
  linarith

/-- **Corollary 1, second part.** For every nonempty collection of fields and every `n ≥ 10` the
conic hull of the rank vectors is not closed: it is strictly smaller than its closure. -/
theorem rankCone_not_closed {Φ : FieldClass.{u}} (hΦ : Φ.Nonempty) {n : ℕ} (hn : 10 ≤ n) :
    rankCone Φ n ⊂ closedRankCone Φ n ∧ ¬ IsClosed (rankCone Φ n) := by
  obtain ⟨K, _, hK⟩ := hΦ
  obtain ⟨h, hh, he⟩ := ray_q0 (Φ := Φ) hK
  rw [piF_apply] at he
  have e1 : fP h = 1 := congrFun he 1
  have e4 : fv h = 0 := congrFun he 4
  have h1 := not_mem_rankCone hh (by rw [e1]; norm_num) e4
  have h2 : zeroExt hn h ∈ closedRankCone Φ n := (zeroExt_mem_closed_iff hn).2 hh.1.1
  have h3 : zeroExt hn h ∉ rankCone Φ n := fun h' => h1 ((zeroExt_mem_cone_iff hn).1 h')
  refine ⟨⟨rankCone_subset Φ n, fun h' => h3 (h' h2)⟩, fun hc => h3 ?_⟩
  rwa [closedRankCone, hc.closure_eq] at h2

end InfoTheory.PaperProofs.LinearRankEntropyRegionN6
