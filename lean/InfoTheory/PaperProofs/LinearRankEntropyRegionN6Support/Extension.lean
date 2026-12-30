import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.Basic

/-!
# Zero extension and restriction between linear rank cones with different numbers of subspaces
-/

open Module

namespace InfoTheory.PaperProofs.LinearRankEntropyRegionN6

universe u v

open scoped NNReal

variable {k n : ℕ} (hkn : k ≤ n)

/-- Zero extension `(ι h)(S) = h(S ∩ [k])`. -/
def zeroExt : RankSpace k →ₗ[ℝ] RankSpace n :=
  LinearMap.funLeft ℝ ℝ fun S : Finset (Fin n) => Finset.univ.filter fun i => Fin.castLE hkn i ∈ S

/-- Restriction to the first `k` labels. -/
def restr : RankSpace n →ₗ[ℝ] RankSpace k :=
  LinearMap.funLeft ℝ ℝ fun S : Finset (Fin k) => S.map (Fin.castLEEmb hkn)

theorem restr_zeroExt (h : RankSpace k) : restr hkn (zeroExt hkn h) = h := by
  funext S
  change h _ = h S
  congr 1
  ext i; simp

section

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]

theorem restr_rankVec (V : Fin n → Submodule K W) :
    restr hkn (rankVec V) = rankVec fun i => V (Fin.castLE hkn i) := by
  funext S
  change rankVec V (S.map (Fin.castLEEmb hkn)) = _
  rw [rankVec_apply, Finset.sup_map]; rfl

theorem zeroExt_rankVec (V : Fin k → Submodule K W) :
    zeroExt hkn (rankVec V) = rankVec fun i : Fin n => if h : i.1 < k then V ⟨i, h⟩ else ⊥ := by
  funext S
  change rankVec V (Finset.univ.filter fun i => Fin.castLE hkn i ∈ S) = _
  rw [rankVec_apply, rankVec_apply]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun i hi => ?_
    have hi' : Fin.castLE hkn i ∈ S := by simpa using hi
    refine le_trans ?_ (Finset.le_sup
      (f := fun i : Fin n => if h : i.1 < k then V ⟨i, h⟩ else ⊥) hi')
    simp
  · refine Finset.sup_le fun i hi => ?_
    by_cases h : i.1 < k
    · rw [dif_pos h]
      exact Finset.le_sup (f := V) (by simpa using hi)
    · rw [dif_neg h]; exact bot_le

end

/-- A linear map that sends rank vectors to rank vectors maps the conic hulls and their closures
into each other. -/
theorem map_mem_rankCone {Φ : FieldClass.{u}} {n k : ℕ} (f : RankSpace n →ₗ[ℝ] RankSpace k)
    (hf : ∀ h, IsRankVector Φ n h → IsRankVector Φ k (f h)) {h : RankSpace n}
    (hh : h ∈ rankCone Φ n) : f h ∈ rankCone Φ k := by
  change h ∈ Submodule.span ℝ≥0 _ at hh
  induction hh using Submodule.span_induction with
  | mem y hy => exact (hf y hy).mem_rankCone
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have : f (c • a) = c • f a := by rw [NNReal.smul_def, map_smul, NNReal.smul_def]
    rw [this]; exact Submodule.smul_mem _ c ha

theorem map_mem_closedRankCone {Φ : FieldClass.{u}} {n k : ℕ} (f : RankSpace n →ₗ[ℝ] RankSpace k)
    (hf : ∀ h, IsRankVector Φ n h → IsRankVector Φ k (f h)) {h : RankSpace n}
    (hh : h ∈ closedRankCone Φ n) : f h ∈ closedRankCone Φ k :=
  map_mem_closure f.continuous_of_finiteDimensional hh fun _ ha => map_mem_rankCone f hf ha

theorem isRankVector_restr {Φ : FieldClass.{u}} {h : RankSpace n} (hh : IsRankVector Φ n h) :
    IsRankVector Φ k (restr hkn h) := by
  obtain ⟨K, _, W, _, _, _, V, hK, rfl⟩ := hh
  rw [restr_rankVec]; exact isRankVector_rankVec hK _

theorem isRankVector_zeroExt {Φ : FieldClass.{u}} {h : RankSpace k} (hh : IsRankVector Φ k h) :
    IsRankVector Φ n (zeroExt hkn h) := by
  obtain ⟨K, _, W, _, _, _, V, hK, rfl⟩ := hh
  rw [zeroExt_rankVec]; exact isRankVector_rankVec hK _

/-- `ι⁻¹(C_n(Φ)) = C_k(Φ)`. -/
theorem zeroExt_mem_closed_iff {Φ : FieldClass.{u}} {h : RankSpace k} :
    zeroExt hkn h ∈ closedRankCone Φ n ↔ h ∈ closedRankCone Φ k := by
  constructor
  · intro hh
    have := map_mem_closedRankCone (restr hkn) (fun _ => isRankVector_restr hkn) hh
    rwa [restr_zeroExt] at this
  · exact map_mem_closedRankCone (zeroExt hkn) fun _ => isRankVector_zeroExt hkn

/-- `ι⁻¹(cone 𝓡_n(Φ)) = cone 𝓡_k(Φ)`. -/
theorem zeroExt_mem_cone_iff {Φ : FieldClass.{u}} {h : RankSpace k} :
    zeroExt hkn h ∈ rankCone Φ n ↔ h ∈ rankCone Φ k := by
  constructor
  · intro hh
    have := map_mem_rankCone (restr hkn) (fun _ => isRankVector_restr hkn) hh
    rwa [restr_zeroExt] at this
  · exact map_mem_rankCone (zeroExt hkn) fun _ => isRankVector_zeroExt hkn

end InfoTheory.PaperProofs.LinearRankEntropyRegionN6
