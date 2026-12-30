import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.ProbHelpers
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Crossing Identities, Rank-≤ 1 Equivalence (Theorem 2(3)), and `W_K` Mutual Information

Proves:
1. Eq. (4) crossing identities under product input `p × q`:
   - `I(X₁; Y | X₂) - I(X₁; Y) = I(X₁; X₂ | Y)`
   - `I(X₂; Y | X₁) - I(X₂; Y) = I(X₁; X₂ | Y)`
   - `I(X₁, X₂; Y) - I(X₁; Y) - I(X₂; Y) = I(X₁; X₂ | Y)`
2. Theorem 2(3) rank-≤ 1 equivalence:
   `Δ(W) = 0 ↔ ∀ y, HasRankLeOneSlice W y ↔ ∀ y, Matrix.rank (M_y) ≤ 1`.
3. `W_K` rank-≤ 1 output slices, mutual information identities (eq. (14)),
   and `r_async(W_K) = 1 + log2(K) / 4` (eq. (15)).
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-! ### Crossing Identities (Eq. (4)) -/

private lemma mac_joint_map_swap_entropy (W : MACChannel X₁ X₂ Y)
    (p : ProbDist X₁) (q : ProbDist X₂) :
    let J := W.joint (p.prod q)
    shannonEntropy (J.map (fun t => (t.1.1, t.2, t.1.2))) = shannonEntropy J ∧
    shannonEntropy (J.map (fun t => (t.1.2, t.2, t.1.1))) = shannonEntropy J ∧
    shannonEntropy (J.map (fun t => (t.1.1, t.1.2, t.2))) = shannonEntropy J := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · let e : ((X₁ × X₂) × Y) ≃ (X₁ × Y × X₂) :=
      { toFun := fun t => (t.1.1, t.2, t.1.2)
        invFun := fun t => ((t.1, t.2.2), t.2.1)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    exact shannonEntropy_map_equiv e _
  · let e : ((X₁ × X₂) × Y) ≃ (X₂ × Y × X₁) :=
      { toFun := fun t => (t.1.2, t.2, t.1.1)
        invFun := fun t => ((t.2.2, t.1), t.2.1)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    exact shannonEntropy_map_equiv e _
  · let e : ((X₁ × X₂) × Y) ≃ (X₁ × X₂ × Y) :=
      { toFun := fun t => (t.1.1, t.1.2, t.2)
        invFun := fun t => ((t.1, t.2.1), t.2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    exact shannonEntropy_map_equiv e _

/-- Crossing-pair mutual information identities (eq. (4)) for independent inputs `(X₁, X₂) ~ p × q`. -/
theorem crossing_identities (W : MACChannel X₁ X₂ Y) (p : ProbDist X₁) (q : ProbDist X₂) :
    let J := W.joint (p.prod q)
    let I₁ := mutualInfo (J.map (fun t => (t.1.1, t.2)))
    let I₂ := mutualInfo (J.map (fun t => (t.1.2, t.2)))
    macF_S W .s1 p q - I₁ = macCondDep W p q ∧
    macF_S W .s2 p q - I₂ = macCondDep W p q ∧
    macF_S W .s12 p q - I₁ - I₂ = macCondDep W p q := by
  dsimp only [macF_S, macCondDep, condMutualInfo, mutualInfo]
  have ⟨hJ1, hJ2, hJ3⟩ := mac_joint_map_swap_entropy W p q
  have hfst : (W.joint (p.prod q)).fst = p.prod q := dmc_joint_fst W (p.prod q)
  have h12 : shannonEntropy (W.joint (p.prod q)).fst = shannonEntropy p + shannonEntropy q := by
    rw [hfst, shannonEntropy_prod]
  -- Simplify all mapped marginals
  have hm_x1x2 : ((W.joint (p.prod q)).map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.1, t.2.2)) =
      p.prod q := by
    rw [map_comp_eq]
    have : (fun t : (X₁ × X₂) × Y => (t.1.1, t.1.2)) = Prod.fst := rfl
    rw [show (fun x => (x.1, x.2.2)) ∘ (fun t : (X₁ × X₂) × Y => (t.1.1, t.2, t.1.2)) = Prod.fst from rfl,
      probDist_map_fst, hfst]
  have hm_x2x1 : ((W.joint (p.prod q)).map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => (t.1, t.2.2)) =
      (p.prod q).map Prod.swap := by
    rw [map_comp_eq]
    rw [show (fun x => (x.1, x.2.2)) ∘ (fun t : (X₁ × X₂) × Y => (t.1.2, t.2, t.1.1)) =
      Prod.swap ∘ Prod.fst from rfl, ← map_comp_eq, probDist_map_fst, hfst]
  have hm_x2 : ((W.joint (p.prod q)).map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => t.2.2) = q := by
    rw [map_comp_eq]
    rw [show (fun x : X₁ × Y × X₂ => x.2.2) ∘ (fun t : (X₁ × X₂) × Y => (t.1.1, t.2, t.1.2)) =
      Prod.snd ∘ Prod.fst from rfl, ← map_comp_eq, probDist_map_fst, hfst, probDist_map_snd, probDist_prod_snd]
  have hm_x1 : ((W.joint (p.prod q)).map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => t.2.2) = p := by
    rw [map_comp_eq]
    rw [show (fun x : X₂ × Y × X₁ => x.2.2) ∘ (fun t : (X₁ × X₂) × Y => (t.1.2, t.2, t.1.1)) =
      Prod.fst ∘ Prod.fst from rfl, ← map_comp_eq, probDist_map_fst, probDist_map_fst, hfst, probDist_prod_fst]
  have hm_y1 : ((W.joint (p.prod q)).map (fun t => (t.1.1, t.2))).fst = p := by
    rw [← probDist_map_fst, map_comp_eq]
    rw [show Prod.fst ∘ (fun t : (X₁ × X₂) × Y => (t.1.1, t.2)) = Prod.fst ∘ Prod.fst from rfl,
      ← map_comp_eq, probDist_map_fst, probDist_map_fst, hfst, probDist_prod_fst]
  have hm_y2 : ((W.joint (p.prod q)).map (fun t => (t.1.2, t.2))).fst = q := by
    rw [← probDist_map_fst, map_comp_eq]
    rw [show Prod.fst ∘ (fun t : (X₁ × X₂) × Y => (t.1.2, t.2)) = Prod.snd ∘ Prod.fst from rfl,
      ← map_comp_eq, probDist_map_fst, hfst, probDist_map_snd, probDist_prod_snd]
  have hm_ysnd1 : ((W.joint (p.prod q)).map (fun t => (t.1.1, t.2))).snd = (W.joint (p.prod q)).snd := by
    rw [← probDist_map_snd, map_comp_eq]; exact probDist_map_snd _
  have hm_ysnd2 : ((W.joint (p.prod q)).map (fun t => (t.1.2, t.2))).snd = (W.joint (p.prod q)).snd := by
    rw [← probDist_map_snd, map_comp_eq]; exact probDist_map_snd _
  have hm_z : ((W.joint (p.prod q)).map (fun t => (t.1.1, t.1.2, t.2))).map (fun t => t.2.2) =
      (W.joint (p.prod q)).snd := by
    rw [map_comp_eq]; exact probDist_map_snd _
  have hm_x1y : ((W.joint (p.prod q)).map (fun t => (t.1.1, t.1.2, t.2))).map (fun t => (t.1, t.2.2)) =
      (W.joint (p.prod q)).map (fun t => (t.1.1, t.2)) := by
    rw [map_comp_eq]; rfl
  have hm_x2y : ((W.joint (p.prod q)).map (fun t => (t.1.1, t.1.2, t.2))).map (fun t => (t.2.1, t.2.2)) =
      (W.joint (p.prod q)).map (fun t => (t.1.2, t.2)) := by
    rw [map_comp_eq]; rfl
  have hm_yx2 : ((W.joint (p.prod q)).map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2)) =
      ((W.joint (p.prod q)).map (fun t => (t.1.2, t.2))).map Prod.swap := by
    rw [map_comp_eq, map_comp_eq]; rfl
  have hm_yx1 : ((W.joint (p.prod q)).map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => (t.2.1, t.2.2)) =
      ((W.joint (p.prod q)).map (fun t => (t.1.1, t.2))).map Prod.swap := by
    rw [map_comp_eq, map_comp_eq]; rfl
  rw [hJ1, hJ2, hJ3, hm_x1x2, hm_x2x1, hm_x2, hm_x1, hm_y1, hm_y2, hm_ysnd1, hm_ysnd2,
      hm_z, hm_x1y, hm_x2y, hm_yx2, hm_yx1,
      shannonEntropy_swap, shannonEntropy_swap, shannonEntropy_swap,
      shannonEntropy_prod, h12]
  refine ⟨by ring, by ring, by ring⟩

/-! ### Nonnegativity and Upper Bound on `Δ(W)` -/

theorem macCondDep_nonneg (W : MACChannel X₁ X₂ Y) (p : ProbDist X₁) (q : ProbDist X₂) :
    0 ≤ macCondDep W p q :=
  condMutualInfo_nonneg _

theorem macCondDep_le_log2_card [Nonempty X₁] (W : MACChannel X₁ X₂ Y)
    (p : ProbDist X₁) (q : ProbDist X₂) :
    macCondDep W p q ≤ log2 (Fintype.card X₁ : ℝ) := by
  have h1 := (crossing_identities W p q).1
  have hI1_nonneg : 0 ≤ mutualInfo ((W.joint (p.prod q)).map (fun t => (t.1.1, t.2))) :=
    mutualInfo_nonneg _
  have hf1_le : macF_S W .s1 p q ≤ log2 (Fintype.card X₁ : ℝ) := by
    dsimp only [macF_S, condMutualInfo]
    have hsub : shannonEntropy ((W.joint (p.prod q)).map (fun t => (t.1.1, t.2, t.1.2))) ≥
        shannonEntropy (((W.joint (p.prod q)).map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2))) :=
      shannonEntropy_map_le _ _
    have hprod : shannonEntropy (((W.joint (p.prod q)).map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.1, t.2.2))) -
        shannonEntropy (((W.joint (p.prod q)).map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => t.2.2)) =
        shannonEntropy p := by
      have hm1 : ((W.joint (p.prod q)).map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.1, t.2.2)) = p.prod q := by
        rw [map_comp_eq]
        rw [show (fun x => (x.1, x.2.2)) ∘ (fun t : (X₁ × X₂) × Y => (t.1.1, t.2, t.1.2)) = Prod.fst from rfl,
          probDist_map_fst, dmc_joint_fst]
      have hm2 : ((W.joint (p.prod q)).map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => t.2.2) = q := by
        rw [map_comp_eq]
        rw [show (fun x : X₁ × Y × X₂ => x.2.2) ∘ (fun t : (X₁ × X₂) × Y => (t.1.1, t.2, t.1.2)) =
          Prod.snd ∘ Prod.fst from rfl, ← map_comp_eq, probDist_map_fst, dmc_joint_fst,
          probDist_map_snd, probDist_prod_snd]
      rw [hm1, hm2, shannonEntropy_prod]; ring
    have hp_le : shannonEntropy p ≤ log2 (Fintype.card X₁ : ℝ) := shannonEntropy_le_log2_card p
    linarith
  linarith

theorem condDepParam_nonneg [Nonempty X₁] [Nonempty X₂] (W : MACChannel X₁ X₂ Y) :
    0 ≤ condDepParam W := by
  unfold condDepParam
  have hbdd : BddAbove { r : ℝ | ∃ (p : ProbDist X₁) (q : ProbDist X₂), r = macCondDep W p q } :=
    ⟨log2 (Fintype.card X₁ : ℝ), by rintro _ ⟨p, q, rfl⟩; exact macCondDep_le_log2_card W p q⟩
  exact le_trans (macCondDep_nonneg W ProbDist.uniform ProbDist.uniform)
    (le_csSup hbdd ⟨ProbDist.uniform, ProbDist.uniform, rfl⟩)

theorem macCondDep_le_condDepParam [Nonempty X₁] [Nonempty X₂] (W : MACChannel X₁ X₂ Y)
    (p : ProbDist X₁) (q : ProbDist X₂) :
    macCondDep W p q ≤ condDepParam W := by
  unfold condDepParam
  have hbdd : BddAbove { r : ℝ | ∃ (p : ProbDist X₁) (q : ProbDist X₂), r = macCondDep W p q } :=
    ⟨log2 (Fintype.card X₁ : ℝ), by rintro _ ⟨p', q', rfl⟩; exact macCondDep_le_log2_card W p' q'⟩
  exact le_csSup hbdd ⟨p, q, rfl⟩

/-! ### Rank-≤ 1 Equivalence (Theorem 2(3)) -/

/-- Every output slice `M_y = [W(y | x₁, x₂)]` factors as a nonnegative outer product `u_y(x₁) v_y(x₂)`. -/
def HasRankLeOneSlices (W : MACChannel X₁ X₂ Y) : Prop :=
  ∀ y : Y, ∃ (u : X₁ → ℝ) (v : X₂ → ℝ),
    (∀ x₁, 0 ≤ u x₁) ∧ (∀ x₂, 0 ≤ v x₂) ∧
    ∀ x₁ x₂, W.trans (x₁, x₂) y = u x₁ * v x₂

/-- Output slice matrix `M_y(x₁, x₂) = W(y | x₁, x₂)`. -/
def outputSliceMatrix (W : MACChannel X₁ X₂ Y) (y : Y) : Matrix X₁ X₂ ℝ :=
  fun x₁ x₂ => W.trans (x₁, x₂) y

/-- Nonnegative outer-product factorization is equivalent to `Matrix.rank (M_y) ≤ 1`. -/
theorem hasRankLeOneSlices_iff_matrix_rank [DecidableEq X₁] [DecidableEq X₂]
    (W : MACChannel X₁ X₂ Y) :
    HasRankLeOneSlices W ↔ ∀ y : Y, (outputSliceMatrix W y).rank ≤ 1 := by
  constructor
  · intro h y
    obtain ⟨u, v, _, _, huv⟩ := h y
    have hM : outputSliceMatrix W y = Matrix.vecMulVec u v := by
      ext x₁ x₂; exact huv x₁ x₂
    rw [hM]
    -- The range of `mulVecLin (vecMulVec u v)` is contained in `Submodule.span ℝ {u}`.
    have hle : LinearMap.range (Matrix.mulVecLin (Matrix.vecMulVec u v)) ≤
        Submodule.span ℝ ({u} : Set (X₁ → ℝ)) := by
      rintro w ⟨x, rfl⟩
      have hvec : Matrix.mulVecLin (Matrix.vecMulVec u v) x = (dotProduct v x) • u := by
        ext x₁
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.vecMulVec_apply,
          dotProduct, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₂ _ => by ring
      rw [hvec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    calc (Matrix.vecMulVec u v).rank
        = Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (Matrix.vecMulVec u v))) := rfl
      _ ≤ Module.finrank ℝ (Submodule.span ℝ ({u} : Set (X₁ → ℝ))) :=
          Submodule.finrank_mono hle
      _ ≤ 1 := by
          by_cases hu : u = 0
          · subst hu
            have hbot : Submodule.span ℝ ({(0 : X₁ → ℝ)} : Set (X₁ → ℝ)) = ⊥ := by simp
            rw [hbot]; simp
          · exact le_of_eq (finrank_span_singleton hu)
  · intro h y
    by_cases hzero : ∀ x₁ x₂, W.trans (x₁, x₂) y = 0
    · exact ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ => le_rfl, fun x₁ x₂ => by simp [hzero]⟩
    · push_neg at hzero
      obtain ⟨x₁₀, x₂₀, hne⟩ := hzero
      have hpos : 0 < W.trans (x₁₀, x₂₀) y := lt_of_le_of_ne (W.nonneg _ _) (Ne.symm hne)
      refine ⟨fun x₁ => W.trans (x₁, x₂₀) y,
              fun x₂ => W.trans (x₁₀, x₂) y / W.trans (x₁₀, x₂₀) y,
              fun x₁ => W.nonneg _ _,
              fun x₂ => div_nonneg (W.nonneg _ _) hpos.le,
              ?_⟩
      intro x₁ x₂
      let M := outputSliceMatrix W y
      let c0 : X₁ → ℝ := fun a => M a x₂₀
      let c : X₁ → ℝ := fun a => M a x₂
      have hc0_mem : c0 ∈ LinearMap.range (Matrix.mulVecLin M) :=
        ⟨Pi.single x₂₀ 1, by
          ext a; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, c0]
          rw [Finset.sum_eq_single x₂₀]
          · simp
          · intro b _ hb; simp [Pi.single_eq_of_ne hb]
          · intro h; exact absurd (Finset.mem_univ _) h⟩
      have hc_mem : c ∈ LinearMap.range (Matrix.mulVecLin M) :=
        ⟨Pi.single x₂ 1, by
          ext a; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, c]
          rw [Finset.sum_eq_single x₂]
          · simp
          · intro b _ hb; simp [Pi.single_eq_of_ne hb]
          · intro h; exact absurd (Finset.mem_univ _) h⟩
      have hc0_ne : c0 ≠ 0 := by
        intro h0; exact hne (congrFun h0 x₁₀)
      have hspan_le : Submodule.span ℝ ({c0} : Set (X₁ → ℝ)) ≤ LinearMap.range (Matrix.mulVecLin M) :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hc0_mem)
      have hfin_span : Module.finrank ℝ (Submodule.span ℝ ({c0} : Set (X₁ → ℝ))) = 1 :=
        finrank_span_singleton hc0_ne
      have hfin_eq : Module.finrank ℝ (Submodule.span ℝ ({c0} : Set (X₁ → ℝ))) =
          Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin M)) :=
        le_antisymm (Submodule.finrank_mono hspan_le) (by rw [hfin_span]; exact h y)
      have hspan_eq : Submodule.span ℝ ({c0} : Set (X₁ → ℝ)) = LinearMap.range (Matrix.mulVecLin M) :=
        Submodule.eq_of_le_of_finrank_eq hspan_le hfin_eq
      rw [← hspan_eq, Submodule.mem_span_singleton] at hc_mem
      obtain ⟨lam, hlam⟩ := hc_mem
      have hlam_val : lam * M x₁₀ x₂₀ = M x₁₀ x₂ := by
        have := congrFun hlam x₁₀
        simpa [c0, c, smul_eq_mul] using this
      have hlam_eq : lam = M x₁₀ x₂ / M x₁₀ x₂₀ := eq_div_of_mul_eq hpos.ne' hlam_val
      have h_at : M x₁ x₂ = lam * M x₁ x₂₀ := by
        have := congrFun hlam x₁
        simpa [c0, c, smul_eq_mul] using this.symm
      rw [show W.trans (x₁, x₂) y = M x₁ x₂ from rfl, h_at, hlam_eq]
      change (W.trans (x₁₀, x₂) y / W.trans (x₁₀, x₂₀) y) * W.trans (x₁, x₂₀) y =
        W.trans (x₁, x₂₀) y * (W.trans (x₁₀, x₂) y / W.trans (x₁₀, x₂₀) y)
      ring

/-- Helper: pmf of `J.map (fun t => (t.1.1, t.1.2, t.2))` is `p x₁ * q x₂ * W(y | x₁, x₂)`. -/
private lemma macJoint3_pmf (W : MACChannel X₁ X₂ Y) (p : ProbDist X₁) (q : ProbDist X₂)
    (x₁ : X₁) (x₂ : X₂) (y : Y) :
    ((W.joint (p.prod q)).map (fun t => (t.1.1, t.1.2, t.2))).pmf (x₁, x₂, y) =
      p.pmf x₁ * q.pmf x₂ * W.trans (x₁, x₂) y := by
  classical
  simp only [ProbDist.map, DMC.joint, ProbDist.prod]
  rw [Finset.sum_eq_single ((x₁, x₂), y)]
  · simp
  · intro b _ hb
    split_ifs with h
    · exfalso; apply hb
      rcases b with ⟨⟨b₁, b₂⟩, by_⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Theorem 2(3), algebraic core: `Δ(W) = 0 ↔ HasRankLeOneSlices W`. -/
theorem condDepParam_eq_zero_iff_rank_le_one [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) :
    condDepParam W = 0 ↔ HasRankLeOneSlices W := by
  constructor
  · intro hΔ y
    -- Evaluate at strictly positive uniform distributions `p = Unif(X₁), q = Unif(X₂)`.
    let p : ProbDist X₁ := ProbDist.uniform
    let q : ProbDist X₂ := ProbDist.uniform
    have h0 : macCondDep W p q = 0 :=
      le_antisymm (hΔ ▸ macCondDep_le_condDepParam W p q) (macCondDep_nonneg W p q)
    dsimp only [macCondDep] at h0
    rw [condMutualInfo_eq_zero_iff] at h0
    let P := (W.joint (p.prod q)).map (fun t => (t.1.1, t.1.2, t.2))
    let Pz := P.map (fun t => t.2.2)
    let Pxz := P.map (fun t => (t.1, t.2.2))
    let Pyz := P.map (fun t => (t.2.1, t.2.2))
    have hpmf : ∀ x₁ x₂, P.pmf (x₁, x₂, y) = (condIndepDist P).pmf (x₁, x₂, y) := fun x₁ x₂ =>
      congrFun (congrArg ProbDist.pmf h0) (x₁, x₂, y)
    have hp_pos : (0 : ℝ) < (1 : ℝ) / (Fintype.card X₁ : ℝ) := by
      have : 0 < Fintype.card X₁ := Fintype.card_pos; positivity
    have hq_pos : (0 : ℝ) < (1 : ℝ) / (Fintype.card X₂ : ℝ) := by
      have : 0 < Fintype.card X₂ := Fintype.card_pos; positivity
    by_cases hzy : Pz.pmf y ≤ 0
    · -- Then every W(y | x₁, x₂) = 0
      refine ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ => le_rfl, fun x₁ x₂ => ?_⟩
      have hsum0 : Pz.pmf y = 0 := le_antisymm hzy (Pz.nonneg y)
      have hterm : P.pmf (x₁, x₂, y) ≤ Pz.pmf y := by
        classical
        dsimp only [Pz, ProbDist.map]
        have hmem : (x₁, x₂, y) ∈ Finset.univ := Finset.mem_univ _
        have hle := Finset.single_le_sum (f := fun a : X₁ × X₂ × Y => if a.2.2 = y then P.pmf a else 0)
          (fun a _ => by split_ifs; exact P.nonneg a; exact le_rfl) hmem
        simpa using hle
      have hP0 : P.pmf (x₁, x₂, y) = 0 := le_antisymm (hsum0 ▸ hterm) (P.nonneg _)
      rw [macJoint3_pmf] at hP0
      have hmul : (p.pmf x₁ * q.pmf x₂) * W.trans (x₁, x₂) y = 0 := hP0
      have hpq_ne : p.pmf x₁ * q.pmf x₂ ≠ 0 := mul_ne_zero hp_pos.ne' hq_pos.ne'
      simp [mul_eq_zero.mp hmul |>.resolve_left hpq_ne]
    · push_neg at hzy
      refine ⟨fun x₁ => Pxz.pmf (x₁, y) / p.pmf x₁,
              fun x₂ => Pyz.pmf (x₂, y) / (q.pmf x₂ * Pz.pmf y),
              fun x₁ => div_nonneg (Pxz.nonneg _) hp_pos.le,
              fun x₂ => div_nonneg (Pyz.nonneg _) (mul_nonneg hq_pos.le hzy.le),
              ?_⟩
      intro x₁ x₂
      have h1 := hpmf x₁ x₂
      rw [macJoint3_pmf] at h1
      dsimp only [condIndepDist] at h1
      rw [if_neg hzy.ne'] at h1
      have hp_ne : p.pmf x₁ ≠ 0 := hp_pos.ne'
      have hq_ne : q.pmf x₂ ≠ 0 := hq_pos.ne'
      have hz_ne : Pz.pmf y ≠ 0 := hzy.ne'
      have h2 : p.pmf x₁ * q.pmf x₂ * W.trans (x₁, x₂) y =
          Pxz.pmf (x₁, y) * Pyz.pmf (x₂, y) / Pz.pmf y := h1
      field_simp [hp_ne, hq_ne, hz_ne]
      linarith [show p.pmf x₁ * q.pmf x₂ * W.trans (x₁, x₂) y * Pz.pmf y =
        Pxz.pmf (x₁, y) * Pyz.pmf (x₂, y) by
        rw [h2, div_mul_cancel₀ _ hz_ne]]
  · intro hrank
    -- Show macCondDep W p q = 0 for all p, q.
    have hall : ∀ (p : ProbDist X₁) (q : ProbDist X₂), macCondDep W p q = 0 := by
      intro p q
      dsimp only [macCondDep]
      rw [condMutualInfo_eq_zero_iff]
      let P := (W.joint (p.prod q)).map (fun t => (t.1.1, t.1.2, t.2))
      have hpmf_eq : ∀ t : X₁ × X₂ × Y, P.pmf t = (condIndepDist P).pmf t := by
        rintro ⟨x₁, x₂, y⟩
        obtain ⟨u, v, hu, hv, huv⟩ := hrank y
        let A := ∑ a : X₁, p.pmf a * u a
        let B := ∑ b : X₂, q.pmf b * v b
        have hP : ∀ a b, P.pmf (a, b, y) = (p.pmf a * u a) * (q.pmf b * v b) := fun a b => by
          rw [macJoint3_pmf, huv a b]; ring
        have hPxz : (P.map (fun t => (t.1, t.2.2))).pmf (x₁, y) = (p.pmf x₁ * u x₁) * B := by
          classical
          simp only [ProbDist.map]
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single x₁]
          · calc _
                = ∑ b : X₂, P.pmf (x₁, b, y) := by
                    refine Finset.sum_congr rfl fun b _ => ?_
                    rw [Finset.sum_eq_single y]
                    · simp
                    · intro y' _ hy; simp [hy]
                    · intro h; exact absurd (Finset.mem_univ _) h
              _ = ∑ b : X₂, (p.pmf x₁ * u x₁) * (q.pmf b * v b) :=
                    Finset.sum_congr rfl fun b _ => hP x₁ b
              _ = (p.pmf x₁ * u x₁) * B := by rw [← Finset.mul_sum]
          · intro a _ ha
            refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun y' _ => by
              split_ifs with h
              · exact absurd (congrArg Prod.fst h) ha
              · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        have hPyz : (P.map (fun t => (t.2.1, t.2.2))).pmf (x₂, y) = A * (q.pmf x₂ * v x₂) := by
          classical
          simp only [ProbDist.map]
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          calc _
              = ∑ a : X₁, P.pmf (a, x₂, y) := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.sum_eq_single x₂]
                  · rw [Finset.sum_eq_single y]
                    · simp
                    · intro y' _ hy; simp [hy]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · intro b _ hb; refine Finset.sum_eq_zero fun y' _ => by
                      split_ifs with h
                      · exact absurd (congrArg Prod.fst h) hb
                      · rfl
                  · intro h; exact absurd (Finset.mem_univ _) h
            _ = ∑ a : X₁, (p.pmf a * u a) * (q.pmf x₂ * v x₂) :=
                  Finset.sum_congr rfl fun a _ => hP a x₂
            _ = A * (q.pmf x₂ * v x₂) := by rw [← Finset.sum_mul]
        have hPz : (P.map (fun t => t.2.2)).pmf y = A * B := by
          classical
          simp only [ProbDist.map]
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          calc ∑ a : X₁, ∑ b : X₂, ∑ y' : Y, (if y' = y then P.pmf (a, b, y') else 0)
              = ∑ a : X₁, ∑ b : X₂, P.pmf (a, b, y) := by
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                  rw [Finset.sum_eq_single y]
                  · simp
                  · intro y' _ hy; simp [hy]
                  · intro h; exact absurd (Finset.mem_univ _) h
            _ = ∑ a : X₁, ∑ b : X₂, (p.pmf a * u a) * (q.pmf b * v b) :=
                  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hP a b
            _ = A * B := by simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
        dsimp only [condIndepDist]
        rw [hP x₁ x₂, hPxz, hPyz, hPz]
        by_cases hAB : A * B = 0
        · rw [if_pos hAB]
          rcases mul_eq_zero.mp hAB with hA | hB
          · have : p.pmf x₁ * u x₁ = 0 :=
              le_antisymm (hA ▸ Finset.single_le_sum (fun a _ => mul_nonneg (p.nonneg a) (hu a))
                (Finset.mem_univ x₁)) (mul_nonneg (p.nonneg x₁) (hu x₁))
            rw [this, zero_mul]
          · have : q.pmf x₂ * v x₂ = 0 :=
              le_antisymm (hB ▸ Finset.single_le_sum (fun b _ => mul_nonneg (q.nonneg b) (hv b))
                (Finset.mem_univ x₂)) (mul_nonneg (q.nonneg x₂) (hv x₂))
            rw [this, mul_zero]
        · rw [if_neg hAB]
          have hne : A ≠ 0 ∧ B ≠ 0 := mul_ne_zero_iff.mp hAB
          field_simp [hne.1, hne.2]
      have hProbDist_ext : ∀ (A B : ProbDist (X₁ × X₂ × Y)), (∀ t, A.pmf t = B.pmf t) → A = B := by
        rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; congr; exact funext h
      exact hProbDist_ext P (condIndepDist P) hpmf_eq
    unfold condDepParam
    have hset : { r : ℝ | ∃ (p : ProbDist X₁) (q : ProbDist X₂), r = macCondDep W p q } = {0} := by
      ext r; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨p, q, rfl⟩; exact hall p q
      · rintro rfl; exact ⟨ProbDist.uniform, ProbDist.uniform, (hall _ _).symm⟩
    rw [hset, csSup_singleton]

/-! ### Noiseless `K`-ary Collision MAC `W_K`: Rank-≤ 1 Slices -/

/-- Every output slice of `W_K` has rank at most `1` (hence `Δ(W_K) = 0`). -/
theorem collisionMac_rank_le_one (K : ℕ) : HasRankLeOneSlices (collisionMac K) := by
  intro y
  have hco_val : ∀ x₁ x₂ : Fin (K + 1),
      (collisionOut K x₁ x₂).val =
        if x₁.val = 0 ∧ x₂.val = 0 then 0
        else if x₂.val = 0 then x₁.val
        else if x₁.val = 0 then K + x₂.val
        else 2 * K + 1 := fun x₁ x₂ => by
    unfold collisionOut; split_ifs <;> rfl
  by_cases h0 : y.val = 0
  · refine ⟨fun x₁ => if x₁.val = 0 then 1 else 0,
            fun x₂ => if x₂.val = 0 then 1 else 0,
            fun _ => by dsimp only; split_ifs <;> norm_num,
            fun _ => by dsimp only; split_ifs <;> norm_num,
            fun x₁ x₂ => ?_⟩
    dsimp only [collisionMac]
    have hiff : y = collisionOut K x₁ x₂ ↔ x₁.val = 0 ∧ x₂.val = 0 := by
      rw [Fin.ext_iff, hco_val]
      by_cases hx1 : x₁.val = 0 <;> by_cases hx2 : x₂.val = 0 <;> simp [hx1, hx2, h0] <;> omega
    by_cases h : x₁.val = 0 ∧ x₂.val = 0
    · rw [if_pos (hiff.mpr h), if_pos h.1, if_pos h.2, mul_one]
    · rw [if_neg (mt hiff.mp h)]
      by_cases hx1 : x₁.val = 0 <;> by_cases hx2 : x₂.val = 0 <;> simp_all
  · by_cases h1 : y.val ≤ K
    · refine ⟨fun x₁ => if x₁.val = y.val then 1 else 0,
              fun x₂ => if x₂.val = 0 then 1 else 0,
              fun _ => by dsimp only; split_ifs <;> norm_num,
              fun _ => by dsimp only; split_ifs <;> norm_num,
              fun x₁ x₂ => ?_⟩
      dsimp only [collisionMac]
      have hiff : y = collisionOut K x₁ x₂ ↔ x₁.val = y.val ∧ x₂.val = 0 := by
        rw [Fin.ext_iff, hco_val]
        by_cases hx1 : x₁.val = 0 <;> by_cases hx2 : x₂.val = 0 <;> simp [hx1, hx2, eq_comm] <;> omega
      by_cases h : x₁.val = y.val ∧ x₂.val = 0
      · rw [if_pos (hiff.mpr h), if_pos h.1, if_pos h.2, mul_one]
      · rw [if_neg (mt hiff.mp h)]
        by_cases hx1 : x₁.val = y.val
        · have hx2 : x₂.val ≠ 0 := fun h2 => h ⟨hx1, h2⟩
          simp [hx1, hx2]
        · simp [hx1]
    · by_cases h2 : y.val ≤ 2 * K
      · refine ⟨fun x₁ => if x₁.val = 0 then 1 else 0,
                fun x₂ => if K + x₂.val = y.val then 1 else 0,
                fun _ => by dsimp only; split_ifs <;> norm_num,
                fun _ => by dsimp only; split_ifs <;> norm_num,
                fun x₁ x₂ => ?_⟩
        dsimp only [collisionMac]
        have hiff : y = collisionOut K x₁ x₂ ↔ x₁.val = 0 ∧ K + x₂.val = y.val := by
          rw [Fin.ext_iff, hco_val]
          have hx1lt := x₁.isLt; have hx2lt := x₂.isLt
          by_cases hx1 : x₁.val = 0 <;> by_cases hx2 : x₂.val = 0
          · simp only [hx1, hx2, and_self, ↓reduceIte, true_and, add_zero]
            exact ⟨fun h' => absurd h' h0, fun h' => absurd (le_of_eq h'.symm) h1⟩
          · simp [hx1, hx2, eq_comm]
          · simp only [hx1, hx2, and_false, ↓reduceIte, false_and, iff_false]
            intro h'; omega
          · simp only [hx1, hx2, and_self, ↓reduceIte, false_and, iff_false]
            intro h'; omega
        by_cases h : x₁.val = 0 ∧ K + x₂.val = y.val
        · rw [if_pos (hiff.mpr h), if_pos h.1, if_pos h.2, mul_one]
        · rw [if_neg (mt hiff.mp h)]
          by_cases hx1 : x₁.val = 0
          · have hx2 : K + x₂.val ≠ y.val := fun h2 => h ⟨hx1, h2⟩
            simp [hx1, hx2]
          · simp [hx1]
      · refine ⟨fun x₁ => if x₁.val ≠ 0 then 1 else 0,
                fun x₂ => if x₂.val ≠ 0 then 1 else 0,
                fun _ => by dsimp only; split_ifs <;> norm_num,
                fun _ => by dsimp only; split_ifs <;> norm_num,
                fun x₁ x₂ => ?_⟩
        have hy : y.val = 2 * K + 1 := by have := y.isLt; omega
        dsimp only [collisionMac]
        have hiff : y = collisionOut K x₁ x₂ ↔ x₁.val ≠ 0 ∧ x₂.val ≠ 0 := by
          rw [Fin.ext_iff, hco_val]
          have := x₁.isLt; have := x₂.isLt
          by_cases hx1 : x₁.val = 0 <;> by_cases hx2 : x₂.val = 0 <;> simp [hx1, hx2, hy] <;> omega
        by_cases h : x₁.val ≠ 0 ∧ x₂.val ≠ 0
        · rw [if_pos (hiff.mpr h), if_pos h.1, if_pos h.2, mul_one]
        · rw [if_neg (mt hiff.mp h)]
          by_cases hx1 : x₁.val ≠ 0 <;> by_cases hx2 : x₂.val ≠ 0 <;> simp_all

theorem collisionMac_condDepParam_zero (K : ℕ) : condDepParam (collisionMac K) = 0 :=
  (condDepParam_eq_zero_iff_rank_le_one (collisionMac K)).mpr (collisionMac_rank_le_one K)

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
