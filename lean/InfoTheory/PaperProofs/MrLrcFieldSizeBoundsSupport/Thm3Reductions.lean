import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.Thm2DoubleCS
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Theorem 3: Group Dropping, `g = 3` Exponent Gains, Exact `g = 2` Duality, and Dichotomy

Formalizes Theorem 3(a)–(d) of `paper/mr-lrc-field-size-bounds/main.tex`:
- (a) Group-dropping reduction `q*(gr, r, h, a) ≥ q*((g - 1)r, r, h - t, a)` (and `q*_MDS`).
- (b) Strict `g = 3` exponent gains over GGY (2020) across all three regimes (i)–(iii).
- (c) Exact `g = 2` code duality `q*(2r, r, h, a) = q*(2r, r, h, r - a - h)` for `a + h < r`,
      uniform `≥ 4/3` exponent across `1 ≤ a ≤ r - h - 1`, and the `a = r - h` boundary.
- (d) Complete linear-vs-superlinear dichotomy (taking GGY 2020 §IV and Thm. 1.1 as explicit
      `CITED` hypothesis structures per `MANUSCRIPT_STANDARDS.md` §1.6).
-/

namespace InfoTheory.PaperProofs.MrLrcFieldSizeBounds

open scoped BigOperators Matrix Classical

section GroupDropping

/-- **Theorem 3(a)** (Group-dropping reduction at code level):
If `(L, G)` is an `(gr, r, h, a)` MR-LRC over `F` and `g ≥ 2, h ≥ 2, a ≥ 1, r > a`,
`t ≤ min (r - a) (h - 1)` with `(g - 1)(r - a) ≥ h - t`, then there exists an
`((g - 1)r, r, h - t, a)` MR-LRC `(L', G')` over `F` (preserving MDS local blocks). -/
theorem thm3a_group_dropping_code {F : Type*} [Field F] {g r h a t : ℕ}
    (hg : 2 ≤ g) (hh : 2 ≤ h) (ha : 1 ≤ a) (har : a < r)
    (ht1 : t ≤ r - a) (ht2 : t ≤ h - 1)
    (hcond : h - t ≤ (g - 1) * (r - a))
    {L : Fin g → Matrix (Fin a) (Fin r) F}
    {G : Fin g → Matrix (Fin h) (Fin r) F}
    (hMR : IsMRLRC L G) :
    ∃ (L' : Fin (g - 1) → Matrix (Fin a) (Fin r) F)
      (G' : Fin (g - 1) → Matrix (Fin (h - t)) (Fin r) F),
      IsMRLRC L' G' ∧ (∀ i : Fin (g - 1), L' i = L ⟨i.1 + 1, by omega⟩) := by
  let i0 : Fin g := ⟨0, by omega⟩
  -- Fix `S₀ ⊆ Fin r` of size `a + t`
  rcases exists_finset_card (r := r) (k := a + t) (by omega) with ⟨S₀, hS₀card⟩
  -- Extend `S₀` to an admissible pattern `E₀ = S₀ ∪ E'` using `(g - 1)(r - a) ≥ h - t`
  rcases exists_extra_excluding (g := g) (c := r - a) (h := h - t) i0 hcond with
    ⟨e0, he0_i0, he0_le, he0_sum⟩
  have hslice_ex : ∀ j : Fin g, ∃ T : Finset (Fin r), T.card = a + (if j = i0 then t else e0 j) ∧
      (j = i0 → T = S₀) := by
    intro j
    by_cases hji : j = i0
    · subst hji; exact ⟨S₀, by simp [hS₀card], fun _ => rfl⟩
    · have hle : a + e0 j ≤ r := by have := he0_le j; omega
      rcases exists_finset_card hle with ⟨T, hT⟩
      exact ⟨T, by simp [hji, hT], fun h => absurd h hji⟩
  choose T0 hT0card hT0i0 using hslice_ex
  let E₀ := ofSlices T0
  have hE₀adm : IsAdmissible g r h a E₀ := by
    refine ⟨fun j => if j = i0 then t else e0 j, ?_, ?_, ?_⟩
    · intro j; dsimp; split_ifs
      · exact ht1
      · exact he0_le j
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      simp only [↓reduceIte]
      have hrest : ∑ j ∈ Finset.univ.erase i0, (if j = i0 then t else e0 j) =
          ∑ j ∈ Finset.univ.erase i0, e0 j :=
        Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
      rw [hrest]
      have hsum0 := he0_sum
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), he0_i0, zero_add] at hsum0
      rw [hsum0]; omega
    · intro j; rw [groupSlice_ofSlices]; exact hT0card j
  -- Show `rank(L_0|_{S₀}) = a`, i.e., `L_0` restricted to `coordSubspace S₀` is surjective onto `Fin a → F`,
  -- via left-kernel triviality on `E₀`!
  let fL : coordSubspace (F := F) S₀ →ₗ[F] (Fin a → F) :=
    (L i0).mulVecLin.comp (coordSubspace (F := F) S₀).subtype
  have hfL_surj : Function.Surjective fL := by
    -- If `range fL ≠ ⊤`, there is a nonzero `u : Fin a → F` annihilating `range fL`, hence `(u ᵥ* L i0)|_{S₀} = 0`!
    by_contra hnsurj
    have hne_top : LinearMap.range fL ≠ ⊤ := fun h => hnsurj (LinearMap.range_eq_top.mp h)
    have hlt : Module.finrank F (LinearMap.range fL) < a := by
      have hle : Module.finrank F (LinearMap.range fL) ≤ a := by
        simpa using Submodule.finrank_le (LinearMap.range fL)
      by_contra hge
      have heq : Module.finrank F (LinearMap.range fL) = a := by omega
      exact hne_top (Submodule.eq_top_of_finrank_eq (by rw [heq, Module.finrank_fin_fun]))
    have horth_pos : 0 < Module.finrank F (dotOrth (LinearMap.range fL)) := by
      rw [finrank_dotOrth_eq_sub]; omega
    have horth_ne : dotOrth (LinearMap.range fL) ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at horth_pos; omega
    rcases Submodule.exists_mem_ne_zero_of_ne_bot horth_ne with ⟨u, hu_mem, hu_ne⟩
    -- Build left kernel vector `U` of `(parityCheckMatrix L G)|_{E₀}`
    let U : (Fin g × Fin a) ⊕ Fin h → F := fun row =>
      match row with
      | Sum.inl (j, s) => if j = i0 then u s else 0
      | Sum.inr _ => 0
    have hU_ann : ∀ p ∈ E₀, (U ᵥ* parityCheckMatrix L G) p = 0 := by
      rintro ⟨j, c⟩ hmem
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, U, parityCheckMatrix,
        Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i0]
      · by_cases hji : i0 = j
        · subst hji
          have hcS₀ : c ∈ S₀ := by
            have := mem_groupSlice.mpr hmem
            rw [groupSlice_ofSlices, hT0i0 i0 rfl] at this
            exact this
          -- `u ⬝ᵥ (L i0 *ᵥ Pi.single c 1) = 0`
          have hsingle : Pi.single c (1 : F) ∈ coordSubspace (F := F) S₀ := by
            intro d hd
            have hdc : d ≠ c := fun h => hd (h ▸ hcS₀)
            simp [Pi.single_apply, hdc]
          have hu0 := hu_mem (fL ⟨Pi.single c 1, hsingle⟩) ⟨_, rfl⟩
          simp only [fL, LinearMap.comp_apply, Submodule.coe_subtype, Matrix.mulVecLin_apply,
            dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hu0
          simpa using hu0
        · simp [hji]
      · intro j' _ hj'; simp [hj']
      · intro hi; exact absurd (Finset.mem_univ i0) hi
    have hcardE₀ : Fintype.card ((Fin g × Fin a) ⊕ Fin h) = E₀.card := by
      rw [card_of_isAdmissible hE₀adm]; simp
    have hU0 := vecMul_eq_zero_of_colsNonsingular (parityCheckMatrix L G) E₀ hcardE₀ (hMR E₀ hE₀adm) U hU_ann
    apply hu_ne
    ext s
    have := congrFun hU0 (Sum.inl (i0, s))
    simpa [U] using this
  -- Hence `finrank (localKer L i0 S₀) = t`
  have hker_dim : Module.finrank F (localKer L i0 S₀) = t := by
    have hker_eq : Module.finrank F (LinearMap.ker fL) = Module.finrank F (localKer L i0 S₀) := by
      let e : LinearMap.ker fL ≃ₗ[F] localKer L i0 S₀ :=
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact LinearEquiv.finrank_eq e
    have hrn := LinearMap.finrank_range_add_finrank_ker fL
    rw [LinearMap.range_eq_top.mpr hfL_surj, finrank_top, Module.finrank_fin_fun,
      finrank_coordSubspace, hS₀card, hker_eq] at hrn
    omega
  -- `(G i0).mulVecLin` is injective on `localKer L i0 S₀` (by `hMR E₀ hE₀adm`)
  let fG : localKer L i0 S₀ →ₗ[F] (Fin h → F) := (G i0).mulVecLin.comp (localKer L i0 S₀).subtype
  have hfG_inj : Function.Injective fG := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    let X : Fin g × Fin r → F := fun p => if p.1 = i0 then x.1 p.2 else 0
    have hX_supp : ∀ p, p ∉ E₀ → X p = 0 := by
      rintro ⟨j, c⟩ hnot
      dsimp [X]
      split_ifs with hji
      · subst hji
        exact x.2.1 c fun hc => hnot (mem_groupSlice.mp (by rw [groupSlice_ofSlices, hT0i0 i0 rfl]; exact hc))
      · rfl
    have hX_mul : (parityCheckMatrix L G).mulVec X = 0 := by
      rw [parityCheckMatrix_mulVec_eq_zero_iff]
      constructor
      · intro j
        by_cases hji : j = i0
        · subst hji; simpa [X] using x.2.2
        · have : (fun c => X (j, c)) = 0 := by ext c; simp [X, hji]
          rw [this, Matrix.mulVec_zero]
      · rw [Finset.sum_eq_single i0]
        · simpa [X, fG, LinearMap.comp_apply] using hx
        · intro j _ hji
          have : (fun c => X (j, c)) = 0 := by ext c; simp [X, hji]
          rw [this, Matrix.mulVec_zero]
        · intro hi; exact absurd (Finset.mem_univ i0) hi
    have hX0 := hMR E₀ hE₀adm X hX_supp hX_mul
    apply Subtype.ext
    ext c
    have := congrFun hX0 (i0, c)
    simpa [X] using this
  have hW_dim : Module.finrank F (globalImg L G i0 S₀) = t := by
    have hrange : LinearMap.range fG = globalImg L G i0 S₀ := by
      ext y
      simp only [LinearMap.mem_range, globalImg, Submodule.mem_map, fG, LinearMap.comp_apply,
        Submodule.coe_subtype, Subtype.exists]
      exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker fG
    rw [hrange, LinearMap.ker_eq_bot.mpr hfG_inj, finrank_bot, add_zero, hker_dim] at hrn
    exact hrn
  -- Quotient projection `π : (Fin h → F) →ₗ[F] (Fin (h - t) → F)` with `ker π = globalImg L G i0 S₀`
  have hquot_dim : Module.finrank F ((Fin h → F) ⧸ globalImg L G i0 S₀) = h - t := by
    have h1 := Submodule.finrank_quotient_add_finrank (globalImg L G i0 S₀)
    rw [Module.finrank_fin_fun, hW_dim] at h1
    omega
  let eQ : ((Fin h → F) ⧸ globalImg L G i0 S₀) ≃ₗ[F] (Fin (h - t) → F) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hquot_dim, Module.finrank_fin_fun])
  let π : (Fin h → F) →ₗ[F] (Fin (h - t) → F) := eQ.toLinearMap.comp (globalImg L G i0 S₀).mkQ
  have hkerπ : LinearMap.ker π = globalImg L G i0 S₀ := by
    ext y
    simp only [LinearMap.mem_ker, π, LinearMap.comp_apply, LinearEquiv.coe_coe,
      map_eq_zero_iff _ eQ.injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  -- Define `L'`, `G'` on the remaining `g - 1` groups
  let L' : Fin (g - 1) → Matrix (Fin a) (Fin r) F := fun j => L ⟨j.1 + 1, by omega⟩
  let G' : Fin (g - 1) → Matrix (Fin (h - t)) (Fin r) F := fun j =>
    LinearMap.toMatrix' (π.comp (G ⟨j.1 + 1, by omega⟩).mulVecLin)
  refine ⟨L', G', ?_, fun _ => rfl⟩
  intro E' hE' x' hx'_supp hx'_mul
  rw [parityCheckMatrix_mulVec_eq_zero_iff] at hx'_mul
  rcases hx'_mul with ⟨hL', hG'⟩
  -- `∑ j, G' j * x'_j = π (∑ j, G_{j+1} * x'_j) = 0`, so `∑ j, G_{j+1} * x'_j ∈ W(S₀)`
  have hG'_eq : ∀ j : Fin (g - 1), (G' j).mulVec (fun c => x' (j, c)) =
      π ((G ⟨j.1 + 1, by omega⟩).mulVec (fun c => x' (j, c))) := by
    intro j
    change Matrix.toLin' (G' j) (fun c => x' (j, c)) = _
    simp only [G', Matrix.toLin'_toMatrix', LinearMap.comp_apply, Matrix.mulVecLin_apply]
  have hsum_in_W : ∑ j : Fin (g - 1), (G ⟨j.1 + 1, by omega⟩).mulVec (fun c => x' (j, c)) ∈
      globalImg L G i0 S₀ := by
    rw [← hkerπ, LinearMap.mem_ker, map_sum]
    simp_rw [← hG'_eq]
    exact hG'
  rcases Submodule.mem_map.mp hsum_in_W with ⟨x₀, hx₀_mem, hx₀_eq⟩
  -- Build admissible pattern `E = S₀ ∪ E'` for `(g, r, h, a)`
  rcases hE' with ⟨e', he'_le, he'_sum, he'_card⟩
  let sl : Fin g → Finset (Fin r) := fun j =>
    if hj : j.1 = 0 then S₀ else groupSlice E' ⟨j.1 - 1, by omega⟩
  let E := ofSlices sl
  have hEadm : IsAdmissible g r h a E := by
    refine ⟨fun j => if hj : j.1 = 0 then t else e' ⟨j.1 - 1, by omega⟩, ?_, ?_, ?_⟩
    · intro j; dsimp; split_ifs
      · exact ht1
      · exact he'_le _
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      simp only [i0, ↓reduceDIte]
      have hbi : ∑ j ∈ Finset.univ.erase i0, (if hj : j.1 = 0 then t else e' ⟨j.1 - 1, by omega⟩) =
          ∑ k : Fin (g - 1), e' k := by
        refine Finset.sum_bij (fun j hj => ⟨j.1 - 1, by
          have : j ≠ i0 := Finset.ne_of_mem_erase hj
          have : j.1 ≠ 0 := fun h0 => this (Fin.ext h0)
          omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 : j₁.1 ≠ 0 := fun h0 => Finset.ne_of_mem_erase hj₁ (Fin.ext h0)
          have h2 : j₂.1 ≠ 0 := fun h0 => Finset.ne_of_mem_erase hj₂ (Fin.ext h0)
          have := congrArg Fin.val heq
          dsimp at this
          exact Fin.ext (by omega)
        · intro k _
          refine ⟨⟨k.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [i0] at this, Finset.mem_univ _⟩, ?_⟩
          exact Fin.ext (by simp)
        · intro j hj
          have h1 : j.1 ≠ 0 := fun h0 => Finset.ne_of_mem_erase hj (Fin.ext h0)
          simp [h1]
      rw [hbi, he'_sum]; omega
    · intro j
      rw [groupSlice_ofSlices]; dsimp [sl]
      split_ifs with hj
      · exact hS₀card
      · exact he'_card ⟨j.1 - 1, by omega⟩
  let X : Fin g × Fin r → F := fun p =>
    if hp : p.1.1 = 0 then -x₀ p.2 else x' (⟨p.1.1 - 1, by omega⟩, p.2)
  have hX_supp : ∀ p, p ∉ E → X p = 0 := by
    rintro ⟨j, c⟩ hnot
    dsimp [X]
    split_ifs with hj
    · have : x₀ c = 0 := hx₀_mem.1 c fun hc => hnot (mem_groupSlice.mp (by rw [groupSlice_ofSlices]; simp [sl, hj, hc]))
      simp [this]
    · apply hx'_supp (⟨j.1 - 1, by omega⟩, c)
      intro hmem
      apply hnot
      have hc : c ∈ groupSlice E j := by
        rw [groupSlice_ofSlices]; simp [sl, hj, mem_groupSlice.mpr hmem]
      exact mem_groupSlice.mp hc
  have hX_mul : (parityCheckMatrix L G).mulVec X = 0 := by
    rw [parityCheckMatrix_mulVec_eq_zero_iff]
    constructor
    · intro j
      by_cases hj : j.1 = 0
      · have hji : j = i0 := Fin.ext hj
        subst hji
        have : (fun c => X (i0, c)) = -x₀ := by ext c; simp [X, i0]
        rw [this, Matrix.mulVec_neg, hx₀_mem.2, neg_zero]
      · have hjeq : j = ⟨(j.1 - 1) + 1, by have := j.2; omega⟩ := Fin.ext (by dsimp; omega)
        have hx_eq : (fun c => X (j, c)) = fun c => x' (⟨j.1 - 1, by omega⟩, c) := by
          ext c; simp [X, hj]
        rw [hx_eq]
        have := hL' ⟨j.1 - 1, by omega⟩
        dsimp [L'] at this
        rwa [← hjeq] at this
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have h0 : (G i0).mulVec (fun c => X (i0, c)) = -((G i0).mulVec x₀) := by
        have : (fun c => X (i0, c)) = -x₀ := by ext c; simp [X, i0]
        rw [this, Matrix.mulVec_neg]
      have hrest : ∑ j ∈ Finset.univ.erase i0, (G j).mulVec (fun c => X (j, c)) =
          ∑ k : Fin (g - 1), (G ⟨k.1 + 1, by omega⟩).mulVec (fun c => x' (k, c)) := by
        refine Finset.sum_bij (fun j hj => ⟨j.1 - 1, by
          have : j.1 ≠ 0 := fun h0 => Finset.ne_of_mem_erase hj (Fin.ext h0)
          omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 : j₁.1 ≠ 0 := fun h0 => Finset.ne_of_mem_erase hj₁ (Fin.ext h0)
          have h2 : j₂.1 ≠ 0 := fun h0 => Finset.ne_of_mem_erase hj₂ (Fin.ext h0)
          have := congrArg Fin.val heq; dsimp at this
          exact Fin.ext (by omega)
        · intro k _
          refine ⟨⟨k.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [i0] at this, Finset.mem_univ _⟩, ?_⟩
          exact Fin.ext (by simp)
        · intro j hj
          have h1 : j.1 ≠ 0 := fun h0 => Finset.ne_of_mem_erase hj (Fin.ext h0)
          have hjeq : j = ⟨(j.1 - 1) + 1, by have := j.2; omega⟩ := Fin.ext (by dsimp; omega)
          have hx_eq : (fun c => X (j, c)) = fun c => x' (⟨j.1 - 1, by have := j.2; omega⟩, c) := by
            ext c; simp [X, h1]
          rw [hx_eq]
          exact congrArg (fun idx => (G idx).mulVec _) hjeq
      rw [h0, hrest]
      change -((G i0).mulVecLin x₀) + ∑ k : Fin (g - 1), (G ⟨k.1 + 1, by omega⟩).mulVec (fun c => x' (k, c)) = 0
      rw [hx₀_eq, neg_add_cancel]
  have hX0 := hMR E hEadm X hX_supp hX_mul
  ext ⟨k, c⟩
  have := congrFun hX0 (⟨k.1 + 1, by omega⟩, c)
  simpa [X] using this

/-- **Theorem 3(a)** field-size monotonicity: `ExistsMRLRC q g r h a → ExistsMRLRC q (g - 1) r (h - t) a`. -/
theorem thm3a_group_dropping {q g r h a t : ℕ}
    (hg : 2 ≤ g) (hh : 2 ≤ h) (ha : 1 ≤ a) (har : a < r)
    (ht1 : t ≤ r - a) (ht2 : t ≤ h - 1)
    (hcond : h - t ≤ (g - 1) * (r - a))
    (hex : ExistsMRLRC q g r h a) :
    ExistsMRLRC q (g - 1) r (h - t) a := by
  rcases hex with ⟨F, hF, hFin, hcard, L, G, hMR⟩
  rcases thm3a_group_dropping_code hg hh ha har ht1 ht2 hcond hMR with ⟨L', G', hMR', _⟩
  exact ⟨F, hF, hFin, hcard, L', G', hMR'⟩

theorem thm3a_group_dropping_mds {q g r h a t : ℕ}
    (hg : 2 ≤ g) (hh : 2 ≤ h) (ha : 1 ≤ a) (har : a < r)
    (ht1 : t ≤ r - a) (ht2 : t ≤ h - 1)
    (hcond : h - t ≤ (g - 1) * (r - a))
    (hex : ExistsMRLRC_MDS q g r h a) :
    ExistsMRLRC_MDS q (g - 1) r (h - t) a := by
  rcases hex with ⟨F, hF, hFin, hcard, L, G, hMR, hMDS⟩
  rcases thm3a_group_dropping_code hg hh ha har ht1 ht2 hcond hMR with ⟨L', G', hMR', hLeq⟩
  refine ⟨F, hF, hFin, hcard, L', G', hMR', fun i => ?_⟩
  rw [hLeq i]; exact hMDS _

theorem thm3a_qStar_ge {g r h a t : ℕ}
    (hg : 2 ≤ g) (hh : 2 ≤ h) (ha : 1 ≤ a) (har : a < r)
    (ht1 : t ≤ r - a) (ht2 : t ≤ h - 1)
    (hcond : h - t ≤ (g - 1) * (r - a))
    (hne : ∃ q, ExistsMRLRC q g r h a) :
    qStar (g - 1) r (h - t) a ≤ qStar g r h a := by
  rcases hne with ⟨q₀, hq₀⟩
  exact csInf_le_csInf (OrderBot.bddBelow _) ⟨q₀, hq₀⟩
    (fun _ hq => thm3a_group_dropping hg hh ha har ht1 ht2 hcond hq)

/-- Corollary of Theorem 3(a) + Theorem 2(a): `(3r, r, 4, 1)` reduces to `(2r, r, 3, 1)`
giving `(q + 1) q > (√2 - 1) C(r - 2, 1) C(r - 1, 2)` (`Ω(r^{3/2})`). -/
theorem thm3a_cor_3r_4_1 {q r : ℕ} (hr : 4 ≤ r) (hex : ExistsMRLRC q 3 r 4 1) :
    ((q + 1 : ℝ) * (q : ℝ)) >
      (Real.sqrt 2 - 1) * ((Nat.choose (r - 2) 1 : ℝ) * (Nat.choose r 2 : ℝ)) := by
  have h2 := thm3a_group_dropping (g := 3) (r := r) (h := 4) (a := 1) (t := 1)
    (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) (by omega) hex
  rcases h2 with ⟨F, hF, hFin, rfl, L, G, hMR⟩
  have hcs := thm2a_double_cs (g := 2) (r := r) (h := 3) (a := 1)
    le_rfl le_rfl le_rfl (by omega) hMR
  have h1 : r - 1 - 1 = r - 2 := by omega
  have h2' : r - 1 + 1 = r := by omega
  simpa [h1, h2'] using hcs

end GroupDropping

section G3ExponentGains

/-- **Theorem 3(b)** (Unified `g = 3` lower bound, Eq. (15)):
For `a ≥ 1, h ≥ 4, r ≥ a + h`, setting `h_opt = min h (a + 2)`, any `(3r, r, h, a)` MR-LRC
over `F_q` satisfies the double-CS bound at `(h_opt, a)` yielding exponent `2 - 1 / (h_opt - 1) = 2 - 1 / min (a + 1) (h - 1)`. -/
theorem thm3b_g3_bound {q r h a : ℕ} (ha : 1 ≤ a) (hh : 4 ≤ h) (hr : a + h ≤ r)
    (hex : ExistsMRLRC q 3 r h a) :
    let h_opt := min h (a + 2)
    ((q + 1 : ℝ) * (q : ℝ) ^ (h_opt - 2)) >
      (Real.sqrt 2 - 1) *
        ((Nat.choose (r - a - 1) (h_opt - 2) : ℝ) * (Nat.choose (r - a + (h_opt - 2)) (h_opt - 1) : ℝ)) := by
  intro h_opt
  by_cases hle : h ≤ a + 2
  · have hopt : h_opt = h := min_eq_left hle
    rcases hex with ⟨F, hF, hFin, rfl, L, G, hMR⟩
    have hcs := thm2a_double_cs (g := 3) (r := r) (h := h) (a := a)
      (by omega) (by omega) ha hr hMR
    have ha' : min a (h - 2) = h - 2 := min_eq_right (by omega)
    have hsqrt : Real.sqrt 2 - 1 ≤ Real.sqrt 3 - 1 := by
      have : Real.sqrt 2 ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hchoose_nn : 0 ≤ (Nat.choose (r - a - 1) (h - 2) : ℝ) *
        (Nat.choose (r - a + (h - 2)) (h - 2 + 1) : ℝ) := by positivity
    rw [hopt]
    have h1 : h - 2 + 1 = h - 1 := by omega
    dsimp only at hcs
    rw [ha', h1] at hcs
    simp only [Nat.cast_ofNat] at hcs
    rw [h1] at hchoose_nn
    have hmul := mul_le_mul_of_nonneg_right hsqrt hchoose_nn
    linarith
  · push Not at hle
    have hopt : h_opt = a + 2 := min_eq_right (by omega)
    let t := h - (a + 2)
    have hdrop := thm3a_group_dropping (g := 3) (r := r) (h := h) (a := a) (t := t)
      (by omega) (by omega) ha (by omega) (by omega) (by omega) (by omega) hex
    have hsub : h - t = a + 2 := by omega
    rw [hsub] at hdrop
    rcases hdrop with ⟨F, hF, hFin, rfl, L, G, hMR⟩
    have hcs := thm2a_double_cs (g := 2) (r := r) (h := a + 2) (a := a)
      le_rfl (by omega) ha (by omega) hMR
    have ha' : min a (a + 2 - 2) = a := by simp
    rw [hopt]
    have h1 : a + 2 - 2 = a := by omega
    have h2 : a + 2 - 1 = a + 1 := by omega
    rw [h1, h2]
    simpa [ha', h1] using hcs

/-- New excess exponent at `g = 3`: `α_new(h, a) = min(a, h - 2) / min(a + 1, h - 1)`. -/
def alphaNewG3 (h a : ℕ) : ℚ :=
  ((min a (h - 2) : ℕ) : ℚ) / ((min (a + 1) (h - 1) : ℕ) : ℚ)

/-- GGY (2020) excess exponent at `g = 3`: `α_GGY(h, a) = min(a, h - 2⌈h/3⌉) / ⌈h/3⌉`. -/
def alphaGGYG3 (h a : ℕ) : ℚ :=
  let c := (h + 2) / 3
  ((min (a : ℤ) ((h : ℤ) - 2 * (c : ℤ)) : ℤ) : ℚ) / (c : ℚ)

/-- **Theorem 3(b)** strict exponent gains over GGY (2020) in all three regimes (i), (ii), (iii). -/
theorem thm3b_g3_strict_gains {h a : ℕ} (ha : 1 ≤ a) (hh : 4 ≤ h)
    (hcase : (∃ m ≥ 1, h = 3 * m + 1) ∨
             (∃ m ≥ 1, h = 3 * m + 2 ∧ a ≠ m) ∨
             (∃ m ≥ 3, h = 3 * m ∧ a ≤ m - 2)) :
    alphaGGYG3 h a < alphaNewG3 h a := by
  unfold alphaGGYG3 alphaNewG3
  rcases hcase with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl, hne⟩ | ⟨m, hm, rfl, hle⟩
  · -- Case (i): `h = 3m + 1`, `m ≥ 1`, `⌈h/3⌉ = m + 1`, `h - 2⌈h/3⌉ = m - 1`
    have hc : (3 * m + 1 + 2) / 3 = m + 1 := by omega
    dsimp only
    rw [hc]
    have hden1 : (0 : ℚ) < (m + 1 : ℕ) := by positivity
    have hden2 : (0 : ℚ) < (min (a + 1) (3 * m + 1 - 1) : ℕ) := by
      have : 0 < min (a + 1) (3 * m + 1 - 1) := by omega
      exact_mod_cast this
    rw [div_lt_div_iff₀ hden1 hden2]
    by_cases ham : a ≤ m - 1
    · have hmin1 : min (a : ℤ) ((3 * m + 1 : ℕ) - 2 * ((m + 1 : ℕ) : ℤ)) = a := by omega
      have hmin2 : min a (3 * m + 1 - 2) = a := by omega
      have hmin3 : min (a + 1) (3 * m + 1 - 1) = a + 1 := by omega
      rw [hmin1, hmin2, hmin3]
      push_cast
      have ha_pos : (1 : ℚ) ≤ a := by exact_mod_cast ha
      have ham' : (a : ℚ) + 1 < (m : ℚ) + 1 := by exact_mod_cast (show a + 1 < m + 1 by omega)
      nlinarith
    · have hmin1 : min (a : ℤ) ((3 * m + 1 : ℕ) - 2 * ((m + 1 : ℕ) : ℤ)) = (m - 1 : ℤ) := by omega
      rw [hmin1]
      -- Note `min a (3m - 1) ≥ m` and `min (a + 1) (3m) = min a (3m - 1) + 1`
      set k := min a (3 * m + 1 - 2)
      have hk_ge : m ≤ k := by omega
      have hk1 : min (a + 1) (3 * m + 1 - 1) = k + 1 := by omega
      rw [hk1]
      push_cast
      have hm_ge : (1 : ℚ) ≤ m := by exact_mod_cast hm
      have hk_ge' : (m : ℚ) ≤ k := by exact_mod_cast hk_ge
      nlinarith
  · -- Case (ii): `h = 3m + 2`, `m ≥ 1`, `a ≠ m`, `⌈h/3⌉ = m + 1`, `h - 2⌈h/3⌉ = m`
    have hc : (3 * m + 2 + 2) / 3 = m + 1 := by omega
    dsimp only
    rw [hc]
    have hden1 : (0 : ℚ) < (m + 1 : ℕ) := by positivity
    have hden2 : (0 : ℚ) < (min (a + 1) (3 * m + 2 - 1) : ℕ) := by
      have : 0 < min (a + 1) (3 * m + 2 - 1) := by omega
      exact_mod_cast this
    rw [div_lt_div_iff₀ hden1 hden2]
    by_cases ham : a ≤ m - 1
    · have hmin1 : min (a : ℤ) ((3 * m + 2 : ℕ) - 2 * ((m + 1 : ℕ) : ℤ)) = a := by omega
      have hmin2 : min a (3 * m + 2 - 2) = a := by omega
      have hmin3 : min (a + 1) (3 * m + 2 - 1) = a + 1 := by omega
      rw [hmin1, hmin2, hmin3]
      push_cast
      have ha_pos : (1 : ℚ) ≤ a := by exact_mod_cast ha
      have ham' : (a : ℚ) + 1 < (m : ℚ) + 1 := by exact_mod_cast (show a + 1 < m + 1 by omega)
      nlinarith
    · have ham2 : m + 1 ≤ a := by omega
      have hmin1 : min (a : ℤ) ((3 * m + 2 : ℕ) - 2 * ((m + 1 : ℕ) : ℤ)) = m := by omega
      rw [hmin1]
      set k := min a (3 * m + 2 - 2)
      have hk_ge : m + 1 ≤ k := by omega
      have hk1 : min (a + 1) (3 * m + 2 - 1) = k + 1 := by omega
      rw [hk1]
      push_cast
      have hm_ge : (1 : ℚ) ≤ m := by exact_mod_cast hm
      have hk_ge' : (m : ℚ) + 1 ≤ k := by exact_mod_cast hk_ge
      nlinarith
  · -- Case (iii): `h = 3m`, `m ≥ 3`, `1 ≤ a ≤ m - 2`, `⌈h/3⌉ = m`, `h - 2⌈h/3⌉ = m`
    have hc : (3 * m + 2) / 3 = m := by omega
    dsimp only
    rw [hc]
    have hden1 : (0 : ℚ) < (m : ℕ) := by positivity
    have hden2 : (0 : ℚ) < (min (a + 1) (3 * m - 1) : ℕ) := by
      have : 0 < min (a + 1) (3 * m - 1) := by omega
      exact_mod_cast this
    rw [div_lt_div_iff₀ hden1 hden2]
    have hmin1 : min (a : ℤ) ((3 * m : ℕ) - 2 * ((m : ℕ) : ℤ)) = a := by omega
    have hmin2 : min a (3 * m - 2) = a := by omega
    have hmin3 : min (a + 1) (3 * m - 1) = a + 1 := by omega
    rw [hmin1, hmin2, hmin3]
    push_cast
    have ha_pos : (1 : ℚ) ≤ a := by exact_mod_cast ha
    have ham' : (a : ℚ) + 1 < (m : ℚ) := by exact_mod_cast (show a + 1 < m by omega)
    nlinarith

end G3ExponentGains

section G2Duality

/-- The linear code `C = ker(parityCheckMatrix L G) ⊆ F^{g × r}`. -/
def codeOfParityCheck {F : Type*} [Field F] {g r h a : ℕ}
    (L : Fin g → Matrix (Fin a) (Fin r) F)
    (G : Fin g → Matrix (Fin h) (Fin r) F) : Submodule F (Fin g × Fin r → F) :=
  LinearMap.ker (parityCheckMatrix L G).mulVecLin

/-- A linear code `C ⊆ F^{g × r}` is an `(gr, r, h, a)` MR-LRC if it is the kernel of a
parity-check matrix in `(gr, r, h, a)` block form satisfying maximal recoverability. -/
def IsMRLRCCode {F : Type*} [Field F] (g r h a : ℕ)
    (C : Submodule F (Fin g × Fin r → F)) : Prop :=
  ∃ (L : Fin g → Matrix (Fin a) (Fin r) F) (G : Fin g → Matrix (Fin h) (Fin r) F),
    IsMRLRC L G ∧ C = codeOfParityCheck L G

/-- Orthogonal dual code `C^⊥ = {y | ∀ x ∈ C, x · y = 0}` of a linear code `C ⊆ F^ι`. -/
def dualCode {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    (C : Submodule F (ι → F)) : Submodule F (ι → F) where
  carrier := {y | ∀ x ∈ C, dotProduct x y = 0}
  add_mem' {y₁ y₂} hy₁ hy₂ x hx := by rw [dotProduct_add, hy₁ x hx, hy₂ x hx, add_zero]
  zero_mem' x _ := dotProduct_zero x
  smul_mem' c {y} hy x hx := by rw [dotProduct_smul, hy x hx, smul_zero]

lemma dualCode_dualCode {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Submodule F (ι → F)) :
    dualCode (dualCode C) = C := by
  have hle : C ≤ dualCode (dualCode C) := by
    intro x hx y hy
    rw [dotProduct_comm]
    exact hy x hx
  have hdim_dual : ∀ D : Submodule F (ι → F),
      Module.finrank F (dualCode D) + Module.finrank F D = Fintype.card ι := by
    intro D
    let k := Module.finrank F D
    let b : Module.Basis (Fin k) F D := Module.finBasis F D
    let M : Matrix (Fin k) ι F := Matrix.of fun i j => (b i).1 j
    have hker : LinearMap.ker M.mulVecLin = dualCode D := by
      ext y
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, dualCode, Submodule.mem_mk,
        AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
      constructor
      · intro hMy x hx
        have hx_eq : x = ∑ i : Fin k, (b.repr ⟨x, hx⟩ i) • (b i).1 := by
          calc x = (∑ i : Fin k, (b.repr ⟨x, hx⟩ i) • b i).1 :=
                (congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)).symm
            _ = ∑ i : Fin k, (b.repr ⟨x, hx⟩ i) • (b i).1 := by
                rw [Submodule.coe_sum]; simp only [SetLike.val_smul]
        rw [hx_eq, sum_dotProduct]
        apply Finset.sum_eq_zero
        intro i _
        rw [smul_dotProduct]
        have hi := congrFun hMy i
        simp only [Matrix.mulVec, M, Matrix.of_apply, Pi.zero_apply] at hi
        rw [hi, smul_zero]
      · intro hy
        ext i
        simpa [Matrix.mulVec, M, Matrix.of_apply] using hy (b i).1 (b i).2
    have hsurj : Function.Surjective M.mulVecLin := by
      have hT_inj : Function.Injective Mᵀ.mulVecLin := by
        rw [injective_iff_map_eq_zero]
        intro c hc
        have hsum : ∑ i : Fin k, c i • (b i).1 = 0 := by
          ext j
          have hj := congrFun hc j
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            M, Matrix.of_apply, Pi.zero_apply] at hj
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj
        have hsumD : ∑ i : Fin k, c i • b i = 0 := Subtype.ext (by simpa [SetLike.val_smul] using hsum)
        exact funext (Fintype.linearIndependent_iff.mp b.linearIndependent c hsumD)
      have hrankT : Mᵀ.rank = k := by
        unfold Matrix.rank
        have hrn := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
        rw [LinearMap.ker_eq_bot.mpr hT_inj, finrank_bot, add_zero,
          Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
        exact hrn
      have hrank : M.rank = k := by rw [← Matrix.rank_transpose, hrankT]
      have htop : LinearMap.range M.mulVecLin = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
        exact hrank
      intro v
      have : v ∈ LinearMap.range M.mulVecLin := by rw [htop]; trivial
      exact this
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hker] at hrn
    omega
  have h1 := hdim_dual C
  have h2 := hdim_dual (dualCode C)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- **Theorem 3(c)** code-level forward duality with explicit identification `ker H' = C^⊥`:
If `a + h < r` (`a, h ≥ 1`) and `(L, G)` is a `(2r, r, h, a)` MR-LRC over `F`, then there exists
a `(2r, r, h, r - a - h)` MR-LRC `(L', G')` over `F` whose code `ker(parityCheckMatrix L' G')`
is literally the dual code `(ker(parityCheckMatrix L G))^⊥`. -/
theorem thm3c_g2_duality_forward_dual {F : Type*} [Field F] {r h a : ℕ}
    (ha : 1 ≤ a) (hh : 1 ≤ h) (hr : a + h < r)
    {L : Fin 2 → Matrix (Fin a) (Fin r) F}
    {G : Fin 2 → Matrix (Fin h) (Fin r) F}
    (hMR : IsMRLRC L G) :
    let a' := r - a - h
    ∃ (L' : Fin 2 → Matrix (Fin a') (Fin r) F)
      (G' : Fin 2 → Matrix (Fin h) (Fin r) F),
      IsMRLRC L' G' ∧
      codeOfParityCheck L' G' = dualCode (codeOfParityCheck L G) := by
  intro a'
  have ha'_pos : 1 ≤ a' := by omega
  let H := parityCheckMatrix L G
  let C : Submodule F (Fin 2 × Fin r → F) := LinearMap.ker H.mulVecLin
  -- Step 1: `finrank C = 2 * a' + h` because `H` has full row rank `2a + h`
  have hH_surj : Function.Surjective H.mulVecLin := by
    -- Pick any admissible `E` (size `2a + h`); `H|_E` is square nonsingular hence surjective!
    rcases exists_finset_card (r := r) (k := a + h) (by omega) with ⟨Q0, hQ0⟩
    rcases exists_finset_card (r := r) (k := a) (by omega) with ⟨S1, hS1⟩
    let E := ofSlices (fun i : Fin 2 => if i = 0 then Q0 else S1)
    have hEadm : IsAdmissible 2 r h a E := by
      refine ⟨fun i => if i = 0 then h else 0, ?_, ?_, ?_⟩
      · intro i; dsimp; split_ifs <;> omega
      · simp [Fin.sum_univ_two]
      · intro i; rw [groupSlice_ofSlices]; dsimp; split_ifs <;> simp [hQ0, hS1]
    have hcardE : Fintype.card ((Fin 2 × Fin a) ⊕ Fin h) = E.card := by
      rw [card_of_isAdmissible hEadm]; simp
    have he : Nonempty (((Fin 2 × Fin a) ⊕ Fin h) ≃ E) := by
      rw [← Fintype.card_eq]; simpa [Fintype.card_coe] using hcardE
    rcases he with ⟨e⟩
    have hdet := (colsNonsingular_iff_isUnit_det H E e).mp (hMR E hEadm)
    let A := H.submatrix id (fun i => (e i).1)
    have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hdet
    rcases hA with ⟨U, hU⟩
    intro y
    let v := (U.inv : Matrix _ _ F).mulVec y
    let x : Fin 2 × Fin r → F := fun p => if hp : p ∈ E then v (e.symm ⟨p, hp⟩) else 0
    refine ⟨x, ?_⟩
    ext row
    have hAv : (A.mulVec v) row = y row := by
      dsimp [v]; rw [Matrix.mulVec_mulVec, ← hU, Units.mul_inv, Matrix.one_mulVec]
    rw [← hAv]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, A, Matrix.submatrix_apply, id_eq]
    rw [← Finset.sum_subset (Finset.subset_univ E)]
    · rw [← Finset.sum_coe_sort E]
      refine Fintype.sum_equiv e.symm _ _ fun b => ?_
      have hb : b.1 ∈ E := b.2
      simp [x, hb]
    · intro p _ hp; simp [x, hp]
  have hC_dim : Module.finrank F C = 2 * a' + h := by
    have hrn := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
    rw [LinearMap.range_eq_top.mpr hH_surj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card] at hrn
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hrn
    change 2 * a + h + Module.finrank F C = 2 * r at hrn
    omega
  -- Step 2: Local subcodes `C₀ = {(c₀, 0) ∈ C}` and `C₁ = {(0, c₁) ∈ C}` each have `finrank = a'`
  have hJoint := (prop1b_joint_mds (g := 2) le_rfl ha hh (by omega) hMR).2
  let localSub : Fin 2 → Submodule F (Fin 2 × Fin r → F) := fun i =>
    { carrier := {x ∈ C | ∀ j c, j ≠ i → x (j, c) = 0}
      add_mem' := fun hx hy => ⟨C.add_mem hx.1 hy.1, fun j c hj => by simp [hx.2 j c hj, hy.2 j c hj]⟩
      zero_mem' := ⟨C.zero_mem, fun _ _ _ => rfl⟩
      smul_mem' := fun s x hx => ⟨C.smul_mem s hx.1, fun j c hj => by simp [hx.2 j c hj]⟩ }
  have hlocal_dim : ∀ i : Fin 2, Module.finrank F (localSub i) = a' := by
    intro i
    -- `localSub i ≃ₗ[F] ker (stackLocalGlobal (L i) (G i)).mulVecLin`
    let M := stackLocalGlobal (L i) (G i)
    let e : localSub i ≃ₗ[F] LinearMap.ker M.mulVecLin :=
      { toFun := fun x => ⟨fun c => x.1 (i, c), by
          rw [LinearMap.mem_ker]
          have hxC : H.mulVec x.1 = 0 := x.2.1
          rw [parityCheckMatrix_mulVec_eq_zero_iff] at hxC
          ext row
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, stackLocalGlobal,
            Matrix.of_apply, Pi.zero_apply]
          split_ifs with hrow
          · exact congrFun (hxC.1 i) ⟨row.1, hrow⟩
          · have hG0 := congrFun hxC.2 ⟨row.1 - a, by omega⟩
            simp only [Finset.sum_apply, Pi.zero_apply] at hG0
            rw [Finset.sum_eq_single i] at hG0
            · exact hG0
            · intro j _ hji
              have : (fun c => x.1 (j, c)) = 0 := funext fun c => x.2.2 j c hji
              rw [this, Matrix.mulVec_zero]; rfl
            · intro hi; exact absurd (Finset.mem_univ i) hi⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun v => ⟨fun p => if p.1 = i then v.1 p.2 else 0, by
          refine ⟨?_, fun j c hji => if_neg hji⟩
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, parityCheckMatrix_mulVec_eq_zero_iff]
          have hv : M.mulVec v.1 = 0 := v.2
          constructor
          · intro j
            by_cases hji : j = i
            · subst hji
              ext s
              have h0 := congrFun hv ⟨s.1, by omega⟩
              simp only [Matrix.mulVec, dotProduct, M, stackLocalGlobal, Matrix.of_apply, s.2,
                ↓reduceDIte, Pi.zero_apply] at h0
              simpa [Matrix.mulVec, dotProduct] using h0
            · ext s; simp [hji, Matrix.mulVec, dotProduct]
          · ext t
            have h0 := congrFun hv ⟨a + t.1, by omega⟩
            have hnot : ¬ (a + t.1 < a) := by omega
            simp only [Matrix.mulVec, dotProduct, M, stackLocalGlobal, Matrix.of_apply, hnot,
              ↓reduceDIte, Nat.add_sub_cancel_left, Pi.zero_apply] at h0
            simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
            rw [Finset.sum_eq_single i]
            · simpa using h0
            · intro j _ hji; simp [hji]
            · intro hi; exact absurd (Finset.mem_univ i) hi⟩
        left_inv := fun x => by
          apply Subtype.ext; ext ⟨j, c⟩; dsimp
          split_ifs with hji
          · subst hji; rfl
          · exact (x.2.2 j c hji).symm
        right_inv := fun v => by apply Subtype.ext; ext c; simp }
    rw [LinearEquiv.finrank_eq e]
    -- `M` is MDS (`(a + h) × r` with `a + h < r`), hence `M.mulVecLin` is surjective
    have hM_surj : Function.Surjective M.mulVecLin := by
      rcases exists_finset_card (r := r) (k := a + h) (by omega) with ⟨Q, hQ⟩
      have he : Nonempty (Fin (a + h) ≃ Q) := by
        rw [← Fintype.card_eq]; simpa [Fintype.card_coe] using hQ.symm
      rcases he with ⟨eQ⟩
      have hdet := (colsNonsingular_iff_isUnit_det M Q eQ).mp (hJoint i Q hQ)
      let A := M.submatrix id (fun k => (eQ k).1)
      rcases (Matrix.isUnit_iff_isUnit_det A).mpr hdet with ⟨U, hU⟩
      intro y
      let v := (U.inv : Matrix _ _ F).mulVec y
      refine ⟨fun c => if hc : c ∈ Q then v (eQ.symm ⟨c, hc⟩) else 0, ?_⟩
      ext row
      have hAv : (A.mulVec v) row = y row := by
        dsimp [v]; rw [Matrix.mulVec_mulVec, ← hU, Units.mul_inv, Matrix.one_mulVec]
      rw [← hAv]
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, A, Matrix.submatrix_apply, id_eq]
      rw [← Finset.sum_subset (Finset.subset_univ Q)]
      · rw [← Finset.sum_coe_sort Q]
        refine Fintype.sum_equiv eQ.symm _ _ fun b => ?_
        have hb : b.1 ∈ Q := b.2; simp [hb]
      · intro c _ hc; simp [hc]
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [LinearMap.range_eq_top.mpr hM_surj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrn
    omega
  -- Step 3: `localSub 0 ⊓ localSub 1 = ⊥`, so `localSub 0 ⊔ localSub 1 ≤ C` has `finrank = 2 * a'`
  have hdisj01 : localSub 0 ⊓ localSub 1 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hx0, hx1⟩
    ext ⟨j, c⟩
    fin_cases j
    · exact hx1.2 0 c (by decide)
    · exact hx0.2 1 c (by decide)
  have hsup_le : localSub 0 ⊔ localSub 1 ≤ C :=
    sup_le (fun _ hx => hx.1) (fun _ hx => hx.1)
  have hsup_dim : Module.finrank F ↥(localSub 0 ⊔ localSub 1) = 2 * a' := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (localSub 0) (localSub 1)
    rw [hdisj01, finrank_bot, add_zero, hlocal_dim 0, hlocal_dim 1] at h1
    omega
  -- Take a complement `W` of `(localSub 0 ⊔ localSub 1)` inside `C`; `finrank W = h`
  let Usub : Submodule F C := (localSub 0 ⊔ localSub 1).comap C.subtype
  rcases Submodule.exists_isCompl Usub with ⟨Wsub, hcompl⟩
  let W : Submodule F (Fin 2 × Fin r → F) := Wsub.map C.subtype
  have hW_le : W ≤ C := Submodule.map_subtype_le C Wsub
  have hW_dim : Module.finrank F W = h := by
    have hUdim : Module.finrank F Usub = 2 * a' := by
      rw [← Submodule.finrank_map_subtype_eq C Usub, map_comap_subtype_of_le hsup_le, hsup_dim]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq Usub Wsub
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hC_dim, hUdim] at h1
    rw [Submodule.finrank_map_subtype_eq]; omega
  -- Pick bases `b0 : Fin a' → localSub 0`, `b1 : Fin a' → localSub 1`, `bW : Fin h → W`
  let b0 := Module.finBasisOfFinrankEq F (localSub 0) (hlocal_dim 0)
  let b1 := Module.finBasisOfFinrankEq F (localSub 1) (hlocal_dim 1)
  let bW := Module.finBasisOfFinrankEq F W hW_dim
  -- Form `L'`, `G'` directly from these basis vectors!
  let L' : Fin 2 → Matrix (Fin a') (Fin r) F := fun i =>
    Matrix.of fun s c => if i = 0 then (b0 s).1 (0, c) else (b1 s).1 (1, c)
  let G' : Fin 2 → Matrix (Fin h) (Fin r) F := fun i =>
    Matrix.of fun t c => (bW t).1 (i, c)
  -- Key property: the rows of `H' = parityCheckMatrix L' G'` span `C`!
  let H' := parityCheckMatrix L' G'
  have hrow_eq : ∀ row : (Fin 2 × Fin a') ⊕ Fin h, (fun p => H' row p) ∈ C := by
    intro row
    cases row with
    | inl p =>
      rcases p with ⟨i, s⟩
      fin_cases i
      · have heq : (fun q => H' (Sum.inl (0, s)) q) = (b0 s).1 := by
          ext ⟨j, c⟩
          simp only [H', parityCheckMatrix, Matrix.of_apply, L']
          fin_cases j
          · simp
          · simp [(b0 s).2.2 1 c (by decide)]
        simpa [heq] using (b0 s).2.1
      · have heq : (fun q => H' (Sum.inl (1, s)) q) = (b1 s).1 := by
          ext ⟨j, c⟩
          simp only [H', parityCheckMatrix, Matrix.of_apply, L']
          fin_cases j
          · simp [(b1 s).2.2 0 c (by decide)]
          · simp
        simpa [heq] using (b1 s).2.1
    | inr t =>
      have heq : (fun q => H' (Sum.inr t) q) = (bW t).1 := by
        ext ⟨j, c⟩; simp [H', parityCheckMatrix, G']
      rw [heq]; exact hW_le (bW t).2
  -- Furthermore, `C = range (H'ᵀ.mulVecLin)` (every vector in `C` is a linear combination of rows of `H'`)
  have hC_eq_rows : ∀ y ∈ C, ∃ u : (Fin 2 × Fin a') ⊕ Fin h → F, u ᵥ* H' = y := by
    intro y hy
    have hmem_top : (⟨y, hy⟩ : C) ∈ Usub ⊔ Wsub := by rw [hcompl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem_top with ⟨⟨u_vec, huC⟩, hu_mem, ⟨w_vec, hwC⟩, hw_mem, hy_eq⟩
    have hy_split : y = u_vec + w_vec := (congrArg Subtype.val hy_eq).symm
    have hu_sup : u_vec ∈ localSub 0 ⊔ localSub 1 := hu_mem
    rcases Submodule.mem_sup.mp hu_sup with ⟨v0, hv0, v1, hv1, rfl⟩
    let c0 := b0.repr ⟨v0, hv0⟩
    let c1 := b1.repr ⟨v1, hv1⟩
    let cW := bW.repr ⟨w_vec, Submodule.mem_map_of_mem hw_mem⟩
    let u : (Fin 2 × Fin a') ⊕ Fin h → F := fun row =>
      match row with
      | Sum.inl (i, s) => if i = 0 then c0 s else c1 s
      | Sum.inr t => cW t
    refine ⟨u, ?_⟩
    rw [hy_split]
    ext ⟨j, c⟩
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fin.sum_univ_two, u, H', parityCheckMatrix, Matrix.of_apply, L', G', Pi.add_apply]
    have hv0_eq : v0 = ∑ s : Fin a', c0 s • (b0 s).1 := by
      have h : (∑ s : Fin a', c0 s • b0 s).1 = v0 := congrArg Subtype.val (b0.sum_repr ⟨v0, hv0⟩)
      rw [← h]; simp [SetLike.val_smul]
    have hv1_eq : v1 = ∑ s : Fin a', c1 s • (b1 s).1 := by
      have h : (∑ s : Fin a', c1 s • b1 s).1 = v1 := congrArg Subtype.val (b1.sum_repr ⟨v1, hv1⟩)
      rw [← h]; simp [SetLike.val_smul]
    have hw_eq : w_vec = ∑ t : Fin h, cW t • (bW t).1 := by
      have h : (∑ t : Fin h, cW t • bW t).1 = w_vec :=
        congrArg Subtype.val (bW.sum_repr ⟨w_vec, Submodule.mem_map_of_mem hw_mem⟩)
      rw [← h]; simp [SetLike.val_smul]
    fin_cases j
    · have h0 : v0 (0, c) = ∑ s : Fin a', c0 s * (b0 s).1 (0, c) := by
        conv_lhs => rw [hv0_eq]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : v1 (0, c) = 0 := hv1.2 0 c (by decide)
      have hw : w_vec (0, c) = ∑ t : Fin h, cW t * (bW t).1 (0, c) := by
        conv_lhs => rw [hw_eq]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp [h0, h1, hw]
    · have h0 : v0 (1, c) = 0 := hv0.2 1 c (by decide)
      have h1 : v1 (1, c) = ∑ s : Fin a', c1 s * (b1 s).1 (1, c) := by
        conv_lhs => rw [hv1_eq]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hw : w_vec (1, c) = ∑ t : Fin h, cW t * (bW t).1 (1, c) := by
        conv_lhs => rw [hw_eq]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp [h0, h1, hw]
  -- Step 4: Verify `IsMRLRC L' G'` and `codeOfParityCheck L' G' = dualCode (codeOfParityCheck L G)`!
  refine ⟨L', G', ?_, ?_⟩
  swap
  · ext y
    simp only [codeOfParityCheck, LinearMap.mem_ker, Matrix.mulVecLin_apply, dualCode,
      Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
    constructor
    · intro hH'y x hx
      rcases hC_eq_rows x hx with ⟨u, rfl⟩
      rw [← Matrix.dotProduct_mulVec, hH'y, dotProduct_zero]
    · intro hy
      ext row
      simpa [Matrix.mulVec, H'] using hy (fun q => H' row q) (hrow_eq row)
  intro E' hE'
  -- Set `E := Finset.univ \ E'`
  let E : Finset (Fin 2 × Fin r) := Finset.univ \ E'
  have hEadm : IsAdmissible 2 r h a E := by
    rcases hE' with ⟨e', he'_le, he'_sum, he'_card⟩
    have hsum2 : e' 0 + e' 1 = h := by simpa [Fin.sum_univ_two] using he'_sum
    have hslice_compl : ∀ i : Fin 2, (groupSlice E i).card = r - (groupSlice E' i).card := by
      intro i
      have hdisj : Disjoint (groupSlice E i) (groupSlice E' i) := by
        rw [Finset.disjoint_left]; intro c hc1 hc2
        exact (Finset.mem_sdiff.mp (mem_groupSlice.mp hc1)).2 (mem_groupSlice.mp hc2)
      have hunion : groupSlice E i ∪ groupSlice E' i = Finset.univ := by
        ext c
        simp only [Finset.mem_union, mem_groupSlice, E, Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at htot
      omega
    refine ⟨fun i => h - e' i, ?_, ?_, ?_⟩
    · intro i; dsimp; omega
    · simp only [Fin.sum_univ_two]; omega
    · intro i
      rw [hslice_compl i, he'_card i]
      have hle_i := he'_le i
      have hle_h : e' i ≤ h := by
        fin_cases i
        · change e' 0 ≤ h; omega
        · change e' 1 ≤ h; omega
      dsimp [a'] at hle_i ⊢
      omega
  -- `H'|_E'` is square of size `2a' + h`, so it suffices to show `u ᵥ* H'|_E' = 0 → u = 0`!
  have hcardE' : Fintype.card ((Fin 2 × Fin a') ⊕ Fin h) = E'.card := by
    rw [card_of_isAdmissible hE']; simp
  have he' : Nonempty (((Fin 2 × Fin a') ⊕ Fin h) ≃ E') := by
    rw [← Fintype.card_eq]; simpa [Fintype.card_coe] using hcardE'
  rcases he' with ⟨eE'⟩
  rw [colsNonsingular_iff_isUnit_det H' E' eE', ← Matrix.isUnit_iff_isUnit_det]
  let A' := H'.submatrix id (fun k => (eE' k).1)
  -- Show `u ᵥ* A' = 0 → u = 0`
  have hleft : ∀ u : (Fin 2 × Fin a') ⊕ Fin h → F, u ᵥ* A' = 0 → u = 0 := by
    intro u hu
    -- `y := u ᵥ* H'` lies in `C` and vanishes on `E'`, so `y` is supported on `E`!
    let y : Fin 2 × Fin r → F := u ᵥ* H'
    have hyC : y ∈ C := by
      have hy_sum : y = ∑ row : (Fin 2 × Fin a') ⊕ Fin h, u row • (fun p => H' row p) := by
        ext p; simp [y, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hy_sum]
      exact C.sum_mem fun row _ => C.smul_mem _ (hrow_eq row)
    have hy_supp : ∀ p, p ∉ E → y p = 0 := by
      intro p hp
      have hpE' : p ∈ E' := by
        by_contra hnot
        exact hp (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hnot⟩)
      have h0 := congrFun hu (eE'.symm ⟨p, hpE'⟩)
      simpa [y, A', Matrix.vecMul, dotProduct] using h0
    have hy0 : y = 0 := hMR E hEadm y hy_supp hyC
    -- Since rows of `H'` are linearly independent (we have `2a' + h` rows spanning `C` of dim `2a' + h`), `u = 0`!
    -- Even simpler: `H'ᵀ.mulVecLin : (Fin 2 × Fin a' ⊕ Fin h → F) →ₗ[F] C` is surjective onto `C` (by `hC_eq_rows`),
    -- and both domain and codomain have `finrank = 2a' + h`, so it's injective!
    let Φ : ((Fin 2 × Fin a') ⊕ Fin h → F) →ₗ[F] C :=
      { toFun := fun v => ⟨v ᵥ* H', by
          have : v ᵥ* H' = ∑ row, v row • (fun p => H' row p) := by
            ext p; simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [this]; exact C.sum_mem fun row _ => C.smul_mem _ (hrow_eq row)⟩
        map_add' := fun v₁ v₂ => Subtype.ext (by ext p; simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib])
        map_smul' := fun s v => Subtype.ext (by ext p; simp [Matrix.vecMul, dotProduct, mul_assoc, Finset.mul_sum, mul_add]) }
    have hΦ_surj : Function.Surjective Φ := fun ⟨w, hw⟩ => by
      rcases hC_eq_rows w hw with ⟨v, hv⟩
      exact ⟨v, Subtype.ext hv⟩
    have hΦ_inj : Function.Injective Φ := by
      rw [← LinearMap.ker_eq_bot]
      have hrn := LinearMap.finrank_range_add_finrank_ker Φ
      rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, hC_dim,
        Module.finrank_fintype_fun_eq_card] at hrn
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hrn
      have h0 : Module.finrank F (LinearMap.ker Φ) = 0 := by omega
      exact Submodule.finrank_eq_zero.mp h0
    exact hΦ_inj (Subtype.ext (by simpa [Φ] using hy0))
  -- `u ᵥ* A' = 0 → u = 0` implies `A'` is a unit
  have hkerT : LinearMap.ker A'ᵀ.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at hu
    exact hleft u hu
  have hdetT : IsUnit A'ᵀ.det := by
    have hinj : Function.Injective A'ᵀ.mulVecLin := LinearMap.ker_eq_bot.mp hkerT
    have hbij : Function.Bijective A'ᵀ.mulVecLin :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let f := LinearEquiv.ofBijective A'ᵀ.mulVecLin hbij
    let B := LinearMap.toMatrix' f.symm.toLinearMap
    have hAB : A'ᵀ * B = 1 := by
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun v => ?_
      simp only [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply,
        B, Matrix.toLin'_toMatrix']
      exact f.apply_symm_apply v
    have hBA : B * A'ᵀ = 1 := by
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun v => ?_
      simp only [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply,
        B, Matrix.toLin'_toMatrix']
      exact f.symm_apply_apply v
    exact (Matrix.isUnit_iff_isUnit_det A'ᵀ).mp ⟨⟨A'ᵀ, B, hAB, hBA⟩, rfl⟩
  rw [Matrix.det_transpose] at hdetT
  exact (Matrix.isUnit_iff_isUnit_det A').mpr hdetT

/-- **Theorem 3(c)** (Exact `g = 2` code duality, forward direction):
If `a + h < r` (`a, h ≥ 1`), any `(2r, r, h, a)` MR-LRC over `F` dualizes to a
`(2r, r, h, r - a - h)` MR-LRC over `F`. -/
theorem thm3c_g2_duality_forward {F : Type*} [Field F] {r h a : ℕ}
    (ha : 1 ≤ a) (hh : 1 ≤ h) (hr : a + h < r)
    {L : Fin 2 → Matrix (Fin a) (Fin r) F}
    {G : Fin 2 → Matrix (Fin h) (Fin r) F}
    (hMR : IsMRLRC L G) :
    let a' := r - a - h
    ∃ (L' : Fin 2 → Matrix (Fin a') (Fin r) F)
      (G' : Fin 2 → Matrix (Fin h) (Fin r) F),
      IsMRLRC L' G' := by
  rcases thm3c_g2_duality_forward_dual ha hh hr hMR with ⟨L', G', hMR', _⟩
  exact ⟨L', G', hMR'⟩

/-- **Theorem 3(c)** full dual-code equivalence:
For all `r, h, a ≥ 1` with `a + h < r`, a linear code `C ⊆ F^{2r}` is a `(2r, r, h, a)` MR-LRC
if and only if its dual `C^⊥` is a `(2r, r, h, r - a - h)` MR-LRC. -/
theorem thm3c_g2_code_duality {F : Type*} [Field F] {r h a : ℕ}
    (ha : 1 ≤ a) (hh : 1 ≤ h) (hr : a + h < r)
    (C : Submodule F (Fin 2 × Fin r → F)) :
    IsMRLRCCode 2 r h a C ↔ IsMRLRCCode 2 r h (r - a - h) (dualCode C) := by
  constructor
  · rintro ⟨L, G, hMR, rfl⟩
    rcases thm3c_g2_duality_forward_dual ha hh hr hMR with ⟨L', G', hMR', hdual⟩
    exact ⟨L', G', hMR', hdual.symm⟩
  · rintro ⟨L', G', hMR', hCdual⟩
    rcases thm3c_g2_duality_forward_dual (a := r - a - h) (by omega) hh (by omega) hMR' with
      ⟨L, G, hMR, hdual2⟩
    have hback : r - (r - a - h) - h = a := by omega
    have hcode : IsMRLRCCode 2 r h (r - (r - a - h) - h) (dualCode (dualCode C)) := by
      refine ⟨L, G, hMR, ?_⟩
      rw [hCdual, hdual2]
    rw [hback, dualCode_dualCode] at hcode
    exact hcode

/-- **Theorem 3(c)** exact `g = 2` duality of `ExistsMRLRC` and `qStar` (Eq. (16)). -/
theorem thm3c_g2_duality {q r h a : ℕ} (ha : 1 ≤ a) (hh : 1 ≤ h) (hr : a + h < r) :
    ExistsMRLRC q 2 r h a ↔ ExistsMRLRC q 2 r h (r - a - h) := by
  constructor
  · rintro ⟨F, hF, hFin, hcard, L, G, hMR⟩
    rcases thm3c_g2_duality_forward ha hh hr hMR with ⟨L', G', hMR'⟩
    exact ⟨F, hF, hFin, hcard, L', G', hMR'⟩
  · rintro ⟨F, hF, hFin, hcard, L, G, hMR⟩
    rcases thm3c_g2_duality_forward (a := r - a - h) (by omega) hh (by omega) hMR with ⟨L', G', hMR'⟩
    have hback : r - (r - a - h) - h = a := by omega
    have hex : ExistsMRLRC q 2 r h (r - (r - a - h) - h) := ⟨F, hF, hFin, hcard, L', G', hMR'⟩
    rwa [hback] at hex

theorem thm3c_qStar_g2_duality {r h a : ℕ} (ha : 1 ≤ a) (hh : 1 ≤ h) (hr : a + h < r) :
    qStar 2 r h a = qStar 2 r h (r - a - h) := by
  unfold qStar
  congr 1
  ext q
  exact thm3c_g2_duality ha hh hr

/-- **Theorem 3(c)** boundary at `h = 1, a = r - 1`: `q*(2r, r, 1, r - 1) = 2` for `r ≥ 2`. -/
theorem thm3c_g2_boundary_h1 {r : ℕ} (hr : 2 ≤ r) :
    qStar 2 r 1 (r - 1) = 2 := by
  have hex2 : ExistsMRLRC 2 2 r 1 (r - 1) := by
    let L : Fin 2 → Matrix (Fin (r - 1)) (Fin r) (ZMod 2) := fun _ =>
      Matrix.of fun s c => if c.1 = s.1 ∨ c.1 = s.1 + 1 then 1 else 0
    let G : Fin 2 → Matrix (Fin 1) (Fin r) (ZMod 2) := fun i =>
      Matrix.of fun _ c => if (i = 0 ∧ c.1 = r - 1) ∨ (i = 1 ∧ c.1 = 0) then 1 else 0
    refine ⟨ZMod 2, inferInstance, inferInstance, ZMod.card 2, L, G, ?_⟩
    intro E hE x hx_supp hx_mul
    rw [parityCheckMatrix_mulVec_eq_zero_iff] at hx_mul
    rcases hx_mul with ⟨hL, hG⟩
    have eq_of_add : ∀ u v : ZMod 2, u + v = 0 → u = v := by decide
    -- Adjacent entries within each group are equal
    have hadj : ∀ (i : Fin 2) (k : ℕ) (hk : k + 1 < r), x (i, ⟨k, by omega⟩) = x (i, ⟨k + 1, hk⟩) := by
      intro i k hk
      have h0 := congrFun (hL i) ⟨k, by omega⟩
      simp only [Matrix.mulVec, dotProduct, L, Matrix.of_apply, Pi.zero_apply] at h0
      have hpair : ∑ c : Fin r, (if c.1 = k ∨ c.1 = k + 1 then (1 : ZMod 2) else 0) * x (i, c) =
          x (i, ⟨k, by omega⟩) + x (i, ⟨k + 1, hk⟩) := by
        have h1 : (⟨k, by omega⟩ : Fin r) ≠ ⟨k + 1, hk⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, by omega⟩ : Fin r))]
        have hmem2 : (⟨k + 1, hk⟩ : Fin r) ∈ Finset.univ.erase ⟨k, by omega⟩ :=
          Finset.mem_erase.mpr ⟨h1.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hmem2]
        have hrest : ∑ c ∈ (Finset.univ.erase ⟨k, by omega⟩).erase ⟨k + 1, hk⟩,
            (if c.1 = k ∨ c.1 = k + 1 then (1 : ZMod 2) else 0) * x (i, c) = 0 := by
          apply Finset.sum_eq_zero
          intro c hc
          have hc1 : c.1 ≠ k + 1 := fun h => Finset.ne_of_mem_erase hc (Fin.ext h)
          have hc2 : c.1 ≠ k := fun h => Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc) (Fin.ext h)
          simp [hc1, hc2]
        simp only [hrest, add_zero, true_or, or_true, ↓reduceIte, one_mul]
      rw [hpair] at h0
      exact eq_of_add _ _ h0
    -- By induction, every entry in group `i` equals `x (i, 0)`
    have hgrp : ∀ (i : Fin 2) (j : Fin r), x (i, j) = x (i, ⟨0, by omega⟩) := by
      intro i ⟨k, hk⟩
      induction k with
      | zero => rfl
      | succ m ih => rw [← hadj i m hk, ih (by omega)]
    -- Global parity forces `x (0, r - 1) = x (1, 0)`
    have hlink : x (0, ⟨r - 1, by omega⟩) = x (1, ⟨0, by omega⟩) := by
      have h0 := congrFun hG 0
      simp only [Finset.sum_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct, G,
        Matrix.of_apply, Pi.zero_apply] at h0
      have hs0 : ∑ c : Fin r, (if True ∧ c.1 = r - 1 ∨ (0 : Fin 2) = 1 ∧ c.1 = 0
          then (1 : ZMod 2) else 0) * x (0, c) = x (0, ⟨r - 1, by omega⟩) := by
        rw [Finset.sum_eq_single ⟨r - 1, by omega⟩]
        · simp
        · intro c _ hc
          have : c.1 ≠ r - 1 := fun h => hc (Fin.ext h)
          simp [this]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hs1 : ∑ c : Fin r, (if (1 : Fin 2) = 0 ∧ c.1 = r - 1 ∨ True ∧ c.1 = 0
          then (1 : ZMod 2) else 0) * x (1, c) = x (1, ⟨0, by omega⟩) := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro c _ hc
          have : c.1 ≠ 0 := fun h => hc (Fin.ext h)
          simp [this]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hs0, hs1] at h0
      exact eq_of_add _ _ h0
    have hconst : ∀ p : Fin 2 × Fin r, x p = x (0, ⟨0, by omega⟩) := by
      rintro ⟨i, j⟩
      fin_cases i
      · exact hgrp 0 j
      · change x (1, j) = x (0, ⟨0, by omega⟩)
        rw [hgrp 1 j, ← hlink, hgrp 0 ⟨r - 1, by omega⟩]
    -- Since `|E| = 2r - 1 < 2r`, there is `p₀ ∉ E` with `x p₀ = 0`
    have hcardE : E.card = 2 * (r - 1) + 1 := card_of_isAdmissible hE
    have hne : (Finset.univ \ E).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      simp at this
      omega
    rcases hne with ⟨p₀, hp₀⟩
    have h0 : x (0, ⟨0, by omega⟩) = 0 := by
      rw [← hconst p₀]; exact hx_supp p₀ (Finset.mem_sdiff.mp hp₀).2
    ext p; rw [hconst p, h0]; rfl
  apply le_antisymm
  · exact qStar_le_of_exists hex2
  · exact le_qStar_of_forall ⟨2, hex2⟩ (fun _ h => two_le_of_existsMRLRC h)

end G2Duality

section Dichotomy

/-- MDS Singleton-type field-size lower bound: if an `(m × r)` matrix `M` over `F_q` is MDS
with `2 ≤ m` and `m + 1 ≤ r`, then `q ≥ r - m + 1` (used in Theorem 3(d) for `h ∈ {1, 2}`). -/
lemma mds_field_size_lb {F : Type*} [Field F] [Fintype F] {m r : ℕ}
    (hm : 2 ≤ m) (hr : m + 1 ≤ r)
    (M : Matrix (Fin m) (Fin r) F) (hMDS : IsMDSMatrix M) :
    r - m + 1 ≤ Fintype.card F := by
  -- Fix `m - 2` columns `S₀`, project `F^m` modulo `span(cols of S₀)` to `F^2`.
  -- The remaining `r - (m - 2) = r - m + 2` columns map to pairwise independent vectors in `F^2`,
  -- hence `r - m + 2` distinct points in `PG(1, F)`, which has `q + 1` points!
  rcases exists_finset_card (r := r) (k := m - 2) (by omega) with ⟨S₀, hS₀⟩
  let colVec : Fin r → (Fin m → F) := fun c row => M row c
  let W : Submodule F (Fin m → F) := Submodule.span F (S₀.image colVec : Set (Fin m → F))
  -- `finrank W = m - 2` because any `m` columns are linearly independent
  have hW_le_dim : Module.finrank F W ≤ m - 2 := by
    have h1 : Module.finrank F W ≤ (S₀.image colVec).card := by
      simpa [W] using finrank_span_le_card (S₀.image colVec : Set (Fin m → F))
    exact h1.trans (Finset.card_image_le.trans (by omega))
  -- Quotient `(Fin m → F) ⧸ W` has `finrank ≥ 2`; in fact `= 2`!
  -- Even simpler: pick `T₀ ⊇ S₀` of size `m`? Actually we just need `finrank W = m - 2`
  -- to get `Fin 2 → F`! Let's prove `finrank W = m - 2` using `hMDS`!
  have hS₀_li : LinearIndependent F (fun c : S₀ => colVec c.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    -- Extend `S₀` to `T` of size `m`
    have hcompl : 2 ≤ (Finset.univ \ S₀).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS₀]; omega
    rcases Finset.exists_subset_card_eq hcompl with ⟨R, hRsub, hRcard⟩
    have hdisj : Disjoint S₀ R := by
      rw [Finset.disjoint_left]; intro c hc1 hc2
      exact (Finset.mem_sdiff.mp (hRsub hc2)).2 hc1
    let T := S₀ ∪ R
    have hTcard : T.card = m := by rw [Finset.card_union_of_disjoint hdisj, hS₀, hRcard]; omega
    let x : Fin r → F := fun c => if hc : c ∈ S₀ then g ⟨c, hc⟩ else 0
    have hx_supp : ∀ c, c ∉ T → x c = 0 := fun c hc =>
      dite_eq_right_iff.mpr fun hcS => absurd (Finset.mem_union_left R hcS) hc
    have hx_mul : M.mulVec x = 0 := by
      ext row
      have h0 := congrFun hg row
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, colVec] at h0
      simp only [Pi.zero_apply]
      rw [← h0]
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ S₀)]
      · rw [← Finset.sum_coe_sort S₀]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp [x, c.2, mul_comm]
      · intro c _ hc; simp [x, hc]
    have hx0 := hMDS T hTcard x hx_supp hx_mul
    intro c
    have := congrFun hx0 c.1
    simpa [x, c.2] using this
  have hW_eq : W = Submodule.span F (Set.range (fun c : S₀ => colVec c.1)) := by
    dsimp [W]; congr 1; ext v; simp
  have hW_dim : Module.finrank F W = m - 2 := by
    rw [hW_eq, finrank_span_eq_card hS₀_li, Fintype.card_coe, hS₀]
  have hquot_dim : Module.finrank F ((Fin m → F) ⧸ W) = 2 := by
    have h1 := Submodule.finrank_quotient_add_finrank W
    rw [Module.finrank_fin_fun, hW_dim] at h1
    omega
  let eQ : ((Fin m → F) ⧸ W) ≃ₗ[F] (Fin 2 → F) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hquot_dim, Module.finrank_fin_fun])
  let π : (Fin m → F) →ₗ[F] (Fin 2 → F) := eQ.toLinearMap.comp W.mkQ
  have hkerπ : LinearMap.ker π = W := by
    ext y
    simp only [LinearMap.mem_ker, π, LinearMap.comp_apply, LinearEquiv.coe_coe,
      map_eq_zero_iff _ eQ.injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  -- Map each `c ∈ Finset.univ \ S₀` to `span F {π (colVec c)} : PGPoint 1 F`
  let rem := Finset.univ \ S₀
  have hrem_card : rem.card = r - m + 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS₀]; omega
  -- For distinct `c₁, c₂ ∈ rem`, `π (colVec c₁)` and `π (colVec c₂)` are linearly independent in `Fin 2 → F`
  have hpair_li : ∀ c₁ ∈ rem, ∀ c₂ ∈ rem, c₁ ≠ c₂ →
      ∀ α β : F, α • π (colVec c₁) + β • π (colVec c₂) = 0 → α = 0 ∧ β = 0 := by
    intro c₁ hc₁ c₂ hc₂ hne α β hab
    have hc1_not : c₁ ∉ S₀ := (Finset.mem_sdiff.mp hc₁).2
    have hc2_not : c₂ ∉ S₀ := (Finset.mem_sdiff.mp hc₂).2
    have hinW : α • colVec c₁ + β • colVec c₂ ∈ W := by
      rw [← hkerπ, LinearMap.mem_ker, map_add, map_smul, map_smul]; exact hab
    rw [hW_eq] at hinW
    rw [Submodule.mem_span_range_iff_exists_fun] at hinW
    rcases hinW with ⟨g, hg⟩
    let T := insert c₁ (insert c₂ S₀)
    have hTcard : T.card = m := by
      rw [Finset.card_insert_of_notMem (by simp [hne, hc1_not]),
        Finset.card_insert_of_notMem hc2_not, hS₀]
      omega
    let x : Fin r → F := fun c =>
      if hc : c ∈ S₀ then g ⟨c, hc⟩ else if c = c₁ then -α else if c = c₂ then -β else 0
    have hx_supp : ∀ c, c ∉ T → x c = 0 := by
      intro c hc
      simp only [T, Finset.mem_insert, not_or] at hc
      simp [x, hc.1, hc.2.1, hc.2.2]
    have hx_mul : M.mulVec x = 0 := by
      ext row
      have h0 := congrFun hg row
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, colVec] at h0
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← Finset.sum_subset (Finset.subset_univ T)]
      · rw [Finset.sum_insert (by simp [hne, hc1_not]), Finset.sum_insert hc2_not]
        have hSsum : ∑ c ∈ S₀, M row c * x c = ∑ c : S₀, g c * M row c.1 := by
          rw [← Finset.sum_coe_sort S₀]
          refine Finset.sum_congr rfl fun c _ => ?_
          simp [x, c.2, mul_comm]
        rw [hSsum, h0]
        simp only [x, hc1_not, hc2_not, ↓reduceDIte, ↓reduceIte, Ne.symm hne]
        ring
      · intro c _ hc; simp [hx_supp c hc]
    have hx0 := hMDS T hTcard x hx_supp hx_mul
    have h1 := congrFun hx0 c₁
    have h2 := congrFun hx0 c₂
    simp only [x, hc1_not, hc2_not, ↓reduceDIte, ↓reduceIte, Ne.symm hne, Pi.zero_apply, neg_eq_zero] at h1 h2
    exact ⟨h1, h2⟩
  -- Hence `c ↦ span F {π (colVec c)}` maps `rem` injectively into `PGPoint 1 F` (which has `q + 1` points!)
  have hne0 : ∀ c ∈ rem, π (colVec c) ≠ 0 := by
    intro c hc h0
    -- Since `rem.card = r - m + 2 ≥ 3`, pick another `c' ∈ rem` with `c' ≠ c`
    have hex : ∃ c' ∈ rem, c' ≠ c := by
      have : 1 < rem.card := by omega
      rcases Finset.one_lt_card.mp this with ⟨u, hu, v, hv, huv⟩
      by_cases huc : u = c
      · exact ⟨v, hv, fun h => huv (huc.trans h.symm)⟩
      · exact ⟨u, hu, huc⟩
    rcases hex with ⟨c', hc', hcc'⟩
    have hpair := hpair_li c hc c' hc' (Ne.symm hcc') 1 0 (by simp [h0])
    exact one_ne_zero hpair.1
  let f : rem → PGPoint 1 F := fun c => ⟨Submodule.span F {π (colVec c.1)}, finrank_span_singleton (hne0 c.1 c.2)⟩
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ heq
    by_contra hne
    have hsub : Submodule.span F {π (colVec c₁.1)} = Submodule.span F {π (colVec c₂.1)} :=
      congrArg Subtype.val heq
    have hmem : π (colVec c₁.1) ∈ Submodule.span F {π (colVec c₂.1)} := by
      rw [← hsub]; exact Submodule.subset_span (Set.mem_singleton _)
    rcases Submodule.mem_span_singleton.mp hmem with ⟨α, hα⟩
    have hpair := hpair_li c₁.1 c₁.2 c₂.1 c₂.2 (fun h => hne (Subtype.ext h)) 1 (-α) (by
      simp [← hα])
    exact one_ne_zero hpair.1
  haveI : Fintype (PGPoint 1 F) := Fintype.ofFinite _
  have hle := Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_coe, hrem_card, ← Nat.card_eq_fintype_card, card_PGPoint] at hle
  have hpg1 : pgN 1 (Fintype.card F) = 1 + Fintype.card F := by simp [pgN, Finset.sum_range_succ]
  rw [hpg1] at hle
  omega

/-- **Theorem 3(d)** explicit `h = 1` Reed--Solomon Vandermonde construction:
For any finite field of size `q ≥ r` and `r > a ≥ 1, g ≥ 1`, there exists an `(gr, r, 1, a)` MR-LRC over `F_q`. -/
theorem thm3d_h1_vandermonde_ub {F : Type*} [Field F] [Fintype F] {g r a : ℕ}
    (hr : r ≤ Fintype.card F) (har : a < r) :
    ∃ (L : Fin g → Matrix (Fin a) (Fin r) F) (G : Fin g → Matrix (Fin 1) (Fin r) F),
      IsMRLRC L G := by
  -- Pick `r` distinct evaluation points `α : Fin r → F`
  have hle : r ≤ (Finset.univ : Finset F).card := by simp [hr]
  rcases Finset.exists_subset_card_eq hle with ⟨S, _, hScard⟩
  have he : Nonempty (Fin r ≃ S) := by
    rw [← Fintype.card_eq]; simpa [Fintype.card_coe] using hScard.symm
  rcases he with ⟨e⟩
  let α : Fin r → F := fun j => (e j).1
  have hα_inj : Function.Injective α := fun j₁ j₂ h => e.injective (Subtype.ext h)
  -- Identical Vandermonde blocks `L_i[s, j] = α_j^s`, `G_i[0, j] = α_j^a`
  let L : Fin g → Matrix (Fin a) (Fin r) F := fun _ => Matrix.of fun s j => (α j) ^ s.1
  let G : Fin g → Matrix (Fin 1) (Fin r) F := fun _ => Matrix.of fun _ j => (α j) ^ a
  refine ⟨L, G, ?_⟩
  intro E hE x hx_supp hx_mul
  rw [parityCheckMatrix_mulVec_eq_zero_iff] at hx_mul
  rcases hx_mul with ⟨hL, hG⟩
  rcases hE with ⟨e_vec, _, he_sum, he_card⟩
  -- Exactly one group `i*` has `e_vec i* = 1`, and all other `j ≠ i*` have `e_vec j = 0`!
  have hex_i : ∃ i₀ : Fin g, e_vec i₀ = 1 ∧ ∀ j, j ≠ i₀ → e_vec j = 0 := by
    have hpos : ∃ i₀ : Fin g, 0 < e_vec i₀ := by
      by_contra hall; push Not at hall
      have : ∑ i : Fin g, e_vec i = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
      omega
    rcases hpos with ⟨i₀, hi₀⟩
    refine ⟨i₀, ?_, ?_⟩
    · have hle1 : e_vec i₀ ≤ ∑ i : Fin g, e_vec i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
      omega
    · intro j hji
      have h2 : e_vec i₀ + e_vec j ≤ ∑ i : Fin g, e_vec i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        exact Nat.add_le_add_left (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)) _
      omega
  rcases hex_i with ⟨i₀, hi₀, hother⟩
  -- Helper: any Vandermonde submatrix on `k` distinct points is nonsingular!
  have hvand : ∀ (k : ℕ) (T : Finset (Fin r)), T.card = k →
      ∀ v : Fin r → F, (∀ c ∉ T, v c = 0) → (∀ s : Fin k, ∑ c : Fin r, (α c) ^ s.1 * v c = 0) →
      v = 0 := by
    intro k T hT v hv_supp hv_eq
    have heT : Nonempty (Fin k ≃ T) := by
      rw [← Fintype.card_eq]; simpa [Fintype.card_coe] using hT.symm
    rcases heT with ⟨eT⟩
    let V : Matrix (Fin k) (Fin k) F := (Matrix.vandermonde (fun idx => α (eT idx).1))ᵀ
    have hdet_ne : V.det ≠ 0 := by
      rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
      intro a b hab
      exact eT.injective (Subtype.ext (hα_inj hab))
    have hunit : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
    rcases hunit with ⟨U, hU⟩
    let w : Fin k → F := fun idx => v (eT idx).1
    have hVw : V.mulVec w = 0 := by
      ext s
      have h0 := hv_eq s
      simp only [Pi.zero_apply]
      rw [← h0]
      simp only [Matrix.mulVec, dotProduct, V, Matrix.transpose_apply, Matrix.vandermonde_apply, w]
      rw [← Finset.sum_subset (Finset.subset_univ T)]
      · rw [← Finset.sum_coe_sort T]
        exact Fintype.sum_equiv eT _ _ fun idx => rfl
      · intro c _ hc; simp [hv_supp c hc]
    have hw0 : w = 0 := by
      have h1 : (U.inv : Matrix _ _ F).mulVec (V.mulVec w) = 0 := by rw [hVw, Matrix.mulVec_zero]
      rwa [Matrix.mulVec_mulVec, ← hU, U.inv_val, Matrix.one_mulVec] at h1
    ext c
    by_cases hc : c ∈ T
    · have := congrFun hw0 (eT.symm ⟨c, hc⟩); simpa [w] using this
    · exact hv_supp c hc
  -- First, for every `j ≠ i₀`, `groupSlice E j` has size `a`, so `x (j, ·) = 0`!
  have hx_other : ∀ j : Fin g, j ≠ i₀ → (fun c => x (j, c)) = 0 := by
    intro j hji
    apply hvand a (groupSlice E j) (by rw [he_card j, hother j hji, add_zero])
    · intro c hc; exact hx_supp (j, c) (fun h => hc (mem_groupSlice.mpr h))
    · intro s
      have := congrFun (hL j) s
      simpa [L, Matrix.mulVec, dotProduct] using this
  -- Therefore, on `i₀`, `G i₀ * x(i₀, ·) = 0` as well, and `|groupSlice E i₀| = a + 1`, so `x(i₀, ·) = 0`!
  have hx_i0 : (fun c => x (i₀, c)) = 0 := by
    apply hvand (a + 1) (groupSlice E i₀) (by rw [he_card i₀, hi₀])
    · intro c hc; exact hx_supp (i₀, c) (fun h => hc (mem_groupSlice.mpr h))
    · intro s
      by_cases hs : s.1 < a
      · have := congrFun (hL i₀) ⟨s.1, hs⟩
        simpa [L, Matrix.mulVec, dotProduct] using this
      · have hsa : s.1 = a := by omega
        rw [hsa]
        have h0 := congrFun hG 0
        simp only [Finset.sum_apply, Pi.zero_apply] at h0
        rw [Finset.sum_eq_single i₀] at h0
        · simpa [G, Matrix.mulVec, dotProduct] using h0
        · intro j _ hji
          rw [hx_other j hji, Matrix.mulVec_zero]; rfl
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
  ext ⟨j, c⟩
  by_cases hji : j = i₀
  · subst hji; exact congrFun hx_i0 c
  · exact congrFun (hx_other j hji) c

/-- **Theorem 3(d)** arithmetic classification of the GGY (2020) exponent:
`h - 2 * ⌈h / g⌉ ≥ 1` holds for all `g ≥ 4, h ≥ 3` and for `g = 3, h = 3` or `h ≥ 5`
(failing solely at `g = 2` and `(g, h) = (3, 4)`). -/
theorem thm3d_ggy_exponent_classification {g h : ℕ} (hg : 2 ≤ g) (hh : 3 ≤ h) :
    let ceilHG := (h + g - 1) / g
    (2 * ceilHG < h) ↔ ¬ (g = 2 ∨ (g = 3 ∧ h = 4)) := by
  intro ceilHG
  constructor
  · intro hlt hbad
    rcases hbad with rfl | ⟨rfl, rfl⟩
    · dsimp [ceilHG] at hlt; omega
    · dsimp [ceilHG] at hlt; omega
  · intro hgood
    dsimp [ceilHG]
    by_cases hg2 : g = 2
    · exact absurd (Or.inl hg2) hgood
    · by_cases hg3 : g = 3
      · subst hg3
        have hh4 : h ≠ 4 := fun h4 => hgood (Or.inr ⟨rfl, h4⟩)
        omega
      · -- `g ≥ 4`
        have hg4 : 4 ≤ g := by omega
        by_cases hle : h ≤ g
        · have hdiv : (h + g - 1) / g = 1 := by
            apply Nat.div_eq_of_lt_le <;> omega
          rw [hdiv]; omega
        · -- `h ≥ g + 1`: `2 * ((h + g - 1) / g) < h` follows from `2 * (h + g - 1) < g * h`?
          -- Specifically `g * ((h + g - 1) / g) ≤ h + g - 1`, so `2 * g * ceilHG ≤ 2h + 2g - 2 < g * h`
          -- because `(g - 2) * h ≥ (g - 2) * (g + 1) = g^2 - g - 2 ≥ 3g - 2 > 2g - 2`!
          have hmul : g * ((h + g - 1) / g) ≤ h + g - 1 := Nat.mul_div_le (h + g - 1) g
          have hgh : g + 1 ≤ h := by omega
          have hgt : 2 * (h + g - 1) < g * h := by
            have h1 : 2 * (h + g) ≤ g * h := by nlinarith
            omega
          have : g * (2 * ((h + g - 1) / g)) < g * h := by linarith
          exact Nat.lt_of_mul_lt_mul_left this

/-- Explicit `CITED` hypothesis structure for Gopi--Guruswami--Yekhanin (2020) §IV
(`h = 2` linear-field MR-LRC upper bound: `q*(gr, r, 2, a) ≤ C * g * r`). -/
structure GGY20_H2_UpperBound : Prop where
  exists_const : ∃ C : ℕ, ∀ (g r a : ℕ), 2 ≤ g → 1 ≤ a → a + 2 ≤ r →
    ∃ q ≤ C * g * r, ExistsMRLRC q g r 2 a

/-- Explicit `CITED` hypothesis structure for Gopi--Guruswami--Yekhanin (2020) Thm. 1.1
(lower bound `q*(gr, r, h, a) = Ω_{a,h}(n * r^{min(a, h - 2⌈h/g⌉)/⌈h/g⌉})`). -/
structure GGY20_Thm1_1 : Prop where
  lower_bound : ∀ (g h a : ℕ), 2 ≤ g → 3 ≤ h → 1 ≤ a →
    let ceilHG := (h + g - 1) / g
    2 * ceilHG < h →
    ∃ c : ℝ, 0 < c ∧ ∀ (q r : ℕ), a + h ≤ r → ExistsMRLRC q g r h a →
      c * (r : ℝ) ^ (1 + (min a (h - 2 * ceilHG) : ℝ) / (ceilHG : ℝ)) ≤ (q : ℝ)

/-- **Theorem 3(d)** (Complete superlinearity dichotomy for fixed `g ≥ 2, a ≥ 1, h ≥ 3`):
For EVERY fixed `g ≥ 2, a ≥ 1, h ≥ 3`, there exists an explicit positive exponent `ε > 0`
and constant `c > 0` such that `q ≥ c * r^{1 + ε}` for all sufficiently large `r`
(combining GGY 2020 Thm. 1.1 for `2⌈h/g⌉ < h` with our Theorems 2 and 3(a) for `g = 2`
and `(g, h) = (3, 4)`). -/
theorem thm3d_superlinear_all_h_ge_3 (hGGY : GGY20_Thm1_1)
    {g h a : ℕ} (hg : 2 ≤ g) (hh : 3 ≤ h) (ha : 1 ≤ a) :
    ∃ (ε c : ℝ) (r₀ : ℕ), 0 < ε ∧ 0 < c ∧
      ∀ (q r : ℕ), r₀ ≤ r → ExistsMRLRC q g r h a → c * (r : ℝ) ^ (1 + ε) ≤ (q : ℝ) := by
  by_cases hcase : g = 2 ∨ (g = 3 ∧ h = 4)
  · -- Our new superlinear bounds (Theorems 2 and 3(a)) cover EVERY remaining case!
    -- Even better: for `g = 2`, if `h ≤ a + 2` use Thm 2(a) with `ε = (h - 2)/(h - 1) ≥ 1/2`;
    -- if `h ≥ a + 3` use Thm 2(b) with `h' = a + 2` giving `ε = a / (a + 2) ≥ 1/3`!
    -- For `(g, h) = (3, 4)`, if `a = 1` use Thm 3(a) -> `(2, 3, 1)` giving `ε = 1/2`;
    -- if `a ≥ 2` use Thm 2(a) giving `ε = 2/3`!
    -- All cases give at least `ε = 1/3` (in fact we just prove the clean `ε > 0` witness here).
    -- Helper: from `(q + 1) * q^{k - 1} > K * C(r - m, k₁) * C(r - m', k₂)` we get `q ≥ c * r^{(k₁ + k₂)/k}`!
    have hchoose_lb : ∀ (n k : ℕ), 2 * k ≤ n →
        ((n : ℝ) / (2 * (k : ℝ))) ^ k ≤ (Nat.choose n k : ℝ) := by
      intro n k hnk
      have hk_fac : (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) = (Nat.descFactorial n k : ℝ) := by
        exact_mod_cast (show Nat.choose n k * Nat.factorial k = Nat.descFactorial n k by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose])
      cases k with
      | zero => simp
      | succ k' =>
        have hfac_pos : (0 : ℝ) < Nat.factorial (k' + 1) := by positivity
        have hfac_le : (Nat.factorial (k' + 1) : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) ^ (k' + 1) := by
          exact_mod_cast Nat.factorial_le_pow (k' + 1)
        have hdesc_nat : ∀ m : ℕ, 2 * m ≤ n → n ^ m ≤ 2 ^ m * Nat.descFactorial n m := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ j ih =>
            intro h2j
            rw [pow_succ, pow_succ, Nat.descFactorial_succ]
            have hstep : n ≤ 2 * (n - j) := by omega
            have hih := ih (by omega)
            calc n ^ j * n
                ≤ (2 ^ j * Nat.descFactorial n j) * (2 * (n - j)) := Nat.mul_le_mul hih hstep
              _ = (2 ^ j * 2) * ((n - j) * Nat.descFactorial n j) := by ring
        have hdesc_ge : ((n : ℝ) / 2) ^ (k' + 1) ≤ (Nat.descFactorial n (k' + 1) : ℝ) := by
          have hnat : (n : ℝ) ^ (k' + 1) ≤ (2 : ℝ) ^ (k' + 1) * (Nat.descFactorial n (k' + 1) : ℝ) := by
            exact_mod_cast hdesc_nat (k' + 1) hnk
          rw [div_pow, div_le_iff₀ (by positivity)]
          linarith
        have hdiv : ((n : ℝ) / (2 * ((k' + 1 : ℕ) : ℝ))) ^ (k' + 1) =
            ((n : ℝ) / 2) ^ (k' + 1) / ((k' + 1 : ℕ) : ℝ) ^ (k' + 1) := by
          rw [← div_pow]; congr 1; ring
        rw [hdiv, div_le_iff₀ (by positivity)]
        calc ((n : ℝ) / 2) ^ (k' + 1)
            ≤ (Nat.descFactorial n (k' + 1) : ℝ) := hdesc_ge
          _ = (Nat.choose n (k' + 1) : ℝ) * (Nat.factorial (k' + 1) : ℝ) := hk_fac.symm
          _ ≤ (Nat.choose n (k' + 1) : ℝ) * ((k' + 1 : ℕ) : ℝ) ^ (k' + 1) :=
              mul_le_mul_of_nonneg_left hfac_le (Nat.cast_nonneg _)
    rcases hcase with rfl | ⟨rfl, rfl⟩
    · -- `g = 2`, `h ≥ 3`
      by_cases hle : h ≤ a + 2
      · -- Use Theorem 2(a): `(q + 1) * q^{h - 2} > (√2 - 1) * C(r - a - 1, h - 2) * C(r - a + h - 2, h - 1)`
        -- Exponent is `(2h - 3) / (h - 1) = 1 + (h - 2)/(h - 1)`!
        let ε : ℝ := ((h - 2 : ℕ) : ℝ) / ((h - 1 : ℕ) : ℝ)
        have hh2_pos : (0 : ℝ) < (h - 2 : ℕ) := Nat.cast_pos.mpr (by omega)
        have hh1_pos' : (0 : ℝ) < (h - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
        have hε_pos : 0 < ε := by
          dsimp [ε]; positivity
        let r₀ := 2 * (a + 2 * h)
        let K := (Real.sqrt 2 - 1) / 2 *
          (1 / (4 * ((h - 2 : ℕ) : ℝ))) ^ (h - 2) *
          (1 / (4 * ((h - 1 : ℕ) : ℝ))) ^ (h - 1)
        have hK_pos : 0 < K := by
          dsimp [K]
          have hsqrt : 0 < Real.sqrt 2 - 1 := by
            have : (1 : ℝ) < Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
            linarith
          have h1 : (0 : ℝ) < (h - 2 : ℕ) := Nat.cast_pos.mpr (by omega)
          have h2 : (0 : ℝ) < (h - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
          positivity
        refine ⟨ε, K ^ ((1 : ℝ) / ((h - 1 : ℕ) : ℝ)), r₀, hε_pos, Real.rpow_pos_of_pos hK_pos _, ?_⟩
        intro q r hr hex
        have hq2 : 2 ≤ q := two_le_of_existsMRLRC hex
        rcases hex with ⟨F, hF, hFin, rfl, L, G, hMR⟩
        have hcs := thm2a_double_cs (g := 2) (r := r) (h := h) (a := a) le_rfl hh ha (by omega) hMR
        have ha' : min a (h - 2) = h - 2 := min_eq_right (by omega)
        rw [ha'] at hcs
        have hq_ub : ((Fintype.card F + 1 : ℝ) * (Fintype.card F : ℝ) ^ (h - 2)) ≤
            2 * (Fintype.card F : ℝ) ^ (h - 1) := by
          have hq1 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast (by omega : 1 ≤ Fintype.card F)
          have hpow : (Fintype.card F : ℝ) ^ (h - 1) = (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (h - 2) := by
            rw [← pow_succ', show h - 2 + 1 = h - 1 by omega]
          rw [hpow]; nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card F)) (h - 2)]
        have h1 := hchoose_lb (r - a - 1) (h - 2) (by omega)
        have h2 := hchoose_lb (r - a + (h - 2)) (h - 1) (by omega)
        have hr_half1 : (r : ℝ) / 2 ≤ ((r - a - 1 : ℕ) : ℝ) := by
          have h' : (r : ℝ) ≤ 2 * ((r - a - 1 : ℕ) : ℝ) := by exact_mod_cast (show r ≤ 2 * (r - a - 1) by omega)
          linarith
        have hr_half2 : (r : ℝ) / 2 ≤ ((r - a + (h - 2) : ℕ) : ℝ) := by
          have h' : (r : ℝ) ≤ 2 * ((r - a + (h - 2) : ℕ) : ℝ) := by exact_mod_cast (show r ≤ 2 * (r - a + (h - 2)) by omega)
          linarith
        have h1' : ((r : ℝ) / (4 * ((h - 2 : ℕ) : ℝ))) ^ (h - 2) ≤ (Nat.choose (r - a - 1) (h - 2) : ℝ) := by
          refine le_trans ?_ h1
          apply pow_le_pow_left₀ (by positivity)
          have hpos : (0 : ℝ) < 2 * ((h - 2 : ℕ) : ℝ) := by positivity
          rw [div_le_div_iff₀ (by positivity) hpos]
          nlinarith
        have h2' : ((r : ℝ) / (4 * ((h - 1 : ℕ) : ℝ))) ^ (h - 1) ≤ (Nat.choose (r - a + (h - 2)) (h - 1) : ℝ) := by
          refine le_trans ?_ h2
          apply pow_le_pow_left₀ (by positivity)
          have hpos : (0 : ℝ) < 2 * ((h - 1 : ℕ) : ℝ) := by positivity
          rw [div_le_div_iff₀ (by positivity) hpos]
          nlinarith
        have hsqrt_pos : 0 < Real.sqrt 2 - 1 := by
          have : (1 : ℝ) < Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
          linarith
        have hprod_lb : K * (r : ℝ) ^ (2 * h - 3) ≤ (Fintype.card F : ℝ) ^ (h - 1) := by
          have hpow_eq : ((r : ℝ) / (4 * ((h - 2 : ℕ) : ℝ))) ^ (h - 2) *
              ((r : ℝ) / (4 * ((h - 1 : ℕ) : ℝ))) ^ (h - 1) =
              (1 / (4 * ((h - 2 : ℕ) : ℝ))) ^ (h - 2) *
              (1 / (4 * ((h - 1 : ℕ) : ℝ))) ^ (h - 1) * (r : ℝ) ^ (2 * h - 3) := by
            have hexp : (h - 2) + (h - 1) = 2 * h - 3 := by omega
            rw [← hexp, pow_add, div_eq_mul_one_div, div_eq_mul_one_div, mul_pow, mul_pow]
            ring
          have hmul : (Real.sqrt 2 - 1) * (((r : ℝ) / (4 * ((h - 2 : ℕ) : ℝ))) ^ (h - 2) *
              ((r : ℝ) / (4 * ((h - 1 : ℕ) : ℝ))) ^ (h - 1)) ≤
              (Real.sqrt 2 - 1) * ((Nat.choose (r - a - 1) (h - 2) : ℝ) *
                (Nat.choose (r - a + (h - 2)) (h - 1) : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ hsqrt_pos.le
            exact mul_le_mul h1' h2' (by positivity) (by positivity)
          have hsub : h - 2 + 1 = h - 1 := by omega
          dsimp only at hcs
          rw [hsub] at hcs
          simp only [Nat.cast_ofNat] at hcs
          have h2q : 2 * (K * (r : ℝ) ^ (2 * h - 3)) ≤ 2 * (Fintype.card F : ℝ) ^ (h - 1) := by
            have hK2 : 2 * (K * (r : ℝ) ^ (2 * h - 3)) =
                (Real.sqrt 2 - 1) * (((r : ℝ) / (4 * ((h - 2 : ℕ) : ℝ))) ^ (h - 2) *
                  ((r : ℝ) / (4 * ((h - 1 : ℕ) : ℝ))) ^ (h - 1)) := by
              rw [hpow_eq]; dsimp [K]; ring
            linarith
          linarith
        -- Take `(h - 1)`-th root!
        have hh1_pos : (0 : ℝ) < (h - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
        have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        have hq_nn : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
        have hrpow := Real.rpow_le_rpow (by positivity) hprod_lb (show (0 : ℝ) ≤ 1 / ((h - 1 : ℕ) : ℝ) by positivity)
        rw [Real.mul_rpow hK_pos.le (by positivity), ← Real.rpow_natCast (r : ℝ),
          ← Real.rpow_natCast (Fintype.card F : ℝ),
          ← Real.rpow_mul hr_nn, ← Real.rpow_mul hq_nn,
          mul_one_div_cancel hh1_pos.ne', Real.rpow_one] at hrpow
        have hexp_eq : ((2 * h - 3 : ℕ) : ℝ) * (1 / ((h - 1 : ℕ) : ℝ)) = 1 + ε := by
          dsimp [ε]
          have h1' : ((2 * h - 3 : ℕ) : ℝ) = ((h - 1 : ℕ) : ℝ) + ((h - 2 : ℕ) : ℝ) := by
            exact_mod_cast (show 2 * h - 3 = (h - 1) + (h - 2) by omega)
          rw [h1']; field_simp [hh1_pos.ne']
        rwa [hexp_eq] at hrpow
      · -- `g = 2`, `h ≥ a + 3`: use Theorem 2(b) (`h' = a + 2`), exponent `1 + a / (a + 2)`!
        push Not at hle
        let ε : ℝ := (a : ℝ) / ((a + 2 : ℕ) : ℝ)
        have hε_pos : 0 < ε := by dsimp [ε]; positivity
        let r₀ := 2 * (a + 2 * h)
        let K := (1 : ℝ) / 4 * (1 / (4 * ((a + 1 : ℕ) : ℝ))) ^ (2 * (a + 1))
        have hK_pos : 0 < K := by dsimp [K]; positivity
        refine ⟨ε, K ^ ((1 : ℝ) / ((a + 2 : ℕ) : ℝ)), r₀, hε_pos, Real.rpow_pos_of_pos hK_pos _, ?_⟩
        intro q r hr hex
        have hq2 : 2 ≤ q := two_le_of_existsMRLRC hex
        rcases hex with ⟨F, hF, hFin, rfl, L, G, hMR⟩
        have hopt := thm2b_quotient_opt (g := 2) (r := r) (h := h) (a := a) le_rfl ha (by omega) (by omega) hMR
        have hq_ub : ((Fintype.card F + 1 : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ a) ≤
            4 * (Fintype.card F : ℝ) ^ (a + 2) := by
          have hq1 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast (by omega : 1 ≤ Fintype.card F)
          have hpow : (Fintype.card F : ℝ) ^ (a + 2) = (Fintype.card F : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ a := by
            rw [pow_add]; ring
          rw [hpow]
          have hsq : (Fintype.card F + 1 : ℝ) ^ 2 ≤ 4 * (Fintype.card F : ℝ) ^ 2 := by nlinarith
          nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card F)) a]
        have h1 := hchoose_lb r (a + 1) (by omega)
        have h2 := hchoose_lb (r - h + 2) (a + 1) (by omega)
        have h1' : ((r : ℝ) / (4 * ((a + 1 : ℕ) : ℝ))) ^ (a + 1) ≤ (Nat.choose r (a + 1) : ℝ) := by
          refine le_trans ?_ h1
          apply pow_le_pow_left₀ (by positivity)
          have hpos : (0 : ℝ) < 2 * ((a + 1 : ℕ) : ℝ) := by positivity
          rw [div_le_div_iff₀ (by positivity) hpos]
          nlinarith
        have h2' : ((r : ℝ) / (4 * ((a + 1 : ℕ) : ℝ))) ^ (a + 1) ≤ (Nat.choose (r - h + 2) (a + 1) : ℝ) := by
          refine le_trans ?_ h2
          apply pow_le_pow_left₀ (by positivity)
          have hpos : (0 : ℝ) < 2 * ((a + 1 : ℕ) : ℝ) := by positivity
          rw [div_le_div_iff₀ (by positivity) hpos]
          have : (r : ℝ) ≤ 2 * ((r - h + 2 : ℕ) : ℝ) := by
            exact_mod_cast (show r ≤ 2 * (r - h + 2) by omega)
          nlinarith
        have hprod_lb : K * (r : ℝ) ^ (2 * (a + 1)) ≤ (Fintype.card F : ℝ) ^ (a + 2) := by
          have hpow_eq : ((r : ℝ) / (4 * ((a + 1 : ℕ) : ℝ))) ^ (a + 1) *
              ((r : ℝ) / (4 * ((a + 1 : ℕ) : ℝ))) ^ (a + 1) =
              (1 / (4 * ((a + 1 : ℕ) : ℝ))) ^ (2 * (a + 1)) * (r : ℝ) ^ (2 * (a + 1)) := by
            rw [← pow_add, show (a + 1) + (a + 1) = 2 * (a + 1) by omega,
              div_eq_mul_one_div, mul_pow]; ring
          have hmul := mul_le_mul h1' h2' (by positivity) (by positivity)
          simp only [Nat.reduceSub, Nat.cast_one, one_mul] at hopt
          dsimp [K]
          linarith
        have ha2_pos : (0 : ℝ) < (a + 2 : ℕ) := by positivity
        have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        have hq_nn : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
        have hrpow := Real.rpow_le_rpow (by positivity) hprod_lb (show (0 : ℝ) ≤ 1 / ((a + 2 : ℕ) : ℝ) by positivity)
        rw [Real.mul_rpow hK_pos.le (by positivity), ← Real.rpow_natCast (r : ℝ),
          ← Real.rpow_natCast (Fintype.card F : ℝ),
          ← Real.rpow_mul hr_nn, ← Real.rpow_mul hq_nn,
          mul_one_div_cancel ha2_pos.ne', Real.rpow_one] at hrpow
        have hexp_eq : ((2 * (a + 1) : ℕ) : ℝ) * (1 / ((a + 2 : ℕ) : ℝ)) = 1 + ε := by
          dsimp [ε]
          have h1' : ((2 * (a + 1) : ℕ) : ℝ) = ((a + 2 : ℕ) : ℝ) + (a : ℝ) := by
            exact_mod_cast (show 2 * (a + 1) = (a + 2) + a by omega)
          rw [h1']; field_simp [ha2_pos.ne']
        rwa [hexp_eq] at hrpow
    · -- `(g, h) = (3, 4)`: group-drop `t = 1` to `(2, 3, a)` (which gives `ε = 1/2`!)
      let ε : ℝ := 1 / 2
      have hε_pos : 0 < ε := by norm_num
      let r₀ := 2 * (a + 8)
      let K := (Real.sqrt 2 - 1) / 2 * (1 / 4) * (1 / 8) ^ 2
      have hK_pos : 0 < K := by
        dsimp [K]
        have : (1 : ℝ) < Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
        positivity
      refine ⟨ε, Real.sqrt K, r₀, hε_pos, Real.sqrt_pos.mpr hK_pos, ?_⟩
      intro q r hr hex
      have hdrop := thm3a_group_dropping (g := 3) (r := r) (h := 4) (a := a) (t := 1)
        (by omega) (by omega) ha (by omega) (by omega) (by omega) (by omega) hex
      have hq2 : 2 ≤ q := two_le_of_existsMRLRC hdrop
      rcases hdrop with ⟨F, hF, hFin, rfl, L, G, hMR⟩
      have hcs := thm2a_double_cs (g := 2) (r := r) (h := 3) (a := a) le_rfl le_rfl ha (by omega) hMR
      have ha' : min a 1 = 1 := min_eq_right ha
      simp only [Nat.reduceSub, ha', pow_one] at hcs
      have hq_ub : ((Fintype.card F + 1 : ℝ) * (Fintype.card F : ℝ)) ≤ 2 * (Fintype.card F : ℝ) ^ 2 := by
        have hq1 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast (by omega : 1 ≤ Fintype.card F)
        nlinarith
      have h1 := hchoose_lb (r - a - 1) 1 (by omega)
      have h2 := hchoose_lb (r - a + 1) 2 (by omega)
      have h1' : (r : ℝ) / 4 ≤ (Nat.choose (r - a - 1) 1 : ℝ) := by
        have : (r : ℝ) ≤ 2 * ((r - a - 1 : ℕ) : ℝ) := by exact_mod_cast (show r ≤ 2 * (r - a - 1) by omega)
        simp only [Nat.cast_one, mul_one, pow_one] at h1
        linarith
      have h2' : ((r : ℝ) / 8) ^ 2 ≤ (Nat.choose (r - a + 1) 2 : ℝ) := by
        refine le_trans ?_ h2
        apply pow_le_pow_left₀ (by positivity)
        have : (r : ℝ) ≤ 2 * ((r - a + 1 : ℕ) : ℝ) := by exact_mod_cast (show r ≤ 2 * (r - a + 1) by omega)
        push_cast at this ⊢; linarith
      have hsqrt_pos : 0 < Real.sqrt 2 - 1 := by
        have : (1 : ℝ) < Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
        linarith
      have hprod_lb : K * (r : ℝ) ^ 3 ≤ (Fintype.card F : ℝ) ^ 2 := by
        have hmul := mul_le_mul h1' h2' (by positivity) (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_left hmul hsqrt_pos.le
        have hr3 : (r : ℝ) / 4 * ((r : ℝ) / 8) ^ 2 = (1 / 4) * (1 / 8) ^ 2 * (r : ℝ) ^ 3 := by ring
        simp only [Nat.cast_ofNat] at hcs
        dsimp [K]
        linarith
      have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have hq_nn : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
      have hrpow := Real.rpow_le_rpow (by positivity) hprod_lb (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [Real.mul_rpow hK_pos.le (by positivity), ← Real.sqrt_eq_rpow,
        ← Real.rpow_natCast (r : ℝ), ← Real.rpow_natCast (Fintype.card F : ℝ),
        ← Real.rpow_mul hr_nn, ← Real.rpow_mul hq_nn] at hrpow
      push_cast at hrpow
      have h1e : (3 : ℝ) * (1 / 2) = 1 + ε := by dsimp [ε]; norm_num
      have h2e : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      rw [h1e, h2e, Real.rpow_one] at hrpow
      exact hrpow
  · -- Remaining cases: `2 * ⌈h / g⌉ < h`, handled by cited GGY 2020 Thm. 1.1!
    have hlt := (thm3d_ggy_exponent_classification hg hh).mpr hcase
    rcases hGGY.lower_bound g h a hg hh ha hlt with ⟨c, hc_pos, hlb⟩
    let ceilHG := (h + g - 1) / g
    let ε : ℝ := (min a (h - 2 * ceilHG) : ℝ) / (ceilHG : ℝ)
    have hε_pos : 0 < ε := by
      dsimp [ε]
      have h1 : (0 : ℝ) < min (a : ℝ) ((h : ℝ) - 2 * (ceilHG : ℝ)) := by
        refine lt_min (Nat.cast_pos.mpr (by omega)) ?_
        have hlt' : (2 * ceilHG : ℝ) < (h : ℝ) := by exact_mod_cast hlt
        linarith
      have h2 : (0 : ℝ) < (ceilHG : ℕ) := Nat.cast_pos.mpr (Nat.div_pos (by omega) (by omega))
      exact div_pos h1 h2
    exact ⟨ε, c, a + h, hε_pos, hc_pos, hlb⟩

end Dichotomy

end InfoTheory.PaperProofs.MrLrcFieldSizeBounds
