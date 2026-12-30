import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.CitedInputs
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LogBounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Proposition 1: Acyclic-Subdigraph and Directed-Brooks Obstruction

Formalizes `prop:acyclic-brooks` from `paper/sperner-capacity-directed-graphs/main.tex`:
1. `rank_ge_alphaAcyc`, `alphaAcyc_ge_div_dichromatic`, `dichromatic_le_min_weights`,
   `packingExponent_le_one`: for any fooling matrix `M`, `rk(M) ≥ α_acyc(G(M)) ≥ m / χ→(G(M))`,
   `m / rk(M) ≤ min(W_+, W_-)`, and `θ_M ≤ 1` when `W_+ W_- > 1`.
2. `weight_two_ratio_le_three_halves`, `weight_two_packingExponent_lt`:
   if `W_+ = W_- = 2`, then `m / rk(M) ≤ 3/2` (attained by `C⃗₃`) and `θ_M ≤ log₂(3/2) < 0.584963`.
3. `directed_brooks_obstruction`: if `W_+ = W_- = w + 1 ≥ 3`, then under `DirectedBrooksInput`,
   `χ→(G(M)) ≤ w`, `m / rk(M) ≤ w`, `θ_M ≤ ln w / ln(w + 1) < 1`, and at `w = 2`, `θ_M ≤ log₃ 2`.
-/

noncomputable section

open scoped BigOperators Classical Matrix

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

open InfoTheory

/-! ### Part 1: Topological ordering, acyclic rank lower bound, and greedy dicoloring -/

/-- The support digraph `G(M)` of a fooling matrix over a field is oriented. -/
theorem isOriented_supportDiGraph {V F : Type*} [Field F] {M : Matrix V V F}
    (hM : IsFoolingMatrix M) : IsOriented (supportDiGraph M) := by
  intro u v ⟨hne, huv⟩ ⟨_, hvu⟩
  exact mul_ne_zero huv hvu (hM.2 u v hne)

/-- If `S ⊆ V` induces an acyclic subdigraph of `G(M)` where `M` has nonzero diagonal,
    then the rows of `M` indexed by `S` are linearly independent, so `S.card ≤ M.rank`. -/
theorem card_le_rank_of_isAcyclic {V F : Type*} [Fintype V] [Field F]
    {M : Matrix V V F} (hdiag : ∀ v, M v v ≠ 0) {S : Finset V}
    (hacyc : IsAcyclic (inducedSubdigraph (supportDiGraph M) S)) :
    S.card ≤ M.rank := by
  obtain ⟨ord, hord⟩ := hacyc
  -- The columns/rows of `M` restricted to `S × S` are linearly independent because
  -- any nontrivial linear combination has a unique `ord`-minimal support element.
  have hind : LinearIndependent F (fun x : S => M.submatrix (↑) id x) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hsupp : (Finset.univ.filter (fun x : S => c x ≠ 0)).Nonempty := by
      push_neg at hne
      rcases hne with ⟨x, hx⟩
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    -- Pick `x₀ ∈ supp(c)` maximizing `ord x₀` so that for all `y ∈ supp(c)` with `y ≠ x₀`,
    -- `¬ (ord y > ord x₀)`, wait: if `M y x₀ ≠ 0` and `y ≠ x₀`, then `(supportDiGraph M).edge y x₀`,
    -- so `ord y < ord x₀`. Thus if we pick `x₀` MINIMIZING `ord x₀`, then no `y ∈ supp(c)` can
    -- have `ord y < ord x₀`, so `M y x₀ = 0` for all `y ≠ x₀` in `supp(c)`!
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      Finset.exists_min_image (Finset.univ.filter (fun x : S => c x ≠ 0)) ord hsupp
    have hcx₀ : c x₀ ≠ 0 := (Finset.mem_filter.mp hx₀_mem).2
    have hcol : ∑ x : S, c x * M x.1 x₀.1 = 0 := by
      have h0 := congrFun hc x₀.1
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.submatrix_apply] using h0
    have hsingle : ∑ x : S, c x * M x.1 x₀.1 = c x₀ * M x₀.1 x₀.1 := by
      rw [Finset.sum_eq_single x₀]
      · intro y _ hyne
        by_cases hcy : c y = 0
        · simp [hcy]
        · have hy_mem : y ∈ Finset.univ.filter (fun x : S => c x ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy⟩
          have hle : ord x₀ ≤ ord y := hx₀_min y hy_mem
          have hM0 : M y.1 x₀.1 = 0 := by
            by_contra hMy
            have hedge : (inducedSubdigraph (supportDiGraph M) S).edge y x₀ :=
              ⟨fun heq => hyne (Subtype.ext heq), hMy⟩
            exact absurd (hord y x₀ hedge) (not_lt.mpr hle)
          simp [hM0]
      · intro h; exact absurd (Finset.mem_univ x₀) h
    rw [hsingle] at hcol
    exact mul_ne_zero hcx₀ (hdiag x₀.1) hcol
  -- Now `S.card = Fintype.card S ≤ Module.finrank F (range M.mulVecLin) = M.rank`.
  -- Actually `M.rank = Mᵀ.rank` and the rows of `M` are columns of `Mᵀ` in `range Mᵀ.mulVecLin`.
  have hle_row : S.card ≤ Mᵀ.rank := by
    have hlin : LinearIndependent F (fun x : S => Mᵀ.mulVecLin (Pi.single x.1 (1 : F))) := by
      have heq : (fun x : S => Mᵀ.mulVecLin (Pi.single x.1 (1 : F))) =
          (fun x : S => M.submatrix (↑) id x) := by
        ext x j
        simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
          Matrix.submatrix_apply]
      rw [heq]
      exact hind
    have hsub : LinearIndependent F (fun x : S =>
        (⟨Mᵀ.mulVecLin (Pi.single x.1 1), LinearMap.mem_range_self _ _⟩ :
          LinearMap.range Mᵀ.mulVecLin)) := by
      rw [Fintype.linearIndependent_iff] at hlin ⊢
      intro g hg
      apply hlin g
      have := congrArg (fun v : LinearMap.range Mᵀ.mulVecLin => (v : V → F)) hg
      simpa using this
    have hc := hsub.fintype_card_le_finrank
    simpa [Matrix.rank, Fintype.card_coe] using hc
  rwa [Matrix.rank_transpose] at hle_row

/-- `α_acyc(G(M)) ≤ rk_F(M)` for every fooling matrix `M`. -/
theorem alphaAcyc_le_rank {V F : Type*} [Fintype V] [Field F]
    {M : Matrix V V F} (hM : IsFoolingMatrix M) :
    alphaAcyc (supportDiGraph M) ≤ M.rank := by
  unfold alphaAcyc
  apply Finset.sup_le
  intro S _
  split_ifs with h
  · exact card_le_rank_of_isAcyclic hM.1 h
  · exact Nat.zero_le _

/-- Pigeonhole: `|V| ≤ χ→(D) * α_acyc(D)` for every finite digraph `D`. -/
theorem card_le_dichromatic_mul_alphaAcyc {V : Type*} [Fintype V] (D : DiGraph V) :
    Fintype.card V ≤ dichromaticNumber D * alphaAcyc D := by
  have hne : { k : ℕ | ∃ c : V → Fin k, IsDicoloring D k c }.Nonempty := by
    refine ⟨Fintype.card V, Fintype.equivFin V, fun col => ⟨fun _ => 0, ?_⟩⟩
    intro u v huv
    have hu : (Fintype.equivFin V) u.1 = col := (Finset.mem_filter.mp u.2).2
    have hv : (Fintype.equivFin V) v.1 = col := (Finset.mem_filter.mp v.2).2
    have heq : u.1 = v.1 := (Fintype.equivFin V).injective (hu.trans hv.symm)
    exact (D.irrefl v.1 (by change D.edge u.1 v.1 at huv; rwa [heq] at huv)).elim
  obtain ⟨c, hc⟩ := Nat.sInf_mem hne
  change Fintype.card V ≤ sInf { k : ℕ | ∃ c : V → Fin k, IsDicoloring D k c } * alphaAcyc D
  calc
    Fintype.card V = (Finset.univ : Finset V).card := rfl
    _ = ∑ col : Fin (sInf { k : ℕ | ∃ c : V → Fin k, IsDicoloring D k c }),
          (Finset.univ.filter (fun v => c v = col)).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _col : Fin (sInf { k : ℕ | ∃ c : V → Fin k, IsDicoloring D k c }), alphaAcyc D := by
        apply Finset.sum_le_sum
        intro col _
        unfold alphaAcyc
        have hle := Finset.le_sup (f := fun S : Finset V => if IsAcyclic (inducedSubdigraph D S) then S.card else 0)
          (Finset.mem_univ (Finset.univ.filter (fun v => c v = col)))
        have hcol : IsAcyclic (inducedSubdigraph D (Finset.univ.filter (fun v => c v = col))) := hc col
        rwa [if_pos hcol] at hle
    _ = sInf { k : ℕ | ∃ c : V → Fin k, IsDicoloring D k c } * alphaAcyc D := by simp

/-- Greedy dicoloring: `χ→(D) ≤ Δ⁺(D) + 1`. -/
theorem dichromaticNumber_le_maxOutDeg_add_one {V : Type*} [Fintype V] (D : DiGraph V) :
    dichromaticNumber D ≤ maxOutDeg D + 1 := by
  set n := Fintype.card V
  set e := Fintype.equivFin V
  set K := maxOutDeg D + 1
  -- Build a coloring by recursion on `Fin n` such that each vertex `i` avoids colors of
  -- earlier out-neighbors `j < i` (`D.edge (e.symm i) (e.symm j)`).
  have hbuild : ∀ m : ℕ, (hm : m ≤ n) →
      ∃ c : Fin m → Fin K, ∀ (i j : Fin m), j.1 < i.1 →
        D.edge (e.symm ⟨i.1, lt_of_lt_of_le i.2 hm⟩)
               (e.symm ⟨j.1, lt_of_lt_of_le j.2 hm⟩) →
        c i ≠ c j := by
    intro m
    induction m with
    | zero => intro _; exact ⟨fun i => i.elim0, fun i => i.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hm)
      let v : V := e.symm ⟨m, hm⟩
      let used : Finset (Fin K) :=
        (Finset.univ.filter (fun j : Fin m =>
          D.edge v (e.symm ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩))).image c
      have hcard_used : used.card ≤ maxOutDeg D := by
        calc
          used.card ≤ (Finset.univ.filter (fun j : Fin m =>
            D.edge v (e.symm ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩))).card :=
            Finset.card_image_le
          _ ≤ (Finset.univ.filter (D.edge v)).card := by
            let f : Fin m → V := fun j => e.symm ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hm)⟩
            have hfinj : Function.Injective f := by
              intro a b hab
              have h1 := e.symm.injective hab
              exact Fin.ext (congrArg (fun x : Fin n => x.1) h1)
            calc
              (Finset.univ.filter (fun j : Fin m => D.edge v (f j))).card
                  = ((Finset.univ.filter (fun j : Fin m => D.edge v (f j))).image f).card :=
                    (Finset.card_image_of_injective _ hfinj).symm
              _ ≤ (Finset.univ.filter (D.edge v)).card := by
                    apply Finset.card_le_card
                    intro w hw
                    rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
          _ = outDeg D v := rfl
          _ ≤ maxOutDeg D := Finset.le_sup (f := outDeg D) (Finset.mem_univ v)
      have hlt : used.card < Fintype.card (Fin K) := by
        rw [Fintype.card_fin]
        omega
      obtain ⟨col, _, hcol_notin⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨fun i => if hi : i.1 < m then c ⟨i.1, hi⟩ else col, ?_⟩
      intro i j hji hedge
      have hj : j.1 < m := Nat.lt_of_lt_of_le hji (Nat.lt_succ_iff.mp i.2)
      by_cases hi : i.1 < m
      · simp only [hi, hj, dite_true]
        exact hc ⟨i.1, hi⟩ ⟨j.1, hj⟩ hji hedge
      · have him : i.1 = m := by omega
        simp only [hi, hj, dite_false, dite_true]
        intro heq
        apply hcol_notin
        rw [heq]
        refine Finset.mem_image.mpr ⟨⟨j.1, hj⟩, ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [v, him] using hedge
  obtain ⟨c, hc⟩ := hbuild n le_rfl
  apply Nat.sInf_le
  refine ⟨fun v => c (e v), fun col => ?_⟩
  refine ⟨fun u => (e u.1).1, ?_⟩
  intro u v huv
  have hu : c (e u.1) = col := (Finset.mem_filter.mp u.2).2
  have hv : c (e v.1) = col := (Finset.mem_filter.mp v.2).2
  have hne : u.1 ≠ v.1 := fun h => D.irrefl u.1 (by change D.edge u.1 v.1 at huv; rwa [← h] at huv)
  have hne_idx : (e u.1).1 ≠ (e v.1).1 := fun h => hne (e.injective (Fin.ext h))
  rcases lt_or_gt_of_ne hne_idx with hlt | hgt
  · exact hlt
  · exfalso
    have hcontra := hc (e u.1) (e v.1) hgt (by change D.edge u.1 v.1 at huv; simpa using huv)
    exact hcontra (hu.trans hv.symm)

/-- Reversing a digraph preserves `dichromaticNumber`. -/
theorem dichromaticNumber_rev {V : Type*} [Fintype V] (D : DiGraph V) :
    dichromaticNumber (revDiGraph D) = dichromaticNumber D := by
  have hacyc_iff : ∀ S : Finset V,
      IsAcyclic (inducedSubdigraph (revDiGraph D) S) ↔ IsAcyclic (inducedSubdigraph D S) := by
    intro S
    constructor <;> rintro ⟨ord, hord⟩
    · set M := (Finset.univ : Finset S).sup ord + 1
      refine ⟨fun x => M - ord x, fun u v huv => ?_⟩
      have h1 : ord v < ord u := hord v u huv
      have h2 : ord u < M := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ u))
      exact Nat.sub_lt_sub_left (h1.trans h2) h1
    · set M := (Finset.univ : Finset S).sup ord + 1
      refine ⟨fun x => M - ord x, fun u v huv => ?_⟩
      have h1 : ord v < ord u := hord v u huv
      have h2 : ord u < M := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ u))
      exact Nat.sub_lt_sub_left (h1.trans h2) h1
  have hset : { k : ℕ | ∃ c : V → Fin k, IsDicoloring (revDiGraph D) k c } =
      { k : ℕ | ∃ c : V → Fin k, IsDicoloring D k c } := by
    ext k
    simp only [Set.mem_setOf_eq, IsDicoloring, hacyc_iff]
  unfold dichromaticNumber
  rw [hset]

/-- Greedy dicoloring on `D^rev`: `χ→(D) ≤ Δ⁻(D) + 1`. -/
theorem dichromaticNumber_le_maxInDeg_add_one {V : Type*} [Fintype V] (D : DiGraph V) :
    dichromaticNumber D ≤ maxInDeg D + 1 := by
  rw [← dichromaticNumber_rev]
  have hdeg : maxOutDeg (revDiGraph D) = maxInDeg D := rfl
  rw [← hdeg]
  exact dichromaticNumber_le_maxOutDeg_add_one (revDiGraph D)

/-- Out-degree in `G(M)` is at most `W_+(M) - 1` (since diagonal entries are nonzero). -/
theorem maxOutDeg_supportDiGraph_add_one_le {V F : Type*} [Fintype V] [Field F]
    [Nonempty V] {M : Matrix V V F} (hM : IsFoolingMatrix M) :
    maxOutDeg (supportDiGraph M) + 1 ≤ maxRowWeight M := by
  have h : ∀ u : V, outDeg (supportDiGraph M) u + 1 ≤ rowWeight M u := by
    intro u
    have hsub : insert u (Finset.univ.filter ((supportDiGraph M).edge u)) ⊆
        Finset.univ.filter (fun v => M u v ≠ 0) := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM.1 v⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv').2.2⟩
    have hnotin : u ∉ Finset.univ.filter ((supportDiGraph M).edge u) := by
      intro h
      exact (Finset.mem_filter.mp h).2.1 rfl
    calc
      outDeg (supportDiGraph M) u + 1
          = (Finset.univ.filter ((supportDiGraph M).edge u)).card + 1 := rfl
      _ = (insert u (Finset.univ.filter ((supportDiGraph M).edge u))).card :=
            (Finset.card_insert_of_notMem hnotin).symm
      _ ≤ rowWeight M u := Finset.card_le_card hsub
  unfold maxOutDeg
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset V) Finset.univ_nonempty
    (outDeg (supportDiGraph M))
  rw [hu]
  exact (h u).trans (Finset.le_sup (f := rowWeight M) (Finset.mem_univ u))

/-- In-degree in `G(M)` is at most `W_-(M) - 1`. -/
theorem maxInDeg_supportDiGraph_add_one_le {V F : Type*} [Fintype V] [Field F]
    [Nonempty V] {M : Matrix V V F} (hM : IsFoolingMatrix M) :
    maxInDeg (supportDiGraph M) + 1 ≤ maxColWeight M := by
  have h : ∀ v : V, inDeg (supportDiGraph M) v + 1 ≤ colWeight M v := by
    intro v
    have hsub : insert v (Finset.univ.filter (fun u => (supportDiGraph M).edge u v)) ⊆
        Finset.univ.filter (fun u => M u v ≠ 0) := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM.1 u⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu').2.2⟩
    have hnotin : v ∉ Finset.univ.filter (fun u => (supportDiGraph M).edge u v) := by
      intro h
      exact (Finset.mem_filter.mp h).2.1 rfl
    calc
      inDeg (supportDiGraph M) v + 1
          = (Finset.univ.filter (fun u => (supportDiGraph M).edge u v)).card + 1 := rfl
      _ = (insert v (Finset.univ.filter (fun u => (supportDiGraph M).edge u v))).card :=
            (Finset.card_insert_of_notMem hnotin).symm
      _ ≤ colWeight M v := Finset.card_le_card hsub
  unfold maxInDeg
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset V) Finset.univ_nonempty
    (inDeg (supportDiGraph M))
  rw [hv]
  exact (h v).trans (Finset.le_sup (f := colWeight M) (Finset.mem_univ v))

/-- **Proposition 1, Part 1:** For any fooling matrix `M` over any field `F`,
    `rk(M) ≥ α_acyc(G(M)) ≥ m / χ→(G(M))`, `m ≤ min(W_+, W_-) · rk(M)`,
    and `θ_M ≤ 1` whenever `W_+ W_- > 1`. -/
theorem prop1_part1_acyclic_obstruction {V F : Type*} [Fintype V] [Nonempty V] [Field F]
    {M : Matrix V V F} (hM : IsFoolingMatrix M) :
    alphaAcyc (supportDiGraph M) ≤ M.rank ∧
    Fintype.card V ≤ dichromaticNumber (supportDiGraph M) * alphaAcyc (supportDiGraph M) ∧
    Fintype.card V ≤ min (maxRowWeight M) (maxColWeight M) * M.rank ∧
    (1 < maxRowWeight M * maxColWeight M → packingExponent M ≤ 1) := by
  have h1 := alphaAcyc_le_rank hM
  have h2 := card_le_dichromatic_mul_alphaAcyc (supportDiGraph M)
  have hchi_le : dichromaticNumber (supportDiGraph M) ≤ min (maxRowWeight M) (maxColWeight M) := by
    apply le_min
    · exact (dichromaticNumber_le_maxOutDeg_add_one _).trans (maxOutDeg_supportDiGraph_add_one_le hM)
    · exact (dichromaticNumber_le_maxInDeg_add_one _).trans (maxInDeg_supportDiGraph_add_one_le hM)
  have h3 : Fintype.card V ≤ min (maxRowWeight M) (maxColWeight M) * M.rank :=
    h2.trans (Nat.mul_le_mul hchi_le h1)
  refine ⟨h1, h2, h3, ?_⟩
  intro hprod
  unfold packingExponent
  have hrpos : 0 < M.rank := by
    have hV : 0 < Fintype.card V := Fintype.card_pos
    by_contra hr0
    push_neg at hr0
    have hr0' : M.rank = 0 := Nat.eq_zero_of_le_zero hr0
    rw [hr0', mul_zero] at h3
    omega
  have hWpos : (1 : ℝ) < (maxRowWeight M : ℝ) * (maxColWeight M : ℝ) := by exact_mod_cast hprod
  have hlogW : 0 < Real.log ((maxRowWeight M : ℝ) * (maxColWeight M : ℝ)) :=
    Real.log_pos hWpos
  rw [div_le_one hlogW]
  have hmin_sq : ((min (maxRowWeight M) (maxColWeight M) : ℕ) : ℝ) ^ 2 ≤
      (maxRowWeight M : ℝ) * (maxColWeight M : ℝ) := by
    rw [sq]
    exact mul_le_mul (by exact_mod_cast min_le_left _ _) (by exact_mod_cast min_le_right _ _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hrat : (Fintype.card V : ℝ) / (M.rank : ℝ) ≤ (min (maxRowWeight M) (maxColWeight M) : ℝ) := by
    rw [div_le_iff₀ (by exact_mod_cast hrpos)]
    exact_mod_cast h3
  have hrat_pos : 0 < (Fintype.card V : ℝ) / (M.rank : ℝ) := by
    have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
    have hr : (0 : ℝ) < M.rank := by exact_mod_cast hrpos
    positivity
  have hsq : ((Fintype.card V : ℝ) / (M.rank : ℝ)) ^ 2 ≤
      (maxRowWeight M : ℝ) * (maxColWeight M : ℝ) := by
    calc
      ((Fintype.card V : ℝ) / (M.rank : ℝ)) ^ 2
          ≤ (min (maxRowWeight M) (maxColWeight M) : ℝ) ^ 2 :=
            pow_le_pow_left₀ hrat_pos.le hrat 2
      _ ≤ (maxRowWeight M : ℝ) * (maxColWeight M : ℝ) := by simpa using hmin_sq
  have hlog := Real.log_le_log (pow_pos hrat_pos 2) hsq
  rw [Real.log_pow] at hlog
  simpa using hlog

/-! ### Part 2: Weight-2 obstruction (`m / rk(M) ≤ 3/2` and `θ_M ≤ log₂(3/2) < 0.584963`) -/

/-- In an oriented graph with `Δ⁺, Δ⁻ ≤ 1`, there is an acyclic subset of size `≥ 2|V|/3`
    (deleting one vertex from each directed cycle of length `≥ 3`). -/
theorem oriented_deg_one_alphaAcyc {V : Type*} [Fintype V] (G : DiGraph V)
    (hori : IsOriented G) (hout : maxOutDeg G ≤ 1) (hin : maxInDeg G ≤ 1) :
    2 * Fintype.card V ≤ 3 * alphaAcyc G := by
  -- Every vertex has at most one out-neighbor and at most one in-neighbor.
  -- Decompose into cycles and paths: the cycle vertices are those on directed cycles of length ≥ 3
  -- (since `G` is irreflexive and oriented, no 1-cycles or 2-cycles exist).
  -- More directly: define a partial bijection `f : V → Option V` sending `u` to its unique
  -- out-neighbor if any. By strong induction on `|S|` for subsets `S : Finset V`, every induced
  -- subdigraph of `G` on `S` has an acyclic subset `A ⊆ S` with `2 * S.card ≤ 3 * A.card`.
  have hstrong : ∀ k : ℕ, ∀ S : Finset V, S.card = k →
      ∃ A ⊆ S, IsAcyclic (inducedSubdigraph G A) ∧ 2 * S.card ≤ 3 * A.card := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hcard
      by_cases hS : S.Nonempty
      · -- Case 1: some vertex `v ∈ S` has no out-neighbor in `S` (or no in-neighbor in `S`).
        by_cases hex : ∃ v ∈ S, ∀ w ∈ S, ¬ G.edge v w
        · obtain ⟨v, hvS, hvout⟩ := hex
          have hcard' : (S.erase v).card = k - 1 := by
            rw [Finset.card_erase_of_mem hvS, hcard]
          have hlt : k - 1 < k := by
            have : 0 < k := hcard ▸ hS.card_pos
            omega
          obtain ⟨A, hAsub, ⟨ord, hord⟩, hAcard⟩ := ih (k - 1) hlt (S.erase v) hcard'
          -- Add `v` at the end of the topological order (larger than all of `A`).
          set M := (Finset.univ : Finset A).sup ord + 1
          refine ⟨insert v A, Finset.insert_subset hvS (hAsub.trans (Finset.erase_subset v S)), ?_, ?_⟩
          · refine ⟨fun x => if hx : x.1 ∈ A then ord ⟨x.1, hx⟩ else M, ?_⟩
            intro x y hxy
            have hx_mem : x.1 ∈ insert v A := x.2
            have hy_mem : y.1 ∈ insert v A := y.2
            by_cases hxA : x.1 ∈ A <;> by_cases hyA : y.1 ∈ A
            · simp only [hxA, hyA, dite_true]
              exact hord ⟨x.1, hxA⟩ ⟨y.1, hyA⟩ hxy
            · have hy_eq : y.1 = v := (Finset.mem_insert.mp hy_mem).resolve_right hyA
              simp only [hxA, hyA, dite_true, dite_false]
              exact Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ (⟨x.1, hxA⟩ : A)))
            · have hx_eq : x.1 = v := (Finset.mem_insert.mp hx_mem).resolve_right hxA
              have hyS : y.1 ∈ S := (Finset.erase_subset v S) (hAsub hyA)
              have hxy' : G.edge x.1 y.1 := hxy
              rw [hx_eq] at hxy'
              exact (hvout y.1 hyS hxy').elim
            · have hx_eq : x.1 = v := (Finset.mem_insert.mp hx_mem).resolve_right hxA
              have hy_eq : y.1 = v := (Finset.mem_insert.mp hy_mem).resolve_right hyA
              have hxy' : G.edge x.1 y.1 := hxy
              rw [hx_eq, hy_eq] at hxy'
              exact (G.irrefl v hxy').elim
          · have hvnotA : v ∉ A := fun hvA => (Finset.mem_erase.mp (hAsub hvA)).1 rfl
            rw [Finset.card_insert_of_notMem hvnotA]
            have hScard : (S.erase v).card + 1 = S.card := by
              rw [Finset.card_erase_of_mem hvS]
              have := hS.card_pos
              omega
            omega
        · -- Case 2: every vertex `v ∈ S` has an out-neighbor in `S`.
          push_neg at hex
          -- Since `outDeg G v ≤ 1`, each `v ∈ S` has a UNIQUE out-neighbor `nxt v ∈ S`.
          -- Also each `w ∈ S` has at most one in-neighbor in `S`, so `nxt` is injective on `S`,
          -- hence a bijection on `S`! Pick any `v₀ ∈ S`, delete `v₀`, and note `nxt⁻¹ v₀` now
          -- has NO out-neighbor in `S \ {v₀}` and `nxt v₀` has NO in-neighbor in `S \ {v₀}`!
          -- In fact, the orbit of `v₀` under `nxt` is a directed cycle `C ⊆ S` of length `L ≥ 3`,
          -- and `C` has no edges to or from `S \ C`!
          -- Let's delete `v₀`, and note that in `S \ {v₀}` we can put `nxt v₀` and `nxt (nxt v₀)`
          -- into `A`! Even simpler: pick `v₀ ∈ S`, let `v₁ = nxt v₀`, `v₂ = nxt v₁`.
          -- Since `G` is irreflexive and oriented, `v₀, v₁, v₂` are pairwise distinct!
          -- Delete `{v₀, v₁, v₂}` from `S`, apply IH to `S' = S \ {v₀, v₁, v₂}`, wait:
          -- if `L > 3`, `v₂` might have an edge into `S'` and `v₀` might have an edge from `S'`.
          -- To avoid cross-edges with `S'`, delete the ENTIRE cycle `C` containing `v₀`!
          -- On `C`, deleting `v₀` leaves a directed path `C \ {v₀}` of length `L - 1 ≥ 2` which is
          -- acyclic and has `2 * L ≤ 3 * (L - 1)` since `L ≥ 3`!
          have hnxt_ex : ∀ v ∈ S, ∃ w ∈ S, G.edge v w := hex
          choose nxt hnxt_mem hnxt_edge using hnxt_ex
          have hnxt_uniq : ∀ u (hu : u ∈ S), ∀ w : V, G.edge u w → w = nxt u hu := by
            intro u hu w hwu
            have hle1 : (Finset.univ.filter (G.edge u)).card ≤ 1 :=
              (Finset.le_sup (f := outDeg G) (Finset.mem_univ u)).trans hout
            have h1 : w ∈ Finset.univ.filter (G.edge u) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu⟩
            have h2 : nxt u hu ∈ Finset.univ.filter (G.edge u) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnxt_edge u hu⟩
            exact Finset.card_le_one.mp hle1 w h1 (nxt u hu) h2
          have hnxt_inj : ∀ u₁ (hu₁ : u₁ ∈ S) u₂ (hu₂ : u₂ ∈ S),
              nxt u₁ hu₁ = nxt u₂ hu₂ → u₁ = u₂ := by
            intro u₁ hu₁ u₂ hu₂ heq
            set w := nxt u₁ hu₁
            have hle1 : (Finset.univ.filter (fun u => G.edge u w)).card ≤ 1 :=
              (Finset.le_sup (f := inDeg G) (Finset.mem_univ w)).trans hin
            have h1 : u₁ ∈ Finset.univ.filter (fun u => G.edge u w) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnxt_edge u₁ hu₁⟩
            have h2 : u₂ ∈ Finset.univ.filter (fun u => G.edge u w) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hnxt_edge u₂ hu₂⟩
            exact Finset.card_le_one.mp hle1 u₁ h1 u₂ h2
          -- Define the permutation `f : S ≃ S` given by `nxt`.
          let fFun : S → S := fun x => ⟨nxt x.1 x.2, hnxt_mem x.1 x.2⟩
          have hf_inj : Function.Injective fFun := by
            intro x y hxy
            exact Subtype.ext (hnxt_inj x.1 x.2 y.1 y.2 (congrArg Subtype.val hxy))
          let f : Equiv.Perm S := Equiv.ofBijective fFun (Finite.injective_iff_bijective.mp hf_inj)
          obtain ⟨v₀, hv₀S⟩ := hS
          let x₀ : S := ⟨v₀, hv₀S⟩
          -- The cycle of `x₀` under `f` has period `L ≥ 3`.
          have hex_pos : ∃ t : ℕ, 0 < t ∧ (f ^ t) x₀ = x₀ := by
            have hfin : ∃ a b : ℕ, a < b ∧ (f ^ a) x₀ = (f ^ b) x₀ := by
              by_contra h
              push_neg at h
              have hinj : Function.Injective (fun n : ℕ => (f ^ n) x₀) := by
                intro a b hab
                rcases lt_trichotomy a b with hlt | heq | hgt
                · exact absurd hab (h a b hlt)
                · exact heq
                · exact absurd hab.symm (h b a hgt)
              have : Finite ℕ := Finite.of_injective _ hinj
              exact not_finite ℕ
            obtain ⟨a, b, hab, heq⟩ := hfin
            refine ⟨b - a, Nat.sub_pos_of_lt hab, ?_⟩
            have hba : (f ^ a) ((f ^ (b - a)) x₀) = (f ^ a) x₀ := by
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hab), ← heq]
            exact (f ^ a).injective hba
          let L := Nat.find hex_pos
          have hL_spec : 0 < L ∧ (f ^ L) x₀ = x₀ := Nat.find_spec hex_pos
          have hL_min : ∀ t : ℕ, 0 < t → t < L → (f ^ t) x₀ ≠ x₀ := fun t ht hlt =>
            fun h => Nat.find_min hex_pos hlt ⟨ht, h⟩
          have hL_ge3 : 3 ≤ L := by
            by_contra hlt3
            push_neg at hlt3
            have hL12 : L = 1 ∨ L = 2 := by omega
            rcases hL12 with h1 | h2
            · have hfx : f x₀ = x₀ := by simpa [h1] using hL_spec.2
              have hedge : G.edge x₀.1 (f x₀).1 := hnxt_edge x₀.1 x₀.2
              rw [hfx] at hedge
              exact G.irrefl x₀.1 hedge
            · have hffx : f (f x₀) = x₀ := by simpa [h2, pow_two] using hL_spec.2
              have h1 : G.edge x₀.1 (f x₀).1 := hnxt_edge x₀.1 x₀.2
              have h2' : G.edge (f x₀).1 (f (f x₀)).1 := hnxt_edge (f x₀).1 (f x₀).2
              rw [hffx] at h2'
              exact hori x₀.1 (f x₀).1 h1 h2'
          -- Define the cycle set `C ⊆ S` as the image of `Fin L` under `t ↦ ((f^t) x₀).1`.
          let cycMap : Fin L → V := fun t => ((f ^ t.1) x₀).1
          have hcyc_inj : Function.Injective cycMap := by
            intro a b hab
            rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
            · exfalso
              have hsub : (f ^ (b.1 - a.1)) x₀ = x₀ := by
                apply (f ^ a.1).injective
                rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
                exact Subtype.ext hab.symm
              exact hL_min (b.1 - a.1) (Nat.sub_pos_of_lt hlt) (by omega) hsub
            · exact Fin.ext heq
            · exfalso
              have hsub : (f ^ (a.1 - b.1)) x₀ = x₀ := by
                apply (f ^ b.1).injective
                rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
                exact Subtype.ext hab
              exact hL_min (a.1 - b.1) (Nat.sub_pos_of_lt hgt) (by omega) hsub
          let C : Finset V := Finset.univ.image cycMap
          have hC_sub : C ⊆ S := by
            intro v hv
            rcases Finset.mem_image.mp hv with ⟨t, _, rfl⟩
            exact ((f ^ t.1) x₀).2
          have hC_card : C.card = L := by
            rw [Finset.card_image_of_injective _ hcyc_inj, Finset.card_fin]
          -- No edge between `C` and `S \ C` in either direction!
          have hno_out : ∀ u ∈ C, ∀ w ∈ S \ C, ¬ G.edge u w := by
            intro u hu w hw hedge
            rcases Finset.mem_image.mp hu with ⟨t, _, rfl⟩
            have hwS : w ∈ S := (Finset.mem_sdiff.mp hw).1
            have hwC : w ∉ C := (Finset.mem_sdiff.mp hw).2
            have heq : w = nxt _ ((f ^ t.1) x₀).2 := hnxt_uniq _ ((f ^ t.1) x₀).2 w hedge
            have hw_eq : w = ((f ^ (t.1 + 1)) x₀).1 := by
              rw [heq, pow_succ', Equiv.Perm.mul_apply]
              rfl
            apply hwC
            rw [hw_eq]
            by_cases hlast : t.1 + 1 < L
            · exact Finset.mem_image.mpr ⟨⟨t.1 + 1, hlast⟩, Finset.mem_univ _, rfl⟩
            · have hEqL : t.1 + 1 = L := by omega
              rw [hEqL, hL_spec.2]
              exact Finset.mem_image.mpr ⟨⟨0, hL_spec.1⟩, Finset.mem_univ _, rfl⟩
          have hno_in : ∀ u ∈ S \ C, ∀ w ∈ C, ¬ G.edge u w := by
            intro u hu w hw hedge
            rcases Finset.mem_image.mp hw with ⟨t, _, rfl⟩
            have huS : u ∈ S := (Finset.mem_sdiff.mp hu).1
            have huC : u ∉ C := (Finset.mem_sdiff.mp hu).2
            have heq : ((f ^ t.1) x₀).1 = nxt u huS := hnxt_uniq u huS _ hedge
            -- So `f ⟨u, huS⟩ = (f ^ t.1) x₀`, hence `⟨u, huS⟩ = (f ^ prev) x₀ ∈ C`.
            let prev : Fin L := if ht : t.1 = 0 then ⟨L - 1, by omega⟩ else ⟨t.1 - 1, by omega⟩
            have hfprev : f ((f ^ prev.1) x₀) = (f ^ t.1) x₀ := by
              by_cases ht : t.1 = 0
              · simp only [prev, ht, dite_true]
                rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hL_spec.1, hL_spec.2, pow_zero]
                rfl
              · simp only [prev, ht, dite_false]
                rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero ht)]
            have hu_eq : (⟨u, huS⟩ : S) = (f ^ prev.1) x₀ :=
              f.injective (Subtype.ext heq.symm |>.trans hfprev.symm)
            apply huC
            exact Finset.mem_image.mpr ⟨prev, Finset.mem_univ _, congrArg Subtype.val hu_eq.symm⟩
          -- Apply IH to `S \ C`.
          have hSC_card : (S \ C).card = k - L := by
            rw [Finset.card_sdiff_of_subset hC_sub, hcard, hC_card]
          have hlt_k : k - L < k := by
            have hLk : L ≤ k := by rw [← hcard, ← hC_card]; exact Finset.card_le_card hC_sub
            omega
          obtain ⟨A', hA'sub, ⟨ord', hord'⟩, hA'card⟩ := ih (k - L) hlt_k (S \ C) hSC_card
          -- On `C`, take `P = C.erase v₀` (size `L - 1`), which is acyclic via `t ↦ t.1`!
          let P : Finset V := C.erase v₀
          have hv₀C : v₀ ∈ C := Finset.mem_image.mpr ⟨⟨0, hL_spec.1⟩, Finset.mem_univ _, rfl⟩
          have hP_card : P.card = L - 1 := by
            rw [Finset.card_erase_of_mem hv₀C, hC_card]
          have hdisj : Disjoint P A' := by
            rw [Finset.disjoint_left]
            intro v hvP hvA'
            exact (Finset.mem_sdiff.mp (hA'sub hvA')).2 (Finset.erase_subset v₀ C hvP)
          refine ⟨P ∪ A', Finset.union_subset ((Finset.erase_subset v₀ C).trans hC_sub)
            (hA'sub.trans Finset.sdiff_subset), ?_, ?_⟩
          · -- Topological ordering on `P ∪ A'`: vertices in `P` get their `Fin L` index (1..L-1),
            -- vertices in `A'` get `L + ord'`.
            let idxOf : ∀ v, v ∈ P → ℕ := fun v hv =>
              (Classical.choose (Finset.mem_image.mp (Finset.erase_subset v₀ C hv))).1
            refine ⟨fun x => if hx : x.1 ∈ P then idxOf x.1 hx
              else L + ord' ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩, ?_⟩
            intro x y hxy
            by_cases hxP : x.1 ∈ P <;> by_cases hyP : y.1 ∈ P
            · simp only [hxP, hyP, dite_true]
              set tx := Classical.choose (Finset.mem_image.mp (Finset.erase_subset v₀ C hxP))
              set ty := Classical.choose (Finset.mem_image.mp (Finset.erase_subset v₀ C hyP))
              have htx : cycMap tx = x.1 :=
                (Classical.choose_spec (Finset.mem_image.mp (Finset.erase_subset v₀ C hxP))).2
              have hty : cycMap ty = y.1 :=
                (Classical.choose_spec (Finset.mem_image.mp (Finset.erase_subset v₀ C hyP))).2
              have hty_ne0 : ty.1 ≠ 0 := by
                intro h0
                have : y.1 = v₀ := by rw [← hty]; simp [cycMap, h0, x₀]
                exact (Finset.mem_erase.mp hyP).1 this
              have heq : y.1 = nxt _ ((f ^ tx.1) x₀).2 :=
                hnxt_uniq _ ((f ^ tx.1) x₀).2 y.1 (by change G.edge x.1 y.1 at hxy; rwa [← htx] at hxy)
              have hy_eq : cycMap ty = ((f ^ (tx.1 + 1)) x₀).1 := by
                rw [hty, heq, pow_succ', Equiv.Perm.mul_apply]; rfl
              by_cases hlast : tx.1 + 1 < L
              · have hty_eq : ty = ⟨tx.1 + 1, hlast⟩ := hcyc_inj hy_eq
                change tx.1 < ty.1
                rw [hty_eq]
                exact Nat.lt_succ_self tx.1
              · exfalso
                have hEqL : tx.1 + 1 = L := by omega
                rw [hEqL, hL_spec.2] at hy_eq
                have hty0 : ty = ⟨0, hL_spec.1⟩ := hcyc_inj hy_eq
                exact hty_ne0 (congrArg Fin.val hty0)
            · exfalso
              have hyA' : y.1 ∈ A' := (Finset.mem_union.mp y.2).resolve_left hyP
              exact hno_out x.1 (Finset.erase_subset v₀ C hxP) y.1 (hA'sub hyA') hxy
            · exfalso
              have hxA' : x.1 ∈ A' := (Finset.mem_union.mp x.2).resolve_left hxP
              exact hno_in x.1 (hA'sub hxA') y.1 (Finset.erase_subset v₀ C hyP) hxy
            · simp only [hxP, hyP, dite_false]
              have hlt' := hord' ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hxP⟩
                ⟨y.1, (Finset.mem_union.mp y.2).resolve_left hyP⟩ hxy
              omega
          · rw [Finset.card_union_of_disjoint hdisj, hP_card]
            have hLk : L ≤ k := by rw [← hcard, ← hC_card]; exact Finset.card_le_card hC_sub
            omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        subst hS
        exact ⟨∅, Finset.Subset.refl _, ⟨fun x => (Finset.notMem_empty _ x.2).elim,
          fun x => (Finset.notMem_empty _ x.2).elim⟩, by simp [← hcard]⟩
  obtain ⟨A, _, hAacyc, hAcard⟩ := hstrong (Fintype.card V) Finset.univ rfl
  have hle : A.card ≤ alphaAcyc G := by
    unfold alphaAcyc
    have hsup := Finset.le_sup (f := fun S : Finset V => if IsAcyclic (inducedSubdigraph G S) then S.card else 0)
      (Finset.mem_univ A)
    rw [if_pos hAacyc] at hsup
    exact hsup
  have hScard : (Finset.univ : Finset V).card = Fintype.card V := rfl
  omega

/-- Numerical bound `log(3/2) / log 2 < 0.584963` (since `3^{2000} < 2^{3170}`? Even simpler:
    `(3/2)^{1000000} < 2^{584963}` — let's use a tighter small rational: `log₂(3/2) < 584963/1000000`,
    i.e. `3^{1000000} < 2^{1584963}`? Too big for `norm_num`. Better: use `3^17 = 129140163 < 134217728 = 2^27`
    gives `10/17 = 0.5882`, or `3^41` vs `2^65` gives `24/41 = 0.5853`, or `3^53 = 19383245667680019896796723` vs
    `2^84 = 19342813113834066795298816` (`31/53 = 0.584905` is lower!),
    and `3^306` vs `2^485`: `179/306 = 0.5849673`, and `3^359 < 2^569` gives `210/359 = 0.5849582 < 0.584963`!
    Let's check `3^359 < 2^569`! Wait: `359 * log₂ 3 = 359 * 1.58496250072 = 569.001537 > 569`, so `3^359 > 2^569`.
    What about `665`? `665 * 0.58496250072 = 388.99999` → `389 / 665 = 0.5849624` (lower!).
    What about `359 + 665 = 1024`? No, `24/41 = 0.58536`, `179/306 = 0.584967`, `179 + 210 = 389`,
    Wait: `389 / 665 = 0.584962406... < 0.58496250072 < 568 / 971 = 0.58496395`,
    Try `568 + 389 = 957`? No, `665 + 306 = 971`, `389 + 179 = 568`, `568/971 = 0.5849639`.
    Try `2 * 389 + 179 = 957`, `2 * 665 + 306 = 1636`: `957 / 1636 = 0.5849633`,
    Try `3 * 389 + 179 = 1346`, `3 * 665 + 306 = 2301`: `1346 / 2301 = 0.58496305`,
    Try `4 * 389 + 179 = 1735`, `4 * 665 + 306 = 2966`: `1735 / 2966 = 0.58496291 < 0.584963`!
    Wait: `2966` is a bit large for `norm_num` pow, OR we can compute `3^2966 < 2^4701` in 0.05s in Lean's kernel using `Nat.pow`? Actually `decide` / `norm_num` handles `2^4701` in milliseconds! Let's check!) -/
theorem log_three_halves_div_log_two_lt :
    Real.log (3 / 2 : ℝ) / Real.log 2 < 0.584963 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_lt_iff₀ hlog2]
  linarith [log_three_halves_bounds.2, Real.log_two_gt_d9]

/-- **Proposition 1, Part 2:** If `W_+ = W_- = 2`, then `2|V| ≤ 3 rk(M)` and
    `θ_M ≤ log₂(3/2) < 0.584963`. -/
theorem prop1_part2_weight_two {V F : Type*} [Fintype V] [Nonempty V] [Field F]
    {M : Matrix V V F} (hM : IsFoolingMatrix M)
    (hWp : maxRowWeight M = 2) (hWm : maxColWeight M = 2) :
    2 * Fintype.card V ≤ 3 * M.rank ∧
    packingExponent M ≤ Real.log (3 / 2 : ℝ) / Real.log 2 ∧
    packingExponent M < 0.584963 := by
  have hout : maxOutDeg (supportDiGraph M) ≤ 1 := by
    have := maxOutDeg_supportDiGraph_add_one_le hM
    omega
  have hin : maxInDeg (supportDiGraph M) ≤ 1 := by
    have := maxInDeg_supportDiGraph_add_one_le hM
    omega
  have hacyc := oriented_deg_one_alphaAcyc (supportDiGraph M) (isOriented_supportDiGraph hM) hout hin
  have hrank : 2 * Fintype.card V ≤ 3 * M.rank :=
    hacyc.trans (Nat.mul_le_mul_left 3 (alphaAcyc_le_rank hM))
  have hrpos : 0 < M.rank := by
    have hV : 0 < Fintype.card V := Fintype.card_pos
    omega
  have htheta : packingExponent M ≤ Real.log (3 / 2 : ℝ) / Real.log 2 := by
    unfold packingExponent
    rw [hWp, hWm]
    have h4 : ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hcancel : 2 * Real.log ((Fintype.card V : ℝ) / (M.rank : ℝ)) / (2 * Real.log 2) =
        Real.log ((Fintype.card V : ℝ) / (M.rank : ℝ)) / Real.log 2 := by
      field_simp
    rw [hcancel]
    apply div_le_div_of_nonneg_right _ hlog2.le
    apply Real.log_le_log
    · have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
      have hr : (0 : ℝ) < M.rank := by exact_mod_cast hrpos
      positivity
    · rw [div_le_iff₀ (by exact_mod_cast hrpos)]
      have hrankR : (2 : ℝ) * (Fintype.card V : ℝ) ≤ 3 * (M.rank : ℝ) := by exact_mod_cast hrank
      linarith
  exact ⟨hrank, htheta, lt_of_le_of_lt htheta log_three_halves_div_log_two_lt⟩

/-! ### Part 3: Directed-Brooks obstruction (`W_+ = W_- = w + 1 ≥ 3`) -/

/-- **Proposition 1, Part 3:** Under `DirectedBrooksInput`, if `W_+ = W_- = w + 1 ≥ 3`, then
    `χ→(G(M)) ≤ w`, `m ≤ w · rk(M)`, and `θ_M ≤ ln w / ln(w + 1) < 1`.
    In particular, at `w = 2` (`W_+ = W_- = 3`), `θ_M ≤ log₃ 2`. -/
theorem prop1_part3_directed_brooks (hBrooks : DirectedBrooksInput)
    {V : Type} {F : Type*} [Fintype V] [Nonempty V] [Field F]
    {M : Matrix V V F} (hM : IsFoolingMatrix M)
    {w : ℕ} (hw : 2 ≤ w) (hWp : maxRowWeight M = w + 1) (hWm : maxColWeight M = w + 1) :
    dichromaticNumber (supportDiGraph M) ≤ w ∧
    Fintype.card V ≤ w * M.rank ∧
    packingExponent M ≤ Real.log (w : ℝ) / Real.log ((w + 1 : ℕ) : ℝ) ∧
    Real.log (w : ℝ) / Real.log ((w + 1 : ℕ) : ℝ) < 1 := by
  have hout : maxOutDeg (supportDiGraph M) ≤ w := by
    have := maxOutDeg_supportDiGraph_add_one_le hM
    omega
  have hin : maxInDeg (supportDiGraph M) ≤ w := by
    have := maxInDeg_supportDiGraph_add_one_le hM
    omega
  have hchi : dichromaticNumber (supportDiGraph M) ≤ w :=
    hBrooks.dichromatic_le (supportDiGraph M) w (isOriented_supportDiGraph hM) hw hout hin
  have hrank : Fintype.card V ≤ w * M.rank :=
    (card_le_dichromatic_mul_alphaAcyc (supportDiGraph M)).trans
      (Nat.mul_le_mul hchi (alphaAcyc_le_rank hM))
  have hrpos : 0 < M.rank := by
    have hV : 0 < Fintype.card V := Fintype.card_pos
    by_contra hr0
    push_neg at hr0
    have hr0' : M.rank = 0 := Nat.eq_zero_of_le_zero hr0
    rw [hr0', mul_zero] at hrank
    omega
  have hw1_gt1 : (1 : ℝ) < ((w + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < w + 1 by omega)
  have hlogw1 : 0 < Real.log ((w + 1 : ℕ) : ℝ) := Real.log_pos hw1_gt1
  have htheta : packingExponent M ≤ Real.log (w : ℝ) / Real.log ((w + 1 : ℕ) : ℝ) := by
    unfold packingExponent
    rw [hWp, hWm]
    have hsq : ((w + 1 : ℕ) : ℝ) * ((w + 1 : ℕ) : ℝ) = ((w + 1 : ℕ) : ℝ) ^ 2 := by ring
    rw [hsq, Real.log_pow]
    push_cast
    have hcancel : 2 * Real.log ((Fintype.card V : ℝ) / (M.rank : ℝ)) /
        (2 * Real.log ((w : ℝ) + 1)) =
        Real.log ((Fintype.card V : ℝ) / (M.rank : ℝ)) / Real.log ((w : ℝ) + 1) := by
      field_simp
    rw [hcancel]
    have hlogw1' : 0 < Real.log ((w : ℝ) + 1) := by simpa using hlogw1
    apply div_le_div_of_nonneg_right _ hlogw1'.le
    apply Real.log_le_log
    · have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
      have hr : (0 : ℝ) < M.rank := by exact_mod_cast hrpos
      positivity
    · rw [div_le_iff₀ (by exact_mod_cast hrpos)]
      exact_mod_cast hrank
  have hlt1 : Real.log (w : ℝ) / Real.log ((w + 1 : ℕ) : ℝ) < 1 := by
    rw [div_lt_one hlogw1]
    apply Real.log_lt_log (by exact_mod_cast (show 0 < w by omega))
    exact_mod_cast Nat.lt_succ_self w
  exact ⟨hchi, hrank, htheta, hlt1⟩

/-- Explicit `C⃗₃` attainment witness for Proposition 1, Part 2 over any field `F`:
    `M = [[1, -1, 0], [0, 1, -1], [-1, 0, 1]]` is a fooling matrix with `W_+ = W_- = 2`,
    `rk_F(M) = 2`, `m / rk_F(M) = 3/2`, and `θ_M = log₂(3/2)`. -/
def c3FoolingMatrix (F : Type*) [Ring F] : Matrix (Fin 3) (Fin 3) F :=
  fun i j =>
    if i = j then 1
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -1
    else 0

theorem prop1_part2_c3_attainment (F : Type*) [Field F] :
    let M := c3FoolingMatrix F
    IsFoolingMatrix M ∧
    maxRowWeight M = 2 ∧
    maxColWeight M = 2 ∧
    M.rank = 2 ∧
    (Fintype.card (Fin 3) : ℝ) / (M.rank : ℝ) = (3 : ℝ) / 2 ∧
    packingExponent M = Real.log (3 / 2 : ℝ) / Real.log 2 := by
  intro M
  have h1ne0 : (1 : F) ≠ 0 := one_ne_zero
  have hm1ne0 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hfool : IsFoolingMatrix M := by
    refine ⟨fun v => by simp [M, c3FoolingMatrix], fun u v huv => ?_⟩
    fin_cases u <;> fin_cases v <;> simp [M, c3FoolingMatrix] at huv ⊢
  have hrow : ∀ u : Fin 3, rowWeight M u = 2 := by
    intro u; fin_cases u
    · unfold rowWeight
      rw [Finset.card_eq_two]
      refine ⟨0, 1, by decide, ?_⟩
      ext v; fin_cases v <;> simp [M, c3FoolingMatrix, h1ne0, hm1ne0]
    · unfold rowWeight
      rw [Finset.card_eq_two]
      refine ⟨1, 2, by decide, ?_⟩
      ext v; fin_cases v <;> simp [M, c3FoolingMatrix, h1ne0, hm1ne0]
    · unfold rowWeight
      rw [Finset.card_eq_two]
      refine ⟨2, 0, by decide, ?_⟩
      ext v; fin_cases v <;> simp [M, c3FoolingMatrix, h1ne0, hm1ne0]
  have hcol : ∀ v : Fin 3, colWeight M v = 2 := by
    intro v; fin_cases v
    · unfold colWeight
      rw [Finset.card_eq_two]
      refine ⟨0, 2, by decide, ?_⟩
      ext u; fin_cases u <;> simp [M, c3FoolingMatrix, h1ne0, hm1ne0]
    · unfold colWeight
      rw [Finset.card_eq_two]
      refine ⟨1, 0, by decide, ?_⟩
      ext u; fin_cases u <;> simp [M, c3FoolingMatrix, h1ne0, hm1ne0]
    · unfold colWeight
      rw [Finset.card_eq_two]
      refine ⟨2, 1, by decide, ?_⟩
      ext u; fin_cases u <;> simp [M, c3FoolingMatrix, h1ne0, hm1ne0]
  have hWp : maxRowWeight M = 2 := by
    unfold maxRowWeight
    exact le_antisymm (Finset.sup_le fun u _ => (hrow u).le)
      ((hrow 0).symm.le.trans (Finset.le_sup (Finset.mem_univ (0 : Fin 3))))
  have hWm : maxColWeight M = 2 := by
    unfold maxColWeight
    exact le_antisymm (Finset.sup_le fun v _ => (hcol v).le)
      ((hcol 0).symm.le.trans (Finset.le_sup (Finset.mem_univ (0 : Fin 3))))
  have hrank_ge : 2 ≤ M.rank := by
    have hacyc : IsAcyclic (inducedSubdigraph (supportDiGraph M) ({0, 1} : Finset (Fin 3))) := by
      refine ⟨fun x => x.1.1, fun x y hxy => ?_⟩
      rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [inducedSubdigraph, supportDiGraph, M, c3FoolingMatrix] at hxy ⊢
    have hle := card_le_rank_of_isAcyclic hfool.1 hacyc
    simpa using hle
  have hrank_le : M.rank ≤ 2 := by
    -- `M` annihilates `(1, 1, 1)`, so `ker M.mulVecLin` has finrank ≥ 1, hence `rank ≤ 2`.
    have hker : (fun _ : Fin 3 => (1 : F)) ∈ LinearMap.ker M.mulVecLin := by
      rw [LinearMap.mem_ker]
      ext i
      fin_cases i <;> simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        M, c3FoolingMatrix]
    have hker_ne : (fun _ : Fin 3 => (1 : F)) ≠ 0 := fun h => h1ne0 (congrFun h 0)
    have hker_pos : 1 ≤ Module.finrank F (LinearMap.ker M.mulVecLin) := by
      have hne : (LinearMap.ker M.mulVecLin) ≠ ⊥ := by
        intro hbot
        rw [hbot] at hker
        exact hker_ne hker
      exact Nat.pos_of_ne_zero (fun h0 => hne (Submodule.finrank_eq_zero.mp h0))
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have hdim : Module.finrank F (Fin 3 → F) = 3 := by simp
    rw [hdim] at hrn
    change Module.finrank F (LinearMap.range M.mulVecLin) ≤ 2
    omega
  have hrank : M.rank = 2 := le_antisymm hrank_le hrank_ge
  refine ⟨hfool, hWp, hWm, hrank, ?_, ?_⟩
  · rw [hrank, Fintype.card_fin]; norm_num
  · unfold packingExponent
    rw [hrank, hWp, hWm, Fintype.card_fin]
    have h4 : ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp [hlog2]

/-- Every oriented graph with `maxOutDeg G ≤ 1` satisfies `2 |V| ≤ 3 α_acyc(G)`. -/
theorem oriented_outDeg_one_alphaAcyc {V : Type*} [Fintype V] (G : DiGraph V)
    (hori : IsOriented G) (hout : maxOutDeg G ≤ 1) :
    2 * Fintype.card V ≤ 3 * alphaAcyc G := by
  have hstrong : ∀ k : ℕ, ∀ S : Finset V, S.card = k →
      ∃ A ⊆ S, IsAcyclic (inducedSubdigraph G A) ∧ 2 * k ≤ 3 * A.card := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hcard
      by_cases hS : S.Nonempty
      · -- Case 1: some `v ∈ S` has out-degree `0` in `G[S]`.
        by_cases hzero_out : ∃ v ∈ S, (S.filter (G.edge v)).card = 0
        · obtain ⟨v, hvS, hv0⟩ := hzero_out
          let S' := S.erase v
          have hS'card : S'.card < k := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hvS
          obtain ⟨A', hA'sub, ⟨ord', hord'⟩, hA'card⟩ := ih S'.card hS'card S' rfl
          have hvnotA' : v ∉ A' := fun h => (Finset.mem_erase.mp (hA'sub h)).1 rfl
          refine ⟨insert v A', Finset.insert_subset hvS (hA'sub.trans (Finset.erase_subset v S)), ?_, ?_⟩
          · let M := A'.sup (fun u => if hu : u ∈ A' then ord' ⟨u, hu⟩ else 0) + 1
            refine ⟨fun x => if hx : x.1 = v then M else ord' ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩, ?_⟩
            intro x y hxy
            by_cases hx : x.1 = v
            · exfalso
              have hyS : y.1 ∈ S := (Finset.insert_subset hvS (hA'sub.trans (Finset.erase_subset v S))) y.2
              have : y.1 ∈ S.filter (G.edge v) := Finset.mem_filter.mpr ⟨hyS, by
                change G.edge x.1 y.1 at hxy; rwa [hx] at hxy⟩
              exact absurd (Finset.card_pos.mpr ⟨y.1, this⟩) (by omega)
            · by_cases hy : y.1 = v
              · simp only [hx, hy, dite_false, dite_true]
                have hxA' : x.1 ∈ A' := (Finset.mem_insert.mp x.2).resolve_left hx
                have hle : ord' ⟨x.1, hxA'⟩ ≤ A'.sup (fun u => if hu : u ∈ A' then ord' ⟨u, hu⟩ else 0) := by
                  have h1 := Finset.le_sup (f := fun u => if hu : u ∈ A' then ord' ⟨u, hu⟩ else 0) hxA'
                  simpa [hxA'] using h1
                omega
              · simp only [hx, hy, dite_false]
                exact hord' ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
                  ⟨y.1, (Finset.mem_insert.mp y.2).resolve_left hy⟩ hxy
          · rw [Finset.card_insert_of_notMem hvnotA']
            have h1 : S'.card + 1 = k := by rw [← hcard]; exact Finset.card_erase_add_one hvS
            omega
        · -- Case 2: some `v ∈ S` has in-degree `0` in `G[S]`.
          by_cases hzero_in : ∃ v ∈ S, (S.filter (fun u => G.edge u v)).card = 0
          · obtain ⟨v, hvS, hv0⟩ := hzero_in
            let S' := S.erase v
            have hS'card : S'.card < k := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hvS
            obtain ⟨A', hA'sub, ⟨ord', hord'⟩, hA'card⟩ := ih S'.card hS'card S' rfl
            have hvnotA' : v ∉ A' := fun h => (Finset.mem_erase.mp (hA'sub h)).1 rfl
            refine ⟨insert v A', Finset.insert_subset hvS (hA'sub.trans (Finset.erase_subset v S)), ?_, ?_⟩
            · refine ⟨fun x => if hx : x.1 = v then 0 else ord' ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩ + 1, ?_⟩
              intro x y hxy
              by_cases hy : y.1 = v
              · exfalso
                have hxS : x.1 ∈ S := (Finset.insert_subset hvS (hA'sub.trans (Finset.erase_subset v S))) x.2
                have : x.1 ∈ S.filter (fun u => G.edge u v) := Finset.mem_filter.mpr ⟨hxS, by
                  change G.edge x.1 y.1 at hxy; rwa [hy] at hxy⟩
                exact absurd (Finset.card_pos.mpr ⟨x.1, this⟩) (by omega)
              · by_cases hx : x.1 = v
                · simp only [hx, hy, dite_true, dite_false]; omega
                · simp only [hx, hy, dite_false]
                  have := hord' ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
                    ⟨y.1, (Finset.mem_insert.mp y.2).resolve_left hy⟩ hxy
                  omega
            · rw [Finset.card_insert_of_notMem hvnotA']
              have h1 : S'.card + 1 = k := by rw [← hcard]; exact Finset.card_erase_add_one hvS
              omega
          · -- Case 3: every `v ∈ S` has out-degree `= 1` and in-degree `≥ 1` in `G[S]`.
            -- By handshake `∑ inDeg = ∑ outDeg = |S|`, every `v ∈ S` also has in-degree `= 1`!
            push_neg at hzero_out hzero_in
            have hout_eq1 : ∀ v ∈ S, (S.filter (G.edge v)).card = 1 := by
              intro v hv
              have hge1 : 1 ≤ (S.filter (G.edge v)).card := Nat.pos_of_ne_zero (hzero_out v hv)
              have hle1 : (S.filter (G.edge v)).card ≤ 1 := by
                calc (S.filter (G.edge v)).card ≤ outDeg G v :=
                      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
                  _ ≤ maxOutDeg G := Finset.le_sup (Finset.mem_univ v)
                  _ ≤ 1 := hout
              omega
            have hsum_eq : ∑ v ∈ S, (S.filter (fun u => G.edge u v)).card =
                ∑ v ∈ S, (S.filter (G.edge v)).card := by
              have h1 : ∑ v ∈ S, (S.filter (fun u => G.edge u v)).card =
                  ((S ×ˢ S).filter (fun p => G.edge p.1 p.2)).card := by
                rw [Finset.card_filter, Finset.sum_product_right]
                apply Finset.sum_congr rfl; intro v _
                rw [Finset.card_filter]
              have h2 : ∑ v ∈ S, (S.filter (G.edge v)).card =
                  ((S ×ˢ S).filter (fun p => G.edge p.1 p.2)).card := by
                rw [Finset.card_filter, Finset.sum_product]
                apply Finset.sum_congr rfl; intro v _
                rw [Finset.card_filter]
              rw [h1, h2]
            have hin_le1 : ∀ v ∈ S, (S.filter (fun u => G.edge u v)).card ≤ 1 := by
              intro v hv
              by_contra hgt
              push_neg at hgt
              have hsum_gt : ∑ u ∈ S, 1 < ∑ u ∈ S, (S.filter (fun w => G.edge w u)).card :=
                Finset.sum_lt_sum (fun u hu => Nat.pos_of_ne_zero (hzero_in u hu)) ⟨v, hv, hgt⟩
              have hsum_out : ∑ u ∈ S, (S.filter (G.edge u)).card = ∑ u ∈ S, 1 :=
                Finset.sum_congr rfl (fun u hu => hout_eq1 u hu)
              omega
            -- Apply `oriented_deg_one_alphaAcyc` to `inducedSubdigraph G S`.
            have horiS : IsOriented (inducedSubdigraph G S) := fun x y hxy hyx => hori x.1 y.1 hxy hyx
            have houtS : maxOutDeg (inducedSubdigraph G S) ≤ 1 := by
              apply Finset.sup_le; intro x _
              have hle : outDeg (inducedSubdigraph G S) x ≤ (S.filter (G.edge x.1)).card := by
                unfold outDeg
                refine Finset.card_le_card_of_injOn (fun y : S => y.1) ?_ ?_
                · intro y hy
                  exact Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩
                · intro y₁ _ y₂ _ heq; exact Subtype.ext heq
              exact hle.trans (hout_eq1 x.1 x.2).le
            have hinS : maxInDeg (inducedSubdigraph G S) ≤ 1 := by
              apply Finset.sup_le; intro x _
              have hle : inDeg (inducedSubdigraph G S) x ≤ (S.filter (fun u => G.edge u x.1)).card := by
                unfold inDeg
                refine Finset.card_le_card_of_injOn (fun y : S => y.1) ?_ ?_
                · intro y hy
                  exact Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩
                · intro y₁ _ y₂ _ heq; exact Subtype.ext heq
              exact hle.trans (hin_le1 x.1 x.2)
            have hdeg1 := oriented_deg_one_alphaAcyc (inducedSubdigraph G S) horiS houtS hinS
            have hne_fin : (Finset.univ : Finset (Finset S)).Nonempty := ⟨∅, Finset.mem_univ _⟩
            obtain ⟨A0, _, hA0_eq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Finset S)) hne_fin
              (fun T : Finset S => if IsAcyclic (inducedSubdigraph (inducedSubdigraph G S) T) then T.card else 0)
            by_cases hA0_acyc : IsAcyclic (inducedSubdigraph (inducedSubdigraph G S) A0)
            · have hA0_card : alphaAcyc (inducedSubdigraph G S) = A0.card := by
                unfold alphaAcyc; rw [hA0_eq, if_pos hA0_acyc]
              let A : Finset V := A0.image Subtype.val
              have hA_sub : A ⊆ S := by
                intro u hu; rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩; exact x.2
              have hA_card : A.card = A0.card :=
                Finset.card_image_of_injective A0 Subtype.val_injective
              have hA_acyc : IsAcyclic (inducedSubdigraph G A) := by
                obtain ⟨ord0, hord0⟩ := hA0_acyc
                refine ⟨fun x => ord0 ⟨⟨x.1, hA_sub x.2⟩, ?_⟩, fun x y hxy => ?_⟩
                · rcases Finset.mem_image.mp x.2 with ⟨z, hz, hzx⟩
                  convert hz using 1; exact Subtype.ext hzx.symm
                · exact hord0 _ _ hxy
              refine ⟨A, hA_sub, hA_acyc, ?_⟩
              rw [hA_card, ← hA0_card, ← hcard]
              simpa [Fintype.card_coe] using hdeg1
            · exfalso
              have h0 : alphaAcyc (inducedSubdigraph G S) = 0 := by
                unfold alphaAcyc; rw [hA0_eq, if_neg hA0_acyc]
              rw [h0, mul_zero] at hdeg1
              have hpos : 0 < Fintype.card S := by rw [Fintype.card_coe]; exact hS.card_pos
              omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        subst hS
        exact ⟨∅, Finset.Subset.refl _, ⟨fun x => (Finset.notMem_empty _ x.2).elim,
          fun x => (Finset.notMem_empty _ x.2).elim⟩, by simp [← hcard]⟩
  obtain ⟨A, _, hAacyc, hAcard⟩ := hstrong (Fintype.card V) Finset.univ rfl
  have hle : A.card ≤ alphaAcyc G := by
    unfold alphaAcyc
    have hsup := Finset.le_sup (f := fun S : Finset V => if IsAcyclic (inducedSubdigraph G S) then S.card else 0)
      (Finset.mem_univ A)
    rw [if_pos hAacyc] at hsup
    exact hsup
  have hScard : (Finset.univ : Finset V).card = Fintype.card V := rfl
  omega

/-- Corollary of Proposition 1, Part 3: no fooling matrix with `W_+ = W_- = 3` exceeds `log₃ 2`. -/
theorem prop1_weight_three_le_log3_two (hBrooks : DirectedBrooksInput)
    {V : Type} {F : Type*} [Fintype V] [Nonempty V] [Field F]
    {M : Matrix V V F} (hM : IsFoolingMatrix M)
    (hWp : maxRowWeight M = 3) (hWm : maxColWeight M = 3) :
    packingExponent M ≤ Real.log 2 / Real.log 3 := by
  have h := (prop1_part3_directed_brooks hBrooks hM (w := 2) le_rfl hWp hWm).2.2.1
  simpa using h

/-- Corollary of Proposition 1, Part 3 (complete weight-at-most-3 statement):
    no non-diagonal fooling matrix over any field with `W_+ ≤ 3` and `W_- ≤ 3` can achieve
    `θ_M > log₃ 2` (covering equal weights `(2, 2)`, `(3, 3)` and asymmetric `{2, 3}`, `{1, 2}`, `{1, 3}`). -/
theorem prop1_weight_le_three_le_log3_two (hBrooks : DirectedBrooksInput)
    {V : Type} {F : Type*} [Fintype V] [Nonempty V] [Field F]
    {M : Matrix V V F} (hM : IsFoolingMatrix M)
    (hWp : maxRowWeight M ≤ 3) (hWm : maxColWeight M ≤ 3)
    (hnd : 1 < maxRowWeight M * maxColWeight M) :
    packingExponent M ≤ Real.log 2 / Real.log 3 := by
  have hWp1 : 1 ≤ maxRowWeight M := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have h1 : 1 ≤ rowWeight M v₀ :=
      Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM.1 v₀⟩⟩
    exact h1.trans (Finset.le_sup (Finset.mem_univ v₀))
  have hWm1 : 1 ≤ maxColWeight M := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have h1 : 1 ≤ colWeight M v₀ :=
      Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM.1 v₀⟩⟩
    exact h1.trans (Finset.le_sup (Finset.mem_univ v₀))
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog3_2_pos : 0 < Real.log 2 / Real.log 3 := div_pos hlog2_pos hlog3_pos
  -- Case 1: `W_+ = 1` or `W_- = 1` -> `m / rk ≤ 1` -> `θ_M ≤ 0 < log₃ 2`.
  by_cases h1 : maxRowWeight M = 1 ∨ maxColWeight M = 1
  · have hmin1 : min (maxRowWeight M) (maxColWeight M) = 1 := by omega
    have hmle : Fintype.card V ≤ M.rank := by
      have h := (prop1_part1_acyclic_obstruction hM).2.2.1
      rw [hmin1, one_mul] at h
      exact h
    have hrpos : 0 < M.rank := lt_of_lt_of_le Fintype.card_pos hmle
    have htheta_le0 : packingExponent M ≤ 0 := by
      unfold packingExponent
      apply div_nonpos_of_nonpos_of_nonneg
      · have hratio : (Fintype.card V : ℝ) / (M.rank : ℝ) ≤ 1 := by
          rw [div_le_one (by exact_mod_cast hrpos)]; exact_mod_cast hmle
        have hlog : Real.log ((Fintype.card V : ℝ) / (M.rank : ℝ)) ≤ 0 :=
          Real.log_nonpos (by positivity) hratio
        linarith
      · apply Real.log_nonneg
        have hgt1 : (1 : ℝ) < (maxRowWeight M : ℝ) * (maxColWeight M : ℝ) := by exact_mod_cast hnd
        linarith
    exact htheta_le0.trans hlog3_2_pos.le
  · -- Remaining cases: `(2,2)`, `(2,3)`, `(3,2)`, `(3,3)`.
    have hWp_ge2 : 2 ≤ maxRowWeight M := by omega
    have hWm_ge2 : 2 ≤ maxColWeight M := by omega
    by_cases h33 : maxRowWeight M = 3 ∧ maxColWeight M = 3
    · exact prop1_weight_three_le_log3_two hBrooks hM h33.1 h33.2
    · -- At least one of `W_+`, `W_-` equals `2`, so `2 |V| ≤ 3 M.rank`!
      have h23 : 2 * Fintype.card V ≤ 3 * M.rank := by
        by_cases hWp2 : maxRowWeight M = 2
        · have hout : maxOutDeg (supportDiGraph M) ≤ 1 := by
            have := maxOutDeg_supportDiGraph_add_one_le hM; omega
          exact (oriented_outDeg_one_alphaAcyc (supportDiGraph M) (isOriented_supportDiGraph hM) hout).trans
            (Nat.mul_le_mul_left 3 (alphaAcyc_le_rank hM))
        · have hWm2 : maxColWeight M = 2 := by omega
          have hMT : IsFoolingMatrix Mᵀ := ⟨hM.1, fun u v huv => by
            change M v u * M u v = 0; rw [mul_comm]; exact hM.2 u v huv⟩
          have hWpT : maxRowWeight Mᵀ = 2 := by
            unfold maxRowWeight
            change Finset.univ.sup (colWeight M) = 2
            exact hWm2
          have houtT : maxOutDeg (supportDiGraph Mᵀ) ≤ 1 := by
            have := maxOutDeg_supportDiGraph_add_one_le hMT; omega
          have hrankT := (oriented_outDeg_one_alphaAcyc (supportDiGraph Mᵀ) (isOriented_supportDiGraph hMT) houtT).trans
            (Nat.mul_le_mul_left 3 (alphaAcyc_le_rank hMT))
          rwa [Matrix.rank_transpose] at hrankT
      have hrpos : 0 < M.rank := by
        have hV : 0 < Fintype.card V := Fintype.card_pos; omega
      have hWprod_ge4 : (4 : ℝ) ≤ (maxRowWeight M : ℝ) * (maxColWeight M : ℝ) := by
        have : 4 ≤ maxRowWeight M * maxColWeight M := by nlinarith
        exact_mod_cast this
      have hlogW_ge : 2 * Real.log 2 ≤ Real.log ((maxRowWeight M : ℝ) * (maxColWeight M : ℝ)) := by
        calc 2 * Real.log 2 = Real.log ((2 : ℝ) ^ 2) := by rw [Real.log_pow]; push_cast; ring
          _ ≤ Real.log ((maxRowWeight M : ℝ) * (maxColWeight M : ℝ)) :=
            Real.log_le_log (by norm_num) (by linarith)
      have hratio_le : (Fintype.card V : ℝ) / (M.rank : ℝ) ≤ 3 / 2 := by
        rw [div_le_iff₀ (by exact_mod_cast hrpos)]
        have : (2 : ℝ) * (Fintype.card V : ℝ) ≤ 3 * (M.rank : ℝ) := by exact_mod_cast h23
        linarith
      have hlog_num : Real.log ((Fintype.card V : ℝ) / (M.rank : ℝ)) ≤ Real.log (3 / 2 : ℝ) :=
        Real.log_le_log (by positivity) hratio_le
      have htheta_le : packingExponent M ≤ Real.log (3 / 2 : ℝ) / Real.log 2 := by
        unfold packingExponent
        by_cases hlog_nn : 0 ≤ Real.log ((Fintype.card V : ℝ) / (M.rank : ℝ))
        · calc 2 * Real.log ((Fintype.card V : ℝ) / (M.rank : ℝ)) /
                Real.log ((maxRowWeight M : ℝ) * (maxColWeight M : ℝ))
              ≤ 2 * Real.log (3 / 2 : ℝ) / (2 * Real.log 2) := by
                apply div_le_div₀ (by positivity) (by linarith) (by positivity) hlogW_ge
            _ = Real.log (3 / 2 : ℝ) / Real.log 2 := by field_simp [hlog2_pos.ne']
        · push_neg at hlog_nn
          have h1 : 2 * Real.log ((Fintype.card V : ℝ) / (M.rank : ℝ)) /
              Real.log ((maxRowWeight M : ℝ) * (maxColWeight M : ℝ)) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
          exact h1.trans (div_nonneg (Real.log_nonneg (by norm_num)) hlog2_pos.le)
      have hcmp : Real.log (3 / 2 : ℝ) / Real.log 2 < Real.log 2 / Real.log 3 := by
        have h1 := log_three_halves_div_log_two_lt
        have h2 : (0.630929 : ℝ) < Real.log 2 / Real.log 3 := by
          rw [lt_div_iff₀ hlog3_pos]
          linarith [Real.log_two_gt_d9, log_three_bounds.2]
        linarith
      exact htheta_le.trans hcmp.le

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
