import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Proposition 1: Local-MDS Forcing and Separation at `(6, 3, 3, 1)`

Formalizes Proposition 1(a)–(c) of `paper/mr-lrc-field-size-bounds/main.tex`:
- (a) `(g - 1)(r - a) ≥ h` forces every local block `L_i` to be MDS and `q* = q*_MDS`.
- (b) `r ≥ a + h` forces both `L_i` and `[L_i; G_i]` to be MDS (all `h ≥ 1`).
- (c) Among `a = 1, h = 3, g ≥ 2, r ≥ 3`, `(g - 1)(r - a) ≥ h` fails solely at
      `(g, r) = (2, 3)`, where `q*(6, 3, 3, 1) = 2 < 3 = q*_MDS(6, 3, 3, 1)`.
-/

namespace InfoTheory.PaperProofs.MrLrcFieldSizeBounds

open scoped BigOperators Matrix

/-- Greedy allocation: if `m * c ≥ h` on a finite set of size `m`, we can assign values
`e : Fin m → ℕ` with `e j ≤ c` and `∑ j, e j = h`. -/
lemma exists_bounded_sum {m c h : ℕ} (hm : h ≤ m * c) :
    ∃ e : Fin m → ℕ, (∀ j, e j ≤ c) ∧ (∑ j : Fin m, e j = h) := by
  induction m generalizing h with
  | zero =>
    simp at hm
    subst hm
    exact ⟨Fin.elim0, fun j => j.elim0, by simp⟩
  | succ m ih =>
    let last := min h c
    have hrem : h - last ≤ m * c := by
      simp only [last]
      by_cases hle : h ≤ c
      · simp [min_eq_left hle]
      · push Not at hle
        rw [min_eq_right hle.le]
        rw [Nat.succ_mul] at hm
        omega
    rcases ih hrem with ⟨e', he'_le, he'_sum⟩
    refine ⟨Fin.snoc e' last, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simp [Fin.snoc_last, last]
      · intro k
        simp [Fin.snoc_castSucc, he'_le k]
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, he'_sum]
      have : last ≤ h := min_le_left h c
      omega

/-- Allocation of `h` extras across all groups `j ≠ i`, each bounded by `c`. -/
lemma exists_extra_excluding {g c h : ℕ} (i : Fin g) (hg : (g - 1) * c ≥ h) :
    ∃ e : Fin g → ℕ, e i = 0 ∧ (∀ j, e j ≤ c) ∧ (∑ j : Fin g, e j = h) := by
  have hpos : 0 < g := Fin.pos i
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [Nat.succ_sub_one] at hg
  rcases exists_bounded_sum hg with ⟨e', he'_le, he'_sum⟩
  let σ : Fin (m + 1) ≃ Option (Fin m) := finSuccEquiv' i
  let e : Fin (m + 1) → ℕ := fun j =>
    match σ j with
    | none => 0
    | some k => e' k
  refine ⟨e, ?_, ?_, ?_⟩
  · change (match finSuccEquiv' i i with | none => 0 | some k => e' k) = 0
    rw [finSuccEquiv'_at]
  · intro j
    dsimp [e]
    cases σ j with
    | none => exact Nat.zero_le c
    | some k => exact he'_le k
  · have hsum : ∑ j : Fin (m + 1), e j = ∑ x : Option (Fin m),
        (match x with | none => 0 | some k => e' k) :=
      Fintype.sum_equiv σ _ _ (fun _ => rfl)
    rw [hsum, Fintype.sum_option, zero_add]
    exact he'_sum

/-- If a finite set has at least `k` elements, it has a subset of cardinality `k`. -/
lemma exists_finset_card {r k : ℕ} (hk : k ≤ r) :
    ∃ S : Finset (Fin r), S.card = k := by
  have : k ≤ (Finset.univ : Finset (Fin r)).card := by simp [hk]
  rcases Finset.exists_subset_card_eq this with ⟨S, _, hS⟩
  exact ⟨S, hS⟩

/-- Build a subset `E ⊆ Fin g × Fin r` from slices `S : Fin g → Finset (Fin r)`. -/
def ofSlices {g r : ℕ} (S : Fin g → Finset (Fin r)) : Finset (Fin g × Fin r) :=
  Finset.univ.biUnion fun i => (S i).image (fun j => (i, j))

lemma groupSlice_ofSlices {g r : ℕ} (S : Fin g → Finset (Fin r)) (i : Fin g) :
    groupSlice (ofSlices S) i = S i := by
  ext j
  simp only [mem_groupSlice, ofSlices, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨i', j', hj', rfl, rfl⟩; exact hj'
  · intro hj; exact ⟨i, j, hj, rfl, rfl⟩

/-- For square `M|_E`, `ColsNonsingular M E` implies no nonzero left kernel vector. -/
lemma vecMul_eq_zero_of_colsNonsingular {F : Type*} [Field F]
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Matrix α β F) (E : Finset β) (hcard : Fintype.card α = E.card)
    (hns : ColsNonsingular M E) (u : α → F)
    (hu : ∀ b ∈ E, (u ᵥ* M) b = 0) : u = 0 := by
  have he : Nonempty (α ≃ E) := by
    rw [← Fintype.card_eq]
    simpa [Fintype.card_coe] using hcard
  rcases he with ⟨e⟩
  have hdet : IsUnit (M.submatrix id (fun i => (e i).1)).det :=
    (colsNonsingular_iff_isUnit_det M E e).mp hns
  let A : Matrix α α F := M.submatrix id (fun i => (e i).1)
  have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hdet
  rcases hA with ⟨U, hU⟩
  have huA : u ᵥ* A = 0 := by
    ext j
    have hj : (e j).1 ∈ E := (e j).2
    simpa [A, Matrix.vecMul, dotProduct] using hu (e j).1 hj
  have h1 : (u ᵥ* A) ᵥ* (U.inv : Matrix α α F) = 0 := by rw [huA, Matrix.zero_vecMul]
  rw [Matrix.vecMul_vecMul, ← hU, U.val_inv, Matrix.vecMul_one] at h1
  exact h1

/-- **Proposition 1(a)** (Local-MDS forcing):
If `(g - 1)(r - a) ≥ h`, then in every `(gr, r, h, a)` MR-LRC, every local block `L_i`
is an `[r, r - a]` MDS parity-check matrix. -/
theorem prop1a_local_mds_forcing {F : Type*} [Field F] {g r h a : ℕ}
    (hg : 2 ≤ g) (har : a < r) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (hcond : h ≤ (g - 1) * (r - a))
    {L : Fin g → Matrix (Fin a) (Fin r) F}
    {G : Fin g → Matrix (Fin h) (Fin r) F}
    (hMR : IsMRLRC L G) :
    ∀ i : Fin g, IsMDSMatrix (L i) := by
  intro i S hS
  -- Allocate `h` extras among `j ≠ i`
  rcases exists_extra_excluding i hcond with ⟨e, hei, hele, hesum⟩
  -- Build slices: `S` at `i`, arbitrary size `a + e j` at `j ≠ i`
  have hslice_ex : ∀ j : Fin g, ∃ T : Finset (Fin r), T.card = a + e j ∧ (j = i → T = S) := by
    intro j
    by_cases hji : j = i
    · subst hji
      exact ⟨S, by omega, fun _ => rfl⟩
    · have hle : a + e j ≤ r := by have := hele j; omega
      rcases exists_finset_card hle with ⟨T, hT⟩
      exact ⟨T, hT, fun h => absurd h hji⟩
  choose T hTcard hTi using hslice_ex
  let E := ofSlices T
  have hEadm : IsAdmissible g r h a E := by
    refine ⟨e, hele, hesum, fun j => ?_⟩
    rw [groupSlice_ofSlices, hTcard j]
  have hns : ColsNonsingular (parityCheckMatrix L G) E := hMR E hEadm
  -- Show `L i |_ S` is nonsingular via `det` / transpose
  have heS : Nonempty (Fin a ≃ S) := by
    rw [← Fintype.card_eq]
    simpa [Fintype.card_coe] using hS.symm
  rcases heS with ⟨eS⟩
  rw [colsNonsingular_iff_isUnit_det (L i) S eS]
  rw [← Matrix.isUnit_iff_isUnit_det]
  -- Equivalently, `(L i |_ S)^T` has trivial kernel, i.e., `u ᵥ* (L i |_ S) = 0 → u = 0`
  let A : Matrix (Fin a) (Fin a) F := (L i).submatrix id (fun k => (eS k).1)
  have hleft : ∀ u : Fin a → F, u ᵥ* A = 0 → u = 0 := by
    intro u hu
    let U : (Fin g × Fin a) ⊕ Fin h → F := fun row =>
      match row with
      | Sum.inl (j, s) => if j = i then u s else 0
      | Sum.inr _ => 0
    have hU : ∀ p ∈ E, (U ᵥ* parityCheckMatrix L G) p = 0 := by
      rintro ⟨j, c⟩ hmem
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, U, parityCheckMatrix,
        Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · by_cases hji : i = j
        · subst hji
          have hcS : c ∈ S := by
            have := (mem_groupSlice (E := E) (i := i) (j := c)).mpr hmem
            rw [groupSlice_ofSlices, hTi i rfl] at this
            exact this
          have h0 := congrFun hu (eS.symm ⟨c, hcS⟩)
          simpa [A, Matrix.vecMul, dotProduct] using h0
        · simp [hji]
      · intro j' _ hj'
        simp [hj']
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hcardE : Fintype.card ((Fin g × Fin a) ⊕ Fin h) = E.card := by
      rw [card_of_isAdmissible hEadm]
      simp
    have hU0 : U = 0 := vecMul_eq_zero_of_colsNonsingular (parityCheckMatrix L G) E hcardE hns U hU
    ext s
    have := congrFun hU0 (Sum.inl (i, s))
    simpa [U] using this
  -- `u ᵥ* A = 0 → u = 0` means `Aᵀ.mulVecLin` is injective, hence `Aᵀ` is a unit, hence `A` is a unit!
  have hkerT : LinearMap.ker Aᵀ.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at hu
    exact hleft u hu
  have hdetT : IsUnit Aᵀ.det := by
    have hinj : Function.Injective Aᵀ.mulVecLin := LinearMap.ker_eq_bot.mp hkerT
    have hbij : Function.Bijective Aᵀ.mulVecLin :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let f := LinearEquiv.ofBijective Aᵀ.mulVecLin hbij
    let B := LinearMap.toMatrix' f.symm.toLinearMap
    have hAB : Aᵀ * B = 1 := by
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun v => ?_
      simp only [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply,
        B, Matrix.toLin'_toMatrix']
      exact f.apply_symm_apply v
    have hBA : B * Aᵀ = 1 := by
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun v => ?_
      simp only [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply,
        B, Matrix.toLin'_toMatrix']
      exact f.symm_apply_apply v
    exact (Matrix.isUnit_iff_isUnit_det Aᵀ).mp ⟨⟨Aᵀ, B, hAB, hBA⟩, rfl⟩
  rw [Matrix.det_transpose] at hdetT
  exact (Matrix.isUnit_iff_isUnit_det A).mpr hdetT

/-- **Proposition 1(a)** equality of minimum field sizes: `q* = q*_MDS` whenever `(g - 1)(r - a) ≥ h`. -/
theorem prop1a_qStar_eq_qStarMDS {g r h a : ℕ}
    (hg : 2 ≤ g) (har : a < r) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (hcond : h ≤ (g - 1) * (r - a)) :
    qStar g r h a = qStarMDS g r h a := by
  unfold qStar qStarMDS
  congr 1
  ext q
  constructor
  · rintro ⟨F, hF, hFin, hcard, L, G, hMR⟩
    exact ⟨F, hF, hFin, hcard, L, G, hMR, prop1a_local_mds_forcing hg har ha hh hcond hMR⟩
  · exact existsMRLRC_of_existsMRLRC_MDS

/-- Vertical stacking of `L_i ∈ F^{a × r}` and `G_i ∈ F^{h × r}` into `F^{(a + h) × r}`. -/
def stackLocalGlobal {F : Type*} {a h r : ℕ}
    (Li : Matrix (Fin a) (Fin r) F) (Gi : Matrix (Fin h) (Fin r) F) :
    Matrix (Fin (a + h)) (Fin r) F :=
  Matrix.of fun row col =>
    if hrow : row.1 < a then Li ⟨row.1, hrow⟩ col
    else Gi ⟨row.1 - a, by omega⟩ col

/-- **Proposition 1(b)** (Joint MDS forcing for `r ≥ a + h`, all `h ≥ 1`):
Both `L_i` and `[L_i; G_i]` are MDS parity-check matrices for every `i`. -/
theorem prop1b_joint_mds {F : Type*} [Field F] {g r h a : ℕ}
    (hg : 2 ≤ g) (ha : 1 ≤ a) (hh : 1 ≤ h) (hr : a + h ≤ r)
    {L : Fin g → Matrix (Fin a) (Fin r) F}
    {G : Fin g → Matrix (Fin h) (Fin r) F}
    (hMR : IsMRLRC L G) :
    (∀ i : Fin g, IsMDSMatrix (L i)) ∧
    (∀ i : Fin g, IsMDSMatrix (stackLocalGlobal (L i) (G i))) := by
  have har : a < r := by omega
  have hcond : h ≤ (g - 1) * (r - a) := by
    have h1 : 1 ≤ g - 1 := by omega
    have h2 : h ≤ r - a := by omega
    calc h ≤ 1 * h := by omega
      _ ≤ (g - 1) * (r - a) := Nat.mul_le_mul h1 h2
  refine ⟨prop1a_local_mds_forcing hg har ha hh hcond hMR, fun i Q hQ => ?_⟩
  -- Pick arbitrary `a`-subsets `S_j` for `j ≠ i`, and `Q` for `i`
  rcases exists_finset_card (r := r) (k := a) (by omega) with ⟨S₀, hS₀⟩
  let T : Fin g → Finset (Fin r) := fun j => if j = i then Q else S₀
  let E := ofSlices T
  have hEadm : IsAdmissible g r h a E := by
    refine ⟨fun j => if j = i then h else 0, ?_, ?_, ?_⟩
    · intro j; dsimp; split_ifs <;> omega
    · simp
    · intro j
      rw [groupSlice_ofSlices]
      dsimp [T]
      split_ifs <;> simp [hQ, hS₀]
  have hns : ColsNonsingular (parityCheckMatrix L G) E := hMR E hEadm
  intro x hx_supp hx_mul
  -- Zero-pad `x` to `X : Fin g × Fin r → F` on group `i`
  let X : Fin g × Fin r → F := fun p => if p.1 = i then x p.2 else 0
  have hX_supp : ∀ p, p ∉ E → X p = 0 := by
    rintro ⟨j, c⟩ hp
    dsimp [X]
    split_ifs with hji
    · subst hji
      apply hx_supp c
      intro hcQ
      apply hp
      have : c ∈ groupSlice E j := by rw [groupSlice_ofSlices]; simp [T, hcQ]
      exact mem_groupSlice.mp this
    · rfl
  have hX_mul : (parityCheckMatrix L G).mulVec X = 0 := by
    rw [parityCheckMatrix_mulVec_eq_zero_iff]
    constructor
    · intro j
      by_cases hji : j = i
      · subst hji
        ext s
        have h0 := congrFun hx_mul ⟨s.1, by omega⟩
        simp only [Matrix.mulVec, dotProduct, stackLocalGlobal, Matrix.of_apply, s.2,
          ↓reduceDIte, Pi.zero_apply] at h0
        simpa [X, Matrix.mulVec, dotProduct] using h0
      · ext s
        simp [X, hji, Matrix.mulVec, dotProduct]
    · ext t
      have h0 := congrFun hx_mul ⟨a + t.1, by omega⟩
      have hnotlt : ¬ (a + t.1 < a) := by omega
      simp only [Matrix.mulVec, dotProduct, stackLocalGlobal, Matrix.of_apply, hnotlt,
        ↓reduceDIte, Nat.add_sub_cancel_left, Pi.zero_apply] at h0
      simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, X, Pi.zero_apply]
      rw [Finset.sum_eq_single i]
      · simpa using h0
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  have hX0 : X = 0 := hns X hX_supp hX_mul
  ext c
  have := congrFun hX0 (i, c)
  simpa [X] using this

/-- **Proposition 1(c)** parameter characterization:
Among `a = 1, h = 3, g ≥ 2, r ≥ 3`, `(g - 1)(r - 1) < 3 ↔ g = 2 ∧ r = 3`. -/
lemma prop1c_sole_exception {g r : ℕ} (hg : 2 ≤ g) (hr : 3 ≤ r) :
    (g - 1) * (r - 1) < 3 ↔ g = 2 ∧ r = 3 := by
  constructor
  · intro h
    have hg1 : 1 ≤ g - 1 := by omega
    have hr1 : 2 ≤ r - 1 := by omega
    have h1 : g - 1 ≤ 1 := by nlinarith
    have h2 : r - 1 ≤ 2 := by nlinarith
    omega
  · rintro ⟨rfl, rfl⟩
    omega

/-- Explicit binary `(6, 3, 3, 1)` MR-LRC witness over `ZMod 2` (Prop. 1(c)). -/
def witness6331_F2_L : Fin 2 → Matrix (Fin 1) (Fin 3) (ZMod 2)
  | 0 => ![![1, 1, 0]]
  | 1 => ![![0, 1, 1]]

def witness6331_F2_G : Fin 2 → Matrix (Fin 3) (Fin 3) (ZMod 2)
  | 0 => ![![0, 1, 1], ![0, 0, 1], ![0, 0, 0]]
  | 1 => ![![0, 0, 0], ![1, 0, 0], ![1, 1, 0]]

lemma existsMRLRC_6331_F2 : ExistsMRLRC 2 2 3 3 1 := by
  refine ⟨ZMod 2, inferInstance, inferInstance, ZMod.card 2, witness6331_F2_L, witness6331_F2_G, ?_⟩
  intro E hE x hx_supp hx_mul
  rw [parityCheckMatrix_mulVec_eq_zero_iff] at hx_mul
  rcases hx_mul with ⟨hL, hG⟩
  -- Extract the 5 linear equations in `ZMod 2`
  have e1 : x (0, 0) + x (0, 1) = 0 := by
    have := congrFun (hL 0) 0
    simpa [witness6331_F2_L, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have e2 : x (1, 1) + x (1, 2) = 0 := by
    have := congrFun (hL 1) 0
    simpa [witness6331_F2_L, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  have e3 : x (0, 1) + x (0, 2) = 0 := by
    have := congrFun hG 0
    simpa [witness6331_F2_G, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] using this
  have e4 : x (0, 2) + x (1, 0) = 0 := by
    have := congrFun hG 1
    simpa [witness6331_F2_G, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] using this
  have e5 : x (1, 0) + x (1, 1) = 0 := by
    have := congrFun hG 2
    simpa [witness6331_F2_G, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] using this
  -- In `ZMod 2`, `a + b = 0 → a = b`
  have eq_of_add : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
  have h01 : x (0, 0) = x (0, 1) := eq_of_add _ _ e1
  have h12 : x (0, 1) = x (0, 2) := eq_of_add _ _ e3
  have h23 : x (0, 2) = x (1, 0) := eq_of_add _ _ e4
  have h34 : x (1, 0) = x (1, 1) := eq_of_add _ _ e5
  have h45 : x (1, 1) = x (1, 2) := eq_of_add _ _ e2
  have hconst : ∀ p : Fin 2 × Fin 3, x p = x (0, 0) := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [h01, h12, h23, h34, h45]
  -- Since `|E| = 5 < 6 = |Fin 2 × Fin 3|`, there exists `p₀ ∉ E`
  have hcardE : E.card = 5 := card_of_isAdmissible hE
  have hlt : E.card < (Finset.univ : Finset (Fin 2 × Fin 3)).card := by simp [hcardE]
  have hne : (Finset.univ \ E).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.univ ⊆ E := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  rcases hne with ⟨p₀, hp₀⟩
  have hp₀_not : p₀ ∉ E := (Finset.mem_sdiff.mp hp₀).2
  have h0 : x (0, 0) = 0 := by rw [← hconst p₀]; exact hx_supp p₀ hp₀_not
  ext p
  rw [hconst p, h0]
  rfl

/-- Helper: in any field `F` of cardinality 2, every nonzero element equals `1` and `1 + 1 = 0`. -/
lemma eq_one_of_ne_zero_card_two {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2) {x : F} (hx : x ≠ 0) : x = 1 := by
  classical
  have huniv : ({0, 1} : Finset F) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_pair (zero_ne_one' F), Finset.card_univ, hcard]
  have hmem : x ∈ ({0, 1} : Finset F) := huniv.symm ▸ Finset.mem_univ x
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  exact hmem.resolve_left hx

lemma one_add_one_eq_zero_card_two {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2) : (1 : F) + 1 = 0 := by
  by_contra h
  have h1 : (1 : F) + 1 = 1 := eq_one_of_ne_zero_card_two hcard h
  have h0 : (1 : F) = 0 := by simpa using h1
  exact one_ne_zero h0

/-- Nonexistence of an MDS-local `(6, 3, 3, 1)` MR-LRC over `F_2` (Prop. 1(c)). -/
lemma not_existsMRLRC_MDS_6331_F2 : ¬ ExistsMRLRC_MDS 2 2 3 3 1 := by
  rintro ⟨F, hF, hFin, hcard, L, G, hMR, hMDS⟩
  have h2 : (1 : F) + 1 = 0 := one_add_one_eq_zero_card_two hcard
  -- Every entry of `L i` is nonzero, hence `1`
  have hL1 : ∀ (i : Fin 2) (s : Fin 1) (j : Fin 3), L i s j = 1 := by
    intro i s j
    rw [Subsingleton.elim s 0]
    apply eq_one_of_ne_zero_card_two hcard
    intro h0
    have hns := hMDS i {j} (Finset.card_singleton j)
    let x : Fin 3 → F := fun c => if c = j then 1 else 0
    have hx : x = 0 := hns x (fun c hc => if_neg (by simpa using hc)) (by
      ext s
      fin_cases s
      simp [x, Matrix.mulVec, dotProduct, h0])
    have := congrFun hx j
    simp [x] at this
  -- Define the 3 edge vectors in group `i`
  let v : Fin 2 → Fin 3 → (Fin 3 → F) := fun i j t => G i t j
  -- Helper: any 2-column subset of group `i` and 3-column subset of group `1 - i` is admissible
  have hadm_pair : ∀ (i : Fin 2) (u w : Fin 3) (huw : u ≠ w) (u' w' : Fin 3) (huw' : u' ≠ w'),
      v i u + v i w ≠ v (1 - i) u' + v (1 - i) w' := by
    intro i u w huw u' w' huw' heq
    -- Construct admissible `E` with `Finset.univ` on group `i` and `{u', w'}` on group `1 - i`
    let E := ofSlices (fun k : Fin 2 => if k = i then Finset.univ else {u', w'})
    have hne_i : (1 - i : Fin 2) ≠ i := by fin_cases i <;> decide
    have hEadm : IsAdmissible 2 3 3 1 E := by
      refine ⟨fun k => if k = i then 2 else 1, ?_, ?_, ?_⟩
      · intro k; dsimp; split_ifs <;> omega
      · fin_cases i <;> simp [Fin.sum_univ_two]
      · intro k
        rw [groupSlice_ofSlices]
        dsimp
        split_ifs
        · simp
        · rw [Finset.card_pair huw']
    let X : Fin 2 × Fin 3 → F := fun p =>
      if p.1 = i then (if p.2 = u ∨ p.2 = w then 1 else 0)
      else (if p.2 = u' ∨ p.2 = w' then 1 else 0)
    have hX_supp : ∀ p, p ∉ E → X p = 0 := by
      rintro ⟨k, c⟩ hnot
      dsimp [X]
      by_cases hki : k = i
      · subst hki
        exfalso; apply hnot
        have : c ∈ groupSlice E k := by rw [groupSlice_ofSlices]; simp
        exact mem_groupSlice.mp this
      · rw [if_neg hki]
        have hnot' : c ∉ ({u', w'} : Finset (Fin 3)) := by
          intro hc
          apply hnot
          have : c ∈ groupSlice E k := by rw [groupSlice_ofSlices, if_neg hki]; exact hc
          exact mem_groupSlice.mp this
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot'
        simp [hnot'.1, hnot'.2]
    have hX_mul : (parityCheckMatrix L G).mulVec X = 0 := by
      rw [parityCheckMatrix_mulVec_eq_zero_iff]
      constructor
      · intro k
        ext s; fin_cases s
        simp only [Matrix.mulVec, dotProduct, hL1, one_mul, Pi.zero_apply]
        by_cases hki : k = i
        · subst hki
          simp only [X, ↓reduceIte]
          have hsum : ∑ c : Fin 3, (if c = u ∨ c = w then (1 : F) else 0) =
              ∑ c ∈ ({u, w} : Finset (Fin 3)), (1 : F) := by
            rw [← Finset.sum_filter]
            congr 1; ext c; simp
          rw [hsum, Finset.sum_pair huw, h2]
        · simp only [X, hki, ↓reduceIte]
          have hsum : ∑ c : Fin 3, (if c = u' ∨ c = w' then (1 : F) else 0) =
              ∑ c ∈ ({u', w'} : Finset (Fin 3)), (1 : F) := by
            rw [← Finset.sum_filter]
            congr 1; ext c; simp
          rw [hsum, Finset.sum_pair huw', h2]
      · ext t
        simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
        have hpair_sum : ∀ (k : Fin 2) (a b : Fin 3) (hab : a ≠ b),
            ∑ c : Fin 3, G k t c * (if c = a ∨ c = b then (1 : F) else 0) = v k a t + v k b t := by
          intro k a b hab
          fin_cases a <;> fin_cases b <;> simp_all [Fin.sum_univ_three, v] <;> ring
        have hsum2 : ∀ f : Fin 2 → F, ∑ k : Fin 2, f k = f i + f (1 - i) := by
          intro f; fin_cases i <;> simp [Fin.sum_univ_two, add_comm]
        rw [hsum2]
        simp only [X, ↓reduceIte, hne_i]
        rw [hpair_sum i u w huw, hpair_sum (1 - i) u' w' huw']
        have ht := congrFun heq t
        simp only [Pi.add_apply] at ht
        rw [ht]
        have : ∀ y : F, y + y = 0 := fun y => by
          calc y + y = (1 + 1) * y := by ring
            _ = 0 * y := by rw [h2]
            _ = 0 := zero_mul y
        exact this _
    have hX0 : X = 0 := hMR E hEadm X hX_supp hX_mul
    have := congrFun hX0 (i, u)
    simp [X] at this
  -- Also within each group, `v i 0 + v i 1` and `v i 0 + v i 2` are linearly independent
  -- (so the 3 pairwise sums in group `i` are 3 distinct nonzero vectors spanning a 2D subspace `P_i`).
  have hne0 : ∀ (i : Fin 2) (u w : Fin 3) (huw : u ≠ w), v i u + v i w ≠ 0 := by
    intro i u w huw h0
    let E := ofSlices (fun k : Fin 2 => if k = i then {u, w} else Finset.univ)
    have hEadm : IsAdmissible 2 3 3 1 E := by
      refine ⟨fun k => if k = i then 1 else 2, ?_, ?_, ?_⟩
      · intro k; dsimp; split_ifs <;> omega
      · fin_cases i <;> simp [Fin.sum_univ_two]
      · intro k
        rw [groupSlice_ofSlices]
        dsimp
        split_ifs
        · rw [Finset.card_pair huw]
        · simp
    let X : Fin 2 × Fin 3 → F := fun p =>
      if p.1 = i then (if p.2 = u ∨ p.2 = w then 1 else 0) else 0
    have hX_supp : ∀ p, p ∉ E → X p = 0 := by
      rintro ⟨k, c⟩ hnot
      dsimp [X]
      split_ifs with hki hcuw
      · subst hki; exfalso; apply hnot
        have : c ∈ groupSlice E k := by rw [groupSlice_ofSlices]; simp [hcuw]
        exact mem_groupSlice.mp this
      · rfl
      · rfl
    have hX_mul : (parityCheckMatrix L G).mulVec X = 0 := by
      rw [parityCheckMatrix_mulVec_eq_zero_iff]
      constructor
      · intro k; ext s; fin_cases s
        simp only [Matrix.mulVec, dotProduct, hL1, one_mul, Pi.zero_apply]
        by_cases hki : k = i
        · subst hki; simp only [X, ↓reduceIte]
          have : ∑ c : Fin 3, (if c = u ∨ c = w then (1 : F) else 0) =
              ∑ c ∈ ({u, w} : Finset (Fin 3)), (1 : F) := by
            rw [← Finset.sum_filter]; congr 1; ext c; simp
          rw [this, Finset.sum_pair huw, h2]
        · simp [X, hki]
      · ext t
        simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
        rw [Finset.sum_eq_single i]
        · simp only [X, ↓reduceIte]
          have hpair : ∑ c : Fin 3, G i t c * (if c = u ∨ c = w then (1 : F) else 0) =
              v i u t + v i w t := by
            fin_cases u <;> fin_cases w <;> simp_all [Fin.sum_univ_three, v] <;> ring
          rw [hpair]
          exact congrFun h0 t
        · intro k _ hki; simp [X, hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    have hX0 := hMR E hEadm X hX_supp hX_mul
    have := congrFun hX0 (i, u)
    simp [X] at this
  -- Now consider the 2-dimensional subspaces `P_0 = span {v 0 0 + v 0 1, v 0 0 + v 0 2}`
  -- and `P_1 = span {v 1 0 + v 1 1, v 1 0 + v 1 2}` in `Fin 3 → F`!
  -- Actually even simpler: the 6 nonzero vectors
  -- `S₀ = {v 0 0 + v 0 1, v 0 0 + v 0 2, v 0 1 + v 0 2}` and
  -- `S₁ = {v 1 0 + v 1 1, v 1 0 + v 1 2, v 1 1 + v 1 2}`:
  -- Each `P_i = {0} ∪ S_i` is a subspace of cardinality 4 (hence `finrank = 2`).
  let P : Fin 2 → Submodule F (Fin 3 → F) := fun i =>
    Submodule.span F {v i 0 + v i 1, v i 0 + v i 2}
  have hcard_P : ∀ i : Fin 2, Module.finrank F (P i) = 2 := by
    intro i
    have hli : LinearIndependent F ![v i 0 + v i 1, v i 0 + v i 2] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : c 0 • (v i 0 + v i 1) + c 1 • (v i 0 + v i 2) = 0 := by
        simpa [Fin.sum_univ_two] using hc
      by_cases hc0 : c 0 = 0
      · by_cases hc1 : c 1 = 0
        · intro k; fin_cases k <;> assumption
        · have h1 := eq_one_of_ne_zero_card_two hcard hc1
          rw [hc0, h1, zero_smul, one_smul, zero_add] at h0
          exact absurd h0 (hne0 i 0 2 (by decide))
      · have h0' := eq_one_of_ne_zero_card_two hcard hc0
        by_cases hc1 : c 1 = 0
        · rw [h0', hc1, one_smul, zero_smul, add_zero] at h0
          exact absurd h0 (hne0 i 0 1 (by decide))
        · have h1' := eq_one_of_ne_zero_card_two hcard hc1
          rw [h0', h1', one_smul, one_smul] at h0
          have hsum : (v i 0 + v i 1) + (v i 0 + v i 2) = v i 1 + v i 2 := by
            ext t
            simp only [Pi.add_apply]
            have : v i 0 t + v i 0 t = 0 := by
              calc v i 0 t + v i 0 t = (1 + 1) * v i 0 t := by ring
                _ = 0 := by rw [h2, zero_mul]
            calc v i 0 t + v i 1 t + (v i 0 t + v i 2 t)
                = (v i 0 t + v i 0 t) + (v i 1 t + v i 2 t) := by ring
              _ = v i 1 t + v i 2 t := by rw [this, zero_add]
          rw [hsum] at h0
          exact absurd h0 (hne0 i 1 2 (by decide))
    have hspan : P i = Submodule.span F (Set.range ![v i 0 + v i 1, v i 0 + v i 2]) := by
      dsimp [P]; congr 1; ext x; simp; tauto
    rw [hspan, finrank_span_eq_card hli]
    simp
  -- By `Submodule.finrank_sup_add_finrank_inf_eq`, `finrank (P 0 ⊓ P 1) ≥ 1`
  have hinf : 1 ≤ Module.finrank F (P 0 ⊓ P 1 : Submodule F (Fin 3 → F)) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (P 0) (P 1)
    have h2' : Module.finrank F (P 0 ⊔ P 1 : Submodule F (Fin 3 → F)) ≤ 3 := by
      have := Submodule.finrank_le (P 0 ⊔ P 1)
      simpa using this
    rw [hcard_P 0, hcard_P 1] at h1
    omega
  have hne_bot : (P 0 ⊓ P 1 : Submodule F (Fin 3 → F)) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf
    omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨w, hw_mem, hw_ne⟩
  have hmem_pair : ∀ i : Fin 2, w ∈ P i → ∃ u w' : Fin 3, u ≠ w' ∧ w = v i u + v i w' := by
    intro i hw
    rw [Submodule.mem_span_pair] at hw
    rcases hw with ⟨a, b, hab⟩
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · rw [ha, hb, zero_smul, zero_smul, add_zero] at hab
        exact absurd hab.symm hw_ne
      · have hb1 := eq_one_of_ne_zero_card_two hcard hb
        rw [ha, hb1, zero_smul, one_smul, zero_add] at hab
        exact ⟨0, 2, by decide, hab.symm⟩
    · have ha1 := eq_one_of_ne_zero_card_two hcard ha
      by_cases hb : b = 0
      · rw [ha1, hb, one_smul, zero_smul, add_zero] at hab
        exact ⟨0, 1, by decide, hab.symm⟩
      · have hb1 := eq_one_of_ne_zero_card_two hcard hb
        rw [ha1, hb1, one_smul, one_smul] at hab
        refine ⟨1, 2, by decide, ?_⟩
        rw [← hab]
        ext t
        simp only [Pi.add_apply]
        have : v i 0 t + v i 0 t = 0 := by
          calc v i 0 t + v i 0 t = (1 + 1) * v i 0 t := by ring
            _ = 0 := by rw [h2, zero_mul]
        calc v i 0 t + v i 1 t + (v i 0 t + v i 2 t)
            = (v i 0 t + v i 0 t) + (v i 1 t + v i 2 t) := by ring
          _ = v i 1 t + v i 2 t := by rw [this, zero_add]
  rcases hmem_pair 0 hw_mem.1 with ⟨u, u', huu', hw0⟩
  rcases hmem_pair 1 hw_mem.2 with ⟨s, s', hss', hw1⟩
  exact hadm_pair 0 u u' huu' s s' hss' (hw0.symm.trans hw1)

/-- Explicit `ZMod 3` MDS-local `(6, 3, 3, 1)` MR-LRC witness (Prop. 1(c)). -/
def witness6331_F3_L : Fin 2 → Matrix (Fin 1) (Fin 3) (ZMod 3)
  | _ => ![![1, 1, 1]]

def witness6331_F3_G : Fin 2 → Matrix (Fin 3) (Fin 3) (ZMod 3)
  | 0 => ![![0, 2, 1], ![0, 0, 0], ![0, 0, 1]]
  | 1 => ![![0, 0, 0], ![0, 2, 1], ![0, 0, 1]]

lemma existsMRLRC_MDS_6331_F3 : ExistsMRLRC_MDS 3 2 3 3 1 := by
  refine ⟨ZMod 3, inferInstance, inferInstance, ZMod.card 3, witness6331_F3_L, witness6331_F3_G, ?_, ?_⟩
  · intro E hE x hx_supp hx_mul
    rw [parityCheckMatrix_mulVec_eq_zero_iff] at hx_mul
    rcases hx_mul with ⟨hL, hG⟩
    have eL0 : x (0, 0) + x (0, 1) + x (0, 2) = 0 := by
      have := congrFun (hL 0) 0
      simpa [witness6331_F3_L, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using this
    have eL1 : x (1, 0) + x (1, 1) + x (1, 2) = 0 := by
      have := congrFun (hL 1) 0
      simpa [witness6331_F3_L, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using this
    have eG0 : 2 * x (0, 1) + x (0, 2) = 0 := by
      have := congrFun hG 0
      simpa [witness6331_F3_G, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] using this
    have eG1 : 2 * x (1, 1) + x (1, 2) = 0 := by
      have := congrFun hG 1
      simpa [witness6331_F3_G, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] using this
    have eG2 : x (0, 2) + x (1, 2) = 0 := by
      have := congrFun hG 2
      simpa [witness6331_F3_G, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] using this
    -- Since `|E| = 5 < 6`, there is some `p₀ ∉ E` with `x p₀ = 0`
    have hcardE : E.card = 5 := card_of_isAdmissible hE
    have hlt : E.card < (Finset.univ : Finset (Fin 2 × Fin 3)).card := by simp [hcardE]
    have hne : (Finset.univ \ E).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      omega
    rcases hne with ⟨⟨i₀, j₀⟩, hp₀⟩
    have hzero : x (i₀, j₀) = 0 := hx_supp (i₀, j₀) (Finset.mem_sdiff.mp hp₀).2
    -- Solve the 5-equation system in `ZMod 3` given any one coordinate is 0
    have hsolve : ∀ (a0 a1 a2 b0 b1 b2 : ZMod 3),
        a0 + a1 + a2 = 0 → b0 + b1 + b2 = 0 →
        2 * a1 + a2 = 0 → 2 * b1 + b2 = 0 → a2 + b2 = 0 →
        (a0 = 0 ∨ a1 = 0 ∨ a2 = 0 ∨ b0 = 0 ∨ b1 = 0 ∨ b2 = 0) →
        a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ b0 = 0 ∧ b1 = 0 ∧ b2 = 0 := by
      intro a0 a1 a2 b0 b1 b2 h1 h2 h3 h4 h5 hdisj
      have ha12 : a2 = a1 := by
        have : (3 : ZMod 3) * a1 = 0 := by
          have : (3 : ZMod 3) = 0 := by decide
          rw [this, zero_mul]
        linear_combination h3 - this
      have ha01 : a0 = a1 := by
        have : (3 : ZMod 3) * a1 = 0 := by
          have : (3 : ZMod 3) = 0 := by decide
          rw [this, zero_mul]
        linear_combination h1 - ha12 - this
      have hb12 : b2 = b1 := by
        have : (3 : ZMod 3) * b1 = 0 := by
          have : (3 : ZMod 3) = 0 := by decide
          rw [this, zero_mul]
        linear_combination h4 - this
      have hb01 : b0 = b1 := by
        have : (3 : ZMod 3) * b1 = 0 := by
          have : (3 : ZMod 3) = 0 := by decide
          rw [this, zero_mul]
        linear_combination h2 - hb12 - this
      have hab : b1 = -a1 := by
        linear_combination h5 - ha12 - hb12
      have ha1_0 : a1 = 0 := by
        rcases hdisj with h | h | h | h | h | h
        · rw [← ha01]; exact h
        · exact h
        · rw [← ha12]; exact h
        · rw [hb01, hab, neg_eq_zero] at h; exact h
        · rw [hab, neg_eq_zero] at h; exact h
        · rw [hb12, hab, neg_eq_zero] at h; exact h
      subst ha1_0
      simp_all
    have hdisj : x (0, 0) = 0 ∨ x (0, 1) = 0 ∨ x (0, 2) = 0 ∨
        x (1, 0) = 0 ∨ x (1, 1) = 0 ∨ x (1, 2) = 0 := by
      fin_cases i₀ <;> fin_cases j₀
      · exact Or.inl hzero
      · exact Or.inr (Or.inl hzero)
      · exact Or.inr (Or.inr (Or.inl hzero))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hzero)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hzero))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hzero))))
    rcases hsolve _ _ _ _ _ _ eL0 eL1 eG0 eG1 eG2 hdisj with ⟨h0, h1, h2, h3, h4, h5⟩
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  · intro i S hS x hx_supp hx_mul
    rcases Finset.card_eq_one.mp hS with ⟨j, rfl⟩
    have h0 := congrFun hx_mul 0
    simp only [Matrix.mulVec, dotProduct, witness6331_F3_L, Matrix.cons_val_zero,
      Pi.zero_apply] at h0
    have hxj : x j = 0 := by
      rw [Finset.sum_eq_single j] at h0
      · fin_cases j <;> simpa using h0
      · intro c _ hcj
        have := hx_supp c (by simpa using hcj)
        simp [this]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    ext c
    by_cases hcj : c = j
    · subst hcj; exact hxj
    · exact hx_supp c (by simpa using hcj)

/-- **Proposition 1(c)** exact separation: `q*(6, 3, 3, 1) = 2 < 3 = q*_MDS(6, 3, 3, 1)`. -/
theorem prop1c_separation_6331 :
    qStar 2 3 3 1 = 2 ∧ qStarMDS 2 3 3 1 = 3 := by
  constructor
  · apply le_antisymm
    · exact qStar_le_of_exists existsMRLRC_6331_F2
    · exact le_qStar_of_forall ⟨2, existsMRLRC_6331_F2⟩ (fun _ h => two_le_of_existsMRLRC h)
  · apply le_antisymm
    · exact qStarMDS_le_of_exists existsMRLRC_MDS_6331_F3
    · apply le_qStarMDS_of_forall ⟨3, existsMRLRC_MDS_6331_F3⟩
      intro q hq
      have hge2 : 2 ≤ q := two_le_of_existsMRLRC (existsMRLRC_of_existsMRLRC_MDS hq)
      by_contra hlt
      have hq2 : q = 2 := by omega
      subst hq2
      exact not_existsMRLRC_MDS_6331_F2 hq

end InfoTheory.PaperProofs.MrLrcFieldSizeBounds
