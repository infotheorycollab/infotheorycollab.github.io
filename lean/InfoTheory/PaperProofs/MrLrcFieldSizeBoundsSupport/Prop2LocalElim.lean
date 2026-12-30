import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.Prop1MdsEquiv
import InfoTheory.PaperProofs.MrLrcFieldSizeBoundsSupport.ProjAvoidance
import Mathlib.Data.Nat.Choose.Basic

/-!
# Proposition 2: Local-Elimination Geometry and Complete-Quadrilateral Duality

Formalizes Proposition 2(a)–(b) of `paper/mr-lrc-field-size-bounds/main.tex`:
- (a) For `a = 1, h = 3, g ≥ 2, r ≥ 3, (g, r) ≠ (2, 3)`, every `(gr, r, 3, 1)` MR-LRC
      scales to all-ones local rows `L_i = (1, ..., 1)`, and `H` is an MR-LRC iff the
      columns `P_i = {v_{i,1}, ..., v_{i,r}} ⊂ F^3` of `G_i` satisfy:
      (i)   no 4 points coplanar and no 3 collinear (so `|D_i| = C(r, 2)`);
      (ii)  every face line `ℓ_{i,T}` avoids `D_j` for `j ≠ i`;
      (iii) no line meets three distinct `D_i, D_j, D_k`.
- (b) Characteristic-free complete-quadrilateral duality for `r = 4`:
      a `(4g, 4, 3, 1)` MR-LRC over `F` exists iff `PG(2, F)` contains `g` complete
      quadrilaterals with no cross-group line-vertex incidence and no three-group collinearity.
-/

namespace InfoTheory.PaperProofs.MrLrcFieldSizeBounds

open scoped BigOperators Matrix Classical

section LocalElim

variable {F : Type*} [Field F]

/-- All-ones `1 × r` local parity-check block `L_i = (1, ..., 1)`. -/
def allOnesLocal (g r : ℕ) : Fin g → Matrix (Fin 1) (Fin r) F :=
  fun _ => Matrix.of fun _ _ => 1

/-- Scaling each column `(i, j)` of `(L, G)` by `(L i 0 j)⁻¹` produces an equivalent MR-LRC
with all-ones local rows whenever `(g - 1)(r - 1) ≥ 3`. -/
lemma prop2a_column_scaling {g r : ℕ} (hg : 2 ≤ g) (hr : 3 ≤ r)
    (hne : ¬ (g = 2 ∧ r = 3))
    {L : Fin g → Matrix (Fin 1) (Fin r) F}
    {G : Fin g → Matrix (Fin 3) (Fin r) F}
    (hMR : IsMRLRC L G) :
    (∀ i j, L i 0 j ≠ 0) ∧
    IsMRLRC (allOnesLocal (F := F) g r)
      (fun i => Matrix.of fun t j => G i t j * (L i 0 j)⁻¹) := by
  have hcond : 3 ≤ (g - 1) * (r - 1) := by
    by_contra hlt
    push Not at hlt
    exact hne ((prop1c_sole_exception hg hr).mp hlt)
  have hMDS := prop1a_local_mds_forcing hg (by omega) le_rfl (by omega) hcond hMR
  have hLnz : ∀ (i : Fin g) (j : Fin r), L i 0 j ≠ 0 := by
    intro i j h0
    have hns := hMDS i {j} (Finset.card_singleton j)
    let x : Fin r → F := fun c => if c = j then 1 else 0
    have hx0 : x = 0 := hns x (fun c hc => if_neg (by simpa using hc)) (by
      ext s; fin_cases s
      simp only [Matrix.mulVec, dotProduct, x, Pi.zero_apply]
      rw [Finset.sum_eq_single j]
      · simp [h0]
      · intro c _ hcj; simp [hcj]
      · intro hj; exact absurd (Finset.mem_univ j) hj)
    have := congrFun hx0 j; simp [x] at this
  let G' : Fin g → Matrix (Fin 3) (Fin r) F := fun i =>
    Matrix.of fun t j => G i t j * (L i 0 j)⁻¹
  refine ⟨hLnz, ?_⟩
  intro E hE x hx_supp hx_mul
  rw [parityCheckMatrix_mulVec_eq_zero_iff] at hx_mul
  rcases hx_mul with ⟨hL', hG'⟩
  -- Define `y (i, j) = (L i 0 j)⁻¹ * x (i, j)`
  let y : Fin g × Fin r → F := fun p => (L p.1 0 p.2)⁻¹ * x p
  have hy_supp : ∀ p, p ∉ E → y p = 0 := fun p hp => by simp [y, hx_supp p hp]
  have hy_mul : (parityCheckMatrix L G).mulVec y = 0 := by
    rw [parityCheckMatrix_mulVec_eq_zero_iff]
    constructor
    · intro i; ext s; fin_cases s
      have h0 := congrFun (hL' i) 0
      simp only [Matrix.mulVec, dotProduct, allOnesLocal, Matrix.of_apply, one_mul, Pi.zero_apply] at h0
      simp only [Matrix.mulVec, dotProduct, y, Pi.zero_apply]
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      change L i 0 j * ((L i 0 j)⁻¹ * x (i, j)) = x (i, j)
      rw [← mul_assoc, mul_inv_cancel₀ (hLnz i j), one_mul]
    · ext t
      have h0 := congrFun hG' t
      simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, G', Matrix.of_apply, Pi.zero_apply] at h0 ⊢
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
  have hy0 := hMR E hE y hy_supp hy_mul
  ext ⟨i, j⟩
  have h0 := congrFun hy0 (i, j)
  simp only [y, Pi.zero_apply, mul_eq_zero, inv_eq_zero] at h0
  exact h0.resolve_left (hLnz i j)

lemma prop2a_scale_all_ones {g r : ℕ} (hg : 2 ≤ g) (hr : 3 ≤ r)
    (hne : ¬ (g = 2 ∧ r = 3))
    {L : Fin g → Matrix (Fin 1) (Fin r) F}
    {G : Fin g → Matrix (Fin 3) (Fin r) F}
    (hMR : IsMRLRC L G) :
    ∃ G' : Fin g → Matrix (Fin 3) (Fin r) F, IsMRLRC (allOnesLocal (F := F) g r) G' := by
  exact ⟨_, (prop2a_column_scaling hg hr hne hMR).2⟩

/-- Geometric edge-direction condition for columns `v : Fin g → Fin r → (Fin 3 → F)` of `G_i`
when `L_i = (1, ..., 1)` (Proposition 2(a)(i)–(iii)). -/
structure LocalElimGeom {g r : ℕ} (v : Fin g → Fin r → (Fin 3 → F)) : Prop where
  no_3_collinear : ∀ (i : Fin g) (u w z : Fin r), u ≠ w → u ≠ z → w ≠ z →
    LinearIndependent F ![v i w - v i u, v i z - v i u]
  no_4_coplanar : ∀ (i : Fin g) (u w z t : Fin r),
    u ≠ w → u ≠ z → u ≠ t → w ≠ z → w ≠ t → z ≠ t →
    LinearIndependent F ![v i w - v i u, v i z - v i u, v i t - v i u]
  face_avoids_other : ∀ (i j : Fin g), i ≠ j →
    ∀ (u w z : Fin r), u ≠ w → u ≠ z → w ≠ z →
    ∀ (u' w' : Fin r), u' ≠ w' →
    LinearIndependent F ![v i w - v i u, v i z - v i u, v j w' - v j u']
  no_3_group_collinear : ∀ (i j k : Fin g), i ≠ j → i ≠ k → j ≠ k →
    ∀ (u1 w1 u2 w2 u3 w3 : Fin r), u1 ≠ w1 → u2 ≠ w2 → u3 ≠ w3 →
    LinearIndependent F ![v i w1 - v i u1, v j w2 - v j u2, v k w3 - v k u3]

/-- Edge direction of `{u, w}` in group `i` as a point in `PG(2, F)`. -/
def edgeDir {g r : ℕ} (v : Fin g → Fin r → (Fin 3 → F)) (i : Fin g) (u w : Fin r) :
    Submodule F (Fin 3 → F) :=
  Submodule.span F {v i w - v i u}

/-- Face line of `{u, w, z}` in group `i` as a hyperplane (line) in `PG(2, F)`. -/
def faceLine {g r : ℕ} (v : Fin g → Fin r → (Fin 3 → F)) (i : Fin g) (u w z : Fin r) :
    Submodule F (Fin 3 → F) :=
  Submodule.span F {v i w - v i u, v i z - v i u}

lemma edgeDir_ne_zero {g r : ℕ} (hr : 3 ≤ r) {v : Fin g → Fin r → (Fin 3 → F)}
    (hgeom : LocalElimGeom v) (i : Fin g) {u w : Fin r} (huw : u ≠ w) :
    v i w - v i u ≠ 0 := by
  -- Pick a third index `z ∉ {u, w}`
  have hlt : ({u, w} : Finset (Fin r)).card < (Finset.univ : Finset (Fin r)).card := by
    rw [Finset.card_pair huw, Finset.card_univ, Fintype.card_fin]; omega
  have hne : (Finset.univ \ {u, w}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
  rcases hne with ⟨z, hz⟩
  have hzu : u ≠ z := fun h => (Finset.mem_sdiff.mp hz).2 (by simp [h])
  have hzw : w ≠ z := fun h => (Finset.mem_sdiff.mp hz).2 (by simp [h])
  have hli := hgeom.no_3_collinear i u w z huw hzu hzw
  exact hli.ne_zero 0

/-- Edge directions from different groups are disjoint, by face avoidance. -/
lemma prop2a_edge_dirs_disjoint {g r : ℕ} (hr : 3 ≤ r) {v : Fin g → Fin r → (Fin 3 → F)}
    (hgeom : LocalElimGeom v) : ∀ (i j : Fin g), i ≠ j →
    ∀ (u1 w1 u2 w2 : Fin r) (_ : u1 ≠ w1) (_ : u2 ≠ w2),
    edgeDir v i u1 w1 ≠ edgeDir v j u2 w2 := by
  intro i j hij u1 w1 u2 w2 huw1 huw2 heq
  -- Pick a third index `z1 ∉ {u1, w1}` in `Fin r`
  have hlt : ({u1, w1} : Finset (Fin r)).card < (Finset.univ : Finset (Fin r)).card := by
    rw [Finset.card_pair huw1, Finset.card_univ, Fintype.card_fin]; omega
  have hne : (Finset.univ \ {u1, w1}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
  rcases hne with ⟨z1, hz1⟩
  have hu1z : u1 ≠ z1 := fun h => (Finset.mem_sdiff.mp hz1).2 (by simp [h])
  have hw1z : w1 ≠ z1 := fun h => (Finset.mem_sdiff.mp hz1).2 (by simp [h])
  have hmem : v j w2 - v j u2 ∈ Submodule.span F {v i w1 - v i u1} := by
    change v j w2 - v j u2 ∈ edgeDir v i u1 w1
    rw [heq]; exact Submodule.subset_span (Set.mem_singleton _)
  rcases Submodule.mem_span_singleton.mp hmem with ⟨α, hα⟩
  have hli := hgeom.face_avoids_other i j hij u1 w1 z1 huw1 hu1z hw1z u2 w2 huw2
  have h0 := (Fintype.linearIndependent_iff.mp hli) ![α, 0, -1] (by
    simp [Fin.sum_univ_three, hα]) 2
  simp at h0

/-- Under `LocalElimGeom`, all `C(r, 2)` projective edge directions in group `i` are distinct. -/
lemma prop2a_edge_dirs_card {g r : ℕ} (hr : 3 ≤ r) {v : Fin g → Fin r → (Fin 3 → F)}
    (hgeom : LocalElimGeom v) (i : Fin g) :
    let D : Finset (Submodule F (Fin 3 → F)) :=
      (Finset.univ.powersetCard 2).image fun S =>
        if h : ∃ u w, u ≠ w ∧ S = {u, w} then edgeDir v i h.choose h.choose_spec.choose else ⊥
    D.card = Nat.choose r 2 := by
  intro D
  have hcard_p : (Finset.univ.powersetCard 2 : Finset (Finset (Fin r))).card = Nat.choose r 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard_p]
  apply Finset.card_image_of_injOn
  intro S₁ hS₁ S₂ hS₂ heq
  rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS₁).2 with ⟨u1, w1, h1ne, rfl⟩
  rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS₂).2 with ⟨u2, w2, h2ne, rfl⟩
  have hex1 : ∃ u w, u ≠ w ∧ ({u1, w1} : Finset (Fin r)) = {u, w} := ⟨u1, w1, h1ne, rfl⟩
  have hex2 : ∃ u w, u ≠ w ∧ ({u2, w2} : Finset (Fin r)) = {u, w} := ⟨u2, w2, h2ne, rfl⟩
  simp only [hex1, hex2, ↓reduceDIte] at heq
  -- Note `edgeDir v i u w = edgeDir v i w u`, so `edgeDir` only depends on `{u, w}`
  have hdir_symm : ∀ a b : Fin r, edgeDir v i a b = edgeDir v i b a := by
    intro a b
    dsimp [edgeDir]
    apply le_antisymm <;> rw [Submodule.span_singleton_le_iff_mem]
    · have : v i b - v i a = (-1 : F) • (v i a - v i b) := by module
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · have : v i a - v i b = (-1 : F) • (v i b - v i a) := by module
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hpair_eq : ∀ {a b c d : Fin r}, a ≠ b → ({a, b} : Finset (Fin r)) = {c, d} →
      edgeDir v i a b = edgeDir v i c d := by
    intro a b c d hab hset
    have ha : a ∈ ({c, d} : Finset (Fin r)) := hset ▸ Finset.mem_insert_self a {b}
    have hb : b ∈ ({c, d} : Finset (Fin r)) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rfl
    · exact hdir_symm a b
    · exact absurd rfl hab
  have heq' : edgeDir v i u1 w1 = edgeDir v i u2 w2 := by
    rw [hpair_eq h1ne hex1.choose_spec.choose_spec.2, heq, ← hpair_eq h2ne hex2.choose_spec.choose_spec.2]
  -- Now show `{u1, w1} = {u2, w2}`!
  by_contra hne_set
  have hmem : v i w2 - v i u2 ∈ Submodule.span F {v i w1 - v i u1} := by
    rw [← show edgeDir v i u1 w1 = Submodule.span F {v i w1 - v i u1} from rfl, heq']
    exact Submodule.subset_span (Set.mem_singleton _)
  rcases Submodule.mem_span_singleton.mp hmem with ⟨α, hα⟩
  -- Case split on whether `{u1, w1}` and `{u2, w2}` share an element or are disjoint
  by_cases hu1 : u1 = u2
  · subst hu1
    have hww : w1 ≠ w2 := fun h => hne_set (by rw [h])
    have hli := hgeom.no_3_collinear i u1 w1 w2 h1ne h2ne hww
    have h0 := (Fintype.linearIndependent_iff.mp hli) ![α, -1] (by
      simp [Fin.sum_univ_two, hα])
    have := h0 1; simp at this
  · by_cases hu2 : u1 = w2
    · subst hu2
      have hwu : w1 ≠ u2 := fun h => hne_set (by rw [h, Finset.pair_comm])
      have hli := hgeom.no_3_collinear i u1 w1 u2 h1ne (Ne.symm h2ne) hwu
      have h0 := (Fintype.linearIndependent_iff.mp hli) ![α, 1] (by
        simp [Fin.sum_univ_two, hα])
      have := h0 1; simp at this
    · by_cases hw1 : w1 = u2
      · subst hw1
        have huw : u1 ≠ w2 := hu2
        have hli := hgeom.no_3_collinear i w1 u1 w2 (Ne.symm h1ne) h2ne huw
        have h0 := (Fintype.linearIndependent_iff.mp hli) ![α, 1] (by
          have : α • (v i u1 - v i w1) + (1 : F) • (v i w2 - v i w1) = 0 := by
            have hneg : v i u1 - v i w1 = -(v i w1 - v i u1) := by abel
            rw [hneg, smul_neg, hα]; module
          simpa [Fin.sum_univ_two] using this)
        have := h0 1; simp at this
      · by_cases hw2 : w1 = w2
        · subst hw2
          have hli := hgeom.no_3_collinear i w1 u1 u2 (Ne.symm h1ne) (Ne.symm h2ne) hu1
          have h0 := (Fintype.linearIndependent_iff.mp hli) ![α, -1] (by
            have : α • (v i u1 - v i w1) + (-1 : F) • (v i u2 - v i w1) = 0 := by
              have hneg1 : v i u1 - v i w1 = -(v i w1 - v i u1) := by abel
              have hneg2 : v i u2 - v i w1 = -(v i w1 - v i u2) := by abel
              rw [hneg1, hneg2, smul_neg, hα]; module
            simpa [Fin.sum_univ_two] using this)
          have := h0 1; simp at this
        · -- Disjoint edges `{u1, w1}` and `{u2, w2}`: contradicts `no_4_coplanar`!
          have hli := hgeom.no_4_coplanar i u1 w1 u2 w2 h1ne hu1 hu2 hw1 hw2 h2ne
          have h0 := (Fintype.linearIndependent_iff.mp hli) ![α, 1, -1] (by
            have : α • (v i w1 - v i u1) + (1 : F) • (v i u2 - v i u1) +
                (-1 : F) • (v i w2 - v i u1) = 0 := by
              rw [hα]; module
            simpa [Fin.sum_univ_three] using this)
          have := h0 1; simp at this

/-- **Proposition 2(a)** (Local-elimination characterization):
For `g ≥ 2, r ≥ 3, (g, r) ≠ (2, 3)`, `H` with `L_i = (1, ..., 1)` and `G_i` columns `v i j`
defines an `(gr, r, 3, 1)` MR-LRC if and only if `LocalElimGeom v` holds. -/
theorem prop2a_local_elim_iff {g r : ℕ} (hg : 2 ≤ g) (hr : 3 ≤ r)
    (hne : ¬ (g = 2 ∧ r = 3))
    (v : Fin g → Fin r → (Fin 3 → F)) :
    let G : Fin g → Matrix (Fin 3) (Fin r) F := fun i => Matrix.of fun t j => v i j t
    IsMRLRC (allOnesLocal (F := F) g r) G ↔ LocalElimGeom v := by
  intro G
  -- Helper: given a group `i` and a subset `S` with `u ∈ S`, `∑_{j ∈ S} x_j = 0` lets us rewrite
  -- `∑_{j ∈ S} x_j • v i j = ∑_{j ∈ S.erase u} x_j • (v i j - v i u)`.
  have helim_grp : ∀ (i : Fin g) (x : Fin r → F) (u : Fin r),
      (∑ j : Fin r, x j = 0) →
      (G i).mulVec x = ∑ j ∈ Finset.univ.erase u, x j • (v i j - v i u) := by
    intro i x u hsum
    ext t
    simp only [Matrix.mulVec, dotProduct, G, Matrix.of_apply, Finset.sum_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have hxu : x u = - ∑ j ∈ Finset.univ.erase u, x j := by
      have := Finset.add_sum_erase Finset.univ x (Finset.mem_univ u)
      rw [hsum] at this
      exact eq_neg_of_add_eq_zero_left this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hxu]
    have h1 : ∑ j ∈ Finset.univ.erase u, x j * (v i j t - v i u t) =
        (∑ j ∈ Finset.univ.erase u, v i j t * x j) - (∑ j ∈ Finset.univ.erase u, x j) * v i u t := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [h1]; ring
  constructor
  · intro hMR
    -- Build helper to test linear independence of difference vectors via `hMR`
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- `no_3_collinear`: partition `(2, 1)` on `(i, j)` with `j ≠ i`
      intro i u w z huw huz hwz
      -- Pick `j ≠ i` and `u' ≠ w'` in `Fin r`
      have hex_j : ∃ j : Fin g, j ≠ i := by
        by_cases h0 : (⟨0, by omega⟩ : Fin g) = i
        · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val (h.trans h0.symm); simp at this⟩
        · exact ⟨⟨0, by omega⟩, h0⟩
      rcases hex_j with ⟨j, hji⟩
      rw [Fintype.linearIndependent_iff]
      intro c hc
      -- Construct `X` supported on `{u, w, z}` in group `i` and `{u, w}` in group `j`
      let S₀ : Finset (Fin r) := {u}
      let sl : Fin g → Finset (Fin r) := fun m =>
        if m = i then {u, w, z} else if m = j then {u, w} else S₀
      let E := ofSlices sl
      have hEadm : IsAdmissible g r 3 1 E := by
        refine ⟨fun m => if m = i then 2 else if m = j then 1 else 0, ?_, ?_, ?_⟩
        · intro m; dsimp; split_ifs <;> omega
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte]
          have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
          rw [← Finset.add_sum_erase _ _ hjmem]
          simp only [hji, ↓reduceIte]
          have hrest : ∑ m ∈ (Finset.univ.erase i).erase j,
              (if m = i then 2 else if m = j then 1 else 0) = 0 := by
            apply Finset.sum_eq_zero; intro m hm
            simp [Finset.ne_of_mem_erase hm, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)]
          rw [hrest, add_zero]
        · intro m; rw [groupSlice_ofSlices]; dsimp [sl]
          split_ifs
          · rw [Finset.card_insert_of_notMem (by simp [huw, huz]), Finset.card_pair hwz]
          · rw [Finset.card_pair huw]
          · simp [S₀]
      let X : Fin g × Fin r → F := fun p =>
        if p.1 = i then (if p.2 = w then c 0 else if p.2 = z then c 1 else if p.2 = u then -(c 0 + c 1) else 0)
        else 0
      have hX_supp : ∀ p, p ∉ E → X p = 0 := by
        rintro ⟨m, b⟩ hnot; dsimp [X]
        split_ifs with hmi hbw hbz hbu
        · subst hmi hbw; exfalso; apply hnot; exact mem_groupSlice.mp (by rw [groupSlice_ofSlices]; simp [sl])
        · subst hmi hbz; exfalso; apply hnot; exact mem_groupSlice.mp (by rw [groupSlice_ofSlices]; simp [sl])
        · subst hmi hbu; exfalso; apply hnot; exact mem_groupSlice.mp (by rw [groupSlice_ofSlices]; simp [sl])
        · rfl
        · rfl
      have hX_sum_i : ∑ b : Fin r, X (i, b) = 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ ({u, w, z} : Finset (Fin r)))]
        · rw [Finset.sum_insert (by simp [huw, huz]), Finset.sum_pair hwz]
          simp [X, huw, huz, hwz, Ne.symm huw, Ne.symm huz, Ne.symm hwz]
        · intro b _ hb; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
          simp [X, hb.1, hb.2.1, hb.2.2]
      have hX_mul : (parityCheckMatrix (allOnesLocal g r) G).mulVec X = 0 := by
        rw [parityCheckMatrix_mulVec_eq_zero_iff]
        constructor
        · intro m; ext s; fin_cases s
          simp only [Matrix.mulVec, dotProduct, allOnesLocal, Matrix.of_apply, one_mul, Pi.zero_apply]
          by_cases hmi : m = i
          · subst hmi; exact hX_sum_i
          · simp [X, hmi]
        · rw [Finset.sum_eq_single i]
          · rw [helim_grp i (fun b => X (i, b)) u hX_sum_i]
            rw [← Finset.sum_subset (show ({w, z} : Finset (Fin r)) ⊆ Finset.univ.erase u by
              intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl <;> simp [Ne.symm huw, Ne.symm huz])]
            · rw [Finset.sum_pair hwz]
              simp only [X, ↓reduceIte, Ne.symm hwz]
              simpa [Fin.sum_univ_two] using hc
            · intro b hb hnot
              have hbu : b ≠ u := Finset.ne_of_mem_erase hb
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              simp [X, hbu, hnot.1, hnot.2]
          · intro m _ hmi
            have : (fun b => X (m, b)) = 0 := by ext b; simp [X, hmi]
            rw [this, Matrix.mulVec_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
      have hX0 := hMR E hEadm X hX_supp hX_mul
      intro idx; fin_cases idx
      · have := congrFun hX0 (i, w); simpa [X] using this
      · have := congrFun hX0 (i, z); simpa [X, Ne.symm hwz] using this
    · -- `no_4_coplanar`: partition `(3)` on group `i`
      intro i u w z t huw huz hut hwz hwt hzt
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let S₀ : Finset (Fin r) := {u}
      let sl : Fin g → Finset (Fin r) := fun m => if m = i then {u, w, z, t} else S₀
      let E := ofSlices sl
      have hcard4 : ({u, w, z, t} : Finset (Fin r)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [huw, huz, hut]),
          Finset.card_insert_of_notMem (by simp [hwz, hwt]), Finset.card_pair hzt]
      have hr4 : 4 ≤ r := by
        have := Finset.card_le_univ ({u, w, z, t} : Finset (Fin r))
        simpa [hcard4] using this
      have hEadm : IsAdmissible g r 3 1 E := by
        refine ⟨fun m => if m = i then 3 else 0, ?_, ?_, ?_⟩
        · intro m; dsimp; split_ifs <;> omega
        · simp
        · intro m; rw [groupSlice_ofSlices]; dsimp [sl]
          split_ifs <;> simp [hcard4, S₀]
      let X : Fin g × Fin r → F := fun p =>
        if p.1 = i then
          (if p.2 = w then c 0 else if p.2 = z then c 1 else if p.2 = t then c 2
           else if p.2 = u then -(c 0 + c 1 + c 2) else 0)
        else 0
      have hX_supp : ∀ p, p ∉ E → X p = 0 := by
        rintro ⟨m, b⟩ hnot; dsimp [X]
        split_ifs with hmi hbw hbz hbt hbu
        · subst hmi hbw; exfalso; exact hnot (mem_groupSlice.mp (by rw [groupSlice_ofSlices]; simp [sl]))
        · subst hmi hbz; exfalso; exact hnot (mem_groupSlice.mp (by rw [groupSlice_ofSlices]; simp [sl]))
        · subst hmi hbt; exfalso; exact hnot (mem_groupSlice.mp (by rw [groupSlice_ofSlices]; simp [sl]))
        · subst hmi hbu; exfalso; exact hnot (mem_groupSlice.mp (by rw [groupSlice_ofSlices]; simp [sl]))
        · rfl
        · rfl
      have hX_sum_i : ∑ b : Fin r, X (i, b) = 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ ({u, w, z, t} : Finset (Fin r)))]
        · rw [Finset.sum_insert (by simp [huw, huz, hut]),
            Finset.sum_insert (by simp [hwz, hwt]), Finset.sum_pair hzt]
          simp [X, huw, huz, hut, hwz, hwt, hzt, Ne.symm huw, Ne.symm huz, Ne.symm hut,
            Ne.symm hwz, Ne.symm hwt, Ne.symm hzt]
          ring
        · intro b _ hb; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
          simp [X, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
      have hX_mul : (parityCheckMatrix (allOnesLocal g r) G).mulVec X = 0 := by
        rw [parityCheckMatrix_mulVec_eq_zero_iff]
        constructor
        · intro m; ext s; fin_cases s
          simp only [Matrix.mulVec, dotProduct, allOnesLocal, Matrix.of_apply, one_mul, Pi.zero_apply]
          by_cases hmi : m = i
          · subst hmi; exact hX_sum_i
          · simp [X, hmi]
        · rw [Finset.sum_eq_single i]
          · rw [helim_grp i (fun b => X (i, b)) u hX_sum_i]
            rw [← Finset.sum_subset (show ({w, z, t} : Finset (Fin r)) ⊆ Finset.univ.erase u by
              intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl | rfl <;> simp [Ne.symm huw, Ne.symm huz, Ne.symm hut])]
            · rw [Finset.sum_insert (by simp [hwz, hwt]), Finset.sum_pair hzt]
              simp only [X, ↓reduceIte, Ne.symm hwz, Ne.symm hwt, Ne.symm hzt]
              simpa [Fin.sum_univ_three, add_assoc] using hc
            · intro b hb hnot
              have hbu : b ≠ u := Finset.ne_of_mem_erase hb
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              simp [X, hbu, hnot.1, hnot.2.1, hnot.2.2]
          · intro m _ hmi
            have : (fun b => X (m, b)) = 0 := by ext b; simp [X, hmi]
            rw [this, Matrix.mulVec_zero]
          · intro hi; exact absurd (Finset.mem_univ i) hi
      have hX0 := hMR E hEadm X hX_supp hX_mul
      intro idx; fin_cases idx
      · have := congrFun hX0 (i, w); simpa [X] using this
      · have := congrFun hX0 (i, z); simpa [X, Ne.symm hwz] using this
      · have := congrFun hX0 (i, t); simpa [X, Ne.symm hwt, Ne.symm hzt] using this
    · -- `face_avoids_other`: partition `(2, 1)` on `(i, j)`
      intro i j hij u w z huw huz hwz u' w' huw'
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let S₀ : Finset (Fin r) := {u}
      let sl : Fin g → Finset (Fin r) := fun m =>
        if m = i then {u, w, z} else if m = j then {u', w'} else S₀
      let E := ofSlices sl
      have hEadm : IsAdmissible g r 3 1 E := by
        refine ⟨fun m => if m = i then 2 else if m = j then 1 else 0, ?_, ?_, ?_⟩
        · intro m; dsimp; split_ifs <;> omega
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte]
          have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
          rw [← Finset.add_sum_erase _ _ hjmem]
          simp only [Ne.symm hij, ↓reduceIte]
          have hrest : ∑ m ∈ (Finset.univ.erase i).erase j,
              (if m = i then 2 else if m = j then 1 else 0) = 0 := by
            apply Finset.sum_eq_zero; intro m hm
            simp [Finset.ne_of_mem_erase hm, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)]
          rw [hrest, add_zero]
        · intro m; rw [groupSlice_ofSlices]; dsimp [sl]
          split_ifs
          · rw [Finset.card_insert_of_notMem (by simp [huw, huz]), Finset.card_pair hwz]
          · rw [Finset.card_pair huw']
          · simp [S₀]
      let X : Fin g × Fin r → F := fun p =>
        if p.1 = i then (if p.2 = w then c 0 else if p.2 = z then c 1 else if p.2 = u then -(c 0 + c 1) else 0)
        else if p.1 = j then (if p.2 = w' then c 2 else if p.2 = u' then -(c 2) else 0)
        else 0
      have hX_supp : ∀ p, p ∉ E → X p = 0 := by
        rintro ⟨m, b⟩ hnot; dsimp [X]
        split_ifs with hmi hbw hbz hbu hmj hbw' hbu'
        · subst hmi hbw; exfalso; exact hnot (mem_groupSlice.mp (by rw [groupSlice_ofSlices]; simp [sl]))
        · subst hmi hbz; exfalso; exact hnot (mem_groupSlice.mp (by rw [groupSlice_ofSlices]; simp [sl]))
        · subst hmi hbu; exfalso; exact hnot (mem_groupSlice.mp (by rw [groupSlice_ofSlices]; simp [sl]))
        · rfl
        · subst hmj hbw'; exfalso; exact hnot (mem_groupSlice.mp (by rw [groupSlice_ofSlices]; simp [sl, hmi]))
        · subst hmj hbu'; exfalso; exact hnot (mem_groupSlice.mp (by rw [groupSlice_ofSlices]; simp [sl, hmi]))
        · rfl
        · rfl
      have hX_sum_i : ∑ b : Fin r, X (i, b) = 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ ({u, w, z} : Finset (Fin r)))]
        · rw [Finset.sum_insert (by simp [huw, huz]), Finset.sum_pair hwz]
          simp [X, huw, huz, hwz, Ne.symm huw, Ne.symm huz, Ne.symm hwz]
        · intro b _ hb; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
          simp [X, hb.1, hb.2.1, hb.2.2]
      have hX_sum_j : ∑ b : Fin r, X (j, b) = 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ ({u', w'} : Finset (Fin r)))]
        · rw [Finset.sum_pair huw']
          simp [X, Ne.symm hij, huw', Ne.symm huw']
        · intro b _ hb; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
          simp [X, Ne.symm hij, hb.1, hb.2]
      have hX_mul : (parityCheckMatrix (allOnesLocal g r) G).mulVec X = 0 := by
        rw [parityCheckMatrix_mulVec_eq_zero_iff]
        constructor
        · intro m; ext s; fin_cases s
          simp only [Matrix.mulVec, dotProduct, allOnesLocal, Matrix.of_apply, one_mul, Pi.zero_apply]
          by_cases hmi : m = i
          · subst hmi; exact hX_sum_i
          · by_cases hmj : m = j
            · subst hmj; exact hX_sum_j
            · simp [X, hmi, hmj]
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
          rw [← Finset.add_sum_erase _ _ hjmem]
          have hrest : ∑ m ∈ (Finset.univ.erase i).erase j, (G m).mulVec (fun b => X (m, b)) = 0 := by
            apply Finset.sum_eq_zero; intro m hm
            have : (fun b => X (m, b)) = 0 := by
              ext b; simp [X, Finset.ne_of_mem_erase hm, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)]
            rw [this, Matrix.mulVec_zero]
          rw [hrest, add_zero]
          rw [helim_grp i (fun b => X (i, b)) u hX_sum_i, helim_grp j (fun b => X (j, b)) u' hX_sum_j]
          have hsi : ∑ b ∈ Finset.univ.erase u, X (i, b) • (v i b - v i u) =
              c 0 • (v i w - v i u) + c 1 • (v i z - v i u) := by
            rw [← Finset.sum_subset (show ({w, z} : Finset (Fin r)) ⊆ Finset.univ.erase u by
              intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
              rcases hb with rfl | rfl <;> simp [Ne.symm huw, Ne.symm huz])]
            · rw [Finset.sum_pair hwz]; simp [X, Ne.symm hwz]
            · intro b hb hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              simp [X, Finset.ne_of_mem_erase hb, hnot.1, hnot.2]
          have hsj : ∑ b ∈ Finset.univ.erase u', X (j, b) • (v j b - v j u') =
              c 2 • (v j w' - v j u') := by
            rw [Finset.sum_eq_single w']
            · simp [X, Ne.symm hij]
            · intro b hb hbw'; simp [X, Ne.symm hij, hbw', Finset.ne_of_mem_erase hb]
            · intro hw'; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm huw', Finset.mem_univ w'⟩) hw'
          rw [hsi, hsj]
          simpa [Fin.sum_univ_three, add_assoc] using hc
      have hX0 := hMR E hEadm X hX_supp hX_mul
      intro idx; fin_cases idx
      · have := congrFun hX0 (i, w); simpa [X] using this
      · have := congrFun hX0 (i, z); simpa [X, Ne.symm hwz] using this
      · have := congrFun hX0 (j, w'); simpa [X, Ne.symm hij] using this
    · -- `no_3_group_collinear`: partition `(1, 1, 1)` on `(i, j, k)`
      intro i j k hij hik hjk u1 w1 u2 w2 u3 w3 h1 h2 h3
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let S₀ : Finset (Fin r) := {u1}
      let sl : Fin g → Finset (Fin r) := fun m =>
        if m = i then {u1, w1} else if m = j then {u2, w2} else if m = k then {u3, w3} else S₀
      let E := ofSlices sl
      have hEadm : IsAdmissible g r 3 1 E := by
        refine ⟨fun m => if m = i then 1 else if m = j then 1 else if m = k then 1 else 0, ?_, ?_, ?_⟩
        · intro m; dsimp; split_ifs <;> omega
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte]
          have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
          rw [← Finset.add_sum_erase _ _ hjmem]
          simp only [Ne.symm hij, ↓reduceIte]
          have hkmem : k ∈ (Finset.univ.erase i).erase j :=
            Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩⟩
          rw [← Finset.add_sum_erase _ _ hkmem]
          simp only [Ne.symm hik, Ne.symm hjk, ↓reduceIte]
          have hrest : ∑ m ∈ ((Finset.univ.erase i).erase j).erase k,
              (if m = i then 1 else if m = j then 1 else if m = k then 1 else 0) = 0 := by
            apply Finset.sum_eq_zero; intro m hm
            have hmk := Finset.ne_of_mem_erase hm
            have hmj := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
            have hmi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
            simp [hmi, hmj, hmk]
          rw [hrest, add_zero]
          rfl
        · intro m; rw [groupSlice_ofSlices]; dsimp [sl]
          split_ifs
          · rw [Finset.card_pair h1]
          · rw [Finset.card_pair h2]
          · rw [Finset.card_pair h3]
          · simp [S₀]
      let X : Fin g × Fin r → F := fun p =>
        if p.1 = i then (if p.2 = w1 then c 0 else if p.2 = u1 then -(c 0) else 0)
        else if p.1 = j then (if p.2 = w2 then c 1 else if p.2 = u2 then -(c 1) else 0)
        else if p.1 = k then (if p.2 = w3 then c 2 else if p.2 = u3 then -(c 2) else 0)
        else 0
      have hX_supp : ∀ p, p ∉ E → X p = 0 := by
        rintro ⟨m, b⟩ hnot; dsimp [X]
        split_ifs with hmi hbw1 hbu1 hmj hbw2 hbu2 hmk hbw3 hbu3
        · subst hmi hbw1; exfalso; exact hnot (mem_groupSlice.mp (by rw [groupSlice_ofSlices]; simp [sl]))
        · subst hmi hbu1; exfalso; exact hnot (mem_groupSlice.mp (by rw [groupSlice_ofSlices]; simp [sl]))
        · rfl
        · subst hmj hbw2; exfalso; exact hnot (mem_groupSlice.mp (by rw [groupSlice_ofSlices]; simp [sl, hmi]))
        · subst hmj hbu2; exfalso; exact hnot (mem_groupSlice.mp (by rw [groupSlice_ofSlices]; simp [sl, hmi]))
        · rfl
        · subst hmk hbw3; exfalso; exact hnot (mem_groupSlice.mp (by rw [groupSlice_ofSlices]; simp [sl, hmi, hmj]))
        · subst hmk hbu3; exfalso; exact hnot (mem_groupSlice.mp (by rw [groupSlice_ofSlices]; simp [sl, hmi, hmj]))
        · rfl
        · rfl
      have hX_sum_i : ∑ b : Fin r, X (i, b) = 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ ({u1, w1} : Finset (Fin r))), Finset.sum_pair h1]
        · simp [X, h1, Ne.symm h1]
        · intro b _ hb; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb; simp [X, hb.1, hb.2]
      have hX_sum_j : ∑ b : Fin r, X (j, b) = 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ ({u2, w2} : Finset (Fin r))), Finset.sum_pair h2]
        · simp [X, Ne.symm hij, h2, Ne.symm h2]
        · intro b _ hb; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb; simp [X, Ne.symm hij, hb.1, hb.2]
      have hX_sum_k : ∑ b : Fin r, X (k, b) = 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ ({u3, w3} : Finset (Fin r))), Finset.sum_pair h3]
        · simp [X, Ne.symm hik, Ne.symm hjk, h3, Ne.symm h3]
        · intro b _ hb; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
          simp [X, Ne.symm hik, Ne.symm hjk, hb.1, hb.2]
      have hX_mul : (parityCheckMatrix (allOnesLocal g r) G).mulVec X = 0 := by
        rw [parityCheckMatrix_mulVec_eq_zero_iff]
        constructor
        · intro m; ext s; fin_cases s
          simp only [Matrix.mulVec, dotProduct, allOnesLocal, Matrix.of_apply, one_mul, Pi.zero_apply]
          by_cases hmi : m = i
          · subst hmi; exact hX_sum_i
          · by_cases hmj : m = j
            · subst hmj; exact hX_sum_j
            · by_cases hmk : m = k
              · subst hmk; exact hX_sum_k
              · simp [X, hmi, hmj, hmk]
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
          rw [← Finset.add_sum_erase _ _ hjmem]
          have hkmem : k ∈ (Finset.univ.erase i).erase j :=
            Finset.mem_erase.mpr ⟨Ne.symm hjk, Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩⟩
          rw [← Finset.add_sum_erase _ _ hkmem]
          have hrest : ∑ m ∈ ((Finset.univ.erase i).erase j).erase k, (G m).mulVec (fun b => X (m, b)) = 0 := by
            apply Finset.sum_eq_zero; intro m hm
            have : (fun b => X (m, b)) = 0 := by
              ext b
              have hmk := Finset.ne_of_mem_erase hm
              have hmj := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
              have hmi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
              simp [X, hmi, hmj, hmk]
            rw [this, Matrix.mulVec_zero]
          rw [hrest, add_zero]
          rw [helim_grp i (fun b => X (i, b)) u1 hX_sum_i,
              helim_grp j (fun b => X (j, b)) u2 hX_sum_j,
              helim_grp k (fun b => X (k, b)) u3 hX_sum_k]
          have hsi : ∑ b ∈ Finset.univ.erase u1, X (i, b) • (v i b - v i u1) = c 0 • (v i w1 - v i u1) := by
            rw [Finset.sum_eq_single w1]
            · simp [X]
            · intro b hb hbw; simp [X, hbw, Finset.ne_of_mem_erase hb]
            · intro hw; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm h1, Finset.mem_univ w1⟩) hw
          have hsj : ∑ b ∈ Finset.univ.erase u2, X (j, b) • (v j b - v j u2) = c 1 • (v j w2 - v j u2) := by
            rw [Finset.sum_eq_single w2]
            · simp [X, Ne.symm hij]
            · intro b hb hbw; simp [X, Ne.symm hij, hbw, Finset.ne_of_mem_erase hb]
            · intro hw; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm h2, Finset.mem_univ w2⟩) hw
          have hsk : ∑ b ∈ Finset.univ.erase u3, X (k, b) • (v k b - v k u3) = c 2 • (v k w3 - v k u3) := by
            rw [Finset.sum_eq_single w3]
            · simp [X, Ne.symm hik, Ne.symm hjk]
            · intro b hb hbw; simp [X, Ne.symm hik, Ne.symm hjk, hbw, Finset.ne_of_mem_erase hb]
            · intro hw; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm h3, Finset.mem_univ w3⟩) hw
          rw [hsi, hsj, hsk]
          simpa [Fin.sum_univ_three, add_assoc] using hc
      have hX0 := hMR E hEadm X hX_supp hX_mul
      intro idx; fin_cases idx
      · have := congrFun hX0 (i, w1); simpa [X] using this
      · have := congrFun hX0 (j, w2); simpa [X, Ne.symm hij] using this
      · have := congrFun hX0 (k, w3); simpa [X, Ne.symm hik, Ne.symm hjk] using this
  · -- Converse: `LocalElimGeom v → IsMRLRC (allOnesLocal g r) G`
    intro hgeom E hE x hx_supp hx_mul
    rw [parityCheckMatrix_mulVec_eq_zero_iff] at hx_mul
    rcases hx_mul with ⟨hL, hG⟩
    rcases hE with ⟨e, he_le, he_sum, he_card⟩
    -- For every group `m`, `∑ b, x (m, b) = 0`, and if `e m = 0` then `|groupSlice E m| = 1` so `x (m, ·) = 0`!
    have hsum_zero : ∀ m : Fin g, ∑ b : Fin r, x (m, b) = 0 := fun m => by
      have := congrFun (hL m) 0
      simpa [Matrix.mulVec, dotProduct, allOnesLocal] using this
    have hzero_of_e0 : ∀ m : Fin g, e m = 0 → ∀ b : Fin r, x (m, b) = 0 := by
      intro m hm0 b
      have hcard1 : (groupSlice E m).card = 1 := by rw [he_card m, hm0]
      rcases Finset.card_eq_one.mp hcard1 with ⟨u, hu⟩
      have hsupp : ∀ c, c ≠ u → x (m, c) = 0 := fun c hc =>
        hx_supp (m, c) fun hmem => hc (Finset.mem_singleton.mp (hu ▸ mem_groupSlice.mpr hmem))
      have hxu : x (m, u) = 0 := by
        have h0 := hsum_zero m
        rw [Finset.sum_eq_single u] at h0
        · exact h0
        · intro c _ hc; exact hsupp c hc
        · intro h; exact absurd (Finset.mem_univ u) h
      by_cases hbu : b = u
      · subst hbu; exact hxu
      · exact hsupp b hbu
    -- Classify the partition of `∑ m, e m = 3`:
    -- Case 1: some `i` has `e i = 3` (all other `m ≠ i` have `e m = 0`)
    -- Case 2: some `i ≠ j` have `e i = 2, e j = 1` (all other `m` have `e m = 0`)
    -- Case 3: some pairwise distinct `i, j, k` have `e i = e j = e k = 1` (all other `m` have `e m = 0`)
    let pos := Finset.univ.filter (fun m : Fin g => 0 < e m)
    have hpos_sum : ∑ m ∈ pos, e m = 3 := by
      rw [← he_sum]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin g => 0 < e m)]
      have h0 : ∑ m ∈ Finset.univ.filter (fun m : Fin g => ¬ 0 < e m), e m = 0 :=
        Finset.sum_eq_zero fun m hm => by have := (Finset.mem_filter.mp hm).2; omega
      rw [h0, add_zero]
    have hpos_card_le : pos.card ≤ 3 := by
      have : pos.card ≤ ∑ m ∈ pos, e m := by
        calc pos.card = ∑ _m ∈ pos, 1 := by simp
          _ ≤ ∑ m ∈ pos, e m := Finset.sum_le_sum fun m hm => (Finset.mem_filter.mp hm).2
      omega
    have hpos_card_pos : 1 ≤ pos.card := by
      by_contra h0
      have hemp : pos = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hemp] at hpos_sum; simp at hpos_sum
    have hcases : pos.card = 1 ∨ pos.card = 2 ∨ pos.card = 3 := by omega
    rcases hcases with hc1 | hc2 | hc3
    · -- Case 1: `pos = {i}`, `e i = 3`
      rcases Finset.card_eq_one.mp hc1 with ⟨i, hi⟩
      have hei : e i = 3 := by rw [hi, Finset.sum_singleton] at hpos_sum; exact hpos_sum
      have hother : ∀ m : Fin g, m ≠ i → e m = 0 := fun m hmi => by
        by_contra hne0
        have hm : m ∈ pos := Finset.mem_filter.mpr ⟨Finset.mem_univ m, Nat.pos_of_ne_zero hne0⟩
        rw [hi, Finset.mem_singleton] at hm
        exact hmi hm
      -- `groupSlice E i` has card 4
      have hcard4 : (groupSlice E i).card = 4 := by rw [he_card i, hei]
      rcases Finset.exists_subset_card_eq (show 4 ≤ (groupSlice E i).card by omega) with ⟨S, hSsub, hScard⟩
      have hSeq : groupSlice E i = S := (Finset.eq_of_subset_of_card_le hSsub (by omega)).symm
      -- Unpack 4 distinct elements `{u, w, z, t}` of `groupSlice E i`
      rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨u, hu⟩
      have h3 : (S.erase u).card = 3 := by rw [Finset.card_erase_of_mem hu, hScard]
      rcases Finset.card_pos.mp (by omega : 0 < (S.erase u).card) with ⟨w, hw⟩
      have h2 : ((S.erase u).erase w).card = 2 := by rw [Finset.card_erase_of_mem hw, h3]
      rcases Finset.card_eq_two.mp h2 with ⟨z, t, hzt, h2eq⟩
      have huw : u ≠ w := (Finset.ne_of_mem_erase hw).symm
      have huz : u ≠ z := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (h2eq ▸ Finset.mem_insert_self z {t}))).symm
      have hut : u ≠ t := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (h2eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t)))).symm
      have hwz : w ≠ z := (Finset.ne_of_mem_erase (h2eq ▸ Finset.mem_insert_self z {t})).symm
      have hwt : w ≠ t := (Finset.ne_of_mem_erase (h2eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self t))).symm
      have hS_eq4 : S = {u, w, z, t} := by
        apply Finset.eq_of_subset_of_card_le
        · intro b hb
          by_cases hbu : b = u
          · simp [hbu]
          · by_cases hbw : b = w
            · simp [hbw]
            · have : b ∈ (S.erase u).erase w := Finset.mem_erase.mpr ⟨hbw, Finset.mem_erase.mpr ⟨hbu, hb⟩⟩
              rw [h2eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
        · rw [Finset.card_insert_of_notMem (by simp [huw, huz, hut]),
            Finset.card_insert_of_notMem (by simp [hwz, hwt]), Finset.card_pair hzt, hScard]
      -- Global equation reduces to `x(i, w) • (v i w - v i u) + x(i, z) • (v i z - v i u) + x(i, t) • (v i t - v i u) = 0`
      rw [Finset.sum_eq_single i] at hG
      · rw [helim_grp i (fun b => x (i, b)) u (hsum_zero i)] at hG
        have hsub3 : ({w, z, t} : Finset (Fin r)) ⊆ Finset.univ.erase u := by
          intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl | rfl <;> simp [Ne.symm huw, Ne.symm huz, Ne.symm hut]
        rw [← Finset.sum_subset hsub3] at hG
        · rw [Finset.sum_insert (by simp [hwz, hwt]), Finset.sum_pair hzt] at hG
          have hli := hgeom.no_4_coplanar i u w z t huw huz hut hwz hwt hzt
          have h0 := (Fintype.linearIndependent_iff.mp hli) ![x (i, w), x (i, z), x (i, t)] (by
            simpa [Fin.sum_univ_three, add_assoc] using hG)
          have hxw : x (i, w) = 0 := h0 0
          have hxz : x (i, z) = 0 := h0 1
          have hxt : x (i, t) = 0 := h0 2
          have hxu : x (i, u) = 0 := by
            have hs := hsum_zero i
            rw [← Finset.sum_subset (Finset.subset_univ S), hS_eq4,
              Finset.sum_insert (by simp [huw, huz, hut]),
              Finset.sum_insert (by simp [hwz, hwt]), Finset.sum_pair hzt] at hs
            · simp [hxw, hxz, hxt] at hs; exact hs
            · intro b _ hb; exact hx_supp (i, b) fun hmem => hb (hSeq ▸ mem_groupSlice.mpr hmem)
          ext ⟨m, b⟩
          by_cases hmi : m = i
          · subst hmi
            by_cases hbS : b ∈ S
            · rw [hS_eq4] at hbS; simp only [Finset.mem_insert, Finset.mem_singleton] at hbS
              rcases hbS with rfl | rfl | rfl | rfl <;> assumption
            · exact hx_supp (m, b) fun hmem => hbS (hSeq ▸ mem_groupSlice.mpr hmem)
          · exact hzero_of_e0 m (hother m hmi) b
        · intro b hb hnot
          have hbu := Finset.ne_of_mem_erase hb
          have hbS : b ∉ S := by
            rw [hS_eq4]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot ⊢
            exact ⟨hbu, hnot.1, hnot.2.1, hnot.2.2⟩
          simp [hx_supp (i, b) fun hmem => hbS (hSeq ▸ mem_groupSlice.mpr hmem)]
      · intro m _ hmi
        have : (fun b => x (m, b)) = 0 := funext (hzero_of_e0 m (hother m hmi))
        rw [this, Matrix.mulVec_zero]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    · -- Case 2: `pos = {i, j}` with `{e i, e j} = {2, 1}`
      rcases Finset.card_eq_two.mp hc2 with ⟨p, q, hpq, hpq_eq⟩
      have hp_mem : p ∈ pos := hpq_eq ▸ Finset.mem_insert_self p {q}
      have hq_mem : q ∈ pos := hpq_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
      have hp_pos : 0 < e p := (Finset.mem_filter.mp hp_mem).2
      have hq_pos : 0 < e q := (Finset.mem_filter.mp hq_mem).2
      have hpq_sum : e p + e q = 3 := by rw [hpq_eq, Finset.sum_pair hpq] at hpos_sum; exact hpos_sum
      -- WLOG `i` has `e i = 2` and `j` has `e j = 1`
      have hpair : ∃ i j : Fin g, i ≠ j ∧ e i = 2 ∧ e j = 1 ∧ ∀ m, m ≠ i → m ≠ j → e m = 0 := by
        have hother_pq : ∀ m, m ≠ p → m ≠ q → e m = 0 := fun m hmp hmq => by
          by_contra hne0
          have hm : m ∈ pos := Finset.mem_filter.mpr ⟨Finset.mem_univ m, Nat.pos_of_ne_zero hne0⟩
          rw [hpq_eq] at hm; simp [hmp, hmq] at hm
        by_cases hep : e p = 2
        · exact ⟨p, q, hpq, hep, by omega, hother_pq⟩
        · exact ⟨q, p, hpq.symm, by omega, by omega, fun m h1 h2 => hother_pq m h2 h1⟩
      rcases hpair with ⟨i, j, hij, hei, hej, hother⟩
      have hcard_i : (groupSlice E i).card = 3 := by rw [he_card i, hei]
      have hcard_j : (groupSlice E j).card = 2 := by rw [he_card j, hej]
      rcases Finset.card_pos.mp (by omega : 0 < (groupSlice E i).card) with ⟨u, hu⟩
      have h2i : ((groupSlice E i).erase u).card = 2 := by rw [Finset.card_erase_of_mem hu, hcard_i]
      rcases Finset.card_eq_two.mp h2i with ⟨w, z, hwz, h2ieq⟩
      have huw : u ≠ w := (Finset.ne_of_mem_erase (h2ieq ▸ Finset.mem_insert_self w {z})).symm
      have huz : u ≠ z := (Finset.ne_of_mem_erase (h2ieq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z))).symm
      have hSi : groupSlice E i = {u, w, z} := by
        apply Finset.eq_of_subset_of_card_le
        · intro b hb
          by_cases hbu : b = u
          · simp [hbu]
          · have : b ∈ (groupSlice E i).erase u := Finset.mem_erase.mpr ⟨hbu, hb⟩
            rw [h2ieq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
        · rw [Finset.card_insert_of_notMem (by simp [huw, huz]), Finset.card_pair hwz, hcard_i]
      rcases Finset.card_eq_two.mp hcard_j with ⟨u', w', huw', hSj⟩
      -- Global equation reduces to `x(i,w)(v i w - v i u) + x(i,z)(v i z - v i u) + x(j,w')(v j w' - v j u') = 0`
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hG
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hjmem] at hG
      have hrest : ∑ m ∈ (Finset.univ.erase i).erase j, (G m).mulVec (fun b => x (m, b)) = 0 := by
        apply Finset.sum_eq_zero; intro m hm
        have : (fun b => x (m, b)) = 0 := funext (hzero_of_e0 m
          (hother m (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)) (Finset.ne_of_mem_erase hm)))
        rw [this, Matrix.mulVec_zero]
      rw [hrest, add_zero, helim_grp i (fun b => x (i, b)) u (hsum_zero i),
          helim_grp j (fun b => x (j, b)) u' (hsum_zero j)] at hG
      have hsi : ∑ b ∈ Finset.univ.erase u, x (i, b) • (v i b - v i u) =
          x (i, w) • (v i w - v i u) + x (i, z) • (v i z - v i u) := by
        rw [← Finset.sum_subset (show ({w, z} : Finset (Fin r)) ⊆ Finset.univ.erase u by
          intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl <;> simp [Ne.symm huw, Ne.symm huz]), Finset.sum_pair hwz]
        intro b hb hnot
        have hbu := Finset.ne_of_mem_erase hb
        have hbS : b ∉ groupSlice E i := by
          rw [hSi]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot ⊢; exact ⟨hbu, hnot.1, hnot.2⟩
        simp [hx_supp (i, b) (fun hmem => hbS (mem_groupSlice.mpr hmem))]
      have hsj : ∑ b ∈ Finset.univ.erase u', x (j, b) • (v j b - v j u') =
          x (j, w') • (v j w' - v j u') := by
        refine Finset.sum_eq_single w' ?_ ?_
        · intro b hb hbw'
          have hbu' := Finset.ne_of_mem_erase hb
          have hbS : b ∉ groupSlice E j := by rw [hSj]; simp [hbu', hbw']
          simp [hx_supp (j, b) (fun hmem => hbS (mem_groupSlice.mpr hmem))]
        · intro hw'; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm huw', Finset.mem_univ w'⟩) hw'
      rw [hsi, hsj] at hG
      have hli := hgeom.face_avoids_other i j hij u w z huw huz hwz u' w' huw'
      have h0 := (Fintype.linearIndependent_iff.mp hli) ![x (i, w), x (i, z), x (j, w')] (by
        simpa [Fin.sum_univ_three, add_assoc] using hG)
      have hxw : x (i, w) = 0 := h0 0
      have hxz : x (i, z) = 0 := h0 1
      have hxw' : x (j, w') = 0 := h0 2
      have hxu : x (i, u) = 0 := by
        have hs := hsum_zero i
        rw [← Finset.sum_subset (Finset.subset_univ (groupSlice E i)), hSi,
          Finset.sum_insert (by simp [huw, huz]), Finset.sum_pair hwz] at hs
        · simp [hxw, hxz] at hs; exact hs
        · intro b _ hb; exact hx_supp (i, b) (fun hmem => hb (mem_groupSlice.mpr hmem))
      have hxu' : x (j, u') = 0 := by
        have hs := hsum_zero j
        rw [← Finset.sum_subset (Finset.subset_univ (groupSlice E j)), hSj, Finset.sum_pair huw'] at hs
        · simp [hxw'] at hs; exact hs
        · intro b _ hb; exact hx_supp (j, b) (fun hmem => hb (mem_groupSlice.mpr hmem))
      ext ⟨m, b⟩
      by_cases hmi : m = i
      · subst hmi
        by_cases hbS : b ∈ groupSlice E m
        · rw [hSi] at hbS; simp only [Finset.mem_insert, Finset.mem_singleton] at hbS
          rcases hbS with rfl | rfl | rfl <;> assumption
        · exact hx_supp (m, b) (fun hmem => hbS (mem_groupSlice.mpr hmem))
      · by_cases hmj : m = j
        · subst hmj
          by_cases hbS : b ∈ groupSlice E m
          · rw [hSj] at hbS; simp only [Finset.mem_insert, Finset.mem_singleton] at hbS
            rcases hbS with rfl | rfl <;> assumption
          · exact hx_supp (m, b) (fun hmem => hbS (mem_groupSlice.mpr hmem))
        · exact hzero_of_e0 m (hother m hmi hmj) b
    · -- Case 3: `pos = {i, j, k}` with `e i = e j = e k = 1`
      rcases Finset.card_pos.mp (by omega : 0 < pos.card) with ⟨i, hi⟩
      have h2p : (pos.erase i).card = 2 := by rw [Finset.card_erase_of_mem hi, hc3]
      rcases Finset.card_eq_two.mp h2p with ⟨j, k, hjk, h2peq⟩
      have hij : i ≠ j := (Finset.ne_of_mem_erase (h2peq ▸ Finset.mem_insert_self j {k})).symm
      have hik : i ≠ k := (Finset.ne_of_mem_erase (h2peq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k))).symm
      have hpos_eq : pos = {i, j, k} := by
        apply Finset.eq_of_subset_of_card_le
        · intro m hm
          by_cases hmi : m = i
          · simp [hmi]
          · have : m ∈ pos.erase i := Finset.mem_erase.mpr ⟨hmi, hm⟩
            rw [h2peq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
        · rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk, hc3]
      have hi_pos : 0 < e i := (Finset.mem_filter.mp hi).2
      have hj_mem : j ∈ pos := hpos_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self j {k})
      have hk_mem : k ∈ pos := hpos_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self k))
      have hj_pos : 0 < e j := (Finset.mem_filter.mp hj_mem).2
      have hk_pos : 0 < e k := (Finset.mem_filter.mp hk_mem).2
      have hijk_sum : e i + e j + e k = 3 := by
        rw [hpos_eq, Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk] at hpos_sum; omega
      have hei : e i = 1 := by omega
      have hej : e j = 1 := by omega
      have hek : e k = 1 := by omega
      have hother : ∀ m, m ≠ i → m ≠ j → m ≠ k → e m = 0 := fun m hmi hmj hmk => by
        by_contra hne0
        have hm : m ∈ pos := Finset.mem_filter.mpr ⟨Finset.mem_univ m, Nat.pos_of_ne_zero hne0⟩
        rw [hpos_eq] at hm; simp [hmi, hmj, hmk] at hm
      rcases Finset.card_eq_two.mp (by rw [he_card i, hei] : (groupSlice E i).card = 2) with ⟨u1, w1, h1, hSi⟩
      rcases Finset.card_eq_two.mp (by rw [he_card j, hej] : (groupSlice E j).card = 2) with ⟨u2, w2, h2, hSj⟩
      rcases Finset.card_eq_two.mp (by rw [he_card k, hek] : (groupSlice E k).card = 2) with ⟨u3, w3, h3, hSk⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hG
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hjmem] at hG
      have hkmem : k ∈ (Finset.univ.erase i).erase j :=
        Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩⟩
      rw [← Finset.add_sum_erase _ _ hkmem] at hG
      have hrest : ∑ m ∈ ((Finset.univ.erase i).erase j).erase k, (G m).mulVec (fun b => x (m, b)) = 0 := by
        apply Finset.sum_eq_zero; intro m hm
        have hmk := Finset.ne_of_mem_erase hm
        have hmj := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
        have hmi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
        have : (fun b => x (m, b)) = 0 := funext (hzero_of_e0 m (hother m hmi hmj hmk))
        rw [this, Matrix.mulVec_zero]
      rw [hrest, add_zero, helim_grp i (fun b => x (i, b)) u1 (hsum_zero i),
          helim_grp j (fun b => x (j, b)) u2 (hsum_zero j),
          helim_grp k (fun b => x (k, b)) u3 (hsum_zero k)] at hG
      have hpair_elim : ∀ (m : Fin g) (u w : Fin r), u ≠ w → groupSlice E m = {u, w} →
          ∑ b ∈ Finset.univ.erase u, x (m, b) • (v m b - v m u) = x (m, w) • (v m w - v m u) := by
        intro m u w huw hSm
        refine Finset.sum_eq_single w ?_ ?_
        · intro b hb hbw
          have hbS : b ∉ groupSlice E m := by rw [hSm]; simp [Finset.ne_of_mem_erase hb, hbw]
          simp [hx_supp (m, b) (fun hmem => hbS (mem_groupSlice.mpr hmem))]
        · intro hw; exact absurd (Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩) hw
      rw [hpair_elim i u1 w1 h1 hSi, hpair_elim j u2 w2 h2 hSj, hpair_elim k u3 w3 h3 hSk] at hG
      have hli := hgeom.no_3_group_collinear i j k hij hik hjk u1 w1 u2 w2 u3 w3 h1 h2 h3
      have h0 := (Fintype.linearIndependent_iff.mp hli) ![x (i, w1), x (j, w2), x (k, w3)] (by
        simpa [Fin.sum_univ_three, add_assoc] using hG)
      have hxw1 : x (i, w1) = 0 := h0 0
      have hxw2 : x (j, w2) = 0 := h0 1
      have hxw3 : x (k, w3) = 0 := h0 2
      have hpair_u : ∀ (m : Fin g) (u w : Fin r), u ≠ w → groupSlice E m = {u, w} → x (m, w) = 0 → x (m, u) = 0 := by
        intro m u w huw hSm hxw
        have hs := hsum_zero m
        rw [← Finset.sum_subset (Finset.subset_univ (groupSlice E m)), hSm, Finset.sum_pair huw] at hs
        · simp [hxw] at hs; exact hs
        · intro b _ hb; exact hx_supp (m, b) (fun hmem => hb (mem_groupSlice.mpr hmem))
      have hxu1 := hpair_u i u1 w1 h1 hSi hxw1
      have hxu2 := hpair_u j u2 w2 h2 hSj hxw2
      have hxu3 := hpair_u k u3 w3 h3 hSk hxw3
      ext ⟨m, b⟩
      by_cases hmi : m = i
      · subst hmi; by_cases hbS : b ∈ groupSlice E m
        · rw [hSi] at hbS; simp only [Finset.mem_insert, Finset.mem_singleton] at hbS
          rcases hbS with rfl | rfl <;> assumption
        · exact hx_supp (m, b) (fun hmem => hbS (mem_groupSlice.mpr hmem))
      · by_cases hmj : m = j
        · subst hmj; by_cases hbS : b ∈ groupSlice E m
          · rw [hSj] at hbS; simp only [Finset.mem_insert, Finset.mem_singleton] at hbS
            rcases hbS with rfl | rfl <;> assumption
          · exact hx_supp (m, b) (fun hmem => hbS (mem_groupSlice.mpr hmem))
        · by_cases hmk : m = k
          · subst hmk; by_cases hbS : b ∈ groupSlice E m
            · rw [hSk] at hbS; simp only [Finset.mem_insert, Finset.mem_singleton] at hbS
              rcases hbS with rfl | rfl <;> assumption
            · exact hx_supp (m, b) (fun hmem => hbS (mem_groupSlice.mpr hmem))
          · exact hzero_of_e0 m (hother m hmi hmj hmk) b

/-- A complete quadrilateral in `PG(2, F)`: 4 lines with no 3 concurrent. -/
structure CompleteQuad (F : Type*) [Field F] where
  line : Fin 4 → PGHyperplane 2 F
  no_3_concurrent : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
    (line a).1 ⊓ (line b).1 ⊓ (line c).1 = ⊥

/-- The intersection vertex of two distinct lines of a `CompleteQuad` is a point of `PG(2, F)`. -/
def CompleteQuad.vertex (Q : CompleteQuad F) {a b : Fin 4} (hab : a ≠ b) : PGPoint 2 F :=
  ⟨(Q.line a).1 ⊓ (Q.line b).1, by
    -- Pick a third line `c ∉ {a, b}`; since `(ℓ a ⊓ ℓ b) ⊓ ℓ c = ⊥`, `ℓ a ≠ ℓ b`
    have hne : (Q.line a).1 ≠ (Q.line b).1 := by
      intro heq
      -- Pick `c ∉ {a, b}`
      have hex : ∃ c : Fin 4, c ≠ a ∧ c ≠ b := by
        fin_cases a <;> fin_cases b <;>
          first
          | exact absurd rfl hab
          | exact ⟨0, by decide, by decide⟩
          | exact ⟨1, by decide, by decide⟩
          | exact ⟨2, by decide, by decide⟩
          | exact ⟨3, by decide, by decide⟩
      rcases hex with ⟨c, hca, hcb⟩
      have hbot := Q.no_3_concurrent a b c hab hca.symm hcb.symm
      rw [heq, inf_idem] at hbot
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Q.line b).1 (Q.line c).1
      have hle : Module.finrank F ↥((Q.line b).1 ⊔ (Q.line c).1) ≤ 3 := by
        simpa using Submodule.finrank_le ((Q.line b).1 ⊔ (Q.line c).1)
      rw [hbot, finrank_bot, add_zero, (Q.line b).2, (Q.line c).2] at h1
      omega
    have hsup : (Q.line a).1 ⊔ (Q.line b).1 = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hgt : 2 < Module.finrank F ↥((Q.line a).1 ⊔ (Q.line b).1) := by
        by_contra hle; push Not at hle
        have h1 : (Q.line a).1 = (Q.line a).1 ⊔ (Q.line b).1 :=
          Submodule.eq_of_le_of_finrank_eq le_sup_left (by
            have hm := Submodule.finrank_mono (le_sup_left : (Q.line a).1 ≤ (Q.line a).1 ⊔ (Q.line b).1)
            rw [(Q.line a).2] at hm ⊢; omega)
        have h2 : (Q.line b).1 = (Q.line a).1 ⊔ (Q.line b).1 :=
          Submodule.eq_of_le_of_finrank_eq le_sup_right (by
            have hm := Submodule.finrank_mono (le_sup_right : (Q.line b).1 ≤ (Q.line a).1 ⊔ (Q.line b).1)
            rw [(Q.line b).2] at hm ⊢; omega)
        exact hne (h1.trans h2.symm)
      have hle' : Module.finrank F ↥((Q.line a).1 ⊔ (Q.line b).1) ≤ 3 := by
        simpa using Submodule.finrank_le ((Q.line a).1 ⊔ (Q.line b).1)
      rw [Module.finrank_fin_fun]; omega
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Q.line a).1 (Q.line b).1
    rw [hsup, finrank_top, Module.finrank_fin_fun, (Q.line a).2, (Q.line b).2] at h1
    omega⟩

/-- Compatibility of `g` complete quadrilaterals in `PG(2, F)` (Proposition 2(b)(i)–(ii)). -/
structure CompatibleCompleteQuads {g : ℕ} (Q : Fin g → CompleteQuad F) : Prop where
  no_cross_inc : ∀ (i j : Fin g), i ≠ j → ∀ (a : Fin 4) (b c : Fin 4) (hbc : b ≠ c),
    ¬ ((Q j).vertex hbc).1 ≤ ((Q i).line a).1
  no_3_group_col : ∀ (i j k : Fin g), i ≠ j → i ≠ k → j ≠ k →
    ∀ (a1 b1 : Fin 4) (h1 : a1 ≠ b1) (a2 b2 : Fin 4) (h2 : a2 ≠ b2) (a3 b3 : Fin 4) (h3 : a3 ≠ b3),
    ∀ (ℓ : PGHyperplane 2 F),
      ¬ (((Q i).vertex h1).1 ≤ ℓ.1 ∧ ((Q j).vertex h2).1 ≤ ℓ.1 ∧ ((Q k).vertex h3).1 ≤ ℓ.1)

set_option maxHeartbeats 800000 in
/-- Characteristic-free realization of a single `CompleteQuad` by 4 affinely independent points
`v : Fin 4 → (Fin 3 → F)` whose 4 face lines are `Q.line 0..3` and whose 6 edge directions
are the 6 pairwise intersection vertices of `Q` (converse direction of Proposition 2(b)). -/
lemma completeQuad_to_affine_points (Q : CompleteQuad F) :
    ∃ v : Fin 4 → (Fin 3 → F),
      (LinearIndependent F ![v 1 - v 0, v 2 - v 0, v 3 - v 0]) ∧
      (∀ (a b c : Fin 4), a ≠ b → a ≠ c → b ≠ c →
        ∃ d : Fin 4,
          Submodule.span F {v b - v a, v c - v a} = (Q.line d).1) ∧
      (∀ (a b : Fin 4) (hab : a ≠ b), ∃ (c d : Fin 4) (hcd : c ≠ d),
        Submodule.span F {v b - v a} = ((Q.vertex hcd)).1) ∧
      (∀ (c d : Fin 4) (hcd : c ≠ d), ∃ (a b : Fin 4) (hab : a ≠ b),
        Submodule.span F {v b - v a} = ((Q.vertex hcd)).1) := by
  -- Dualize each line `Q.line k` to a nonzero normal vector `f k ∈ Fin 3 → F` with `Q.line k = dotOrth (span {f k})`.
  have hnorm : ∀ k : Fin 4, ∃ f : Fin 3 → F, f ≠ 0 ∧ (Q.line k).1 = dotOrth (Submodule.span F {f}) := by
    intro k
    have hdim : Module.finrank F (dotOrth (Q.line k).1) = 1 := by
      rw [finrank_dotOrth_eq_sub, (Q.line k).2]
    have hne : dotOrth (Q.line k).1 ≠ ⊥ := by intro h; rw [h, finrank_bot] at hdim; omega
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hne with ⟨f, hf_mem, hf_ne⟩
    have heq : dotOrth (Q.line k).1 = Submodule.span F {f} := by
      symm; apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_singleton_le_iff_mem]; exact hf_mem
      · rw [finrank_span_singleton hf_ne, hdim]
    exact ⟨f, hf_ne, by rw [← heq, dotOrth_dotOrth]⟩
  choose f hf_ne hf_orth using hnorm
  -- Any three of `f 0, f 1, f 2, f 3` are linearly independent because `no_3_concurrent` holds!
  have h3li : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c → LinearIndependent F ![f a, f b, f c] := by
    intro a b c hab hac hbc
    rw [Fintype.linearIndependent_iff]
    by_contra hdep
    push Not at hdep
    -- If `f a, f b, f c` are dependent, their span `S` has `finrank ≤ 2`, so `dotOrth S` has `finrank ≥ 1`,
    -- giving a nonzero vector in `Q.line a ⊓ Q.line b ⊓ Q.line c`, contradicting `no_3_concurrent`!
    rcases hdep with ⟨g, hg0, hgnz⟩
    let S := Submodule.span F {f a, f b, f c}
    have hS_lt : Module.finrank F S < 3 := by
      have hnotli : ¬ LinearIndependent F ![f a, f b, f c] := by
        rw [Fintype.linearIndependent_iff]; push Not; exact ⟨g, hg0, hgnz⟩
      have hS_eq : S = Submodule.span F (Set.range ![f a, f b, f c]) := by
        dsimp [S]; congr 1; ext x; simp [Fin.exists_fin_succ]; tauto
      have hle : Module.finrank F S ≤ 3 := by simpa using Submodule.finrank_le S
      by_contra hge
      have h3 : Module.finrank F S = 3 := by omega
      have htop : S = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [h3, Module.finrank_fin_fun])
      rw [hS_eq] at htop
      exact hnotli (linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq htop.symm) (by simp))
    have horth_pos : 0 < Module.finrank F (dotOrth S) := by rw [finrank_dotOrth_eq_sub]; omega
    have horth_ne : dotOrth S ≠ ⊥ := by intro h; rw [h, finrank_bot] at horth_pos; omega
    rcases Submodule.exists_mem_ne_zero_of_ne_bot horth_ne with ⟨w, hw_mem, hw_ne⟩
    have hwa : w ∈ (Q.line a).1 := by
      rw [hf_orth a]; exact dotOrth_antitone (Submodule.span_mono (by simp)) hw_mem
    have hwb : w ∈ (Q.line b).1 := by
      rw [hf_orth b]; exact dotOrth_antitone (Submodule.span_mono (by simp)) hw_mem
    have hwc : w ∈ (Q.line c).1 := by
      rw [hf_orth c]; exact dotOrth_antitone (Submodule.span_mono (by simp)) hw_mem
    have hbot := Q.no_3_concurrent a b c hab hac hbc
    have hw_bot : w ∈ (⊥ : Submodule F (Fin 3 → F)) := hbot ▸ ⟨⟨hwa, hwb⟩, hwc⟩
    exact hw_ne hw_bot
  -- Express `f 3 = c0 • f 0 + c1 • f 1 + c2 • f 2` in the basis `![f 0, f 1, f 2]`
  have hli012 := h3li 0 1 2 (by decide) (by decide) (by decide)
  have hspan012 : Submodule.span F (Set.range ![f 0, f 1, f 2]) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli012, Fintype.card_fin, Module.finrank_fin_fun]
  let b012 : Module.Basis (Fin 3) F (Fin 3 → F) := Module.Basis.mk hli012 (le_of_eq hspan012.symm)
  let c : Fin 3 → F := b012.repr (f 3)
  have hc : ∑ k : Fin 3, c k • ![f 0, f 1, f 2] k = f 3 := by
    simpa [c, b012] using b012.sum_repr (f 3)
  -- Every `c k ≠ 0` (otherwise `f 3` lies in the span of two of `f 0, f 1, f 2`, contradicting `h3li`)
  have hc_ne : ∀ k : Fin 3, c k ≠ 0 := by
    intro k hk0
    fin_cases k
    · change c 0 = 0 at hk0
      have hli := h3li 1 2 3 (by decide) (by decide) (by decide)
      have h0 := (Fintype.linearIndependent_iff.mp hli) ![c 1, c 2, -1] (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc ⊢
        rw [hk0, zero_smul, zero_add] at hc; rw [← hc]; module)
      have := h0 2; simp at this
    · change c 1 = 0 at hk0
      have hli := h3li 0 2 3 (by decide) (by decide) (by decide)
      have h0 := (Fintype.linearIndependent_iff.mp hli) ![c 0, c 2, -1] (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc ⊢
        rw [hk0, zero_smul, add_zero] at hc; rw [← hc]; module)
      have := h0 2; simp at this
    · change c 2 = 0 at hk0
      have hli := h3li 0 1 3 (by decide) (by decide) (by decide)
      have h0 := (Fintype.linearIndependent_iff.mp hli) ![c 0, c 1, -1] (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc ⊢
        rw [hk0, zero_smul, add_zero] at hc; rw [← hc]; module)
      have := h0 2; simp at this
  -- Rescaled normals `f' 0 = c 0 • f 0`, `f' 1 = c 1 • f 1`, `f' 2 = c 2 • f 2`, `f' 3 = -f 3`,
  -- so `f' 0 + f' 1 + f' 2 + f' 3 = 0` and `Q.line k = dotOrth (span {f' k})`!
  let f' : Fin 4 → (Fin 3 → F) := ![c 0 • f 0, c 1 • f 1, c 2 • f 2, -(f 3)]
  have hf'_sum : f' 0 + f' 1 + f' 2 + f' 3 = 0 := by
    simp only [f', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
    rw [hc]; abel
  have hf'_orth : ∀ k : Fin 4, (Q.line k).1 = dotOrth (Submodule.span F {f' k}) := by
    intro k
    rw [hf_orth k]
    congr 1
    fin_cases k
    · exact (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (hc_ne 0)) (f 0)).symm
    · exact (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (hc_ne 1)) (f 1)).symm
    · exact (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (hc_ne 2)) (f 2)).symm
    · have hneg : -(f 3) = (-1 : F) • f 3 := by module
      change Submodule.span F {f 3} = Submodule.span F {-(f 3)}
      rw [hneg]
      exact (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)) (f 3)).symm
  -- Form invertible `3 × 3` matrix `M` whose rows are `f' 0, f' 1, f' 2`; let `v_0, v_1, v_2` be columns of `M⁻¹` and `v_3 = 0`!
  let M : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i j => f' ⟨i.1, by omega⟩ j
  have hM_ker : LinearMap.ker Mᵀ.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at hu
    have hcomb : ∑ i : Fin 3, (u i * c i) • f ⟨i.1, by omega⟩ = 0 := by
      ext t
      have ht := congrFun hu t
      simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply, Pi.zero_apply] at ht
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← ht]
      refine Finset.sum_congr rfl fun i _ => ?_
      fin_cases i <;> simp [f', mul_assoc]
    have h0 := (Fintype.linearIndependent_iff.mp hli012) (fun i => u i * c i) (by
      simpa [Fin.sum_univ_three] using hcomb)
    ext i
    have hi := h0 i
    simp only [mul_eq_zero] at hi
    exact hi.resolve_right (hc_ne i)
  have hM_unit : IsUnit M := by
    have hinj : Function.Injective Mᵀ.mulVecLin := LinearMap.ker_eq_bot.mp hM_ker
    have hbij : Function.Bijective Mᵀ.mulVecLin := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let eqv := LinearEquiv.ofBijective Mᵀ.mulVecLin hbij
    let B := LinearMap.toMatrix' eqv.symm.toLinearMap
    have hAB : Mᵀ * B = 1 := by
      apply Matrix.toLin'.injective; refine LinearMap.ext fun w => ?_
      simp only [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply,
        B, Matrix.toLin'_toMatrix']
      exact eqv.apply_symm_apply w
    have hBA : B * Mᵀ = 1 := by
      apply Matrix.toLin'.injective; refine LinearMap.ext fun w => ?_
      simp only [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply,
        B, Matrix.toLin'_toMatrix']
      exact eqv.symm_apply_apply w
    have hdetT : IsUnit Mᵀ.det := (Matrix.isUnit_iff_isUnit_det Mᵀ).mp ⟨⟨Mᵀ, B, hAB, hBA⟩, rfl⟩
    rw [Matrix.det_transpose] at hdetT
    exact (Matrix.isUnit_iff_isUnit_det M).mpr hdetT
  rcases hM_unit with ⟨U, hU⟩
  let V : Matrix (Fin 3) (Fin 3) F := U.inv
  have hMV : M * V = 1 := by rw [← hU]; exact U.val_inv
  -- Dual basis vectors `v 0, v 1, v 2` = columns of `V`, and `v 3 = 0`!
  -- Wait: put `v 0 = 0`, `v 1 = col 0 of V`, `v 2 = col 1 of V`, `v 3 = col 2 of V` so `v 1 - v 0, v 2 - v 0, v 3 - v 0` are literally the columns of `V`!
  let colV : Fin 3 → (Fin 3 → F) := fun j t => V t j
  let v : Fin 4 → (Fin 3 → F) := ![0, colV 0, colV 1, colV 2]
  have hdot_dual : ∀ (i j : Fin 3), f' ⟨i.1, by omega⟩ ⬝ᵥ colV j = if i = j then 1 else 0 := by
    intro i j
    have h := congrFun (congrFun hMV i) j
    simpa [Matrix.mul_apply, M, colV, dotProduct, Matrix.one_apply] using h
  have hdot_f3 : ∀ j : Fin 3, f' 3 ⬝ᵥ colV j = -1 := by
    intro j
    have h0 : (f' 0 + f' 1 + f' 2 + f' 3) ⬝ᵥ colV j = 0 := by rw [hf'_sum, zero_dotProduct]
    simp only [add_dotProduct] at h0
    have hd0 := hdot_dual 0 j
    have hd1 := hdot_dual 1 j
    have hd2 := hdot_dual 2 j
    fin_cases j <;> simp_all <;> linear_combination h0
  -- Helper: `w ∈ (Q.line k).1 ↔ f' k ⬝ᵥ w = 0`
  have hmem_line : ∀ (k : Fin 4) (w : Fin 3 → F), w ∈ (Q.line k).1 ↔ f' k ⬝ᵥ w = 0 := by
    intro k w
    rw [hf'_orth k, dotOrth_span_singleton, LinearMap.mem_ker]
    rfl
  -- Linear independence of `colV 0, colV 1, colV 2`
  have hcolV_li : LinearIndependent F colV := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    intro i
    have h0 : f' ⟨i.1, by omega⟩ ⬝ᵥ (∑ j : Fin 3, g j • colV j) = 0 := by rw [hg, dotProduct_zero]
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, hdot_dual, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
    exact h0
  have hli_v : LinearIndependent F ![v 1 - v 0, v 2 - v 0, v 3 - v 0] := by
    have heq : ![v 1 - v 0, v 2 - v 0, v 3 - v 0] = colV := by
      ext i t; fin_cases i <;> simp [v]
    rw [heq]; exact hcolV_li
  -- Helper: every `v b - v a` (`a ≠ b`) is nonzero and lies in the exact intersection of two lines of `Q`!
  have hdiff_ne0 : ∀ (a b : Fin 4), a ≠ b → v b - v a ≠ 0 := by
    intro a b hab h0
    have hsub : v b = v a := sub_eq_zero.mp h0
    fin_cases a <;> fin_cases b <;> first
      | exact absurd rfl hab
      | (have h1 := hcolV_li.ne_zero 0; simp [v] at hsub; exact h1 hsub.symm)
      | (have h1 := hcolV_li.ne_zero 0; simp [v] at hsub; exact h1 hsub)
      | (have h1 := hcolV_li.ne_zero 1; simp [v] at hsub; exact h1 hsub.symm)
      | (have h1 := hcolV_li.ne_zero 1; simp [v] at hsub; exact h1 hsub)
      | (have h1 := hcolV_li.ne_zero 2; simp [v] at hsub; exact h1 hsub.symm)
      | (have h1 := hcolV_li.ne_zero 2; simp [v] at hsub; exact h1 hsub)
      | (have h1 := hcolV_li.injective hsub; revert h1; decide)
  -- Explicit table matching each unordered pair `{a, b}` of points to the complementary pair `{c, d}` of lines!
  -- Recall: `v 0 = 0`, `v 1 = colV 0`, `v 2 = colV 1`, `v 3 = colV 2`:
  --   `v 1 - v 0 = colV 0` ⊥ `f' 1, f' 2` (lines 1, 2)
  --   `v 2 - v 0 = colV 1` ⊥ `f' 0, f' 2` (lines 0, 2)
  --   `v 3 - v 0 = colV 2` ⊥ `f' 0, f' 1` (lines 0, 1)
  --   `v 2 - v 1 = colV 1 - colV 0` ⊥ `f' 2, f' 3` (lines 2, 3)
  --   `v 3 - v 1 = colV 2 - colV 0` ⊥ `f' 1, f' 3` (lines 1, 3)
  --   `v 3 - v 2 = colV 2 - colV 1` ⊥ `f' 0, f' 3` (lines 0, 3)
  have hedge_eq : ∀ (a b c d : Fin 4) (hab : a ≠ b) (hcd : c ≠ d),
      f' c ⬝ᵥ (v b - v a) = 0 → f' d ⬝ᵥ (v b - v a) = 0 →
      Submodule.span F {v b - v a} = (Q.vertex hcd).1 := by
    intro a b c d hab hcd hc0 hd0
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨(hmem_line c _).mpr hc0, (hmem_line d _).mpr hd0⟩
    · rw [finrank_span_singleton (hdiff_ne0 a b hab), (Q.vertex hcd).2]
  have hface_eq : ∀ (a b c d : Fin 4), a ≠ b → a ≠ c → b ≠ c →
      f' d ⬝ᵥ (v b - v a) = 0 → f' d ⬝ᵥ (v c - v a) = 0 →
      LinearIndependent F ![v b - v a, v c - v a] →
      Submodule.span F {v b - v a, v c - v a} = (Q.line d).1 := by
    intro a b c d _ _ _ h1 h2 hli2
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro w (rfl | rfl)
      · exact (hmem_line d _).mpr h1
      · exact (hmem_line d _).mpr h2
    · have hsp : Submodule.span F {v b - v a, v c - v a} =
          Submodule.span F (Set.range ![v b - v a, v c - v a]) := by
        congr 1; ext x; simp; tauto
      rw [hsp, finrank_span_eq_card hli2, Fintype.card_fin, (Q.line d).2]
  -- Helper: any triple of distinct points among `v 0, v 1, v 2, v 3` is non-collinear
  have h3noncol : ∀ (a b c : Fin 4), a ≠ b → a ≠ c → b ≠ c →
      LinearIndependent F ![v b - v a, v c - v a] := by
    intro a b c hab hac hbc
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    let w : Fin 4 → F := fun k =>
      (if k = b then g 0 else 0) + (if k = c then g 1 else 0) - (if k = a then g 0 + g 1 else 0)
    have hw_sum : ∑ k : Fin 4, w k = 0 := by
      simp only [w, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    have hw_v : ∑ k : Fin 4, w k • v k = 0 := by
      have h1 : ∑ k : Fin 4, w k • v k =
          g 0 • v b + g 1 • v c - (g 0 + g 1) • v a := by
        simp only [w, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [h1]
      calc g 0 • v b + g 1 • v c - (g 0 + g 1) • v a
          = g 0 • (v b - v a) + g 1 • (v c - v a) := by module
        _ = 0 := hg
    have hw_succ : ∀ j : Fin 3, w j.succ = 0 := by
      have hv_succ : ∀ j : Fin 3, v j.succ = colV j := fun j => by fin_cases j <;> rfl
      apply (Fintype.linearIndependent_iff.mp hcolV_li) (fun j => w j.succ)
      rw [Fin.sum_univ_succ] at hw_v
      simpa [v, hv_succ] using hw_v
    have hw_0 : w 0 = 0 := by
      rw [Fin.sum_univ_succ] at hw_sum
      have hrest : ∑ j : Fin 3, w j.succ = 0 := Finset.sum_eq_zero fun j _ => hw_succ j
      rw [hrest, add_zero] at hw_sum
      exact hw_sum
    have hw_all : ∀ k : Fin 4, w k = 0 := Fin.cases hw_0 hw_succ
    intro idx; fin_cases idx
    · have := hw_all b; simp [w, hab.symm, hbc] at this; exact this
    · have := hw_all c; simp [w, hac.symm, hbc.symm] at this; exact this
  have hd0 : ∀ j : Fin 3, f' 0 ⬝ᵥ colV j = if j = 0 then 1 else 0 := fun j => by
    simpa [eq_comm] using hdot_dual 0 j
  have hd1 : ∀ j : Fin 3, f' 1 ⬝ᵥ colV j = if j = 1 then 1 else 0 := fun j => by
    simpa [eq_comm] using hdot_dual 1 j
  have hd2 : ∀ j : Fin 3, f' 2 ⬝ᵥ colV j = if j = 2 then 1 else 0 := fun j => by
    simpa [eq_comm] using hdot_dual 2 j
  refine ⟨v, hli_v, ?_, ?_, ?_⟩
  · -- Face lines match `Q.line 0..3`
    intro a b c hab hac hbc
    -- Pick the unique `m ∈ Fin 4 \ {a, b, c}`: missing `1` -> `d = 0`, missing `2` -> `d = 1`,
    -- missing `3` -> `d = 2`, missing `0` -> `d = 3`!
    have hmem_m : ∃ m : Fin 4, m ≠ a ∧ m ≠ b ∧ m ≠ c := by
      have hne : (Finset.univ \ ({a, b, c} : Finset (Fin 4))).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc] at this
        simp at this
      rcases hne with ⟨m, hm⟩
      exact ⟨m, fun h => (Finset.mem_sdiff.mp hm).2 (by simp [h]),
        fun h => (Finset.mem_sdiff.mp hm).2 (by simp [h]),
        fun h => (Finset.mem_sdiff.mp hm).2 (by simp [h])⟩
    rcases hmem_m with ⟨m, hma, hmb, hmc⟩
    have hdot_pair : ∀ (d : Fin 4) (m₀ : Fin 4),
        ((d = 0 ∧ m₀ = 1) ∨ (d = 1 ∧ m₀ = 2) ∨ (d = 2 ∧ m₀ = 3) ∨ (d = 3 ∧ m₀ = 0)) →
        ∀ x y : Fin 4, x ≠ m₀ → y ≠ m₀ → f' d ⬝ᵥ (v y - v x) = 0 := by
      intro d m₀ hdm x y hx hy
      rw [dotProduct_sub]
      rcases hdm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (fin_cases x <;> fin_cases y <;>
          first | exact absurd rfl hx | exact absurd rfl hy | simp [v, hd0, hd1, hd2, hdot_f3])
    fin_cases m
    · exact ⟨3, hface_eq a b c 3 hab hac hbc
        (hdot_pair 3 0 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) a b hma.symm hmb.symm)
        (hdot_pair 3 0 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) a c hma.symm hmc.symm)
        (h3noncol a b c hab hac hbc)⟩
    · exact ⟨0, hface_eq a b c 0 hab hac hbc
        (hdot_pair 0 1 (Or.inl ⟨rfl, rfl⟩) a b hma.symm hmb.symm)
        (hdot_pair 0 1 (Or.inl ⟨rfl, rfl⟩) a c hma.symm hmc.symm)
        (h3noncol a b c hab hac hbc)⟩
    · exact ⟨1, hface_eq a b c 1 hab hac hbc
        (hdot_pair 1 2 (Or.inr (Or.inl ⟨rfl, rfl⟩)) a b hma.symm hmb.symm)
        (hdot_pair 1 2 (Or.inr (Or.inl ⟨rfl, rfl⟩)) a c hma.symm hmc.symm)
        (h3noncol a b c hab hac hbc)⟩
    · exact ⟨2, hface_eq a b c 2 hab hac hbc
        (hdot_pair 2 3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) a b hma.symm hmb.symm)
        (hdot_pair 2 3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) a c hma.symm hmc.symm)
        (h3noncol a b c hab hac hbc)⟩
  · -- Every edge direction `span {v b - v a}` is a vertex of `Q`
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact ⟨1, 2, by decide, hedge_eq _ _ 1 2 hab (by decide) (by simp [v, dotProduct_sub, hd1]) (by simp [v, dotProduct_sub, hd2])⟩
    · exact ⟨0, 2, by decide, hedge_eq _ _ 0 2 hab (by decide) (by simp [v, dotProduct_sub, hd0]) (by simp [v, dotProduct_sub, hd2])⟩
    · exact ⟨0, 1, by decide, hedge_eq _ _ 0 1 hab (by decide) (by simp [v, dotProduct_sub, hd0]) (by simp [v, dotProduct_sub, hd1])⟩
    · exact ⟨1, 2, by decide, hedge_eq _ _ 1 2 hab (by decide) (by simp [v, dotProduct_sub, hd1]) (by simp [v, dotProduct_sub, hd2])⟩
    · exact absurd rfl hab
    · exact ⟨2, 3, by decide, hedge_eq _ _ 2 3 hab (by decide) (by simp [v, dotProduct_sub, hd2]) (by simp [v, dotProduct_sub, hdot_f3])⟩
    · exact ⟨1, 3, by decide, hedge_eq _ _ 1 3 hab (by decide) (by simp [v, dotProduct_sub, hd1]) (by simp [v, dotProduct_sub, hdot_f3])⟩
    · exact ⟨0, 2, by decide, hedge_eq _ _ 0 2 hab (by decide) (by simp [v, dotProduct_sub, hd0]) (by simp [v, dotProduct_sub, hd2])⟩
    · exact ⟨2, 3, by decide, hedge_eq _ _ 2 3 hab (by decide) (by simp [v, dotProduct_sub, hd2]) (by simp [v, dotProduct_sub, hdot_f3])⟩
    · exact absurd rfl hab
    · exact ⟨0, 3, by decide, hedge_eq _ _ 0 3 hab (by decide) (by simp [v, dotProduct_sub, hd0]) (by simp [v, dotProduct_sub, hdot_f3])⟩
    · exact ⟨0, 1, by decide, hedge_eq _ _ 0 1 hab (by decide) (by simp [v, dotProduct_sub, hd0]) (by simp [v, dotProduct_sub, hd1])⟩
    · exact ⟨1, 3, by decide, hedge_eq _ _ 1 3 hab (by decide) (by simp [v, dotProduct_sub, hd1]) (by simp [v, dotProduct_sub, hdot_f3])⟩
    · exact ⟨0, 3, by decide, hedge_eq _ _ 0 3 hab (by decide) (by simp [v, dotProduct_sub, hd0]) (by simp [v, dotProduct_sub, hdot_f3])⟩
    · exact absurd rfl hab
  · -- Every vertex of `Q` is an edge direction `span {v b - v a}`
    intro c d hcd
    fin_cases c <;> fin_cases d
    · exact absurd rfl hcd
    · exact ⟨0, 3, by decide, hedge_eq 0 3 _ _ (by decide) hcd (by simp [v, dotProduct_sub, hd0]) (by simp [v, dotProduct_sub, hd1])⟩
    · exact ⟨0, 2, by decide, hedge_eq 0 2 _ _ (by decide) hcd (by simp [v, dotProduct_sub, hd0]) (by simp [v, dotProduct_sub, hd2])⟩
    · exact ⟨2, 3, by decide, hedge_eq 2 3 _ _ (by decide) hcd (by simp [v, dotProduct_sub, hd0]) (by simp [v, dotProduct_sub, hdot_f3])⟩
    · exact ⟨0, 3, by decide, hedge_eq 0 3 _ _ (by decide) hcd (by simp [v, dotProduct_sub, hd1]) (by simp [v, dotProduct_sub, hd0])⟩
    · exact absurd rfl hcd
    · exact ⟨0, 1, by decide, hedge_eq 0 1 _ _ (by decide) hcd (by simp [v, dotProduct_sub, hd1]) (by simp [v, dotProduct_sub, hd2])⟩
    · exact ⟨1, 3, by decide, hedge_eq 1 3 _ _ (by decide) hcd (by simp [v, dotProduct_sub, hd1]) (by simp [v, dotProduct_sub, hdot_f3])⟩
    · exact ⟨0, 2, by decide, hedge_eq 0 2 _ _ (by decide) hcd (by simp [v, dotProduct_sub, hd2]) (by simp [v, dotProduct_sub, hd0])⟩
    · exact ⟨0, 1, by decide, hedge_eq 0 1 _ _ (by decide) hcd (by simp [v, dotProduct_sub, hd2]) (by simp [v, dotProduct_sub, hd1])⟩
    · exact absurd rfl hcd
    · exact ⟨1, 2, by decide, hedge_eq 1 2 _ _ (by decide) hcd (by simp [v, dotProduct_sub, hd2]) (by simp [v, dotProduct_sub, hdot_f3])⟩
    · exact ⟨2, 3, by decide, hedge_eq 2 3 _ _ (by decide) hcd (by simp [v, dotProduct_sub, hdot_f3]) (by simp [v, dotProduct_sub, hd0])⟩
    · exact ⟨1, 3, by decide, hedge_eq 1 3 _ _ (by decide) hcd (by simp [v, dotProduct_sub, hdot_f3]) (by simp [v, dotProduct_sub, hd1])⟩
    · exact ⟨1, 2, by decide, hedge_eq 1 2 _ _ (by decide) hcd (by simp [v, dotProduct_sub, hdot_f3]) (by simp [v, dotProduct_sub, hd2])⟩
    · exact absurd rfl hcd

set_option maxHeartbeats 800000 in
/-- **Proposition 2(b)** (Complete-quadrilateral duality for `r = 4`, `g ≥ 2`):
A `(4g, 4, 3, 1)` MR-LRC over `F` exists if and only if `PG(2, F)` contains `g` compatible
complete quadrilaterals. -/
theorem prop2b_complete_quad_duality {g : ℕ} (hg : 2 ≤ g) :
    (∃ (L : Fin g → Matrix (Fin 1) (Fin 4) F) (G : Fin g → Matrix (Fin 3) (Fin 4) F),
      IsMRLRC L G) ↔
    (∃ Q : Fin g → CompleteQuad F, CompatibleCompleteQuads Q) := by
  constructor
  · -- Forward: MR-LRC -> scale to all-ones -> `LocalElimGeom v` -> 4 face lines per group!
    rintro ⟨L, G, hMR⟩
    rcases prop2a_scale_all_ones hg (by omega) (by omega) hMR with ⟨G', hMR'⟩
    let v : Fin g → Fin 4 → (Fin 3 → F) := fun i j t => G' i t j
    have hgeom : LocalElimGeom v := (prop2a_local_elim_iff hg (by omega) (by omega) v).mp hMR'
    -- For each group `i`, the 4 face lines are the faces opposite to vertex `k ∈ Fin 4`:
    --   k = 0: face {1, 2, 3}, k = 1: face {0, 2, 3}, k = 2: face {0, 1, 3}, k = 3: face {0, 1, 2}
    have hface_dim : ∀ (i : Fin g) (a b c : Fin 4), a ≠ b → a ≠ c → b ≠ c →
        Module.finrank F (faceLine v i a b c) = 2 := by
      intro i a b c hab hac hbc
      have hli := hgeom.no_3_collinear i a b c hab hac hbc
      have hsp : faceLine v i a b c = Submodule.span F (Set.range ![v i b - v i a, v i c - v i a]) := by
        dsimp [faceLine]; congr 1; ext x; simp; tauto
      rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]
    let mkFace : Fin g → Fin 4 → PGHyperplane 2 F := fun i k =>
      match k with
      | 0 => ⟨faceLine v i 1 2 3, hface_dim i 1 2 3 (by decide) (by decide) (by decide)⟩
      | 1 => ⟨faceLine v i 0 2 3, hface_dim i 0 2 3 (by decide) (by decide) (by decide)⟩
      | 2 => ⟨faceLine v i 0 1 3, hface_dim i 0 1 3 (by decide) (by decide) (by decide)⟩
      | 3 => ⟨faceLine v i 0 1 2, hface_dim i 0 1 2 (by decide) (by decide) (by decide)⟩
    -- Helper: basis `e1 = v i 1 - v i 0, e2 = v i 2 - v i 0, e3 = v i 3 - v i 0` of `Fin 3 → F`
    -- In these coordinates, the 4 face lines are `{c1 + c2 + c3 = 0}`, `{c1 = 0}`, `{c2 = 0}`, `{c3 = 0}`!
    have hno3 : ∀ (i : Fin g) (a b c : Fin 4), a ≠ b → a ≠ c → b ≠ c →
        (mkFace i a).1 ⊓ (mkFace i b).1 ⊓ (mkFace i c).1 = ⊥ := by
      intro i a b c hab hac hbc
      have hli := hgeom.no_4_coplanar i 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      let e1 := v i 1 - v i 0
      let e2 := v i 2 - v i 0
      let e3 := v i 3 - v i 0
      have hmem0 : ∀ x, x ∈ (mkFace i 0).1 → ∃ α β : F, x = α • (e2 - e1) + β • (e3 - e1) := by
        intro x hx; dsimp only [mkFace, faceLine] at hx; rw [Submodule.mem_span_pair] at hx
        rcases hx with ⟨α, β, rfl⟩
        refine ⟨α, β, ?_⟩
        have h1 : v i 2 - v i 1 = e2 - e1 := by dsimp [e1, e2]; abel
        have h2 : v i 3 - v i 1 = e3 - e1 := by dsimp [e1, e3]; abel
        rw [h1, h2]
      have hmem1 : ∀ x, x ∈ (mkFace i 1).1 → ∃ α β : F, x = α • e2 + β • e3 := by
        intro x hx; dsimp only [mkFace, faceLine] at hx; rw [Submodule.mem_span_pair] at hx
        rcases hx with ⟨α, β, rfl⟩; exact ⟨α, β, rfl⟩
      have hmem2 : ∀ x, x ∈ (mkFace i 2).1 → ∃ α β : F, x = α • e1 + β • e3 := by
        intro x hx; dsimp only [mkFace, faceLine] at hx; rw [Submodule.mem_span_pair] at hx
        rcases hx with ⟨α, β, rfl⟩; exact ⟨α, β, rfl⟩
      have hmem3 : ∀ x, x ∈ (mkFace i 3).1 → ∃ α β : F, x = α • e1 + β • e2 := by
        intro x hx; dsimp only [mkFace, faceLine] at hx; rw [Submodule.mem_span_pair] at hx
        rcases hx with ⟨α, β, rfl⟩; exact ⟨α, β, rfl⟩
      -- Any vector in 3 of these 4 subspaces has all 3 basis coordinates 0!
      have huniq : ∀ α₁ α₂ α₃ : F, α₁ • e1 + α₂ • e2 + α₃ • e3 = 0 → α₁ = 0 ∧ α₂ = 0 ∧ α₃ = 0 := by
        intro α₁ α₂ α₃ h0
        have h := (Fintype.linearIndependent_iff.mp hli) ![α₁, α₂, α₃] (by
          simpa [Fin.sum_univ_three, add_assoc, e1, e2, e3] using h0)
        exact ⟨h 0, h 1, h 2⟩
      rw [Submodule.eq_bot_iff]
      intro x hx
      have hxa : x ∈ (mkFace i a).1 := hx.1.1
      have hxb : x ∈ (mkFace i b).1 := hx.1.2
      have hxc : x ∈ (mkFace i c).1 := hx.2
      -- Extract the 4 cases of `{a, b, c}` (which 3 of `0, 1, 2, 3` are chosen)
      have h012 : x ∈ (mkFace i 0).1 → x ∈ (mkFace i 1).1 → x ∈ (mkFace i 2).1 → x = 0 := by
        intro h0 h1 h2
        rcases hmem0 x h0 with ⟨α0, β0, hx0⟩
        rcases hmem1 x h1 with ⟨α1, β1, hx1⟩
        rcases hmem2 x h2 with ⟨α2, β2, hx2⟩
        have h12 := huniq (-α2) α1 (β1 - β2) (by
          have : (α1 • e2 + β1 • e3) - (α2 • e1 + β2 • e3) = 0 := by rw [← hx1, ← hx2, sub_self]
          calc (-α2) • e1 + α1 • e2 + (β1 - β2) • e3 = (α1 • e2 + β1 • e3) - (α2 • e1 + β2 • e3) := by module
            _ = 0 := this)
        have h01 := huniq (-(α0 + β0)) (α0 - α1) (β0 - β1) (by
          have : (α0 • (e2 - e1) + β0 • (e3 - e1)) - (α1 • e2 + β1 • e3) = 0 := by rw [← hx0, ← hx1, sub_self]
          calc (-(α0 + β0)) • e1 + (α0 - α1) • e2 + (β0 - β1) • e3 =
              (α0 • (e2 - e1) + β0 • (e3 - e1)) - (α1 • e2 + β1 • e3) := by module
            _ = 0 := this)
        have hα1 : α1 = 0 := h12.2.1
        have hβ1 : β1 = 0 := by linear_combination -h01.1 - h01.2.1 - h01.2.2 - hα1
        rw [hx1, hα1, hβ1, zero_smul, zero_smul, add_zero]
      have h013 : x ∈ (mkFace i 0).1 → x ∈ (mkFace i 1).1 → x ∈ (mkFace i 3).1 → x = 0 := by
        intro h0 h1 h3
        rcases hmem0 x h0 with ⟨α0, β0, hx0⟩
        rcases hmem1 x h1 with ⟨α1, β1, hx1⟩
        rcases hmem3 x h3 with ⟨α3, β3, hx3⟩
        have h13 := huniq (-α3) (α1 - β3) β1 (by
          have : (α1 • e2 + β1 • e3) - (α3 • e1 + β3 • e2) = 0 := by rw [← hx1, ← hx3, sub_self]
          calc (-α3) • e1 + (α1 - β3) • e2 + β1 • e3 = (α1 • e2 + β1 • e3) - (α3 • e1 + β3 • e2) := by module
            _ = 0 := this)
        have h01 := huniq (-(α0 + β0)) (α0 - α1) (β0 - β1) (by
          have : (α0 • (e2 - e1) + β0 • (e3 - e1)) - (α1 • e2 + β1 • e3) = 0 := by rw [← hx0, ← hx1, sub_self]
          calc (-(α0 + β0)) • e1 + (α0 - α1) • e2 + (β0 - β1) • e3 =
              (α0 • (e2 - e1) + β0 • (e3 - e1)) - (α1 • e2 + β1 • e3) := by module
            _ = 0 := this)
        have hβ1 : β1 = 0 := h13.2.2
        have hα1 : α1 = 0 := by linear_combination -h01.1 - h01.2.1 - h01.2.2 - hβ1
        rw [hx1, hα1, hβ1, zero_smul, zero_smul, add_zero]
      have h023 : x ∈ (mkFace i 0).1 → x ∈ (mkFace i 2).1 → x ∈ (mkFace i 3).1 → x = 0 := by
        intro h0 h2 h3
        rcases hmem0 x h0 with ⟨α0, β0, hx0⟩
        rcases hmem2 x h2 with ⟨α2, β2, hx2⟩
        rcases hmem3 x h3 with ⟨α3, β3, hx3⟩
        have h23 := huniq (α2 - α3) (-β3) β2 (by
          have : (α2 • e1 + β2 • e3) - (α3 • e1 + β3 • e2) = 0 := by rw [← hx2, ← hx3, sub_self]
          calc (α2 - α3) • e1 + (-β3) • e2 + β2 • e3 = (α2 • e1 + β2 • e3) - (α3 • e1 + β3 • e2) := by module
            _ = 0 := this)
        have h02 := huniq (-(α0 + β0) - α2) α0 (β0 - β2) (by
          have : (α0 • (e2 - e1) + β0 • (e3 - e1)) - (α2 • e1 + β2 • e3) = 0 := by rw [← hx0, ← hx2, sub_self]
          calc (-(α0 + β0) - α2) • e1 + α0 • e2 + (β0 - β2) • e3 =
              (α0 • (e2 - e1) + β0 • (e3 - e1)) - (α2 • e1 + β2 • e3) := by module
            _ = 0 := this)
        have hβ2 : β2 = 0 := h23.2.2
        have hα2 : α2 = 0 := by linear_combination -h02.1 - h02.2.1 - h02.2.2 - hβ2
        rw [hx2, hα2, hβ2, zero_smul, zero_smul, add_zero]
      have h123 : x ∈ (mkFace i 1).1 → x ∈ (mkFace i 2).1 → x ∈ (mkFace i 3).1 → x = 0 := by
        intro h1 h2 h3
        rcases hmem1 x h1 with ⟨α1, β1, hx1⟩
        rcases hmem2 x h2 with ⟨α2, β2, hx2⟩
        rcases hmem3 x h3 with ⟨α3, β3, hx3⟩
        have h12 := huniq (-α2) α1 (β1 - β2) (by
          have : (α1 • e2 + β1 • e3) - (α2 • e1 + β2 • e3) = 0 := by rw [← hx1, ← hx2, sub_self]
          calc (-α2) • e1 + α1 • e2 + (β1 - β2) • e3 = (α1 • e2 + β1 • e3) - (α2 • e1 + β2 • e3) := by module
            _ = 0 := this)
        have h13 := huniq (-α3) (α1 - β3) β1 (by
          have : (α1 • e2 + β1 • e3) - (α3 • e1 + β3 • e2) = 0 := by rw [← hx1, ← hx3, sub_self]
          calc (-α3) • e1 + (α1 - β3) • e2 + β1 • e3 = (α1 • e2 + β1 • e3) - (α3 • e1 + β3 • e2) := by module
            _ = 0 := this)
        rw [hx1, h12.2.1, h13.2.2, zero_smul, zero_smul, add_zero]
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first
        | exact absurd rfl hab
        | exact absurd rfl hac
        | exact absurd rfl hbc
        | exact h012 hxa hxb hxc | exact h012 hxa hxc hxb | exact h012 hxb hxa hxc
        | exact h012 hxb hxc hxa | exact h012 hxc hxa hxb | exact h012 hxc hxb hxa
        | exact h013 hxa hxb hxc | exact h013 hxa hxc hxb | exact h013 hxb hxa hxc
        | exact h013 hxb hxc hxa | exact h013 hxc hxa hxb | exact h013 hxc hxb hxa
        | exact h023 hxa hxb hxc | exact h023 hxa hxc hxb | exact h023 hxb hxa hxc
        | exact h023 hxb hxc hxa | exact h023 hxc hxa hxb | exact h023 hxc hxb hxa
        | exact h123 hxa hxb hxc | exact h123 hxa hxc hxb | exact h123 hxb hxa hxc
        | exact h123 hxb hxc hxa | exact h123 hxc hxa hxb | exact h123 hxc hxb hxa
    let Q : Fin g → CompleteQuad F := fun i => ⟨mkFace i, hno3 i⟩
    -- Every vertex `(Q i).vertex hbc` equals `edgeDir v i u w` for the two complementary indices `{u, w} = Fin 4 \ {b, c}`!
    have hvertex_eq : ∀ (i : Fin g) (b c : Fin 4) (hbc : b ≠ c),
        ∃ u w : Fin 4, u ≠ w ∧ ((Q i).vertex hbc).1 = edgeDir v i u w := by
      intro i b c hbc
      have hmk : ∀ (u w : Fin 4), u ≠ w → v i w - v i u ∈ (mkFace i b).1 → v i w - v i u ∈ (mkFace i c).1 →
          ((Q i).vertex hbc).1 = edgeDir v i u w := by
        intro u w huw hmb hmc
        symm; apply Submodule.eq_of_le_of_finrank_eq
        · rw [edgeDir, Submodule.span_singleton_le_iff_mem]; exact ⟨hmb, hmc⟩
        · rw [edgeDir, finrank_span_singleton (edgeDir_ne_zero (by omega) hgeom i huw), ((Q i).vertex hbc).2]
      have hspan_mem_sub : ∀ (a b c : Fin 4), v i c - v i b ∈ faceLine v i a b c := by
        intro a b c
        have : v i c - v i b = (v i c - v i a) - (v i b - v i a) := by abel
        rw [this]
        exact Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
      have hmem_face : ∀ (k u w : Fin 4), u < w → u ≠ k → w ≠ k → v i w - v i u ∈ (mkFace i k).1 := by
        intro k u w huw huk hwk
        fin_cases k
        · dsimp only [mkFace]
          fin_cases u <;> fin_cases w <;>
            first
            | exact absurd rfl huk
            | exact absurd rfl hwk
            | exact absurd huw (by decide)
            | exact hspan_mem_sub 1 2 3
            | exact Submodule.subset_span (by simp)
        · dsimp only [mkFace]
          fin_cases u <;> fin_cases w <;>
            first
            | exact absurd rfl huk
            | exact absurd rfl hwk
            | exact absurd huw (by decide)
            | exact hspan_mem_sub 0 2 3
            | exact Submodule.subset_span (by simp)
        · dsimp only [mkFace]
          fin_cases u <;> fin_cases w <;>
            first
            | exact absurd rfl huk
            | exact absurd rfl hwk
            | exact absurd huw (by decide)
            | exact hspan_mem_sub 0 1 3
            | exact Submodule.subset_span (by simp)
        · dsimp only [mkFace]
          fin_cases u <;> fin_cases w <;>
            first
            | exact absurd rfl huk
            | exact absurd rfl hwk
            | exact absurd huw (by decide)
            | exact hspan_mem_sub 0 1 2
            | exact Submodule.subset_span (by simp)
      fin_cases b <;> fin_cases c
      · exact absurd rfl hbc
      · exact ⟨2, 3, by decide, hmk 2 3 (by decide) (hmem_face 0 2 3 (by decide) (by decide) (by decide)) (hmem_face 1 2 3 (by decide) (by decide) (by decide))⟩
      · exact ⟨1, 3, by decide, hmk 1 3 (by decide) (hmem_face 0 1 3 (by decide) (by decide) (by decide)) (hmem_face 2 1 3 (by decide) (by decide) (by decide))⟩
      · exact ⟨1, 2, by decide, hmk 1 2 (by decide) (hmem_face 0 1 2 (by decide) (by decide) (by decide)) (hmem_face 3 1 2 (by decide) (by decide) (by decide))⟩
      · exact ⟨2, 3, by decide, hmk 2 3 (by decide) (hmem_face 1 2 3 (by decide) (by decide) (by decide)) (hmem_face 0 2 3 (by decide) (by decide) (by decide))⟩
      · exact absurd rfl hbc
      · exact ⟨0, 3, by decide, hmk 0 3 (by decide) (hmem_face 1 0 3 (by decide) (by decide) (by decide)) (hmem_face 2 0 3 (by decide) (by decide) (by decide))⟩
      · exact ⟨0, 2, by decide, hmk 0 2 (by decide) (hmem_face 1 0 2 (by decide) (by decide) (by decide)) (hmem_face 3 0 2 (by decide) (by decide) (by decide))⟩
      · exact ⟨1, 3, by decide, hmk 1 3 (by decide) (hmem_face 2 1 3 (by decide) (by decide) (by decide)) (hmem_face 0 1 3 (by decide) (by decide) (by decide))⟩
      · exact ⟨0, 3, by decide, hmk 0 3 (by decide) (hmem_face 2 0 3 (by decide) (by decide) (by decide)) (hmem_face 1 0 3 (by decide) (by decide) (by decide))⟩
      · exact absurd rfl hbc
      · exact ⟨0, 1, by decide, hmk 0 1 (by decide) (hmem_face 2 0 1 (by decide) (by decide) (by decide)) (hmem_face 3 0 1 (by decide) (by decide) (by decide))⟩
      · exact ⟨1, 2, by decide, hmk 1 2 (by decide) (hmem_face 3 1 2 (by decide) (by decide) (by decide)) (hmem_face 0 1 2 (by decide) (by decide) (by decide))⟩
      · exact ⟨0, 2, by decide, hmk 0 2 (by decide) (hmem_face 3 0 2 (by decide) (by decide) (by decide)) (hmem_face 1 0 2 (by decide) (by decide) (by decide))⟩
      · exact ⟨0, 1, by decide, hmk 0 1 (by decide) (hmem_face 3 0 1 (by decide) (by decide) (by decide)) (hmem_face 2 0 1 (by decide) (by decide) (by decide))⟩
      · exact absurd rfl hbc
    refine ⟨Q, ?_, ?_⟩
    · -- `no_cross_inc`
      intro i j hij a b c hbc hle
      rcases hvertex_eq j b c hbc with ⟨u', w', huw', hv_eq⟩
      rw [hv_eq] at hle
      have hmem : v j w' - v j u' ∈ (mkFace i a).1 := hle (Submodule.subset_span (Set.mem_singleton _))
      have hcheck : ∀ (x y z : Fin 4), x ≠ y → x ≠ z → y ≠ z →
          v j w' - v j u' ∈ faceLine v i x y z → False := by
        intro x y z hxy hxz hyz hm
        rw [faceLine, Submodule.mem_span_pair] at hm
        rcases hm with ⟨α, β, hαβ⟩
        have hli := hgeom.face_avoids_other i j hij x y z hxy hxz hyz u' w' huw'
        have h0 := (Fintype.linearIndependent_iff.mp hli) ![α, β, -1] (by
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          rw [hαβ]; module)
        have := h0 2; simp at this
      fin_cases a
      · exact hcheck 1 2 3 (by decide) (by decide) (by decide) hmem
      · exact hcheck 0 2 3 (by decide) (by decide) (by decide) hmem
      · exact hcheck 0 1 3 (by decide) (by decide) (by decide) hmem
      · exact hcheck 0 1 2 (by decide) (by decide) (by decide) hmem
    · -- `no_3_group_col`
      intro i j k hij hik hjk a1 b1 h1 a2 b2 h2 a3 b3 h3 ℓ ⟨hl1, hl2, hl3⟩
      rcases hvertex_eq i a1 b1 h1 with ⟨u1, w1, huw1, hv1⟩
      rcases hvertex_eq j a2 b2 h2 with ⟨u2, w2, huw2, hv2⟩
      rcases hvertex_eq k a3 b3 h3 with ⟨u3, w3, huw3, hv3⟩
      rw [hv1] at hl1; rw [hv2] at hl2; rw [hv3] at hl3
      have hli := hgeom.no_3_group_collinear i j k hij hik hjk u1 w1 u2 w2 u3 w3 huw1 huw2 huw3
      have hsp_le : Submodule.span F (Set.range ![v i w1 - v i u1, v j w2 - v j u2, v k w3 - v k u3]) ≤ ℓ.1 := by
        rw [Submodule.span_le]
        rintro _ ⟨idx, rfl⟩
        fin_cases idx
        · exact hl1 (Submodule.subset_span (Set.mem_singleton _))
        · exact hl2 (Submodule.subset_span (Set.mem_singleton _))
        · exact hl3 (Submodule.subset_span (Set.mem_singleton _))
      have hdim := Submodule.finrank_mono hsp_le
      rw [finrank_span_eq_card hli, Fintype.card_fin, ℓ.2] at hdim
      omega
  · -- Converse: `CompatibleCompleteQuads Q` -> `completeQuad_to_affine_points` -> `LocalElimGeom v` -> MR-LRC!
    rintro ⟨Q, hcompat⟩
    choose v hv_li hv_face hv_edge hv_vert using fun i => completeQuad_to_affine_points (Q i)
    refine ⟨allOnesLocal g 4, fun i => Matrix.of fun t j => v i j t, ?_⟩
    apply (prop2a_local_elim_iff hg (by omega) (by omega) v).mpr
    -- Helper: any 4 distinct elements of `Fin 4` give linearly independent differences `v i w - v i u, ...`
    have h4li : ∀ (i : Fin g) (u w z t : Fin 4),
        u ≠ w → u ≠ z → u ≠ t → w ≠ z → w ≠ t → z ≠ t →
        LinearIndependent F ![v i w - v i u, v i z - v i u, v i t - v i u] := by
      intro i u w z t huw huz hut hwz hwt hzt
      rw [Fintype.linearIndependent_iff]
      intro c hc
      -- Express `c 0 (v i w - v i u) + c 1 (v i z - v i u) + c 2 (v i t - v i u)` in terms of `v i 1 - v i 0, v i 2 - v i 0, v i 3 - v i 0`!
      have h0 := (Fintype.linearIndependent_iff.mp (hv_li i))
      -- Actually: `{u, w, z, t} = Fin 4`, so `span {v i w - v i u, v i z - v i u, v i t - v i u} = span {v i 1 - v i 0, v i 2 - v i 0, v i 3 - v i 0} = ⊤`!
      have hspan_top : Submodule.span F (Set.range ![v i w - v i u, v i z - v i u, v i t - v i u]) = ⊤ := by
        have htop0 : Submodule.span F (Set.range ![v i 1 - v i 0, v i 2 - v i 0, v i 3 - v i 0]) = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [finrank_span_eq_card (hv_li i), Fintype.card_fin, Module.finrank_fin_fun]
        rw [eq_top_iff, ← htop0, Submodule.span_le]
        rintro _ ⟨idx, rfl⟩
        -- Every `v i a - v i b` is in `span {v i w - v i u, v i z - v i u, v i t - v i u}` because `{u, w, z, t} = Fin 4`!
        have hmem_any : ∀ a : Fin 4, v i a - v i u ∈
            Submodule.span F (Set.range ![v i w - v i u, v i z - v i u, v i t - v i u]) := by
          intro a
          have ha : a = u ∨ a = w ∨ a = z ∨ a = t := by
            have h4 : ({u, w, z, t} : Finset (Fin 4)) = Finset.univ := by
              apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
              rw [Finset.card_insert_of_notMem (by simp [huw, huz, hut]),
                Finset.card_insert_of_notMem (by simp [hwz, hwt]), Finset.card_pair hzt,
                Finset.card_univ, Fintype.card_fin]
            have : a ∈ ({u, w, z, t} : Finset (Fin 4)) := h4 ▸ Finset.mem_univ a
            simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this
          rcases ha with rfl | rfl | rfl | rfl
          · rw [sub_self]; exact Submodule.zero_mem _
          · exact Submodule.subset_span ⟨0, rfl⟩
          · exact Submodule.subset_span ⟨1, rfl⟩
          · exact Submodule.subset_span ⟨2, rfl⟩
        have hdiff : ∀ a : Fin 4, v i a - v i 0 = (v i a - v i u) - (v i 0 - v i u) := fun _ => by abel
        fin_cases idx <;> (dsimp; rw [hdiff]; exact Submodule.sub_mem _ (hmem_any _) (hmem_any 0))
      have hli' : LinearIndependent F ![v i w - v i u, v i z - v i u, v i t - v i u] :=
        linearIndependent_of_top_le_span_of_card_eq_finrank (by rw [hspan_top]) (by simp)
      exact (Fintype.linearIndependent_iff.mp hli') c hc
    refine ⟨?_, h4li, ?_, ?_⟩
    · -- `no_3_collinear`
      intro i u w z huw huz hwz
      -- Pick the 4th element `t ∈ Fin 4 \ {u, w, z}` and restrict `h4li`!
      have hne : (Finset.univ \ ({u, w, z} : Finset (Fin 4))).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        rw [Finset.card_insert_of_notMem (by simp [huw, huz]), Finset.card_pair hwz] at this
        simp at this
      rcases hne with ⟨t, ht⟩
      have hut : u ≠ t := fun h => (Finset.mem_sdiff.mp ht).2 (by simp [h])
      have hwt : w ≠ t := fun h => (Finset.mem_sdiff.mp ht).2 (by simp [h])
      have hzt : z ≠ t := fun h => (Finset.mem_sdiff.mp ht).2 (by simp [h])
      have hli := h4li i u w z t huw huz hut hwz hwt hzt
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 := (Fintype.linearIndependent_iff.mp hli) ![c 0, c 1, 0] (by
        simpa [Fin.sum_univ_three, Fin.sum_univ_two] using hc)
      intro idx; fin_cases idx
      · exact h0 0
      · exact h0 1
    · -- `face_avoids_other`
      intro i j hij u w z huw huz hwz u' w' huw'
      rcases hv_face i u w z huw huz hwz with ⟨d, hface_d⟩
      rcases hv_edge j u' w' huw' with ⟨c1, c2, hc12, hedge_c⟩
      have hnotle := hcompat.no_cross_inc i j hij d c1 c2 hc12
      rw [← hface_d, ← hedge_c] at hnotle
      -- `v j w' - v j u' ∉ span {v i w - v i u, v i z - v i u}`, and `v i w - v i u, v i z - v i u` are LI!
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc2 : c 2 = 0 := by
        by_contra hnz
        apply hnotle
        rw [Submodule.span_singleton_le_iff_mem]
        have heq : v j w' - v j u' = (-(c 2)⁻¹ * c 0) • (v i w - v i u) +
            (-(c 2)⁻¹ * c 1) • (v i z - v i u) := by
          have h1 : c 2 • (v j w' - v j u') = -(c 0 • (v i w - v i u) + c 1 • (v i z - v i u)) := by
            simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
            exact eq_neg_of_add_eq_zero_right (by simpa [add_assoc] using hc)
          calc v j w' - v j u' = (c 2)⁻¹ • (c 2 • (v j w' - v j u')) := by
                rw [smul_smul, inv_mul_cancel₀ hnz, one_smul]
            _ = (c 2)⁻¹ • (-(c 0 • (v i w - v i u) + c 1 • (v i z - v i u))) := by rw [h1]
            _ = (-(c 2)⁻¹ * c 0) • (v i w - v i u) + (-(c 2)⁻¹ * c 1) • (v i z - v i u) := by module
        rw [heq]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      -- Now `c 0 • (v i w - v i u) + c 1 • (v i z - v i u) = 0` -> `c 0 = c 1 = 0` by `no_3_collinear`!
      have hne4 : (Finset.univ \ ({u, w, z} : Finset (Fin 4))).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        rw [Finset.card_insert_of_notMem (by simp [huw, huz]), Finset.card_pair hwz] at this; simp at this
      rcases hne4 with ⟨t, ht⟩
      have hli := h4li i u w z t huw huz (fun h => (Finset.mem_sdiff.mp ht).2 (by simp [h]))
        hwz (fun h => (Finset.mem_sdiff.mp ht).2 (by simp [h])) (fun h => (Finset.mem_sdiff.mp ht).2 (by simp [h]))
      have h0 := (Fintype.linearIndependent_iff.mp hli) ![c 0, c 1, 0] (by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          hc2, zero_smul, add_zero] at hc ⊢
        exact hc)
      intro idx; fin_cases idx
      · exact h0 0
      · exact h0 1
      · exact hc2
    · -- `no_3_group_collinear`
      intro i j k hij hik hjk u1 w1 u2 w2 u3 w3 h1 h2 h3
      rcases hv_edge i u1 w1 h1 with ⟨a1, b1, hab1, he1⟩
      rcases hv_edge j u2 w2 h2 with ⟨a2, b2, hab2, he2⟩
      rcases hv_edge k u3 w3 h3 with ⟨a3, b3, hab3, he3⟩
      by_contra hnotli
      -- If linearly dependent, their span `S` has `finrank ≤ 2`, so `S` lies in some hyperplane `ℓ : PGHyperplane 2 F`!
      let S := Submodule.span F (Set.range ![v i w1 - v i u1, v j w2 - v j u2, v k w3 - v k u3])
      have hS_le2 : Module.finrank F S ≤ 2 := by
        have hle3 : Module.finrank F S ≤ 3 := by simpa using Submodule.finrank_le S
        by_contra hgt
        have h3eq : Module.finrank F S = 3 := by omega
        have htop : S = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [h3eq, Module.finrank_fin_fun])
        exact hnotli (linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq htop.symm) (by simp))
      have horth_pos : 0 < Module.finrank F (dotOrth S) := by rw [finrank_dotOrth_eq_sub]; omega
      have horth_ne : dotOrth S ≠ ⊥ := by intro h; rw [h, finrank_bot] at horth_pos; omega
      rcases Submodule.exists_mem_ne_zero_of_ne_bot horth_ne with ⟨n, hn_mem, hn_ne⟩
      let ℓ : PGHyperplane 2 F := ⟨dotOrth (Submodule.span F {n}), by
        rw [finrank_dotOrth_eq_sub, finrank_span_singleton hn_ne]⟩
      have hS_le_ℓ : S ≤ ℓ.1 := by
        have hle1 : Submodule.span F {n} ≤ dotOrth S := by
          rw [Submodule.span_singleton_le_iff_mem]; exact hn_mem
        have := dotOrth_antitone hle1
        rwa [dotOrth_dotOrth] at this
      have hl1 : ((Q i).vertex hab1).1 ≤ ℓ.1 := by
        rw [← he1, Submodule.span_singleton_le_iff_mem]
        exact hS_le_ℓ (Submodule.subset_span ⟨0, rfl⟩)
      have hl2 : ((Q j).vertex hab2).1 ≤ ℓ.1 := by
        rw [← he2, Submodule.span_singleton_le_iff_mem]
        exact hS_le_ℓ (Submodule.subset_span ⟨1, rfl⟩)
      have hl3 : ((Q k).vertex hab3).1 ≤ ℓ.1 := by
        rw [← he3, Submodule.span_singleton_le_iff_mem]
        exact hS_le_ℓ (Submodule.subset_span ⟨2, rfl⟩)
      exact hcompat.no_3_group_col i j k hij hik hjk a1 b1 hab1 a2 b2 hab2 a3 b3 hab3 ℓ ⟨hl1, hl2, hl3⟩

end LocalElim

end InfoTheory.PaperProofs.MrLrcFieldSizeBounds
