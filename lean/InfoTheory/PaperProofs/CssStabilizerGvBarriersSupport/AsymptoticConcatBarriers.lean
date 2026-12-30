import InfoTheory.PaperProofs.CssStabilizerGvBarriersSupport.ConcatBarriers
import InfoTheory.PaperProofs.CssStabilizerGvBarriersSupport.DirectSumCodes

/-!
# Direct-Sum and Asymptotic Concatenation Barriers (Theorems 3 and 6)

Closes the full Lean 4 formalization of:
- **Theorem 3 (`thm:stab-concat-barrier`):** direct-sum stabilizer instantiation invoking
  `stab_gf_barrier` (eliminating `hGF` and discharging `δ ≤ 16/125`) and the full asymptotic
  `n_max = o(N) → 2^{-Ω(N)}` converse for lifted codes `S̃ = π⁻¹(T)`.
- **Theorem 6 (`thm:css-concat-barrier`):** direct-sum CSS instantiation invoking
  `css_gf_barrier` under `L_X = L_Z` (eliminating `hGF` and discharging `δ ≤ 1/13`), covering
  **both** `m_Z ≤ m_X` and `m_X < m_Z` splits to bound `min(d_X, d_Z)`, and the full
  asymptotic `n_max = o(N) → 2^{-Ω(N)}` converse for lifted CSS codes `(S̃_X, S̃_Z)`.
-/

open scoped BigOperators Classical
open Real Finset Filter Topology

namespace InfoTheory.PaperProofs.CssStabilizerGvBarriers

/-! ### Part 1: Basis-invariance of lifted distance counts -/

/-- Changing the symplectic quotient isomorphism `D / S ≃ₗ PauliVec m` permutes
`OuterStab m K` bijectively while preserving the lifted stabilizer code `π⁻¹(T)`. -/
private lemma stab_lifted_dist_card_eq_of_equiv {N m K d : ℕ} {S : PauliSubspace N}
    {hiso : S ≤ sympDual S}
    (e₁ e₂ : SympQuotEquiv S hiso m) :
    (Finset.univ.filter fun T : OuterStab m K =>
      ∀ x ∈ sympDual (liftedStab e₁ T), x ∉ liftedStab e₁ T → d ≤ pauliWeight x).card =
    (Finset.univ.filter fun T : OuterStab m K =>
      ∀ x ∈ sympDual (liftedStab e₂ T), x ∉ liftedStab e₂ T → d ≤ pauliWeight x).card := by
  let g : SympAut m :=
    { equiv := e₁.equiv.symm.trans e₂.equiv
      map_symp' := fun u v => by
        change symp (e₂.equiv (e₁.equiv.symm u)) (e₂.equiv (e₁.equiv.symm v)) = symp u v
        rw [e₂.map_symp, ← e₁.map_symp, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] }
  have hlift : ∀ T : OuterStab m K, liftedStab e₂ (outerStabPerm g T) = liftedStab e₁ T := by
    intro T
    ext x
    rw [mem_liftedStab_iff, mem_liftedStab_iff]
    constructor
    · rintro ⟨hxD, hxT⟩
      refine ⟨hxD, ?_⟩
      change e₂.equiv (Submodule.Quotient.mk ⟨x, hxD⟩) ∈ T.1.map g.equiv.toLinearMap at hxT
      obtain ⟨v, hvT, hv_eq⟩ := Submodule.mem_map.mp hxT
      have hgv : g.equiv v = e₂.equiv (Submodule.Quotient.mk ⟨x, hxD⟩) := hv_eq
      have hv_eq' : e₁.equiv.symm v = Submodule.Quotient.mk ⟨x, hxD⟩ := e₂.equiv.injective hgv
      have hv_eq'' : e₁.equiv (Submodule.Quotient.mk ⟨x, hxD⟩) = v := by
        rw [← hv_eq', LinearEquiv.apply_symm_apply]
      rwa [hv_eq'']
    · rintro ⟨hxD, hxT⟩
      refine ⟨hxD, ?_⟩
      change e₂.equiv (Submodule.Quotient.mk ⟨x, hxD⟩) ∈ T.1.map g.equiv.toLinearMap
      refine Submodule.mem_map.mpr ⟨e₁.equiv (Submodule.Quotient.mk ⟨x, hxD⟩), hxT, ?_⟩
      change e₂.equiv (e₁.equiv.symm (e₁.equiv (Submodule.Quotient.mk ⟨x, hxD⟩))) = _
      rw [LinearEquiv.symm_apply_apply]
  refine Finset.card_bij (fun T _ => outerStabPerm g T) ?_ ?_ ?_
  · intro T hT
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hlift T]
    exact (Finset.mem_filter.mp hT).2
  · intro T₁ _ T₂ _ h; exact (outerStabPerm g).injective h
  · intro T hT
    refine ⟨(outerStabPerm g).symm T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      (outerStabPerm g).apply_symm_apply T⟩
    rw [← hlift ((outerStabPerm g).symm T), (outerStabPerm g).apply_symm_apply]
    exact (Finset.mem_filter.mp hT).2

/-- Changing the CSS dual-basis identification `(S_Z^⊥/S_X, S_X^⊥/S_Z) ≃ (𝔽₂^m, 𝔽₂^m)` permutes
`OuterCSS m mX mZ` bijectively while preserving both lifted CSS subspaces `(S̃_X, S̃_Z)`. -/
private lemma css_lifted_dist_card_eq_of_equiv {N m mX mZ d : ℕ} {SX SZ : BitSubspace N}
    {hcss : SX ≤ bitDual SZ}
    (e₁ e₂ : CssQuotDualEquiv SX SZ hcss m) :
    (Finset.univ.filter fun P : OuterCSS m mX mZ =>
      (∀ x ∈ bitDual (liftedCSS_Z e₁ P), x ∉ liftedCSS_X e₁ P → d ≤ bitWeight x) ∧
      (∀ z ∈ bitDual (liftedCSS_X e₁ P), z ∉ liftedCSS_Z e₁ P → d ≤ bitWeight z)).card =
    (Finset.univ.filter fun P : OuterCSS m mX mZ =>
      (∀ x ∈ bitDual (liftedCSS_Z e₂ P), x ∉ liftedCSS_X e₂ P → d ≤ bitWeight x) ∧
      (∀ z ∈ bitDual (liftedCSS_X e₂ P), z ∉ liftedCSS_Z e₂ P → d ≤ bitWeight z)).card := by
  let gX : BitVector m ≃ₗ[ZMod 2] BitVector m := e₁.equivX.symm.trans e₂.equivX
  let gZ : BitVector m ≃ₗ[ZMod 2] BitVector m := e₁.equivZ.symm.trans e₂.equivZ
  have hdot : ∀ u v : BitVector m, gX u ⬝ᵥ gZ v = u ⬝ᵥ v := fun u v => by
    change e₂.equivX (e₁.equivX.symm u) ⬝ᵥ e₂.equivZ (e₁.equivZ.symm v) = u ⬝ᵥ v
    rw [e₂.map_dot, ← e₁.map_dot, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hdot_symm : ∀ u v : BitVector m, gX.symm u ⬝ᵥ gZ.symm v = u ⬝ᵥ v := fun u v => by
    have h := hdot (gX.symm u) (gZ.symm v)
    simp only [LinearEquiv.apply_symm_apply] at h
    exact h.symm
  let mapP : OuterCSS m mX mZ → OuterCSS m mX mZ := fun P =>
    ⟨(P.1.1.map gX.toLinearMap, P.1.2.map gZ.toLinearMap),
      by rw [gX.finrank_map_eq, P.2.1],
      by rw [gZ.finrank_map_eq, P.2.2.1],
      by
        rintro _ ⟨u, hu, rfl⟩
        rw [mem_bitDual_iff]
        rintro _ ⟨v, hv, rfl⟩
        change gZ v ⬝ᵥ gX u = 0
        rw [dotProduct_comm, hdot, dotProduct_comm]
        exact mem_bitDual_iff.mp (P.2.2.2 hu) v hv⟩
  let invP : OuterCSS m mX mZ → OuterCSS m mX mZ := fun P =>
    ⟨(P.1.1.map gX.symm.toLinearMap, P.1.2.map gZ.symm.toLinearMap),
      by rw [gX.symm.finrank_map_eq, P.2.1],
      by rw [gZ.symm.finrank_map_eq, P.2.2.1],
      by
        rintro _ ⟨u, hu, rfl⟩
        rw [mem_bitDual_iff]
        rintro _ ⟨v, hv, rfl⟩
        change gZ.symm v ⬝ᵥ gX.symm u = 0
        rw [dotProduct_comm, hdot_symm, dotProduct_comm]
        exact mem_bitDual_iff.mp (P.2.2.2 hu) v hv⟩
  let perm : OuterCSS m mX mZ ≃ OuterCSS m mX mZ :=
    { toFun := mapP
      invFun := invP
      left_inv := fun P => by
        apply Subtype.ext; apply Prod.ext
        · change (P.1.1.map gX.toLinearMap).map gX.symm.toLinearMap = P.1.1
          rw [← Submodule.map_comp]
          have : gX.symm.toLinearMap.comp gX.toLinearMap = LinearMap.id := by ext x; simp
          rw [this, Submodule.map_id]
        · change (P.1.2.map gZ.toLinearMap).map gZ.symm.toLinearMap = P.1.2
          rw [← Submodule.map_comp]
          have : gZ.symm.toLinearMap.comp gZ.toLinearMap = LinearMap.id := by ext x; simp
          rw [this, Submodule.map_id]
      right_inv := fun P => by
        apply Subtype.ext; apply Prod.ext
        · change (P.1.1.map gX.symm.toLinearMap).map gX.toLinearMap = P.1.1
          rw [← Submodule.map_comp]
          have : gX.toLinearMap.comp gX.symm.toLinearMap = LinearMap.id := by ext x; simp
          rw [this, Submodule.map_id]
        · change (P.1.2.map gZ.symm.toLinearMap).map gZ.toLinearMap = P.1.2
          rw [← Submodule.map_comp]
          have : gZ.toLinearMap.comp gZ.symm.toLinearMap = LinearMap.id := by ext x; simp
          rw [this, Submodule.map_id] }
  have hliftX : ∀ P : OuterCSS m mX mZ, liftedCSS_X e₂ (perm P) = liftedCSS_X e₁ P := by
    intro P; ext x; rw [mem_liftedCSS_X_iff, mem_liftedCSS_X_iff]
    constructor
    · rintro ⟨hxD, hxT⟩
      refine ⟨hxD, ?_⟩
      obtain ⟨v, hvT, hv_eq⟩ := Submodule.mem_map.mp hxT
      have hv_eq' : e₁.equivX.symm v = Submodule.Quotient.mk ⟨x, hxD⟩ := e₂.equivX.injective hv_eq
      have hv_eq'' : e₁.equivX (Submodule.Quotient.mk ⟨x, hxD⟩) = v := by
        rw [← hv_eq', LinearEquiv.apply_symm_apply]
      rwa [hv_eq'']
    · rintro ⟨hxD, hxT⟩
      refine ⟨hxD, Submodule.mem_map.mpr ⟨e₁.equivX (Submodule.Quotient.mk ⟨x, hxD⟩), hxT, ?_⟩⟩
      change e₂.equivX (e₁.equivX.symm (e₁.equivX (Submodule.Quotient.mk ⟨x, hxD⟩))) = _
      rw [LinearEquiv.symm_apply_apply]
  have hliftZ : ∀ P : OuterCSS m mX mZ, liftedCSS_Z e₂ (perm P) = liftedCSS_Z e₁ P := by
    intro P; ext z; rw [mem_liftedCSS_Z_iff, mem_liftedCSS_Z_iff]
    constructor
    · rintro ⟨hzD, hzT⟩
      refine ⟨hzD, ?_⟩
      obtain ⟨v, hvT, hv_eq⟩ := Submodule.mem_map.mp hzT
      have hv_eq' : e₁.equivZ.symm v = Submodule.Quotient.mk ⟨z, hzD⟩ := e₂.equivZ.injective hv_eq
      have hv_eq'' : e₁.equivZ (Submodule.Quotient.mk ⟨z, hzD⟩) = v := by
        rw [← hv_eq', LinearEquiv.apply_symm_apply]
      rwa [hv_eq'']
    · rintro ⟨hzD, hzT⟩
      refine ⟨hzD, Submodule.mem_map.mpr ⟨e₁.equivZ (Submodule.Quotient.mk ⟨z, hzD⟩), hzT, ?_⟩⟩
      change e₂.equivZ (e₁.equivZ.symm (e₁.equivZ (Submodule.Quotient.mk ⟨z, hzD⟩))) = _
      rw [LinearEquiv.symm_apply_apply]
  refine Finset.card_bij (fun P _ => perm P) ?_ ?_ ?_
  · intro P hP
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hliftX P, hliftZ P]
    exact (Finset.mem_filter.mp hP).2
  · intro P₁ _ P₂ _ h; exact perm.injective h
  · intro P hP
    refine ⟨perm.symm P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, perm.apply_symm_apply P⟩
    rw [← hliftX (perm.symm P), ← hliftZ (perm.symm P), perm.apply_symm_apply]
    exact (Finset.mem_filter.mp hP).2

/-! ### Part 2: Direct-sum finite-`N` concatenation barriers (discharging `hGF` via Theorems 2 & 5) -/

/-- **Finite-`N` direct-sum instantiation of Theorem 3 (`thm:stab-concat-barrier`):**
for any direct sum `S_tot = directSumStab n S` of inner stabilizer codes `S_i`, invoking
`stab_gf_barrier` directly (eliminating `hGF` and discharging `δ ≤ 16/125`) and distance
lifting on the actual lifted stabilizer code `liftedStab e T`. -/
theorem stab_concat_barrier_directSum
    {M K nMax : ℕ} (n m_blk : Fin M → ℕ)
    (S : ∀ i : Fin M, PauliSubspace (n i))
    (hiso : ∀ i, S i ≤ sympDual (S i))
    (hdim : ∀ i, Module.finrank (ZMod 2) (S i) = n i - m_blk i)
    (hm_le : ∀ i, m_blk i ≤ n i)
    (hN1 : 1 ≤ ∑ i : Fin M, n i)
    (hnMax : ∀ i, n i ≤ nMax)
    (e : SympQuotEquiv (directSumStab n S) (directSumStab_isotropic n S hiso) (∑ i : Fin M, m_blk i))
    (hK1 : 1 ≤ K) (hKm : K ≤ ∑ i : Fin M, m_blk i)
    {α δ ε : ℝ} (hα0 : 0 < α) (hαδ : α < δ) (hδ16 : δ ≤ 16 / 125) (hε : 0 < ε)
    (hrate : ((∑ i : Fin M, n i : ℕ) : ℝ) * rQGV α + (2 / 3 : ℝ) * ε * ((∑ i : Fin M, n i : ℕ) : ℝ) ≤ (K : ℝ))
    {η : ℝ} (hη0 : 0 < η)
    (hcheb : (1 / 4 : ℝ) * (nMax : ℝ) * ((∑ i : Fin M, n i : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * η ^ 2)
    (hwt_lt : α * ((∑ i : Fin M, n i : ℕ) : ℝ) + η < (Nat.floor (δ * ((∑ i : Fin M, n i : ℕ) : ℝ)) : ℝ))
    (hη_small : (2 / α) * η + 2 ≤ (1 / 6 : ℝ) * ε * ((∑ i : Fin M, n i : ℕ) : ℝ)) :
    let N := ∑ i : Fin M, n i
    let m := ∑ i : Fin M, m_blk i
    ((Finset.univ.filter fun T : OuterStab m K =>
        ∀ x ∈ sympDual (liftedStab e T), x ∉ liftedStab e T →
          Nat.floor (δ * (N : ℝ)) ≤ pauliWeight x).card : ℝ) /
      (Fintype.card (OuterStab m K) : ℝ) ≤
    (4 / 3 : ℝ) * (2 : ℝ) ^ (-(ε * (N : ℝ) / 2)) + 1 / ((2 : ℝ) ^ (2 * K) - 1) := by
  let N := ∑ i : Fin M, n i
  let m := ∑ i : Fin M, m_blk i
  dsimp only
  have hmN : m ≤ N := Finset.sum_le_sum fun i _ => hm_le i
  have hS_dim : Module.finrank (ZMod 2) (directSumStab n S) = N - m :=
    directSumStab_dim n m_blk S hdim hm_le
  -- Construct blockwise symplectic quotient isomorphism `e_std`:
  let e_blk := fun i => Classical.choice (exists_sympQuotEquiv (S i) (hiso i) (hdim i) (hm_le i))
  let e_std := directSumSympQuotEquiv n m_blk S hiso e_blk
  let e_prod : (∀ i : Fin M, PauliCoset (S i)) ≃ PauliVec m :=
    ((LinearEquiv.piCongrRight (fun i => (e_blk i).equiv)).trans (pauliBlockEquiv m_blk).symm).toEquiv
  have he_prod_zero : e_prod 0 = 0 := by
    change ((LinearEquiv.piCongrRight (fun i => (e_blk i).equiv)).trans (pauliBlockEquiv m_blk).symm) 0 = 0
    exact map_zero _
  -- Discharge `hGF` directly via `stab_gf_barrier` (Theorem 2) and coset-weight additivity:
  have hGF : ∀ z : ℝ, 0 < z → z ≤ 1 →
      (m : ℝ) - logb 2 (∑ c : (∀ i : Fin M, PauliCoset (S i)), z ^ (∑ i : Fin M, cosetWeight (S i) (c i))) +
        (N : ℝ) * α * logb 2 z ≤ (N : ℝ) * rQGV α := by
    intro z hz0 hz1
    have hbar := stab_gf_barrier (directSumStab n S) (directSumStab_isotropic n S hiso)
      hS_dim hN1 hmN hα0 (hαδ.le.trans hδ16) hz0 hz1
    have hsum_eq : ∑ c : (∀ i : Fin M, PauliCoset (S i)), z ^ (∑ i : Fin M, cosetWeight (S i) (c i)) =
        cosetGF (directSumStab n S) z := by
      unfold cosetGF
      rw [← Equiv.sum_comp (directSumStabCosetEquiv n S).toEquiv
        (fun f => z ^ (∑ i : Fin M, cosetWeight (S i) (f i)))]
      refine Finset.sum_congr rfl fun C _ => by rw [directSumStab_cosetWeight]; rfl
    rwa [hsum_eq]
  have hbar_abs := stab_concat_barrier
    (zero := fun i => (0 : PauliCoset (S i)))
    (w := fun i => cosetWeight (S i))
    (hw0 := fun i c => cosetWeight_eq_zero_iff (S i) c)
    (n := n) (hN := rfl) (hN1 := hN1)
    (hw_le := fun i c => cosetWeight_le_n (S i) c)
    (hnMax := hnMax)
    (e := e_prod) (he0 := he_prod_zero)
    (hmN := hmN) (hK1 := hK1) (hKm := hKm)
    (hα0 := hα0) (hαδ := hαδ) (hδ16 := hδ16) (hε := hε)
    (hGF := hGF) (hrate := hrate) (hη0 := hη0)
    (hcheb := hcheb) (hwt_lt := hwt_lt) (hη_small := hη_small)
  -- Match the filtered cardinality via basis-invariance and distance lifting:
  have hcard_eq :
      (Finset.univ.filter fun T : OuterStab m K =>
        ∀ x ∈ sympDual (liftedStab e T), x ∉ liftedStab e T →
          Nat.floor (δ * (N : ℝ)) ≤ pauliWeight x).card =
      (Finset.univ.filter fun T : OuterStab m K =>
        ∀ v ∈ stabHitSet T, Nat.floor (δ * (N : ℝ)) ≤ ∑ i : Fin M, cosetWeight (S i) (e_prod.symm v i)).card := by
    rw [stab_lifted_dist_card_eq_of_equiv e e_std]
    congr 1; ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [liftedStab_dist_ge_iff e_std T]
    refine forall₂_congr fun v _ => ?_
    rw [directSumStab_cosetWeight n S (e_std.equiv.symm v)]
    have hcomp : directSumStabCosetEquiv n S (e_std.equiv.symm v) = e_prod.symm v := by
      change directSumStabCosetEquiv n S
        ((directSumStabCosetEquiv n S).symm (e_prod.symm v)) = e_prod.symm v
      exact LinearEquiv.apply_symm_apply _ _
    rw [hcomp]
  rw [hcard_eq]
  exact hbar_abs

/-- **Finite-`N` direct-sum instantiation of Theorem 6 (`thm:css-concat-barrier`):**
covers **both** `m_Z ≤ m_X` and `m_X < m_Z`, invokes `css_gf_barrier` directly under
global `X/Z`-symmetry `L_X = L_Z` (eliminating `hGF` and discharging `δ ≤ 1/13`), and
bounds `min(d_X, d_Z) ≥ ⌊δ N⌋` on the actual lifted CSS code `(liftedCSS_X e P, liftedCSS_Z e P)`. -/
theorem css_concat_barrier_directSum
    {M K mX mZ nMax : ℕ} (n m_blk : Fin M → ℕ)
    (SX SZ : ∀ i : Fin M, BitSubspace (n i))
    (hcss : ∀ i, SX i ≤ bitDual (SZ i))
    (hdim : ∀ i, Module.finrank (ZMod 2) (SX i) + Module.finrank (ZMod 2) (SZ i) = n i - m_blk i)
    (hm_le : ∀ i, m_blk i ≤ n i)
    (hN1 : 1 ≤ ∑ i : Fin M, n i)
    (hnMax : ∀ i, n i ≤ nMax)
    (hXZ : ∀ z : ℝ, 0 < z → z ≤ 1 →
      cssCosetGF (directSumBit n SX) (directSumBit n SZ) z =
        cssCosetGF (directSumBit n SZ) (directSumBit n SX) z)
    (e : CssQuotDualEquiv (directSumBit n SX) (directSumBit n SZ) (directSumCSS_orth n SX SZ hcss)
      (∑ i : Fin M, m_blk i))
    (hm2 : 2 ≤ ∑ i : Fin M, m_blk i) (hK1 : 1 ≤ K) (hKm : K ≤ ∑ i : Fin M, m_blk i)
    (hsplit : mX + mZ = (∑ i : Fin M, m_blk i) - K)
    {α δ ε : ℝ} (hα0 : 0 < α) (hαδ : α < δ) (hδ13 : δ ≤ 1 / 13) (hε : 0 < ε)
    (hrate : ((∑ i : Fin M, n i : ℕ) : ℝ) * rCSS α + (2 / 3 : ℝ) * ε * ((∑ i : Fin M, n i : ℕ) : ℝ) ≤ (K : ℝ))
    {η : ℝ} (hη0 : 0 < η)
    (hcheb : (1 / 4 : ℝ) * (nMax : ℝ) * ((∑ i : Fin M, n i : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * η ^ 2)
    (hwt_lt : α * ((∑ i : Fin M, n i : ℕ) : ℝ) + η < (Nat.floor (δ * ((∑ i : Fin M, n i : ℕ) : ℝ)) : ℝ))
    (hη_small : (1 / α) * η + 2 ≤ (1 / 12 : ℝ) * ε * ((∑ i : Fin M, n i : ℕ) : ℝ)) :
    let N := ∑ i : Fin M, n i
    let m := ∑ i : Fin M, m_blk i
    ((Finset.univ.filter fun P : OuterCSS m mX mZ =>
        (∀ x ∈ bitDual (liftedCSS_Z e P), x ∉ liftedCSS_X e P →
          Nat.floor (δ * (N : ℝ)) ≤ bitWeight x) ∧
        (∀ z ∈ bitDual (liftedCSS_X e P), z ∉ liftedCSS_Z e P →
          Nat.floor (δ * (N : ℝ)) ≤ bitWeight z)).card : ℝ) /
      (Fintype.card (OuterCSS m mX mZ) : ℝ) ≤
    2 * (2 : ℝ) ^ (-(ε * (N : ℝ) / 4)) := by
  let N := ∑ i : Fin M, n i
  let m := ∑ i : Fin M, m_blk i
  dsimp only
  have hmN : m ≤ N := Finset.sum_le_sum fun i _ => hm_le i
  have hS_dim : Module.finrank (ZMod 2) (directSumBit n SX) +
      Module.finrank (ZMod 2) (directSumBit n SZ) = N - m :=
    directSumCSS_dim n m_blk SX SZ hdim hm_le
  let e_blk := fun i => Classical.choice (exists_cssQuotDualEquiv (SX i) (SZ i) (hcss i) (hdim i) (hm_le i))
  let e_std := directSumCssQuotDualEquiv n m_blk SX SZ hcss e_blk
  rw [css_lifted_dist_card_eq_of_equiv e e_std]
  haveI : Nonempty (OuterCSS m mX mZ) := outerCSS_nonempty (by omega)
  have hN_outer_pos : (0 : ℝ) < (Fintype.card (OuterCSS m mX mZ) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rcases le_or_gt mZ mX with hmZ | hmX
  · -- Case `mZ ≤ mX`: bound by the `X`-distance event:
    let eX_prod : (∀ i : Fin M, CssCoset (SX i) (SZ i)) ≃ BitVector m :=
      ((LinearEquiv.piCongrRight (fun i => (e_blk i).equivX)).trans (bitBlockEquiv m_blk).symm).toEquiv
    have heX_zero : eX_prod 0 = 0 := by
      change ((LinearEquiv.piCongrRight (fun i => (e_blk i).equivX)).trans (bitBlockEquiv m_blk).symm) 0 = 0
      exact map_zero _
    have hGF : ∀ z : ℝ, 0 < z → z ≤ 1 →
        (m : ℝ) - 2 * logb 2 (∑ c : (∀ i : Fin M, CssCoset (SX i) (SZ i)),
            z ^ (∑ i : Fin M, cssCosetWeight (SX i) (SZ i) (c i))) +
          2 * (N : ℝ) * α * logb 2 z ≤ (N : ℝ) * rCSS α := by
      intro z hz0 hz1
      have hbar := css_gf_barrier (directSumBit n SX) (directSumBit n SZ)
        (directSumCSS_orth n SX SZ hcss) hS_dim hN1 hmN hα0 (hαδ.le.trans hδ13) hz0 hz1
      rw [← hXZ z hz0 hz1] at hbar
      have hpos : 0 < cssCosetGF (directSumBit n SX) (directSumBit n SZ) z :=
        lt_of_lt_of_le (by norm_num) (cssCosetGF_ge_one _ _ hz0.le)
      rw [Real.logb_mul hpos.ne' hpos.ne'] at hbar
      have hsum_eq : ∑ c : (∀ i : Fin M, CssCoset (SX i) (SZ i)),
            z ^ (∑ i : Fin M, cssCosetWeight (SX i) (SZ i) (c i)) =
          cssCosetGF (directSumBit n SX) (directSumBit n SZ) z := by
        unfold cssCosetGF
        rw [← Equiv.sum_comp (directSumCssCosetEquiv n SX SZ).toEquiv
          (fun f => z ^ (∑ i : Fin M, cssCosetWeight (SX i) (SZ i) (f i)))]
        refine Finset.sum_congr rfl fun C _ => by rw [directSumCss_cosetWeight]; rfl
      rw [hsum_eq]; linarith
    have hbar_X := css_concat_barrier
      (zero := fun i => (0 : CssCoset (SX i) (SZ i)))
      (w := fun i => cssCosetWeight (SX i) (SZ i))
      (hw0 := fun i c => cssCosetWeight_eq_zero_iff (SX i) (SZ i) c)
      (n := n) (hN := rfl) (hN1 := hN1)
      (hw_le := fun i c => cssCosetWeight_le_n (SX i) (SZ i) c)
      (hnMax := hnMax)
      (e := eX_prod) (he0 := heX_zero)
      (hm2 := hm2) (hmN := hmN) (hK1 := hK1) (hKm := hKm)
      (hsplit := hsplit) (hmZ := hmZ)
      (hα0 := hα0) (hαδ := hαδ) (hδ13 := hδ13) (hε := hε)
      (hGF := hGF) (hrate := hrate) (hη0 := hη0)
      (hcheb := hcheb) (hwt_lt := hwt_lt) (hη_small := hη_small)
    have hsub : (Finset.univ.filter fun P : OuterCSS m mX mZ =>
          (∀ x ∈ bitDual (liftedCSS_Z e_std P), x ∉ liftedCSS_X e_std P →
            Nat.floor (δ * (N : ℝ)) ≤ bitWeight x) ∧
          (∀ z ∈ bitDual (liftedCSS_X e_std P), z ∉ liftedCSS_Z e_std P →
            Nat.floor (δ * (N : ℝ)) ≤ bitWeight z)) ⊆
        (Finset.univ.filter fun P : OuterCSS m mX mZ =>
          ∀ v ∈ xHitSet P, Nat.floor (δ * (N : ℝ)) ≤
            ∑ i : Fin M, cssCosetWeight (SX i) (SZ i) (eX_prod.symm v i)) := by
      intro P hP
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hX := (liftedCSS_distX_ge_iff e_std P).mp (Finset.mem_filter.mp hP).2.1
      intro v hv
      have hv' := hX v hv
      rw [directSumCss_cosetWeight n SX SZ (e_std.equivX.symm v)] at hv'
      have hcomp : directSumCssCosetEquiv n SX SZ (e_std.equivX.symm v) = eX_prod.symm v := by
        change directSumCssCosetEquiv n SX SZ
          ((directSumCssCosetEquiv n SX SZ).symm (eX_prod.symm v)) = eX_prod.symm v
        exact LinearEquiv.apply_symm_apply _ _
      rwa [hcomp] at hv'
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
      hN_outer_pos.le).trans hbar_X
  · -- Case `mX < mZ`: bound by the `Z`-distance event and swap via `outerCSSSwap`:
    let eZ_prod : (∀ i : Fin M, CssCoset (SZ i) (SX i)) ≃ BitVector m :=
      ((LinearEquiv.piCongrRight (fun i => (e_blk i).equivZ)).trans (bitBlockEquiv m_blk).symm).toEquiv
    have heZ_zero : eZ_prod 0 = 0 := by
      change ((LinearEquiv.piCongrRight (fun i => (e_blk i).equivZ)).trans (bitBlockEquiv m_blk).symm) 0 = 0
      exact map_zero _
    have hGF : ∀ z : ℝ, 0 < z → z ≤ 1 →
        (m : ℝ) - 2 * logb 2 (∑ c : (∀ i : Fin M, CssCoset (SZ i) (SX i)),
            z ^ (∑ i : Fin M, cssCosetWeight (SZ i) (SX i) (c i))) +
          2 * (N : ℝ) * α * logb 2 z ≤ (N : ℝ) * rCSS α := by
      intro z hz0 hz1
      have hbar := css_gf_barrier (directSumBit n SX) (directSumBit n SZ)
        (directSumCSS_orth n SX SZ hcss) hS_dim hN1 hmN hα0 (hαδ.le.trans hδ13) hz0 hz1
      rw [hXZ z hz0 hz1] at hbar
      have hpos : 0 < cssCosetGF (directSumBit n SZ) (directSumBit n SX) z :=
        lt_of_lt_of_le (by norm_num) (cssCosetGF_ge_one _ _ hz0.le)
      rw [Real.logb_mul hpos.ne' hpos.ne'] at hbar
      have hsum_eq : ∑ c : (∀ i : Fin M, CssCoset (SZ i) (SX i)),
            z ^ (∑ i : Fin M, cssCosetWeight (SZ i) (SX i) (c i)) =
          cssCosetGF (directSumBit n SZ) (directSumBit n SX) z := by
        unfold cssCosetGF
        rw [← Equiv.sum_comp (directSumCssCosetEquiv n SZ SX).toEquiv
          (fun f => z ^ (∑ i : Fin M, cssCosetWeight (SZ i) (SX i) (f i)))]
        refine Finset.sum_congr rfl fun C _ => by rw [directSumCss_cosetWeight]; rfl
      rw [hsum_eq]; linarith
    have hbar_Z := css_concat_barrier (mX := mZ) (mZ := mX)
      (zero := fun i => (0 : CssCoset (SZ i) (SX i)))
      (w := fun i => cssCosetWeight (SZ i) (SX i))
      (hw0 := fun i c => cssCosetWeight_eq_zero_iff (SZ i) (SX i) c)
      (n := n) (hN := rfl) (hN1 := hN1)
      (hw_le := fun i c => cssCosetWeight_le_n (SZ i) (SX i) c)
      (hnMax := hnMax)
      (e := eZ_prod) (he0 := heZ_zero)
      (hm2 := hm2) (hmN := hmN) (hK1 := hK1) (hKm := hKm)
      (hsplit := by omega) (hmZ := by omega)
      (hα0 := hα0) (hαδ := hαδ) (hδ13 := hδ13) (hε := hε)
      (hGF := hGF) (hrate := hrate) (hη0 := hη0)
      (hcheb := hcheb) (hwt_lt := hwt_lt) (hη_small := hη_small)
    have hcard_swap : Fintype.card (OuterCSS m mX mZ) = Fintype.card (OuterCSS m mZ mX) :=
      Fintype.card_congr outerCSSSwap
    have hcard_le :
        (Finset.univ.filter fun P : OuterCSS m mX mZ =>
          (∀ x ∈ bitDual (liftedCSS_Z e_std P), x ∉ liftedCSS_X e_std P →
            Nat.floor (δ * (N : ℝ)) ≤ bitWeight x) ∧
          (∀ z ∈ bitDual (liftedCSS_X e_std P), z ∉ liftedCSS_Z e_std P →
            Nat.floor (δ * (N : ℝ)) ≤ bitWeight z)).card ≤
        (Finset.univ.filter fun Q : OuterCSS m mZ mX =>
          ∀ v ∈ xHitSet Q, Nat.floor (δ * (N : ℝ)) ≤
            ∑ i : Fin M, cssCosetWeight (SZ i) (SX i) (eZ_prod.symm v i)).card := by
      refine Finset.card_le_card_of_injOn (fun P => outerCSSSwap P) ?_ ?_
      · intro P hP
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hZ := (liftedCSS_distZ_ge_iff e_std P).mp (Finset.mem_filter.mp hP).2.2
        intro v hv
        have hvZ : v ∈ zHitSet P := hv
        have hv' := hZ v hvZ
        rw [directSumCss_cosetWeight n SZ SX (e_std.equivZ.symm v)] at hv'
        have hcomp : directSumCssCosetEquiv n SZ SX (e_std.equivZ.symm v) = eZ_prod.symm v := by
          change directSumCssCosetEquiv n SZ SX
            ((directSumCssCosetEquiv n SZ SX).symm (eZ_prod.symm v)) = eZ_prod.symm v
          exact LinearEquiv.apply_symm_apply _ _
        rwa [hcomp] at hv'
      · intro P₁ _ P₂ _ h; exact outerCSSSwap.injective h
    rw [hcard_swap]
    have hN_swap_pos : (0 : ℝ) < (Fintype.card (OuterCSS m mZ mX) : ℝ) := by
      rwa [← hcard_swap]
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) hN_swap_pos.le).trans hbar_Z

/-! ### Part 3: Continuity and positivity helpers for `rQGV` and `rCSS` -/

private lemma binEnt_continuousAt {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    ContinuousAt binEnt δ := by
  unfold binEnt
  have hlog1 : ContinuousAt (fun x : ℝ => logb 2 x) δ :=
    (Real.continuousAt_log h0.ne').div_const _
  have hlog2 : ContinuousAt (fun x : ℝ => logb 2 (1 - x)) δ :=
    ((Real.continuousAt_log (by linarith : (1 : ℝ) - δ ≠ 0)).comp
      (continuousAt_const.sub continuousAt_id)).div_const _
  exact (continuousAt_id.neg.mul hlog1).sub ((continuousAt_const.sub continuousAt_id).mul hlog2)

private lemma rQGV_continuousAt {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    ContinuousAt rQGV δ := by
  unfold rQGV
  exact (continuousAt_const.sub (binEnt_continuousAt h0 h1)).sub
    (continuousAt_id.mul continuousAt_const)

private lemma rCSS_continuousAt {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    ContinuousAt rCSS δ := by
  unfold rCSS
  exact continuousAt_const.sub (continuousAt_const.mul (binEnt_continuousAt h0 h1))

private lemma rQGV_pos_of_le {δ : ℝ} (h0 : 0 < δ) (h16 : δ ≤ 16 / 125) : 0 < rQGV δ := by
  have hv := var_qgv h0 (by linarith) (by norm_num : (0 : ℝ) < 1 / 8)
  have hlog8 : logb 2 ((1 / 8 : ℝ)) = -3 := by
    rw [show (1 / 8 : ℝ) = (2 : ℝ) ^ ((-3 : ℤ) : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
    norm_num
  have hlog11 : logb 2 (1 + 3 * (1 / 8 : ℝ)) < 1 / 2 := by
    rw [show (1 : ℝ) + 3 * (1 / 8) = 11 / 8 by norm_num]
    have h2 : 2 * logb 2 (11 / 8 : ℝ) < 1 := by
      have hpow : logb 2 ((11 / 8 : ℝ) ^ (2 : ℕ)) < logb 2 2 :=
        Real.logb_lt_logb (by norm_num) (by positivity) (by norm_num)
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hpow
      simpa using hpow
    linarith
  rw [hlog8] at hv
  linarith

private lemma rCSS_pos_of_le {δ : ℝ} (h0 : 0 < δ) (h13 : δ ≤ 1 / 13) : 0 < rCSS δ := by
  have hv := var_css h0 (by linarith) (by norm_num : (0 : ℝ) < 1 / 8)
  have hlog8 : logb 2 ((1 / 8 : ℝ)) = -3 := by
    rw [show (1 / 8 : ℝ) = (2 : ℝ) ^ ((-3 : ℤ) : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
    norm_num
  have hlog9 : 2 * logb 2 (1 + (1 / 8 : ℝ)) < 1 / 2 := by
    rw [show (1 : ℝ) + (1 / 8) = 9 / 8 by norm_num]
    have h4 : 4 * logb 2 (9 / 8 : ℝ) < 1 := by
      have hpow : logb 2 ((9 / 8 : ℝ) ^ (4 : ℕ)) < logb 2 2 :=
        Real.logb_lt_logb (by norm_num) (by positivity) (by norm_num)
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hpow
      simpa using hpow
    linarith
  rw [hlog8] at hv
  linarith

/-! ### Part 4: Full Asymptotic Theorems 3 and 6 (`thm:stab-concat-barrier`, `thm:css-concat-barrier`) -/

/-- **Theorem 3 (`thm:stab-concat-barrier`) — General-Stabilizer Random Outer Concatenation Barrier
(Asymptotic Form):**
Fix `0 < δ ≤ 16/125` and `ε > 0`. For any sequence of direct sums `S_t = ⨁_i S_{t,i}` of
arbitrary binary inner stabilizer codes with total blocklength `N_t → ∞`, sublinear maximum
blocklength `n_{max,t} / N_t → 0`, and outer logical qubits `K_t` with `K_t / N_t ≥ R_QGV(δ) + ε`,
the probability that a uniformly random outer isotropic subspace `T ⊆ D / S_t` yields a lifted
`[[N_t, K_t]]` stabilizer code of minimum distance `≥ ⌊δ N_t⌋` is `2^{-Ω(N_t)}`. -/
theorem thm_stab_concat_barrier_asymptotic
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ16 : δ ≤ 16 / 125) (hε : 0 < ε)
    (M : ℕ → ℕ) (n m_blk : (t : ℕ) → Fin (M t) → ℕ) (K nMax : ℕ → ℕ)
    (S : (t : ℕ) → (i : Fin (M t)) → PauliSubspace (n t i))
    (hiso : ∀ t i, S t i ≤ sympDual (S t i))
    (hdim : ∀ t i, Module.finrank (ZMod 2) (S t i) = n t i - m_blk t i)
    (hm_le : ∀ t i, m_blk t i ≤ n t i)
    (hnMax : ∀ t i, n t i ≤ nMax t)
    (hN_tendsto : Tendsto (fun t => ((∑ i : Fin (M t), n t i : ℕ) : ℝ)) atTop atTop)
    (hnMax_o : Tendsto (fun t => (nMax t : ℝ) / ((∑ i : Fin (M t), n t i : ℕ) : ℝ)) atTop (nhds 0))
    (hKm : ∀ t, K t ≤ ∑ i : Fin (M t), m_blk t i)
    (hrate : ∀ t, rQGV δ + ε ≤ (K t : ℝ) / ((∑ i : Fin (M t), n t i : ℕ) : ℝ))
    (e : (t : ℕ) → SympQuotEquiv (directSumStab (n t) (S t))
      (directSumStab_isotropic (n t) (S t) (hiso t)) (∑ i : Fin (M t), m_blk t i)) :
    ∃ c > 0, ∃ t₀ : ℕ, ∀ t ≥ t₀,
      let N := ∑ i : Fin (M t), n t i
      let m := ∑ i : Fin (M t), m_blk t i
      ((Finset.univ.filter fun T : OuterStab m (K t) =>
          ∀ x ∈ sympDual (liftedStab (e t) T), x ∉ liftedStab (e t) T →
            Nat.floor (δ * (N : ℝ)) ≤ pauliWeight x).card : ℝ) /
        (Fintype.card (OuterStab m (K t)) : ℝ) ≤
      (2 : ℝ) ^ (-c * (N : ℝ)) := by
  -- Choose `α ∈ (0, δ)` with `rQGV α < rQGV δ + ε / 3` by continuity of `rQGV`:
  have hcont := Metric.continuousAt_iff.mp (rQGV_continuousAt hδ0 (by linarith)) (ε / 3) (by positivity)
  obtain ⟨r, hr_pos, hr_ball⟩ := hcont
  let α : ℝ := max (δ / 2) (δ - r / 2)
  have hα0 : 0 < α := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hαδ : α < δ := max_lt (by linarith) (by linarith)
  have hα_dist : dist α δ < r := by
    change |α - δ| < r
    rw [abs_of_neg (by linarith)]
    have hge : δ - r / 2 ≤ α := le_max_right _ _
    linarith
  have hα_rate : rQGV α < rQGV δ + ε / 3 := by
    have h := hr_ball hα_dist
    rw [Real.dist_eq, abs_lt] at h
    linarith
  have hrQGV_pos : 0 < rQGV δ := rQGV_pos_of_le hδ0 hδ16
  let cη : ℝ := min ((δ - α) / 2) (α * ε / 24)
  have hcη_pos : 0 < cη := lt_min (by linarith) (by positivity)
  -- Thresholds for `N_t` large and `nMax_t / N_t` small:
  let N₀ : ℝ := max (max 1 (2 / (δ - α))) (max (24 / ε) (8 / ε))
  have hEvN : ∀ᶠ t in atTop, N₀ ≤ ((∑ i : Fin (M t), n t i : ℕ) : ℝ) :=
    hN_tendsto.eventually (eventually_ge_atTop N₀)
  have hEvR : ∀ᶠ t in atTop, (nMax t : ℝ) / ((∑ i : Fin (M t), n t i : ℕ) : ℝ) ≤ 2 * cη ^ 2 := by
    have hball := hnMax_o.eventually (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * cη ^ 2))
    refine hball.mono fun t ht => ?_
    rw [Real.dist_eq, sub_zero] at ht
    exact (le_abs_self _).trans ht.le
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp (hEvN.and hEvR)
  refine ⟨ε / 4, by positivity, t₀, fun t ht => ?_⟩
  set N := ∑ i : Fin (M t), n t i
  set m := ∑ i : Fin (M t), m_blk t i
  dsimp only
  obtain ⟨hN_ge, hR_le⟩ := ht₀ t ht
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_ge
  have hN_ge_wt : 2 / (δ - α) ≤ (N : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_ge
  have hN_ge_eta : 24 / ε ≤ (N : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN_ge
  have hN_ge_exp : 8 / ε ≤ (N : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_ge
  have hN1 : 1 ≤ N := by exact_mod_cast hN_ge1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hrate_N : (N : ℝ) * (rQGV δ + ε) ≤ (K t : ℝ) := by
    have h := (le_div_iff₀ hN_pos).mp (hrate t)
    linarith
  have hK_ge_eps : ε * (N : ℝ) ≤ (K t : ℝ) := by nlinarith
  have hK1 : 1 ≤ K t := by
    have hge1 : (1 : ℝ) ≤ (K t : ℝ) := by
      have : (8 : ℝ) ≤ ε * (N : ℝ) := (div_le_iff₀ hε).mp hN_ge_exp |>.trans_eq (mul_comm _ _)
      linarith
    exact_mod_cast hge1
  have hrate_α : (N : ℝ) * rQGV α + (2 / 3 : ℝ) * ε * (N : ℝ) ≤ (K t : ℝ) := by nlinarith
  let η : ℝ := cη * (N : ℝ)
  have hη0 : 0 < η := mul_pos hcη_pos hN_pos
  have hcheb : (1 / 4 : ℝ) * (nMax t : ℝ) * (N : ℝ) ≤ (1 / 2 : ℝ) * η ^ 2 := by
    have h1 : (nMax t : ℝ) ≤ 2 * cη ^ 2 * (N : ℝ) := (div_le_iff₀ hN_pos).mp hR_le
    dsimp only [η]
    nlinarith
  have hwt_lt : α * (N : ℝ) + η < (Nat.floor (δ * (N : ℝ)) : ℝ) := by
    have hcη1 : cη ≤ (δ - α) / 2 := min_le_left _ _
    have hfl : δ * (N : ℝ) - 1 < (Nat.floor (δ * (N : ℝ)) : ℝ) :=
      Nat.sub_one_lt_floor (δ * (N : ℝ))
    have h2 : (2 : ℝ) ≤ (δ - α) * (N : ℝ) := by
      have := (div_le_iff₀ (by linarith : 0 < δ - α)).mp hN_ge_wt
      linarith
    dsimp only [η]
    nlinarith
  have hη_small : (2 / α) * η + 2 ≤ (1 / 6 : ℝ) * ε * (N : ℝ) := by
    have hcη2 : cη ≤ α * ε / 24 := min_le_right _ _
    have h1 : (2 / α) * cη ≤ ε / 12 := by
      have := mul_le_mul_of_nonneg_left hcη2 (by positivity : 0 ≤ 2 / α)
      have heq : (2 / α) * (α * ε / 24) = ε / 12 := by field_simp [hα0.ne']; ring
      linarith
    have h2 : (24 : ℝ) ≤ ε * (N : ℝ) := by
      have := (div_le_iff₀ hε).mp hN_ge_eta
      linarith
    dsimp only [η]
    nlinarith
  have hfin := stab_concat_barrier_directSum (n t) (m_blk t) (S t) (hiso t) (hdim t) (hm_le t)
    hN1 (hnMax t) (e t) hK1 (hKm t) hα0 hαδ hδ16 hε hrate_α hη0 hcheb hwt_lt hη_small
  -- Bound `(4/3) * 2^{-ε N / 2} + 1 / (2^{2K} - 1) ≤ 2^{-ε N / 4}`:
  have h8 : (8 : ℝ) ≤ ε * (N : ℝ) := by
    have := (div_le_iff₀ hε).mp hN_ge_exp; linarith
  have hpow4 : (4 : ℝ) ≤ (2 : ℝ) ^ (ε * (N : ℝ) / 4) := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (ε * (N : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hterm1 : (4 / 3 : ℝ) * (2 : ℝ) ^ (-(ε * (N : ℝ) / 2)) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(ε / 4 * (N : ℝ))) := by
    have hsplit : (2 : ℝ) ^ (-(ε * (N : ℝ) / 2)) =
        (2 : ℝ) ^ (-(ε * (N : ℝ) / 4)) * (2 : ℝ) ^ (-(ε / 4 * (N : ℝ))) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hinv : (2 : ℝ) ^ (-(ε * (N : ℝ) / 4)) ≤ 1 / 4 := by
      rw [Real.rpow_neg (by norm_num), inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    rw [hsplit]
    calc (4 / 3 : ℝ) * ((2 : ℝ) ^ (-(ε * (N : ℝ) / 4)) * (2 : ℝ) ^ (-(ε / 4 * (N : ℝ))))
        ≤ (4 / 3 : ℝ) * ((1 / 4 : ℝ) * (2 : ℝ) ^ (-(ε / 4 * (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv (by positivity)) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(ε / 4 * (N : ℝ))) := by
          have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(ε / 4 * (N : ℝ))) := by positivity
          linarith
  have hterm2 : 1 / ((2 : ℝ) ^ (2 * K t) - 1) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(ε / 4 * (N : ℝ))) := by
    have h2K_ge : (2 : ℝ) ^ (2 * ε * (N : ℝ)) ≤ (2 : ℝ) ^ (2 * K t) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast; linarith
    have h2K_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * K t) := by
      calc (4 : ℝ) ≤ (2 : ℝ) ^ (ε * (N : ℝ) / 4) := hpow4
        _ ≤ (2 : ℝ) ^ (2 * ε * (N : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ ≤ (2 : ℝ) ^ (2 * K t) := h2K_ge
    have hden_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * ε * (N : ℝ)) ≤ (2 : ℝ) ^ (2 * K t) - 1 := by
      linarith
    have hden_pos : 0 < (2 : ℝ) ^ (2 * K t) - 1 := by linarith
    have hstep1 : 1 / ((2 : ℝ) ^ (2 * K t) - 1) ≤ 2 * (2 : ℝ) ^ (-(2 * ε * (N : ℝ))) := by
      rw [div_le_iff₀ hden_pos]
      have hmul : 2 * (2 : ℝ) ^ (-(2 * ε * (N : ℝ))) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (2 * ε * (N : ℝ))) = 1 := by
        have : (2 : ℝ) ^ (-(2 * ε * (N : ℝ))) * (2 : ℝ) ^ (2 * ε * (N : ℝ)) = 1 := by
          rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
        linarith
      calc (1 : ℝ)
          = 2 * (2 : ℝ) ^ (-(2 * ε * (N : ℝ))) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (2 * ε * (N : ℝ))) := hmul.symm
        _ ≤ 2 * (2 : ℝ) ^ (-(2 * ε * (N : ℝ))) * ((2 : ℝ) ^ (2 * K t) - 1) :=
          mul_le_mul_of_nonneg_left hden_ge (by positivity)
    have hstep2 : 2 * (2 : ℝ) ^ (-(2 * ε * (N : ℝ))) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(ε / 4 * (N : ℝ))) := by
      have hsplit : (2 : ℝ) ^ (-(2 * ε * (N : ℝ))) =
          (2 : ℝ) ^ (-(7 / 4 * ε * (N : ℝ))) * (2 : ℝ) ^ (-(ε / 4 * (N : ℝ))) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have hinv : (2 : ℝ) ^ (-(7 / 4 * ε * (N : ℝ))) ≤ 1 / 4 := by
        rw [Real.rpow_neg (by norm_num), inv_le_comm₀ (by positivity) (by norm_num)]
        calc (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
          _ ≤ (2 : ℝ) ^ (ε * (N : ℝ) / 4) := hpow4
          _ ≤ (2 : ℝ) ^ (7 / 4 * ε * (N : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [hsplit]
      calc 2 * ((2 : ℝ) ^ (-(7 / 4 * ε * (N : ℝ))) * (2 : ℝ) ^ (-(ε / 4 * (N : ℝ))))
          ≤ 2 * ((1 / 4 : ℝ) * (2 : ℝ) ^ (-(ε / 4 * (N : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv (by positivity)) (by norm_num)
        _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(ε / 4 * (N : ℝ))) := by ring
    exact hstep1.trans hstep2
  have hsum_le : (4 / 3 : ℝ) * (2 : ℝ) ^ (-(ε * (N : ℝ) / 2)) + 1 / ((2 : ℝ) ^ (2 * K t) - 1) ≤
      (2 : ℝ) ^ (-(ε / 4) * (N : ℝ)) := by
    have hneg : -(ε / 4) * (N : ℝ) = -(ε / 4 * (N : ℝ)) := by ring
    rw [hneg]
    linarith [hterm1, hterm2]
  exact hfin.trans hsum_le

/-- **Theorem 6 (`thm:css-concat-barrier`) — CSS-GV Random Outer Concatenation Barrier
(Asymptotic Form):**
Fix `0 < δ ≤ 1/13` and `ε > 0`. For any sequence of direct sums of inner CSS codes with
total blocklength `N_t → ∞`, sublinear maximum blocklength `n_{max,t} / N_t → 0`, global
`X/Z`-symmetry `L_X = L_Z`, and uniformly random outer CSS codes of arbitrary stabilizer
split `m_{X,t} + m_{Z,t} = m_t - K_t` with `K_t / N_t ≥ R_CSS(δ) + ε`, the probability
that the lifted `[[N_t, K_t]]` CSS code achieves `min(d_X, d_Z) ≥ ⌊δ N_t⌋` is `2^{-Ω(N_t)}`. -/
theorem thm_css_concat_barrier_asymptotic
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ13 : δ ≤ 1 / 13) (hε : 0 < ε)
    (M : ℕ → ℕ) (n m_blk : (t : ℕ) → Fin (M t) → ℕ) (K mX mZ nMax : ℕ → ℕ)
    (SX SZ : (t : ℕ) → (i : Fin (M t)) → BitSubspace (n t i))
    (hcss : ∀ t i, SX t i ≤ bitDual (SZ t i))
    (hdim : ∀ t i, Module.finrank (ZMod 2) (SX t i) + Module.finrank (ZMod 2) (SZ t i) = n t i - m_blk t i)
    (hm_le : ∀ t i, m_blk t i ≤ n t i)
    (hnMax : ∀ t i, n t i ≤ nMax t)
    (hN_tendsto : Tendsto (fun t => ((∑ i : Fin (M t), n t i : ℕ) : ℝ)) atTop atTop)
    (hnMax_o : Tendsto (fun t => (nMax t : ℝ) / ((∑ i : Fin (M t), n t i : ℕ) : ℝ)) atTop (nhds 0))
    (hXZ : ∀ t z, 0 < z → z ≤ 1 →
      cssCosetGF (directSumBit (n t) (SX t)) (directSumBit (n t) (SZ t)) z =
        cssCosetGF (directSumBit (n t) (SZ t)) (directSumBit (n t) (SX t)) z)
    (hKm : ∀ t, K t ≤ ∑ i : Fin (M t), m_blk t i)
    (hsplit : ∀ t, mX t + mZ t = (∑ i : Fin (M t), m_blk t i) - K t)
    (hrate : ∀ t, rCSS δ + ε ≤ (K t : ℝ) / ((∑ i : Fin (M t), n t i : ℕ) : ℝ))
    (e : (t : ℕ) → CssQuotDualEquiv (directSumBit (n t) (SX t)) (directSumBit (n t) (SZ t))
      (directSumCSS_orth (n t) (SX t) (SZ t) (hcss t)) (∑ i : Fin (M t), m_blk t i)) :
    ∃ c > 0, ∃ t₀ : ℕ, ∀ t ≥ t₀,
      let N := ∑ i : Fin (M t), n t i
      let m := ∑ i : Fin (M t), m_blk t i
      ((Finset.univ.filter fun P : OuterCSS m (mX t) (mZ t) =>
          (∀ x ∈ bitDual (liftedCSS_Z (e t) P), x ∉ liftedCSS_X (e t) P →
            Nat.floor (δ * (N : ℝ)) ≤ bitWeight x) ∧
          (∀ z ∈ bitDual (liftedCSS_X (e t) P), z ∉ liftedCSS_Z (e t) P →
            Nat.floor (δ * (N : ℝ)) ≤ bitWeight z)).card : ℝ) /
        (Fintype.card (OuterCSS m (mX t) (mZ t)) : ℝ) ≤
      (2 : ℝ) ^ (-c * (N : ℝ)) := by
  have hcont := Metric.continuousAt_iff.mp (rCSS_continuousAt hδ0 (by linarith)) (ε / 3) (by positivity)
  obtain ⟨r, hr_pos, hr_ball⟩ := hcont
  let α : ℝ := max (δ / 2) (δ - r / 2)
  have hα0 : 0 < α := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hαδ : α < δ := max_lt (by linarith) (by linarith)
  have hα_dist : dist α δ < r := by
    change |α - δ| < r
    rw [abs_of_neg (by linarith)]
    have hge : δ - r / 2 ≤ α := le_max_right _ _
    linarith
  have hα_rate : rCSS α < rCSS δ + ε / 3 := by
    have h := hr_ball hα_dist
    rw [Real.dist_eq, abs_lt] at h
    linarith
  have hrCSS_pos : 0 < rCSS δ := rCSS_pos_of_le hδ0 hδ13
  let cη : ℝ := min ((δ - α) / 2) (α * ε / 24)
  have hcη_pos : 0 < cη := lt_min (by linarith) (by positivity)
  let N₀ : ℝ := max (max 1 (2 / (δ - α))) (max (48 / ε) (8 / ε))
  have hEvN : ∀ᶠ t in atTop, N₀ ≤ ((∑ i : Fin (M t), n t i : ℕ) : ℝ) :=
    hN_tendsto.eventually (eventually_ge_atTop N₀)
  have hEvR : ∀ᶠ t in atTop, (nMax t : ℝ) / ((∑ i : Fin (M t), n t i : ℕ) : ℝ) ≤ 2 * cη ^ 2 := by
    have hball := hnMax_o.eventually (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * cη ^ 2))
    refine hball.mono fun t ht => ?_
    rw [Real.dist_eq, sub_zero] at ht
    exact (le_abs_self _).trans ht.le
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp (hEvN.and hEvR)
  refine ⟨ε / 8, by positivity, t₀, fun t ht => ?_⟩
  set N := ∑ i : Fin (M t), n t i
  set m := ∑ i : Fin (M t), m_blk t i
  dsimp only
  obtain ⟨hN_ge, hR_le⟩ := ht₀ t ht
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_ge
  have hN_ge_wt : 2 / (δ - α) ≤ (N : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_ge
  have hN_ge_eta : 48 / ε ≤ (N : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN_ge
  have hN_ge_exp : 8 / ε ≤ (N : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_ge
  have hN1 : 1 ≤ N := by exact_mod_cast hN_ge1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hrate_N : (N : ℝ) * (rCSS δ + ε) ≤ (K t : ℝ) := by
    have h := (le_div_iff₀ hN_pos).mp (hrate t)
    linarith
  have h8 : (8 : ℝ) ≤ ε * (N : ℝ) := by
    have := (div_le_iff₀ hε).mp hN_ge_exp; linarith
  have hK_ge2 : 2 ≤ K t := by
    have hge2 : (2 : ℝ) ≤ (K t : ℝ) := by nlinarith
    exact_mod_cast hge2
  have hK1 : 1 ≤ K t := by omega
  have hm2 : 2 ≤ m := le_trans hK_ge2 (hKm t)
  have hrate_α : (N : ℝ) * rCSS α + (2 / 3 : ℝ) * ε * (N : ℝ) ≤ (K t : ℝ) := by nlinarith
  let η : ℝ := cη * (N : ℝ)
  have hη0 : 0 < η := mul_pos hcη_pos hN_pos
  have hcheb : (1 / 4 : ℝ) * (nMax t : ℝ) * (N : ℝ) ≤ (1 / 2 : ℝ) * η ^ 2 := by
    have h1 : (nMax t : ℝ) ≤ 2 * cη ^ 2 * (N : ℝ) := (div_le_iff₀ hN_pos).mp hR_le
    dsimp only [η]
    nlinarith
  have hwt_lt : α * (N : ℝ) + η < (Nat.floor (δ * (N : ℝ)) : ℝ) := by
    have hcη1 : cη ≤ (δ - α) / 2 := min_le_left _ _
    have hfl : δ * (N : ℝ) - 1 < (Nat.floor (δ * (N : ℝ)) : ℝ) :=
      Nat.sub_one_lt_floor (δ * (N : ℝ))
    have h2 : (2 : ℝ) ≤ (δ - α) * (N : ℝ) := by
      have := (div_le_iff₀ (by linarith : 0 < δ - α)).mp hN_ge_wt
      linarith
    dsimp only [η]
    nlinarith
  have hη_small : (1 / α) * η + 2 ≤ (1 / 12 : ℝ) * ε * (N : ℝ) := by
    have hcη2 : cη ≤ α * ε / 24 := min_le_right _ _
    have h1 : (1 / α) * cη ≤ ε / 24 := by
      have := mul_le_mul_of_nonneg_left hcη2 (by positivity : 0 ≤ 1 / α)
      have heq : (1 / α) * (α * ε / 24) = ε / 24 := by field_simp [hα0.ne']
      linarith
    have h2 : (48 : ℝ) ≤ ε * (N : ℝ) := by
      have := (div_le_iff₀ hε).mp hN_ge_eta
      linarith
    dsimp only [η]
    nlinarith
  have hfin := css_concat_barrier_directSum (n t) (m_blk t) (SX t) (SZ t) (hcss t) (hdim t)
    (hm_le t) hN1 (hnMax t) (hXZ t) (e t) hm2 hK1 (hKm t) (hsplit t)
    hα0 hαδ hδ13 hε hrate_α hη0 hcheb hwt_lt hη_small
  have hbound : 2 * (2 : ℝ) ^ (-(ε * (N : ℝ) / 4)) ≤ (2 : ℝ) ^ (-(ε / 8) * (N : ℝ)) := by
    calc (2 : ℝ) * (2 : ℝ) ^ (-(ε * (N : ℝ) / 4))
        = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(ε * (N : ℝ) / 4)) := by rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (1 + -(ε * (N : ℝ) / 4)) := (Real.rpow_add (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ (-(ε / 8) * (N : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact hfin.trans hbound

end InfoTheory.PaperProofs.CssStabilizerGvBarriers
