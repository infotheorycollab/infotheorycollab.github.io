import InfoTheory.PaperProofs.CssStabilizerGvBarriersSupport.SymplecticQuotient

/-!
# Direct-Sum Stabilizer and CSS Codes, Multiplicativity, Dual Bases, and CSS Distance Lifting

Formalizes:
- Direct sums of inner stabilizer codes `directSumStab n S`, their symplectic dual,
  dimension, coset decomposition, coset-leader weight additivity, and generating-function
  multiplicativity `cosetGF (directSumStab n S) z = ∏ i, cosetGF (S i) z` (`eq:L-factor`).
- Direct sums of inner CSS codes `directSumBit n SX`, `directSumBit n SZ`, their Euclidean
  dual, dimensions, coset decomposition, coset-leader weight additivity, and multiplicativity
  `cssCosetGF (directSumBit n SX) (directSumBit n SZ) z = ∏ i, cssCosetGF (SX i) (SZ i) z`.
- Nondegenerate Euclidean pairing on `(S_Z^⊥ / S_X) × (S_X^⊥ / S_Z)`, existence of dual-basis
  identifications `CssQuotDualEquiv`, lifted CSS codes `(S̃_X, S̃_Z)`, and the exact CSS
  distance-lifting identities (`eq:dist-lift-css`).
-/

open scoped BigOperators Classical
open Real Finset

namespace InfoTheory.PaperProofs.CssStabilizerGvBarriers

/-! ### Part 1: Block indexing and coset-weight basics -/

/-- Canonical index equivalence `(Σ i : Fin M, Fin (n i)) ≃ Fin (∑ i, n i)`. -/
noncomputable def blockEquiv {M : ℕ} (n : Fin M → ℕ) :
    (Σ i : Fin M, Fin (n i)) ≃ Fin (∑ i : Fin M, n i) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])

lemma cosetWeight_eq_zero_iff {n : ℕ} (S : PauliSubspace n) (C : PauliCoset S) :
    cosetWeight S C = 0 ↔ C = 0 := by
  constructor
  · intro hw
    obtain ⟨x, hxC, hwx⟩ := exists_coset_leader S C
    have hx0 : pauliWeight x.1 = 0 := hwx.trans hw
    have hx_zero : x.1 = 0 := by
      ext j
      · have hj : wt1 (x.1 j) = 0 := by
          have hsum := Finset.sum_eq_zero_iff.mp hx0 j (Finset.mem_univ j)
          exact hsum
        have hpair : x.1 j = 0 := by
          by_contra hne; simp [wt1, hne] at hj
        exact congrArg Prod.fst hpair
      · have hj : wt1 (x.1 j) = 0 := Finset.sum_eq_zero_iff.mp hx0 j (Finset.mem_univ j)
        have hpair : x.1 j = 0 := by
          by_contra hne; simp [wt1, hne] at hj
        exact congrArg Prod.snd hpair
    have hmk : Submodule.Quotient.mk x = C := (Finset.mem_filter.mp hxC).2
    rw [← hmk]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (by change x.1 ∈ S; rw [hx_zero]; exact S.zero_mem)
  · rintro rfl; exact cosetWeight_zero S

lemma cosetWeight_le_n {n : ℕ} (S : PauliSubspace n) (C : PauliCoset S) :
    cosetWeight S C ≤ n := by
  obtain ⟨x, hxC, hwx⟩ := exists_coset_leader S C
  rw [← hwx]
  calc pauliWeight x.1 = ∑ j : Fin n, wt1 (x.1 j) := rfl
    _ ≤ ∑ _j : Fin n, 1 := Finset.sum_le_sum fun j _ => by unfold wt1; split_ifs <;> omega
    _ = n := by simp

lemma exists_css_coset_leader {n : ℕ} (SX SZ : BitSubspace n) (C : CssCoset SX SZ) :
    ∃ x ∈ cssCosetElems SX SZ C, bitWeight x.1 = cssCosetWeight SX SZ C := by
  classical
  obtain ⟨x, hx, h⟩ := Finset.exists_mem_eq_inf' (cssCosetElems_nonempty SX SZ C)
    (fun y : bitDual SZ => bitWeight y.1)
  exact ⟨x, hx, h.symm⟩

lemma cssCosetWeight_eq_zero_iff {n : ℕ} (SX SZ : BitSubspace n) (C : CssCoset SX SZ) :
    cssCosetWeight SX SZ C = 0 ↔ C = 0 := by
  constructor
  · intro hw
    obtain ⟨x, hxC, hwx⟩ := exists_css_coset_leader SX SZ C
    have hx0 : bitWeight x.1 = 0 := hwx.trans hw
    have hx_zero : x.1 = 0 := by
      ext j
      have hj : bitWt1 (x.1 j) = 0 := Finset.sum_eq_zero_iff.mp hx0 j (Finset.mem_univ j)
      simpa [bitWt1] using hj
    have hmk : Submodule.Quotient.mk x = C := (Finset.mem_filter.mp hxC).2
    rw [← hmk]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (by change x.1 ∈ SX; rw [hx_zero]; exact SX.zero_mem)
  · rintro rfl; exact cssCosetWeight_zero SX SZ

lemma cssCosetWeight_le_n {n : ℕ} (SX SZ : BitSubspace n) (C : CssCoset SX SZ) :
    cssCosetWeight SX SZ C ≤ n := by
  obtain ⟨x, _, hwx⟩ := exists_css_coset_leader SX SZ C
  rw [← hwx]
  exact bitWeight_le x.1

/-! ### Part 2: Direct sum of inner stabilizer codes and multiplicativity (`eq:L-factor`) -/

/-- Block decomposition linear equivalence `PauliVec (∑ i, n i) ≃ₗ[ZMod 2] ∀ i, PauliVec (n i)`. -/
noncomputable def pauliBlockEquiv {M : ℕ} (n : Fin M → ℕ) :
    PauliVec (∑ i : Fin M, n i) ≃ₗ[ZMod 2] (∀ i : Fin M, PauliVec (n i)) where
  toFun x i j := x (blockEquiv n ⟨i, j⟩)
  invFun f k := f ((blockEquiv n).symm k).1 ((blockEquiv n).symm k).2
  left_inv x := by ext k <;> simp
  right_inv f := by
    ext i j
    · dsimp only
      generalize h : (blockEquiv n).symm (blockEquiv n ⟨i, j⟩) = p
      have hp : p = ⟨i, j⟩ := h ▸ (blockEquiv n).symm_apply_apply ⟨i, j⟩
      subst hp; rfl
    · dsimp only
      generalize h : (blockEquiv n).symm (blockEquiv n ⟨i, j⟩) = p
      have hp : p = ⟨i, j⟩ := h ▸ (blockEquiv n).symm_apply_apply ⟨i, j⟩
      subst hp; rfl
  map_add' x y := by ext i j <;> rfl
  map_smul' c x := by ext i j <;> rfl

lemma pauliBlockEquiv_symp {M : ℕ} (n : Fin M → ℕ) (x y : PauliVec (∑ i : Fin M, n i)) :
    symp x y = ∑ i : Fin M, symp (pauliBlockEquiv n x i) (pauliBlockEquiv n y i) := by
  unfold symp
  rw [← Equiv.sum_comp (blockEquiv n)]
  exact Fintype.sum_sigma (fun p : Σ i : Fin M, Fin (n i) =>
    symp1 (x (blockEquiv n p)) (y (blockEquiv n p)))

lemma pauliBlockEquiv_weight {M : ℕ} (n : Fin M → ℕ) (x : PauliVec (∑ i : Fin M, n i)) :
    pauliWeight x = ∑ i : Fin M, pauliWeight (pauliBlockEquiv n x i) := by
  unfold pauliWeight
  rw [← Equiv.sum_comp (blockEquiv n)]
  exact Fintype.sum_sigma (fun p : Σ i : Fin M, Fin (n i) => wt1 (x (blockEquiv n p)))

/-- Direct sum `⨁_i S_i` of inner stabilizer codes `S_i : PauliSubspace (n i)`. -/
noncomputable def directSumStab {M : ℕ} (n : Fin M → ℕ) (S : ∀ i : Fin M, PauliSubspace (n i)) :
    PauliSubspace (∑ i : Fin M, n i) :=
  (Submodule.pi Set.univ S).comap (pauliBlockEquiv n).toLinearMap

lemma mem_directSumStab_iff {M : ℕ} (n : Fin M → ℕ) (S : ∀ i : Fin M, PauliSubspace (n i))
    (x : PauliVec (∑ i : Fin M, n i)) :
    x ∈ directSumStab n S ↔ ∀ i : Fin M, pauliBlockEquiv n x i ∈ S i := by
  simp [directSumStab]

/-- Symplectic dual of a direct sum is the direct sum of symplectic duals. -/
theorem directSumStab_dual {M : ℕ} (n : Fin M → ℕ) (S : ∀ i : Fin M, PauliSubspace (n i)) :
    sympDual (directSumStab n S) = directSumStab n (fun i => sympDual (S i)) := by
  ext x
  rw [mem_sympDual_iff, mem_directSumStab_iff]
  constructor
  · intro hx i
    rw [mem_sympDual_iff]
    intro u hu
    let f : ∀ j : Fin M, PauliVec (n j) := fun j => if h : j = i then h ▸ u else 0
    let y : PauliVec (∑ j : Fin M, n j) := (pauliBlockEquiv n).symm f
    have hy : y ∈ directSumStab n S := by
      rw [mem_directSumStab_iff]
      intro j
      simp only [y, LinearEquiv.apply_symm_apply, f]
      split_ifs with h
      · subst h; exact hu
      · exact (S j).zero_mem
    have h0 := hx y hy
    rw [pauliBlockEquiv_symp] at h0
    have hsingle : ∑ j : Fin M, symp (pauliBlockEquiv n y j) (pauliBlockEquiv n x j) =
        symp u (pauliBlockEquiv n x i) := by
      rw [Finset.sum_eq_single i]
      · simp [y, f]
      · intro j _ hji
        simp [y, f, hji, symp, symp1]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rwa [hsingle] at h0
  · intro hx y hy
    rw [mem_directSumStab_iff] at hy
    rw [pauliBlockEquiv_symp]
    exact Finset.sum_eq_zero fun i _ => mem_sympDual_iff.mp (hx i) _ (hy i)

/-- Direct sum of isotropic subspaces is isotropic. -/
theorem directSumStab_isotropic {M : ℕ} (n : Fin M → ℕ) (S : ∀ i : Fin M, PauliSubspace (n i))
    (hiso : ∀ i, S i ≤ sympDual (S i)) :
    directSumStab n S ≤ sympDual (directSumStab n S) := by
  rw [directSumStab_dual]
  intro x hx
  rw [mem_directSumStab_iff] at hx ⊢
  exact fun i => hiso i (hx i)

/-- Dimension of a direct sum of Pauli subspaces. -/
theorem directSumStab_finrank {M : ℕ} (n : Fin M → ℕ) (S : ∀ i : Fin M, PauliSubspace (n i)) :
    Module.finrank (ZMod 2) (directSumStab n S) = ∑ i : Fin M, Module.finrank (ZMod 2) (S i) := by
  let e : directSumStab n S ≃ₗ[ZMod 2] (∀ i : Fin M, S i) :=
    { toFun := fun x i => ⟨pauliBlockEquiv n x.1 i, (mem_directSumStab_iff n S x.1).mp x.2 i⟩
      invFun := fun f => ⟨(pauliBlockEquiv n).symm (fun i => (f i).1),
        (mem_directSumStab_iff n S _).mpr fun i => by simp [(f i).2]⟩
      left_inv := fun x => by ext k <;> simp
      right_inv := fun f => by ext i j <;> simp
      map_add' := fun x y => by ext i j <;> rfl
      map_smul' := fun c x => by ext i j <;> rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

lemma directSumStab_dim {M : ℕ} (n m : Fin M → ℕ) (S : ∀ i : Fin M, PauliSubspace (n i))
    (hdim : ∀ i, Module.finrank (ZMod 2) (S i) = n i - m i) (hm : ∀ i, m i ≤ n i) :
    Module.finrank (ZMod 2) (directSumStab n S) = (∑ i : Fin M, n i) - (∑ i : Fin M, m i) := by
  rw [directSumStab_finrank]
  have hle : ∑ i : Fin M, m i ≤ ∑ i : Fin M, n i := Finset.sum_le_sum fun i _ => hm i
  have hadd : (∑ i : Fin M, Module.finrank (ZMod 2) (S i)) + (∑ i : Fin M, m i) =
      ∑ i : Fin M, n i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdim i]; exact Nat.sub_add_cancel (hm i)
  omega

/-- Linear equivalence `PauliCoset (directSumStab n S) ≃ₗ[ZMod 2] ∀ i, PauliCoset (S i)`. -/
noncomputable def directSumStabCosetEquiv {M : ℕ} (n : Fin M → ℕ)
    (S : ∀ i : Fin M, PauliSubspace (n i)) :
    PauliCoset (directSumStab n S) ≃ₗ[ZMod 2] (∀ i : Fin M, PauliCoset (S i)) := by
  let toFunLin : sympDual (directSumStab n S) →ₗ[ZMod 2] (∀ i : Fin M, PauliCoset (S i)) :=
    { toFun := fun x i => Submodule.Quotient.mk ⟨pauliBlockEquiv n x.1 i, by
        have hx : x.1 ∈ directSumStab n (fun j => sympDual (S j)) := directSumStab_dual n S ▸ x.2
        exact (mem_directSumStab_iff n _ x.1).mp hx i⟩
      map_add' := fun x y => by
        ext i; rw [Pi.add_apply, ← Submodule.Quotient.mk_add]; rfl
      map_smul' := fun c x => by
        ext i; rw [RingHom.id_apply, Pi.smul_apply, ← Submodule.Quotient.mk_smul]; rfl }
  have hker : stabInDual (directSumStab n S) ≤ LinearMap.ker toFunLin := by
    intro x hx
    rw [LinearMap.mem_ker]
    ext i
    have hx' : ∀ j, pauliBlockEquiv n x.1 j ∈ S j := (mem_directSumStab_iff n S x.1).mp hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hx' i)
  let liftLin : PauliCoset (directSumStab n S) →ₗ[ZMod 2] (∀ i : Fin M, PauliCoset (S i)) :=
    { toFun := fun C => Quotient.liftOn C (fun x => toFunLin x) (fun x y hxy => by
        have hsub : x - y ∈ stabInDual (directSumStab n S) :=
          (Submodule.quotientRel_def (stabInDual (directSumStab n S))).mp hxy
        have h0 : toFunLin (x - y) = 0 := hker hsub
        rw [map_sub] at h0
        ext i; exact sub_eq_zero.mp (congrFun h0 i))
      map_add' := fun C₁ C₂ => by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ C₁
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ C₂
        exact map_add toFunLin x y
      map_smul' := fun c C => by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ C
        exact map_smul toFunLin c x }
  have hinj : Function.Injective liftLin := by
    rw [injective_iff_map_eq_zero]
    intro C hC
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ C
    rw [Submodule.Quotient.mk_eq_zero]
    change x.1 ∈ directSumStab n S
    rw [mem_directSumStab_iff]
    intro i
    have hi : toFunLin x i = 0 := congrFun hC i
    exact (Submodule.Quotient.mk_eq_zero (stabInDual (S i))).mp hi
  have hsurj : Function.Surjective liftLin := by
    intro f
    choose rep hrep using fun i => Submodule.Quotient.mk_surjective (stabInDual (S i)) (f i)
    let x : PauliVec (∑ i : Fin M, n i) := (pauliBlockEquiv n).symm (fun i => (rep i).1)
    have hxD : x ∈ sympDual (directSumStab n S) := by
      rw [directSumStab_dual, mem_directSumStab_iff]
      intro i
      simp only [x, LinearEquiv.apply_symm_apply]
      exact (rep i).2
    refine ⟨Submodule.Quotient.mk ⟨x, hxD⟩, ?_⟩
    ext i
    change Submodule.Quotient.mk ⟨pauliBlockEquiv n x i, _⟩ = f i
    have hxeq : (⟨pauliBlockEquiv n x i, by
        have h : x ∈ directSumStab n (fun j => sympDual (S j)) := directSumStab_dual n S ▸ hxD
        exact (mem_directSumStab_iff n _ x).mp h i⟩ :
        sympDual (S i)) = rep i := by
      apply Subtype.ext; simp [x]
    rw [hxeq, hrep i]
  exact LinearEquiv.ofBijective liftLin ⟨hinj, hsurj⟩

lemma directSumStabCosetEquiv_mk {M : ℕ} (n : Fin M → ℕ)
    (S : ∀ i : Fin M, PauliSubspace (n i)) (x : sympDual (directSumStab n S)) (i : Fin M) :
    directSumStabCosetEquiv n S (Submodule.Quotient.mk x) i =
      Submodule.Quotient.mk ⟨pauliBlockEquiv n x.1 i, by
        have hx : x.1 ∈ directSumStab n (fun j => sympDual (S j)) := directSumStab_dual n S ▸ x.2
        exact (mem_directSumStab_iff n _ x.1).mp hx i⟩ := rfl

/-- Additivity of coset-leader weight across a direct sum of stabilizer codes. -/
theorem directSumStab_cosetWeight {M : ℕ} (n : Fin M → ℕ)
    (S : ∀ i : Fin M, PauliSubspace (n i)) (C : PauliCoset (directSumStab n S)) :
    cosetWeight (directSumStab n S) C =
      ∑ i : Fin M, cosetWeight (S i) (directSumStabCosetEquiv n S C i) := by
  apply le_antisymm
  · choose rep hrep_mem hrep_wt using fun i =>
      exists_coset_leader (S i) (directSumStabCosetEquiv n S C i)
    let x : PauliVec (∑ i : Fin M, n i) := (pauliBlockEquiv n).symm (fun i => (rep i).1)
    have hxD : x ∈ sympDual (directSumStab n S) := by
      rw [directSumStab_dual, mem_directSumStab_iff]
      intro i; simp only [x, LinearEquiv.apply_symm_apply]; exact (rep i).2
    have hmk : Submodule.Quotient.mk ⟨x, hxD⟩ = C := by
      apply (directSumStabCosetEquiv n S).injective
      ext i
      rw [directSumStabCosetEquiv_mk]
      have hxeq : (⟨pauliBlockEquiv n x i, by
          have h : x ∈ directSumStab n (fun j => sympDual (S j)) := directSumStab_dual n S ▸ hxD
          exact (mem_directSumStab_iff n _ x).mp h i⟩ :
          sympDual (S i)) = rep i := by
        apply Subtype.ext; simp [x]
      rw [hxeq]
      exact (Finset.mem_filter.mp (hrep_mem i)).2
    calc cosetWeight (directSumStab n S) C
        = cosetWeight (directSumStab n S) (Submodule.Quotient.mk ⟨x, hxD⟩) := by rw [hmk]
      _ ≤ pauliWeight x := cosetWeight_le (directSumStab n S) ⟨x, hxD⟩
      _ = ∑ i : Fin M, pauliWeight (pauliBlockEquiv n x i) := pauliBlockEquiv_weight n x
      _ = ∑ i : Fin M, cosetWeight (S i) (directSumStabCosetEquiv n S C i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [x, LinearEquiv.apply_symm_apply]
          exact hrep_wt i
  · obtain ⟨x, hxC, hwx⟩ := exists_coset_leader (directSumStab n S) C
    have hmk : Submodule.Quotient.mk x = C := (Finset.mem_filter.mp hxC).2
    rw [← hwx, pauliBlockEquiv_weight n x.1]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← hmk, directSumStabCosetEquiv_mk]
    exact cosetWeight_le (S i) _

private lemma pow_sum_eq_prod_pow {ι : Type*} (s : Finset ι) (z : ℝ) (f : ι → ℕ) :
    z ^ (∑ i ∈ s, f i) = ∏ i ∈ s, z ^ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, pow_add, ih]

/-- **Multiplicativity of the stabilizer coset-leader generating function (`eq:L-factor`):**
`L(z) = ∏_{i=1}^M L_i(z)` for any direct sum `S = ⨁_i S_i`. -/
theorem directSumStab_cosetGF {M : ℕ} (n : Fin M → ℕ)
    (S : ∀ i : Fin M, PauliSubspace (n i)) (z : ℝ) :
    cosetGF (directSumStab n S) z = ∏ i : Fin M, cosetGF (S i) z := by
  unfold cosetGF
  calc ∑ C : PauliCoset (directSumStab n S), z ^ cosetWeight (directSumStab n S) C
      = ∑ C : PauliCoset (directSumStab n S),
          z ^ (∑ i : Fin M, cosetWeight (S i) (directSumStabCosetEquiv n S C i)) := by
        refine Finset.sum_congr rfl fun C _ => by rw [directSumStab_cosetWeight]
    _ = ∑ f : (∀ i : Fin M, PauliCoset (S i)),
          z ^ (∑ i : Fin M, cosetWeight (S i) (f i)) :=
        Equiv.sum_comp (directSumStabCosetEquiv n S).toEquiv
          (fun f => z ^ (∑ i : Fin M, cosetWeight (S i) (f i)))
    _ = ∑ f : (∀ i : Fin M, PauliCoset (S i)),
          ∏ i : Fin M, z ^ cosetWeight (S i) (f i) := by
        refine Finset.sum_congr rfl fun f _ => pow_sum_eq_prod_pow _ _ _
    _ = ∏ i : Fin M, ∑ c : PauliCoset (S i), z ^ cosetWeight (S i) c :=
        (Fintype.prod_sum (fun i c => z ^ cosetWeight (S i) c)).symm

/-- Blockwise symplectic isomorphism on the direct-sum quotient `PauliCoset (directSumStab n S)`. -/
noncomputable def directSumSympQuotEquiv {M : ℕ} (n m : Fin M → ℕ)
    (S : ∀ i : Fin M, PauliSubspace (n i)) (hiso : ∀ i, S i ≤ sympDual (S i))
    (e : ∀ i, SympQuotEquiv (S i) (hiso i) (m i)) :
    SympQuotEquiv (directSumStab n S) (directSumStab_isotropic n S hiso) (∑ i : Fin M, m i) where
  equiv :=
    (directSumStabCosetEquiv n S).trans
      ((LinearEquiv.piCongrRight (fun i => (e i).equiv)).trans (pauliBlockEquiv m).symm)
  map_symp C₁ C₂ := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ C₁
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ C₂
    rw [quotSymp_mk, pauliBlockEquiv_symp m, pauliBlockEquiv_symp n]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.piCongrRight_apply, directSumStabCosetEquiv_mk]
    exact (e i).map_symp_mk _ _

/-! ### Part 3: Direct sum of CSS codes and multiplicativity -/

/-- Block decomposition linear equivalence `BitVector (∑ i, n i) ≃ₗ[ZMod 2] ∀ i, BitVector (n i)`. -/
noncomputable def bitBlockEquiv {M : ℕ} (n : Fin M → ℕ) :
    BitVector (∑ i : Fin M, n i) ≃ₗ[ZMod 2] (∀ i : Fin M, BitVector (n i)) where
  toFun x i j := x (blockEquiv n ⟨i, j⟩)
  invFun f k := f ((blockEquiv n).symm k).1 ((blockEquiv n).symm k).2
  left_inv x := by ext k; simp
  right_inv f := by
    ext i j
    dsimp only
    generalize h : (blockEquiv n).symm (blockEquiv n ⟨i, j⟩) = p
    have hp : p = ⟨i, j⟩ := h ▸ (blockEquiv n).symm_apply_apply ⟨i, j⟩
    subst hp; rfl
  map_add' x y := by ext i j; rfl
  map_smul' c x := by ext i j; rfl

lemma bitBlockEquiv_dot {M : ℕ} (n : Fin M → ℕ) (x y : BitVector (∑ i : Fin M, n i)) :
    x ⬝ᵥ y = ∑ i : Fin M, (bitBlockEquiv n x i) ⬝ᵥ (bitBlockEquiv n y i) := by
  unfold dotProduct
  rw [← Equiv.sum_comp (blockEquiv n)]
  exact Fintype.sum_sigma (fun p : Σ i : Fin M, Fin (n i) =>
    x (blockEquiv n p) * y (blockEquiv n p))

lemma bitBlockEquiv_weight {M : ℕ} (n : Fin M → ℕ) (x : BitVector (∑ i : Fin M, n i)) :
    bitWeight x = ∑ i : Fin M, bitWeight (bitBlockEquiv n x i) := by
  unfold bitWeight
  rw [← Equiv.sum_comp (blockEquiv n)]
  exact Fintype.sum_sigma (fun p : Σ i : Fin M, Fin (n i) => bitWt1 (x (blockEquiv n p)))

/-- Direct sum `⨁_i U_i` of binary subspaces `U_i : BitSubspace (n i)`. -/
noncomputable def directSumBit {M : ℕ} (n : Fin M → ℕ) (U : ∀ i : Fin M, BitSubspace (n i)) :
    BitSubspace (∑ i : Fin M, n i) :=
  (Submodule.pi Set.univ U).comap (bitBlockEquiv n).toLinearMap

lemma mem_directSumBit_iff {M : ℕ} (n : Fin M → ℕ) (U : ∀ i : Fin M, BitSubspace (n i))
    (x : BitVector (∑ i : Fin M, n i)) :
    x ∈ directSumBit n U ↔ ∀ i : Fin M, bitBlockEquiv n x i ∈ U i := by
  simp [directSumBit]

/-- Euclidean dual of a direct sum is the direct sum of Euclidean duals. -/
theorem directSumBit_dual {M : ℕ} (n : Fin M → ℕ) (U : ∀ i : Fin M, BitSubspace (n i)) :
    bitDual (directSumBit n U) = directSumBit n (fun i => bitDual (U i)) := by
  ext x
  rw [mem_bitDual_iff, mem_directSumBit_iff]
  constructor
  · intro hx i
    rw [mem_bitDual_iff]
    intro u hu
    let f : ∀ j : Fin M, BitVector (n j) := fun j => if h : j = i then h ▸ u else 0
    let y : BitVector (∑ j : Fin M, n j) := (bitBlockEquiv n).symm f
    have hy : y ∈ directSumBit n U := by
      rw [mem_directSumBit_iff]
      intro j
      simp only [y, LinearEquiv.apply_symm_apply, f]
      split_ifs with h
      · subst h; exact hu
      · exact (U j).zero_mem
    have h0 := hx y hy
    rw [bitBlockEquiv_dot] at h0
    have hsingle : ∑ j : Fin M, bitBlockEquiv n y j ⬝ᵥ bitBlockEquiv n x j =
        u ⬝ᵥ bitBlockEquiv n x i := by
      rw [Finset.sum_eq_single i]
      · simp [y, f]
      · intro j _ hji; simp [y, f, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rwa [hsingle] at h0
  · intro hx y hy
    rw [mem_directSumBit_iff] at hy
    rw [bitBlockEquiv_dot]
    exact Finset.sum_eq_zero fun i _ => mem_bitDual_iff.mp (hx i) _ (hy i)

theorem directSumCSS_orth {M : ℕ} (n : Fin M → ℕ) (SX SZ : ∀ i : Fin M, BitSubspace (n i))
    (hcss : ∀ i, SX i ≤ bitDual (SZ i)) :
    directSumBit n SX ≤ bitDual (directSumBit n SZ) := by
  rw [directSumBit_dual]
  intro x hx
  rw [mem_directSumBit_iff] at hx ⊢
  exact fun i => hcss i (hx i)

theorem directSumBit_finrank {M : ℕ} (n : Fin M → ℕ) (U : ∀ i : Fin M, BitSubspace (n i)) :
    Module.finrank (ZMod 2) (directSumBit n U) = ∑ i : Fin M, Module.finrank (ZMod 2) (U i) := by
  let e : directSumBit n U ≃ₗ[ZMod 2] (∀ i : Fin M, U i) :=
    { toFun := fun x i => ⟨bitBlockEquiv n x.1 i, (mem_directSumBit_iff n U x.1).mp x.2 i⟩
      invFun := fun f => ⟨(bitBlockEquiv n).symm (fun i => (f i).1),
        (mem_directSumBit_iff n U _).mpr fun i => by simp [(f i).2]⟩
      left_inv := fun x => by ext k; simp
      right_inv := fun f => by ext i j; simp
      map_add' := fun x y => by ext i j; rfl
      map_smul' := fun c x => by ext i j; rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

lemma directSumCSS_dim {M : ℕ} (n m : Fin M → ℕ) (SX SZ : ∀ i : Fin M, BitSubspace (n i))
    (hsum : ∀ i, Module.finrank (ZMod 2) (SX i) + Module.finrank (ZMod 2) (SZ i) = n i - m i)
    (hm : ∀ i, m i ≤ n i) :
    Module.finrank (ZMod 2) (directSumBit n SX) + Module.finrank (ZMod 2) (directSumBit n SZ) =
      (∑ i : Fin M, n i) - (∑ i : Fin M, m i) := by
  rw [directSumBit_finrank, directSumBit_finrank]
  have hadd : (∑ i : Fin M, Module.finrank (ZMod 2) (SX i)) +
      (∑ i : Fin M, Module.finrank (ZMod 2) (SZ i)) + (∑ i : Fin M, m i) =
      ∑ i : Fin M, n i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsum i]; exact Nat.sub_add_cancel (hm i)
  omega

/-- Linear equivalence `CssCoset (directSumBit n SX) (directSumBit n SZ) ≃ₗ ∀ i, CssCoset (SX i) (SZ i)`. -/
noncomputable def directSumCssCosetEquiv {M : ℕ} (n : Fin M → ℕ)
    (SX SZ : ∀ i : Fin M, BitSubspace (n i)) :
    CssCoset (directSumBit n SX) (directSumBit n SZ) ≃ₗ[ZMod 2]
      (∀ i : Fin M, CssCoset (SX i) (SZ i)) := by
  let toFunLin : bitDual (directSumBit n SZ) →ₗ[ZMod 2] (∀ i : Fin M, CssCoset (SX i) (SZ i)) :=
    { toFun := fun x i => Submodule.Quotient.mk ⟨bitBlockEquiv n x.1 i, by
        have hx : x.1 ∈ directSumBit n (fun j => bitDual (SZ j)) := directSumBit_dual n SZ ▸ x.2
        exact (mem_directSumBit_iff n _ x.1).mp hx i⟩
      map_add' := fun x y => by ext i; rw [Pi.add_apply, ← Submodule.Quotient.mk_add]; rfl
      map_smul' := fun c x => by
        ext i; rw [RingHom.id_apply, Pi.smul_apply, ← Submodule.Quotient.mk_smul]; rfl }
  have hker : cssInDual (directSumBit n SX) (directSumBit n SZ) ≤ LinearMap.ker toFunLin := by
    intro x hx
    rw [LinearMap.mem_ker]
    ext i
    have hx' : ∀ j, bitBlockEquiv n x.1 j ∈ SX j := (mem_directSumBit_iff n SX x.1).mp hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hx' i)
  let liftLin : CssCoset (directSumBit n SX) (directSumBit n SZ) →ₗ[ZMod 2]
      (∀ i : Fin M, CssCoset (SX i) (SZ i)) :=
    { toFun := fun C => Quotient.liftOn C (fun x => toFunLin x) (fun x y hxy => by
        have hsub : x - y ∈ cssInDual (directSumBit n SX) (directSumBit n SZ) :=
          (Submodule.quotientRel_def (cssInDual (directSumBit n SX) (directSumBit n SZ))).mp hxy
        have h0 : toFunLin (x - y) = 0 := hker hsub
        rw [map_sub] at h0
        ext i; exact sub_eq_zero.mp (congrFun h0 i))
      map_add' := fun C₁ C₂ => by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ C₁
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ C₂
        exact map_add toFunLin x y
      map_smul' := fun c C => by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ C
        exact map_smul toFunLin c x }
  have hinj : Function.Injective liftLin := by
    rw [injective_iff_map_eq_zero]
    intro C hC
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ C
    rw [Submodule.Quotient.mk_eq_zero]
    change x.1 ∈ directSumBit n SX
    rw [mem_directSumBit_iff]
    intro i
    exact (Submodule.Quotient.mk_eq_zero (cssInDual (SX i) (SZ i))).mp (congrFun hC i)
  have hsurj : Function.Surjective liftLin := by
    intro f
    choose rep hrep using fun i => Submodule.Quotient.mk_surjective (cssInDual (SX i) (SZ i)) (f i)
    let x : BitVector (∑ i : Fin M, n i) := (bitBlockEquiv n).symm (fun i => (rep i).1)
    have hxD : x ∈ bitDual (directSumBit n SZ) := by
      rw [directSumBit_dual, mem_directSumBit_iff]
      intro i; simp only [x, LinearEquiv.apply_symm_apply]; exact (rep i).2
    refine ⟨Submodule.Quotient.mk ⟨x, hxD⟩, ?_⟩
    ext i
    change Submodule.Quotient.mk ⟨bitBlockEquiv n x i, _⟩ = f i
    have hxeq : (⟨bitBlockEquiv n x i, by
        have h : x ∈ directSumBit n (fun j => bitDual (SZ j)) := directSumBit_dual n SZ ▸ hxD
        exact (mem_directSumBit_iff n _ x).mp h i⟩ :
        bitDual (SZ i)) = rep i := by apply Subtype.ext; simp [x]
    rw [hxeq, hrep i]
  exact LinearEquiv.ofBijective liftLin ⟨hinj, hsurj⟩

lemma directSumCssCosetEquiv_mk {M : ℕ} (n : Fin M → ℕ)
    (SX SZ : ∀ i : Fin M, BitSubspace (n i)) (x : bitDual (directSumBit n SZ)) (i : Fin M) :
    directSumCssCosetEquiv n SX SZ (Submodule.Quotient.mk x) i =
      Submodule.Quotient.mk ⟨bitBlockEquiv n x.1 i, by
        have hx : x.1 ∈ directSumBit n (fun j => bitDual (SZ j)) := directSumBit_dual n SZ ▸ x.2
        exact (mem_directSumBit_iff n _ x.1).mp hx i⟩ := rfl

/-- Additivity of CSS coset-leader Hamming weight across a direct sum. -/
theorem directSumCss_cosetWeight {M : ℕ} (n : Fin M → ℕ)
    (SX SZ : ∀ i : Fin M, BitSubspace (n i))
    (C : CssCoset (directSumBit n SX) (directSumBit n SZ)) :
    cssCosetWeight (directSumBit n SX) (directSumBit n SZ) C =
      ∑ i : Fin M, cssCosetWeight (SX i) (SZ i) (directSumCssCosetEquiv n SX SZ C i) := by
  apply le_antisymm
  · choose rep hrep_mem hrep_wt using fun i =>
      exists_css_coset_leader (SX i) (SZ i) (directSumCssCosetEquiv n SX SZ C i)
    let x : BitVector (∑ i : Fin M, n i) := (bitBlockEquiv n).symm (fun i => (rep i).1)
    have hxD : x ∈ bitDual (directSumBit n SZ) := by
      rw [directSumBit_dual, mem_directSumBit_iff]
      intro i; simp only [x, LinearEquiv.apply_symm_apply]; exact (rep i).2
    have hmk : Submodule.Quotient.mk ⟨x, hxD⟩ = C := by
      apply (directSumCssCosetEquiv n SX SZ).injective
      ext i
      rw [directSumCssCosetEquiv_mk]
      have hxeq : (⟨bitBlockEquiv n x i, by
          have h : x ∈ directSumBit n (fun j => bitDual (SZ j)) := directSumBit_dual n SZ ▸ hxD
          exact (mem_directSumBit_iff n _ x).mp h i⟩ :
          bitDual (SZ i)) = rep i := by apply Subtype.ext; simp [x]
      rw [hxeq]
      exact (Finset.mem_filter.mp (hrep_mem i)).2
    calc cssCosetWeight (directSumBit n SX) (directSumBit n SZ) C
        = cssCosetWeight (directSumBit n SX) (directSumBit n SZ) (Submodule.Quotient.mk ⟨x, hxD⟩) := by
          rw [hmk]
      _ ≤ bitWeight x := cssCosetWeight_le _ _ ⟨x, hxD⟩
      _ = ∑ i : Fin M, bitWeight (bitBlockEquiv n x i) := bitBlockEquiv_weight n x
      _ = ∑ i : Fin M, cssCosetWeight (SX i) (SZ i) (directSumCssCosetEquiv n SX SZ C i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [x, LinearEquiv.apply_symm_apply]
          exact hrep_wt i
  · obtain ⟨x, hxC, hwx⟩ := exists_css_coset_leader (directSumBit n SX) (directSumBit n SZ) C
    have hmk : Submodule.Quotient.mk x = C := (Finset.mem_filter.mp hxC).2
    rw [← hwx, bitBlockEquiv_weight n x.1]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← hmk, directSumCssCosetEquiv_mk]
    exact cssCosetWeight_le (SX i) (SZ i) _

/-- **Multiplicativity of the CSS coset-leader generating function:**
`L_X(z) = ∏_i L_{X,i}(z)` (and symmetrically `L_Z(z) = ∏_i L_{Z,i}(z)`). -/
theorem directSumCss_cosetGF {M : ℕ} (n : Fin M → ℕ)
    (SX SZ : ∀ i : Fin M, BitSubspace (n i)) (z : ℝ) :
    cssCosetGF (directSumBit n SX) (directSumBit n SZ) z =
      ∏ i : Fin M, cssCosetGF (SX i) (SZ i) z := by
  unfold cssCosetGF
  calc ∑ C : CssCoset (directSumBit n SX) (directSumBit n SZ),
          z ^ cssCosetWeight (directSumBit n SX) (directSumBit n SZ) C
      = ∑ C : CssCoset (directSumBit n SX) (directSumBit n SZ),
          z ^ (∑ i : Fin M, cssCosetWeight (SX i) (SZ i) (directSumCssCosetEquiv n SX SZ C i)) := by
        refine Finset.sum_congr rfl fun C _ => by rw [directSumCss_cosetWeight]
    _ = ∑ f : (∀ i : Fin M, CssCoset (SX i) (SZ i)),
          z ^ (∑ i : Fin M, cssCosetWeight (SX i) (SZ i) (f i)) :=
        Equiv.sum_comp (directSumCssCosetEquiv n SX SZ).toEquiv
          (fun f => z ^ (∑ i : Fin M, cssCosetWeight (SX i) (SZ i) (f i)))
    _ = ∑ f : (∀ i : Fin M, CssCoset (SX i) (SZ i)),
          ∏ i : Fin M, z ^ cssCosetWeight (SX i) (SZ i) (f i) := by
        refine Finset.sum_congr rfl fun f _ => pow_sum_eq_prod_pow _ _ _
    _ = ∏ i : Fin M, ∑ c : CssCoset (SX i) (SZ i), z ^ cssCosetWeight (SX i) (SZ i) c :=
        (Fintype.prod_sum (fun i c => z ^ cssCosetWeight (SX i) (SZ i) c)).symm

/-! ### Part 4: Dual-basis identification and CSS distance lifting (`eq:dist-lift-css`) -/

private lemma css_orth_symm {n : ℕ} {SX SZ : BitSubspace n} (hcss : SX ≤ bitDual SZ) :
    SZ ≤ bitDual SX := by
  intro z hz
  rw [mem_bitDual_iff]
  intro x hx
  rw [dotProduct_comm]
  exact mem_bitDual_iff.mp (hcss hx) z hz

private lemma dot_quot_well_defined {n : ℕ} (SX SZ : BitSubspace n) (_hcss : SX ≤ bitDual SZ)
    {x₁ x₂ : bitDual SZ} {z₁ z₂ : bitDual SX}
    (hx : x₁ - x₂ ∈ cssInDual SX SZ) (hz : z₁ - z₂ ∈ cssInDual SZ SX) :
    x₁.1 ⬝ᵥ z₁.1 = x₂.1 ⬝ᵥ z₂.1 := by
  have h1 : (x₁.1 - x₂.1) ⬝ᵥ z₁.1 = 0 := mem_bitDual_iff.mp z₁.2 _ hx
  have h2 : x₂.1 ⬝ᵥ (z₁.1 - z₂.1) = 0 := by
    rw [dotProduct_comm]
    exact mem_bitDual_iff.mp x₂.2 _ hz
  have hx_eq : x₁.1 = (x₁.1 - x₂.1) + x₂.1 := by abel
  have hz_eq : z₁.1 = (z₁.1 - z₂.1) + z₂.1 := by abel
  calc x₁.1 ⬝ᵥ z₁.1
      = ((x₁.1 - x₂.1) + x₂.1) ⬝ᵥ z₁.1 := by rw [← hx_eq]
    _ = (x₁.1 - x₂.1) ⬝ᵥ z₁.1 + x₂.1 ⬝ᵥ z₁.1 := add_dotProduct _ _ _
    _ = x₂.1 ⬝ᵥ z₁.1 := by rw [h1, zero_add]
    _ = x₂.1 ⬝ᵥ ((z₁.1 - z₂.1) + z₂.1) := by rw [← hz_eq]
    _ = x₂.1 ⬝ᵥ (z₁.1 - z₂.1) + x₂.1 ⬝ᵥ z₂.1 := dotProduct_add _ _ _
    _ = x₂.1 ⬝ᵥ z₂.1 := by rw [h2, zero_add]

/-- Induced nondegenerate Euclidean pairing `(S_Z^⊥ / S_X) × (S_X^⊥ / S_Z) → 𝔽₂`. -/
noncomputable def quotDot {n : ℕ} (SX SZ : BitSubspace n) (hcss : SX ≤ bitDual SZ)
    (cX : CssCoset SX SZ) (cZ : CssCoset SZ SX) : ZMod 2 :=
  Quotient.liftOn₂ cX cZ (fun x z => x.1 ⬝ᵥ z.1) (by
    intro x₁ z₁ x₂ z₂ hx hz
    exact dot_quot_well_defined SX SZ hcss
      ((Submodule.quotientRel_def _).mp hx) ((Submodule.quotientRel_def _).mp hz))

lemma quotDot_mk {n : ℕ} (SX SZ : BitSubspace n) (hcss : SX ≤ bitDual SZ)
    (x : bitDual SZ) (z : bitDual SX) :
    quotDot SX SZ hcss (Submodule.Quotient.mk x) (Submodule.Quotient.mk z) = x.1 ⬝ᵥ z.1 := rfl

/-- Dual-basis identification `(S_Z^⊥ / S_X, S_X^⊥ / S_Z) ≃ (𝔽₂^k, 𝔽₂^k)` preserving the
Euclidean bilinear pairing. -/
structure CssQuotDualEquiv {n : ℕ} (SX SZ : BitSubspace n) (hcss : SX ≤ bitDual SZ) (k : ℕ) where
  equivX : CssCoset SX SZ ≃ₗ[ZMod 2] BitVector k
  equivZ : CssCoset SZ SX ≃ₗ[ZMod 2] BitVector k
  map_dot : ∀ cX cZ, equivX cX ⬝ᵥ equivZ cZ = quotDot SX SZ hcss cX cZ

lemma CssQuotDualEquiv.map_dot_mk {n k : ℕ} {SX SZ : BitSubspace n} {hcss : SX ≤ bitDual SZ}
    (e : CssQuotDualEquiv SX SZ hcss k) (x : bitDual SZ) (z : bitDual SX) :
    e.equivX (Submodule.Quotient.mk x) ⬝ᵥ e.equivZ (Submodule.Quotient.mk z) = x.1 ⬝ᵥ z.1 := by
  rw [e.map_dot, quotDot_mk]

private lemma cssCoset_finrank {n k : ℕ} (SX SZ : BitSubspace n) (hcss : SX ≤ bitDual SZ)
    (hsum : Module.finrank (ZMod 2) SX + Module.finrank (ZMod 2) SZ = n - k) (hk : k ≤ n) :
    Module.finrank (ZMod 2) (CssCoset SX SZ) = k := by
  have h := Submodule.finrank_quotient_add_finrank (cssInDual SX SZ)
  have hD : Module.finrank (ZMod 2) (bitDual SZ) = n - Module.finrank (ZMod 2) SZ := bitDual_dim SZ
  have hS : Module.finrank (ZMod 2) (cssInDual SX SZ) = Module.finrank (ZMod 2) SX := by
    have hcard : Nat.card (cssInDual SX SZ) = Nat.card SX :=
      Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, hcss x.2⟩, x.2⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := cssInDual SX SZ),
      Module.natCard_eq_pow_finrank (K := ZMod 2) (V := SX), Nat.card_zmod] at hcard
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) hcard
  change Module.finrank (ZMod 2) (CssCoset SX SZ) +
    Module.finrank (ZMod 2) (cssInDual SX SZ) = Module.finrank (ZMod 2) (bitDual SZ) at h
  rw [hD, hS] at h; omega

/-- Every binary `[[n, k]]` CSS code admits a dual-basis identification
`(S_Z^⊥ / S_X, S_X^⊥ / S_Z) ≃ (𝔽₂^k, 𝔽₂^k)`. -/
theorem exists_cssQuotDualEquiv {n k : ℕ} (SX SZ : BitSubspace n) (hcss : SX ≤ bitDual SZ)
    (hsum : Module.finrank (ZMod 2) SX + Module.finrank (ZMod 2) SZ = n - k) (hk : k ≤ n) :
    Nonempty (CssQuotDualEquiv SX SZ hcss k) := by
  have hdimX : Module.finrank (ZMod 2) (CssCoset SX SZ) = k := cssCoset_finrank SX SZ hcss hsum hk
  have hdimZ : Module.finrank (ZMod 2) (CssCoset SZ SX) = k :=
    cssCoset_finrank SZ SX (css_orth_symm hcss) (by omega) hk
  let bX : Module.Basis (Fin k) (ZMod 2) (CssCoset SX SZ) :=
    (Module.finBasis (ZMod 2) (CssCoset SX SZ)).reindex (finCongr hdimX)
  let φZ : CssCoset SZ SX →ₗ[ZMod 2] BitVector k :=
    { toFun := fun cZ i => quotDot SX SZ hcss (bX i) cZ
      map_add' := fun c₁ c₂ => by
        ext i
        obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (bX i)
        obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ c₁
        obtain ⟨z₂, rfl⟩ := Submodule.Quotient.mk_surjective _ c₂
        change quotDot SX SZ hcss (bX i) (Submodule.Quotient.mk (z₁ + z₂)) =
          quotDot SX SZ hcss (bX i) (Submodule.Quotient.mk z₁) +
            quotDot SX SZ hcss (bX i) (Submodule.Quotient.mk z₂)
        rw [← hx, quotDot_mk, quotDot_mk, quotDot_mk]
        exact dotProduct_add x.1 z₁.1 z₂.1
      map_smul' := fun c c₁ => by
        ext i
        obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (bX i)
        obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ c₁
        change quotDot SX SZ hcss (bX i) (Submodule.Quotient.mk (c • z₁)) =
          c * quotDot SX SZ hcss (bX i) (Submodule.Quotient.mk z₁)
        rw [← hx, quotDot_mk, quotDot_mk]
        simp [dotProduct_smul] }
  have hφZ_inj : Function.Injective φZ := by
    rw [injective_iff_map_eq_zero]
    intro cZ hcZ
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ cZ
    rw [Submodule.Quotient.mk_eq_zero]
    change z.1 ∈ SZ
    rw [← bitDual_bitDual SZ, mem_bitDual_iff]
    intro x hxD
    have hdot : quotDot SX SZ hcss (Submodule.Quotient.mk ⟨x, hxD⟩) (Submodule.Quotient.mk z) = 0 := by
      have hrepr := (bX.sum_repr (Submodule.Quotient.mk ⟨x, hxD⟩)).symm
      rw [hrepr]
      have hlin : ∀ (s : Finset (Fin k)) (g : Fin k → ZMod 2),
          quotDot SX SZ hcss (∑ i ∈ s, g i • bX i) (Submodule.Quotient.mk z) =
            ∑ i ∈ s, g i * quotDot SX SZ hcss (bX i) (Submodule.Quotient.mk z) := by
        intro s g
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          change quotDot SX SZ hcss (Submodule.Quotient.mk 0) (Submodule.Quotient.mk z) = 0
          rw [quotDot_mk]; simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          obtain ⟨xa, hxa⟩ := Submodule.Quotient.mk_surjective _ (bX a)
          obtain ⟨xs, hxs⟩ := Submodule.Quotient.mk_surjective _ (∑ i ∈ s, g i • bX i)
          rw [← hxa, ← hxs, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
            quotDot_mk, quotDot_mk, quotDot_mk]
          simp [add_dotProduct, smul_dotProduct]
      rw [hlin]
      exact Finset.sum_eq_zero fun i _ => by
        have hi : quotDot SX SZ hcss (bX i) (Submodule.Quotient.mk z) = 0 := congrFun hcZ i
        rw [hi, mul_zero]
    simpa only [quotDot_mk] using hdot
  have hφZ_bij : Function.Bijective φZ :=
    ⟨hφZ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hdimZ]; simp)).mp hφZ_inj⟩
  let eZ : CssCoset SZ SX ≃ₗ[ZMod 2] BitVector k := LinearEquiv.ofBijective φZ hφZ_bij
  refine ⟨⟨bX.equivFun, eZ, fun cX cZ => ?_⟩⟩
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ cZ
  have hrepr := (bX.sum_repr cX).symm
  conv_rhs => rw [hrepr]
  have hlin : ∀ (s : Finset (Fin k)) (g : Fin k → ZMod 2),
      quotDot SX SZ hcss (∑ i ∈ s, g i • bX i) (Submodule.Quotient.mk z) =
        ∑ i ∈ s, g i * quotDot SX SZ hcss (bX i) (Submodule.Quotient.mk z) := by
    intro s g
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change quotDot SX SZ hcss (Submodule.Quotient.mk 0) (Submodule.Quotient.mk z) = 0
      rw [quotDot_mk]; simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      obtain ⟨xa, hxa⟩ := Submodule.Quotient.mk_surjective _ (bX a)
      obtain ⟨xs, hxs⟩ := Submodule.Quotient.mk_surjective _ (∑ i ∈ s, g i • bX i)
      rw [← hxa, ← hxs, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
        quotDot_mk, quotDot_mk, quotDot_mk]
      simp [add_dotProduct, smul_dotProduct]
  rw [hlin]
  rfl

/-- Blockwise dual-basis identification for a direct sum of inner CSS codes. -/
noncomputable def directSumCssQuotDualEquiv {M : ℕ} (n m : Fin M → ℕ)
    (SX SZ : ∀ i : Fin M, BitSubspace (n i)) (hcss : ∀ i, SX i ≤ bitDual (SZ i))
    (e : ∀ i, CssQuotDualEquiv (SX i) (SZ i) (hcss i) (m i)) :
    CssQuotDualEquiv (directSumBit n SX) (directSumBit n SZ) (directSumCSS_orth n SX SZ hcss)
      (∑ i : Fin M, m i) where
  equivX :=
    (directSumCssCosetEquiv n SX SZ).trans
      ((LinearEquiv.piCongrRight (fun i => (e i).equivX)).trans (bitBlockEquiv m).symm)
  equivZ :=
    (directSumCssCosetEquiv n SZ SX).trans
      ((LinearEquiv.piCongrRight (fun i => (e i).equivZ)).trans (bitBlockEquiv m).symm)
  map_dot cX cZ := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ cX
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ cZ
    rw [quotDot_mk, bitBlockEquiv_dot m, bitBlockEquiv_dot n]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.piCongrRight_apply, directSumCssCosetEquiv_mk]
    exact (e i).map_dot_mk _ _

/-- Lifted `X`-stabilizer subspace `S̃_X = π_X⁻¹(e_X⁻¹(T_X))`. -/
def liftedCSS_X {n k mX mZ : ℕ} {SX SZ : BitSubspace n} {hcss : SX ≤ bitDual SZ}
    (e : CssQuotDualEquiv SX SZ hcss k) (P : OuterCSS k mX mZ) : BitSubspace n :=
  ((P.1.1.comap e.equivX.toLinearMap).comap (cssInDual SX SZ).mkQ).map (bitDual SZ).subtype

/-- Lifted `Z`-stabilizer subspace `S̃_Z = π_Z⁻¹(e_Z⁻¹(T_Z))`. -/
def liftedCSS_Z {n k mX mZ : ℕ} {SX SZ : BitSubspace n} {hcss : SX ≤ bitDual SZ}
    (e : CssQuotDualEquiv SX SZ hcss k) (P : OuterCSS k mX mZ) : BitSubspace n :=
  ((P.1.2.comap e.equivZ.toLinearMap).comap (cssInDual SZ SX).mkQ).map (bitDual SX).subtype

lemma mem_liftedCSS_X_iff {n k mX mZ : ℕ} {SX SZ : BitSubspace n} {hcss : SX ≤ bitDual SZ}
    (e : CssQuotDualEquiv SX SZ hcss k) (P : OuterCSS k mX mZ) (x : BitVector n) :
    x ∈ liftedCSS_X e P ↔ ∃ hx : x ∈ bitDual SZ, e.equivX (Submodule.Quotient.mk ⟨x, hx⟩) ∈ P.1.1 := by
  simp only [liftedCSS_X, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.mkQ_apply, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨⟨y, hyD⟩, hyT, rfl⟩; exact ⟨hyD, hyT⟩
  · rintro ⟨hxD, hxT⟩; exact ⟨⟨x, hxD⟩, hxT, rfl⟩

lemma mem_liftedCSS_Z_iff {n k mX mZ : ℕ} {SX SZ : BitSubspace n} {hcss : SX ≤ bitDual SZ}
    (e : CssQuotDualEquiv SX SZ hcss k) (P : OuterCSS k mX mZ) (z : BitVector n) :
    z ∈ liftedCSS_Z e P ↔ ∃ hz : z ∈ bitDual SX, e.equivZ (Submodule.Quotient.mk ⟨z, hz⟩) ∈ P.1.2 := by
  simp only [liftedCSS_Z, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.mkQ_apply, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨⟨y, hyD⟩, hyT, rfl⟩; exact ⟨hyD, hyT⟩
  · rintro ⟨hzD, hzT⟩; exact ⟨⟨z, hzD⟩, hzT, rfl⟩

lemma le_liftedCSS_X {n k mX mZ : ℕ} {SX SZ : BitSubspace n} {hcss : SX ≤ bitDual SZ}
    (e : CssQuotDualEquiv SX SZ hcss k) (P : OuterCSS k mX mZ) : SX ≤ liftedCSS_X e P := by
  intro x hx
  rw [mem_liftedCSS_X_iff]
  refine ⟨hcss hx, ?_⟩
  rw [(Submodule.Quotient.mk_eq_zero (cssInDual SX SZ)).mpr hx, map_zero]
  exact P.1.1.zero_mem

lemma le_liftedCSS_Z {n k mX mZ : ℕ} {SX SZ : BitSubspace n} {hcss : SX ≤ bitDual SZ}
    (e : CssQuotDualEquiv SX SZ hcss k) (P : OuterCSS k mX mZ) : SZ ≤ liftedCSS_Z e P := by
  intro z hz
  rw [mem_liftedCSS_Z_iff]
  refine ⟨css_orth_symm hcss hz, ?_⟩
  rw [(Submodule.Quotient.mk_eq_zero (cssInDual SZ SX)).mpr hz, map_zero]
  exact P.1.2.zero_mem

lemma mem_bitDual_liftedCSS_Z_iff {n k mX mZ : ℕ} {SX SZ : BitSubspace n} {hcss : SX ≤ bitDual SZ}
    (e : CssQuotDualEquiv SX SZ hcss k) (P : OuterCSS k mX mZ) (x : BitVector n) :
    x ∈ bitDual (liftedCSS_Z e P) ↔
      ∃ hx : x ∈ bitDual SZ, e.equivX (Submodule.Quotient.mk ⟨x, hx⟩) ∈ bitDual P.1.2 := by
  constructor
  · intro hx
    have hxD : x ∈ bitDual SZ := by
      rw [mem_bitDual_iff]
      intro z hz; exact mem_bitDual_iff.mp hx z (le_liftedCSS_Z e P hz)
    refine ⟨hxD, ?_⟩
    rw [mem_bitDual_iff]
    intro v hv
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective (cssInDual SZ SX) (e.equivZ.symm v)
    have hzv : e.equivZ (Submodule.Quotient.mk z) = v := by rw [hz, LinearEquiv.apply_symm_apply]
    have hz_lift : z.1 ∈ liftedCSS_Z e P := (mem_liftedCSS_Z_iff e P z.1).mpr ⟨z.2, hzv.symm ▸ hv⟩
    rw [dotProduct_comm, ← hzv, e.map_dot_mk, dotProduct_comm]
    exact mem_bitDual_iff.mp hx z.1 hz_lift
  · rintro ⟨hxD, hxT⟩
    rw [mem_bitDual_iff]
    intro z hz
    obtain ⟨hzD, hzT⟩ := (mem_liftedCSS_Z_iff e P z).mp hz
    rw [dotProduct_comm, ← e.map_dot_mk ⟨x, hxD⟩ ⟨z, hzD⟩, dotProduct_comm]
    exact mem_bitDual_iff.mp hxT _ hzT

lemma mem_bitDual_liftedCSS_X_iff {n k mX mZ : ℕ} {SX SZ : BitSubspace n} {hcss : SX ≤ bitDual SZ}
    (e : CssQuotDualEquiv SX SZ hcss k) (P : OuterCSS k mX mZ) (z : BitVector n) :
    z ∈ bitDual (liftedCSS_X e P) ↔
      ∃ hz : z ∈ bitDual SX, e.equivZ (Submodule.Quotient.mk ⟨z, hz⟩) ∈ bitDual P.1.1 := by
  constructor
  · intro hz
    have hzD : z ∈ bitDual SX := by
      rw [mem_bitDual_iff]
      intro x hx; exact mem_bitDual_iff.mp hz x (le_liftedCSS_X e P hx)
    refine ⟨hzD, ?_⟩
    rw [mem_bitDual_iff]
    intro v hv
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (cssInDual SX SZ) (e.equivX.symm v)
    have hxv : e.equivX (Submodule.Quotient.mk x) = v := by rw [hx, LinearEquiv.apply_symm_apply]
    have hx_lift : x.1 ∈ liftedCSS_X e P := (mem_liftedCSS_X_iff e P x.1).mpr ⟨x.2, hxv.symm ▸ hv⟩
    rw [← hxv, e.map_dot_mk]
    exact mem_bitDual_iff.mp hz x.1 hx_lift
  · rintro ⟨hzD, hzT⟩
    rw [mem_bitDual_iff]
    intro x hx
    obtain ⟨hxD, hxT⟩ := (mem_liftedCSS_X_iff e P x).mp hx
    rw [← e.map_dot_mk ⟨x, hxD⟩ ⟨z, hzD⟩]
    exact mem_bitDual_iff.mp hzT _ hxT

/-- The lifted CSS pair `(S̃_X, S̃_Z)` satisfies Euclidean orthogonality `S̃_X ≤ S̃_Z^⊥`. -/
theorem liftedCSS_orth {n k mX mZ : ℕ} {SX SZ : BitSubspace n} {hcss : SX ≤ bitDual SZ}
    (e : CssQuotDualEquiv SX SZ hcss k) (P : OuterCSS k mX mZ) :
    liftedCSS_X e P ≤ bitDual (liftedCSS_Z e P) := by
  intro x hx
  obtain ⟨hxD, hxT⟩ := (mem_liftedCSS_X_iff e P x).mp hx
  exact (mem_bitDual_liftedCSS_Z_iff e P x).mpr ⟨hxD, P.2.2.2 hxT⟩

/-- **CSS `X`-distance lifting (`eq:dist-lift-css`):**
`d_X(S̃_X, S̃_Z) ≥ d` iff every `v ∈ T_Z^⊥ \ T_X` has `X`-coset-leader weight `≥ d`. -/
theorem liftedCSS_distX_ge_iff {n k mX mZ d : ℕ} {SX SZ : BitSubspace n} {hcss : SX ≤ bitDual SZ}
    (e : CssQuotDualEquiv SX SZ hcss k) (P : OuterCSS k mX mZ) :
    (∀ x ∈ bitDual (liftedCSS_Z e P), x ∉ liftedCSS_X e P → d ≤ bitWeight x) ↔
      (∀ v ∈ xHitSet P, d ≤ cssCosetWeight SX SZ (e.equivX.symm v)) := by
  constructor
  · intro hdist v hv
    obtain ⟨x, hxC, hwx⟩ := exists_css_coset_leader SX SZ (e.equivX.symm v)
    have hmk : Submodule.Quotient.mk x = e.equivX.symm v := (Finset.mem_filter.mp hxC).2
    have heq : e.equivX (Submodule.Quotient.mk x) = v := by rw [hmk, LinearEquiv.apply_symm_apply]
    have hx_dual : x.1 ∈ bitDual (liftedCSS_Z e P) :=
      (mem_bitDual_liftedCSS_Z_iff e P x.1).mpr ⟨x.2, heq.symm ▸ hv.1⟩
    have hx_not : x.1 ∉ liftedCSS_X e P := fun hx_in =>
      hv.2 (heq ▸ ((mem_liftedCSS_X_iff e P x.1).mp hx_in).2)
    rw [← hwx]
    exact hdist x.1 hx_dual hx_not
  · intro hcoset x hx_dual hx_not
    obtain ⟨hxD, hv_dual⟩ := (mem_bitDual_liftedCSS_Z_iff e P x).mp hx_dual
    let v : BitVector k := e.equivX (Submodule.Quotient.mk ⟨x, hxD⟩)
    have hv_not : v ∉ P.1.1 := fun hvT => hx_not ((mem_liftedCSS_X_iff e P x).mpr ⟨hxD, hvT⟩)
    have h1 : d ≤ cssCosetWeight SX SZ (e.equivX.symm v) := hcoset v ⟨hv_dual, hv_not⟩
    have h2 : e.equivX.symm v = Submodule.Quotient.mk ⟨x, hxD⟩ := LinearEquiv.symm_apply_apply _ _
    rw [h2] at h1
    exact h1.trans (cssCosetWeight_le SX SZ ⟨x, hxD⟩)

/-- **CSS `Z`-distance lifting (`eq:dist-lift-css`):**
`d_Z(S̃_X, S̃_Z) ≥ d` iff every `v ∈ T_X^⊥ \ T_Z` has `Z`-coset-leader weight `≥ d`. -/
theorem liftedCSS_distZ_ge_iff {n k mX mZ d : ℕ} {SX SZ : BitSubspace n} {hcss : SX ≤ bitDual SZ}
    (e : CssQuotDualEquiv SX SZ hcss k) (P : OuterCSS k mX mZ) :
    (∀ z ∈ bitDual (liftedCSS_X e P), z ∉ liftedCSS_Z e P → d ≤ bitWeight z) ↔
      (∀ v ∈ zHitSet P, d ≤ cssCosetWeight SZ SX (e.equivZ.symm v)) := by
  constructor
  · intro hdist v hv
    obtain ⟨z, hzC, hwz⟩ := exists_css_coset_leader SZ SX (e.equivZ.symm v)
    have hmk : Submodule.Quotient.mk z = e.equivZ.symm v := (Finset.mem_filter.mp hzC).2
    have heq : e.equivZ (Submodule.Quotient.mk z) = v := by rw [hmk, LinearEquiv.apply_symm_apply]
    have hz_dual : z.1 ∈ bitDual (liftedCSS_X e P) :=
      (mem_bitDual_liftedCSS_X_iff e P z.1).mpr ⟨z.2, heq.symm ▸ hv.1⟩
    have hz_not : z.1 ∉ liftedCSS_Z e P := fun hz_in =>
      hv.2 (heq ▸ ((mem_liftedCSS_Z_iff e P z.1).mp hz_in).2)
    rw [← hwz]
    exact hdist z.1 hz_dual hz_not
  · intro hcoset z hz_dual hz_not
    obtain ⟨hzD, hv_dual⟩ := (mem_bitDual_liftedCSS_X_iff e P z).mp hz_dual
    let v : BitVector k := e.equivZ (Submodule.Quotient.mk ⟨z, hzD⟩)
    have hv_not : v ∉ P.1.2 := fun hvT => hz_not ((mem_liftedCSS_Z_iff e P z).mpr ⟨hzD, hvT⟩)
    have h1 : d ≤ cssCosetWeight SZ SX (e.equivZ.symm v) := hcoset v ⟨hv_dual, hv_not⟩
    have h2 : e.equivZ.symm v = Submodule.Quotient.mk ⟨z, hzD⟩ := LinearEquiv.symm_apply_apply _ _
    rw [h2] at h1
    exact h1.trans (cssCosetWeight_le SZ SX ⟨z, hzD⟩)

end InfoTheory.PaperProofs.CssStabilizerGvBarriers
