import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.PartitionRate
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.AffineOutputLaw
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.MonomialBasis
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.DirectionalEnumerator

/-! Reindexing the actual Reed–Muller code and its affine symmetry. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open CssStabilizerGvBarriers ReedMullerGeneralDmc

private theorem zmodTwo_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact (ha rfl).elim
  · rfl

private theorem some_nonzero_coord {m : ℕ} {u : BitVector m} (hu : u ≠ 0) :
    ∃ i, u i = 1 := by
  by_contra! h
  exact hu (funext fun i => by
    by_contra hne
    exact h i (zmodTwo_eq_one_of_ne_zero hne))

private theorem common_unit_linear_form {m : ℕ} {u v : BitVector m} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ ℓ : BitVector m →ₗ[ZMod 2] ZMod 2, ℓ u = 1 ∧ ℓ v = 1 := by
  by_cases h : ∃ i, u i = 1 ∧ v i = 1
  · obtain ⟨i,hi,hj⟩ := h
    exact ⟨LinearMap.proj i,hi,hj⟩
  obtain ⟨i,hi⟩ := some_nonzero_coord hu
  obtain ⟨j,hj⟩ := some_nonzero_coord hv
  have hiv : v i = 0 := by
    by_contra! hh
    exact h ⟨i,hi,zmodTwo_eq_one_of_ne_zero hh⟩
  have hju : u j = 0 := by
    by_contra! hh
    exact h ⟨j,zmodTwo_eq_one_of_ne_zero hh,hj⟩
  let uProj : BitVector m →ₗ[ZMod 2] ZMod 2 := LinearMap.proj i
  let vProj : BitVector m →ₗ[ZMod 2] ZMod 2 := LinearMap.proj j
  refine ⟨uProj + vProj,?_,?_⟩
  · change u i + u j = 1
    simp [hi,hju]
  · change v i + v j = 1
    simp [hiv,hj]

private theorem exists_linear_equiv_send_nonzero {m : ℕ} {u v : BitVector m}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ T : BitVector m ≃ₗ[ZMod 2] BitVector m, T u = v := by
  obtain ⟨ℓ,hℓu,hℓv⟩ := common_unit_linear_form hu hv
  let w := v-u
  have hw : ℓ w = 0 := by dsimp [w]; rw [map_sub,hℓu,hℓv,sub_self]
  let L : BitVector m →ₗ[ZMod 2] BitVector m :=
    { toFun := fun x => x + ℓ x • w
      map_add' := by intro x y; simp [add_smul,add_assoc,add_left_comm]
      map_smul' := by intro a x; simp [smul_add,smul_smul,smul_eq_mul] }
  have hL : Function.Involutive L := by
    intro x
    change (x + ℓ x • w) + ℓ (x + ℓ x • w) • w = x
    rw [map_add,map_smul,hw,smul_zero,add_zero,add_assoc,← add_smul]
    have hz : ∀ a : ZMod 2, a+a = 0 := by decide
    rw [hz,zero_smul,add_zero]
  refine ⟨LinearEquiv.ofInvolutive L hL,?_⟩
  change u + ℓ u • w = v
  rw [hℓu,one_smul]
  dsimp [w]
  abel

private theorem binary_add_self_point {m : ℕ} (x : BitVector m) : x+x=0 := by
  ext i
  have h : ∀ a : ZMod 2, a+a=0 := by decide
  exact h (x i)

private noncomputable def reedMullerCoordinateEquiv (m : ℕ) :
    Fin (2^m) ≃ BitVector m :=
  (Fintype.equivFinOfCardEq (show Fintype.card (BitVector m) = 2^m by
    simp [BitVector, ZMod.card])).symm

private noncomputable def reedMullerReindex (m : ℕ) :
    (BitVector m → ZMod 2) ≃ₗ[ZMod 2] BitVector (2^m) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (reedMullerCoordinateEquiv m)

noncomputable def indexedReedMuller (m r : ℕ) : BitSubspace (2^m) :=
  (reedMullerCode m r).map (reedMullerReindex m).toLinearMap

private noncomputable def indexedReedMullerEquiv (m r : ℕ) :
    reedMullerCode m r ≃ indexedReedMuller m r :=
  ((reedMullerReindex m).submoduleMap (reedMullerCode m r)).toEquiv

private theorem indexedReedMuller_weight {m r : ℕ} (c : reedMullerCode m r) :
    bitWeight (indexedReedMullerEquiv m r c).val = rmWordWeight c.val := by
  classical
  have hb : ∀ b : ZMod 2, bitWt1 b = if b=1 then 1 else 0 := by decide
  unfold bitWeight
  change (∑ i : Fin (2^m), bitWt1 (c.val (reedMullerCoordinateEquiv m i))) = _
  rw [(reedMullerCoordinateEquiv m).sum_comp (fun y => bitWt1 (c.val y))]
  simp_rw [hb]
  unfold rmWordWeight
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact congrArg Finset.card (Finset.ext fun y => by simp)

/-- Reindexing preserves the exact individual shell count. -/
theorem indexedReedMuller_weightCount (m r w : ℕ) :
    weightCount (indexedReedMuller m r) w = Nat.card {c : reedMullerCode m r // rmWordWeight c.val = w} := by
  classical
  let e := (indexedReedMullerEquiv m r).subtypeEquiv (p := fun c => rmWordWeight c.val = w)
    (q := fun c => bitWeight c.val = w) (fun c => by rw [indexedReedMuller_weight])
  unfold weightCount
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The zero-center cumulative count agrees with the count on the
original Reed–Muller evaluation space. -/
theorem indexedReedMuller_origin_count (m r w : ℕ) :
    listCount (indexedReedMuller m r) 0 w = rmLowWeightCount m r w := by
  classical
  let e := (indexedReedMullerEquiv m r).subtypeEquiv (p := fun c => rmWordWeight c.val ≤ w)
    (q := fun c => bitWeight c.val ≤ w) (fun c => by rw [indexedReedMuller_weight])
  unfold rmLowWeightCount listCount
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [add_zero]

theorem indexedReedMuller_rate (m r : ℕ) : codeRate (indexedReedMuller m r) = binomialRate m r := by
  unfold indexedReedMuller codeRate binomialRate
  rw [LinearEquiv.finrank_map_eq, reedMuller_finrank_eq_binomial_sum]
  push_cast
  rfl

private theorem mem_indexedReedMuller_iff {m r : ℕ} {c : BitVector (2^m)} :
    c ∈ indexedReedMuller m r ↔
      (fun y => c ((reedMullerCoordinateEquiv m).symm y)) ∈ reedMullerCode m r := by
  have he : (reedMullerReindex m).symm c = fun y => c ((reedMullerCoordinateEquiv m).symm y) := rfl
  rw [← he, indexedReedMuller]
  constructor
  · rintro ⟨f,hf,rfl⟩
    rwa [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  · intro hc
    exact ⟨(reedMullerReindex m).symm c,hc,LinearEquiv.apply_symm_apply _ _⟩

theorem indexedReedMuller_doublyTransitive (m r : ℕ) :
    DoublyTransitive (indexedReedMuller m r) := by
  intro i j i' j' hij hij'
  let e := reedMullerCoordinateEquiv m
  let a := e i
  let b := e j
  let a' := e i'
  let b' := e j'
  have hab : b+a ≠ 0 := by
    intro h
    apply hij
    apply e.injective
    have heq : b+a = a+a := h.trans (binary_add_self_point a).symm
    exact (add_right_cancel heq).symm
  have hab' : b'+a' ≠ 0 := by
    intro h
    apply hij'
    apply e.injective
    have heq : b'+a' = a'+a' := h.trans (binary_add_self_point a').symm
    exact (add_right_cancel heq).symm
  obtain ⟨T,hT⟩ := exists_linear_equiv_send_nonzero hab hab'
  let π : Equiv.Perm (BitVector m) :=
    (coordinateTranslate a).trans (T.toEquiv.trans (coordinateTranslate a'))
  let σ : Equiv.Perm (Fin (2^m)) := e.trans (π.trans e.symm)
  have hπ (x : BitVector m) : π x = T (x+a)+a' := rfl
  have hπ' (x : BitVector m) : π.symm x = T.symm (x+a')+a := rfl
  refine ⟨σ,?_,?_,?_⟩
  · intro c
    rw [mem_indexedReedMuller_iff, mem_indexedReedMuller_iff]
    let f (x : BitVector m) := c (e.symm x)
    have he : (fun x : BitVector m => c (σ.symm (e.symm x))) = fun x => f (π.symm x) := by
      funext x
      change c (e.symm (π.symm (e (e.symm x)))) = _
      rw [e.apply_symm_apply]
    change f ∈ reedMullerCode m r ↔ (fun x : BitVector m => c (σ.symm (e.symm x))) ∈ reedMullerCode m r
    rw [he]
    constructor
    · intro h
      simp_rw [hπ']
      exact reedMullerCode_comp_translate (reedMullerCode_comp_affine h T.symm.toLinearMap a) a'
    · intro h
      have h' : (fun x => f (π.symm (T (x+a)+a'))) ∈ reedMullerCode m r :=
        reedMullerCode_comp_translate (reedMullerCode_comp_affine h T.toLinearMap a') a
      simpa only [← hπ, Equiv.symm_apply_apply] using h'
  · apply e.injective
    change e (e.symm (π a)) = a'
    rw [e.apply_symm_apply,hπ,binary_add_self_point,map_zero,zero_add]
  · apply e.injective
    change e (e.symm (π b)) = b'
    rw [e.apply_symm_apply,hπ,hT,add_assoc,binary_add_self_point,add_zero]

open Lean in
run_cmd do
  for name in #[``indexedReedMuller_weightCount, ``indexedReedMuller_origin_count,
      ``indexedReedMuller_rate, ``indexedReedMuller_doublyTransitive] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
