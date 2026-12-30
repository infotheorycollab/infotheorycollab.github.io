import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ExitFamily

/-! Coordinate symmetry of finite erasure events and their pivotal probabilities. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Finset Set
open scoped BigOperators Classical
open CssStabilizerGvBarriers

private def otherCoordRelabel {n : ℕ} {i j : Fin n}
    (σ : Equiv.Perm (Fin n)) (hσ : σ i = j) : OtherCoord i ≃ OtherCoord j where
  toFun a := ⟨σ a.val,fun h => a.property (σ.injective (h.trans hσ.symm))⟩
  invFun b := ⟨σ.symm b.val,fun h => b.property ((σ.symm_apply_eq.1 h).trans hσ)⟩
  left_inv a := Subtype.ext (σ.symm_apply_apply a.val)
  right_inv b := Subtype.ext (σ.apply_symm_apply b.val)

private theorem symmetry_preserves_failure {n : ℕ} {C : BitSubspace n}
    {σ : Equiv.Perm (Fin n)} (hC : CodePermutation C σ) {i j : Fin n} (hij : σ i = j)
    (e : OtherCoord i → Bool) :
    extrinsicFailure C i e ↔
      extrinsicFailure C j (fun k => e ((otherCoordRelabel σ hij).symm k)) := by
  have hs : σ.symm j = i := σ.symm_apply_eq.2 hij.symm
  constructor
  · rintro ⟨c,hc,hrest⟩
    refine ⟨⟨fun a => c.val (σ.symm a),(hC _).1 c.property⟩,?_,?_⟩
    · simpa only [hs] using hc
    · intro k hk
      exact hrest ((otherCoordRelabel σ hij).symm k) hk
  · rintro ⟨c,hc,hrest⟩
    let f : BitVector n := fun a => c.val (σ a)
    have hf : f ∈ C := (hC f).2 (by simpa only [f, Equiv.apply_symm_apply] using c.property)
    refine ⟨⟨f,hf⟩,by simpa only [f,hij] using hc,?_⟩
    intro k hk
    let l := otherCoordRelabel σ hij k
    exact hrest l (by simpa only [l,Equiv.symm_apply_apply] using hk)

private theorem erasureMass_relabel {ι κ : Type*} [Fintype ι] [Fintype κ]
    (τ : ι ≃ κ) (e : ι → Bool) (p : ℝ) :
    erasureMass p (fun k => e (τ.symm k)) = erasureMass p e :=
  τ.symm.prod_comp (fun a => if e a then p else 1-p)

theorem symmetry_preserves_exit {n : ℕ} {C : BitSubspace n}
    {σ : Equiv.Perm (Fin n)} (hC : CodePermutation C σ) {i j : Fin n} (hij : σ i = j)
    (p : ℝ) : extrinsicExit C i p = extrinsicExit C j p := by
  classical
  let τ := otherCoordRelabel σ hij
  let E : (OtherCoord i → Bool) ≃ (OtherCoord j → Bool) := τ.arrowCongr (Equiv.refl Bool)
  unfold extrinsicExit
  refine Fintype.sum_equiv E _ _ fun e => ?_
  have hfi := symmetry_preserves_failure hC hij e
  have he : E e = fun k => e (τ.symm k) := rfl
  rw [he, erasureMass_relabel τ e p, ← hfi]

theorem transitive_mean_exit_eq {n : ℕ} {C : BitSubspace n} (hDT : DoublyTransitive C)
    (hn : 2 ≤ n) (i : Fin n) (p : ℝ) : meanExtrinsicExit C p = extrinsicExit C i p := by
  have hc : (2:ℕ) ≤ Fintype.card (Fin n) := by simpa
  have hnt : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  letI := hnt
  have he (j : Fin n) : extrinsicExit C j p = extrinsicExit C i p := by
    obtain ⟨i',hi'⟩ := exists_ne i
    obtain ⟨j',hj'⟩ := exists_ne j
    obtain ⟨σ,hσ,hσi,_⟩ := hDT j j' i i' hj'.symm hi'.symm
    exact symmetry_preserves_exit hσ hσi p
  unfold meanExtrinsicExit
  simp_rw [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast (show n ≠ 0 by omega)]

noncomputable def pivotalMass {n : ℕ} (C : BitSubspace n) (i : Fin n)
    (j : OtherCoord i) (p : ℝ) : ℝ := by
  classical
  exact ∑ e : OtherCoord i → Bool, if extrinsicFailure C i (Function.update e j true) ∧
    ¬ extrinsicFailure C i (Function.update e j false) then erasureMass p e else 0

private theorem update_relabel {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (τ : ι ≃ κ) (e : ι → Bool) (j : ι) (b : Bool) :
    (fun k => (Function.update e j b) (τ.symm k)) =
      Function.update (fun k => e (τ.symm k)) (τ j) b := by
  funext k
  by_cases h : k = τ j
  · subst k
    simp
  · have h' : τ.symm k ≠ j := fun he => h (τ.symm_apply_eq.1 he)
    simp [Function.update_of_ne,h,h']

theorem stabilizer_preserves_pivotal_mass {n : ℕ} {C : BitSubspace n}
    {σ : Equiv.Perm (Fin n)} (hC : CodePermutation C σ) {i : Fin n} (hσ : σ i = i)
    (j : OtherCoord i) (p : ℝ) :
    pivotalMass C i j p = pivotalMass C i (otherCoordRelabel σ hσ j) p := by
  classical
  let τ := otherCoordRelabel σ hσ
  let E : (OtherCoord i → Bool) ≃ (OtherCoord i → Bool) := τ.arrowCongr (Equiv.refl Bool)
  unfold pivotalMass
  refine Fintype.sum_equiv E _ _ fun e => ?_
  have ht := symmetry_preserves_failure hC hσ (Function.update e j true)
  have hf := symmetry_preserves_failure hC hσ (Function.update e j false)
  change _ ↔ extrinsicFailure C i (fun k => Function.update e j true (τ.symm k)) at ht
  change _ ↔ extrinsicFailure C i (fun k => Function.update e j false (τ.symm k)) at hf
  rw [update_relabel τ e j true] at ht
  rw [update_relabel τ e j false] at hf
  have he : E e = fun k => e (τ.symm k) := rfl
  rw [he, erasureMass_relabel τ e p,← ht,← hf]

theorem doubly_transitive_pivotal_mass_eq {n : ℕ} {C : BitSubspace n}
    (hDT : DoublyTransitive C) {i : Fin n} (j k : OtherCoord i) (p : ℝ) :
    pivotalMass C i j p = pivotalMass C i k p := by
  obtain ⟨σ,hσ,hi,hj⟩ := hDT i j.val i k.val j.property.symm k.property.symm
  have he : otherCoordRelabel σ hi j = k := Subtype.ext hj
  simpa only [he] using stabilizer_preserves_pivotal_mass hσ hi j p

theorem pivotalMass_range {n : ℕ} (C : BitSubspace n) (i : Fin n)
    (j : OtherCoord i) {p : ℝ} (hp : p ∈ Set.Icc 0 1) : pivotalMass C i j p ∈ Set.Icc 0 1 := by
  classical
  unfold pivotalMass
  refine ⟨Finset.sum_nonneg (fun e _ => ?_), ?_⟩
  · split_ifs
    · exact erasureMass_nonneg hp e
    · exact le_rfl
  · rw [← erasureMass_sum (ι := OtherCoord i) p]
    exact Finset.sum_le_sum fun e _ => by
      split_ifs
      · exact le_rfl
      · exact erasureMass_nonneg hp e

open Lean in
run_cmd do
  for name in #[``symmetry_preserves_exit, ``transitive_mean_exit_eq,
      ``stabilizer_preserves_pivotal_mass, ``doubly_transitive_pivotal_mass_eq, ``pivotalMass_range] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
