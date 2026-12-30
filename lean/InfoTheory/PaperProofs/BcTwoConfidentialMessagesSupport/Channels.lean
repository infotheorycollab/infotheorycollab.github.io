import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Tables

/-! Product and block channels: the entropy difference `gam` splits into single-factor terms
evaluated on linear slices of the input table. -/

set_option linter.unusedSectionVars false

noncomputable section
namespace InfoTheory.PaperProofs.BcTwoConfidentialMessages
open InfoTheory InfoTheory.Bridge

variable {X X' Y Z Y' Z' V V₁ V₂ : Type} [Fintype X] [Fintype X'] [Fintype Y] [Fintype Z]
  [Fintype Y'] [Fintype Z'] [Fintype V] [Fintype V₁] [Fintype V₂]

/-- Product of two channels. -/
def prodCh (A : DMC X Y) (A' : DMC X' Y') : DMC (X × X') (Y × Y') where
  trans := fun x y => A.trans x.1 y.1 * A'.trans x.2 y.2
  nonneg := fun x y => mul_nonneg (A.nonneg _ _) (A'.nonneg _ _)
  sum_one := fun x => by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, A'.sum_one, mul_one, A.sum_one]

/-- Keep the first input and observe one output of the second factor. -/
def slR (B' : DMC X' Z') (z : Z') : (X × X' → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun := fun v x => ∑ x', v (x, x') * B'.trans x' z
  map_add' := fun v w => by funext x; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := fun c v => by funext x; simp [Finset.mul_sum, mul_assoc]

/-- Keep the second input and observe one output of the first factor. -/
def slL (A : DMC X Y) (y : Y) : (X × X' → ℝ) →ₗ[ℝ] (X' → ℝ) where
  toFun := fun v x' => ∑ x, v (x, x') * A.trans x y
  map_add' := fun v w => by funext x; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := fun c v => by funext x; simp [Finset.mul_sum, mul_assoc]

lemma slR_nonneg (B' : DMC X' Z') (z : Z') {v : X × X' → ℝ} (hv : 0 ≤ v) : 0 ≤ slR B' z v :=
  fun x => Finset.sum_nonneg fun x' _ => mul_nonneg (hv _) (B'.nonneg _ _)

lemma slL_nonneg (A : DMC X Y) (y : Y) {v : X × X' → ℝ} (hv : 0 ≤ v) : 0 ≤ slL A y v :=
  fun x => Finset.sum_nonneg fun x' _ => mul_nonneg (hv _) (A.nonneg _ _)

lemma slR_mass (B' : DMC X' Z') (v : X × X' → ℝ) : ∑ z, mass (slR B' z v) = mass v := by
  simp only [mass, slR, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, B'.sum_one, mul_one]

lemma slL_mass (A : DMC X Y) (v : X × X' → ℝ) : ∑ y, mass (slL A y v) = mass v := by
  simp only [mass, slL, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm (f := fun x x' => v (x, x'))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, A.sum_one, mul_one]

lemma out_prod_L (A : DMC X Y) (A' : DMC X' Y') (v : X × X' → ℝ) (y : Y) (y' : Y') :
    out (prodCh A A') v (y, y') = out A' (slL A y v) y' := by
  simp only [out, prodCh, slL, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma out_prod_R (A : DMC X Y) (A' : DMC X' Y') (v : X × X' → ℝ) (y : Y) (y' : Y') :
    out (prodCh A A') v (y, y') = out A (slR A' y' v) y := by
  simp only [out, prodCh, slR, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma ent_prod_L (A : DMC X Y) (A' : DMC X' Y') (v : X × X' → ℝ) :
    ent (out (prodCh A A') v) = ∑ y, ent (out A' (slL A y v)) := by
  simp only [ent, Fintype.sum_prod_type, out_prod_L]

lemma ent_prod_R (A : DMC X Y) (A' : DMC X' Y') (v : X × X' → ℝ) :
    ent (out (prodCh A A') v) = ∑ y', ent (out A (slR A' y' v)) := by
  simp only [ent, Fintype.sum_prod_type, out_prod_R]
  exact Finset.sum_comm

/-- The product split: observe `Z'` first, then `Y`. -/
lemma gam_prod (A : DMC X Y) (B : DMC X Z) (A' : DMC X' Y') (B' : DMC X' Z') (v : X × X' → ℝ) :
    gam (prodCh A A') (prodCh B B') v =
      ∑ z', gam A B (slR B' z' v) + ∑ y, gam A' B' (slL A y v) := by
  have h : ∑ z', ent (out A (slR B' z' v)) = ∑ y, ent (out B' (slL A y v)) := by
    rw [← ent_prod_R, ← ent_prod_L]
  simp only [gam, Finset.sum_sub_distrib]
  rw [ent_prod_L A A', ent_prod_R B B', h]; ring

/-! ### Relabelling -/

lemma gam_equiv {X₂ Y₂ Z₂ : Type} [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    {A : DMC X Y} {B : DMC X Z} {A₂ : DMC X₂ Y₂} {B₂ : DMC X₂ Z₂}
    (ex : X ≃ X₂) (ey : Y ≃ Y₂) (ez : Z ≃ Z₂)
    (hA : ∀ x y, A₂.trans (ex x) (ey y) = A.trans x y)
    (hB : ∀ x z, B₂.trans (ex x) (ez z) = B.trans x z) (v : X₂ → ℝ) :
    gam A₂ B₂ v = gam A B (v ∘ ex) := by
  have h1 : ent (out A₂ v) = ent (out A (v ∘ ex)) := by
    unfold ent
    rw [← ey.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    unfold out
    rw [← ex.sum_comp]
    simp [hA]
  have h2 : ent (out B₂ v) = ent (out B (v ∘ ex)) := by
    unfold ent
    rw [← ez.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    unfold out
    rw [← ex.sum_comp]
    simp [hB]
  simp [gam, h1, h2]

lemma mass_equiv {X₂ : Type} [Fintype X₂] (ex : X ≃ X₂) (v : X₂ → ℝ) :
    mass (v ∘ ex) = mass v := ex.sum_comp v

/-! ### Telescoping -/

/-- `gam` of a large channel is a sum of `gam`s of `(A, B)` on nonnegative linear slices whose
masses add up to `n` times the original mass. -/
def Telescopes {X₂ Y₂ Z₂ : Type} [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    (A₂ : DMC X₂ Y₂) (B₂ : DMC X₂ Z₂) (A : DMC X Y) (B : DMC X Z) (n : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (S : I → (X₂ → ℝ) →ₗ[ℝ] (X → ℝ)),
    (∀ i v, 0 ≤ v → 0 ≤ S i v) ∧ (∀ v, ∑ i, mass (S i v) = n * mass v) ∧
    ∀ v, gam A₂ B₂ v = ∑ i, gam A B (S i v)

theorem power_telescopes (A : DMC X Y) (B : DMC X Z) (n : ℕ) :
    Telescopes (A.power n) (B.power n) A B n := by
  induction n with
  | zero =>
    refine ⟨Empty, inferInstance, fun i => i.elim, fun i => i.elim, fun v => by simp, fun v => ?_⟩
    simp [gam, ent, out, DMC.power]
  | succ n ih =>
    obtain ⟨I, _, S, hS, hm, hg⟩ := ih
    let c : (X × (Fin n → X)) ≃ (Fin (n + 1) → X) := Fin.consEquiv (fun _ => X)
    let L : ((Fin (n + 1) → X) → ℝ) →ₗ[ℝ] (X × (Fin n → X) → ℝ) := LinearMap.funLeft ℝ ℝ c
    have hL : ∀ v, L v = v ∘ c := fun v => rfl
    refine ⟨(Fin n → Z) ⊕ (Y × I), inferInstance,
      Sum.elim (fun z => (slR (B.power n) z).comp L) (fun p => (S p.2).comp ((slL A p.1).comp L)),
      ?_, ?_, ?_⟩
    · rintro (z | p) v hv
      · exact slR_nonneg _ _ fun x => hv _
      · exact hS _ _ (slL_nonneg _ _ fun x => hv _)
    · intro v
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply, hm, ← Finset.mul_sum]
      rw [slR_mass, slL_mass, hL, mass_equiv]
      push_cast; ring
    · intro v
      rw [gam_equiv (A := prodCh A (A.power n)) (B := prodCh B (B.power n)) c
        (Fin.consEquiv (fun _ => Y)) (Fin.consEquiv (fun _ => Z)) ?_ ?_, gam_prod,
        Fintype.sum_sum_type, Fintype.sum_prod_type]
      · simp only [Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply, hg, hL]
      · intro x y
        simp [prodCh, DMC.power, Fin.prod_univ_succ, c, Fin.consEquiv]
      · intro x y
        simp [prodCh, DMC.power, Fin.prod_univ_succ, c, Fin.consEquiv]

end InfoTheory.PaperProofs.BcTwoConfidentialMessages
