import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationDual

/-! # The tilted upper bound for the product Marton functional -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.PaperProofs.InsertionDeletionJensenViolations (probDist_fst_eq_map probDist_snd_eq_map)
open InfoTheory.Known.Certificates.BroadcastChannel (joint_map_fst_eq joint_map_snd_eq)

/-- The weighted marginal-output entropy term for a fixed input prior. -/
noncomputable def broadcastOutputEntropy {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (T : BroadcastChannel X Y Z) (α : ℝ) (p : ProbDist X) : ℝ :=
  α * shannonEntropy ((T.joint p).snd.map Prod.fst) +
    (1 - α) * shannonEntropy ((T.joint p).snd.map Prod.snd)

private lemma bc_marton_output_marginal {X Y Z U V W : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    (T : BroadcastChannel X Y Z) (P : ProbDist (W × U × V × X)) :
    (bcMartonJoint T P).snd = (T.joint (P.map (fun t => t.2.2.2))).snd := by
  let f : W × U × V × X → X := fun t => t.2.2.2
  have h := congrArg (fun Q : ProbDist (X × (Y × Z)) => Q.map Prod.snd)
    (dmcPrecomp_joint_map T f P)
  rw [Bridge.map_comp_eq, show (dmcPrecomp T f).joint P = bcMartonJoint T P from rfl] at h
  change (bcMartonJoint T P).map Prod.snd = _ at h
  simpa only [probDist_snd_eq_map] using h

private def twoUseDmc {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype Z₁] [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    (T₁ : BroadcastChannel X₁ Y₁ Z₁) (T₂ : BroadcastChannel X₂ Y₂ Z₂) :
    DMC (X₁ × X₂) ((Y₁ × Z₁) × (Y₂ × Z₂)) where
  trans x y := T₁.trans x.1 y.1 * T₂.trans x.2 y.2
  nonneg x y := mul_nonneg (T₁.nonneg x.1 y.1) (T₂.nonneg x.2 y.2)
  sum_one x := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, T₂.sum_one, mul_one, T₁.sum_one]

private lemma map_onto_equiv_pmf {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (P : ProbDist Ω) (e : Ω ≃ Ω') (x : Ω') : (P.map e).pmf x = P.pmf (e.symm x) := by
  classical
  simp only [ProbDist.map]
  rw [Finset.sum_eq_single (e.symm x)]
  · simp
  · intro y _ hy
    have hxy : e y ≠ x := fun he => hy (e.injective (he.trans (e.apply_symm_apply x).symm))
    simp [hxy]
  · simp

/-- The two receiver pairs of a product channel have the output laws of their
factor channels at the corresponding input marginals. -/
private lemma bc_prod_output_use_marginals {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype Z₁] [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    (T₁ : BroadcastChannel X₁ Y₁ Z₁) (T₂ : BroadcastChannel X₂ Y₂ Z₂)
    (p : ProbDist (X₁ × X₂)) :
    let Q := ((bcProd T₁ T₂).joint p).snd
    Q.map (fun y => (y.1.1, y.2.1)) = (T₁.joint p.fst).snd ∧
      Q.map (fun y => (y.1.2, y.2.2)) = (T₂.joint p.snd).snd := by
  intro Q
  let e := Equiv.prodProdProdComm Y₁ Y₂ Z₁ Z₂
  let K := twoUseDmc T₁ T₂
  let J := K.joint p
  have hj : J = ((bcProd T₁ T₂).joint p).map ((Equiv.refl (X₁ × X₂)).prodCongr e) := by
    refine probDist_eq_of_pmf_eq ?_
    rintro ⟨x, y⟩
    rw [map_onto_equiv_pmf]
    rfl
  have h₁ (x : X₁ × X₂) (y : Y₁ × Z₁) : (marginalFst K).trans x y = T₁.trans x.1 y := by
    change (∑ z, T₁.trans x.1 y * T₂.trans x.2 z) = _
    rw [← Finset.mul_sum, T₂.sum_one, mul_one]
  have h₂ (x : X₁ × X₂) (z : Y₂ × Z₂) : (marginalSnd K).trans x z = T₂.trans x.2 z := by
    change (∑ y, T₁.trans x.1 y * T₂.trans x.2 z) = _
    rw [← Finset.sum_mul, T₁.sum_one, one_mul]
  have j₁ : J.map (fun j => (j.1, j.2.1)) = (dmcPrecomp T₁ Prod.fst).joint p := by
    rw [joint_map_fst_eq K p id J (by intro j; rfl)]
    refine probDist_eq_of_pmf_eq fun x => ?_
    change p.pmf x.1 * (marginalFst K).trans x.1 x.2 = p.pmf x.1 * T₁.trans x.1.1 x.2
    rw [h₁]
  have j₂ : J.map (fun j => (j.1, j.2.2)) = (dmcPrecomp T₂ Prod.snd).joint p := by
    rw [joint_map_snd_eq K p id J (by intro j; rfl)]
    refine probDist_eq_of_pmf_eq fun x => ?_
    change p.pmf x.1 * (marginalSnd K).trans x.1 x.2 = p.pmf x.1 * T₂.trans x.1.2 x.2
    rw [h₂]
  constructor
  · calc
      _ = (J.map (fun j => (j.1, j.2.1))).map Prod.snd := by
        rw [hj]
        simp only [Q, probDist_snd_eq_map, Bridge.map_comp_eq]
        rfl
      _ = _ := by
        rw [j₁, probDist_fst_eq_map, probDist_snd_eq_map,
          ← dmcPrecomp_joint_map T₁ Prod.fst p, Bridge.map_comp_eq]
        rfl
  · calc
      _ = (J.map (fun j => (j.1, j.2.2))).map Prod.snd := by
        rw [hj]
        simp only [Q, probDist_snd_eq_map, Bridge.map_comp_eq]
        rfl
      _ = _ := by
        rw [probDist_snd_eq_map, probDist_snd_eq_map, j₂,
          ← dmcPrecomp_joint_map T₂ Prod.snd p, Bridge.map_comp_eq]
        rfl

/-- Weighted output entropy subadditivity on the product-channel marginals. -/
theorem broadcastOutputEntropy_bcProd_le {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype Z₁] [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    (T₁ : BroadcastChannel X₁ Y₁ Z₁) (T₂ : BroadcastChannel X₂ Y₂ Z₂)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (p : ProbDist (X₁ × X₂)) :
    broadcastOutputEntropy (bcProd T₁ T₂) α p ≤
      broadcastOutputEntropy T₁ α p.fst + broadcastOutputEntropy T₂ α p.snd := by
  let Q := ((bcProd T₁ T₂).joint p).snd
  let Y := Q.map Prod.fst
  let Z := Q.map Prod.snd
  obtain ⟨h₁, h₂⟩ := bc_prod_output_use_marginals T₁ T₂ p
  have hY₁ : Y.fst = (T₁.joint p.fst).snd.map Prod.fst := by
    rw [← h₁, probDist_fst_eq_map, Bridge.map_comp_eq, Bridge.map_comp_eq]
    rfl
  have hZ₁ : Z.fst = (T₁.joint p.fst).snd.map Prod.snd := by
    rw [← h₁, probDist_fst_eq_map, Bridge.map_comp_eq, Bridge.map_comp_eq]
    rfl
  have hY₂ : Y.snd = (T₂.joint p.snd).snd.map Prod.fst := by
    rw [← h₂, probDist_snd_eq_map, Bridge.map_comp_eq, Bridge.map_comp_eq]
    rfl
  have hZ₂ : Z.snd = (T₂.joint p.snd).snd.map Prod.snd := by
    rw [← h₂, probDist_snd_eq_map, Bridge.map_comp_eq, Bridge.map_comp_eq]
    rfl
  have hY := mul_le_mul_of_nonneg_left (shannonEntropy_subadd Y) hα₀
  have hZ := mul_le_mul_of_nonneg_left (shannonEntropy_subadd Z) (sub_nonneg.mpr hα₁)
  rw [hY₁, hY₂] at hY
  rw [hZ₁, hZ₂] at hZ
  unfold broadcastOutputEntropy
  change α * shannonEntropy Y + (1 - α) * shannonEntropy Z ≤ _
  linarith only [hY, hZ]

/-- Dual additivity supplies the product upper bound whenever the factor
prior optimizations admit the selected tilts. -/
theorem martonPhi_bcProd_le_of_tilts {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype Z₁] [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    [Nonempty X₁] [Nonempty Y₁] [Nonempty Z₁] [Nonempty X₂] [Nonempty Y₂] [Nonempty Z₂]
    (T₁ : BroadcastChannel X₁ Y₁ Z₁) (T₂ : BroadcastChannel X₂ Y₂ Z₂)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (b₁ : X₁ → ℝ) (b₂ : X₂ → ℝ)
    (hB : dualFuncB (bcProd T₁ T₂) α (fun x => b₁ x.1 + b₂ x.2) ≤
      dualFuncB T₁ α b₁ + dualFuncB T₂ α b₂)
    (h₁ : ∀ p : ProbDist X₁, broadcastOutputEntropy T₁ α p + dualFuncB T₁ α b₁ ≤
      martonPhi T₁ α + ∑ x, p.pmf x * b₁ x)
    (h₂ : ∀ p : ProbDist X₂, broadcastOutputEntropy T₂ α p + dualFuncB T₂ α b₂ ≤
      martonPhi T₂ α + ∑ x, p.pmf x * b₂ x) :
    martonPhi (bcProd T₁ T₂) α ≤ martonPhi T₁ α + martonPhi T₂ α := by
  unfold martonPhi at ⊢
  apply csSup_le
  · exact ⟨_, 1, 1, 1, ProbDist.uniform, rfl⟩
  rintro _ ⟨kW, kU, kV, P, rfl⟩
  let b : X₁ × X₂ → ℝ := fun x => b₁ x.1 + b₂ x.2
  let p := P.map (fun t => t.2.2.2)
  have h := martonWeightedFunc_le_dualFuncB (bcProd T₁ T₂) hα₀ hα₁ b P
  have hY : (bcMartonJoint (bcProd T₁ T₂) P).map (fun t => t.2.1) =
      (((bcProd T₁ T₂).joint p).snd).map Prod.fst := by
    rw [← bc_marton_output_marginal (bcProd T₁ T₂) P, probDist_snd_eq_map, Bridge.map_comp_eq]
    rfl
  have hZ : (bcMartonJoint (bcProd T₁ T₂) P).map (fun t => t.2.2) =
      (((bcProd T₁ T₂).joint p).snd).map Prod.snd := by
    rw [← bc_marton_output_marginal (bcProd T₁ T₂) P, probDist_snd_eq_map, Bridge.map_comp_eq]
    rfl
  dsimp only at h
  rw [hY, hZ] at h
  change martonWeightedFunc (bcProd T₁ T₂) α P ≤
    broadcastOutputEntropy (bcProd T₁ T₂) α p - (∑ t, P.pmf t * b t.2.2.2) +
      dualFuncB (bcProd T₁ T₂) α b at h
  rw [sum_pmf_mul_comp] at h
  have hSplit : ∑ x, p.pmf x * b x =
      (∑ x, p.fst.pmf x * b₁ x) + ∑ x, p.snd.pmf x * b₂ x := by
    simp only [b, mul_add, Finset.sum_add_distrib]
    rw [sum_pmf_mul_comp p Prod.fst b₁, sum_pmf_mul_comp p Prod.snd b₂,
      ← probDist_fst_eq_map, ← probDist_snd_eq_map]
  change _ ≤ broadcastOutputEntropy (bcProd T₁ T₂) α p - (∑ x, p.pmf x * b x) +
    dualFuncB (bcProd T₁ T₂) α b at h
  rw [hSplit] at h
  change _ ≤ martonPhi T₁ α + martonPhi T₂ α
  linarith only [h, hB, h₁ p.fst, h₂ p.snd,
    broadcastOutputEntropy_bcProd_le T₁ T₂ hα₀ hα₁ p]

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  for declaration in
      [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.broadcastOutputEntropy_bcProd_le,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.martonPhi_bcProd_le_of_tilts] do
    let axioms ← collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
