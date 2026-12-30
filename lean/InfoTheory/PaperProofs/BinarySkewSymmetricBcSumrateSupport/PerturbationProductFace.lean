import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationDual
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.BarrierDecomposition

/-! # Entropic decomposition of the actual two-letter product face -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.PaperProofs.InsertionDeletionJensenViolations
  (probDist_map_pair_fst probDist_map_pair_snd probDist_fst_eq_map probDist_snd_eq_map probDist_prod_map)
open InfoTheory.Known.Certificates.BroadcastChannel (joint_map_fst_eq joint_map_snd_eq)

private lemma dualFuncG_entropy_form {U V X Y Z : Type*}
    [Fintype U] [Fintype V] [Fintype X] [Fintype Y] [Fintype Z]
    (T : BroadcastChannel X Y Z) (α : ℝ) (b : X → ℝ) (P : ProbDist (U × V × X)) :
    let J := bcDualJoint T P
    dualFuncG T α b P = (1 - α) * shannonEntropy (J.map (fun j => j.2.1)) +
      α * shannonEntropy (J.map (fun j => j.2.2)) +
      shannonEntropy (J.map (fun j => (j.1.1, j.1.2.1))) -
      shannonEntropy (J.map (fun j => (j.1.1, j.2.1))) -
      shannonEntropy (J.map (fun j => (j.1.2.1, j.2.2))) + ∑ t, P.pmf t * b t.2.2 := by
  intro J
  have h := (dualFuncG_dc_and_barrier_decomp T P).2
  simp only [barrierPhi, barrierPsiC, dualFuncG_kNew, condEntropy, probDist_map_pair_snd] at h
  have hSwap : ((bcDualJoint T P).map (fun j => (j.2.2, j.1.2.1))) =
      (J.map (fun j => (j.1.2.1, j.2.2))).map (Equiv.prodComm V Z) := by
    rw [Bridge.map_comp_eq]
    rfl
  rw [hSwap, shannonEntropy_map_equiv] at h
  unfold dualFuncG at h ⊢
  simp only [mul_zero, Finset.sum_const_zero, add_zero] at h
  dsimp only [J] at h ⊢
  linarith only [h]

/-- Precomposing by a deterministic auxiliary assignment keeps the same
physical channel joint law and appends the two auxiliary labels. -/
theorem bcDualJoint_deterministic_input {U V X Y Z : Type*}
    [Fintype U] [Fintype V] [Fintype X] [Fintype Y] [Fintype Z]
    (T : BroadcastChannel X Y Z) (p : ProbDist X) (u : X → U) (v : X → V) :
    bcDualJoint T (p.map (fun x => (u x, v x, x))) =
      (T.joint p).map (fun j => ((u j.1, v j.1, j.1), j.2)) := by
  exact (dmcPrecomp_joint_map (dmcPrecomp T (fun t : U × V × X => t.2.2))
    (fun x => (u x, v x, x)) p).symm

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

/-- The two use-coordinate input/output marginals of the actual product DMBC. -/
theorem bcProd_joint_use_marginals {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype Z₁] [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    (T₁ : BroadcastChannel X₁ Y₁ Z₁) (T₂ : BroadcastChannel X₂ Y₂ Z₂)
    (p : ProbDist (X₁ × X₂)) :
    let Q := (bcProd T₁ T₂).joint p
    Q.map (fun j => (j.1.1, j.2.1.1, j.2.2.1)) = T₁.joint p.fst ∧
      Q.map (fun j => (j.1.2, j.2.1.2, j.2.2.2)) = T₂.joint p.snd := by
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
      _ = (J.map (fun j => (j.1, j.2.1))).map (Prod.map Prod.fst id) := by
        rw [hj]
        simp only [Q, Bridge.map_comp_eq]
        rfl
      _ = _ := by
        rw [j₁, dmcPrecomp_joint_map, ← probDist_fst_eq_map]
  · calc
      _ = (J.map (fun j => (j.1, j.2.2))).map (Prod.map Prod.snd id) := by
        rw [hj]
        simp only [Q, Bridge.map_comp_eq]
        rfl
      _ = _ := by
        rw [j₂, dmcPrecomp_joint_map, ← probDist_snd_eq_map]

/-- The dual on a deterministic auxiliary assignment in joint-entropy form. -/
theorem dualFuncG_deterministic_entropy {U V X Y Z : Type*}
    [Fintype U] [Fintype V] [Fintype X] [Fintype Y] [Fintype Z]
    (T : BroadcastChannel X Y Z) (α : ℝ) (b : X → ℝ) (p : ProbDist X) (u : X → U) (v : X → V) :
    let J := T.joint p
    dualFuncG T α b (p.map (fun x => (u x, v x, x))) =
      (1 - α) * shannonEntropy (J.map (fun j => j.2.1)) +
      α * shannonEntropy (J.map (fun j => j.2.2)) +
      shannonEntropy (J.map (fun j => (u j.1, v j.1))) -
      shannonEntropy (J.map (fun j => (u j.1, j.2.1))) -
      shannonEntropy (J.map (fun j => (v j.1, j.2.2))) + ∑ x, p.pmf x * b x := by
  intro J
  rw [dualFuncG_entropy_form, bcDualJoint_deterministic_input]
  simp only [Bridge.map_comp_eq, Function.comp_def]
  rw [← sum_pmf_mul_comp p (fun x => (u x, v x, x)) (fun t => b t.2.2)]

private lemma entropy_prod_decompose {A B Ω : Type*} [Fintype A] [Fintype B] [Fintype Ω]
    (J : ProbDist Ω) (a : Ω → A) (b : Ω → B) :
    shannonEntropy (J.map (fun j => (a j, b j))) =
      shannonEntropy (J.map a) + shannonEntropy (J.map b) - mutualInfo (J.map (fun j => (a j, b j))) := by
  unfold mutualInfo
  rw [probDist_map_pair_fst, probDist_map_pair_snd]
  ring

private lemma entropy_prod_group {A B C D Ω : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Ω]
    (J : ProbDist Ω) (a : Ω → A) (b : Ω → B) (c : Ω → C) (d : Ω → D) :
    shannonEntropy (J.map (fun j => ((a j, b j), (c j, d j)))) =
      shannonEntropy (J.map (fun j => ((a j, c j), (b j, d j)))) := by
  let e := Equiv.prodProdProdComm A B C D
  have h : J.map (fun j => ((a j, c j), (b j, d j))) =
      (J.map (fun j => ((a j, b j), (c j, d j)))).map e := by
    rw [Bridge.map_comp_eq]
    rfl
  rw [h, shannonEntropy_map_equiv]

/-- The product active faces have the sum of the two marginal branch
objectives plus five cross-use mutual information terms. The factor
assignments include both constant-auxiliary branches and their products. -/
theorem dualFuncG_product_face_decomposition {X₁ Y₁ Z₁ X₂ Y₂ Z₂ U₁ V₁ U₂ V₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype Z₁] [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    [Fintype U₁] [Fintype V₁] [Fintype U₂] [Fintype V₂]
    (T₁ : BroadcastChannel X₁ Y₁ Z₁) (T₂ : BroadcastChannel X₂ Y₂ Z₂)
    (α : ℝ) (b₁ : X₁ → ℝ) (b₂ : X₂ → ℝ) (p : ProbDist (X₁ × X₂))
    (u₁ : X₁ → U₁) (v₁ : X₁ → V₁) (u₂ : X₂ → U₂) (v₂ : X₂ → V₂) :
    let J := (bcProd T₁ T₂).joint p
    dualFuncG (bcProd T₁ T₂) α (fun x => b₁ x.1 + b₂ x.2)
        (p.map (fun x => ((u₁ x.1, u₂ x.2), (v₁ x.1, v₂ x.2), x))) =
      dualFuncG T₁ α b₁ (p.fst.map (fun x => (u₁ x, v₁ x, x))) +
        dualFuncG T₂ α b₂ (p.snd.map (fun x => (u₂ x, v₂ x, x))) -
      (1 - α) * mutualInfo (J.map (fun j => j.2.1)) -
      α * mutualInfo (J.map (fun j => j.2.2)) -
      mutualInfo (J.map (fun j => ((u₁ j.1.1, v₁ j.1.1), (u₂ j.1.2, v₂ j.1.2)))) +
      mutualInfo (J.map (fun j => ((u₁ j.1.1, j.2.1.1), (u₂ j.1.2, j.2.1.2)))) +
      mutualInfo (J.map (fun j => ((v₁ j.1.1, j.2.2.1), (v₂ j.1.2, j.2.2.2)))) := by
  intro J
  let J₁ := T₁.joint p.fst
  let J₂ := T₂.joint p.snd
  obtain ⟨h₁, h₂⟩ := bcProd_joint_use_marginals T₁ T₂ p
  change J.map (fun j => (j.1.1, j.2.1.1, j.2.2.1)) = J₁ at h₁
  change J.map (fun j => (j.1.2, j.2.1.2, j.2.2.2)) = J₂ at h₂
  have hY := entropy_prod_decompose J (fun j => j.2.1.1) (fun j => j.2.1.2)
  have hZ := entropy_prod_decompose J (fun j => j.2.2.1) (fun j => j.2.2.2)
  have hUV := entropy_prod_decompose J (fun j => (u₁ j.1.1, v₁ j.1.1)) (fun j => (u₂ j.1.2, v₂ j.1.2))
  have hUY := entropy_prod_decompose J (fun j => (u₁ j.1.1, j.2.1.1)) (fun j => (u₂ j.1.2, j.2.1.2))
  have hVZ := entropy_prod_decompose J (fun j => (v₁ j.1.1, j.2.2.1)) (fun j => (v₂ j.1.2, j.2.2.2))
  have hTilt : ∑ x, p.pmf x * (b₁ x.1 + b₂ x.2) =
      (∑ x, p.fst.pmf x * b₁ x) + ∑ x, p.snd.pmf x * b₂ x := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [sum_pmf_mul_comp p Prod.fst b₁, sum_pmf_mul_comp p Prod.snd b₂,
      ← probDist_fst_eq_map, ← probDist_snd_eq_map]
  rw [dualFuncG_deterministic_entropy (bcProd T₁ T₂) α _ p
      (fun x => (u₁ x.1, u₂ x.2)) (fun x => (v₁ x.1, v₂ x.2)),
    dualFuncG_deterministic_entropy T₁, dualFuncG_deterministic_entropy T₂]
  change (1 - α) * shannonEntropy (J.map (fun j => j.2.1)) +
    α * shannonEntropy (J.map (fun j => j.2.2)) +
    shannonEntropy (J.map (fun j => ((u₁ j.1.1, u₂ j.1.2), (v₁ j.1.1, v₂ j.1.2)))) -
      shannonEntropy (J.map (fun j => ((u₁ j.1.1, u₂ j.1.2), (j.2.1.1, j.2.1.2)))) -
      shannonEntropy (J.map (fun j => ((v₁ j.1.1, v₂ j.1.2), (j.2.2.1, j.2.2.2)))) + _ = _
  rw [entropy_prod_group J (fun j => u₁ j.1.1) (fun j => u₂ j.1.2) (fun j => v₁ j.1.1),
    entropy_prod_group J (fun j => u₁ j.1.1) (fun j => u₂ j.1.2) (fun j => j.2.1.1),
    entropy_prod_group J (fun j => v₁ j.1.1) (fun j => v₂ j.1.2) (fun j => j.2.2.1), hTilt]
  dsimp only [J₁, J₂] at h₁ h₂
  rw [← h₁, ← h₂]
  simp only [Bridge.map_comp_eq, Function.comp_def]
  linear_combination (1 - α) * hY + α * hZ + hUV - hUY - hVZ

/-- At a product input law, every pair of variables formed separately from
the two channel uses is independent under the actual channel joint law. -/
theorem bcProd_joint_cross_use_mi_zero {X₁ Y₁ Z₁ X₂ Y₂ Z₂ A B : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype Z₁] [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    [Fintype A] [Fintype B]
    (T₁ : BroadcastChannel X₁ Y₁ Z₁) (T₂ : BroadcastChannel X₂ Y₂ Z₂)
    (p₁ : ProbDist X₁) (p₂ : ProbDist X₂) (a : X₁ × Y₁ × Z₁ → A) (b : X₂ × Y₂ × Z₂ → B) :
    mutualInfo (((bcProd T₁ T₂).joint (p₁.prod p₂)).map
      (fun j => (a (j.1.1, j.2.1.1, j.2.2.1), b (j.1.2, j.2.1.2, j.2.2.2)))) = 0 := by
  let e := ((Equiv.refl (X₁ × X₂)).prodCongr (Equiv.prodProdProdComm Y₁ Y₂ Z₁ Z₂)).trans
    (Equiv.prodProdProdComm X₁ X₂ (Y₁ × Z₁) (Y₂ × Z₂))
  let J := (bcProd T₁ T₂).joint (p₁.prod p₂)
  let J₁ := T₁.joint p₁
  let J₂ := T₂.joint p₂
  have hJ : J.map e = J₁.prod J₂ := by
    refine probDist_eq_of_pmf_eq ?_
    rintro ⟨⟨x₁, y₁, z₁⟩, ⟨x₂, y₂, z₂⟩⟩
    rw [map_onto_equiv_pmf]
    change (p₁.pmf x₁ * p₂.pmf x₂) * (T₁.trans x₁ (y₁, z₁) * T₂.trans x₂ (y₂, z₂)) =
      (p₁.pmf x₁ * T₁.trans x₁ (y₁, z₁)) * (p₂.pmf x₂ * T₂.trans x₂ (y₂, z₂))
    ring
  have hMap : J.map (fun j => (a (j.1.1, j.2.1.1, j.2.2.1), b (j.1.2, j.2.1.2, j.2.2.2))) =
      (J.map e).map (fun j => (a j.1, b j.2)) := by
    rw [Bridge.map_comp_eq]
    rfl
  change mutualInfo (J.map _) = 0
  rw [hMap, hJ, probDist_prod_map]
  simp [mutualInfo, Known.shannonEntropy_prod_fst, Known.shannonEntropy_prod_snd, shannonEntropy_prod]

/-- The product face at an independent input has exactly the sum of its
two scalar branch values. -/
theorem dualFuncG_product_face_at_indep {X₁ Y₁ Z₁ X₂ Y₂ Z₂ U₁ V₁ U₂ V₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype Z₁] [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    [Fintype U₁] [Fintype V₁] [Fintype U₂] [Fintype V₂]
    (T₁ : BroadcastChannel X₁ Y₁ Z₁) (T₂ : BroadcastChannel X₂ Y₂ Z₂)
    (α : ℝ) (b₁ : X₁ → ℝ) (b₂ : X₂ → ℝ) (p₁ : ProbDist X₁) (p₂ : ProbDist X₂)
    (u₁ : X₁ → U₁) (v₁ : X₁ → V₁) (u₂ : X₂ → U₂) (v₂ : X₂ → V₂) :
    dualFuncG (bcProd T₁ T₂) α (fun x => b₁ x.1 + b₂ x.2)
        ((p₁.prod p₂).map (fun x => ((u₁ x.1, u₂ x.2), (v₁ x.1, v₂ x.2), x))) =
      dualFuncG T₁ α b₁ (p₁.map (fun x => (u₁ x, v₁ x, x))) +
        dualFuncG T₂ α b₂ (p₂.map (fun x => (u₂ x, v₂ x, x))) := by
  let J := (bcProd T₁ T₂).joint (p₁.prod p₂)
  have h₁ : (p₁.prod p₂).fst = p₁ := by
    refine probDist_eq_of_pmf_eq fun x => ?_
    simp only [ProbDist.fst, ProbDist.prod, ← Finset.mul_sum, p₂.sum_one, mul_one]
  have h₂ : (p₁.prod p₂).snd = p₂ := by
    refine probDist_eq_of_pmf_eq fun x => ?_
    simp only [ProbDist.snd, ProbDist.prod, ← Finset.sum_mul, p₁.sum_one, one_mul]
  have hY : mutualInfo (J.map (fun j => j.2.1)) = 0 :=
    bcProd_joint_cross_use_mi_zero T₁ T₂ p₁ p₂
      (fun x => x.2.1) (fun x => x.2.1)
  have hZ : mutualInfo (J.map (fun j => j.2.2)) = 0 :=
    bcProd_joint_cross_use_mi_zero T₁ T₂ p₁ p₂
      (fun x => x.2.2) (fun x => x.2.2)
  have hUV := bcProd_joint_cross_use_mi_zero T₁ T₂ p₁ p₂
    (fun x => (u₁ x.1, v₁ x.1)) (fun x => (u₂ x.1, v₂ x.1))
  have hUY := bcProd_joint_cross_use_mi_zero T₁ T₂ p₁ p₂
    (fun x => (u₁ x.1, x.2.1)) (fun x => (u₂ x.1, x.2.1))
  have hVZ := bcProd_joint_cross_use_mi_zero T₁ T₂ p₁ p₂
    (fun x => (v₁ x.1, x.2.2)) (fun x => (v₂ x.1, x.2.2))
  dsimp only [J] at hY hZ
  rw [dualFuncG_product_face_decomposition T₁ T₂ α b₁ b₂ _ u₁ v₁ u₂ v₂]
  simp only [h₁, h₂, hY, hZ, hUV, hUY, hVZ, mul_zero, sub_zero, add_zero]

private lemma entropy_map_comp_injective {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] (P : ProbDist A) (f : A → B) (g : B → C)
    (hg : Function.Injective g) :
    shannonEntropy (P.map (fun a => g (f a))) = shannonEntropy (P.map f) := by
  change shannonEntropy (P.map (g ∘ f)) = _
  rw [← Bridge.map_comp_eq, shannonEntropy_map_injective _ hg]

/-- Relabeling either auxiliary alphabet by an injection preserves the
tilted objective even when a chart gains unused auxiliary labels. -/
theorem dualFuncG_map_aux_injective {X Y Z U V U' V' : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype U'] [Fintype V']
    (T : BroadcastChannel X Y Z) (α : ℝ) (b : X → ℝ) (P : ProbDist (U × V × X))
    (iU : U → U') (iV : V → V') (hU : Function.Injective iU) (hV : Function.Injective iV) :
    dualFuncG T α b (P.map (fun t => (iU t.1, iV t.2.1, t.2.2))) =
      dualFuncG T α b P := by
  let f (t : U × V × X) := (iU t.1, iV t.2.1, t.2.2)
  let J := bcDualJoint T P
  let J' := bcDualJoint T (P.map f)
  have hJ : J' = J.map (Prod.map f id) :=
    (dmcPrecomp_joint_map (dmcPrecomp T (fun t : U' × V' × X => t.2.2)) f P).symm
  have hY : J'.map (fun j => j.2.1) = J.map (fun j => j.2.1) := by
    rw [hJ, Bridge.map_comp_eq]
    rfl
  have hZ : J'.map (fun j => j.2.2) = J.map (fun j => j.2.2) := by
    rw [hJ, Bridge.map_comp_eq]
    rfl
  have hUV : shannonEntropy (J'.map (fun j => (j.1.1, j.1.2.1))) =
      shannonEntropy (J.map (fun j => (j.1.1, j.1.2.1))) := by
    rw [hJ, Bridge.map_comp_eq]
    exact entropy_map_comp_injective J (fun j => (j.1.1, j.1.2.1)) (Prod.map iU iV)
      (fun x y h => Prod.ext (hU (congrArg Prod.fst h)) (hV (congrArg Prod.snd h)))
  have hUY : shannonEntropy (J'.map (fun j => (j.1.1, j.2.1))) =
      shannonEntropy (J.map (fun j => (j.1.1, j.2.1))) := by
    rw [hJ, Bridge.map_comp_eq]
    exact entropy_map_comp_injective J (fun j => (j.1.1, j.2.1)) (Prod.map iU id)
      (fun x y h => Prod.ext (hU (congrArg Prod.fst h)) (congrArg (Prod.snd : U' × Y → Y) h))
  have hVZ : shannonEntropy (J'.map (fun j => (j.1.2.1, j.2.2))) =
      shannonEntropy (J.map (fun j => (j.1.2.1, j.2.2))) := by
    rw [hJ, Bridge.map_comp_eq]
    exact entropy_map_comp_injective J (fun j => (j.1.2.1, j.2.2)) (Prod.map iV id)
      (fun x y h => Prod.ext (hV (congrArg Prod.fst h)) (congrArg (Prod.snd : V' × Z → Z) h))
  change dualFuncG T α b (P.map f) = _
  rw [dualFuncG_entropy_form T α b (P.map f), dualFuncG_entropy_form T α b P]
  change (1 - α) * shannonEntropy (J'.map (fun j => j.2.1)) +
    α * shannonEntropy (J'.map (fun j => j.2.2)) +
    shannonEntropy (J'.map (fun j => (j.1.1, j.1.2.1))) -
    shannonEntropy (J'.map (fun j => (j.1.1, j.2.1))) -
    shannonEntropy (J'.map (fun j => (j.1.2.1, j.2.2))) + _ = _
  rw [hY, hZ, hUV, hUY, hVZ, ← sum_pmf_mul_comp P f (fun t => b t.2.2)]

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  for declaration in
      [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bcDualJoint_deterministic_input,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bcProd_joint_use_marginals,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncG_product_face_decomposition,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bcProd_joint_cross_use_mi_zero,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncG_product_face_at_indep,
       ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncG_map_aux_injective] do
    let axioms ← collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
