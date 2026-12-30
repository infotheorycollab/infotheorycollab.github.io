import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ConcaveEnvelope
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.BarrierDecomposition
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.OneLetterDual
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SubadditivityAndBracket

/-! # Product laws for the one-point BSSC dual criterion -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.BinarySkewSymmetricBc
open InfoTheory.PaperProofs.InsertionDeletionJensenViolations
  (probDist_prod_map mutualInfo_prod_indep probDist_map_pair_fst probDist_map_pair_snd
    probDist_fst_eq_map probDist_snd_eq_map)

private def dualInputProductEquiv (U₁ V₁ X₁ U₂ V₂ X₂ : Type*) :
    ((U₁ × V₁ × X₁) × (U₂ × V₂ × X₂)) ≃ ((U₁ × U₂) × (V₁ × V₂) × (X₁ × X₂)) where
  toFun p := ((p.1.1, p.2.1), (p.1.2.1, p.2.2.1), (p.1.2.2, p.2.2.2))
  invFun p := ((p.1.1, p.2.1.1, p.2.2.1), (p.1.2, p.2.1.2, p.2.2.2))
  left_inv := by rintro ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩; rfl
  right_inv := by rintro ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩; rfl

private def dualJointProductEquiv (U₁ V₁ X₁ Y₁ Z₁ U₂ V₂ X₂ Y₂ Z₂ : Type*) :
    (((U₁ × V₁ × X₁) × (Y₁ × Z₁)) × ((U₂ × V₂ × X₂) × (Y₂ × Z₂))) ≃
      (((U₁ × U₂) × (V₁ × V₂) × (X₁ × X₂)) × ((Y₁ × Y₂) × (Z₁ × Z₂))) where
  toFun p := (dualInputProductEquiv U₁ V₁ X₁ U₂ V₂ X₂ (p.1.1, p.2.1),
    (p.1.2.1, p.2.2.1), (p.1.2.2, p.2.2.2))
  invFun p := (((p.1.1.1, p.1.2.1.1, p.1.2.2.1), (p.2.1.1, p.2.2.1)),
    ((p.1.1.2, p.1.2.1.2, p.1.2.2.2), (p.2.1.2, p.2.2.2)))
  left_inv := by rintro ⟨⟨⟨_, _, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _, _⟩, ⟨_, _⟩⟩⟩; rfl
  right_inv := by rintro ⟨⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩; rfl

private lemma dual_product_map_pmf_eq {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist A) (e : A ≃ B) (b : B) : (P.map e).pmf b = P.pmf (e.symm b) := by
  classical
  unfold ProbDist.map
  dsimp only
  rw [Finset.sum_eq_single (e.symm b)]
  · simp
  · intro a _ ha
    have h : e a ≠ b := fun h => ha (e.injective (h.trans (e.apply_symm_apply b).symm))
    simp [h]
  · simp

/-- The zero-tilt dual objective is additive on independent broadcast channels and auxiliary laws. -/
theorem dualFuncG_bcProd_zero_additive {U₁ V₁ X₁ Y₁ Z₁ U₂ V₂ X₂ Y₂ Z₂ : Type*}
    [Fintype U₁] [Fintype V₁] [Fintype X₁] [Fintype Y₁] [Fintype Z₁]
    [Fintype U₂] [Fintype V₂] [Fintype X₂] [Fintype Y₂] [Fintype Z₂]
    (W₁ : BroadcastChannel X₁ Y₁ Z₁) (W₂ : BroadcastChannel X₂ Y₂ Z₂) (α : ℝ)
    (P₁ : ProbDist (U₁ × V₁ × X₁)) (P₂ : ProbDist (U₂ × V₂ × X₂)) :
    let P := (P₁.prod P₂).map (dualInputProductEquiv U₁ V₁ X₁ U₂ V₂ X₂)
    dualFuncG (bcProd W₁ W₂) α (fun _ => 0) P =
      dualFuncG W₁ α (fun _ => 0) P₁ + dualFuncG W₂ α (fun _ => 0) P₂ := by
  intro P
  let e := dualJointProductEquiv U₁ V₁ X₁ Y₁ Z₁ U₂ V₂ X₂ Y₂ Z₂
  let J₁ := bcDualJoint W₁ P₁
  let J₂ := bcDualJoint W₂ P₂
  have hJ : bcDualJoint (bcProd W₁ W₂) P = (J₁.prod J₂).map e := by
    refine probDist_eq_of_pmf_eq fun v => ?_
    rcases v with ⟨⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩, ⟨x₁, x₂⟩⟩, ⟨⟨y₁, y₂⟩, ⟨z₁, z₂⟩⟩⟩
    simp only [bcDualJoint, bcProd, P, J₁, J₂, dual_product_map_pmf_eq, ProbDist.prod, e]
    change (P₁.pmf (u₁, v₁, x₁) * P₂.pmf (u₂, v₂, x₂)) *
        (W₁.trans x₁ (y₁, z₁) * W₂.trans x₂ (y₂, z₂)) =
      (P₁.pmf (u₁, v₁, x₁) * W₁.trans x₁ (y₁, z₁)) *
        (P₂.pmf (u₂, v₂, x₂) * W₂.trans x₂ (y₂, z₂))
    ring
  unfold dualFuncG
  dsimp only
  simp only [mul_zero, Finset.sum_const_zero, add_zero, hJ, P, Bridge.map_comp_eq]
  have hY : shannonEntropy ((J₁.prod J₂).map (fun t => (t.1.2.1, t.2.2.1))) =
      shannonEntropy (J₁.map fun t => t.2.1) + shannonEntropy (J₂.map fun t => t.2.1) := by
    rw [probDist_prod_map J₁ J₂ (fun t => t.2.1) (fun t => t.2.1), shannonEntropy_prod]
  have hZ : shannonEntropy ((J₁.prod J₂).map (fun t => (t.1.2.2, t.2.2.2))) =
      shannonEntropy (J₁.map fun t => t.2.2) + shannonEntropy (J₂.map fun t => t.2.2) := by
    rw [probDist_prod_map J₁ J₂ (fun t => t.2.2) (fun t => t.2.2), shannonEntropy_prod]
  have hUY : mutualInfo ((J₁.prod J₂).map (fun t => ((t.1.1.1, t.2.1.1), (t.1.2.1, t.2.2.1)))) =
      mutualInfo (J₁.map (fun t => (t.1.1, t.2.1))) + mutualInfo (J₂.map (fun t => (t.1.1, t.2.1))) := by
    rw [← mutualInfo_prod_indep]
    rw [← probDist_prod_map, Bridge.map_comp_eq]
    rfl
  have hVZ : mutualInfo ((J₁.prod J₂).map (fun t => ((t.1.1.2.1, t.2.1.2.1), (t.1.2.2, t.2.2.2)))) =
      mutualInfo (J₁.map (fun t => (t.1.2.1, t.2.2))) + mutualInfo (J₂.map (fun t => (t.1.2.1, t.2.2))) := by
    rw [← mutualInfo_prod_indep]
    rw [← probDist_prod_map, Bridge.map_comp_eq]
    rfl
  have hUV : mutualInfo ((P₁.prod P₂).map (fun t => ((t.1.1, t.2.1), (t.1.2.1, t.2.2.1)))) =
      mutualInfo (P₁.map (fun t => (t.1, t.2.1))) + mutualInfo (P₂.map (fun t => (t.1, t.2.1))) := by
    rw [← mutualInfo_prod_indep]
    rw [← probDist_prod_map, Bridge.map_comp_eq]
    rfl
  change (-α) * shannonEntropy ((J₁.prod J₂).map (fun t => (t.1.2.1, t.2.2.1))) -
      (1 - α) * shannonEntropy ((J₁.prod J₂).map (fun t => (t.1.2.2, t.2.2.2))) +
      mutualInfo ((J₁.prod J₂).map (fun t => ((t.1.1.1, t.2.1.1), (t.1.2.1, t.2.2.1)))) +
      mutualInfo ((J₁.prod J₂).map (fun t => ((t.1.1.2.1, t.2.1.2.1), (t.1.2.2, t.2.2.2)))) -
      mutualInfo ((P₁.prod P₂).map (fun t => ((t.1.1, t.2.1), (t.1.2.1, t.2.2.1)))) = _
  rw [hY, hZ, hUY, hVZ, hUV]
  change _ = ((-α) * shannonEntropy (J₁.map (fun z => z.2.1)) - (1 - α) * shannonEntropy (J₁.map (fun z => z.2.2)) +
      mutualInfo (J₁.map (fun z => (z.1.1, z.2.1))) + mutualInfo (J₁.map (fun z => (z.1.2.1, z.2.2))) -
      mutualInfo (P₁.map (fun z => (z.1, z.2.1)))) +
    ((-α) * shannonEntropy (J₂.map (fun z => z.2.1)) - (1 - α) * shannonEntropy (J₂.map (fun z => z.2.2)) +
      mutualInfo (J₂.map (fun z => (z.1.1, z.2.1))) + mutualInfo (J₂.map (fun z => (z.1.2.1, z.2.2))) -
      mutualInfo (P₂.map (fun z => (z.1, z.2.1))))
  ring


private lemma dual_mutualInfo_relabel {A A' B B' : Type*}
    [Fintype A] [Fintype A'] [Fintype B] [Fintype B']
    (P : ProbDist (A × B)) (e : A ≃ A') (d : B ≃ B') :
    mutualInfo (P.map (e.prodCongr d)) = mutualInfo P := by
  have hFst : (P.map (e.prodCongr d)).fst = P.fst.map e := by
    change (P.map (fun t => (e t.1, d t.2))).fst = _
    rw [probDist_map_pair_fst, probDist_fst_eq_map, Bridge.map_comp_eq]
    rfl
  have hSnd : (P.map (e.prodCongr d)).snd = P.snd.map d := by
    change (P.map (fun t => (e t.1, d t.2))).snd = _
    rw [probDist_map_pair_snd, probDist_snd_eq_map, Bridge.map_comp_eq]
    rfl
  unfold mutualInfo
  rw [hFst, hSnd, Bridge.shannonEntropy_map_equiv e, Bridge.shannonEntropy_map_equiv d,
    Bridge.shannonEntropy_map_equiv (e.prodCongr d)]

/-- Bijections of input, output and auxiliary symbols preserve the zero-tilt dual objective. -/
theorem dualFuncG_zero_channel_relabel {X Y Z U V X' Y' Z' U' V' : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    [Fintype X'] [Fintype Y'] [Fintype Z'] [Fintype U'] [Fintype V']
    (T : BroadcastChannel X Y Z) (T' : BroadcastChannel X' Y' Z') (α : ℝ)
    (eX : X ≃ X') (eY : Y ≃ Y') (eZ : Z ≃ Z') (eU : U ≃ U') (eV : V ≃ V')
    (hT : ∀ x y z, T'.trans (eX x) (eY y, eZ z) = T.trans x (y, z))
    (P : ProbDist (U × V × X)) :
    dualFuncG T' α (fun _ => 0) (P.map (eU.prodCongr (eV.prodCongr eX))) =
      dualFuncG T α (fun _ => 0) P := by
  let eP := eU.prodCongr (eV.prodCongr eX)
  let eJ := eP.prodCongr (eY.prodCongr eZ)
  let J := bcDualJoint T P
  let J' := bcDualJoint T' (P.map eP)
  have hJ : J' = J.map eJ := by
    refine probDist_eq_of_pmf_eq fun j => ?_
    rw [dual_product_map_pmf_eq]
    change (P.map eP).pmf j.1 * T'.trans j.1.2.2 j.2 = J.pmf (eJ.symm j)
    rw [dual_product_map_pmf_eq]
    rcases j with ⟨⟨u, v, x⟩, y, z⟩
    have h := hT (eX.symm x) (eY.symm y) (eZ.symm z)
    simp only [Equiv.apply_symm_apply] at h
    rw [h]
    rfl
  have hY : J'.map (fun j => j.2.1) = (J.map (fun j => j.2.1)).map eY := by
    rw [hJ, Bridge.map_comp_eq, Bridge.map_comp_eq]
    rfl
  have hZ : J'.map (fun j => j.2.2) = (J.map (fun j => j.2.2)).map eZ := by
    rw [hJ, Bridge.map_comp_eq, Bridge.map_comp_eq]
    rfl
  have hUY : J'.map (fun j => (j.1.1, j.2.1)) = (J.map (fun j => (j.1.1, j.2.1))).map (eU.prodCongr eY) := by
    rw [hJ, Bridge.map_comp_eq, Bridge.map_comp_eq]
    rfl
  have hVZ : J'.map (fun j => (j.1.2.1, j.2.2)) = (J.map (fun j => (j.1.2.1, j.2.2))).map (eV.prodCongr eZ) := by
    rw [hJ, Bridge.map_comp_eq, Bridge.map_comp_eq]
    rfl
  have hUV : (P.map eP).map (fun p => (p.1, p.2.1)) = (P.map (fun p => (p.1, p.2.1))).map (eU.prodCongr eV) := by
    rw [Bridge.map_comp_eq, Bridge.map_comp_eq]
    rfl
  change dualFuncG T' α (fun _ => 0) (P.map eP) = dualFuncG T α (fun _ => 0) P
  unfold dualFuncG
  dsimp only
  simp only [mul_zero, Finset.sum_const_zero, add_zero]
  change -α * shannonEntropy (J'.map (fun j => j.2.1)) - (1 - α) * shannonEntropy (J'.map (fun j => j.2.2)) +
    mutualInfo (J'.map (fun j => (j.1.1, j.2.1))) + mutualInfo (J'.map (fun j => (j.1.2.1, j.2.2))) -
    mutualInfo ((P.map eP).map (fun p => (p.1, p.2.1))) = _
  rw [hY, hZ, hUY, hVZ, hUV, Bridge.shannonEntropy_map_equiv eY, Bridge.shannonEntropy_map_equiv eZ,
    dual_mutualInfo_relabel, dual_mutualInfo_relabel, dual_mutualInfo_relabel]

/-- The two-by-two product chart attains twice the exact one-letter dual value. -/
theorem bssc_productChart_attains_two_dual (hGJNW : GengJogNairWang13 binarySkewSymmetricBC) :
    let q := q_a (1 / 2)
    ∃ P : ProbDist (Fin 2 × Fin 2),
      P.pmf (0, 0) = (1 - q) * q ∧ P.pmf (0, 1) = (1 - q) ^ 2 ∧
      P.pmf (1, 0) = q ^ 2 ∧ P.pmf (1, 1) = q * (1 - q) ∧
      dualFuncG (bcPower binarySkewSymmetricBC 2) (1 / 2) (fun _ => 0)
        (P.map (fun uv => (uv.1, uv.2, bsscBarrierProductEncoder uv.1 uv.2))) =
          2 * dualFuncB binarySkewSymmetricBC (1 / 2) (fun _ => 0) := by
  intro q
  have hExact := bssc_dualFuncB_value_and_unique hGJNW
  dsimp only at hExact
  have hq0 : 0 ≤ q := hExact.1.1
  have hq1 : q ≤ 1 := hExact.1.2
  have hq0' : 0 ≤ 1 - q := by linarith
  have hq1' : 1 - q ≤ 1 := by linarith
  let T := binarySkewSymmetricBC
  let T' := bcPower T 2
  let Pz0 := ProbDist.bernoulli (1 - q) hq0' hq1'
  let Py0 := ProbDist.bernoulli q hq0 hq1
  let Pz := Pz0.map (fun x => ((), x, x))
  let Py := Py0.map (fun x => (x, (), x))
  let Px := (Pz.prod Py).map (dualInputProductEquiv Unit Bool Bool Bool Unit Bool)
  let eU : Unit × Bool ≃ Fin 2 := (Equiv.uniqueProd Bool Unit).trans finTwoEquiv.symm
  let eV : Bool × Unit ≃ Fin 2 := (Equiv.prodUnique Bool Unit).trans finTwoEquiv.symm
  let eX : Bool × Bool ≃ BoolVec 2 := (finTwoArrowEquiv Bool).symm
  let eUV : Bool × Bool ≃ Fin 2 × Fin 2 := (Equiv.prodComm Bool Bool).trans
    (finTwoEquiv.symm.prodCongr finTwoEquiv.symm)
  let P : ProbDist (Fin 2 × Fin 2) := (Pz0.prod Py0).map eUV
  have hTransition : ∀ x y z, T'.trans (eX x) (eX y, eX z) = (bcProd T T).trans x (y, z) := by
    intro x y z
    simp [T', eX, bcPower, bcProd, Fin.prod_univ_two, finTwoArrowEquiv_symm_apply]
  have hMap : Px.map (eU.prodCongr (eV.prodCongr eX)) =
      P.map (fun uv => (uv.1, uv.2, bsscBarrierProductEncoder uv.1 uv.2)) := by
    dsimp only [Px, Pz, Py, P]
    rw [← probDist_prod_map]
    simp only [Bridge.map_comp_eq]
    congr 1
    funext xy
    rcases xy with ⟨x, y⟩
    cases x <;> cases y
    all_goals
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · rfl
        · funext i
          fin_cases i <;> rfl
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · change ((Pz0.prod Py0).map eUV).pmf (0, 0) = _
    rw [dual_product_map_pmf_eq]
    change (ProbDist.bernoulli (1 - q) hq0' hq1').pmf false * (ProbDist.bernoulli q hq0 hq1).pmf false = _
    simp [ProbDist.bernoulli, mul_comm]
  · change ((Pz0.prod Py0).map eUV).pmf (0, 1) = _
    rw [dual_product_map_pmf_eq]
    change (1 - q) * (1 - q) = _
    ring
  · change ((Pz0.prod Py0).map eUV).pmf (1, 0) = _
    rw [dual_product_map_pmf_eq]
    change (1 - (1 - q)) * q = _
    ring
  · change ((Pz0.prod Py0).map eUV).pmf (1, 1) = _
    rw [dual_product_map_pmf_eq]
    change (1 - q) * q = _
    ring
  · rw [← hMap, dualFuncG_zero_channel_relabel (bcProd T T) T' _ eX eX eX eU eV hTransition]
    have hProd := dualFuncG_bcProd_zero_additive T T (1 / 2) Pz Py
    dsimp only at hProd
    change dualFuncG (bcProd T T) (1 / 2) (fun _ => 0) Px = _ at hProd
    rw [hProd]
    change dualFuncG T (1 / 2) (fun _ => 0) Pz + dualFuncG T (1 / 2) (fun _ => 0) Py = _
    rw [show dualFuncG T (1 / 2) (fun _ => 0) Pz = _ from bssc_dual_branch_snd_eval hq0' hq1',
      show dualFuncG T (1 / 2) (fun _ => 0) Py = _ from bssc_dual_branch_eval hq0 hq1,
      hExact.2.1]
    simp only [sub_sub_cancel, bsscOneLetterDualBranch]
    ring

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncG_bcProd_zero_additive,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.dualFuncG_zero_channel_relabel,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_productChart_attains_two_dual] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
