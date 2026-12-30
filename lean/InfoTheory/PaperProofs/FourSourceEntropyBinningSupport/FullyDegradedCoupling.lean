import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.PartialDegradationExact

/-! # Output relabeling and the fully degraded coupling -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-! ### 1. Output Relabeling Invariance -/

/-- Relabel the 3 outputs of `P` by a permutation `σ : Fin 3 ≃ Fin 3`. -/
def relabelOutputs {X : Type} {Y : Fin 3 → Type} [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (σ : Fin 3 ≃ Fin 3) :
    ProbDist (X × (∀ j : Fin 3, Y (σ j))) :=
  P.map (fun t => (t.1, fun j => t.2 (σ j)))

/-- Relabel the output coordinates of a 4-vector `v` by `σ : Fin 3 ≃ Fin 3`. -/
def relabelVec (σ : Fin 3 ≃ Fin 3) (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  Fin.cases (v 0) (fun j => v (σ j).succ)

lemma dot_relabelVec (σ : Fin 3 ≃ Fin 3) (w v : Fin 4 → ℝ) :
    dot (relabelVec σ w) v = dot w (relabelVec σ.symm v) := by
  unfold dot
  rw [Fin.sum_univ_succ (fun i : Fin 4 => relabelVec σ w i * v i),
    Fin.sum_univ_succ (fun i : Fin 4 => w i * relabelVec σ.symm v i)]
  simp only [relabelVec, Fin.cases_zero, Fin.cases_succ]
  congr 1
  exact Fintype.sum_equiv σ (fun j => w (σ j).succ * v j.succ)
    (fun j => w j.succ * v (σ.symm j).succ) (fun j => by simp)

lemma relabelOutputs_fst {X : Type} {Y : Fin 3 → Type} [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (σ : Fin 3 ≃ Fin 3) :
    (relabelOutputs P σ).fst = P.fst := by
  unfold relabelOutputs
  rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
  exact (fst_eq_map _).symm

theorem sourceChannel_eq_of_joint_marginal {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P Q : ProbDist (X × (∀ j : Fin m, Y j))) (j : Fin m)
    (hX : P.fst = Q.fst)
    (hXY : P.map (fun t => (t.1, t.2 j)) = Q.map (fun t => (t.1, t.2 j))) :
    sourceChannel P j = sourceChannel Q j := by
  classical
  funext x
  have hY := congrArg (fun (R : ProbDist (X × Y j)) => R.map Prod.snd) hXY
  simp only [InfoTheory.Bridge.map_comp_eq, Function.comp_apply] at hY
  unfold sourceChannel
  by_cases hx : 0 < Q.fst.pmf x
  · rw [dif_pos (by rw [hX]; exact hx), dif_pos hx]
    apply ProbDist.ext_pmf
    funext y
    dsimp only
    rw [hX, hXY]
  · rw [dif_neg (by rw [hX]; exact hx), dif_neg hx]
    exact hY

lemma relabelOutputs_sourceChannel {X : Type} {Y : Fin 3 → Type} [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (σ : Fin 3 ≃ Fin 3) (j : Fin 3) :
    sourceChannel (relabelOutputs P σ) j = sourceChannel P (σ j) := by
  funext x; unfold sourceChannel relabelOutputs
  have hfst : (P.map (fun t => (t.1, fun l => t.2 (σ l)))).fst = P.fst := relabelOutputs_fst P σ
  have hm : (P.map (fun t => (t.1, fun l => t.2 (σ l)))).map (fun t => (t.1, t.2 j)) =
      P.map (fun t => (t.1, t.2 (σ j))) := by rw [InfoTheory.Bridge.map_comp_eq] <;> rfl
  have hm2 : (P.map (fun t => (t.1, fun l => t.2 (σ l)))).map (fun t => t.2 j) =
      P.map (fun t => t.2 (σ j)) := by rw [InfoTheory.Bridge.map_comp_eq] <;> rfl
  by_cases hx : 0 < P.fst.pmf x
  · rw [dif_pos (by rwa [hfst]), dif_pos hx]
    apply ProbDist.ext_pmf; funext y; dsimp only; rw [hfst, hm]
  · rw [dif_neg (by rwa [hfst]), dif_neg hx, hm2]

lemma relabelOutputs_kSourceTuple {X : Type} {Y : Fin 3 → Type} [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (σ : Fin 3 ≃ Fin 3)
    (n K : ℕ) (f : (Fin n → X) → Fin K) :
    kSourceTuple (relabelOutputs P σ) n K f = relabelVec σ (kSourceTuple P n K f) := by
  have hProd : prodDist (relabelOutputs P σ) n =
      (prodDist P n).map (fun z r => ((z r).1, fun j => (z r).2 (σ j))) :=
    (prodDist_map P (fun t => (t.1, fun j => t.2 (σ j))) n).symm
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · unfold kSourceTuple relabelVec
    simp only [Fin.cases_zero]
    rw [hProd, InfoTheory.Bridge.map_comp_eq] <;> rfl
  · unfold kSourceTuple relabelVec
    simp only [Fin.cases_succ]
    rw [hProd, InfoTheory.Bridge.map_comp_eq] <;> rfl

lemma relabelOutputs_kSourceSupport {X : Type} {Y : Fin 3 → Type} [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (σ : Fin 3 ≃ Fin 3) (w : Fin 4 → ℝ) :
    kSourceSupport (relabelOutputs P σ) (relabelVec σ w) = kSourceSupport P w := by
  have hbi : Function.LeftInverse (relabelVec σ.symm) (relabelVec σ) := fun v => by
    funext i
    refine Fin.cases rfl (fun j => by simp [relabelVec]) i
  have heq : kSourceRegion (relabelOutputs P σ) = relabelVec σ '' kSourceRegion P := by
    have hcont : Continuous (relabelVec σ) := by
      refine continuous_pi fun i => Fin.cases (continuous_apply 0) (fun j => continuous_apply (σ j).succ) i
    have hinv : Continuous (relabelVec σ.symm) := by
      refine continuous_pi fun i => Fin.cases (continuous_apply 0) (fun j => continuous_apply (σ.symm j).succ) i
    have hri : Function.RightInverse (relabelVec σ.symm) (relabelVec σ) := fun v => by
      funext i
      refine Fin.cases rfl (fun j => by simp [relabelVec]) i
    let hHomeo : (Fin 4 → ℝ) ≃ₜ (Fin 4 → ℝ) :=
      { toFun := relabelVec σ, invFun := relabelVec σ.symm, left_inv := hbi, right_inv := hri,
        continuous_toFun := hcont, continuous_invFun := hinv }
    have hach : kSourceSet (relabelOutputs P σ) = hHomeo '' kSourceSet P := by
      ext u
      constructor
      · rintro ⟨n, K, f, hn, hK, rfl⟩
        exact ⟨kSourceTuple P n K f, ⟨n, K, f, hn, hK, rfl⟩, (relabelOutputs_kSourceTuple P σ n K f).symm⟩
      · rintro ⟨v, ⟨n, K, f, hn, hK, rfl⟩, rfl⟩
        exact ⟨n, K, f, hn, hK, (relabelOutputs_kSourceTuple P σ n K f).symm⟩
    unfold kSourceRegion
    rw [hach, ← hHomeo.image_closure]
    rfl
  have hValue (v : Fin 4 → ℝ) : dot (relabelVec σ w) (relabelVec σ v) = dot w v := by
    rw [dot_relabelVec, hbi v]
  unfold kSourceSupport
  rw [heq]
  congr 1
  ext r
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, hr⟩
    exact ⟨v, hv, hr.trans (hValue v)⟩
  · rintro ⟨v, hv, hr⟩
    exact ⟨relabelVec σ v, ⟨v, hv, rfl⟩, hr.trans (hValue v).symm⟩

set_option maxHeartbeats 1500000 in
lemma relabelOutputs_RmBounded {X : Type} {Y : Fin 3 → Type} [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (σ : Fin 3 ≃ Fin 3) {m B : ℕ}
    {v : Fin 4 → ℝ} (hv : v ∈ RmBounded (relabelOutputs P σ) m B) :
    relabelVec σ.symm v ∈ RmBounded P m B := by
  rcases hv with ⟨C, c, hcard, hfeas, rfl⟩
  let eY : (∀ j : Fin 3, Y (σ j)) ≃ (∀ j : Fin 3, Y j) := Equiv.piCongrLeft Y σ
  let C' : NestedChain P m :=
    { U := C.U
      instFin := C.instFin
      joint := C.joint.map (fun t => (t.1, t.2.1, eY t.2.2))
      margXY := by
        rw [InfoTheory.Bridge.map_comp_eq]
        have h := congrArg (fun d => d.map (fun p : X × (∀ j : Fin 3, Y (σ j)) => (p.1, eY p.2))) C.margXY
        rw [InfoTheory.Bridge.map_comp_eq] at h
        refine h.trans ?_
        unfold relabelOutputs; rw [InfoTheory.Bridge.map_comp_eq]
        convert map_id_eq P using 1; congr 1; funext ⟨x, y⟩
        exact Prod.ext rfl (eY.right_inv y)
      markovY := by
        have hm := C.markovY
        simp only [IsMarkovChain, condMutualInfo_eq_condEntropy_sub',
          InfoTheory.Bridge.map_comp_eq] at hm ⊢
        change condEntropy (C.joint.map (fun t => (t.1, t.2.1))) -
          condEntropy (C.joint.map (fun t => (t.1, (eY t.2.2, t.2.1)))) = 0
        change condEntropy (C.joint.map (fun t => (t.1, t.2.1))) -
          condEntropy (C.joint.map (fun t => (t.1, (t.2.2, t.2.1)))) = 0 at hm
        have hc := condEntropy_map_prodCongr
          (C.joint.map (fun t => (t.1, (t.2.2, t.2.1)))) (Equiv.refl _)
            (Equiv.prodCongr eY (Equiv.refl _))
        rw [InfoTheory.Bridge.map_comp_eq] at hc
        change condEntropy (C.joint.map (fun t => (t.1, (eY t.2.2, t.2.1)))) = _ at hc
        rwa [hc]
      markovStep := fun s => by
        have hm := C.markovStep s
        simp only [IsMarkovChain, InfoTheory.Bridge.map_comp_eq, Function.comp_def] at hm ⊢
        exact hm }
  have hstep_eq (s : Fin (m + 1)) : C'.stageStepInfo s = C.stageStepInfo s := by
    exact congrArg condMutualInfo (InfoTheory.Bridge.map_comp_eq C.joint
      (fun t => (t.1, t.2.1, eY t.2.2))
      (fun t => (t.2.1, C'.stageVal s.succ t, C'.stageVal s.castSucc t)))
  have hfeas' : C'.FeasibleCosts c := ⟨hfeas.1, fun s => by rw [hstep_eq s]; exact hfeas.2 s⟩
  refine ⟨C', c, hcard, hfeas', ?_⟩
  funext i; refine Fin.cases rfl (fun j => ?_) i
  unfold relabelVec NestedChain.tuple; simp only [Fin.cases_succ]
  congr 1
  funext s
  congr 1
  let eCast : Y (σ (σ.symm j)) ≃ Y j := Equiv.cast (by rw [σ.apply_symm_apply])
  have hc := condEntropy_map_prodCongr
    (C.joint.map (fun t => (t.2.2 (σ.symm j), C.stageVal s t))) eCast (Equiv.refl _)
  rw [InfoTheory.Bridge.map_comp_eq] at hc
  have hFns :
      ((fun ab : Y (σ (σ.symm j)) × C.stageType s => (eCast ab.1, ab.2)) ∘
        fun t => (t.2.2 (σ.symm j), C.stageVal s t)) =
      ((fun t => (t.2.2 j, C'.stageVal s t)) ∘ fun t => (t.1, t.2.1, eY t.2.2)) := by
    funext t
    refine Prod.ext ?_ rfl
    change eCast (t.2.2 (σ.symm j)) = (Equiv.piCongrLeft Y σ) t.2.2 j
    rw [Equiv.piCongrLeft_apply]
    apply eq_of_heq
    dsimp only [eCast, Equiv.cast_apply]
    refine (cast_heq _ _).trans ?_
    symm
    rw [eqRec_heq_iff] <;> rfl
  change condEntropy (C.joint.map
    ((fun ab : Y (σ (σ.symm j)) × C.stageType s => (eCast ab.1, ab.2)) ∘
      fun t => (t.2.2 (σ.symm j), C.stageVal s t))) = _ at hc
  rw [hFns] at hc
  have hMap := congrArg condEntropy (InfoTheory.Bridge.map_comp_eq C.joint
    (fun t => (t.1, t.2.1, eY t.2.2)) (fun t => (t.2.2 j, C'.stageVal s t)))
  exact hc.symm.trans hMap.symm

/-! ### 2. Physical Coupling for `X - Y₁ - Y₂ - Y₃` and the `(+, -, +)` Orthant -/

/-- Fully degraded physical coupling `P_full` for `X - Y₁ - Y₂ - Y₃`. -/
def fullyDegradedCoupling {X : Type} {Y : Fin 3 → Type} [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (D12 : Channel (Y 0) (Y 1)) (D23 : Channel (Y 1) (Y 2)) :
    ProbDist (X × (∀ j : Fin 3, Y j)) where
  pmf := fun t =>
    P.fst.pmf t.1 * (sourceChannel P 0 t.1).pmf (t.2 0) *
      (D12 (t.2 0)).pmf (t.2 1) * (D23 (t.2 1)).pmf (t.2 2)
  nonneg := fun t =>
    mul_nonneg (mul_nonneg (mul_nonneg (P.fst.nonneg t.1) ((sourceChannel P 0 t.1).nonneg _))
      ((D12 _).nonneg _)) ((D23 _).nonneg _)
  sum_one := by
    let e3 : (∀ j : Fin 3, Y j) ≃ (Y 0 × Y 1 × Y 2) :=
      { toFun := fun y => (y 0, y 1, y 2)
        invFun := fun p j => match j with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
        left_inv := fun y => funext fun j => by fin_cases j <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : X, ∑ y : (∀ j : Fin 3, Y j),
        P.fst.pmf x * (sourceChannel P 0 x).pmf (y 0) * (D12 (y 0)).pmf (y 1) * (D23 (y 1)).pmf (y 2) =
        P.fst.pmf x := fun x => by
      refine (Fintype.sum_equiv e3 _ (fun p =>
        P.fst.pmf x * (sourceChannel P 0 x).pmf p.1 * (D12 p.1).pmf p.2.1 * (D23 p.2.1).pmf p.2.2) (fun _ => rfl)).trans ?_
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, (D23 _).sum_one, mul_one]
      simp_rw [← Finset.mul_sum, (D12 _).sum_one, mul_one]
      rw [← Finset.mul_sum, (sourceChannel P 0 x).sum_one, mul_one]
    simp_rw [hinner]; exact P.fst.sum_one

lemma fullyDegradedCoupling_fst {X : Type} {Y : Fin 3 → Type} [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (D12 : Channel (Y 0) (Y 1)) (D23 : Channel (Y 1) (Y 2)) :
    (fullyDegradedCoupling P D12 D23).fst = P.fst := by
  let e3 : (∀ j : Fin 3, Y j) ≃ (Y 0 × Y 1 × Y 2) :=
    { toFun := fun y => (y 0, y 1, y 2)
      invFun := fun p j => match j with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
      left_inv := fun y => funext fun j => by fin_cases j <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  apply ProbDist.ext_pmf; funext x
  change ∑ y : (∀ j : Fin 3, Y j),
    P.fst.pmf x * (sourceChannel P 0 x).pmf (y 0) * (D12 (y 0)).pmf (y 1) * (D23 (y 1)).pmf (y 2) = P.fst.pmf x
  refine (Fintype.sum_equiv e3 _ (fun p =>
    P.fst.pmf x * (sourceChannel P 0 x).pmf p.1 * (D12 p.1).pmf p.2.1 * (D23 p.2.1).pmf p.2.2) (fun _ => rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, (D23 _).sum_one, mul_one]
  simp_rw [← Finset.mul_sum, (D12 _).sum_one, mul_one]
  rw [← Finset.mul_sum, (sourceChannel P 0 x).sum_one, mul_one]

lemma fullyDegradedCoupling_marg {X : Type} {Y : Fin 3 → Type} [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (D12 : Channel (Y 0) (Y 1)) (D23 : Channel (Y 1) (Y 2))
    (hdeg12 : sourceChannel P 1 = compChannel (sourceChannel P 0) D12)
    (hdeg23 : sourceChannel P 2 = compChannel (sourceChannel P 1) D23) (j : Fin 3) :
    (fullyDegradedCoupling P D12 D23).map (fun t => (t.1, t.2 j)) = P.map (fun t => (t.1, t.2 j)) := by
  classical
  let e3 : (∀ l : Fin 3, Y l) ≃ (Y 0 × Y 1 × Y 2) :=
    { toFun := fun y => (y 0, y 1, y 2)
      invFun := fun p l => match l with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
      left_inv := fun y => funext fun l => by fin_cases l <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  apply ProbDist.ext_pmf; funext ⟨x, yj⟩
  have hsc := (congrArg (fun d => d.pmf (x, yj)) (sourceChannel_joint P j)).symm
  dsimp only [jointOfChannel] at hsc; rw [← hsc]
  dsimp only [ProbDist.map, fullyDegradedCoupling]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · fin_cases j
    · refine (Fintype.sum_equiv e3
        (fun y => @ite ℝ ((x, y 0) = (x, yj)) (Classical.propDecidable _)
          (P.fst.pmf x * (sourceChannel P 0 x).pmf (y 0) *
            (D12 (y 0)).pmf (y 1) * (D23 (y 1)).pmf (y 2)) 0)
        (fun p =>
        if (x, p.1) = (x, yj) then P.fst.pmf x * (sourceChannel P 0 x).pmf p.1 * (D12 p.1).pmf p.2.1 * (D23 p.2.1).pmf p.2.2 else 0) (fun y => by dsimp only [e3, Equiv.coe_fn_mk]; split_ifs <;> rfl)).trans ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (ι := Y 0) yj]
      · simp only [↓reduceIte, Fintype.sum_prod_type, ← Finset.mul_sum, (D23 _).sum_one, mul_one, (D12 yj).sum_one]
        rfl
      · intro y0' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine (Fintype.sum_equiv e3
        (fun y => @ite ℝ ((x, y 1) = (x, yj)) (Classical.propDecidable _)
          (P.fst.pmf x * (sourceChannel P 0 x).pmf (y 0) *
            (D12 (y 0)).pmf (y 1) * (D23 (y 1)).pmf (y 2)) 0)
        (fun p =>
        if (x, p.2.1) = (x, yj) then P.fst.pmf x * (sourceChannel P 0 x).pmf p.1 * (D12 p.1).pmf p.2.1 * (D23 p.2.1).pmf p.2.2 else 0) (fun y => by dsimp only [e3, Equiv.coe_fn_mk]; split_ifs <;> rfl)).trans ?_
      rw [Fintype.sum_prod_type]
      have h1 : ∀ y0 : Y 0, ∑ p : Y 1 × Y 2,
          (if (x, p.1) = (x, yj) then P.fst.pmf x * (sourceChannel P 0 x).pmf y0 * (D12 y0).pmf p.1 * (D23 p.1).pmf p.2 else 0) =
          P.fst.pmf x * ((sourceChannel P 0 x).pmf y0 * (D12 y0).pmf yj) := fun y0 => by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (ι := Y 1) yj]
        · simp only [↓reduceIte, ← Finset.mul_sum, (D23 yj).sum_one, mul_one]; ring
        · intro y1' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1, ← Finset.mul_sum]
      change _ = P.fst.pmf x * (sourceChannel P 1 x).pmf yj
      rw [hdeg12]
      rfl
    · refine (Fintype.sum_equiv e3
        (fun y => @ite ℝ ((x, y 2) = (x, yj)) (Classical.propDecidable _)
          (P.fst.pmf x * (sourceChannel P 0 x).pmf (y 0) *
            (D12 (y 0)).pmf (y 1) * (D23 (y 1)).pmf (y 2)) 0)
        (fun p =>
        if (x, p.2.2) = (x, yj) then P.fst.pmf x * (sourceChannel P 0 x).pmf p.1 * (D12 p.1).pmf p.2.1 * (D23 p.2.1).pmf p.2.2 else 0) (fun y => by dsimp only [e3, Equiv.coe_fn_mk]; split_ifs <;> rfl)).trans ?_
      rw [Fintype.sum_prod_type]
      have h1 : ∀ y0 : Y 0, ∑ p : Y 1 × Y 2,
          (if (x, p.2) = (x, yj) then P.fst.pmf x * (sourceChannel P 0 x).pmf y0 * (D12 y0).pmf p.1 * (D23 p.1).pmf p.2 else 0) =
          ∑ y1 : Y 1, P.fst.pmf x * ((sourceChannel P 0 x).pmf y0 * (D12 y0).pmf y1) * (D23 y1).pmf yj := fun y0 => by
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun y1 _ => ?_
        rw [Finset.sum_eq_single (ι := Y 2) yj]
        · simp only [↓reduceIte]; ring
        · intro y2' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]; rw [Finset.sum_comm]
      have h2 : ∀ y1 : Y 1, ∑ y0 : Y 0, P.fst.pmf x * ((sourceChannel P 0 x).pmf y0 * (D12 y0).pmf y1) * (D23 y1).pmf yj =
          P.fst.pmf x * ((sourceChannel P 1 x).pmf y1 * (D23 y1).pmf yj) := fun y1 => by
        rw [hdeg12]; dsimp only [compChannel, pushforward, jointOfChannel, ProbDist.snd]
        rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun y0 _ => by ring
      simp_rw [h2, ← Finset.mul_sum]
      change _ = P.fst.pmf x * (sourceChannel P 2 x).pmf yj
      rw [hdeg23]
      rfl
  · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

end InfoTheory.PaperProofs.FourSourceEntropyBinning
