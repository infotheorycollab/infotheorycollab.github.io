import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.FullyDegradedPositive

/-! # Single-stage attainment on two mixed orthants of the output plane -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-! ### 3. `w₀ = 0` Collapse to `RmBounded P 1 (|X| + 1)` on `(-, +, -)` and `(-, -, +)` -/

private theorem pushforward_pointMass_eq {X T : Type} [Fintype X] [DecidableEq X] [Fintype T]
    (W : Channel X T) (x : X) : pushforward (pointMass x) W = W x := by
  classical
  apply ProbDist.ext_pmf
  funext y
  dsimp only [pushforward, jointOfChannel, ProbDist.snd, pointMass]
  rw [Finset.sum_eq_single x]
  · simp
  · intro x' _ hne
    simp [hne, Ne.symm hne]
  · simp

private theorem pointMass_average {X : Type} [Fintype X] [DecidableEq X] (q : ProbDist X) (x : X) :
    q.pmf x = ∑ x' : X, q.pmf x' * (pointMass x').pmf x := by
  classical
  rw [Finset.sum_eq_single x]
  · simp [pointMass]
  · intro x' _ hne
    simp [pointMass, Ne.symm hne]
  · simp

/-- Helper: if `W_B ⪰_ln W_C` (`LessNoisy`), then for `f(p) = a * (H(p W_C) - H(p W_B))` with `a ≥ 0`,
    `concaveEnvelope f p = a * ∑ x, p(x) * (H(W_C x) - H(W_B x))` (attained at point masses!). -/
lemma concaveEnvelope_diff_lessNoisy {X B C : Type} [Fintype X] [DecidableEq X] [Fintype B] [Fintype C]
    (WB : Channel X B) (WC : Channel X C) (hln : LessNoisy WB WC)
    (a : ℝ) (ha : 0 ≤ a) (p : ProbDist X) :
    concaveEnvelope (fun q => a * (shannonEntropy (pushforward q WC) - shannonEntropy (pushforward q WB))) p =
    a * ∑ x : X, p.pmf x * (shannonEntropy (WC x) - shannonEntropy (WB x)) := by
  classical
  let f : ProbDist X → ℝ := fun q => a * (shannonEntropy (pushforward q WC) - shannonEntropy (pushforward q WB))
  have hle_pt (q : ProbDist X) : f q ≤ a * ∑ x : X, q.pmf x *
      (shannonEntropy (WC x) - shannonEntropy (WB x)) := by
    have h := pushforward_info_le_of_lessNoisy WB WC hln q pointMass q (pointMass_average q)
    simp_rw [pushforward_pointMass_eq] at h
    dsimp only [f]
    rw [show (∑ x : X, q.pmf x * (shannonEntropy (WC x) - shannonEntropy (WB x))) =
        (∑ x : X, q.pmf x * shannonEntropy (WC x)) -
          (∑ x : X, q.pmf x * shannonEntropy (WB x)) by simp_rw [mul_sub, Finset.sum_sub_distrib]]
    exact mul_le_mul_of_nonneg_left (by linarith only [h]) ha
  apply le_antisymm
  · unfold concaveEnvelope
    refine csSup_le ⟨f p, Unit, inferInstance, pointMass (), fun _ => p, fun x => by simp [pointMass], by simp [f, pointMass]⟩ ?_
    rintro _ ⟨U, _, μ, q, havg, rfl⟩
    calc ∑ u : U, μ.pmf u * f (q u)
        ≤ ∑ u : U, μ.pmf u * (a * ∑ x : X, (q u).pmf x * (shannonEntropy (WC x) - shannonEntropy (WB x))) :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hle_pt (q u)) (μ.nonneg u)
      _ = a * ∑ x : X, p.pmf x * (shannonEntropy (WC x) - shannonEntropy (WB x)) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [havg x, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
  · haveI : Nonempty C := probDist_nonempty (pushforward p WC)
    have hM : ∀ q : ProbDist X, f q ≤ a * log2 (Fintype.card C : ℝ) := fun q => by
      dsimp only [f]
      have h1 := InfoTheory.Bridge.shannonEntropy_le_log2_card (pushforward q WC)
      have h2 := shannonEntropy_nonneg (pushforward q WB)
      exact mul_le_mul_of_nonneg_left (by linarith) ha
    have hs := sum_le_concaveEnvelope f hM p pointMass p (pointMass_average p)
    have heq : ∑ x : X, p.pmf x * f (pointMass x) = a * ∑ x : X, p.pmf x * (shannonEntropy (WC x) - shannonEntropy (WB x)) := by
      dsimp only [f]
      simp_rw [pushforward_pointMass_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    linarith

private theorem sourceHYGivenX_eq_weighted_entropy {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (j : Fin 3) :
    sourceHYGivenX P j = ∑ x : X, P.fst.pmf x * shannonEntropy (sourceChannel P j x) := by
  let W := sourceChannel P j
  unfold sourceHYGivenX
  have hSwap : P.map (fun t => (t.2 j, t.1)) = (jointOfChannel P.fst W).map Prod.swap := by
    rw [← sourceChannel_joint P j, InfoTheory.Bridge.map_comp_eq] <;> rfl
  rw [hSwap]
  have hJ := shannonEntropy_eq_add_kernel (jointOfChannel P.fst W) W
    (fun x y => by rw [jointOfChannel_fst]; rfl)
  rw [jointOfChannel_fst] at hJ
  unfold condEntropy
  rw [InfoTheory.Bridge.shannonEntropy_map_injective _ (f := Prod.swap)
    (fun _ _ h => Prod.swap_injective h), snd_eq_map, InfoTheory.Bridge.map_comp_eq]
  change shannonEntropy (jointOfChannel P.fst W) - shannonEntropy
    ((jointOfChannel P.fst W).map Prod.fst) = _
  rw [← fst_eq_map, jointOfChannel_fst, hJ]
  ring

/-- Helper: 1-stage `RmBounded P 1 (|X| + 1)` point from `(μ, q)` with `c = ![0, c₁, c₁ + H(Y_{j₀}|U) - H(Y_{j₀}|X)]`
    where `c₁ = 0` or `c₁ = I(Y_{j₀}; U)`. Used for the `w₀ = 0` collapse of Class I' and relabeled Class I! -/
lemma singleStage_collapsed_RmBounded1 {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (μ : ProbDist (Fin (Fintype.card X + 1))) (q : Fin (Fintype.card X + 1) → ProbDist X)
    (havg : ∀ x : X, P.fst.pmf x = ∑ u, μ.pmf u * (q u).pmf x)
    (j₀ : Fin 3) (useI : Bool) :
    let HUY : Fin 3 → ℝ := fun j => ∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P j))
    let c1 : ℝ := if useI then sourceHY P j₀ - HUY j₀ else 0
    let c2 : ℝ := c1 + (HUY j₀ - sourceHYGivenX P j₀)
    ∃ v ∈ RmBounded P 1 (Fintype.card X + 1),
      (∀ j : Fin 3, v j.succ ≤ HUY j + c1) ∧
      (∀ j : Fin 3, v j.succ ≤ sourceHYGivenX P j + c2) ∧
      HUY j₀ + c1 ≤ v j₀.succ := by
  classical
  intro HUY c1 c2
  obtain ⟨Q, hHX, hHY⟩ :=
    exists_source_channel_of_convex_decomp P μ.pmf μ.nonneg μ.sum_one q (fun x => (havg x).symm)
  let HUX := ∑ u, μ.pmf u * shannonEntropy (q u)
  obtain ⟨C, hcardC, hHX_C, hHY_C⟩ := mixture_to_NestedChain1 P μ q havg
  have hMarg {A : Type} [Fintype A] (g : X × (∀ j : Fin 3, Y j) → A) :
      C.joint.map (fun t => g t.2) = P.map g := by
    have h := congrArg (ProbDist.map g) C.margXY
    rw [InfoTheory.Bridge.map_comp_eq] at h
    exact h
  have hHY0_C (j : Fin 3) :
      condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 0 t))) = sourceHY P j := by
    let e0 : C.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; rfl)
    have h := condEntropy_map_prodCongr
      (C.joint.map (fun t => (t.2.2 j, C.stageVal 0 t))) (Equiv.refl _) e0
    rw [InfoTheory.Bridge.map_comp_eq] at h
    change condEntropy (C.joint.map (fun t => (t.2.2 j, ()))) = _ at h
    rw [condEntropy_const_unit, hMarg (fun t => t.2 j)] at h
    exact h.symm
  have hHY2_C (j : Fin 3) :
      condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 2 t))) = sourceHYGivenX P j := by
    let eX : C.stageType 2 ≃ X := Equiv.cast (by unfold NestedChain.stageType; rfl)
    have h := condEntropy_map_prodCongr
      (C.joint.map (fun t => (t.2.2 j, C.stageVal 2 t))) (Equiv.refl _) eX
    rw [InfoTheory.Bridge.map_comp_eq] at h
    change condEntropy (C.joint.map (fun t => (t.2.2 j, t.2.1))) = _ at h
    rw [hMarg (fun t => (t.2 j, t.1))] at h
    exact h.symm
  have hStage1 (j : Fin 3) :
      condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 1 t))) = HUY j :=
    hHY_C j
  have hHY_ge_X : sourceHYGivenX P j₀ ≤ HUY j₀ := by
    let W := sourceChannel P j₀
    have hLower (r : ProbDist X) : ∑ x : X, r.pmf x * shannonEntropy (W x) ≤
        shannonEntropy (pushforward r W) := by
      have h := mixture_channel_entropy_gain_nonneg r pointMass r (pointMass_average r) W
      simp_rw [pushforward_pointMass_eq] at h
      exact sub_nonneg.mp h
    have hAverage : (∑ u, μ.pmf u * ∑ x : X, (q u).pmf x * shannonEntropy (W x)) =
        ∑ x : X, P.fst.pmf x * shannonEntropy (W x) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [havg x, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    change (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P j₀))) ≥ sourceHYGivenX P j₀
    rw [sourceHYGivenX_eq_weighted_entropy P j₀, ← hAverage]
    exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hLower (q u)) (μ.nonneg u)
  have hsub_Y : HUY j₀ ≤ sourceHYGivenX P j₀ + HUX := by
    dsimp only [HUY, HUX]
    rw [← hHY j₀, ← hHX]
    exact condEntropy_le_add_given_X_single P Q j₀
  have hI_nn : 0 ≤ sourceHY P j₀ - HUY j₀ := by
    apply sub_nonneg.mpr
    change HUY j₀ ≤ sourceHY P j₀
    rw [← hStage1 j₀]
    have hle := condEntropy_le_shannonEntropy (C.joint.map (fun t => (t.2.2 j₀, C.stageVal 1 t)))
    rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq] at hle
    change _ ≤ shannonEntropy (C.joint.map (fun t => t.2.2 j₀)) at hle
    rw [hMarg (fun t => t.2 j₀)] at hle
    exact hle
  have hstep0 : C.stageStepInfo 0 = shannonEntropy P.fst - HUX := by
    unfold NestedChain.stageStepInfo
    rw [condMutualInfo_eq_condEntropy_sub']
    simp_rw [InfoTheory.Bridge.map_comp_eq]
    let e0 : C.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; rfl)
    have h0 := condEntropy_map_prodCongr
      (C.joint.map (fun t => (t.2.1, C.stageVal 0 t))) (Equiv.refl _) e0
    rw [InfoTheory.Bridge.map_comp_eq] at h0
    change condEntropy (C.joint.map (fun t => (t.2.1, ()))) = _ at h0
    rw [condEntropy_const_unit, hMarg Prod.fst, ← fst_eq_map] at h0
    have h1 := condEntropy_map_prodCongr
      (C.joint.map (fun t => (t.2.1, (C.stageVal 1 t, C.stageVal 0 t))))
      (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) e0).trans (Equiv.prodPUnit _))
    rw [InfoTheory.Bridge.map_comp_eq] at h1
    change condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 1 t))) = _ at h1
    change condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 0 t))) -
      condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 1 t, C.stageVal 0 t)))) = _
    rw [← h0, ← h1, hHX_C]
  have hstep1 : C.stageStepInfo 1 = HUX := by
    unfold NestedChain.stageStepInfo; rw [condMutualInfo_eq_condEntropy_sub']; simp_rw [InfoTheory.Bridge.map_comp_eq]
    have h0 : condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t)))) = 0 := by
      let eX : C.stageType 2 ≃ X := Equiv.cast (by unfold NestedChain.stageType; rfl)
      let M := C.joint.map (fun t => (C.stageVal 2 t, C.stageVal 1 t))
      have hmap : M.map (fun t => (eX t.1, t)) =
          C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t))) := by
        dsimp only [M]
        rw [InfoTheory.Bridge.map_comp_eq]
        rfl
      rw [← hmap]
      exact condEntropy_eq_zero_of_det M (fun t => eX t.1)
    change condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 1 t))) -
      condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t)))) = _
    rw [hHX_C, h0, sub_zero]
  let c : Fin 3 → ℝ := ![0, c1, c2]
  have hfeas : C.FeasibleCosts c := by
    refine ⟨rfl, fun s => ?_⟩
    fin_cases s
    · change 0 ≤ c 1 - c 0 ∧ c 1 - c 0 ≤ C.stageStepInfo 0
      rw [hstep0]; simp only [c, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, sub_zero]
      dsimp only [c1]; cases useI
      · simp only [Bool.false_eq_true, ↓reduceIte]; refine ⟨le_rfl, ?_⟩
        rw [← hstep0]; exact InfoTheory.Bridge.condMutualInfo_nonneg _
      · simp only [↓reduceIte]; refine ⟨hI_nn, ?_⟩
        have hp := pushforward_info_le_input μ q P.fst havg (sourceChannel P j₀)
        have hpf : pushforward P.fst (sourceChannel P j₀) = P.map (fun t => t.2 j₀) := by
          have h := congrArg ProbDist.snd (sourceChannel_joint P j₀); rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq] at h; exact h.symm
        rw [hpf] at hp; exact hp
    · change 0 ≤ c 2 - c 1 ∧ c 2 - c 1 ≤ C.stageStepInfo 1
      rw [hstep1]; simp only [c, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
      dsimp only [c2]; exact ⟨by linarith, by linarith⟩
  have hcard (s : Fin 1) : Fintype.card (C.U s) ≤ Fintype.card X + 1 := by
    fin_cases s
    change Fintype.card (C.U 0) ≤ _
    simp only [hcardC, Fintype.card_fin, le_refl]
  refine ⟨C.tuple c, ⟨C, c, hcard, hfeas, rfl⟩, ?_, ?_, ?_⟩
  · intro j
    change Finset.univ.inf' Finset.univ_nonempty
      (fun s : Fin 3 => condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal s t))) + c s) ≤ _
    refine (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 3))).trans ?_
    change _ + c1 ≤ HUY j + c1
    change _ + c1 ≤ (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P j))) + c1
    rw [hHY_C j]
  · intro j
    change Finset.univ.inf' Finset.univ_nonempty
      (fun s : Fin 3 => condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal s t))) + c s) ≤ _
    refine (Finset.inf'_le _ (Finset.mem_univ (2 : Fin 3))).trans ?_
    change _ + c2 ≤ sourceHYGivenX P j + c2
    rw [hHY2_C j]
  · change HUY j₀ + c1 ≤ Finset.univ.inf' Finset.univ_nonempty fun s : Fin 3 =>
      condEntropy (C.joint.map (fun t => (t.2.2 j₀, C.stageVal s t))) + c s
    rw [Finset.le_inf'_iff]; intro s _; fin_cases s
    · change HUY j₀ + c1 ≤ condEntropy (C.joint.map (fun t => (t.2.2 j₀, C.stageVal 0 t))) + 0
      rw [hHY0_C j₀, add_zero]
      dsimp only [c1]; cases useI <;> simp <;> linarith
    · change HUY j₀ + c1 ≤ condEntropy (C.joint.map (fun t => (t.2.2 j₀, C.stageVal 1 t))) + c1
      rw [hHY_C j₀]
    · change HUY j₀ + c1 ≤ condEntropy (C.joint.map (fun t => (t.2.2 j₀, C.stageVal 2 t))) + c2
      rw [hHY2_C j₀]
      dsimp only [c2]; linarith only

private theorem singleEnvelope_attains {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (w : Fin 4 → ℝ)
    (hSupport : kSourceSupport P w =
      concaveEnvelope (linearEntropyObj P w) P.fst) :
    ∃ v ∈ RmBounded P 1 (Fintype.card X + 1), dot w v = kSourceSupport P w := by
  obtain ⟨μ, q, havg, hVal⟩ := concaveEnvelope_linear_attained P w P.fst
  obtain ⟨Q, hX, hY⟩ :=
    exists_source_channel_of_convex_decomp P μ.pmf μ.nonneg μ.sum_one q (fun x => (havg x).symm)
  refine ⟨singleAuxPoint P Q, singleAuxPoint_mem_RmBounded1 P Q (by simp), ?_⟩
  rw [dot_singleAuxPoint_average P w μ q Q hX hY, hVal, hSupport]

/-- The concave envelope of the less-noisy entropy difference is affine and can
be evaluated at the fixed input law before taking the outer envelope. -/
private theorem nestedEnv_lessNoisy_affine {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (j l : Fin 3)
    (hln : LessNoisy (sourceChannel P j) (sourceChannel P l))
    (a : ℝ) (ha : 0 ≤ a) (wOuter wInner : Fin 4 → ℝ)
    (hInner : linearEntropyObj P wInner = fun q =>
      a * (shannonEntropy (pushforward q (sourceChannel P l)) -
        shannonEntropy (pushforward q (sourceChannel P j)))) :
    nestedEnv (linearEntropyObj P wOuter) (linearEntropyObj P wInner) P.fst =
      a * (sourceHYGivenX P l - sourceHYGivenX P j) + concaveEnvelope (linearEntropyObj P wOuter) P.fst := by
  classical
  unfold nestedEnv; rw [hInner]
  simp_rw [concaveEnvelope_diff_lessNoisy (sourceChannel P j) (sourceChannel P l) hln a ha]
  -- Since the second term is affine in q, it pulls out of concaveEnvelope as a constant!
  have hpull : ∀ (U : Type) [Fintype U] (μ : ProbDist U) (q : U → ProbDist X),
      (∀ x : X, P.fst.pmf x = ∑ u : U, μ.pmf u * (q u).pmf x) →
      ∑ u : U, μ.pmf u * (linearEntropyObj P wOuter (q u) + a * ∑ x : X, (q u).pmf x * (shannonEntropy (sourceChannel P l x) - shannonEntropy (sourceChannel P j x))) =
      a * (sourceHYGivenX P l - sourceHYGivenX P j) + ∑ u : U, μ.pmf u * linearEntropyObj P wOuter (q u) := by
    intro U _ μ q havg
    simp only [mul_add, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    calc
      _ = a * ∑ u : U, μ.pmf u * ∑ x : X, (q u).pmf x *
          (shannonEntropy (sourceChannel P l x) - shannonEntropy (sourceChannel P j x)) := by
        conv_rhs => rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = a * ∑ x : X, P.fst.pmf x *
          (shannonEntropy (sourceChannel P l x) - shannonEntropy (sourceChannel P j x)) := by
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [havg x, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = a * (sourceHYGivenX P l - sourceHYGivenX P j) := by
        rw [sourceHYGivenX_eq_weighted_entropy P l, sourceHYGivenX_eq_weighted_entropy P j]
        simp only [mul_sub, Finset.sum_sub_distrib]
  unfold concaveEnvelope
  have hset : { v : ℝ | ∃ (U : Type) (_ : Fintype U) (μ : ProbDist U) (q : U → ProbDist X),
      (∀ x : X, P.fst.pmf x = ∑ u : U, μ.pmf u * (q u).pmf x) ∧
      v = ∑ u : U, μ.pmf u * (linearEntropyObj P wOuter (q u) + a * ∑ x : X, (q u).pmf x * (shannonEntropy (sourceChannel P l x) - shannonEntropy (sourceChannel P j x))) } =
      (fun y => a * (sourceHYGivenX P l - sourceHYGivenX P j) + y) ''
      { v : ℝ | ∃ (U : Type) (_ : Fintype U) (μ : ProbDist U) (q : U → ProbDist X),
        (∀ x : X, P.fst.pmf x = ∑ u : U, μ.pmf u * (q u).pmf x) ∧
        v = ∑ u : U, μ.pmf u * linearEntropyObj P wOuter (q u) } := by
    ext v; simp only [Set.mem_setOf_eq, Set.mem_image]; constructor
    · rintro ⟨U, hFU, μ, q, havg, rfl⟩
      exact ⟨∑ u, μ.pmf u * linearEntropyObj P wOuter (q u), ⟨U, hFU, μ, q, havg, rfl⟩, (hpull U μ q havg).symm⟩
    · rintro ⟨y, ⟨U, hFU, μ, q, havg, rfl⟩, rfl⟩
      exact ⟨U, hFU, μ, q, havg, (hpull U μ q havg).symm⟩
  rw [hset]
  obtain ⟨M, hM⟩ := linearEntropyObj_bddAbove P wOuter
  have hne : { v : ℝ | ∃ (U : Type) (_ : Fintype U) (μ : ProbDist U) (q : U → ProbDist X),
      (∀ x : X, P.fst.pmf x = ∑ u : U, μ.pmf u * (q u).pmf x) ∧
      v = ∑ u : U, μ.pmf u * linearEntropyObj P wOuter (q u) }.Nonempty :=
    ⟨linearEntropyObj P wOuter P.fst, Unit, inferInstance, pointMass (), fun _ => P.fst, fun x => by simp [pointMass], by simp [pointMass]⟩
  have hbdd : BddAbove { v : ℝ | ∃ (U : Type) (_ : Fintype U) (μ : ProbDist U) (q : U → ProbDist X),
      (∀ x : X, P.fst.pmf x = ∑ u : U, μ.pmf u * (q u).pmf x) ∧
      v = ∑ u : U, μ.pmf u * linearEntropyObj P wOuter (q u) } := by
    refine ⟨M, ?_⟩; rintro _ ⟨U, _, μ, q, _, rfl⟩
    calc ∑ u, μ.pmf u * linearEntropyObj P wOuter (q u) ≤ ∑ u, μ.pmf u * M := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hM _) (μ.nonneg u)
      _ = M := by rw [← Finset.sum_mul, μ.sum_one, one_mul]
  exact (Monotone.map_csSup_of_continuousAt (f := fun y => a * (sourceHYGivenX P l - sourceHYGivenX P j) + y)
    (continuous_const.add continuous_id).continuousAt (fun _ _ h => add_le_add le_rfl h) hne hbdd).symm

set_option maxHeartbeats 1700000 in
/-- Helper: `w₀ = 0` collapse to `RmBounded P 1 (|X| + 1)` for `(-, +, -)` under `W₁ ⪰_ln W₂ ⪰_ln W₃`. -/
lemma fully_degraded_w0_zero_mpm {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (hln12 : LessNoisy (sourceChannel P 0) (sourceChannel P 1))
    (hln23 : LessNoisy (sourceChannel P 1) (sourceChannel P 2))
    (a₁ b₂ a₃ : ℝ) (ha1 : 0 ≤ a₁) (hb2 : 0 ≤ b₂) (ha3 : 0 ≤ a₃) :
    ∃ v ∈ RmBounded P 1 (Fintype.card X + 1),
      dot ![0, -a₁, b₂, -a₃] v = kSourceSupport P ![0, -a₁, b₂, -a₃] := by
  classical
  let w' : Fin 4 → ℝ := ![0, -a₁, b₂, -a₃]
  have hEnvelope : kSourceSupport P w' =
      classIPrimeEnvelopeNonneg P 0 b₂ a₁ a₃ :=
    (partially_degraded_classI_prime_envelope_nonneg P hln23 0 b₂ a₁ a₃ le_rfl hb2 ha1 ha3).1
  by_cases ha : a₁ ≤ 0
  · exact singleEnvelope_attains P w' (by
      simpa only [classIPrimeEnvelopeNonneg, if_pos ha, w'] using hEnvelope)
  by_cases hsub : b₂ < a₁
  · exact singleEnvelope_attains P w' (by
      simpa only [classIPrimeEnvelopeNonneg, if_neg ha, zero_add, if_pos hsub, w'] using hEnvelope)
  let aU : Fin 4 → ℝ := ![0, 0, b₂ - a₁, -a₃]
  let aV : Fin 4 → ℝ := ![0, -a₁, a₁, 0]
  -- Step 1: Converse kSourceSupport P w' ≤ nestedEnv aU aV P.fst = a₁ * (H(Y_2|X) - H(Y_1|X)) + concaveEnvelope aU P.fst!
  have hconv_val : nestedEnv (linearEntropyObj P aU) (linearEntropyObj P aV) P.fst =
      a₁ * (sourceHYGivenX P 1 - sourceHYGivenX P 0) + concaveEnvelope (linearEntropyObj P aU) P.fst := by
    apply nestedEnv_lessNoisy_affine P 0 1 hln12 a₁ ha1
    funext q
    unfold linearEntropyObj
    rw [Fin.sum_univ_three]
    change (0 : ℝ) * _ + ((-a₁) * _ + a₁ * _ + 0 * _) = _
    ring
  have hsup_le : kSourceSupport P w' ≤ nestedEnv (linearEntropyObj P aU) (linearEntropyObj P aV) P.fst := by
    have hVal : kSourceSupport P w' =
        nestedEnv (linearEntropyObj P aU) (linearEntropyObj P aV) P.fst := by
      simpa only [classIPrimeEnvelopeNonneg, if_neg ha, zero_add, if_neg hsub,
        sub_zero, aU, aV] using hEnvelope
    exact hVal.le
  -- Step 3: Attained in RmBounded P 1 (|X| + 1) by singleStage_collapsed_RmBounded1 at j₀ = 1, useI = false!
  obtain ⟨μ, q, havg, hval⟩ := concaveEnvelope_linear_attained P aU P.fst
  obtain ⟨v, hv1, hv_U, hv_X, hv_ge⟩ := singleStage_collapsed_RmBounded1 P μ q havg 1 false
  have hv_R : v ∈ kSourceRegion P := by rcases hv1 with ⟨C, c, _, hfeas, rfl⟩; exact Rm_subset_kSourceRegion P 1 ⟨C, c, hfeas, rfl⟩
  refine ⟨v, hv1, le_antisymm (dot_le_kSourceSupport P w' hv_R) ?_⟩
  refine hsup_le.trans ?_; rw [hconv_val, ← hval]
  have hdot_ge : dot w' v ≥ a₁ * (sourceHYGivenX P 1 - sourceHYGivenX P 0) +
      ((b₂ - a₁) * (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 1))) -
       a₃ * (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 2)))) := by
    rw [dot, Fin.sum_univ_four]
    change _ ≤ 0 * v 0 + (-a₁) * v 1 + b₂ * v 2 + (-a₃) * v 3
    have h1 := mul_le_mul_of_nonneg_left (hv_X 0) ha1
    have h2 := mul_le_mul_of_nonneg_left hv_ge hb2
    have h3 := mul_le_mul_of_nonneg_left (hv_U 2) ha3
    change a₁ * v 1 ≤ _ at h1
    change _ ≤ b₂ * v 2 at h2
    change a₃ * v 3 ≤ _ at h3
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero] at h1 h2 h3
    linarith only [h1, h2, h3]
  refine le_trans (le_of_eq ?_) hdot_ge
  rw [linearEntropyObj_average, Fin.sum_univ_three]
  change _ + (0 * _ + (0 * _ + (b₂ - a₁) * _ + (-a₃) * _)) = _
  ring

set_option maxHeartbeats 1700000 in
/-- Helper: `w₀ = 0` collapse to `RmBounded P 1 (|X| + 1)` for `(-, -, +)` under `X - Y₁ - Y₂ - Y₃`. -/
lemma fully_degraded_w0_zero_mmp {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (D12 : Channel (Y 0) (Y 1)) (D23 : Channel (Y 1) (Y 2))
    (hdeg12 : sourceChannel P 1 = compChannel (sourceChannel P 0) D12)
    (hdeg23 : sourceChannel P 2 = compChannel (sourceChannel P 1) D23)
    (a₁ a₂ b₃ : ℝ) (ha1 : 0 ≤ a₁) (ha2 : 0 ≤ a₂) (hb3 : 0 ≤ b₃) :
    ∃ v ∈ RmBounded P 1 (Fintype.card X + 1),
      dot ![0, -a₁, -a₂, b₃] v = kSourceSupport P ![0, -a₁, -a₂, b₃] := by
  classical
  have hln12 : LessNoisy (sourceChannel P 0) (sourceChannel P 1) := degraded_eq_implies_lessNoisy _ _ D12 hdeg12
  have hln23 : LessNoisy (sourceChannel P 1) (sourceChannel P 2) := degraded_eq_implies_lessNoisy _ _ D23 hdeg23
  have hln13 : LessNoisy (sourceChannel P 0) (sourceChannel P 2) := fun PX U _ Q => (hln23 PX U Q).trans (hln12 PX U Q)
  let w' : Fin 4 → ℝ := ![0, -a₁, -a₂, b₃]
  -- If b₃ ≤ a₁: relabel (0,1,2) ↦ (2,0,1) and apply partially_degraded_classI_R1!
  by_cases hsub : b₃ ≤ a₁
  · let σ : Fin 3 ≃ Fin 3 :=
      { toFun := ![2, 0, 1], invFun := ![1, 2, 0],
        left_inv := fun j => by fin_cases j <;> rfl, right_inv := fun j => by fin_cases j <;> rfl }
    let P' := relabelOutputs P σ
    have hln' : LessNoisy (sourceChannel P' 1) (sourceChannel P' 2) := by
      rw [relabelOutputs_sourceChannel, relabelOutputs_sourceChannel]; exact hln12
    have hwr : relabelVec σ w' = ![0, b₃, -a₁, -a₂] := by
      funext i
      fin_cases i <;> rfl
    obtain ⟨⟨v', hv', hatt'⟩, _⟩ := partially_degraded_classI_R1 P' hln' (relabelVec σ w')
      (by rw [hwr] <;> exact le_rfl) (by rw [hwr]; exact hb3)
      (by rw [hwr]; change b₃ ≤ -(-a₁); linarith) (by rw [hwr]; change -a₂ ≤ 0; linarith)
    refine ⟨relabelVec σ.symm v', relabelOutputs_RmBounded P σ hv', ?_⟩
    rw [← dot_relabelVec σ w' v', hatt', relabelOutputs_kSourceSupport]
  · -- b₃ > a₁: nestedEnv with β₂ = min (b₃ - a₁) a₂, extra = max (b₃ - a₁ - a₂) 0,
    -- aW = ![0, 0, -a₂, β₂], aV = ![0, -a₁, 0, a₁] (convex by W_0 ⪰_ln W_2!)
    push Not at hsub
    let β₂ : ℝ := min (b₃ - a₁) a₂
    let extra : ℝ := max (b₃ - a₁ - a₂) 0
    have hβ₂_nn : 0 ≤ β₂ := le_min (by linarith) ha2
    have hextra_nn : 0 ≤ extra := le_max_right _ _
    have hsum_β : β₂ + extra = b₃ - a₁ := by
      dsimp only [β₂, extra]; rcases le_total (b₃ - a₁) a₂ with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left (by linarith)]; ring
    let aW : Fin 4 → ℝ := ![0, 0, -a₂, β₂]
    let aV : Fin 4 → ℝ := ![0, -a₁, 0, a₁]
    -- Collapse nestedEnv aW aV P.fst = a₁ * (H(Y_3|X) - H(Y_1|X)) + concaveEnvelope aW P.fst!
    have hconv_val : nestedEnv (linearEntropyObj P aW) (linearEntropyObj P aV) P.fst =
        a₁ * (sourceHYGivenX P 2 - sourceHYGivenX P 0) + concaveEnvelope (linearEntropyObj P aW) P.fst := by
      apply nestedEnv_lessNoisy_affine P 0 2 hln13 a₁ ha1
      funext q
      unfold linearEntropyObj
      rw [Fin.sum_univ_three]
      change (0 : ℝ) * _ + ((-a₁) * _ + 0 * _ + a₁ * _) = _
      ring
    let σ : Fin 3 ≃ Fin 3 :=
      { toFun := ![2, 0, 1], invFun := ![1, 2, 0]
        left_inv := fun j => by fin_cases j <;> rfl
        right_inv := fun j => by fin_cases j <;> rfl }
    let P' := relabelOutputs P σ
    have hFst : P'.fst = P.fst := relabelOutputs_fst P σ
    have hdeg' : sourceChannel P' 2 = compChannel (sourceChannel P' 1) D12 := by
      rw [relabelOutputs_sourceChannel, relabelOutputs_sourceChannel]
      exact hdeg12
    have hwRel : relabelVec σ w' = ![0, b₃, -a₁, -a₂] := by
      funext i
      fin_cases i <;> rfl
    have hEq : kSourceSupport P w' = classIEnvelopeNonneg P' 0 b₃ a₁ a₂ := by
      have h := (partially_degraded_classI_envelope P' D12 hdeg' (relabelVec σ w')
        (by rw [hwRel]; exact hb3) (by rw [hwRel]; change -a₁ ≤ 0; linarith)
        (by rw [hwRel]; change -a₂ ≤ 0; linarith)).1
      rw [relabelOutputs_kSourceSupport, hwRel] at h
      simpa [classIEnvelope] using h
    have hW : linearEntropyObj P' ![0, β₂, 0, -a₂] = linearEntropyObj P aW := by
      have hw : relabelVec σ aW = ![0, β₂, 0, -a₂] := by
        funext i
        fin_cases i <;> rfl
      rw [← hw]
      exact funext (linearEntropyObj_relabel P σ aW)
    have hV : linearEntropyObj P' ![0, a₁, -a₁, 0] = linearEntropyObj P aV := by
      have hw : relabelVec σ aV = ![0, a₁, -a₁, 0] := by
        funext i
        fin_cases i <;> rfl
      rw [← hw]
      exact funext (linearEntropyObj_relabel P σ aV)
    have hY : sourceHY P' 0 = sourceHY P 2 := by
      unfold P' relabelOutputs sourceHY
      rw [InfoTheory.Bridge.map_comp_eq] <;> rfl
    have hsup_le : kSourceSupport P w' ≤ extra * sourceHY P 2 +
        nestedEnv (linearEntropyObj P aW) (linearEntropyObj P aV) P.fst := by
      rw [hEq]
      by_cases ha₁ : a₁ = 0
      · have hAffine : nestedEnv (linearEntropyObj P aW) (linearEntropyObj P aV) P.fst =
            concaveEnvelope (linearEntropyObj P aW) P.fst := by simp [hconv_val, ha₁]
        rw [hAffine]
        by_cases ha₂ : a₂ = 0
        · have hβ : β₂ = 0 := by simp [β₂, ha₁, ha₂, hb3]
          have hex : extra = b₃ := by simp [extra, ha₁, ha₂, hb3]
          have hConc : concaveEnvelope (linearEntropyObj P aW) P.fst = 0 := by
            obtain ⟨μ, q, _, hVal⟩ := concaveEnvelope_linear_attained P aW P.fst
            have hz (p : ProbDist X) : linearEntropyObj P aW p = 0 := by
              rw [linearEntropyObj, Fin.sum_univ_three]
              change 0 * _ + (0 * _ + (-a₂) * _ + β₂ * _) = _
              simp [ha₂, hβ]
            rw [← hVal]
            simp only [hz, mul_zero, Finset.sum_const_zero]
          rw [hex, hConc]
          simp only [classIEnvelopeNonneg, ha₁, ha₂, zero_add, le_refl, if_true,
            zero_mul, Fin.sum_univ_three]
          change b₃ * sourceHY P' 0 + (-0 : ℝ) * _ + (-0 : ℝ) * _ ≤ _
          simp [hY]
        · have ha₂' : ¬ a₂ ≤ 0 := by linarith [lt_of_le_of_ne ha2 (Ne.symm ha₂)]
          simp only [classIEnvelopeNonneg, ha₁, zero_add, ha₂', if_false, le_refl, if_true]
          by_cases hsmall : b₃ < a₂
          · have hβ : β₂ = b₃ := by simp [β₂, ha₁, min_eq_left hsmall.le]
            have hex : extra = 0 := by simp [extra, ha₁, max_eq_right (by linarith : b₃ - a₂ ≤ 0)]
            have hw : (![0, b₃, -0, -a₂] : Fin 4 → ℝ) = ![0, β₂, 0, -a₂] := by simp [hβ]
            rw [if_pos hsmall, hw, hW, hFst, hex, zero_mul, zero_add]
          · have hLe : a₂ ≤ b₃ := le_of_not_gt hsmall
            have hβ : β₂ = a₂ := by simp [β₂, ha₁, min_eq_right hLe]
            have hex : extra = b₃ - a₂ := by simp [extra, ha₁, max_eq_left (sub_nonneg.mpr hLe)]
            have hw : (![0, a₂ - 0, -0, -a₂] : Fin 4 → ℝ) =
                ![0, β₂, 0, -a₂] := by simp [hβ]
            rw [if_neg hsmall, hw, hW, hFst, hY, hex]
            ring_nf <;> exact le_rfl
      · have ha₁' : 0 < a₁ := lt_of_le_of_ne ha1 (Ne.symm ha₁)
        have haSum : ¬ a₁ + a₂ ≤ 0 := by linarith
        have hExtra : max (b₃ - a₁ - a₂) 0 = extra := rfl
        have hBeta : min (b₃ - a₁) a₂ = β₂ := rfl
        simp only [classIEnvelopeNonneg, if_neg haSum, if_neg (not_le.mpr ha₁'),
          zero_add, if_neg (not_le.mpr hsub), sub_zero, hExtra, hBeta, hY, hW, hV, hFst]
        exact le_rfl
    -- Achievability in RmBounded P 1 (|X| + 1) by singleStage_collapsed_RmBounded1 at j₀ = 2, useI = (extra ≠ 0)!
    obtain ⟨μ, q, havg, hval⟩ := concaveEnvelope_linear_attained P aW P.fst
    by_cases hex0 : extra = 0
    · obtain ⟨v, hv1, hv_U, hv_X, hv_ge⟩ := singleStage_collapsed_RmBounded1 P μ q havg 2 false
      have hv_R : v ∈ kSourceRegion P := by rcases hv1 with ⟨C, c, _, hfeas, rfl⟩; exact Rm_subset_kSourceRegion P 1 ⟨C, c, hfeas, rfl⟩
      refine ⟨v, hv1, le_antisymm (dot_le_kSourceSupport P w' hv_R) ?_⟩
      refine hsup_le.trans ?_; rw [hex0, zero_mul, zero_add, hconv_val, ← hval]
      have hdot_ge : dot w' v ≥ a₁ * (sourceHYGivenX P 2 - sourceHYGivenX P 0) +
          (-a₂ * (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 1))) +
           β₂ * (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 2)))) := by
        rw [dot, Fin.sum_univ_four]
        change _ ≤ 0 * v 0 + (-a₁) * v 1 + (-a₂) * v 2 + b₃ * v 3
        have h1 := mul_le_mul_of_nonneg_left (hv_X 0) ha1
        have h2 := mul_le_mul_of_nonneg_left (hv_U 1) ha2
        have h3 := mul_le_mul_of_nonneg_left hv_ge hb3
        change a₁ * v 1 ≤ _ at h1
        change a₂ * v 2 ≤ _ at h2
        change _ ≤ b₃ * v 3 at h3
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero] at h1 h2 h3
        have hβ_eq : β₂ = b₃ - a₁ := by linarith only [hsum_β, hex0]
        rw [hβ_eq]
        linarith only [h1, h2, h3]
      refine le_trans (le_of_eq ?_) hdot_ge
      rw [linearEntropyObj_average, Fin.sum_univ_three]
      change _ + (0 * _ + (0 * _ + (-a₂) * _ + β₂ * _)) = _
      ring
    · have hex_pos : 0 < extra := lt_of_le_of_ne hextra_nn (Ne.symm hex0)
      have hβ_eq : β₂ = a₂ := by
        dsimp only [extra] at hex_pos
        have hle : a₂ ≤ b₃ - a₁ := by by_contra hc; push Not at hc; rw [max_eq_right (by linarith)] at hex_pos; linarith
        exact min_eq_right hle
      obtain ⟨v, hv1, hv_U, hv_X, hv_ge⟩ := singleStage_collapsed_RmBounded1 P μ q havg 2 true
      have hv_R : v ∈ kSourceRegion P := by rcases hv1 with ⟨C, c, _, hfeas, rfl⟩; exact Rm_subset_kSourceRegion P 1 ⟨C, c, hfeas, rfl⟩
      refine ⟨v, hv1, le_antisymm (dot_le_kSourceSupport P w' hv_R) ?_⟩
      refine hsup_le.trans ?_; rw [hconv_val, ← hval]
      have hdot_ge : dot w' v ≥ extra * sourceHY P 2 + a₁ * (sourceHYGivenX P 2 - sourceHYGivenX P 0) +
          (-a₂ * (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 1))) +
           β₂ * (∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 2)))) := by
        rw [dot, Fin.sum_univ_four]
        change _ ≤ 0 * v 0 + (-a₁) * v 1 + (-a₂) * v 2 + b₃ * v 3
        have h1 := mul_le_mul_of_nonneg_left (hv_X 0) ha1
        have h2 := mul_le_mul_of_nonneg_left (hv_U 1) ha2
        have h3 := mul_le_mul_of_nonneg_left hv_ge hb3
        change a₁ * v 1 ≤ _ at h1
        change a₂ * v 2 ≤ _ at h2
        change _ ≤ b₃ * v 3 at h3
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero] at h1 h2 h3
        have hweighted := congrArg (fun x : ℝ => x * sourceHY P 2) hsum_β
        have hweighted' := congrArg (fun x : ℝ => x * (sourceHY P 2 -
          ∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 2)))) hβ_eq
        linarith only [h1, h2, h3, hweighted, hweighted']
      refine le_trans (le_of_eq ?_) hdot_ge
      rw [linearEntropyObj_average, Fin.sum_univ_three]
      change _ + (_ + (0 * _ + (0 * _ + (-a₂) * _ + β₂ * _))) = _
      ring

end InfoTheory.PaperProofs.FourSourceEntropyBinning
