import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.ProfileAchievability

/-!
# Theorem 2: Deterministic Superposition Coding for Strict Profiles

Formalizes both parts of Theorem 2:
- `theorem2_superposition_L2_zero`: `L_2 = 0` single-layer deterministic coding achieving `(d_1 · b, 0) ∈ Cdet(k)`.
- `theorem2_superposition_coding`: two-layer deterministic superposition coding achieving
  `(A(π̃) - B_1(π̃), B_2(π̃)) ∈ Cdet(k)` for every strict finite profile `π̃` satisfying eq. (15)
  (handling all three branches: interior `B_2 > 0 ∧ A > B_1`, `B_2 = 0`, and `B_2 > 0 ∧ A = B_1`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge Filter Topology

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

section Theorem2

variable {X Y1 Y2 Z : Type*} [Fintype X] [DecidableEq X]
  [Fintype Y1] [Fintype Y2] [Fintype Z]

/-- **Theorem 2 (`L_2 = 0` branch):**
    Any active-mass vector `b : ActiveX x0 → ℝ≥0` with `G(b) < 2` and `d_1 · b + k > d_Z · b`
    achieves `(d_1 · b, 0) ∈ Cdet(k)`. -/
theorem theorem2_superposition_L2_zero
    (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hstand : StandingAssumptions W1 W2 WZ x0)
    {δ k : ℝ} (hδ : 0 < δ) (hk : 0 ≤ k)
    (b : ActiveX x0 → ℝ) (hb_nn : ∀ x, 0 ≤ b x)
    (hG : GForm WZ x0 b < 2)
    (hres : (∑ x : ActiveX x0, b x * klNats (dmcRow WZ x.1) (dmcRow WZ x0)) <
            (∑ x : ActiveX x0, b x * klNats (dmcRow W1 x.1) (dmcRow W1 x0)) + k) :
    (∑ x : ActiveX x0, b x * klNats (dmcRow W1 x.1) (dmcRow W1 x0), 0) ∈ Cdet W1 W2 WZ x0 δ k := by
  set L1 := ∑ x : ActiveX x0, b x * klNats (dmcRow W1 x.1) (dmcRow W1 x0)
  have hL1_nn : 0 ≤ L1 := Finset.sum_nonneg fun x _ => mul_nonneg (hb_nn x) (klNats_nonneg _ _ (hstand.user1_absCont x.1))
  by_cases hL1_zero : L1 = 0
  · rw [hL1_zero]; exact zero_mem_Cdet W1 W2 WZ x0 hδ hk
  have hL1_pos : 0 < L1 := lt_of_le_of_ne hL1_nn (Ne.symm hL1_zero)
  -- Construct the deterministic active-symbol list `actList` of all `x : ActiveX x0` with `0 < b x`
  let actList : List (ActiveX x0) := (Finset.univ.toList).filter fun x => decide (0 < b x)
  let π : Profile X x0 := actList.map fun x =>
    { w := b x, w_nonneg := hb_nn x, t := 1, t_nonneg := zero_le_one, t_le_one := le_rfl, r := pointMass x }
  have hlen : π.length = actList.length := List.length_map _
  have hπ_strict : StrictProfile π := by
    intro e he
    rw [List.mem_map] at he
    obtain ⟨x, hx, rfl⟩ := he
    rw [List.mem_filter] at hx
    exact ⟨of_decide_eq_true hx.2, one_pos⟩
  have hnodup : actList.Nodup := (Finset.nodup_toList _).filter _
  have hbVec_eq : ∀ x : ActiveX x0, bVec π x = b x := by
    intro x
    unfold bVec π
    rw [List.map_map]
    dsimp only [Function.comp_def]
    have hsum : (actList.map fun y : ActiveX x0 => b y * (pointMass y).pmf x).sum =
        (actList.map fun y : ActiveX x0 => if y = x then b y else 0).sum := by
      congr 1; apply List.map_congr_left; intro y _
      simp only [pointMass]
      by_cases h : y = x
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hsum]
    have hnodup_sum : ∀ (l : List (ActiveX x0)), l.Nodup →
        (l.map fun y => if y = x then b y else 0).sum = if x ∈ l then b x else 0 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        rw [List.nodup_cons] at hl
        simp only [List.map_cons, List.sum_cons, List.mem_cons]
        by_cases hax : a = x
        · subst hax
          rw [if_pos rfl, if_pos (Or.inl rfl), ih hl.2, if_neg hl.1, add_zero]
        · rw [if_neg hax, zero_add, ih hl.2]
          by_cases hmem : x ∈ as
          · rw [if_pos hmem, if_pos (Or.inr hmem)]
          · rw [if_neg hmem, if_neg (by rintro (rfl | h); exact hax rfl; exact hmem h)]
    rw [hnodup_sum actList hnodup]
    by_cases hbx : 0 < b x
    · have hmem : x ∈ actList := List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ x), decide_eq_true hbx⟩
      rw [if_pos hmem]
    · have hnot : x ∉ actList := fun h => hbx (of_decide_eq_true (List.mem_filter.mp h).2)
      rw [if_neg hnot]
      exact (le_antisymm (not_lt.mp hbx) (hb_nn x)).symm
  have hB1_eq : BFunc W1 x0 π = L1 := by
    unfold BFunc π
    rw [List.map_map]
    dsimp only [Function.comp_def]
    have hterm : ∀ x : ActiveX x0,
        b x * divRatio W1 x0 1 zero_le_one le_rfl (pointMass x) =
        b x * klNats (dmcRow W1 x.1) (dmcRow W1 x0) := fun x => by
      have hto : activeMix x0 1 zero_le_one le_rfl (pointMass x) = pointMass x.1 := by
        apply probDist_ext; intro y
        dsimp only [activeMix, mixDist, pointMass, embedActive]
        by_cases hy : y = x0
        · subst hy; simp [Ne.symm x.2]
        · simp only [dif_neg hy, if_neg hy, sub_self, zero_mul, zero_add, one_mul]
          by_cases hxy : y = x.1
          · subst hxy; simp
          · have hne : (⟨y, hy⟩ : ActiveX x0) ≠ x := fun h => hxy (congrArg Subtype.val h)
            rw [if_neg hne, if_neg hxy]
      simp [divRatio, divFunc, hto, outDist_pointMass]
    have hmap : (actList.map fun x => b x * divRatio W1 x0 1 zero_le_one le_rfl (pointMass x)) =
        actList.map fun x => b x * klNats (dmcRow W1 x.1) (dmcRow W1 x0) :=
      List.map_congr_left fun x _ => hterm x
    rw [hmap, ← List.sum_toFinset _ hnodup]
    symm; dsimp only [L1]
    rw [← Finset.sum_subset (Finset.subset_univ actList.toFinset)]
    intro x _ hx
    have hnot : x ∉ actList := by simpa [List.mem_toFinset] using hx
    have hbx0 : b x = 0 := le_antisymm (not_lt.mp fun h => hnot (List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ x), decide_eq_true h⟩)) (hb_nn x)
    rw [hbx0, zero_mul]
  have hBZ_eq : BFunc WZ x0 π = ∑ x : ActiveX x0, b x * klNats (dmcRow WZ x.1) (dmcRow WZ x0) := by
    unfold BFunc π
    rw [List.map_map]
    dsimp only [Function.comp_def]
    have hterm : ∀ x : ActiveX x0,
        b x * divRatio WZ x0 1 zero_le_one le_rfl (pointMass x) =
        b x * klNats (dmcRow WZ x.1) (dmcRow WZ x0) := fun x => by
      have hto : activeMix x0 1 zero_le_one le_rfl (pointMass x) = pointMass x.1 := by
        apply probDist_ext; intro y
        dsimp only [activeMix, mixDist, pointMass, embedActive]
        by_cases hy : y = x0
        · subst hy; simp [Ne.symm x.2]
        · simp only [dif_neg hy, if_neg hy, sub_self, zero_mul, zero_add, one_mul]
          by_cases hxy : y = x.1
          · subst hxy; simp
          · have hne : (⟨y, hy⟩ : ActiveX x0) ≠ x := fun h => hxy (congrArg Subtype.val h)
            rw [if_neg hne, if_neg hxy]
      simp [divRatio, divFunc, hto, outDist_pointMass]
    have hmap : (actList.map fun x => b x * divRatio WZ x0 1 zero_le_one le_rfl (pointMass x)) =
        actList.map fun x => b x * klNats (dmcRow WZ x.1) (dmcRow WZ x0) :=
      List.map_congr_left fun x _ => hterm x
    rw [hmap, ← List.sum_toFinset _ hnodup]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ actList.toFinset)]
    intro x _ hx
    have hnot : x ∉ actList := by simpa [List.mem_toFinset] using hx
    have hbx0 : b x = 0 := le_antisymm (not_lt.mp fun h => hnot (List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ x), decide_eq_true h⟩)) (hb_nn x)
    rw [hbx0, zero_mul]
  -- Deterministic map `symMap : Option (Fin π.length) → X` realizing `profileK π`
  let symMap : Option (Fin π.length) → X := fun
    | none => x0
    | some u => (actList.get ⟨u.1, by omega⟩).1
  have hK_det : ∀ (o : Option (Fin π.length)) (x : X),
      (profileK π).trans o x = if x = symMap o then 1 else 0 := by
    intro o x
    cases o with
    | none => rfl
    | some u =>
      simp only [profileK, symMap, π, List.get_eq_getElem, List.getElem_map]
      set a := actList[u.1]'(by omega)
      dsimp only [ProfileEntry.inputDist, activeMix, mixDist, pointMass, embedActive]
      by_cases hx : x = x0
      · subst hx; rw [if_pos rfl, dif_pos rfl, if_neg a.2.symm]; ring
      · rw [if_neg hx, dif_neg hx]; simp only [sub_self, zero_mul, zero_add, one_mul]
        by_cases hxa : x = a.1
        · subst hxa; rw [if_pos (Subtype.ext rfl), if_pos rfl]
        · have hne : (⟨x, hx⟩ : ActiveX x0) ≠ a := fun h => hxa (congrArg Subtype.val h)
          rw [if_neg hne, if_neg hxa]
  have hVpow_eq_W1 : ∀ (n : ℕ) (u : Fin n → Option (Fin π.length)) (y : Fin n → Y1),
      ((dmcComp (profileK π) W1).power n).trans u y = (W1.power n).trans (fun i => symMap (u i)) y := by
    intro n u y; simp only [DMC.power]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [dmcComp, hK_det]
    rw [Finset.sum_eq_single (symMap (u i))]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hVpow_eq_WZ : ∀ (n : ℕ) (u : Fin n → Option (Fin π.length)) (y : Fin n → Z),
      ((dmcComp (profileK π) WZ).power n).trans u y = (WZ.power n).trans (fun i => symMap (u i)) y := by
    intro n u y; simp only [DMC.power]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [dmcComp, hK_det]
    rw [Finset.sum_eq_single (symMap (u i))]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Show `(L1, 0) ∈ Cdet` by approximating `(L1 - ε, 0)` for arbitrarily small `ε > 0`
  rw [Cdet, Metric.mem_closure_iff]
  intro r hr
  have hG' : GForm WZ x0 (bVec π) < 2 := by
    have : bVec π = b := funext hbVec_eq
    rwa [this]
  let ε : ℝ := min (r / 2) (min (L1 / 8) ((L1 + k - BFunc WZ x0 π) / 8))
  have hε0 : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by rw [hBZ_eq]; linarith))
  have hε1 : ε < BFunc W1 x0 π / 4 := by
    rw [hB1_eq]; have : ε ≤ L1 / 8 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hε2 : ε < (BFunc W1 x0 π + k - BFunc WZ x0 π) / 4 := by
    rw [hB1_eq]; have : ε ≤ (L1 + k - BFunc WZ x0 π) / 8 := (min_le_right _ _).trans (min_le_right _ _); linarith
  obtain ⟨N0, M, KS, hM, hKS, cb, τ, PU_seq, hk0_eq, hM_bds, hKS_le, herr_zero, hkl_le⟩ :=
    profile_single_layer_exists π hπ_strict W1 WZ hstand.user1_absCont hstand.warden_absCont
      hδ hk hG' (by rw [hB1_eq]; exact hL1_pos) (by rw [hB1_eq, hBZ_eq]; exact hres) hε0 hε1 hε2
  refine ⟨(L1 - ε, 0), ?_, ?_⟩
  · refine ⟨by linarith, le_rfl, ?_⟩
    let codes : ∀ n : ℕ, DetBCCode X Y1 Y2 (n + 1) := fun n =>
      if h : n ≥ N0 then
        { M1 := M n, M2 := 1, KS := KS n, hM1 := hM n, hM2 := one_pos, hKS := hKS n,
          keyDist := @ProbDist.uniform (Fin (KS n)) _ ⟨⟨0, hKS n⟩⟩,
          encFun := fun a i => symMap (cb n (a.1, a.2.2) i),
          dec1 := cloudDecoder (PU_seq n) (dmcComp (profileK π) W1) (hM n) (τ n) (cb n),
          dec2 := fun _ => ⟨0, one_pos⟩ }
      else
        { M1 := 1, M2 := 1, KS := 1, hM1 := one_pos, hM2 := one_pos, hKS := one_pos,
          keyDist := pointMass 0, encFun := fun _ _ => x0, dec1 := fun _ => 0, dec2 := fun _ => 0 }
    refine ⟨codes, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hk0 n; dsimp only [codes]; split_ifs with h
      · exact hk0_eq hk0 n
      · rfl
    · intro η hη
      filter_upwards [Filter.eventually_ge_atTop N0] with n hn
      have hent : entNats (codes n).keyDist ≤ Real.log (KS n : ℝ) := by
        have h1 : ∀ (c : DetBCCode X Y1 Y2 (n + 1)),
            c = { M1 := M n, M2 := 1, KS := KS n, hM1 := hM n, hM2 := one_pos, hKS := hKS n,
                  keyDist := @ProbDist.uniform (Fin (KS n)) _ ⟨⟨0, hKS n⟩⟩,
                  encFun := fun a i => symMap (cb n (a.1, a.2.2) i),
                  dec1 := cloudDecoder (PU_seq n) (dmcComp (profileK π) W1) (hM n) (τ n) (cb n),
                  dec2 := fun _ => ⟨0, one_pos⟩ } →
            entNats c.keyDist ≤ Real.log (KS n : ℝ) := by
          rintro c rfl
          rw [entNats_eq_sum]
          have hKSp : (0 : ℝ) < (KS n : ℝ) := Nat.cast_pos.mpr (hKS n)
          have hsum_eq : (∑ a : Fin (KS n),
              if (@ProbDist.uniform (Fin (KS n)) _ ⟨⟨0, hKS n⟩⟩).pmf a ≤ 0 then 0
              else - (@ProbDist.uniform (Fin (KS n)) _ ⟨⟨0, hKS n⟩⟩).pmf a *
                  Real.log ((@ProbDist.uniform (Fin (KS n)) _ ⟨⟨0, hKS n⟩⟩).pmf a)) =
              ∑ _a : Fin (KS n), (1 / (KS n : ℝ)) * Real.log (KS n : ℝ) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            have hp : 0 < (@ProbDist.uniform (Fin (KS n)) _ ⟨⟨0, hKS n⟩⟩).pmf a := by
              simp only [ProbDist.uniform, Fintype.card_fin]; exact one_div_pos.mpr hKSp
            rw [if_neg (not_le.mpr hp)]
            simp only [ProbDist.uniform, Fintype.card_fin, one_div, Real.log_inv]; ring
          rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hKSp.ne']; exact le_rfl
        exact h1 (codes n) (dif_pos hn)
      have hlog : Real.log (KS n : ℝ) ≤ k * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) := by
        calc Real.log (KS n : ℝ) ≤ Real.log (Real.exp (k * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ))) :=
              Real.log_le_log (Nat.cast_pos.mpr (hKS n)) (hKS_le n hn)
          _ = k * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) := Real.log_exp _
      nlinarith [Real.sqrt_nonneg (((n + 1 : ℕ) : ℝ) * δ)]
    · refine herr_zero.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N0] with n hn
      dsimp only [codes]; rw [dif_pos hn]
      have herr2_zero : (DetBCCode.toStoch
          { M1 := M n, M2 := 1, KS := KS n, hM1 := hM n, hM2 := one_pos, hKS := hKS n,
            keyDist := @ProbDist.uniform (Fin (KS n)) _ ⟨⟨0, hKS n⟩⟩,
            encFun := fun a i => symMap (cb n (a.1, a.2.2) i),
            dec1 := cloudDecoder (PU_seq n) (dmcComp (profileK π) W1) (hM n) (τ n) (cb n),
            dec2 := fun _ => ⟨0, one_pos⟩ }).err2 W2 = 0 := by
        unfold StochBCCode.err2 DetBCCode.toStoch
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun m2 _ => Finset.sum_eq_zero fun _ _ => ?_
        have ha2 : (⟨0, one_pos⟩ : Fin 1) = m2 := Subsingleton.elim _ _
        simp [ha2]
      rw [StochBCCode.errProb, herr2_zero, add_zero]
      unfold StochBCCode.err1 DetBCCode.toStoch StochBCCode.msgKeyDist ProbDist.prod ProbDist.uniform singleCBErr
      simp only [Fintype.card_fin, Nat.cast_one, div_one, mul_one]
      simp_rw [Fin.sum_univ_one]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hcoll : (∑ y : Fin (n + 1) → Y1,
          if cloudDecoder (PU_seq n) (dmcComp (profileK π) W1) (hM n) (τ n) (cb n) (y, s) ≠ m1 then
            (dmcComp (detEncKernel fun (a : Fin (M n) × Fin 1 × Fin (KS n)) i => symMap (cb n (a.1, a.2.2) i))
              (W1.power (n + 1))).trans (m1, 0, s) y
          else 0) =
          ∑ y : Fin (n + 1) → Y1,
            if cloudDecoder (PU_seq n) (dmcComp (profileK π) W1) (hM n) (τ n) (cb n) (y, s) ≠ m1 then
              ((dmcComp (profileK π) W1).power (n + 1)).trans (cb n (m1, s)) y
            else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs
        · simp only [dmcComp, detEncKernel]
          rw [Finset.sum_eq_single (fun i => symMap (cb n (m1, s) i))]
          · simp only [↓reduceIte, one_mul]; exact (hVpow_eq_W1 (n + 1) (cb n (m1, s)) y).symm
          · intro x _ hx; simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rfl
      rw [hcoll]; ring
    · intro n
      by_cases hn : n ≥ N0
      · dsimp only [codes]; rw [dif_pos hn]
        have hout_eq : ((DetBCCode.toStoch
            ({ M1 := M n, M2 := 1, KS := KS n, hM1 := hM n, hM2 := one_pos, hKS := hKS n,
               keyDist := @ProbDist.uniform (Fin (KS n)) _ ⟨⟨0, hKS n⟩⟩,
               encFun := fun a i => symMap (cb n (a.1, a.2.2) i),
               dec1 := cloudDecoder (PU_seq n) (dmcComp (profileK π) W1) (hM n) (τ n) (cb n),
               dec2 := fun _ => ⟨0, one_pos⟩ } : DetBCCode X Y1 Y2 (n + 1))).outputDist WZ) =
            singleCBOut (dmcComp (profileK π) WZ) (hM n) (hKS n) (cb n) := by
          apply probDist_ext; intro z
          set c0 : DetBCCode X Y1 Y2 (n + 1) :=
            { M1 := M n, M2 := 1, KS := KS n, hM1 := hM n, hM2 := one_pos, hKS := hKS n,
              keyDist := @ProbDist.uniform (Fin (KS n)) _ ⟨⟨0, hKS n⟩⟩,
              encFun := fun a i => symMap (cb n (a.1, a.2.2) i),
              dec1 := cloudDecoder (PU_seq n) (dmcComp (profileK π) W1) (hM n) (τ n) (cb n),
              dec2 := fun _ => ⟨0, one_pos⟩ }
          change (c0.toStoch.outputDist WZ).pmf z = (singleCBOut (dmcComp (profileK π) WZ) (hM n) (hKS n) (cb n)).pmf z
          rw [StochBCCode.outputDist, outDist_pmf]
          have hterm : ∀ x : Fin (n + 1) → X,
              c0.toStoch.inputDist.pmf x * (WZ.power (n + 1)).trans x z =
              ∑ a : Fin (M n) × Fin 1 × Fin (KS n),
                ((1 / (M n : ℝ)) * ((1 / (1 : ℝ)) * (1 / (KS n : ℝ))) *
                  (if x = (fun i => symMap (cb n (a.1, a.2.2) i)) then (1 : ℝ) else 0)) *
                  (WZ.power (n + 1)).trans x z := fun x => by
            rw [StochBCCode.inputDist, outDist_pmf, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp [c0, DetBCCode.toStoch, StochBCCode.msgKeyDist, ProbDist.prod, ProbDist.uniform, detEncKernel]
          simp_rw [hterm]
          rw [Finset.sum_comm, Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type, Fin.sum_univ_one]
          rw [← Fintype.sum_prod_type']
          simp only [singleCBOut, Nat.cast_one, div_one, mul_one, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single (fun i => symMap (cb n a i))]
          · simp only [↓reduceIte, mul_one, hVpow_eq_WZ (n + 1) (cb n a) z]; ring
          · intro x _ hx; simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hout_eq]
        exact hkl_le n hn
      · dsimp only [codes]; rw [dif_neg hn]
        have hout0 : ((DetBCCode.toStoch
            ({ M1 := 1, M2 := 1, KS := 1, hM1 := one_pos, hM2 := one_pos, hKS := one_pos,
               keyDist := pointMass 0, encFun := fun _ _ => x0, dec1 := fun _ => 0, dec2 := fun _ => 0 } :
               DetBCCode X Y1 Y2 (n + 1))).outputDist WZ) =
            Bridge.iidDist (dmcRow WZ x0) (n + 1) := by
          have hin : (DetBCCode.toStoch
              ({ M1 := 1, M2 := 1, KS := 1, hM1 := one_pos, hM2 := one_pos, hKS := one_pos,
                 keyDist := pointMass 0, encFun := fun _ _ => x0, dec1 := fun _ => 0, dec2 := fun _ => 0 } :
                 DetBCCode X Y1 Y2 (n + 1))).inputDist =
              pointMass (fun _ : Fin (n + 1) => x0) := by
            apply probDist_ext; intro x
            rw [StochBCCode.inputDist, outDist_pmf]
            simp only [DetBCCode.toStoch, detEncKernel, pointMass]
            by_cases hx : x = fun _ => x0
            · simp only [hx, ↓reduceIte, mul_one]; exact ProbDist.sum_one _
            · simp [hx]
          rw [StochBCCode.outputDist, hin, outDist_pointMass]
          apply probDist_ext; intro z; rfl
        rw [hout0, klNats_self]; exact hδ.le
    · intro η hη
      have hs_top : Tendsto (fun n : ℕ => Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (Tendsto.atTop_mul_const hδ ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
      have hev_log2 : ∀ᶠ n : ℕ in atTop, Real.log 2 ≤ η * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) :=
        (hs_top.const_mul_atTop hη).eventually (Filter.eventually_ge_atTop (Real.log 2))
      have hev_big : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ Real.exp ((L1 - ε) * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) :=
        (Real.tendsto_exp_atTop.comp (hs_top.const_mul_atTop (by linarith))).eventually (Filter.eventually_ge_atTop 2)
      filter_upwards [Filter.eventually_ge_atTop N0, hev_log2, hev_big] with n hn hlog2 hbig
      have hM1_eq : (codes n).M1 = M n := by dsimp only [codes]; rw [dif_pos hn]
      rw [hM1_eq]
      have hgt : Real.exp ((L1 - ε) * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) / 2 ≤ (M n : ℝ) := by
        rw [← hB1_eq] at hbig ⊢; linarith [(hM_bds n hn).2]
      calc (L1 - ε - η) * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)
          ≤ (L1 - ε) * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) - Real.log 2 := by linarith
        _ = Real.log (Real.exp ((L1 - ε) * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) / 2) := by
            rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp]
        _ ≤ Real.log (M n : ℝ) := Real.log_le_log (by positivity) hgt
    · intro η hη
      filter_upwards with n
      have hM2_eq : (codes n).M2 = 1 := by dsimp only [codes]; split_ifs <;> rfl
      rw [hM2_eq, Nat.cast_one, Real.log_one]
      nlinarith [Real.sqrt_nonneg (((n + 1 : ℕ) : ℝ) * δ)]
  · rw [Prod.dist_eq]
    simp only [dist_self, Real.dist_eq, sub_sub_cancel, abs_of_pos hε0]
    have : ε ≤ r / 2 := min_le_left _ _
    exact max_lt (by linarith) hr

private lemma super_cloud_miss_bound {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    {x0 : X} (π : Profile X x0) (hπ : StrictProfile π) (W : DMC X Y)
    (hacW : ∀ x, AbsCont (dmcRow W x) (dmcRow W x0))
    {n : ℕ} {δ αn sn L2 ε τ2 MW CW CKLW cW : ℝ}
    (hα0 : 0 ≤ αn) (hα1 : αn * profileWeightSum π ≤ 1)
    (hn_pos : 0 < ((n + 1 : ℕ) : ℝ)) (hs_pos : 0 < sn)
    (hnα : ((n + 1 : ℕ) : ℝ) * αn = sn) (hnsq : ((n + 1 : ℕ) : ℝ) * αn ^ 2 = δ)
    (hτ2 : τ2 = (L2 - ε / 2) * sn) (hε0 : 0 < ε)
    (hMW : 0 < MW) (hCW : 0 < CW)
    (hBW_ge : L2 ≤ BFunc W x0 π)
    (hklW_ub : klNats (outDist W (outDist (profileK π) (profilePU π hα0 hα1))) (dmcRow W x0) ≤
      αn ^ 2 / 2 * GForm W x0 (bVec π) + αn ^ 3 * CKLW)
    (hklW_bd : (δ / 2) * GForm W x0 (bVec π) + sn * αn ^ 2 * CKLW ≤ (ε / 4) * sn)
    (hbdW : ∀ p : Option (Fin π.length) × Y, 0 < ((dmcComp (profileK π) W).joint (profilePU π hα0 hα1)).pmf p →
      |infoDens (profilePU π hα0 hα1) (dmcComp (profileK π) W) p.1 p.2| ≤ MW)
    (hvarW : (∑ p, ((dmcComp (profileK π) W).joint (profilePU π hα0 hα1)).pmf p *
      (infoDens (profilePU π hα0 hα1) (dmcComp (profileK π) W) p.1 p.2 -
       ∑ q, ((dmcComp (profileK π) W).joint (profilePU π hα0 hα1)).pmf q *
         infoDens (profilePU π hα0 hα1) (dmcComp (profileK π) W) q.1 q.2) ^ 2) ≤ CW * αn)
    (hbW : Real.exp (- min ((ε / 4) * sn / (4 * MW)) (((ε / 4) * sn) ^ 2 / (4 * (((n + 1 : ℕ) : ℝ) * (CW * αn) + 1)))) ≤
      Real.exp (- cW * sn)) :
    (∑ u : Fin (n + 1) → Option (Fin π.length), ∑ y : Fin (n + 1) → Y,
      (Bridge.iidDist (profilePU π hα0 hα1) (n + 1)).pmf u * ((dmcComp (profileK π) W).power (n + 1)).trans u y *
        (if ¬((∀ i : Fin (n + 1), 0 < (dmcComp (profileK π) W).trans (u i) (y i)) ∧
              τ2 < infoDensN (profilePU π hα0 hα1) (dmcComp (profileK π) W) u y) then (1 : ℝ) else 0)) ≤
      Real.exp (- cW * sn) := by
  set PU := profilePU π hα0 hα1
  set K := profileK π
  set VW := dmcComp K W
  have hmeanW : (∑ p : Option (Fin π.length) × Y, (VW.joint PU).pmf p * infoDens PU VW p.1 p.2) = miNats (VW.joint PU) :=
    mean_infoDens_eq_miNats PU VW
  have hmean_ge : (L2 - ε / 4) * sn ≤
      ((n + 1 : ℕ) : ℝ) * (∑ p : Option (Fin π.length) × Y, (VW.joint PU).pmf p * infoDens PU VW p.1 p.2) := by
    rw [hmeanW, profile_mi_u π hπ W hacW hα0 hα1, mul_sub]
    have hnkl : ((n + 1 : ℕ) : ℝ) * klNats (outDist W (outDist K PU)) (dmcRow W x0) ≤ (ε / 4) * sn := by
      calc ((n + 1 : ℕ) : ℝ) * klNats (outDist W (outDist K PU)) (dmcRow W x0)
          ≤ ((n + 1 : ℕ) : ℝ) * (αn ^ 2 / 2 * GForm W x0 (bVec π) + αn ^ 3 * CKLW) :=
            mul_le_mul_of_nonneg_left hklW_ub hn_pos.le
        _ = (δ / 2) * GForm W x0 (bVec π) + sn * αn ^ 2 * CKLW := by
            have h1 : ((n + 1 : ℕ) : ℝ) * (αn ^ 2 / 2) = δ / 2 := by linarith
            have h2 : ((n + 1 : ℕ) : ℝ) * αn ^ 3 = sn * αn ^ 2 := by
              calc ((n + 1 : ℕ) : ℝ) * αn ^ 3 = (((n + 1 : ℕ) : ℝ) * αn) * αn ^ 2 := by ring
                _ = sn * αn ^ 2 := by rw [hnα]
            rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2]
        _ ≤ (ε / 4) * sn := hklW_bd
    rw [← mul_assoc, hnα]; nlinarith
  let eP : (Fin (n + 1) → Option (Fin π.length) × Y) ≃
      (Fin (n + 1) → Option (Fin π.length)) × (Fin (n + 1) → Y) :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2), invFun := fun p i => (p.1 i, p.2 i),
      left_inv := fun f => by funext i; exact Prod.eta (f i), right_inv := fun _ => rfl }
  have hrew : (∑ u, ∑ y, (Bridge.iidDist PU (n + 1)).pmf u * (VW.power (n + 1)).trans u y *
      (if ¬((∀ i, 0 < VW.trans (u i) (y i)) ∧ τ2 < infoDensN PU VW u y) then (1 : ℝ) else 0)) ≤
      ∑ w : Fin (n + 1) → Option (Fin π.length) × Y,
        if ∑ i, (infoDens PU VW (w i).1 (w i).2 - ∑ q, (VW.joint PU).pmf q * infoDens PU VW q.1 q.2) ≤ -((ε / 4) * sn)
        then (Bridge.iidDist (VW.joint PU) (n + 1)).pmf w else 0 := by
    rw [← Fintype.sum_prod_type', Fintype.sum_equiv eP.symm _ (fun w =>
      (Bridge.iidDist (VW.joint PU) (n + 1)).pmf w *
        (if ¬((∀ i, 0 < VW.trans (w i).1 (w i).2) ∧ τ2 < ∑ i, infoDens PU VW (w i).1 (w i).2) then (1 : ℝ) else 0))
      (fun p => by
        change (Bridge.iidDist PU (n + 1)).pmf p.1 * (VW.power (n + 1)).trans p.1 p.2 *
            (if ¬((∀ i, 0 < VW.trans (p.1 i) (p.2 i)) ∧ τ2 < infoDensN PU VW p.1 p.2) then (1 : ℝ) else 0) = _
        simp only [Bridge.iidDist, DMC.power, DMC.joint, infoDensN, Finset.prod_mul_distrib]; rfl)]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases hw : (Bridge.iidDist (VW.joint PU) (n + 1)).pmf w ≤ 0
    · have h0 := le_antisymm hw ((Bridge.iidDist (VW.joint PU) (n + 1)).nonneg w); simp [h0]
    · push Not at hw
      have hall : ∀ i, 0 < VW.trans (w i).1 (w i).2 := fun i => by
        by_contra h; push Not at h
        have h0 := le_antisymm h (VW.nonneg _ _)
        have hp0 : (Bridge.iidDist (VW.joint PU) (n + 1)).pmf w = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [DMC.joint, h0])
        linarith
      by_cases hτ : τ2 < ∑ i, infoDens PU VW (w i).1 (w i).2
      · rw [if_neg (not_not.mpr ⟨hall, hτ⟩), mul_zero]; split_ifs <;> linarith [(Bridge.iidDist (VW.joint PU) (n + 1)).nonneg w]
      · push Not at hτ
        have hdev : ∑ i, (infoDens PU VW (w i).1 (w i).2 - ∑ q, (VW.joint PU).pmf q * infoDens PU VW q.1 q.2) ≤ -((ε / 4) * sn) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hτ2] at hτ; linarith
        rw [if_pos (by intro h; exact not_le.mpr h.2 hτ), mul_one, if_pos hdev]
  exact hrew.trans ((bernstein_iid_lower (VW.joint PU) (fun p => infoDens PU VW p.1 p.2)
    hMW (mul_nonneg hCW.le hα0) hbdW hvarW (n + 1) (mul_pos (div_pos hε0 (by norm_num : (0 : ℝ) < 4)) hs_pos)).trans hbW)

private noncomputable def superTripleDist {U X Y1 : Type*} [Fintype U] [Fintype X] [Fintype Y1]
    (PU : ProbDist U) (K : DMC U X) (W1 : DMC X Y1) : ProbDist (U × X × Y1) where
  pmf p := PU.pmf p.1 * K.trans p.1 p.2.1 * W1.trans p.2.1 p.2.2
  nonneg p := mul_nonneg (mul_nonneg (PU.nonneg _) (K.nonneg _ _)) (W1.nonneg _ _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, W1.sum_one, mul_one,
      K.sum_one, mul_one, PU.sum_one]

set_option maxHeartbeats 800000 in
private lemma super_sat_miss_bound
    {X Y1 : Type*} [Fintype X] [DecidableEq X] [Fintype Y1]
    {x0 : X} (π : Profile X x0) (hπ : StrictProfile π)
    (W1 : DMC X Y1) (habs : ∀ x : X, AbsCont (dmcRow W1 x) (dmcRow W1 x0))
    {n : ℕ} {αn sn ε MCb CCb cC : ℝ}
    (hα_nn : 0 ≤ αn) (hα_wt : αn * profileWeightSum π ≤ 1)
    (hs_pos : 0 < sn) (hnα : ((n + 1 : ℕ) : ℝ) * αn = sn)
    (hε0 : 0 < ε) (hMCb_pos : 0 < MCb) (hCCb_pos : 0 < CCb)
    (hbdC : ∀ p : Option (Fin π.length) × X × Y1,
      0 < (profilePU π hα_nn hα_wt).pmf p.1 * (profileK π).trans p.1 p.2.1 * W1.trans p.2.1 p.2.2 →
      |condInfoDens (profileK π) W1 p.1 p.2.1 p.2.2| ≤ MCb)
    (hvarC : (∑ p : Option (Fin π.length) × X × Y1,
      (profilePU π hα_nn hα_wt).pmf p.1 * (profileK π).trans p.1 p.2.1 * W1.trans p.2.1 p.2.2 *
        (condInfoDens (profileK π) W1 p.1 p.2.1 p.2.2 -
          ∑ q : Option (Fin π.length) × X × Y1,
            (profilePU π hα_nn hα_wt).pmf q.1 * (profileK π).trans q.1 q.2.1 * W1.trans q.2.1 q.2.2 *
              condInfoDens (profileK π) W1 q.1 q.2.1 q.2.2) ^ 2) ≤ CCb * αn)
    (hbC : Real.exp (- min ((ε / 4) * sn / (4 * MCb))
      (((ε / 4) * sn) ^ 2 / (4 * (((n + 1 : ℕ) : ℝ) * (CCb * αn) + 1)))) ≤ Real.exp (- cC * sn)) :
    (∑ u : Fin (n + 1) → Option (Fin π.length), ∑ x : Fin (n + 1) → X, ∑ y : Fin (n + 1) → Y1,
      (Bridge.iidDist (profilePU π hα_nn hα_wt) (n + 1)).pmf u *
        ((profileK π).power (n + 1)).trans u x * (W1.power (n + 1)).trans x y *
        (if ¬((∀ i, 0 < W1.trans (x i) (y i)) ∧
            ((AFunc W1 x0 π - BFunc W1 x0 π) - ε / 2) * sn < condInfoDensN (profileK π) W1 u x y)
         then (1 : ℝ) else 0)) ≤ Real.exp (- cC * sn) := by
  set PU := profilePU π hα_nn hα_wt
  set K := profileK π
  set L1 := AFunc W1 x0 π - BFunc W1 x0 π
  set τ1 := (L1 - ε / 2) * sn
  set Ptriple := superTripleDist PU K W1
  have hmeanC : (∑ p : Option (Fin π.length) × X × Y1, Ptriple.pmf p * condInfoDens K W1 p.1 p.2.1 p.2.2) =
      αn * L1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    exact profile_cond_mi π hπ W1 habs hα_nn hα_wt
  let eT : (Fin (n + 1) → Option (Fin π.length) × X × Y1) ≃
      (Fin (n + 1) → Option (Fin π.length)) × (Fin (n + 1) → X) × (Fin (n + 1) → Y1) :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2),
      invFun := fun p i => (p.1 i, p.2.1 i, p.2.2 i),
      left_inv := fun f => by funext i; exact Prod.ext rfl (Prod.ext rfl rfl),
      right_inv := fun _ => rfl }
  have hrew : (∑ u, ∑ x, ∑ y, (Bridge.iidDist PU (n + 1)).pmf u * (K.power (n + 1)).trans u x * (W1.power (n + 1)).trans x y *
      (if ¬((∀ i, 0 < W1.trans (x i) (y i)) ∧ τ1 < condInfoDensN K W1 u x y) then (1 : ℝ) else 0)) ≤
      ∑ w : Fin (n + 1) → Option (Fin π.length) × X × Y1,
        if ∑ i, (condInfoDens K W1 (w i).1 (w i).2.1 (w i).2.2 -
            ∑ q, Ptriple.pmf q * condInfoDens K W1 q.1 q.2.1 q.2.2) ≤ -((ε / 4) * sn)
        then (Bridge.iidDist Ptriple (n + 1)).pmf w else 0 := by
    have hprod_sum : (∑ u, ∑ x, ∑ y, (Bridge.iidDist PU (n + 1)).pmf u * (K.power (n + 1)).trans u x * (W1.power (n + 1)).trans x y *
        (if ¬((∀ i, 0 < W1.trans (x i) (y i)) ∧ τ1 < condInfoDensN K W1 u x y) then (1 : ℝ) else 0)) =
        ∑ p : (Fin (n + 1) → Option (Fin π.length)) × (Fin (n + 1) → X) × (Fin (n + 1) → Y1),
          (Bridge.iidDist PU (n + 1)).pmf p.1 * (K.power (n + 1)).trans p.1 p.2.1 * (W1.power (n + 1)).trans p.2.1 p.2.2 *
            (if ¬((∀ i, 0 < W1.trans (p.2.1 i) (p.2.2 i)) ∧ τ1 < condInfoDensN K W1 p.1 p.2.1 p.2.2) then (1 : ℝ) else 0) := by
      symm
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Fintype.sum_prod_type _
    have hsum_eq : (∑ p : (Fin (n + 1) → Option (Fin π.length)) × (Fin (n + 1) → X) × (Fin (n + 1) → Y1),
        (Bridge.iidDist PU (n + 1)).pmf p.1 * (K.power (n + 1)).trans p.1 p.2.1 * (W1.power (n + 1)).trans p.2.1 p.2.2 *
          (if ¬((∀ i, 0 < W1.trans (p.2.1 i) (p.2.2 i)) ∧ τ1 < condInfoDensN K W1 p.1 p.2.1 p.2.2) then (1 : ℝ) else 0)) =
        ∑ w : Fin (n + 1) → Option (Fin π.length) × X × Y1,
          (Bridge.iidDist Ptriple (n + 1)).pmf w *
            (if ¬((∀ i, 0 < W1.trans (w i).2.1 (w i).2.2) ∧ τ1 < ∑ i, condInfoDens K W1 (w i).1 (w i).2.1 (w i).2.2)
             then (1 : ℝ) else 0) := by
      symm
      refine Finset.sum_bij (fun w _ => eT w) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => eT.injective h)
        (fun p _ => ⟨eT.symm p, Finset.mem_univ _, eT.apply_symm_apply p⟩) fun w _ => ?_
      change (Bridge.iidDist Ptriple (n + 1)).pmf w * _ = _
      congr 1
      simp only [eT, Bridge.iidDist, DMC.power, Ptriple, superTripleDist, Finset.prod_mul_distrib]; rfl
    rw [hprod_sum, hsum_eq]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases hw : (Bridge.iidDist Ptriple (n + 1)).pmf w ≤ 0
    · have h0 := le_antisymm hw ((Bridge.iidDist Ptriple (n + 1)).nonneg w); simp [h0]
    · push Not at hw
      have hall : ∀ i, 0 < W1.trans (w i).2.1 (w i).2.2 := fun i => by
        by_contra h; push Not at h
        have h0 := le_antisymm h (W1.nonneg _ _)
        have hp0 : (Bridge.iidDist Ptriple (n + 1)).pmf w = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Ptriple, superTripleDist, h0])
        linarith
      by_cases hτ : τ1 < ∑ i, condInfoDens K W1 (w i).1 (w i).2.1 (w i).2.2
      · rw [if_neg (not_not.mpr ⟨hall, hτ⟩), mul_zero]; split_ifs <;> linarith [(Bridge.iidDist Ptriple (n + 1)).nonneg w]
      · push Not at hτ
        have hdev : ∑ i, (condInfoDens K W1 (w i).1 (w i).2.1 (w i).2.2 -
            ∑ q, Ptriple.pmf q * condInfoDens K W1 q.1 q.2.1 q.2.2) ≤ -((ε / 4) * sn) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            hmeanC, ← mul_assoc, hnα]
          dsimp only [τ1] at hτ; nlinarith
        rw [if_pos (by intro h; exact not_le.mpr h.2 hτ), mul_one, if_pos hdev]
  exact hrew.trans ((bernstein_iid_lower Ptriple (fun p => condInfoDens K W1 p.1 p.2.1 p.2.2)
    hMCb_pos (mul_nonneg hCCb_pos.le hα_nn) hbdC hvarC (n + 1)
    (mul_pos (by linarith) hs_pos)).trans hbC)

set_option maxHeartbeats 800000 in
private lemma super_resolv_tail_bound
    {A Z : Type*} [Fintype A] [Fintype Z]
    (PA : ProbDist A) (W : DMC A Z) {n : ℕ} {αn sn ε τ M0 C0 c0 R0 : ℝ}
    (hα_nn : 0 ≤ αn) (hs_pos : 0 < sn) (hε0 : 0 < ε) (hM0 : 0 < M0) (hC0 : 0 < C0)
    (hτ_eq : τ = (R0 + ε / 4) * sn)
    (hmean_le : ((n + 1 : ℕ) : ℝ) * (∑ p : A × Z, (W.joint PA).pmf p * infoDens PA W p.1 p.2) ≤ R0 * sn)
    (hbd : ∀ p : A × Z, 0 < (W.joint PA).pmf p → |infoDens PA W p.1 p.2| ≤ M0)
    (hvar : (∑ p : A × Z, (W.joint PA).pmf p *
      (infoDens PA W p.1 p.2 - ∑ q : A × Z, (W.joint PA).pmf q * infoDens PA W q.1 q.2) ^ 2) ≤ C0 * αn)
    (hb : Real.exp (- min ((ε / 4) * sn / (4 * M0))
      (((ε / 4) * sn) ^ 2 / (4 * (((n + 1 : ℕ) : ℝ) * (C0 * αn) + 1)))) ≤ Real.exp (- c0 * sn)) :
    (∑ a : Fin (n + 1) → A, ∑ z : Fin (n + 1) → Z,
      (Bridge.iidDist PA (n + 1)).pmf a * (W.power (n + 1)).trans a z *
        (if τ < infoDensN PA W a z then
          Real.log (1 + (W.power (n + 1)).trans a z / (Bridge.iidDist (outDist W PA) (n + 1)).pmf z) else 0)) ≤
      (((n + 1 : ℕ) : ℝ) * M0 + 1) * Real.exp (- c0 * sn) := by
  let eAZ : (Fin (n + 1) → A × Z) ≃ (Fin (n + 1) → A) × (Fin (n + 1) → Z) :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2),
      invFun := fun p i => (p.1 i, p.2 i),
      left_inv := fun f => by funext i; exact Prod.eta (f i),
      right_inv := fun _ => rfl }
  have hrew : (∑ a, ∑ z, (Bridge.iidDist PA (n + 1)).pmf a * (W.power (n + 1)).trans a z *
      (if τ < infoDensN PA W a z then Real.log (1 + (W.power (n + 1)).trans a z / (Bridge.iidDist (outDist W PA) (n + 1)).pmf z) else 0)) ≤
      (((n + 1 : ℕ) : ℝ) * M0 + 1) * ∑ w : Fin (n + 1) → A × Z,
        if (ε / 4) * sn ≤ ∑ i, (infoDens PA W (w i).1 (w i).2 - ∑ q, (W.joint PA).pmf q * infoDens PA W q.1 q.2)
        then (Bridge.iidDist (W.joint PA) (n + 1)).pmf w else 0 := by
    rw [← Fintype.sum_prod_type', Finset.mul_sum, Fintype.sum_equiv eAZ.symm _ (fun w =>
      (Bridge.iidDist (W.joint PA) (n + 1)).pmf w *
        (if τ < ∑ i, infoDens PA W (w i).1 (w i).2
         then Real.log (1 + (W.power (n + 1)).trans (fun i => (w i).1) (fun i => (w i).2) /
           (Bridge.iidDist (outDist W PA) (n + 1)).pmf (fun i => (w i).2)) else 0))
      (fun p => by
        change (Bridge.iidDist PA (n + 1)).pmf p.1 * (W.power (n + 1)).trans p.1 p.2 *
            (if τ < infoDensN PA W p.1 p.2 then Real.log (1 + (W.power (n + 1)).trans p.1 p.2 / (Bridge.iidDist (outDist W PA) (n + 1)).pmf p.2) else 0) = _
        simp only [Bridge.iidDist, DMC.power, DMC.joint, infoDensN, Finset.prod_mul_distrib]; rfl)]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases hw : (Bridge.iidDist (W.joint PA) (n + 1)).pmf w ≤ 0
    · have h0 := le_antisymm hw ((Bridge.iidDist (W.joint PA) (n + 1)).nonneg w); simp [h0]
    · push Not at hw
      by_cases hτ : τ < ∑ i, infoDens PA W (w i).1 (w i).2
      · have hdev : (ε / 4) * sn ≤ ∑ i, (infoDens PA W (w i).1 (w i).2 - ∑ q, (W.joint PA).pmf q * infoDens PA W q.1 q.2) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hτ_eq] at hτ; linarith
        rw [if_pos hτ, if_pos hdev]
        have hexp_eq : (W.power (n + 1)).trans (fun i => (w i).1) (fun i => (w i).2) /
            (Bridge.iidDist (outDist W PA) (n + 1)).pmf (fun i => (w i).2) =
            Real.exp (∑ i, infoDens PA W (w i).1 (w i).2) := by
          rw [Real.exp_sum]; unfold DMC.power Bridge.iidDist; rw [← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hwi : 0 < (W.joint PA).pmf (w i) := by
            by_contra h; push Not at h
            have h0 := le_antisymm h ((W.joint PA).nonneg _)
            have hp0 : (Bridge.iidDist (W.joint PA) (n + 1)).pmf w = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
            linarith
          have hpa : 0 < PA.pmf (w i).1 := by
            by_contra h; push Not at h
            have h0 := le_antisymm h (PA.nonneg _); simp [DMC.joint, h0] at hwi
          have hwz : 0 < W.trans (w i).1 (w i).2 := by
            by_contra h; push Not at h
            have h0 := le_antisymm h (W.nonneg _ _); simp [DMC.joint, h0] at hwi
          have hpz : 0 < (outDist W PA).pmf (w i).2 := by
            simp only [outDist_pmf]
            calc (0 : ℝ) < PA.pmf (w i).1 * W.trans (w i).1 (w i).2 := mul_pos hpa hwz
              _ ≤ _ := Finset.single_le_sum (fun a _ => mul_nonneg (PA.nonneg a) (W.nonneg a _)) (Finset.mem_univ _)
          unfold infoDens
          rw [if_neg (not_or.mpr ⟨not_le.mpr hwz, not_le.mpr hpz⟩), Real.exp_log (div_pos hwz hpz)]
        rw [hexp_eq]
        have hsum_bd : ∑ i, infoDens PA W (w i).1 (w i).2 ≤ ((n + 1 : ℕ) : ℝ) * M0 := by
          have h1 : ∀ i, infoDens PA W (w i).1 (w i).2 ≤ M0 := fun i => by
            have hwi : 0 < (W.joint PA).pmf (w i) := by
              by_contra h; push Not at h
              have h0 := le_antisymm h ((W.joint PA).nonneg _)
              have hp0 : (Bridge.iidDist (W.joint PA) (n + 1)).pmf w = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
              linarith
            exact (abs_le.mp (hbd (w i) hwi)).2
          calc (∑ i, infoDens PA W (w i).1 (w i).2) ≤ ∑ _i : Fin (n + 1), M0 := Finset.sum_le_sum fun i _ => h1 i
            _ = ((n + 1 : ℕ) : ℝ) * M0 := by simp
        have hlog_bd : Real.log (1 + Real.exp (∑ i, infoDens PA W (w i).1 (w i).2)) ≤ ((n + 1 : ℕ) : ℝ) * M0 + 1 := by
          have h1 : 1 + Real.exp (∑ i, infoDens PA W (w i).1 (w i).2) ≤ Real.exp (((n + 1 : ℕ) : ℝ) * M0 + 1) := by
            have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have hge1 : (1 : ℝ) ≤ Real.exp (((n + 1 : ℕ) : ℝ) * M0) := Real.one_le_exp (by positivity)
            rw [Real.exp_add]; nlinarith [Real.exp_le_exp.mpr hsum_bd]
          calc Real.log (1 + Real.exp (∑ i, infoDens PA W (w i).1 (w i).2))
              ≤ Real.log (Real.exp (((n + 1 : ℕ) : ℝ) * M0 + 1)) := Real.log_le_log (by positivity) h1
            _ = ((n + 1 : ℕ) : ℝ) * M0 + 1 := Real.log_exp _
        nlinarith [hw]
      · rw [if_neg hτ, mul_zero]; split_ifs <;> positivity
  exact hrew.trans (mul_le_mul_of_nonneg_left
    ((bernstein_iid_upper (W.joint PA) (fun p => infoDens PA W p.1 p.2)
      hM0 (mul_nonneg hC0.le hα_nn) hbd hvar (n + 1) (mul_pos (by linarith) hs_pos)).trans hb)
    (by positivity))

set_option maxHeartbeats 4000000 in
/-- **Theorem 2 (Deterministic Superposition Coding for Strict Profiles, eq. (15)):**
    If `π̃` is a strict finite profile satisfying `G(b(π̃)) < 2`, `B_1(π̃) ≥ B_2(π̃)`,
    `B_2(π̃) + k > C(π̃)`, and `A(π̃) - B_1(π̃) + B_2(π̃) + k > E(π̃)`, then
    `(A(π̃) - B_1(π̃), B_2(π̃)) ∈ Cdet(k)`. -/
theorem theorem2_superposition_coding
    (W1 : DMC X Y1) (W2 : DMC X Y2) (WZ : DMC X Z) (x0 : X)
    (hstand : StandingAssumptions W1 W2 WZ x0)
    {δ k : ℝ} (hδ : 0 < δ) (hk : 0 ≤ k)
    (π : Profile X x0) (hπ : StrictProfile π)
    (hG : GForm WZ x0 (bVec π) < 2)
    (hB12 : BFunc W2 x0 π ≤ BFunc W1 x0 π)
    (hC : CFunc WZ x0 π < BFunc W2 x0 π + k)
    (hE : EFunc WZ x0 π < AFunc W1 x0 π - BFunc W1 x0 π + BFunc W2 x0 π + k) :
    (AFunc W1 x0 π - BFunc W1 x0 π, BFunc W2 x0 π) ∈ Cdet W1 W2 WZ x0 δ k := by
  set L1 := AFunc W1 x0 π - BFunc W1 x0 π
  set L2 := BFunc W2 x0 π
  have hL1_nn : 0 ≤ L1 := sub_nonneg.mpr (BFunc_le_AFunc W1 x0 hstand.user1_absCont π)
  have hL2_nn : 0 ≤ L2 := BFunc_nonneg W2 x0 hstand.user2_absCont π
  -- Branch 1: `L2 = 0` reduces directly to `theorem2_superposition_L2_zero` + `Cdet_downwardClosed`
  by_cases hL2_zero : L2 = 0
  · rw [hL2_zero]
    have hB1_nn : 0 ≤ BFunc W1 x0 π := BFunc_nonneg W1 x0 hstand.user1_absCont π
    have hmemA := theorem2_superposition_L2_zero W1 W2 WZ x0 hstand hδ hk (bVec π) (bVec_nonneg π) hG
      (by dsimp only [L1, L2, EFunc, AFunc, dFunc] at hE hL2_zero ⊢; linarith)
    exact Cdet_downwardClosed W1 W2 WZ x0 δ k hmemA hL1_nn le_rfl
      (by dsimp only [L1, AFunc, dFunc]; linarith) le_rfl
  -- Branch 2: `L2 > 0` (handles both `L1 > 0` and `L1 = 0` uniformly via `superCBDist`!)
  have hL2_pos : 0 < L2 := lt_of_le_of_ne hL2_nn (Ne.symm hL2_zero)
  rw [Cdet, Metric.mem_closure_iff]
  intro r hr
  let gapC : ℝ := L2 + k - CFunc WZ x0 π
  let gapE : ℝ := L1 + L2 + k - EFunc WZ x0 π
  have hgapC_pos : 0 < gapC := by dsimp only [gapC, L2]; linarith
  have hgapE_pos : 0 < gapE := by dsimp only [gapE, L1, L2]; linarith
  -- Choose `ε > 0` small enough for all rate gaps (and `< L1 / 8` if `L1 > 0`)
  let ε : ℝ := min (r / 2) (min (L2 / 8) (min (gapC / 8) (min (gapE / 8) (if 0 < L1 then L1 / 8 else 1))))
  have hε0 : 0 < ε := by
    refine lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) ?_)))
    split_ifs with h <;> linarith
  -- Target rates `(L1', L2')`: if `L1 = 0` then `L1' = 0` (`M1 = 1`), else `L1' = L1 - ε`
  let L1' : ℝ := if L1 = 0 then 0 else L1 - ε
  let L2' : ℝ := L2 - ε
  have hL1'_nn : 0 ≤ L1' := by
    dsimp only [L1']; split_ifs with h
    · exact le_rfl
    · have hpos : 0 < L1 := lt_of_le_of_ne hL1_nn (Ne.symm h)
      have hε_le : ε ≤ L1 / 8 := by
        have h1 : ε ≤ (if 0 < L1 then L1 / 8 else 1) :=
          (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        rwa [if_pos hpos] at h1
      linarith
  have hL2'_pos : 0 < L2' := by
    have : ε ≤ L2 / 8 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [L2']; linarith
  -- Obtain uniform KL and Bernstein constants
  obtain ⟨CKLZ, hCKLZ_pos, hKLZ_ub⟩ := profile_kl_upper π hπ WZ hstand.warden_absCont
  obtain ⟨CKL1, hCKL1_pos, hKL1_ub⟩ := profile_kl_upper π hπ W1 hstand.user1_absCont
  obtain ⟨CKL2, hCKL2_pos, hKL2_ub⟩ := profile_kl_upper π hπ W2 hstand.user2_absCont
  obtain ⟨M1b, hM1b_pos, C1b, hC1b_pos, α10, hα10_pos, hB1_bds⟩ := profile_infoDens_u_bounds π hπ W1 hstand.user1_absCont
  obtain ⟨M2b, hM2b_pos, C2b, hC2b_pos, α20, hα20_pos, hB2_bds⟩ := profile_infoDens_u_bounds π hπ W2 hstand.user2_absCont
  obtain ⟨MUb, hMUb_pos, CUb, hCUb_pos, αU0, hαU0_pos, hBU_bds⟩ := profile_infoDens_u_bounds π hπ WZ hstand.warden_absCont
  obtain ⟨MXb, hMXb_pos, CXb, hCXb_pos, αX0, hαX0_pos, hBX_bds⟩ := profile_infoDens_x_bounds π hπ WZ hstand.warden_absCont
  obtain ⟨MCb, hMCb_pos, CCb, hCCb_pos, hBC_bds⟩ := profile_condInfoDens_bounds π W1
  obtain ⟨c1, hc1_pos, hbern1⟩ := bernstein_sqrt_exp_le hM1b_pos hC1b_pos (show 0 < ε / 4 by linarith) hδ
  obtain ⟨c2, hc2_pos, hbern2⟩ := bernstein_sqrt_exp_le hM2b_pos hC2b_pos (show 0 < ε / 4 by linarith) hδ
  obtain ⟨cC, hcC_pos, hbernC⟩ := bernstein_sqrt_exp_le hMCb_pos hCCb_pos (show 0 < ε / 4 by linarith) hδ
  obtain ⟨cU, hcU_pos, hbernU⟩ := bernstein_sqrt_exp_le hMUb_pos hCUb_pos (show 0 < ε / 4 by linarith) hδ
  obtain ⟨cX, hcX_pos, hbernX⟩ := bernstein_sqrt_exp_le hMXb_pos hCXb_pos (show 0 < ε / 4 by linarith) hδ
  let s : ℕ → ℝ := fun n => Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)
  let α : ℕ → ℝ := fun n => s n / ((n + 1 : ℕ) : ℝ)
  have hs_top : Tendsto s atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Tendsto.atTop_mul_const hδ ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
  have hα_zero : Tendsto α atTop (𝓝 0) := sqrt_div_n_tendsto hδ
  have hα_nn : ∀ n, 0 ≤ α n := fun n => div_nonneg (Real.sqrt_nonneg _) (by positivity)
  let αmax : ℝ := min (min (min α10 α20) (min αU0 αX0))
    (min (1 / (2 * max 1 (profileWeightSum π))) (min (1 / (2 * CKLZ)) (min (1 / (2 * CKL1)) (1 / (2 * CKL2)))))
  have hαmax_pos : 0 < αmax := by
    have h1 : 0 < max 1 (profileWeightSum π) := lt_max_of_lt_left one_pos
    exact lt_min (lt_min (lt_min hα10_pos hα20_pos) (lt_min hαU0_pos hαX0_pos))
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  let gapG : ℝ := (2 - GForm WZ x0 (bVec π)) / 4
  have hgapG_pos : 0 < gapG := by dsimp only [gapG]; linarith
  let errUB : ℕ → ℝ := fun n =>
    Real.exp (- c2 * s n) + Real.exp (- c1 * s n) + Real.exp (- cC * s n) +
      2 * Real.exp (- (ε / 2) * s n) + Real.exp (- (ε / 2) * s n)
  let resUB : ℕ → ℝ := fun n =>
    Real.log (1 + Real.exp (- (ε / 4) * s n) + Real.exp (- (ε / 4) * s n)) +
      (((n + 1 : ℕ) : ℝ) * MXb + 1) * Real.exp (- cX * s n) +
      (((n + 1 : ℕ) : ℝ) * MUb + 1) * Real.exp (- cU * s n)
  have herrUB_zero : Tendsto errUB atTop (𝓝 0) := by
    have h1 := exp_neg_sqrt_tendsto hc2_pos hδ
    have h2 := exp_neg_sqrt_tendsto hc1_pos hδ
    have h3 := exp_neg_sqrt_tendsto hcC_pos hδ
    have h4 := exp_neg_sqrt_tendsto (show 0 < ε / 2 by linarith) hδ
    simpa [errUB, s] using (((h1.add h2).add h3).add (h4.const_mul 2)).add h4
  have hresUB_zero : Tendsto resUB atTop (𝓝 0) := by
    have hlog : Tendsto (fun n => Real.log (1 + Real.exp (- (ε / 4) * s n) + Real.exp (- (ε / 4) * s n))) atTop (𝓝 0) := by
      have hexp := exp_neg_sqrt_tendsto (show 0 < ε / 4 by linarith) hδ
      have hadd : Tendsto (fun n => 1 + Real.exp (- (ε / 4) * s n) + Real.exp (- (ε / 4) * s n)) atTop (𝓝 (1 + 0 + 0)) :=
        (tendsto_const_nhds.add hexp).add hexp
      rw [add_zero, add_zero] at hadd
      have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hadd
      rw [Real.log_one] at hcomp
      exact hcomp
    have hX := poly_mul_exp_neg_sqrt_tendsto hMXb_pos.le hcX_pos hδ
    have hU := poly_mul_exp_neg_sqrt_tendsto hMUb_pos.le hcU_pos hδ
    simpa [resUB, s] using (hlog.add hX).add hU
  -- Helper: `s n * (α n)^2 * C → 0`
  have hα_cub : ∀ C : ℝ, Tendsto (fun n => s n * (α n) ^ 2 * C) atTop (𝓝 0) := fun C => by
    have hrew : ∀ n, s n * (α n) ^ 2 * C = (δ * C) * α n := fun n => by
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hsq : (s n) ^ 2 = ((n + 1 : ℕ) : ℝ) * δ := Real.sq_sqrt (mul_pos hn_pos hδ).le
      dsimp only [α]
      calc s n * (s n / ((n + 1 : ℕ) : ℝ)) ^ 2 * C
          = (s n) ^ 2 * (s n / ((n + 1 : ℕ) : ℝ)) * C / ((n + 1 : ℕ) : ℝ) := by ring
        _ = (((n + 1 : ℕ) : ℝ) * δ) * (s n / ((n + 1 : ℕ) : ℝ)) * C / ((n + 1 : ℕ) : ℝ) := by rw [hsq]
        _ = (δ * C) * (s n / ((n + 1 : ℕ) : ℝ)) := by field_simp [hn_pos.ne']
    simp_rw [hrew]; simpa using hα_zero.const_mul (δ * C)
  have hall_ev : ∀ᶠ n : ℕ in atTop,
      α n ≤ αmax ∧
      (2 : ℝ) ≤ Real.exp (L2' * s n) ∧
      (L1 = 0 ∨ (2 : ℝ) ≤ Real.exp (L1' * s n)) ∧
      (k = 0 ∨ (2 : ℝ) ≤ Real.exp (k * s n)) ∧
      Real.log 8 ≤ (ε / 4) * s n ∧
      (δ / 2) * GForm WZ x0 (bVec π) + s n * (α n) ^ 2 * CKLZ ≤ (δ / 2) * (GForm WZ x0 (bVec π) + gapG) ∧
      (δ / 2) * GForm W1 x0 (bVec π) + s n * (α n) ^ 2 * CKL1 ≤ (ε / 4) * s n ∧
      (δ / 2) * GForm W2 x0 (bVec π) + s n * (α n) ^ 2 * CKL2 ≤ (ε / 4) * s n ∧
      resUB n ≤ (δ / 2) * gapG ∧
      Real.exp (- min ((ε / 4) * s n / (4 * M1b)) (((ε / 4) * s n) ^ 2 / (4 * (((n + 1 : ℕ) : ℝ) * (C1b * α n) + 1)))) ≤ Real.exp (- c1 * s n) ∧
      Real.exp (- min ((ε / 4) * s n / (4 * M2b)) (((ε / 4) * s n) ^ 2 / (4 * (((n + 1 : ℕ) : ℝ) * (C2b * α n) + 1)))) ≤ Real.exp (- c2 * s n) ∧
      Real.exp (- min ((ε / 4) * s n / (4 * MCb)) (((ε / 4) * s n) ^ 2 / (4 * (((n + 1 : ℕ) : ℝ) * (CCb * α n) + 1)))) ≤ Real.exp (- cC * s n) ∧
      Real.exp (- min ((ε / 4) * s n / (4 * MUb)) (((ε / 4) * s n) ^ 2 / (4 * (((n + 1 : ℕ) : ℝ) * (CUb * α n) + 1)))) ≤ Real.exp (- cU * s n) ∧
      Real.exp (- min ((ε / 4) * s n / (4 * MXb)) (((ε / 4) * s n) ^ 2 / (4 * (((n + 1 : ℕ) : ℝ) * (CXb * α n) + 1)))) ≤ Real.exp (- cX * s n) := by
    have h0 : ∀ᶠ n in atTop, α n ≤ αmax := (hα_zero.eventually (gt_mem_nhds hαmax_pos)).mono fun _ h => h.le
    have h1 : ∀ᶠ n in atTop, (2 : ℝ) ≤ Real.exp (L2' * s n) :=
      (Real.tendsto_exp_atTop.comp (hs_top.const_mul_atTop hL2'_pos)).eventually (Filter.eventually_ge_atTop 2)
    have h2 : ∀ᶠ n in atTop, L1 = 0 ∨ (2 : ℝ) ≤ Real.exp (L1' * s n) := by
      by_cases hL10 : L1 = 0
      · exact Filter.Eventually.of_forall fun _ => Or.inl hL10
      · have hL1'_pos : 0 < L1' := by
          have hpos : 0 < L1 := lt_of_le_of_ne hL1_nn (Ne.symm hL10)
          have hε_le : ε ≤ L1 / 8 := by
            have h1 : ε ≤ (if 0 < L1 then L1 / 8 else 1) :=
              (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
            rwa [if_pos hpos] at h1
          dsimp only [L1']; rw [if_neg hL10]; linarith
        exact ((Real.tendsto_exp_atTop.comp (hs_top.const_mul_atTop hL1'_pos)).eventually (Filter.eventually_ge_atTop 2)).mono fun _ h => Or.inr h
    have h3 : ∀ᶠ n in atTop, k = 0 ∨ (2 : ℝ) ≤ Real.exp (k * s n) := by
      by_cases hk0 : k = 0
      · exact Filter.Eventually.of_forall fun _ => Or.inl hk0
      · exact ((Real.tendsto_exp_atTop.comp (hs_top.const_mul_atTop (lt_of_le_of_ne hk (Ne.symm hk0)))).eventually (Filter.eventually_ge_atTop 2)).mono fun _ h => Or.inr h
    have h4 : ∀ᶠ n in atTop, Real.log 8 ≤ (ε / 4) * s n :=
      (hs_top.const_mul_atTop (by linarith)).eventually (Filter.eventually_ge_atTop (Real.log 8))
    have h5 : ∀ᶠ n in atTop, s n * (α n) ^ 2 * CKLZ ≤ (δ / 2) * gapG :=
      ((hα_cub CKLZ).eventually (gt_mem_nhds (by positivity))).mono fun _ h => h.le
    have h6 : ∀ᶠ n in atTop, (δ / 2) * GForm W1 x0 (bVec π) + s n * (α n) ^ 2 * CKL1 ≤ (ε / 4) * s n := by
      filter_upwards [((hα_cub CKL1).eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le,
        (hs_top.const_mul_atTop (show 0 < ε / 4 by linarith)).eventually (Filter.eventually_ge_atTop ((δ / 2) * GForm W1 x0 (bVec π) + 1))] with n ha hb
      linarith
    have h7 : ∀ᶠ n in atTop, (δ / 2) * GForm W2 x0 (bVec π) + s n * (α n) ^ 2 * CKL2 ≤ (ε / 4) * s n := by
      filter_upwards [((hα_cub CKL2).eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le,
        (hs_top.const_mul_atTop (show 0 < ε / 4 by linarith)).eventually (Filter.eventually_ge_atTop ((δ / 2) * GForm W2 x0 (bVec π) + 1))] with n ha hb
      linarith
    have h8 : ∀ᶠ n in atTop, resUB n ≤ (δ / 2) * gapG :=
      (hresUB_zero.eventually (gt_mem_nhds (by positivity))).mono fun _ h => h.le
    filter_upwards [h0, h1, h2, h3, h4, h5, h6, h7, h8, hbern1, hbern2, hbernC, hbernU, hbernX]
      with n a0 a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 bC bU bX
    exact ⟨a0, a1, a2, a3, a4, by linarith, a6, a7, a8, b1, b2, bC, bU, bX⟩
  rw [Filter.eventually_atTop] at hall_ev
  obtain ⟨N0, hN0⟩ := hall_ev
  let M1 : ℕ → ℕ := fun n => if n < N0 ∨ L1 = 0 then 1 else Nat.floor (Real.exp (L1' * s n))
  let M2 : ℕ → ℕ := fun n => if n < N0 then 1 else Nat.floor (Real.exp (L2' * s n))
  let KS : ℕ → ℕ := fun n => if n < N0 ∨ k = 0 then 1 else Nat.floor (Real.exp (k * s n))
  have hM1 : ∀ n, 0 < M1 n := fun n => by
    dsimp only [M1]; split_ifs with h
    · omega
    · push Not at h
      rcases (hN0 n h.1).2.2.1 with h0 | h2
      · exact absurd h0 h.2
      · exact Nat.floor_pos.mpr (by linarith)
  have hM2 : ∀ n, 0 < M2 n := fun n => by
    dsimp only [M2]; split_ifs with h
    · omega
    · push Not at h; exact Nat.floor_pos.mpr (by linarith [(hN0 n h).2.1])
  have hKS : ∀ n, 0 < KS n := fun n => by
    dsimp only [KS]; split_ifs with h
    · omega
    · push Not at h
      rcases (hN0 n h.1).2.2.2.1 with h0 | h2
      · exact absurd h0 h.2
      · exact Nat.floor_pos.mpr (by linarith)
  have hα_wt : ∀ n ≥ N0, α n * profileWeightSum π ≤ 1 := fun n hn => by
    have h1 : α n ≤ 1 / (2 * max 1 (profileWeightSum π)) :=
      (hN0 n hn).1.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hmp : 0 < max 1 (profileWeightSum π) := lt_max_of_lt_left one_pos
    calc α n * profileWeightSum π
        ≤ (1 / (2 * max 1 (profileWeightSum π))) * max 1 (profileWeightSum π) :=
          mul_le_mul h1 (le_max_right _ _) (profileWeightSum_nonneg π) (by positivity)
      _ = 1 / 2 := by field_simp [hmp.ne']
      _ ≤ 1 := by norm_num
  let τ1 : ℕ → ℝ := fun n => (L1 - ε / 2) * s n
  let τ2 : ℕ → ℝ := fun n => (L2 - ε / 2) * s n
  -- For each `n ≥ N0`, select a deterministic superposition codebook `cb n` via `simultaneous_markov`
  have hexists : ∀ n : ℕ, ∃ c : DetBCCode X Y1 Y2 (n + 1),
      c.M1 = M1 n ∧ c.M2 = M2 n ∧ c.KS = KS n ∧
      (n ≥ N0 → entNats c.keyDist ≤ Real.log (KS n : ℝ) ∧
        c.toStoch.errProb W1 W2 ≤ (4 / gapG) * errUB n ∧
        klNats (c.toStoch.outputDist WZ) (Bridge.iidDist (dmcRow WZ x0) (n + 1)) ≤ δ) ∧
      (¬ n ≥ N0 → klNats (c.toStoch.outputDist WZ) (Bridge.iidDist (dmcRow WZ x0) (n + 1)) ≤ δ) := by
    intro n
    by_cases hn : n ≥ N0
    · obtain ⟨hαle, hM2_2, hM1_2, hKS_2, hlog8, hklZ_bd, hkl1_bd, hkl2_bd, hres_bd,
        hb1, hb2, hbC, hbU, hbX⟩ := hN0 n hn
      set PU := profilePU π (hα_nn n) (hα_wt n hn)
      set K := profileK π
      set PX := outDist K PU
      set V1 := dmcComp K W1
      set V2 := dmcComp K W2
      set VZ := dmcComp K WZ
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hs_pos : 0 < s n := Real.sqrt_pos.mpr (mul_pos hn_pos hδ)
      have hnα : ((n + 1 : ℕ) : ℝ) * α n = s n := by dsimp only [α]; field_simp [hn_pos.ne']
      have hnsq : ((n + 1 : ℕ) : ℝ) * (α n) ^ 2 = δ := by
        have hsq : (s n) ^ 2 = ((n + 1 : ℕ) : ℝ) * δ := Real.sq_sqrt (mul_pos hn_pos hδ).le
        dsimp only [α]; field_simp [hn_pos.ne']; linarith
      have hM1_le : (M1 n : ℝ) ≤ Real.exp (L1' * s n) := by
        dsimp only [M1]; split_ifs with h
        · rcases h with hlt | h0
          · exact absurd hlt (not_lt.mpr hn)
          · simp [L1', h0]
        · exact Nat.floor_le (Real.exp_pos _).le
      have hM1_ge : Real.exp (L1' * s n) / 2 ≤ (M1 n : ℝ) := by
        dsimp only [M1]; split_ifs with h
        · rcases h with hlt | h0
          · exact absurd hlt (not_lt.mpr hn)
          · simp [L1', h0]; norm_num
        · push Not at h
          rcases hM1_2 with h0 | h2
          · exact absurd h0 h.2
          · linarith [Nat.lt_floor_add_one (Real.exp (L1' * s n))]
      have hM2_le : (M2 n : ℝ) ≤ Real.exp (L2' * s n) := by
        dsimp only [M2]; rw [if_neg (not_lt.mpr hn)]; exact Nat.floor_le (Real.exp_pos _).le
      have hM2_ge : Real.exp (L2' * s n) / 2 ≤ (M2 n : ℝ) := by
        dsimp only [M2]; rw [if_neg (not_lt.mpr hn)]; linarith [Nat.lt_floor_add_one (Real.exp (L2' * s n))]
      have hKS_ge : Real.exp (k * s n) / 2 ≤ (KS n : ℝ) := by
        dsimp only [KS]; split_ifs with h
        · rcases h with hlt | hk0
          · exact absurd hlt (not_lt.mpr hn)
          · simp [hk0]; norm_num
        · push Not at h
          rcases hKS_2 with hk0 | h2
          · exact absurd hk0 h.2
          · linarith [Nat.lt_floor_add_one (Real.exp (k * s n))]
      -- 1) Expected error `E[errProb] ≤ errUB n` (using `super_cloud_miss_bound`)
      have hE_err : (∑ cb : SuperCB (Option (Fin π.length)) X (n + 1) (M1 n) (M2 n) (KS n),
          (superCBDist PU K (n + 1) (M1 n) (M2 n) (KS n)).pmf cb *
            (superCBToDetCode PU K W1 W2 (hM1 n) (hM2 n) (hKS n) (τ1 n) (τ2 n) cb).toStoch.errProb W1 W2) ≤ errUB n := by
        -- If `L1 = 0`, `M1 n = 1`, so `err1 = 0` and we only need `err2`! Wait: `superCBDist_avg_errProb` STILL holds for `L1 = 0`?
        -- Careful: when `L1 = 0`, `M1 n = 1` and `τ1 n = -(ε/2) s`, so `M1 * exp(-τ1) = exp((ε/2) s)` is HUGE!
        -- So when `L1 = 0`, use `err1 = 0` directly and bound `err2` by `superCBDist_avg_cloud_err`!
        by_cases hL10 : L1 = 0
        · have hM1_one : M1 n = 1 := by dsimp only [M1]; rw [if_pos (Or.inr hL10)]
          have herr1_zero : ∀ cb : SuperCB (Option (Fin π.length)) X (n + 1) (M1 n) (M2 n) (KS n),
              (superCBToDetCode PU K W1 W2 (hM1 n) (hM2 n) (hKS n) (τ1 n) (τ2 n) cb).toStoch.err1 W1 = 0 := by
            intro cb
            unfold StochBCCode.err1 DetBCCode.toStoch superCBToDetCode
            have hsub : Subsingleton (Fin (M1 n)) := by rw [hM1_one]; infer_instance
            refine Finset.sum_eq_zero fun m1 _ => Finset.sum_eq_zero fun m2 _ => Finset.sum_eq_zero fun s _ => ?_
            have heq : ∀ y, satDecoder PU K W1 (hM1 n) (hM2 n) (τ1 n) (τ2 n) cb (y, s) = m1 :=
              fun _ => Subsingleton.elim _ _
            simp [heq]
          have hE2 : (∑ cb, (superCBDist PU K (n + 1) (M1 n) (M2 n) (KS n)).pmf cb *
              (superCBToDetCode PU K W1 W2 (hM1 n) (hM2 n) (hKS n) (τ1 n) (τ2 n) cb).toStoch.errProb W1 W2) ≤
              Real.exp (- c2 * s n) + Real.exp (- (ε / 2) * s n) := by
            have hrew : (∑ cb, (superCBDist PU K (n + 1) (M1 n) (M2 n) (KS n)).pmf cb *
                (superCBToDetCode PU K W1 W2 (hM1 n) (hM2 n) (hKS n) (τ1 n) (τ2 n) cb).toStoch.errProb W1 W2) =
                ∑ cb, (superCBDist PU K (n + 1) (M1 n) (M2 n) (KS n)).pmf cb *
                  (1 / ((M1 n : ℝ) * (M2 n : ℝ) * (KS n : ℝ))) *
                    ∑ a : Fin (M1 n) × Fin (M2 n) × Fin (KS n), ∑ y : Fin (n + 1) → Y2,
                      (W2.power (n + 1)).trans (cb.2 a) y *
                        (if cloudDecoder PU V2 (hM2 n) (τ2 n) cb.1 (y, a.2.2) ≠ a.2.1 then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun cb _ => ?_
              rw [StochBCCode.errProb, herr1_zero cb, zero_add, mul_assoc]
              congr 1
              rw [Fintype.sum_prod_type]
              simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
              unfold StochBCCode.err2 DetBCCode.toStoch superCBToDetCode StochBCCode.msgKeyDist ProbDist.prod ProbDist.uniform
              refine Finset.sum_congr rfl fun m1 _ => Finset.sum_congr rfl fun m2 _ => Finset.sum_congr rfl fun s _ => ?_
              simp only [Fintype.card_fin]
              have hcoll : (∑ y : Fin (n + 1) → Y2,
                  if cloudDecoder PU (dmcComp K W2) (hM2 n) (τ2 n) cb.1 (y, s) ≠ m2 then
                    (dmcComp (detEncKernel cb.2) (W2.power (n + 1))).trans (m1, m2, s) y
                  else 0) =
                  ∑ y : Fin (n + 1) → Y2, (W2.power (n + 1)).trans (cb.2 (m1, m2, s)) y *
                    (if cloudDecoder PU V2 (hM2 n) (τ2 n) cb.1 (y, s) ≠ m2 then (1 : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun y _ => ?_
                have h1 : (dmcComp (detEncKernel cb.2) (W2.power (n + 1))).trans (m1, m2, s) y =
                    (W2.power (n + 1)).trans (cb.2 (m1, m2, s)) y := by
                  simp only [dmcComp, detEncKernel]
                  rw [Finset.sum_eq_single (cb.2 (m1, m2, s))]
                  · simp
                  · intro x _ hx; simp [hx]
                  · intro h; exact absurd (Finset.mem_univ _) h
                split_ifs
                · rw [h1, mul_one]
                · rw [mul_zero]
              rw [hcoll, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by ring
            rw [hrew]
            refine (superCBDist_avg_cloud_err PU K W2 (hM1 n) (hM2 n) (hKS n) (τ2 n)).trans (add_le_add ?_ ?_)
            · have hα2 : α n ≤ α20 := hαle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
              have hαCKL2 : α n * CKL2 ≤ 1 / 2 := by
                have h1 : α n ≤ 1 / (2 * CKL2) := hαle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
                calc α n * CKL2 ≤ (1 / (2 * CKL2)) * CKL2 := mul_le_mul_of_nonneg_right h1 hCKL2_pos.le
                  _ = 1 / 2 := by field_simp [hCKL2_pos.ne']
              obtain ⟨hbd2, hvar2⟩ := hB2_bds (α n) (hα_nn n) (hα_wt n hn) hα2
              exact super_cloud_miss_bound π hπ W2 hstand.user2_absCont (hα_nn n) (hα_wt n hn)
                hn_pos hs_pos hnα hnsq rfl hε0 hM2b_pos hC2b_pos le_rfl
                (hKL2_ub (α n) (hα_nn n) (hα_wt n hn) hαCKL2) hkl2_bd hbd2 hvar2 hb2
            · calc (M2 n : ℝ) * Real.exp (- τ2 n)
                  = (M2 n : ℝ) * Real.exp (- (L2 - ε / 2) * s n) := by congr 2; dsimp only [τ2]; ring
                _ ≤ Real.exp (L2' * s n) * Real.exp (- (L2 - ε / 2) * s n) :=
                    mul_le_mul_of_nonneg_right hM2_le (Real.exp_pos _).le
                _ = Real.exp (- (ε / 2) * s n) := by rw [← Real.exp_add]; congr 1; dsimp only [L2']; ring
          refine hE2.trans ?_
          dsimp only [errUB]
          linarith [Real.exp_pos (- c1 * s n), Real.exp_pos (- cC * s n), Real.exp_pos (- (ε / 2) * s n)]
        · -- Interior case `L1 > 0`: use `superCBDist_avg_errProb`!
          refine (superCBDist_avg_errProb PU K W1 W2 (hM1 n) (hM2 n) (hKS n) (τ1 n) (τ2 n)).trans ?_
          have hα1 : α n ≤ α10 := hαle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
          have hα2 : α n ≤ α20 := hαle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
          have hαCKL1 : α n * CKL1 ≤ 1 / 2 := by
            have h1 : α n ≤ 1 / (2 * CKL1) := hαle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
            calc α n * CKL1 ≤ (1 / (2 * CKL1)) * CKL1 := mul_le_mul_of_nonneg_right h1 hCKL1_pos.le
              _ = 1 / 2 := by field_simp [hCKL1_pos.ne']
          have hαCKL2 : α n * CKL2 ≤ 1 / 2 := by
            have h1 : α n ≤ 1 / (2 * CKL2) := hαle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
            calc α n * CKL2 ≤ (1 / (2 * CKL2)) * CKL2 := mul_le_mul_of_nonneg_right h1 hCKL2_pos.le
              _ = 1 / 2 := by field_simp [hCKL2_pos.ne']
          obtain ⟨hbd1, hvar1⟩ := hB1_bds (α n) (hα_nn n) (hα_wt n hn) hα1
          obtain ⟨hbd2, hvar2⟩ := hB2_bds (α n) (hα_nn n) (hα_wt n hn) hα2
          obtain ⟨hbdC, hvarC⟩ := hBC_bds (α n) (hα_nn n) (hα_wt n hn)
          have hm2 := super_cloud_miss_bound π hπ W2 hstand.user2_absCont (hα_nn n) (hα_wt n hn)
            hn_pos hs_pos hnα hnsq rfl hε0 hM2b_pos hC2b_pos le_rfl
            (hKL2_ub (α n) (hα_nn n) (hα_wt n hn) hαCKL2) hkl2_bd hbd2 hvar2 hb2
          have hm1 := super_cloud_miss_bound π hπ W1 hstand.user1_absCont (hα_nn n) (hα_wt n hn)
            hn_pos hs_pos hnα hnsq rfl hε0 hM1b_pos hC1b_pos hB12
            (hKL1_ub (α n) (hα_nn n) (hα_wt n hn) hαCKL1) hkl1_bd hbd1 hvar1 hb1
          have hmSat := super_sat_miss_bound π hπ W1 hstand.user1_absCont (hα_nn n) (hα_wt n hn)
            hs_pos hnα hε0 hMCb_pos hCCb_pos hbdC hvarC hbC
          have hfa2 : (M2 n : ℝ) * Real.exp (- τ2 n) ≤ Real.exp (- (ε / 2) * s n) := by
            calc (M2 n : ℝ) * Real.exp (- τ2 n)
                = (M2 n : ℝ) * Real.exp (- (L2 - ε / 2) * s n) := by congr 2; dsimp only [τ2]; ring
              _ ≤ Real.exp (L2' * s n) * Real.exp (- (L2 - ε / 2) * s n) := mul_le_mul_of_nonneg_right hM2_le (Real.exp_pos _).le
              _ = Real.exp (- (ε / 2) * s n) := by rw [← Real.exp_add]; congr 1; dsimp only [L2']; ring
          have hfa1 : (M1 n : ℝ) * Real.exp (- τ1 n) ≤ Real.exp (- (ε / 2) * s n) := by
            calc (M1 n : ℝ) * Real.exp (- τ1 n)
                = (M1 n : ℝ) * Real.exp (- (L1 - ε / 2) * s n) := by congr 2; dsimp only [τ1]; ring
              _ ≤ Real.exp (L1' * s n) * Real.exp (- (L1 - ε / 2) * s n) := mul_le_mul_of_nonneg_right hM1_le (Real.exp_pos _).le
              _ = Real.exp (- (ε / 2) * s n) := by
                  rw [← Real.exp_add]; congr 1; dsimp only [L1']; rw [if_neg hL10]; ring
          dsimp only [errUB]; linarith
      -- 2) Expected resolvability `E[D(R_cb ‖ P_Z^n)] ≤ resUB n`
      have hE_res : (∑ cb : SuperCB (Option (Fin π.length)) X (n + 1) (M1 n) (M2 n) (KS n),
          (superCBDist PU K (n + 1) (M1 n) (M2 n) (KS n)).pmf cb *
            klNats ((superCBToDetCode PU K W1 W2 (hM1 n) (hM2 n) (hKS n) (τ1 n) (τ2 n) cb).toStoch.outputDist WZ)
              (Bridge.iidDist (outDist WZ PX) (n + 1))) ≤ resUB n := by
        let τZ : ℝ := (EFunc WZ x0 π + ε / 4) * s n
        let τU : ℝ := (CFunc WZ x0 π + ε / 4) * s n
        refine (superCBDist_jensen_resolvability PU K W1 W2 WZ (hM1 n) (hM2 n) (hKS n) (τ1 n) (τ2 n) τZ τU).trans ?_
        -- Bound the `log(1 + ... + ...)` term
        have hlog8_exp : (8 : ℝ) ≤ Real.exp ((ε / 4) * s n) := by
          calc (8 : ℝ) = Real.exp (Real.log 8) := (Real.exp_log (by norm_num)).symm
            _ ≤ Real.exp ((ε / 4) * s n) := Real.exp_le_exp.mpr hlog8
        have htermZ : Real.exp τZ / ((M1 n : ℝ) * (M2 n : ℝ) * (KS n : ℝ)) ≤ Real.exp (- (ε / 4) * s n) := by
          have hM1p : (0 : ℝ) < (M1 n : ℝ) := Nat.cast_pos.mpr (hM1 n)
          have hM2p : (0 : ℝ) < (M2 n : ℝ) := Nat.cast_pos.mpr (hM2 n)
          have hKSp : (0 : ℝ) < (KS n : ℝ) := Nat.cast_pos.mpr (hKS n)
          have hM12K_pos : (0 : ℝ) < (M1 n : ℝ) * (M2 n : ℝ) * (KS n : ℝ) := by positivity
          have hM12K_ge : Real.exp ((L1' + L2' + k) * s n) / 8 ≤ (M1 n : ℝ) * (M2 n : ℝ) * (KS n : ℝ) := by
            have h1 := mul_le_mul hM1_ge hM2_ge (by positivity) (by positivity)
            have h2 := mul_le_mul h1 hKS_ge (by positivity) (by positivity)
            refine le_trans ?_ h2
            rw [div_mul_div_comm, div_mul_div_comm, ← Real.exp_add, ← Real.exp_add]
            have : L1' * s n + L2' * s n + k * s n = (L1' + L2' + k) * s n := by ring
            rw [this]; norm_num
          have hL12_ge : EFunc WZ x0 π + 3 * ε / 4 ≤ L1' + L2' + k := by
            have hε_le : ε ≤ gapE / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
            dsimp only [L1', L2', gapE] at hε_le ⊢
            split_ifs with h <;> linarith
          rw [div_le_iff₀ hM12K_pos]
          calc Real.exp τZ
              = Real.exp (- (ε / 4) * s n) * Real.exp ((EFunc WZ x0 π + ε / 2) * s n) := by
                rw [← Real.exp_add]; congr 1; dsimp only [τZ]; ring
            _ ≤ Real.exp (- (ε / 4) * s n) * (Real.exp ((L1' + L2' + k) * s n) / 8) := by
                apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
                rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
                calc Real.exp ((EFunc WZ x0 π + ε / 2) * s n) * 8
                    ≤ Real.exp ((EFunc WZ x0 π + ε / 2) * s n) * Real.exp ((ε / 4) * s n) :=
                      mul_le_mul_of_nonneg_left hlog8_exp (Real.exp_pos _).le
                  _ = Real.exp ((EFunc WZ x0 π + 3 * ε / 4) * s n) := by rw [← Real.exp_add]; congr 1; ring
                  _ ≤ Real.exp ((L1' + L2' + k) * s n) := Real.exp_le_exp.mpr (by nlinarith)
            _ ≤ Real.exp (- (ε / 4) * s n) * ((M1 n : ℝ) * (M2 n : ℝ) * (KS n : ℝ)) :=
                mul_le_mul_of_nonneg_left hM12K_ge (Real.exp_pos _).le
        have htermU : ((M1 n : ℝ) - 1) / ((M1 n : ℝ) * (M2 n : ℝ) * (KS n : ℝ)) * Real.exp τU ≤
            Real.exp (- (ε / 4) * s n) := by
          have hcoef : ((M1 n : ℝ) - 1) / ((M1 n : ℝ) * (M2 n : ℝ) * (KS n : ℝ)) ≤
              1 / ((M2 n : ℝ) * (KS n : ℝ)) := by
            have hM1p : (0 : ℝ) < (M1 n : ℝ) := Nat.cast_pos.mpr (hM1 n)
            have hM2p : (0 : ℝ) < (M2 n : ℝ) := Nat.cast_pos.mpr (hM2 n)
            have hKSp : (0 : ℝ) < (KS n : ℝ) := Nat.cast_pos.mpr (hKS n)
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          have hM2K_ge : Real.exp ((L2' + k) * s n) / 8 ≤ (M2 n : ℝ) * (KS n : ℝ) := by
            have h1 := mul_le_mul hM2_ge hKS_ge (by positivity) (by positivity)
            refine le_trans ?_ h1
            rw [div_mul_div_comm, ← Real.exp_add]
            have : L2' * s n + k * s n = (L2' + k) * s n := by ring
            rw [this]
            have : Real.exp ((L2' + k) * s n) / 8 ≤ Real.exp ((L2' + k) * s n) / 4 := by
              have := Real.exp_pos ((L2' + k) * s n); linarith
            linarith
          have hL2k_ge : CFunc WZ x0 π + 3 * ε / 4 ≤ L2' + k := by
            have hε_le : ε ≤ gapC / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
            dsimp only [L2', gapC] at hε_le ⊢; linarith
          calc ((M1 n : ℝ) - 1) / ((M1 n : ℝ) * (M2 n : ℝ) * (KS n : ℝ)) * Real.exp τU
              ≤ (1 / ((M2 n : ℝ) * (KS n : ℝ))) * Real.exp τU := mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
            _ = Real.exp τU / ((M2 n : ℝ) * (KS n : ℝ)) := by ring
            _ ≤ Real.exp (- (ε / 4) * s n) := by
                have hM2p : (0 : ℝ) < (M2 n : ℝ) := Nat.cast_pos.mpr (hM2 n)
                have hKSp : (0 : ℝ) < (KS n : ℝ) := Nat.cast_pos.mpr (hKS n)
                rw [div_le_iff₀ (by positivity)]
                calc Real.exp τU
                    = Real.exp (- (ε / 4) * s n) * Real.exp ((CFunc WZ x0 π + ε / 2) * s n) := by
                      rw [← Real.exp_add]; congr 1; dsimp only [τU]; ring
                  _ ≤ Real.exp (- (ε / 4) * s n) * (Real.exp ((L2' + k) * s n) / 8) := by
                      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
                      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
                      calc Real.exp ((CFunc WZ x0 π + ε / 2) * s n) * 8
                          ≤ Real.exp ((CFunc WZ x0 π + ε / 2) * s n) * Real.exp ((ε / 4) * s n) :=
                            mul_le_mul_of_nonneg_left hlog8_exp (Real.exp_pos _).le
                        _ = Real.exp ((CFunc WZ x0 π + 3 * ε / 4) * s n) := by rw [← Real.exp_add]; congr 1; ring
                        _ ≤ Real.exp ((L2' + k) * s n) := Real.exp_le_exp.mpr (by nlinarith)
                  _ ≤ Real.exp (- (ε / 4) * s n) * ((M2 n : ℝ) * (KS n : ℝ)) :=
                      mul_le_mul_of_nonneg_left hM2K_ge (Real.exp_pos _).le
        have hlog_le : Real.log (1 + Real.exp τZ / ((M1 n : ℝ) * (M2 n : ℝ) * (KS n : ℝ)) +
            ((M1 n : ℝ) - 1) / ((M1 n : ℝ) * (M2 n : ℝ) * (KS n : ℝ)) * Real.exp τU) ≤
            Real.log (1 + Real.exp (- (ε / 4) * s n) + Real.exp (- (ε / 4) * s n)) := by
          apply Real.log_le_log _ (by linarith)
          have h1 : 0 ≤ Real.exp τZ / ((M1 n : ℝ) * (M2 n : ℝ) * (KS n : ℝ)) := by positivity
          have h2 : 0 ≤ ((M1 n : ℝ) - 1) / ((M1 n : ℝ) * (M2 n : ℝ) * (KS n : ℝ)) * Real.exp τU :=
            mul_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast (hM1 n))) (by positivity)) (Real.exp_pos _).le
          linarith
        -- Tail 1 (`infoDensN PX WZ x z > τZ`)
        have htailX : (∑ u : Fin (n + 1) → Option (Fin π.length), ∑ x : Fin (n + 1) → X, ∑ z : Fin (n + 1) → Z,
            (Bridge.iidDist PU (n + 1)).pmf u * (K.power (n + 1)).trans u x * (WZ.power (n + 1)).trans x z *
              (if τZ < infoDensN PX WZ x z then
                Real.log (1 + (WZ.power (n + 1)).trans x z / (Bridge.iidDist (outDist WZ PX) (n + 1)).pmf z) else 0)) ≤
            (((n + 1 : ℕ) : ℝ) * MXb + 1) * Real.exp (- cX * s n) := by
          -- Integrate out `u`: `∑ u, PU^n(u) K^n(x|u) = PX^n(x)`
          have hmargX : ∀ x : Fin (n + 1) → X,
              (∑ u : Fin (n + 1) → Option (Fin π.length), (Bridge.iidDist PU (n + 1)).pmf u * (K.power (n + 1)).trans u x) =
              (Bridge.iidDist PX (n + 1)).pmf x := fun x => by
            simp only [Bridge.iidDist, DMC.power]
            have h1 : ∀ u : Fin (n + 1) → Option (Fin π.length),
                (∏ i, PU.pmf (u i)) * (∏ i, K.trans (u i) (x i)) = ∏ i, PU.pmf (u i) * K.trans (u i) (x i) :=
              fun u => (Finset.prod_mul_distrib).symm
            simp_rw [h1, ← Fintype.prod_sum (fun (i : Fin (n + 1)) (a : Option (Fin π.length)) => PU.pmf a * K.trans a (x i))]
            exact Finset.prod_congr rfl fun i _ => by simp [PX, outDist_pmf]
          have hsum_x : (∑ u, ∑ x, ∑ z, (Bridge.iidDist PU (n + 1)).pmf u * (K.power (n + 1)).trans u x * (WZ.power (n + 1)).trans x z *
              (if τZ < infoDensN PX WZ x z then Real.log (1 + (WZ.power (n + 1)).trans x z / (Bridge.iidDist (outDist WZ PX) (n + 1)).pmf z) else 0)) =
              ∑ x, ∑ z, (Bridge.iidDist PX (n + 1)).pmf x * (WZ.power (n + 1)).trans x z *
                (if τZ < infoDensN PX WZ x z then Real.log (1 + (WZ.power (n + 1)).trans x z / (Bridge.iidDist (outDist WZ PX) (n + 1)).pmf z) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            simp_rw [← Finset.sum_mul, hmargX x]
          rw [hsum_x]
          have hαX : α n ≤ αX0 := hαle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          obtain ⟨hbdX, hvarX⟩ := hBX_bds (α n) (hα_nn n) (hα_wt n hn) hαX
          have hmeanX : (∑ p : X × Z, (WZ.joint PX).pmf p * infoDens PX WZ p.1 p.2) = miNats (WZ.joint PX) :=
            mean_infoDens_eq_miNats PX WZ
          have hmean_le : ((n + 1 : ℕ) : ℝ) * (∑ p : X × Z, (WZ.joint PX).pmf p * infoDens PX WZ p.1 p.2) ≤
              EFunc WZ x0 π * s n := by
            rw [hmeanX, profile_mi_x π hπ WZ hstand.warden_absCont (hα_nn n) (hα_wt n hn), mul_sub]
            have hkl_nn : 0 ≤ klNats (outDist WZ PX) (dmcRow WZ x0) :=
              klNats_nonneg _ _ (absCont_outDist_of_rows WZ x0 hstand.warden_absCont PX)
            have hE_eq : EFunc WZ x0 π = AFunc WZ x0 π := rfl
            rw [hE_eq, ← mul_assoc, hnα]; unfold AFunc dFunc; nlinarith
          exact super_resolv_tail_bound PX WZ (hα_nn n) hs_pos hε0 hMXb_pos hCXb_pos rfl hmean_le hbdX hvarX hbX
        -- Tail 2 (`infoDensN PU VZ u z > τU`)
        have htailU : (∑ u : Fin (n + 1) → Option (Fin π.length), ∑ x : Fin (n + 1) → X, ∑ z : Fin (n + 1) → Z,
            (Bridge.iidDist PU (n + 1)).pmf u * (K.power (n + 1)).trans u x * (WZ.power (n + 1)).trans x z *
              (if τU < infoDensN PU VZ u z then
                Real.log (1 + (VZ.power (n + 1)).trans u z / (Bridge.iidDist (outDist WZ PX) (n + 1)).pmf z) else 0)) ≤
            (((n + 1 : ℕ) : ℝ) * MUb + 1) * Real.exp (- cU * s n) := by
          have hPZ_eq : outDist VZ PU = outDist WZ PX := by
            apply probDist_ext; intro z
            simp only [outDist_pmf, VZ, PX, dmcComp, Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
          have hsum_u : (∑ u, ∑ x, ∑ z, (Bridge.iidDist PU (n + 1)).pmf u * (K.power (n + 1)).trans u x * (WZ.power (n + 1)).trans x z *
              (if τU < infoDensN PU VZ u z then Real.log (1 + (VZ.power (n + 1)).trans u z / (Bridge.iidDist (outDist WZ PX) (n + 1)).pmf z) else 0)) =
              ∑ u, ∑ z, (Bridge.iidDist PU (n + 1)).pmf u * (VZ.power (n + 1)).trans u z *
                (if τU < infoDensN PU VZ u z then Real.log (1 + (VZ.power (n + 1)).trans u z / (Bridge.iidDist (outDist VZ PU) (n + 1)).pmf z) else 0) := by
            rw [hPZ_eq]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            have h1 : (∑ x, (Bridge.iidDist PU (n + 1)).pmf u * (K.power (n + 1)).trans u x * (WZ.power (n + 1)).trans x z *
                (if τU < infoDensN PU VZ u z then Real.log (1 + (VZ.power (n + 1)).trans u z / (Bridge.iidDist (outDist WZ PX) (n + 1)).pmf z) else 0)) =
                (Bridge.iidDist PU (n + 1)).pmf u * (∑ x, (K.power (n + 1)).trans u x * (WZ.power (n + 1)).trans x z) *
                  (if τU < infoDensN PU VZ u z then Real.log (1 + (VZ.power (n + 1)).trans u z / (Bridge.iidDist (outDist WZ PX) (n + 1)).pmf z) else 0) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => by ring
            rw [h1, dmc_power_comp]
          rw [hsum_u]
          have hαU : α n ≤ αU0 := hαle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          obtain ⟨hbdU, hvarU⟩ := hBU_bds (α n) (hα_nn n) (hα_wt n hn) hαU
          have hmeanU : (∑ p : Option (Fin π.length) × Z, (VZ.joint PU).pmf p * infoDens PU VZ p.1 p.2) = miNats (VZ.joint PU) :=
            mean_infoDens_eq_miNats PU VZ
          have hmean_le : ((n + 1 : ℕ) : ℝ) * (∑ p : Option (Fin π.length) × Z, (VZ.joint PU).pmf p * infoDens PU VZ p.1 p.2) ≤
              CFunc WZ x0 π * s n := by
            rw [hmeanU, profile_mi_u π hπ WZ hstand.warden_absCont (hα_nn n) (hα_wt n hn), mul_sub]
            have hkl_nn : 0 ≤ klNats (outDist WZ PX) (dmcRow WZ x0) :=
              klNats_nonneg _ _ (absCont_outDist_of_rows WZ x0 hstand.warden_absCont PX)
            unfold CFunc; rw [← mul_assoc, hnα]; nlinarith
          exact super_resolv_tail_bound PU VZ (hα_nn n) hs_pos hε0 hMUb_pos hCUb_pos rfl hmean_le hbdU hvarU hbU
        dsimp only [resUB]; linarith
      -- 3) Total expected KL `≤ δ (1 - gapG / 2)` and simultaneous Markov selection!
      have hE_kl : (∑ cb : SuperCB (Option (Fin π.length)) X (n + 1) (M1 n) (M2 n) (KS n),
          (superCBDist PU K (n + 1) (M1 n) (M2 n) (KS n)).pmf cb *
            klNats ((superCBToDetCode PU K W1 W2 (hM1 n) (hM2 n) (hKS n) (τ1 n) (τ2 n) cb).toStoch.outputDist WZ)
              (Bridge.iidDist (dmcRow WZ x0) (n + 1))) ≤ δ * (1 - gapG / 2) := by
        rw [superCBDist_kl_decomp PU K W1 W2 WZ x0 hstand.warden_absCont (hM1 n) (hM2 n) (hKS n) (τ1 n) (τ2 n)]
        have hαCKLZ : α n * CKLZ ≤ 1 / 2 := by
          have h1 : α n ≤ 1 / (2 * CKLZ) := hαle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          calc α n * CKLZ ≤ (1 / (2 * CKLZ)) * CKLZ := mul_le_mul_of_nonneg_right h1 hCKLZ_pos.le
            _ = 1 / 2 := by field_simp [hCKLZ_pos.ne']
        have hklZ := hKLZ_ub (α n) (hα_nn n) (hα_wt n hn) hαCKLZ
        have hnklZ : ((n + 1 : ℕ) : ℝ) * klNats (outDist WZ PX) (dmcRow WZ x0) ≤
            (δ / 2) * (GForm WZ x0 (bVec π) + gapG) := by
          calc ((n + 1 : ℕ) : ℝ) * klNats (outDist WZ PX) (dmcRow WZ x0)
              ≤ ((n + 1 : ℕ) : ℝ) * ((α n) ^ 2 / 2 * GForm WZ x0 (bVec π) + (α n) ^ 3 * CKLZ) :=
                mul_le_mul_of_nonneg_left hklZ hn_pos.le
            _ = (δ / 2) * GForm WZ x0 (bVec π) + s n * (α n) ^ 2 * CKLZ := by
                have h1 : ((n + 1 : ℕ) : ℝ) * ((α n) ^ 2 / 2) = δ / 2 := by linarith
                have h2 : ((n + 1 : ℕ) : ℝ) * (α n) ^ 3 = s n * (α n) ^ 2 := by
                  calc ((n + 1 : ℕ) : ℝ) * (α n) ^ 3 = (((n + 1 : ℕ) : ℝ) * α n) * (α n) ^ 2 := by ring
                    _ = s n * (α n) ^ 2 := by rw [hnα]
                rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2]
            _ ≤ (δ / 2) * (GForm WZ x0 (bVec π) + gapG) := hklZ_bd
        dsimp only [gapG] at hnklZ hres_bd ⊢
        nlinarith [hE_res, hres_bd, hnklZ, hδ, hG]
      have hgap_lt1 : gapG / 2 < 1 := by
        have hG_nn : 0 ≤ GForm WZ x0 (bVec π) := by
          unfold GForm; refine Finset.sum_nonneg fun _ _ => ?_
          split_ifs with hz
          · exact le_rfl
          · exact div_nonneg (sq_nonneg _) (lt_of_not_ge hz).le
        dsimp only [gapG]; linarith
      obtain ⟨cb, hcb_kl, hcb_err⟩ := simultaneous_markov (superCBDist PU K (n + 1) (M1 n) (M2 n) (KS n))
        (fun cb => klNats ((superCBToDetCode PU K W1 W2 (hM1 n) (hM2 n) (hKS n) (τ1 n) (τ2 n) cb).toStoch.outputDist WZ)
          (Bridge.iidDist (dmcRow WZ x0) (n + 1)))
        (fun cb => (superCBToDetCode PU K W1 W2 (hM1 n) (hM2 n) (hKS n) (τ1 n) (τ2 n) cb).toStoch.errProb W1 W2)
        hδ hgapG_pos (by dsimp only [errUB]; positivity)
        (fun cb => klNats_nonneg _ _ (fun z hz => by
          simp only [StochBCCode.outputDist, outDist_pmf]
          refine Finset.sum_eq_zero fun x _ => ?_
          have h0 : (∏ i : Fin (n + 1), WZ.trans x0 (z i)) = 0 := hz
          obtain ⟨i0, _, hi0⟩ := Finset.prod_eq_zero_iff.mp h0
          have hp0 : (WZ.power (n + 1)).trans x z = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i0) (hstand.warden_absCont (x i0) (z i0) hi0)
          rw [hp0, mul_zero]))
        (fun cb => add_nonneg ((superCBToDetCode PU K W1 W2 (hM1 n) (hM2 n) (hKS n) (τ1 n) (τ2 n) cb).toStoch.err1_nonneg W1)
          ((superCBToDetCode PU K W1 W2 (hM1 n) (hM2 n) (hKS n) (τ1 n) (τ2 n) cb).toStoch.err2_nonneg W2))
        (by rw [mul_comm]; exact hE_kl) hE_err
      have hent_unif : entNats (@ProbDist.uniform (Fin (KS n)) _ ⟨⟨0, hKS n⟩⟩) ≤ Real.log (KS n : ℝ) := by
        rw [entNats_eq_sum]
        have hKSp : (0 : ℝ) < (KS n : ℝ) := Nat.cast_pos.mpr (hKS n)
        have hsum_eq : (∑ a : Fin (KS n),
            if (@ProbDist.uniform (Fin (KS n)) _ ⟨⟨0, hKS n⟩⟩).pmf a ≤ 0 then 0
            else - (@ProbDist.uniform (Fin (KS n)) _ ⟨⟨0, hKS n⟩⟩).pmf a *
                Real.log ((@ProbDist.uniform (Fin (KS n)) _ ⟨⟨0, hKS n⟩⟩).pmf a)) =
            ∑ _a : Fin (KS n), (1 / (KS n : ℝ)) * Real.log (KS n : ℝ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have hp : 0 < (@ProbDist.uniform (Fin (KS n)) _ ⟨⟨0, hKS n⟩⟩).pmf a := by
            simp only [ProbDist.uniform, Fintype.card_fin]; exact one_div_pos.mpr hKSp
          rw [if_neg (not_le.mpr hp)]
          simp only [ProbDist.uniform, Fintype.card_fin, one_div, Real.log_inv]; ring
        rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hKSp.ne']; exact le_rfl
      exact ⟨superCBToDetCode PU K W1 W2 (hM1 n) (hM2 n) (hKS n) (τ1 n) (τ2 n) cb,
        rfl, rfl, rfl, fun _ => ⟨hent_unif, hcb_err, hcb_kl⟩,
        fun h => absurd hn h⟩
    · -- `n < N0`: silent code with `M1 = M2 = KS = 1`
      have hlt : n < N0 := not_le.mp hn
      have hM1_1 : M1 n = 1 := by dsimp only [M1]; rw [if_pos (Or.inl hlt)]
      have hM2_1 : M2 n = 1 := by dsimp only [M2]; rw [if_pos hlt]
      have hKS_1 : KS n = 1 := by dsimp only [KS]; rw [if_pos (Or.inl hlt)]
      refine ⟨{ M1 := M1 n, M2 := M2 n, KS := KS n, hM1 := hM1 n, hM2 := hM2 n, hKS := hKS n,
                keyDist := pointMass ⟨0, hKS n⟩, encFun := fun _ _ => x0,
                dec1 := fun _ => ⟨0, hM1 n⟩, dec2 := fun _ => ⟨0, hM2 n⟩ }, rfl, rfl, rfl,
        fun h => absurd h hn, fun _ => ?_⟩
      have hout : ((DetBCCode.toStoch
          ({ M1 := M1 n, M2 := M2 n, KS := KS n, hM1 := hM1 n, hM2 := hM2 n, hKS := hKS n,
             keyDist := pointMass ⟨0, hKS n⟩, encFun := fun _ _ => x0,
             dec1 := fun _ => ⟨0, hM1 n⟩, dec2 := fun _ => ⟨0, hM2 n⟩ } : DetBCCode X Y1 Y2 (n + 1))).outputDist WZ) =
          Bridge.iidDist (dmcRow WZ x0) (n + 1) := by
        have hin : (DetBCCode.toStoch
            ({ M1 := M1 n, M2 := M2 n, KS := KS n, hM1 := hM1 n, hM2 := hM2 n, hKS := hKS n,
               keyDist := pointMass ⟨0, hKS n⟩, encFun := fun _ _ => x0,
               dec1 := fun _ => ⟨0, hM1 n⟩, dec2 := fun _ => ⟨0, hM2 n⟩ } : DetBCCode X Y1 Y2 (n + 1))).inputDist =
            pointMass (fun _ : Fin (n + 1) => x0) := by
          apply probDist_ext; intro x
          rw [StochBCCode.inputDist, outDist_pmf]
          simp only [DetBCCode.toStoch, detEncKernel, pointMass]
          by_cases hx : x = fun _ => x0
          · simp only [hx, ↓reduceIte, mul_one]; exact ProbDist.sum_one _
          · simp [hx]
        rw [StochBCCode.outputDist, hin, outDist_pointMass]
        apply probDist_ext; intro z; rfl
      rw [hout, klNats_self]; exact hδ.le
  choose codes hcodes using hexists
  refine ⟨(L1', L2'), ⟨hL1'_nn, hL2'_pos.le, codes, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro hk0 n; rw [(hcodes n).2.2.1]; dsimp only [KS]; rw [if_pos (Or.inr hk0)]
  · intro η hη
    filter_upwards [Filter.eventually_ge_atTop N0] with n hn
    have hent : entNats (codes n).keyDist ≤ Real.log (KS n : ℝ) := ((hcodes n).2.2.2.1 hn).1
    have hKS_le : (KS n : ℝ) ≤ Real.exp (k * s n) := by
      dsimp only [KS]; split_ifs
      · exact Real.one_le_exp (mul_nonneg hk (Real.sqrt_nonneg _))
      · exact Nat.floor_le (Real.exp_pos _).le
    have hlog : Real.log (KS n : ℝ) ≤ k * s n := by
      calc Real.log (KS n : ℝ) ≤ Real.log (Real.exp (k * s n)) := Real.log_le_log (Nat.cast_pos.mpr (hKS n)) hKS_le
        _ = k * s n := Real.log_exp _
    nlinarith [Real.sqrt_nonneg (((n + 1 : ℕ) : ℝ) * δ)]
  · have htop : Tendsto (fun n => (4 / gapG) * errUB n) atTop (𝓝 0) := by
      simpa using herrUB_zero.const_mul (4 / gapG)
    refine squeeze_zero' ?_ ?_ htop
    · exact Filter.Eventually.of_forall fun n =>
        add_nonneg ((codes n).toStoch.err1_nonneg W1) ((codes n).toStoch.err2_nonneg W2)
    · filter_upwards [Filter.eventually_ge_atTop N0] with n hn
      exact ((hcodes n).2.2.2.1 hn).2.1
  · intro n
    by_cases hn : n ≥ N0
    · exact ((hcodes n).2.2.2.1 hn).2.2
    · exact (hcodes n).2.2.2.2 hn
  · intro η hη
    have hev_log2 : ∀ᶠ n : ℕ in atTop, Real.log 2 ≤ η * s n :=
      (hs_top.const_mul_atTop hη).eventually (Filter.eventually_ge_atTop (Real.log 2))
    filter_upwards [Filter.eventually_ge_atTop N0, hev_log2] with n hn hlog2
    rw [(hcodes n).1]
    by_cases hL10 : L1 = 0
    · have hM1_1 : M1 n = 1 := by dsimp only [M1]; rw [if_pos (Or.inr hL10)]
      have hL1'_0 : L1' = 0 := by dsimp only [L1']; rw [if_pos hL10]
      rw [hM1_1, hL1'_0, Nat.cast_one, Real.log_one]; nlinarith [Real.sqrt_nonneg (((n + 1 : ℕ) : ℝ) * δ)]
    · have hM1_ge : Real.exp (L1' * s n) / 2 ≤ (M1 n : ℝ) := by
        dsimp only [M1]; rw [if_neg (not_or.mpr ⟨not_lt.mpr hn, hL10⟩)]
        rcases (hN0 n hn).2.2.1 with h0 | h2
        · exact absurd h0 hL10
        · linarith [Nat.lt_floor_add_one (Real.exp (L1' * s n))]
      calc (L1' - η) * s n ≤ L1' * s n - Real.log 2 := by linarith
        _ = Real.log (Real.exp (L1' * s n) / 2) := by rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp]
        _ ≤ Real.log (M1 n : ℝ) := Real.log_le_log (by positivity) hM1_ge
  · intro η hη
    have hev_log2 : ∀ᶠ n : ℕ in atTop, Real.log 2 ≤ η * s n :=
      (hs_top.const_mul_atTop hη).eventually (Filter.eventually_ge_atTop (Real.log 2))
    filter_upwards [Filter.eventually_ge_atTop N0, hev_log2] with n hn hlog2
    rw [(hcodes n).2.1]
    have hM2_ge : Real.exp (L2' * s n) / 2 ≤ (M2 n : ℝ) := by
      dsimp only [M2]; rw [if_neg (not_lt.mpr hn)]; linarith [Nat.lt_floor_add_one (Real.exp (L2' * s n)), (hN0 n hn).2.1]
    calc (L2' - η) * s n ≤ L2' * s n - Real.log 2 := by linarith
      _ = Real.log (Real.exp (L2' * s n) / 2) := by rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp]
      _ ≤ Real.log (M2 n : ℝ) := Real.log_le_log (by positivity) hM2_ge
  · rw [Prod.dist_eq]
    have hεr : ε ≤ r / 2 := min_le_left _ _
    have hd1 : dist L1' L1 < r := by
      dsimp only [L1']; split_ifs with h
      · rw [h, dist_self]; exact hr
      · rw [Real.dist_eq, show L1 - ε - L1 = -ε by ring, abs_neg, abs_of_pos hε0]; linarith
    have hd2 : dist L2' L2 < r := by
      dsimp only [L2']; rw [Real.dist_eq, show L2 - ε - L2 = -ε by ring, abs_neg, abs_of_pos hε0]; linarith
    exact max_lt (dist_comm L1 L1' ▸ hd1) (dist_comm L2 L2' ▸ hd2)

end Theorem2

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
