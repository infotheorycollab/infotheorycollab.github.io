import InfoTheory.Known.Channels
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.DegradedPart2a
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.DominatingSupport
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.RmBoundedMono
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.ParallelBinning
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.RefinedSource
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.BinningClosure

/-!
# Theorem 5 (Part 2b): Negative-`w₀` `RmBounded` Transfer, Class I', and Class I `Rm P 1`/`S1 P`

Establishes:
1. `RmBounded_neg_w0_dominating`: lifts `w₀ = 0` attainment in `RmBounded P m B` to `w₀ < 0`
   via `kSourceSupport_neg_w0_dominating` and `binningClamp_mem_RmBounded`.
2. Uses `degraded_dominates`: `W_{j₂} = compChannel W_{j₁} D` implies
   `v j₂.succ - H(Y_{j₂}|X) ≤ v j₁.succ - H(Y_{j₁}|X)` on `kSourceRegion P`.
3. **Theorem 5(b), Class I'** (`partially_degraded_classI_prime`):
   Under ONLY `LessNoisy W_1 W_2`, for `w 2 ≥ 0, w 1 ≤ 0, w 3 ≤ 0` and arbitrary `w 0`,
   `s_P(w)` is attained in `RmBounded P 2 ((|X| + 1)^2)`.
4. **Theorem 5(b), final assertion** (`partially_degraded_classI_R1`):
   Under ONLY `LessNoisy W_1 W_2`, for `w 0 ≤ 0, 0 ≤ w 1 ≤ -w 2, w 3 ≤ 0`,
   `s_P(w)` is attained in `RmBounded P 1 (|X| + 1)` (and in `S1 P` when `w 0 = 0`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-- A channel equal to a degraded composition inherits the less-noisy order. -/
theorem degraded_eq_implies_lessNoisy {X B C : Type} [Fintype X] [Fintype B] [Fintype C]
    (WB : Channel X B) (WC : Channel X C) (D : Channel B C) (h : WC = compChannel WB D) :
    LessNoisy WB WC := by
  rw [h]
  exact degraded_implies_lessNoisy WB D

/-- The input identity channel dominates every observation channel in the less-noisy order. -/
theorem identityChannel_lessNoisy {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (W : Channel X Y) : LessNoisy (detChannel (id : X → X)) W := by
  classical
  apply degraded_eq_implies_lessNoisy _ _ W
  funext x
  apply ProbDist.ext_pmf
  funext y
  dsimp only [compChannel, pushforward, jointOfChannel, ProbDist.snd, detChannel, pointMass]
  rw [Finset.sum_eq_single x]
  · simp
  · intro x' _ hne
    simp [hne]
  · simp

/-- The nonpositive-output orthants in Theorem 5(b) use the input as a separator. -/
theorem nonpositiveOutput_support_envelope {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (w : Fin (m + 1) → ℝ)
    (h : ∀ j : Fin m, w j.succ ≤ 0) :
    kSourceSupport P w = concaveEnvelope (linearEntropyObj P w) P.fst ∧
    kSourceSupport P w = sSup { val : ℝ | ∃ v ∈ S1 P, val = dot w v } ∧
    ∃ (U : Type) (_ : Fintype U) (Q : Channel X U),
      Fintype.card U ≤ Fintype.card X + 1 ∧
      dot w (singleAuxPoint P Q) = kSourceSupport P w :=
  lessNoisy_separator_envelope_exact P w (detChannel (id : X → X))
    (fun _ => by intro PX U _ Q; exact le_rfl)
    (fun j _ => identityChannel_lessNoisy (sourceChannel P j))
    (fun j hj => (not_lt_of_ge (h j) hj).elim)

/-- Channel degradation implies dominance of the entropy gains on the entire closed region. -/
lemma degraded_dominates {k : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin k, Y j))) {j₁ j₂ : Fin k}
    (D : Channel (Y j₁) (Y j₂))
    (hdeg : sourceChannel P j₂ = compChannel (sourceChannel P j₁) D) :
    ∀ v ∈ kSourceRegion P,
      v j₂.succ - sourceHYGivenX P j₂ ≤ v j₁.succ - sourceHYGivenX P j₁ :=
  degraded_marginal_dominates P D (by rw [sourceChannel_joint, hdeg])

/-- Every point of `Rm P m` lies in `kSourceRegion P`. -/
lemma Rm_subset_kSourceRegion {k : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin k, Y j))) (m : ℕ) :
    Rm P m ⊆ kSourceRegion P :=
  (subset_convexHull ℝ _).trans (convexHull_Rm_subset_kSourceRegion P m)

/-- Increasing the allowed alphabet size preserves every bounded chain point. -/
lemma RmBounded_mono_cap {k : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin k, Y j))) {m B B' : ℕ} (hB : B ≤ B') :
    RmBounded P m B ⊆ RmBounded P m B' := by
  rintro _ ⟨C, c, hcard, hcost, rfl⟩
  exact ⟨C, c, fun j => (hcard j).trans hB, hcost, rfl⟩

/-- Extra constant stages preserve every finite nested-binning point. -/
lemma Rm_mono_stages {k : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin k, Y j))) {m M : ℕ} (hm : m ≤ M) :
    Rm P m ⊆ Rm P M := by
  classical
  rintro _ ⟨C, c, hc, rfl⟩
  let a (j : Fin m) := Fintype.card (C.U j)
  let B := 1 + Finset.univ.sup a
  have hB : 1 ≤ B := Nat.le_add_right _ _
  have hcard (j : Fin m) : Fintype.card (C.U j) ≤ B :=
    (Finset.le_sup (f := a) (Finset.mem_univ j)).trans (Nat.le_add_left _ _)
  obtain ⟨D, d, _, hd, hEq⟩ :=
    RmBounded_mono_stages P hm hB ⟨C, c, hcard, hc, rfl⟩
  exact ⟨D, d, hd, hEq⟩

/-! ### 1. Lifting `w₀ = 0` `RmBounded` Attainment to `w₀ < 0` -/

/-- If `vStar ∈ RmBounded P m B` attains `s_P(0, w_out - a₀ e_{jStar})` and `jStar` dominates
    all positive-weight outputs on `kSourceRegion P`, then `binningClamp P vStar t ∈ RmBounded P m B`
    attains `s_P(-a₀, w_out)`. -/
lemma RmBounded_neg_w0_dominating {k : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin k, Y j))) {m B : ℕ}
    {a₀ : ℝ} (ha₀ : 0 < a₀) (w_out : Fin k → ℝ) (jStar : Fin k)
    (hjStar : 0 < w_out jStar)
    (hdom : ∀ v ∈ kSourceRegion P, ∀ j : Fin k, 0 < w_out j →
      v j.succ - sourceHYGivenX P j ≤ v jStar.succ - sourceHYGivenX P jStar)
    {vStar : Fin (k + 1) → ℝ} (hvStar_mem : vStar ∈ RmBounded P m B)
    (hvStar_att : dot (Fin.cases 0 (w_out - Pi.single jStar a₀)) vStar =
      kSourceSupport P (Fin.cases 0 (w_out - Pi.single jStar a₀))) :
    ∃ v ∈ RmBounded P m B, dot (Fin.cases (-a₀) w_out) v = kSourceSupport P (Fin.cases (-a₀) w_out) := by
  have hvStar_R : vStar ∈ kSourceRegion P := by
    rcases hvStar_mem with ⟨C, c, _, hfeas, rfl⟩
    exact Rm_subset_kSourceRegion P m ⟨C, c, hfeas, rfl⟩
  have hb := kSourceRegion_universal_bounds P hvStar_R
  let t : ℝ := vStar jStar.succ - sourceHYGivenX P jStar
  have ht0 : 0 ≤ t := by linarith [(hb.2.1 jStar).1]
  have htv : t ≤ vStar 0 := by linarith [hb.2.2.1 jStar]
  have hcl_mem : binningClamp P t vStar ∈ RmBounded P m B :=
    binningClamp_mem_RmBounded P hvStar_mem ht0 htv
  have hcl_R : binningClamp P t vStar ∈ kSourceRegion P := by
    rcases hcl_mem with ⟨C, c, _, hfeas, hEq⟩
    exact Rm_subset_kSourceRegion P m ⟨C, c, hfeas, hEq⟩
  refine ⟨binningClamp P t vStar, hcl_mem, le_antisymm (dot_le_kSourceSupport P _ hcl_R) ?_⟩
  rw [kSourceSupport_neg_w0_dominating P ha₀ w_out jStar hjStar hdom, ← hvStar_att]
  unfold dot; rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [binningClamp, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, Pi.sub_apply]
  have hsub : ∑ j : Fin k, (w_out j - (Pi.single jStar a₀ : Fin k → ℝ) j) * vStar j.succ =
      ∑ j : Fin k, w_out j * vStar j.succ - a₀ * vStar jStar.succ := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]; congr 1
    rw [Finset.sum_eq_single jStar]
    · simp [Pi.single_apply]
    · intro j _ hne; simp [Pi.single_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_le : ∑ j : Fin k, w_out j * vStar j.succ ≤
      ∑ j : Fin k, w_out j * min (vStar j.succ) (sourceHYGivenX P j + t) := by
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : 0 < w_out j
    · have hdj := hdom vStar hvStar_R j hj
      rw [min_eq_left (by dsimp only [t]; linarith)]
    · exact mul_le_mul_of_nonpos_left (min_le_left _ _) (not_lt.mp hj)
  dsimp only [t]; linarith

/-! ### 2. Theorem 5(b), Class I' (`w₂ ≥ 0, w₁ ≤ 0, w₃ ≤ 0`, only `Y₂ ⪰_ln Y₃`) -/

/-- Conditioning on the input and then applying the entropy chain rule bounds each auxiliary output entropy. -/
lemma condEntropy_le_add_given_X_single {k : ℕ} {X U : Type} {Y : Fin k → Type}
    [Fintype X] [Fintype U] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin k, Y j))) (Q : Channel X U) (j : Fin k) :
    condEntropy ((coupleAux P Q).map (fun t => (t.2.2 j, t.1))) ≤
      sourceHYGivenX P j + condEntropy ((coupleAux P Q).map (fun t => (t.2.1, t.1))) := by
  let J := coupleAux P Q
  have hdiff := condEntropy_diff_eq_conditioned_diff (J.map (fun t => (t.2.2 j, t.2.1, t.1)))
  simp only [InfoTheory.Bridge.map_comp_eq] at hdiff
  change condEntropy (J.map (fun t => (t.2.2 j, t.1))) - condEntropy (J.map (fun t => (t.2.1, t.1))) =
    condEntropy (J.map (fun t => (t.2.2 j, (t.2.1, t.1)))) -
      condEntropy (J.map (fun t => (t.2.1, (t.2.2 j, t.1)))) at hdiff
  have hdrop := condEntropy_le_map_right (J.map (fun t => (t.2.2 j, (t.2.1, t.1)))) Prod.fst
  rw [InfoTheory.Bridge.map_comp_eq] at hdrop
  change condEntropy (J.map (fun t => (t.2.2 j, (t.2.1, t.1)))) ≤
    condEntropy (J.map (fun t => (t.2.2 j, t.2.1))) at hdrop
  have hm : J.map (fun t => (t.2.2 j, t.2.1)) = P.map (fun t => (t.2 j, t.1)) := by
    rw [← coupleAux_marg P Q, InfoTheory.Bridge.map_comp_eq]
    rfl
  rw [hm] at hdrop
  change _ ≤ sourceHYGivenX P j at hdrop
  change condEntropy (J.map (fun t => (t.2.2 j, t.1))) ≤
    sourceHYGivenX P j + condEntropy (J.map (fun t => (t.2.1, t.1)))
  linarith only [hdiff, hdrop, condEntropy_nonneg (J.map (fun t => (t.2.1, (t.2.2 j, t.1))))]

/-- Helper: `S1 P` point `singleAuxPoint P Q` with `|U| ≤ B` lies in `RmBounded P 1 B`. -/
lemma singleAuxPoint_mem_RmBounded1 {k : ℕ} {X U : Type} {Y : Fin k → Type}
    [Fintype X] [Fintype U] [Nonempty U] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin k, Y j))) (Q : Channel X U)
    {B : ℕ} (hcard : Fintype.card U ≤ B) :
    singleAuxPoint P Q ∈ RmBounded P 1 B := by
  classical
  obtain ⟨μ, q, havg, hHX, hHY⟩ := source_posterior_decomp P Q
  obtain ⟨C, hcardC, hHX_C, hHY_C⟩ := mixture_to_NestedChain1 P μ q (fun x => (havg x).symm)
  have hMarg : C.joint.map Prod.snd = P := C.margXY
  let c : Fin 3 → ℝ := ![0, 0, condEntropy ((coupleAux P Q).map (fun t => (t.2.1, t.1)))]
  have hstep1 : C.stageStepInfo 1 = condEntropy ((coupleAux P Q).map (fun t => (t.2.1, t.1))) := by
    unfold NestedChain.stageStepInfo
    rw [condMutualInfo_eq_condEntropy_sub', InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
    have h1 : condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 1 t))) =
        condEntropy ((coupleAux P Q).map (fun t => (t.2.1, t.1))) := hHX_C.trans hHX.symm
    have h2 : condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t)))) = 0 := by
      apply le_antisymm _ (condEntropy_nonneg _)
      have hle := InfoTheory.Bridge.condEntropy_le_map_right
        (C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t)))) Prod.fst
      rw [InfoTheory.Bridge.map_comp_eq] at hle
      let eX : C.stageType 2 ≃ X := Equiv.cast (by unfold NestedChain.stageType; simp)
      have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.1, C.stageVal 2 t))) (Equiv.refl _) eX
      rw [InfoTheory.Bridge.map_comp_eq] at h
      have hm : C.joint.map ((fun p => ((Equiv.refl _) p.1, eX p.2)) ∘ fun t => (t.2.1, C.stageVal 2 t)) = P.fst.map (fun x => (x, x)) := by
        trans ((C.joint.map Prod.snd).map Prod.fst).map (fun x => (x, x))
        · rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
          congr 1
        · rw [hMarg, ← fst_eq_map]
      rw [hm, condEntropy_self_eq_zero] at h
      change _ ≤ condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 2 t))) at hle
      exact hle.trans h.ge
    change condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 1 t))) -
      condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t)))) = _
    rw [h1, h2, sub_zero]
  have hfeas : C.FeasibleCosts c := by
    refine ⟨rfl, fun s => ?_⟩
    fin_cases s
    · change 0 ≤ c 1 - c 0 ∧ c 1 - c 0 ≤ C.stageStepInfo 0
      simp only [c, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, sub_zero]
      exact ⟨le_rfl, InfoTheory.Bridge.condMutualInfo_nonneg _⟩
    · change 0 ≤ c 2 - c 1 ∧ c 2 - c 1 ≤ C.stageStepInfo 1
      rw [hstep1]; simp only [c, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons, sub_zero]
      exact ⟨condEntropy_nonneg _, le_rfl⟩
  refine ⟨C, c, fun s => by fin_cases s; exact hcardC.le.trans hcard, hfeas, ?_⟩
  funext i; refine Fin.cases rfl (fun j => ?_) i
  symm
  change (Finset.univ.inf' Finset.univ_nonempty fun s : Fin 3 =>
    condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal s t))) + c s) =
    condEntropy ((coupleAux P Q).map (fun t => (t.2.2 j, t.1)))
  have h1 : condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 1 t))) =
      condEntropy ((coupleAux P Q).map (fun t => (t.2.2 j, t.1))) := (hHY_C j).trans (hHY j).symm
  apply le_antisymm
  · exact le_trans (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 3))) (le_of_eq (by rw [h1]; simp [c]))
  · rw [Finset.le_inf'_iff]; intro s _; fin_cases s
    · change _ ≤ condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 0 t))) + c 0
      let e0 : C.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
      have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.2 j, C.stageVal 0 t))) (Equiv.refl _) e0
      rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h
      rw [← h]; simp only [c, Matrix.cons_val_zero, add_zero]
      have hm : C.joint.map (fun t => t.2.2 j) = P.map (fun t => t.2 j) := by
        trans (C.joint.map Prod.snd).map (fun t => t.2 j)
        · rw [InfoTheory.Bridge.map_comp_eq] <;> rfl
        · rw [hMarg]
      change condEntropy ((coupleAux P Q).map (fun t => (t.2.2 j, t.1))) ≤ shannonEntropy (C.joint.map (fun t => t.2.2 j))
      rw [hm]
      have hle := condEntropy_le_shannonEntropy ((coupleAux P Q).map (fun t => (t.2.2 j, t.1)))
      have hfst : ((coupleAux P Q).map (fun t => (t.2.2 j, t.1))).fst = P.map (fun t => t.2 j) := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
        have := congrArg (fun d => d.map (fun t : X × (∀ l : Fin k, Y l) => t.2 j)) (coupleAux_marg P Q)
        rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
      rwa [hfst] at hle
    · change _ ≤ condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 1 t))) + c 1
      rw [h1]; simp [c]
    · change _ ≤ condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 2 t))) + c 2
      simp only [c, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
      have h2 : condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 2 t))) = sourceHYGivenX P j := by
        let eX : C.stageType 2 ≃ X := Equiv.cast (by unfold NestedChain.stageType; simp)
        have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.2 j, C.stageVal 2 t))) (Equiv.refl _) eX
        rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
        have hm : C.joint.map ((fun p => ((Equiv.refl _) p.1, eX p.2)) ∘ fun t => (t.2.2 j, C.stageVal 2 t)) = P.map (fun t => (t.2 j, t.1)) := by
          trans (C.joint.map Prod.snd).map (fun t => (t.2 j, t.1))
          · rw [InfoTheory.Bridge.map_comp_eq]
            congr 1
          · rw [hMarg]
        rw [hm]; rfl
      rw [h2]
      -- H(Y_j | U) ≤ H(Y_j | X) + H(X | U) by subadditivity + Markovity U - X - Y_j!
      exact condEntropy_le_add_given_X_single P Q j

/-! ### 3. Shared Multi-Letter Converse Helpers (Kernel Factorization, Extended `(DPI-diff)`, Nested Envelope) -/


/-- The unbinned one-auxiliary hull is contained in the one-stage hull. -/
lemma S1_subset_convexHull_Rm1 {k : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin k, Y j))) :
    S1 P ⊆ convexHull ℝ (Rm P 1) := by
  classical
  unfold S1
  apply convexHull_mono
  rintro _ ⟨U, hU, Q, rfl⟩
  letI : Fintype U := hU
  haveI : Nonempty U := probDist_nonempty (Q ((Classical.choice (probDist_nonempty P)).1))
  obtain ⟨C, c, _, hc, hEq⟩ := singleAuxPoint_mem_RmBounded1 P Q le_rfl
  exact ⟨C, c, hc, hEq⟩


/-- For `P : ProbDist (α × β)` with `P(a, b) = P.fst(a) * (W a)(b)`,
    `shannonEntropy P = shannonEntropy P.fst + ∑ a, P.fst.pmf a * shannonEntropy (W a)`. -/
lemma shannonEntropy_eq_add_kernel {α β : Type} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) (W : α → ProbDist β)
    (hfac : ∀ a b, P.pmf (a, b) = P.fst.pmf a * (W a).pmf b) :
    shannonEntropy P = shannonEntropy P.fst + ∑ a : α, P.fst.pmf a * shannonEntropy (W a) := by
  let D : DMC α β :=
    { trans := fun a b => (W a).pmf b
      nonneg := fun a b => (W a).nonneg b
      sum_one := fun a => (W a).sum_one }
  have hJ : P = D.joint P.fst := by
    apply ProbDist.ext_pmf
    funext ⟨a, b⟩
    exact hfac a b
  calc shannonEntropy P = shannonEntropy (D.joint P.fst) := congrArg shannonEntropy hJ
    _ = _ := InfoTheory.Known.shannonEntropy_joint D P.fst

/-- If `Q : ProbDist (A × E × C)` factors as `Q(a, e, c) = Q_{AC}(a, c) * (K c)(e)`, then
    `H(A | E, C) = H(A | C)`. -/
lemma condEntropy_eq_of_kernel_factor {A E C : Type} [Fintype A] [Fintype E] [Fintype C]
    (Q : ProbDist (A × E × C)) (K : C → ProbDist E)
    (hfac : ∀ a e c, Q.pmf (a, e, c) = (Q.map (fun t => (t.1, t.2.2))).pmf (a, c) * (K c).pmf e) :
    condEntropy (Q.map (fun t => (t.1, (t.2.1, t.2.2)))) =
      condEntropy (Q.map (fun t => (t.1, t.2.2))) := by
  let Q_AC := Q.map (fun t => (t.1, t.2.2))
  have hzero := condMutualInfo_eq_zero_of_factor Q
    (fun a c => Q_AC.pmf (a, c)) (fun c e => (K c).pmf e)
    (fun a c => Q_AC.nonneg (a, c)) (fun c e => (K c).nonneg e) hfac
  rw [condMutualInfo_eq_condEntropy_sub'] at hzero
  change condEntropy (Q.map (fun t => (t.1, t.2.2))) -
    condEntropy (Q.map (fun t => (t.1, (t.2.1, t.2.2)))) = 0 at hzero
  exact (sub_eq_zero.mp hzero).symm

/-- If `Q : ProbDist (B × V × A)` factors as `Q(b, v, a) = Q_{VA}(v, a) * (W a)(b)`, then
    `H(B | A, V) = ∑ a, Q_A(a) * H(W a)`. -/
lemma condEntropy_eq_channel_of_factor {B V A : Type} [Fintype B] [Fintype V] [Fintype A]
    (Q : ProbDist (B × V × A)) (W : Channel A B)
    (hfac : ∀ b v a, Q.pmf (b, v, a) = (Q.map (fun t => (t.2.1, t.2.2))).pmf (v, a) * (W a).pmf b) :
    condEntropy (Q.map (fun t => (t.1, (t.2.2, t.2.1)))) =
      ∑ a : A, (Q.map (fun t => t.2.2)).pmf a * shannonEntropy (W a) := by
  let R := Q.map (fun t => ((t.2.2, t.2.1), t.1))
  have hR_ent : shannonEntropy (Q.map (fun t => (t.1, (t.2.2, t.2.1)))) = shannonEntropy R := by
    have := InfoTheory.Bridge.shannonEntropy_map_injective R (f := fun p => (p.2, p.1))
      (fun x y h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
  have hR_fst : R.fst = (Q.map (fun t => (t.1, (t.2.2, t.2.1)))).snd := by
    rw [fst_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
  have hR_fac : ∀ av b, R.pmf (av, b) = R.fst.pmf av * (W av.1).pmf b := fun ⟨a, v⟩ b => by
    have hRpmf : R.pmf ((a, v), b) = Q.pmf (b, v, a) := by
      dsimp only [R, ProbDist.map]; rw [Finset.sum_eq_single (b, v, a)]
      · simp
      · intro t _ hne; rw [if_neg]; intro heq
        exact hne (Prod.ext (Prod.mk.inj heq).2 (Prod.ext (Prod.mk.inj (Prod.mk.inj heq).1).2
          (Prod.mk.inj (Prod.mk.inj heq).1).1))
      · intro h; exact absurd (Finset.mem_univ _) h
    have hfst_pmf : R.fst.pmf (a, v) = (Q.map (fun t => (t.2.1, t.2.2))).pmf (v, a) := by
      rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
      dsimp only [ProbDist.map, Function.comp_apply]; refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h : (t.2.2, t.2.1) = (a, v)
      · have h' : (t.2.1, t.2.2) = (v, a) := Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
        rw [if_pos h, if_pos h']
      · have h' : (t.2.1, t.2.2) ≠ (v, a) := fun hc => h (Prod.ext (Prod.mk.inj hc).2 (Prod.mk.inj hc).1)
        rw [if_neg h, if_neg h']
    rw [hRpmf, hfst_pmf, hfac b v a]
  unfold condEntropy
  rw [hR_ent, shannonEntropy_eq_add_kernel R (fun av => W av.1) hR_fac, ← hR_fst, add_sub_cancel_left]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only []
  rw [← Finset.sum_mul]; congr 1
  have hA : R.fst.fst = Q.map (fun t => t.2.2) := by
    rw [fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
  exact congrArg (fun d => d.pmf a) hA

/-- **Extended Degraded Difference Inequality (`(DPI-diff)` with side history `E_i`)**:
    Generalizes `degraded_diff_le` to allow an auxiliary `E_i` conditionally independent of
    `A_i` given `(F, A_{<i}, B^n)`. -/
theorem degraded_diff_le_ext {Ω F A B : Type} [Fintype Ω] [Fintype F] [Fintype A] [Fintype B] {n : ℕ}
    (P : ProbDist Ω) (P₀ : ProbDist (A × B))
    (fFun : Ω → F) (aFun : Ω → Fin n → A) (bFun : Ω → Fin n → B)
    (hB_given_AF : condEntropy (P.map (fun ω => (bFun ω, (aFun ω, fFun ω)))) =
      (n : ℝ) * condEntropy (P₀.map Prod.swap))
    (E V : Fin n → Type) [∀ i, Fintype (E i)] [∀ i, Fintype (V i)]
    (eFun : ∀ i : Fin n, Ω → E i) (vFun : ∀ i : Fin n, Ω → V i)
    (hE_indep : ∀ i : Fin n,
      condEntropy (P.map (fun ω => (aFun ω i, (eFun i ω, (InfoTheory.Bridge.prefixVec i (aFun ω), (bFun ω, fFun ω)))))) =
      condEntropy (P.map (fun ω => (aFun ω i, (InfoTheory.Bridge.prefixVec i (aFun ω), (bFun ω, fFun ω))))))
    (hV_det : ∀ i : Fin n, ∃ g : (E i × (Fin i.1 → A) × (Fin n → B) × F) → V i,
      ∀ ω, vFun i ω = g (eFun i ω, InfoTheory.Bridge.prefixVec i (aFun ω), bFun ω, fFun ω))
    (hV_markov : ∀ i : Fin n,
      condEntropy (P.map (fun ω => (bFun ω i, (aFun ω i, vFun i ω)))) =
        condEntropy (P₀.map Prod.swap)) :
    condEntropy (P.map (fun ω => (aFun ω, fFun ω))) - condEntropy (P.map (fun ω => (bFun ω, fFun ω))) ≤
      ∑ i : Fin n, (condEntropy (P.map (fun ω => (aFun ω i, vFun i ω))) -
        condEntropy (P.map (fun ω => (bFun ω i, vFun i ω)))) := by
  have h1 := condEntropy_sub_eq_cond_sub (P.map (fun ω => (aFun ω, bFun ω, fFun ω)))
  rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq,
    InfoTheory.Bridge.map_comp_eq] at h1
  change condEntropy (P.map (fun ω => (aFun ω, fFun ω))) - condEntropy (P.map (fun ω => (bFun ω, fFun ω))) =
    condEntropy (P.map (fun ω => (aFun ω, (bFun ω, fFun ω)))) -
    condEntropy (P.map (fun ω => (bFun ω, (aFun ω, fFun ω)))) at h1
  rw [h1, hB_given_AF, condEntropy_pi_eq_sum_prefix]
  have hsum_B : (n : ℝ) * condEntropy (P₀.map Prod.swap) =
      ∑ i : Fin n, condEntropy (P.map (fun ω => (bFun ω i, (aFun ω i, vFun i ω)))) := by
    simp_rw [hV_markov, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_B, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨g, hg⟩ := hV_det i
  have hle : condEntropy ((P.map (fun ω => (aFun ω, (bFun ω, fFun ω)))).map
      (fun t => (t.1 i, (InfoTheory.Bridge.prefixVec i t.1, t.2)))) ≤
      condEntropy (P.map (fun ω => (aFun ω i, (bFun ω i, vFun i ω)))) := by
    rw [InfoTheory.Bridge.map_comp_eq]
    change condEntropy (P.map (fun ω => (aFun ω i, (InfoTheory.Bridge.prefixVec i (aFun ω), (bFun ω, fFun ω))))) ≤ _
    rw [← hE_indep i]
    have h := InfoTheory.Bridge.condEntropy_le_map_right
      (P.map (fun ω => (aFun ω i, (eFun i ω, (InfoTheory.Bridge.prefixVec i (aFun ω), (bFun ω, fFun ω))))))
      (fun p : E i × (Fin i.1 → A) × (Fin n → B) × F => (p.2.2.1 i, g p))
    rw [InfoTheory.Bridge.map_comp_eq] at h
    have hmap : P.map (fun ω => (aFun ω i, (bFun ω i, g (eFun i ω, InfoTheory.Bridge.prefixVec i (aFun ω), bFun ω, fFun ω)))) =
        P.map (fun ω => (aFun ω i, (bFun ω i, vFun i ω))) := by
      congr 1; funext ω; exact Prod.ext rfl (Prod.ext rfl (hg ω).symm)
    change condEntropy (P.map (fun ω => (aFun ω i, (eFun i ω, (InfoTheory.Bridge.prefixVec i (aFun ω), (bFun ω, fFun ω)))))) ≤
      condEntropy (P.map (fun ω => (aFun ω i, (bFun ω i, g (eFun i ω, InfoTheory.Bridge.prefixVec i (aFun ω), bFun ω, fFun ω))))) at h
    rw [hmap] at h; exact h
  have heq := condEntropy_sub_eq_cond_sub (P.map (fun ω => (aFun ω i, bFun ω i, vFun i ω)))
  rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq,
    InfoTheory.Bridge.map_comp_eq] at heq
  change condEntropy (P.map (fun ω => (aFun ω i, vFun i ω))) - condEntropy (P.map (fun ω => (bFun ω i, vFun i ω))) =
    condEntropy (P.map (fun ω => (aFun ω i, (bFun ω i, vFun i ω)))) -
    condEntropy (P.map (fun ω => (bFun ω i, (aFun ω i, vFun i ω)))) at heq
  linarith

/-- If `dot w (kSourceTuple P n K f) ≤ M` for every `n ≥ 1, K ≥ 1, f`, then `kSourceSupport P w ≤ M`. -/
lemma kSourceSupport_le_of_tuple_le {k : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin k, Y j))) (w : Fin (k + 1) → ℝ) (M : ℝ)
    (hM : ∀ {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (f : (Fin n → X) → Fin K),
      dot w (kSourceTuple P n K f) ≤ M) :
    kSourceSupport P w ≤ M := by
  unfold kSourceSupport
  refine csSup_le ((kSourceRegion_nonempty P).elim fun v hv => ⟨dot w v, v, hv, rfl⟩) ?_
  rintro _ ⟨v, hv, rfl⟩
  have hsub : kSourceRegion P ⊆ { u : Fin (k + 1) → ℝ | dot w u ≤ M } := by
    unfold kSourceRegion
    rw [IsClosed.closure_subset_iff]
    · rintro u ⟨n, K, f, hn, hK, rfl⟩; exact hM hn hK f
    · exact isClosed_le (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _))
        continuous_const
  exact hsub hv

/-- Conditional-entropy decomposition `H(A | U) = ∑ u, P(U=u) * H(A | U=u)` for a Markov pair. -/
lemma condEntropy_eq_sum_cond_law {Ω U A : Type} [Fintype Ω] [Fintype U] [Fintype A]
    (PΩ : ProbDist Ω) (uFun : Ω → U) (aFun : Ω → A) (q : U → ProbDist A)
    (hq : ∀ u a, (PΩ.map (fun ω => (uFun ω, aFun ω))).pmf (u, a) = (PΩ.map uFun).pmf u * (q u).pmf a) :
    condEntropy (PΩ.map (fun ω => (aFun ω, uFun ω))) =
      ∑ u : U, (PΩ.map uFun).pmf u * shannonEntropy (q u) := by
  let R := PΩ.map (fun ω => (uFun ω, aFun ω))
  have hR_fst : R.fst = PΩ.map uFun := by rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
  have hR_ent : shannonEntropy (PΩ.map (fun ω => (aFun ω, uFun ω))) = shannonEntropy R := by
    have := InfoTheory.Bridge.shannonEntropy_map_injective R (f := Prod.swap) (fun _ _ h => Prod.swap_injective h)
    rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
  have hsnd : (PΩ.map (fun ω => (aFun ω, uFun ω))).snd = PΩ.map uFun := by
    rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
  unfold condEntropy
  rw [hR_ent, shannonEntropy_eq_add_kernel R q (fun u a => by rw [hR_fst]; exact hq u a), hR_fst, hsnd]
  ring

/-- Single-auxiliary upper bound by `concaveEnvelope (linearEntropyObj P a) P.fst`. -/
lemma condEntropy_single_le_concaveEnvelope {m : ℕ} {Ω X V : Type} {Y : Fin m → Type}
    [Fintype Ω] [Fintype X] [Fintype V] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (PΩ : ProbDist Ω)
    (xFun : Ω → X) (yFun : ∀ j : Fin m, Ω → Y j) (vFun : Ω → V)
    (hx : PΩ.map xFun = P.fst)
    (hmarkov : ∀ j v x y, (PΩ.map (fun ω => (vFun ω, xFun ω, yFun j ω))).pmf (v, x, y) =
      (PΩ.map (fun ω => (vFun ω, xFun ω))).pmf (v, x) * (sourceChannel P j x).pmf y)
    (a : Fin (m + 1) → ℝ) :
    a 0 * condEntropy (PΩ.map (fun ω => (xFun ω, vFun ω))) +
      ∑ j : Fin m, a j.succ * condEntropy (PΩ.map (fun ω => (yFun j ω, vFun ω))) ≤
      concaveEnvelope (linearEntropyObj P a) P.fst := by
  classical
  let μ : ProbDist V := PΩ.map vFun
  let r : V → ProbDist X := fun v =>
    if hv : 0 < μ.pmf v then
      { pmf := fun x => (PΩ.map (fun ω => (vFun ω, xFun ω))).pmf (v, x) / μ.pmf v
        nonneg := fun x => div_nonneg (ProbDist.nonneg _ _) hv.le
        sum_one := by
          rw [← Finset.sum_div, div_eq_one_iff_eq hv.ne']
          have h1 : (PΩ.map (fun ω => (vFun ω, xFun ω))).fst = μ := by
            rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
          exact congrArg (fun d => d.pmf v) h1 }
    else P.fst
  have hr_fac : ∀ v x, (PΩ.map (fun ω => (vFun ω, xFun ω))).pmf (v, x) = μ.pmf v * (r v).pmf x := by
    intro v x; dsimp only [r]
    by_cases hv : 0 < μ.pmf v
    · rw [dif_pos hv]; dsimp only; field_simp [hv.ne']
    · have hv0 : μ.pmf v = 0 := le_antisymm (not_lt.mp hv) (μ.nonneg v)
      have hle : (PΩ.map (fun ω => (vFun ω, xFun ω))).pmf (v, x) ≤ μ.pmf v := by
        have h1 : (PΩ.map (fun ω => (vFun ω, xFun ω))).fst = μ := by
          rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [← h1]; exact Finset.single_le_sum (fun x' _ => ProbDist.nonneg _ (v, x')) (Finset.mem_univ x)
      have h0 : (PΩ.map (fun ω => (vFun ω, xFun ω))).pmf (v, x) = 0 :=
        le_antisymm (by linarith) (ProbDist.nonneg _ _)
      rw [dif_neg hv, hv0, h0, zero_mul]
  have hr_avg : ∀ x : X, P.fst.pmf x = ∑ v : V, μ.pmf v * (r v).pmf x := fun x => by
    simp_rw [← hr_fac]
    have h2 : (PΩ.map (fun ω => (vFun ω, xFun ω))).snd = P.fst := by
      rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; exact hx
    exact (congrArg (fun d => d.pmf x) h2).symm
  have hHX : condEntropy (PΩ.map (fun ω => (xFun ω, vFun ω))) =
      ∑ v : V, μ.pmf v * shannonEntropy (r v) :=
    condEntropy_eq_sum_cond_law PΩ vFun xFun r hr_fac
  have hHY : ∀ j : Fin m, condEntropy (PΩ.map (fun ω => (yFun j ω, vFun ω))) =
      ∑ v : V, μ.pmf v * shannonEntropy (pushforward (r v) (sourceChannel P j)) := fun j => by
    refine condEntropy_eq_sum_cond_law PΩ vFun (yFun j) (fun v => pushforward (r v) (sourceChannel P j)) ?_
    intro v y
    have hsum : (PΩ.map (fun ω => (vFun ω, yFun j ω))).pmf (v, y) =
        ∑ x : X, (PΩ.map (fun ω => (vFun ω, xFun ω, yFun j ω))).pmf (v, x, y) := by
      dsimp only [ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : (vFun ω, yFun j ω) = (v, y)
      · rw [if_pos h, Finset.sum_eq_single (xFun ω)]
        · rcases Prod.mk.inj h with ⟨h1, h2⟩; simp [h1, h2]
        · intro x' _ hne; rw [if_neg]; intro heq; exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · rw [if_neg h]; symm; refine Finset.sum_eq_zero fun x _ => ?_
        rw [if_neg]; intro heq; exact h (Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).2)
    rw [hsum]; simp_rw [hmarkov j v _ y, hr_fac v _, mul_assoc, ← Finset.mul_sum]; rfl
  rw [hHX]; simp_rw [hHY]
  have hcomb : a 0 * (∑ v : V, μ.pmf v * shannonEntropy (r v)) +
      ∑ j : Fin m, a j.succ * (∑ v : V, μ.pmf v * shannonEntropy (pushforward (r v) (sourceChannel P j))) =
      ∑ v : V, μ.pmf v * linearEntropyObj P a (r v) := by
    simp_rw [Finset.mul_sum, linearEntropyObj, mul_add]
    rw [Finset.sum_add_distrib]; congr 1
    · refine Finset.sum_congr rfl fun v _ => by ring
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hcomb]
  obtain ⟨M, hM⟩ := linearEntropyObj_bddAbove P a
  exact sum_le_concaveEnvelope _ hM μ r P.fst hr_avg

open Classical in
private lemma map_first_fiber_pmf {U V A : Type} [Fintype U] [Fintype V] [Fintype A]
    (R : ProbDist (V × A)) (π : V → U) (u : U) (a : A) :
    (R.map (fun t => (π t.1, t.2))).pmf (u, a) =
      ∑ v : V, if π v = u then R.pmf (v, a) else 0 := by
  classical
  dsimp only [ProbDist.map]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : π v = u
  · rw [ite_eq_left hv, Finset.sum_eq_single a]
    · simp [hv]
    · intro a' _ hne
      exact ite_eq_right (fun h => hne (Prod.mk.inj h).2)
    · exact fun ha => (ha (Finset.mem_univ a)).elim
  · rw [ite_eq_right hv]
    exact Finset.sum_eq_zero fun _ _ => ite_eq_right (fun h => hv (Prod.mk.inj h).1)

/-- Two-auxiliary nested upper bound by `nestedEnv (linearEntropyObj P a₁) (linearEntropyObj P a₂) P.fst`
    whenever `U = π(V)` and `V - X - Y_j`. -/
lemma condEntropy_pair_le_nestedEnv {m : ℕ} {Ω X U V : Type} {Y : Fin m → Type}
    [Fintype Ω] [Fintype X] [Fintype U] [Fintype V] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (PΩ : ProbDist Ω)
    (xFun : Ω → X) (yFun : ∀ j : Fin m, Ω → Y j) (uFun : Ω → U) (vFun : Ω → V)
    (hx : PΩ.map xFun = P.fst)
    (hmarkov : ∀ j v x y, (PΩ.map (fun ω => (vFun ω, xFun ω, yFun j ω))).pmf (v, x, y) =
      (PΩ.map (fun ω => (vFun ω, xFun ω))).pmf (v, x) * (sourceChannel P j x).pmf y)
    (π : V → U) (hproj : ∀ ω, uFun ω = π (vFun ω))
    (a₁ a₂ : Fin (m + 1) → ℝ) :
    (a₁ 0 * condEntropy (PΩ.map (fun ω => (xFun ω, uFun ω))) +
      ∑ j : Fin m, a₁ j.succ * condEntropy (PΩ.map (fun ω => (yFun j ω, uFun ω)))) +
    (a₂ 0 * condEntropy (PΩ.map (fun ω => (xFun ω, vFun ω))) +
      ∑ j : Fin m, a₂ j.succ * condEntropy (PΩ.map (fun ω => (yFun j ω, vFun ω)))) ≤
      nestedEnv (linearEntropyObj P a₁) (linearEntropyObj P a₂) P.fst := by
  classical
  haveI : Nonempty Ω := probDist_nonempty PΩ
  let v₀ : V := vFun (Classical.arbitrary Ω)
  let μU : ProbDist U := PΩ.map uFun
  let μV : ProbDist V := PΩ.map vFun
  have hμU_map : μU = μV.map π := by
    dsimp only [μU, μV]
    rw [InfoTheory.Bridge.map_comp_eq]
    congr 1
    exact funext hproj
  have hμU_sum (u : U) : μU.pmf u = ∑ v : V, if π v = u then μV.pmf v else 0 := by
    rw [hμU_map]
    rfl
  have hprojection {A : Type} [Fintype A] (zFun : Ω → A) (u : U) (z : A) :
      (PΩ.map (fun ω => (uFun ω, zFun ω))).pmf (u, z) =
        ∑ v : V, if π v = u then (PΩ.map (fun ω => (vFun ω, zFun ω))).pmf (v, z) else 0 := by
    have hm : PΩ.map (fun ω => (uFun ω, zFun ω)) =
        (PΩ.map (fun ω => (vFun ω, zFun ω))).map (fun t => (π t.1, t.2)) := by
      rw [InfoTheory.Bridge.map_comp_eq]
      congr 1
      exact funext fun ω => Prod.ext (hproj ω) rfl
    rw [hm]
    exact map_first_fiber_pmf _ π u z
  let q : U → ProbDist X := fun u =>
    if hu : 0 < μU.pmf u then
      { pmf := fun x => (PΩ.map (fun ω => (uFun ω, xFun ω))).pmf (u, x) / μU.pmf u
        nonneg := fun x => div_nonneg (ProbDist.nonneg _ _) hu.le
        sum_one := by
          rw [← Finset.sum_div, div_eq_one_iff_eq hu.ne']
          have h1 : (PΩ.map (fun ω => (uFun ω, xFun ω))).fst = μU := by
            rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
          exact congrArg (fun d => d.pmf u) h1 }
    else P.fst
  let ν : U → ProbDist V := fun u =>
    if hu : 0 < μU.pmf u then
      { pmf := fun v => (if π v = u then μV.pmf v else 0) / μU.pmf u
        nonneg := fun v => div_nonneg (by split_ifs <;> [exact μV.nonneg v; exact le_rfl]) hu.le
        sum_one := by rw [← Finset.sum_div, ← hμU_sum u, div_self hu.ne'] }
    else pointMass v₀
  let r : U → V → ProbDist X := fun u v =>
    if hu : 0 < μU.pmf u then
      if hv : 0 < μV.pmf v then
        { pmf := fun x => (PΩ.map (fun ω => (vFun ω, xFun ω))).pmf (v, x) / μV.pmf v
          nonneg := fun x => div_nonneg (ProbDist.nonneg _ _) hv.le
          sum_one := by
            rw [← Finset.sum_div, div_eq_one_iff_eq hv.ne']
            have h1 : (PΩ.map (fun ω => (vFun ω, xFun ω))).fst = μV := by
              rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
            exact congrArg (fun d => d.pmf v) h1 }
      else q u
    else q u
  have hq_fac : ∀ u x, (PΩ.map (fun ω => (uFun ω, xFun ω))).pmf (u, x) = μU.pmf u * (q u).pmf x := by
    intro u x; dsimp only [q]
    by_cases hu : 0 < μU.pmf u
    · rw [dif_pos hu]; dsimp only; field_simp [hu.ne']
    · have hu0 : μU.pmf u = 0 := le_antisymm (not_lt.mp hu) (μU.nonneg u)
      have hle : (PΩ.map (fun ω => (uFun ω, xFun ω))).pmf (u, x) ≤ μU.pmf u := by
        have h1 : (PΩ.map (fun ω => (uFun ω, xFun ω))).fst = μU := by
          rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [← h1]; exact Finset.single_le_sum (fun x' _ => ProbDist.nonneg _ (u, x')) (Finset.mem_univ x)
      have h0 : (PΩ.map (fun ω => (uFun ω, xFun ω))).pmf (u, x) = 0 := le_antisymm (by linarith) (ProbDist.nonneg _ _)
      rw [dif_neg hu, hu0, h0, zero_mul]
  have hr_fac : ∀ (u : U) (v : V) (x : X), 0 < μU.pmf u →
      (PΩ.map (fun ω => (vFun ω, xFun ω))).pmf (v, x) = μV.pmf v * (r u v).pmf x := by
    intro u v x hu; dsimp only [r]; rw [dif_pos hu]
    by_cases hv : 0 < μV.pmf v
    · rw [dif_pos hv]; dsimp only; field_simp [hv.ne']
    · have hv0 : μV.pmf v = 0 := le_antisymm (not_lt.mp hv) (μV.nonneg v)
      have hle : (PΩ.map (fun ω => (vFun ω, xFun ω))).pmf (v, x) ≤ μV.pmf v := by
        have h1 : (PΩ.map (fun ω => (vFun ω, xFun ω))).fst = μV := by
          rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [← h1]; exact Finset.single_le_sum (fun x' _ => ProbDist.nonneg _ (v, x')) (Finset.mem_univ x)
      have h0 : (PΩ.map (fun ω => (vFun ω, xFun ω))).pmf (v, x) = 0 := le_antisymm (by linarith) (ProbDist.nonneg _ _)
      rw [dif_neg hv, hv0, h0, zero_mul]
  have hq_avg : ∀ x : X, P.fst.pmf x = ∑ u : U, μU.pmf u * (q u).pmf x := fun x => by
    simp_rw [← hq_fac]
    have h2 : (PΩ.map (fun ω => (uFun ω, xFun ω))).snd = P.fst := by
      rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; exact hx
    exact (congrArg (fun d => d.pmf x) h2).symm
  have hr_avg : ∀ u x, (q u).pmf x = ∑ v : V, (ν u).pmf v * (r u v).pmf x := fun u x => by
    by_cases hu : 0 < μU.pmf u
    · dsimp only [ν]; rw [dif_pos hu]; dsimp only
      have hterm : ∀ v : V, (if π v = u then μV.pmf v else 0) / μU.pmf u * (r u v).pmf x =
          (if π v = u then (PΩ.map (fun ω => (vFun ω, xFun ω))).pmf (v, x) else 0) / μU.pmf u := fun v => by
        split_ifs with h
        · rw [div_mul_eq_mul_div, ← hr_fac u v x hu]
        · simp
      simp_rw [hterm, ← Finset.sum_div, ← hprojection xFun u x]
      simp only [q, dite_eq_left hu]
    · simp only [ν, r, dite_eq_right hu, ← Finset.sum_mul, (pointMass v₀).sum_one, one_mul]
  -- Evaluate H(X|U), H(Y_j|U) via μU, q
  have hHXU : condEntropy (PΩ.map (fun ω => (xFun ω, uFun ω))) =
      ∑ u : U, μU.pmf u * shannonEntropy (q u) :=
    condEntropy_eq_sum_cond_law PΩ uFun xFun q hq_fac
  have hHYU : ∀ j : Fin m, condEntropy (PΩ.map (fun ω => (yFun j ω, uFun ω))) =
      ∑ u : U, μU.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P j)) := fun j => by
    refine condEntropy_eq_sum_cond_law PΩ uFun (yFun j) (fun u => pushforward (q u) (sourceChannel P j)) ?_
    intro u y
    have hv_marg : ∀ v : V, (PΩ.map (fun ω => (vFun ω, yFun j ω))).pmf (v, y) =
        ∑ x : X, (PΩ.map (fun ω => (vFun ω, xFun ω))).pmf (v, x) * (sourceChannel P j x).pmf y := fun v => by
      have hs : (PΩ.map (fun ω => (vFun ω, yFun j ω))).pmf (v, y) =
          ∑ x : X, (PΩ.map (fun ω => (vFun ω, xFun ω, yFun j ω))).pmf (v, x, y) := by
        dsimp only [ProbDist.map]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : (vFun ω, yFun j ω) = (v, y)
        · rw [if_pos h, Finset.sum_eq_single (xFun ω)]
          · rcases Prod.mk.inj h with ⟨h1, h2⟩; simp [h1, h2]
          · intro x' _ hne; rw [if_neg]; intro heq; exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · rw [if_neg h]; symm; refine Finset.sum_eq_zero fun x _ => ?_
          rw [if_neg]; intro heq; exact h (Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).2)
      rw [hs]; refine Finset.sum_congr rfl fun x _ => hmarkov j v x y
    rw [hprojection (yFun j) u y]; simp_rw [hv_marg]
    have hpull : ∑ v : V, (if π v = u then ∑ x : X, (PΩ.map (fun ω => (vFun ω, xFun ω))).pmf (v, x) * (sourceChannel P j x).pmf y else 0) =
        ∑ x : X, (∑ v : V, if π v = u then (PΩ.map (fun ω => (vFun ω, xFun ω))).pmf (v, x) else 0) * (sourceChannel P j x).pmf y := by
      have h1 : ∀ v : V, (if π v = u then ∑ x : X, (PΩ.map (fun ω => (vFun ω, xFun ω))).pmf (v, x) * (sourceChannel P j x).pmf y else 0) =
          ∑ x : X, (if π v = u then (PΩ.map (fun ω => (vFun ω, xFun ω))).pmf (v, x) else 0) * (sourceChannel P j x).pmf y := fun v => by
        split_ifs <;> simp
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
    rw [hpull]
    simp_rw [← hprojection xFun u _, hq_fac u _, mul_assoc, ← Finset.mul_sum]
    rfl
  -- Evaluate H(X|V), H(Y_j|V) via μU, ν, r
  let r0 : V → ProbDist X := fun v =>
    if hv : 0 < μV.pmf v then
      { pmf := fun x => (PΩ.map (fun ω => (vFun ω, xFun ω))).pmf (v, x) / μV.pmf v
        nonneg := fun x => div_nonneg (ProbDist.nonneg _ _) hv.le
        sum_one := by
          rw [← Finset.sum_div, div_eq_one_iff_eq hv.ne']
          have h1 : (PΩ.map (fun ω => (vFun ω, xFun ω))).fst = μV := by
            rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
          exact congrArg (fun d => d.pmf v) h1 }
    else P.fst
  have hr0_fac : ∀ v x, (PΩ.map (fun ω => (vFun ω, xFun ω))).pmf (v, x) = μV.pmf v * (r0 v).pmf x := by
    intro v x; dsimp only [r0]
    by_cases hv : 0 < μV.pmf v
    · rw [dif_pos hv]; dsimp only; field_simp [hv.ne']
    · have hv0 : μV.pmf v = 0 := le_antisymm (not_lt.mp hv) (μV.nonneg v)
      have hle : (PΩ.map (fun ω => (vFun ω, xFun ω))).pmf (v, x) ≤ μV.pmf v := by
        have h1 : (PΩ.map (fun ω => (vFun ω, xFun ω))).fst = μV := by
          rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [← h1]; exact Finset.single_le_sum (fun x' _ => ProbDist.nonneg _ (v, x')) (Finset.mem_univ x)
      have h0 : (PΩ.map (fun ω => (vFun ω, xFun ω))).pmf (v, x) = 0 := le_antisymm (by linarith) (ProbDist.nonneg _ _)
      rw [dif_neg hv, hv0, h0, zero_mul]
  have hHXV : condEntropy (PΩ.map (fun ω => (xFun ω, vFun ω))) =
      ∑ v : V, μV.pmf v * shannonEntropy (r0 v) :=
    condEntropy_eq_sum_cond_law PΩ vFun xFun r0 hr0_fac
  have hHYV : ∀ j : Fin m, condEntropy (PΩ.map (fun ω => (yFun j ω, vFun ω))) =
      ∑ v : V, μV.pmf v * shannonEntropy (pushforward (r0 v) (sourceChannel P j)) := fun j => by
    refine condEntropy_eq_sum_cond_law PΩ vFun (yFun j) (fun v => pushforward (r0 v) (sourceChannel P j)) ?_
    intro v y
    have hs : (PΩ.map (fun ω => (vFun ω, yFun j ω))).pmf (v, y) =
        ∑ x : X, (PΩ.map (fun ω => (vFun ω, xFun ω, yFun j ω))).pmf (v, x, y) := by
      dsimp only [ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : (vFun ω, yFun j ω) = (v, y)
      · rw [if_pos h, Finset.sum_eq_single (xFun ω)]
        · rcases Prod.mk.inj h with ⟨h1, h2⟩; simp [h1, h2]
        · intro x' _ hne; rw [if_neg]; intro heq; exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · rw [if_neg h]; symm; refine Finset.sum_eq_zero fun x _ => ?_
        rw [if_neg]; intro heq; exact h (Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).2)
    rw [hs]; simp_rw [hmarkov j v _ y, hr0_fac v _, mul_assoc, ← Finset.mul_sum]; rfl
  have hsum_V : ∀ g : ProbDist X → ℝ,
      ∑ v : V, μV.pmf v * g (r0 v) = ∑ u : U, μU.pmf u * ∑ v : V, (ν u).pmf v * g (r u v) := fun g => by
    have hterm : ∀ u : U, μU.pmf u * ∑ v : V, (ν u).pmf v * g (r u v) =
        ∑ v : V, (if π v = u then μV.pmf v * g (r0 v) else 0) := fun u => by
      by_cases hu : 0 < μU.pmf u
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only [ν]; rw [dif_pos hu]; dsimp only
        by_cases hpi : π v = u
        · rw [if_pos hpi, if_pos hpi]
          by_cases hv : 0 < μV.pmf v
          · have hreq : r u v = r0 v := by simp only [r, r0, dite_eq_left hu, dite_eq_left hv]
            rw [hreq]; field_simp [hu.ne']
          · have hv0 : μV.pmf v = 0 := le_antisymm (not_lt.mp hv) (μV.nonneg v)
            rw [hv0]; ring
        · rw [if_neg hpi, if_neg hpi]; ring
      · have hu0 : μU.pmf u = 0 := le_antisymm (not_lt.mp hu) (μU.nonneg u)
        rw [hu0, zero_mul]; symm; refine Finset.sum_eq_zero fun v _ => ?_
        split_ifs with hpi
        · have hvle : μV.pmf v ≤ μU.pmf u := by
            rw [hμU_sum u]; exact Finset.single_le_sum (fun v' _ => by split_ifs <;> [exact μV.nonneg v'; exact le_rfl]) (Finset.mem_univ v) |> le_trans (by simp [hpi])
          have hv0 : μV.pmf v = 0 := le_antisymm (by linarith) (μV.nonneg v)
          rw [hv0, zero_mul]
        · rfl
    simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single (π v)]
    · simp
    · intro u' _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hHXU, hHXV]; simp_rw [hHYU, hHYV]
  have hcomb1 : a₁ 0 * (∑ u : U, μU.pmf u * shannonEntropy (q u)) +
      ∑ j : Fin m, a₁ j.succ * (∑ u : U, μU.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P j))) =
      ∑ u : U, μU.pmf u * linearEntropyObj P a₁ (q u) := by
    simp_rw [Finset.mul_sum, linearEntropyObj, mul_add]
    rw [Finset.sum_add_distrib]; congr 1
    · refine Finset.sum_congr rfl fun u _ => by ring
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  have hcomb2 : a₂ 0 * (∑ v : V, μV.pmf v * shannonEntropy (r0 v)) +
      ∑ j : Fin m, a₂ j.succ * (∑ v : V, μV.pmf v * shannonEntropy (pushforward (r0 v) (sourceChannel P j))) =
      ∑ u : U, μU.pmf u * ∑ v : V, (ν u).pmf v * linearEntropyObj P a₂ (r u v) := by
    rw [← hsum_V (linearEntropyObj P a₂)]
    simp_rw [Finset.mul_sum, linearEntropyObj, mul_add]
    rw [Finset.sum_add_distrib]; congr 1
    · refine Finset.sum_congr rfl fun v _ => by ring
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hcomb1, hcomb2, ← Finset.sum_add_distrib]
  simp_rw [← mul_add]
  obtain ⟨M1, hM1⟩ := linearEntropyObj_bddAbove P a₁
  obtain ⟨M2, hM2⟩ := linearEntropyObj_bddAbove P a₂
  have hM12 : ∀ p : ProbDist X, linearEntropyObj P a₁ p + concaveEnvelope (linearEntropyObj P a₂) p ≤ M1 + M2 := fun p => by
    have h2 : concaveEnvelope (linearEntropyObj P a₂) p ≤ M2 := by
      unfold concaveEnvelope
      refine csSup_le ⟨linearEntropyObj P a₂ p, Unit, inferInstance, pointMass (), fun _ => p,
        fun x => by simp [pointMass], by simp [pointMass]⟩ ?_
      rintro _ ⟨W, _, μW, qW, _, rfl⟩
      calc ∑ w, μW.pmf w * linearEntropyObj P a₂ (qW w)
          ≤ ∑ w, μW.pmf w * M2 := Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hM2 _) (μW.nonneg w)
        _ = M2 := by rw [← Finset.sum_mul, μW.sum_one, one_mul]
    linarith [hM1 p, h2]
  calc ∑ u : U, μU.pmf u * (linearEntropyObj P a₁ (q u) + ∑ v : V, (ν u).pmf v * linearEntropyObj P a₂ (r u v))
      ≤ ∑ u : U, μU.pmf u * (linearEntropyObj P a₁ (q u) + concaveEnvelope (linearEntropyObj P a₂) (q u)) :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (sum_le_concaveEnvelope _ hM2 (ν u) (r u) (q u) (hr_avg u))) (μU.nonneg u)
    _ ≤ nestedEnv (linearEntropyObj P a₁) (linearEntropyObj P a₂) P.fst :=
        sum_le_concaveEnvelope _ hM12 μU q P.fst hq_avg

abbrev condIndepCoupling := @independentObservationCoupling
alias condIndepCoupling_fst := independentObservationCoupling_fst
alias condIndepCoupling_marg := independentObservationCoupling_marg
alias kSourceSupport_condIndepCoupling := kSourceSupport_independentObservationCoupling

/-- Under `Pn = prodDist P n` (for ANY `P`!), any function `g` that does not depend on the `i`-th
    output `(z i).2` satisfies the Markov factorization `g(z) - X_i - Y_{j,i}`. -/
lemma prodDist_otherCoords_markov {m n : ℕ} {X G : Type} {Y : Fin m → Type}
    [Fintype X] [Fintype G] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (i : Fin n)
    (g : (Fin n → X × (∀ j : Fin m, Y j)) → G)
    (hg : ∀ z₁ z₂, (∀ r, (z₁ r).1 = (z₂ r).1) → (∀ r ≠ i, (z₁ r).2 = (z₂ r).2) → g z₁ = g z₂)
    (j : Fin m) (v : G) (x : X) (y : Y j) :
    ((prodDist P n).map (fun z => (g z, (z i).1, (z i).2 j))).pmf (v, x, y) =
      ((prodDist P n).map (fun z => (g z, (z i).1))).pmf (v, x) * (sourceChannel P j x).pmf y := by
  classical
  -- Split z : Fin n → X × (∀ l, Y l) into z_other : {r : Fin n // r ≠ i} → ... and z_i : X × (∀ l, Y l)
  let e : (Fin n → X × (∀ l, Y l)) ≃ ((X × (∀ l, Y l)) × ({r : Fin n // r ≠ i} → X × (∀ l, Y l))) :=
    { toFun := fun z => (z i, fun r => z r.1)
      invFun := fun p r => if h : r = i then p.1 else p.2 ⟨r, h⟩
      left_inv := fun z => funext fun r => by by_cases h : r = i <;> simp [h]
      right_inv := fun ⟨zi, zo⟩ => Prod.ext (by simp) (funext fun ⟨r, hr⟩ => by simp [hr]) }
  have hprod : ∀ z, (prodDist P n).pmf z = P.pmf (z i) * ∏ r : {r : Fin n // r ≠ i}, P.pmf (z r.1) := fun z => by
    dsimp only [prodDist]
    rw [← Finset.mul_prod_erase Finset.univ (fun r => P.pmf (z r)) (Finset.mem_univ i)]
    congr 1
    refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_erase.mp hr).1⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨r, hr⟩ _ => ⟨r, Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩, rfl⟩) (fun _ _ => rfl)
  -- Since g only depends on (z i).1 and (fun r : {r // r ≠ i} => z r.1), factor the sum over (z i).2!
  haveI : Nonempty (X × (∀ l : Fin m, Y l)) := probDist_nonempty P
  haveI : Nonempty (∀ l : Fin m, Y l) := ⟨(Classical.arbitrary (X × (∀ l : Fin m, Y l))).2⟩
  let y₀ : ∀ l : Fin m, Y l := Classical.arbitrary _
  let g' : X → ({r : Fin n // r ≠ i} → X × (∀ l, Y l)) → G :=
    fun xi zo => g (e.symm ((xi, y₀), zo))
  have hg_eq : ∀ z, g z = g' (z i).1 (fun r => z r.1) := fun z => by
    apply hg
    · intro r; dsimp only [e]; by_cases h : r = i <;> simp [h]
    · intro r hr; dsimp only [e]; simp [hr]
  have hL : ((prodDist P n).map (fun z => (g z, (z i).1, (z i).2 j))).pmf (v, x, y) =
      (∑ zo : {r : Fin n // r ≠ i} → X × (∀ l, Y l),
        if g' x zo = v then ∏ r : {r : Fin n // r ≠ i}, P.pmf (zo r) else 0) *
      (P.map (fun t => (t.1, t.2 j))).pmf (x, y) := by
    dsimp only [ProbDist.map]
    rw [← Fintype.sum_equiv e.symm (fun p =>
      if (g (e.symm p), (e.symm p i).1, (e.symm p i).2 j) = (v, x, y) then (prodDist P n).pmf (e.symm p) else 0)
      _ (fun _ => by split_ifs <;> rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun zo _ => ?_
    have hinner : ∀ zi : X × (∀ l, Y l),
        (if (g (e.symm (zi, zo)), (e.symm (zi, zo) i).1, (e.symm (zi, zo) i).2 j) = (v, x, y) then
          (prodDist P n).pmf (e.symm (zi, zo)) else 0) =
        (if g' x zo = v then ∏ r : {r : Fin n // r ≠ i}, P.pmf (zo r) else 0) *
        (if (zi.1, zi.2 j) = (x, y) then P.pmf zi else 0) := fun zi => by
      have hi1 : (e.symm (zi, zo) i) = zi := by simp [e]
      have hg1 : g (e.symm (zi, zo)) = g' zi.1 zo := by
        rw [hg_eq]; congr 1; · rw [hi1]
        · funext ⟨r, hr⟩; simp [e, hr]
      rw [hprod, hi1, hg1]
      have hp2 : (∏ r : {r : Fin n // r ≠ i}, P.pmf (e.symm (zi, zo) r.1)) =
          ∏ r : {r : Fin n // r ≠ i}, P.pmf (zo r) :=
        Finset.prod_congr rfl fun ⟨r, hr⟩ _ => by simp [e, hr]
      rw [hp2]
      by_cases h1 : (zi.1, zi.2 j) = (x, y)
      · have hzx : zi.1 = x := (Prod.mk.inj h1).1
        have hzy : zi.2 j = y := (Prod.mk.inj h1).2
        by_cases h2 : g' x zo = v
        · rw [if_pos (by simp [hzx, hzy, h2]), if_pos h2, if_pos h1]; ring
        · rw [if_neg (by intro hc; exact h2 (by rw [← hzx]; exact (Prod.mk.inj hc).1)), if_neg h2, zero_mul]
      · rw [if_neg (fun hc => h1 (Prod.mk.inj hc).2), if_neg h1, mul_zero]
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun zi _ => by
      by_cases h : (zi.1, zi.2 j) = (x, y) <;> simp [h]
  have hR : ((prodDist P n).map (fun z => (g z, (z i).1))).pmf (v, x) =
      (∑ zo : {r : Fin n // r ≠ i} → X × (∀ l, Y l),
        if g' x zo = v then ∏ r : {r : Fin n // r ≠ i}, P.pmf (zo r) else 0) *
      P.fst.pmf x := by
    dsimp only [ProbDist.map]
    rw [← Fintype.sum_equiv e.symm (fun p =>
      if (g (e.symm p), (e.symm p i).1) = (v, x) then (prodDist P n).pmf (e.symm p) else 0)
      _ (fun _ => by split_ifs <;> rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun zo _ => ?_
    have hinner : ∀ zi : X × (∀ l, Y l),
        (if (g (e.symm (zi, zo)), (e.symm (zi, zo) i).1) = (v, x) then
          (prodDist P n).pmf (e.symm (zi, zo)) else 0) =
        (if g' x zo = v then ∏ r : {r : Fin n // r ≠ i}, P.pmf (zo r) else 0) *
        (if zi.1 = x then P.pmf zi else 0) := fun zi => by
      have hi1 : (e.symm (zi, zo) i) = zi := by simp [e]
      have hg1 : g (e.symm (zi, zo)) = g' zi.1 zo := by
        rw [hg_eq]; congr 1; · rw [hi1]
        · funext ⟨r, hr⟩; simp [e, hr]
      rw [hprod, hi1, hg1]
      have hp2 : (∏ r : {r : Fin n // r ≠ i}, P.pmf (e.symm (zi, zo) r.1)) =
          ∏ r : {r : Fin n // r ≠ i}, P.pmf (zo r) :=
        Finset.prod_congr rfl fun ⟨r, hr⟩ _ => by simp [e, hr]
      rw [hp2]
      by_cases h1 : zi.1 = x
      · by_cases h2 : g' x zo = v
        · rw [if_pos (by simp [h1, h2]), if_pos h2, if_pos h1]; ring
        · rw [if_neg (by intro hc; exact h2 (by rw [← h1]; exact (Prod.mk.inj hc).1)), if_neg h2, zero_mul]
      · rw [if_neg (fun hc => h1 (Prod.mk.inj hc).2), if_neg h1, mul_zero]
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    have hfst : P.fst.pmf x = ∑ zi : X × (∀ l, Y l), if zi.1 = x then P.pmf zi else 0 := by
      rw [fst_eq_map]; rfl
    exact hfst.symm
  rw [hL, hR, mul_assoc]
  have hsc := congrArg (fun d => d.pmf (x, y)) (sourceChannel_joint P j)
  dsimp only [jointOfChannel] at hsc
  rw [← hsc]

/-- Under `P_ci = condIndepCoupling P` and `Pn = prodDist P_ci n`, for `j_E ≠ j_B` and any encoder
    `F z = f (fun r => (z r).1)`, the prefix `E_i = Y_{j_E, <i}` is conditionally independent of `X_i`
    given `(X_{<i}, Y_{j_B}^n, F)`. -/
lemma prodDist_condIndep_prefix_indep {m n K : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (f : (Fin n → X) → Fin K)
    (jE jB : Fin m) (hne : jE ≠ jB) (i : Fin n) :
    let Pn := prodDist (condIndepCoupling P) n
    let F : (Fin n → X × (∀ j : Fin m, Y j)) → Fin K := fun z => f (fun r => (z r).1)
    condEntropy (Pn.map (fun z => ((z i).1, (InfoTheory.Bridge.prefixVec i (fun r => (z r).2 jE),
      (InfoTheory.Bridge.prefixVec i (fun r => (z r).1), (fun r => (z r).2 jB, F z)))))) =
    condEntropy (Pn.map (fun z => ((z i).1,
      (InfoTheory.Bridge.prefixVec i (fun r => (z r).1), (fun r => (z r).2 jB, F z))))) := by
  classical
  intro Pn F
  let Q := Pn.map (fun z => ((z i).1, InfoTheory.Bridge.prefixVec i (fun r => (z r).2 jE),
    (InfoTheory.Bridge.prefixVec i (fun r => (z r).1), (fun r => (z r).2 jB, F z))))
  let Ker : ((Fin i.1 → X) × ((Fin n → Y jB) × Fin K)) → ProbDist (Fin i.1 → Y jE) := fun c =>
    { pmf := fun e => ∏ r : Fin i.1, (sourceChannel P jE (c.1 r)).pmf (e r)
      nonneg := fun e => Finset.prod_nonneg fun r _ => (sourceChannel P jE _).nonneg _
      sum_one := by
        rw [← Fintype.prod_sum (fun r ye => (sourceChannel P jE (c.1 r)).pmf ye)]
        exact Finset.prod_eq_one fun r _ => (sourceChannel P jE _).sum_one }
  have hQ_fac : ∀ xi e c, Q.pmf (xi, e, c) = (Q.map (fun t => (t.1, t.2.2))).pmf (xi, c) * (Ker c).pmf e := by
    intro xi e ⟨xpref, yB, fk⟩
    have hQm : (Q.map (fun t => (t.1, t.2.2))) = Pn.map (fun z => ((z i).1,
        (InfoTheory.Bridge.prefixVec i (fun r => (z r).1), (fun r => (z r).2 jB, F z)))) := by
      dsimp only [Q]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hQm]
    -- Re-index Pn over (xs : Fin n → X, ys : Fin n → ∀ l, Y l)
    let eXY : (Fin n → X × (∀ l, Y l)) ≃ ((Fin n → X) × (Fin n → ∀ l, Y l)) :=
      { toFun := fun z => (fun r => (z r).1, fun r => (z r).2)
        invFun := fun p r => (p.1 r, p.2 r)
        left_inv := fun z => funext fun r => Prod.eta (z r)
        right_inv := fun ⟨_, _⟩ => rfl }
    have hpmf_ci : ∀ xs ys, Pn.pmf (eXY.symm (xs, ys)) =
        (∏ r : Fin n, P.fst.pmf (xs r)) * ∏ r : Fin n, ∏ l : Fin m, (sourceChannel P l (xs r)).pmf (ys r l) := fun xs ys => by
      dsimp only [Pn, prodDist, condIndepCoupling, independentObservationCoupling, eXY]
      rw [← Finset.prod_mul_distrib] <;> rfl
    have hL : Q.pmf (xi, e, (xpref, yB, fk)) =
        ∑ xs : Fin n → X, if (xs i, InfoTheory.Bridge.prefixVec i xs, f xs) = (xi, xpref, fk) then
          (∏ r : Fin n, P.fst.pmf (xs r)) *
          (∏ r : Fin n, (sourceChannel P jB (xs r)).pmf (yB r)) *
          (∏ r : Fin i.1, (sourceChannel P jE (xpref r)).pmf (e r))
        else 0 := by
      dsimp only [Q, ProbDist.map]
      rw [Fintype.sum_equiv eXY _ (fun p =>
        if (p.1 i, InfoTheory.Bridge.prefixVec i (fun r => p.2 r jE),
          (InfoTheory.Bridge.prefixVec i p.1, (fun r => p.2 r jB, f p.1))) = (xi, e, (xpref, yB, fk)) then
          Pn.pmf (eXY.symm p) else 0) (fun z => by simp [eXY, F])]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun xs _ => ?_
      by_cases hx : (xs i, InfoTheory.Bridge.prefixVec i xs, f xs) = (xi, xpref, fk)
      · rw [if_pos hx]
        have hxpref : InfoTheory.Bridge.prefixVec i xs = xpref := (Prod.mk.inj (Prod.mk.inj hx).2).1
        have hxi : xs i = xi := (Prod.mk.inj hx).1
        have hfk : f xs = fk := (Prod.mk.inj (Prod.mk.inj hx).2).2
        have hys : ∀ ys : Fin n → ∀ l : Fin m, Y l,
            (if (xs i, InfoTheory.Bridge.prefixVec i (fun r => ys r jE),
              (InfoTheory.Bridge.prefixVec i xs, (fun r => ys r jB, f xs))) = (xi, e, (xpref, yB, fk)) then
              Pn.pmf (eXY.symm (xs, ys)) else 0) =
            (∏ r : Fin n, P.fst.pmf (xs r)) *
            ∏ r : Fin n, ∏ l : Fin m,
              if hB : l = jB then (if (hB ▸ ys r l) = yB r then (sourceChannel P l (xs r)).pmf (ys r l) else 0)
              else if hE : l = jE then
                (if hlt : r.1 < i.1 then (if (hE ▸ ys r l) = e ⟨r.1, hlt⟩ then (sourceChannel P l (xs r)).pmf (ys r l) else 0)
                 else (sourceChannel P l (xs r)).pmf (ys r l))
              else (sourceChannel P l (xs r)).pmf (ys r l) := fun ys => by
          rw [hpmf_ci]
          by_cases hy : (fun r => ys r jB) = yB ∧ InfoTheory.Bridge.prefixVec i (fun r => ys r jE) = e
          · rw [if_pos (by simp [hxi, hxpref, hfk, hy.1, hy.2])]
            congr 1; refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun l _ => ?_
            by_cases hlB : l = jB
            · subst l; simp [congrFun hy.1 r]
            · simp only [dite_eq_right hlB, ite_eq_right hlB]
              by_cases hlE : l = jE
              · subst l; rw [dif_pos rfl]
                by_cases hlt : r.1 < i.1
                · rw [dif_pos hlt]
                  have he : ys r jE = e ⟨r.1, hlt⟩ := by
                    have := congrFun hy.2 ⟨r.1, hlt⟩; exact this
                  simp [he]
                · rw [dif_neg hlt]
              · rw [dif_neg hlE]
          · rw [ite_eq_right (fun hc => hy ⟨congrArg (fun t => t.2.2.2.1) hc,
                congrArg (fun t => t.2.1) hc⟩)]
            have h0 : ∏ r : Fin n, ∏ l : Fin m,
                (if hB : l = jB then (if (hB ▸ ys r l) = yB r then (sourceChannel P l (xs r)).pmf (ys r l) else 0)
                 else if hE : l = jE then
                   (if hlt : r.1 < i.1 then (if (hE ▸ ys r l) = e ⟨r.1, hlt⟩ then (sourceChannel P l (xs r)).pmf (ys r l) else 0)
                    else (sourceChannel P l (xs r)).pmf (ys r l))
                 else (sourceChannel P l (xs r)).pmf (ys r l)) = 0 := by
              rw [not_and_or] at hy; rcases hy with hyB | hyE
              · have : ∃ r, ys r jB ≠ yB r := by by_contra hall; push Not at hall; exact hyB (funext hall)
                rcases this with ⟨r, hr⟩
                refine Finset.prod_eq_zero (Finset.mem_univ r) (Finset.prod_eq_zero (Finset.mem_univ jB) ?_)
                simp [hr]
              · have : ∃ r : Fin i.1, ys ⟨r.1, lt_trans r.2 i.2⟩ jE ≠ e r := by
                  by_contra hall; push Not at hall; exact hyE (funext hall)
                rcases this with ⟨⟨r, hr⟩, hne_e⟩
                refine Finset.prod_eq_zero (Finset.mem_univ ⟨r, lt_trans hr i.2⟩) (Finset.prod_eq_zero (Finset.mem_univ jE) ?_)
                rw [dif_neg hne, dif_pos rfl, dif_pos hr]
                simp [hne_e]
            rw [h0, mul_zero]
        simp_rw [hys, ← Finset.mul_sum]
        rw [← Fintype.prod_sum (fun (r : Fin n) (yr : ∀ l : Fin m, Y l) => ∏ l : Fin m,
          if hB : l = jB then (if (hB ▸ yr l) = yB r then (sourceChannel P l (xs r)).pmf (yr l) else 0)
          else if hE : l = jE then
            (if hlt : r.1 < i.1 then (if (hE ▸ yr l) = e ⟨r.1, hlt⟩ then (sourceChannel P l (xs r)).pmf (yr l) else 0)
             else (sourceChannel P l (xs r)).pmf (yr l))
          else (sourceChannel P l (xs r)).pmf (yr l)), mul_assoc]
        congr 1
        -- Evaluate ∑_{y_r} ∏_l ... for each r
        have hr_eval : ∀ r : Fin n,
            (∑ yr : (∀ l : Fin m, Y l), ∏ l : Fin m,
              (if hB : l = jB then (if (hB ▸ yr l) = yB r then (sourceChannel P l (xs r)).pmf (yr l) else 0)
               else if hE : l = jE then
                 (if hlt : r.1 < i.1 then (if (hE ▸ yr l) = e ⟨r.1, hlt⟩ then (sourceChannel P l (xs r)).pmf (yr l) else 0)
                  else (sourceChannel P l (xs r)).pmf (yr l))
               else (sourceChannel P l (xs r)).pmf (yr l))) =
            (sourceChannel P jB (xs r)).pmf (yB r) *
              (if hlt : r.1 < i.1 then (sourceChannel P jE (xs r)).pmf (e ⟨r.1, hlt⟩) else 1) := fun r => by
          rw [← Fintype.prod_sum (fun (l : Fin m) (yrl : Y l) =>
            if hB : l = jB then (if (hB ▸ yrl) = yB r then (sourceChannel P l (xs r)).pmf yrl else 0)
            else if hE : l = jE then
              (if hlt : r.1 < i.1 then (if (hE ▸ yrl) = e ⟨r.1, hlt⟩ then (sourceChannel P l (xs r)).pmf yrl else 0)
               else (sourceChannel P l (xs r)).pmf yrl)
            else (sourceChannel P l (xs r)).pmf yrl)]
          have h1 : ∀ l : Fin m,
              (∑ yrl : Y l,
                if hB : l = jB then (if (hB ▸ yrl) = yB r then (sourceChannel P l (xs r)).pmf yrl else 0)
                else if hE : l = jE then
                  (if hlt : r.1 < i.1 then (if (hE ▸ yrl) = e ⟨r.1, hlt⟩ then (sourceChannel P l (xs r)).pmf yrl else 0)
                   else (sourceChannel P l (xs r)).pmf yrl)
                else (sourceChannel P l (xs r)).pmf yrl) =
              if l = jB then (sourceChannel P jB (xs r)).pmf (yB r)
              else if l = jE then (if hlt : r.1 < i.1 then (sourceChannel P jE (xs r)).pmf (e ⟨r.1, hlt⟩) else 1)
              else 1 := fun l => by
            by_cases hlB : l = jB
            · subst l; simp
            · simp only [dite_eq_right hlB, ite_eq_right hlB]
              by_cases hlE : l = jE
              · subst l; rw [if_pos rfl]
                by_cases hlt : r.1 < i.1
                · simp [hlB, hlt]
                · simp [hlB, hlt, ProbDist.sum_one]
              · simp [hlB, hlE, ProbDist.sum_one]
          simp_rw [h1]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ jB)]
          simp only [↓reduceIte]; congr 1
          rw [Finset.prod_eq_single jE]
          · simp [hne]
          · intro l hl hneE
            have hneB : l ≠ jB := (Finset.mem_erase.mp hl).1
            simp [hneB, hneE]
          · intro h; exact absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ jE⟩) h
        simp_rw [hr_eval, Finset.prod_mul_distrib]; congr 1
        -- Match ∏ r : Fin n, (if hlt : r.1 < i.1 then ... else 1) with ∏ r : Fin i.1, ...
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin n => r.1 < i.1)]
        have hge : ∏ r ∈ Finset.univ.filter (fun r : Fin n => ¬ r.1 < i.1),
            (if hlt : r.1 < i.1 then (sourceChannel P jE (xs r)).pmf (e ⟨r.1, hlt⟩) else 1) = 1 :=
          Finset.prod_eq_one fun r hr => by rw [dif_neg (Finset.mem_filter.mp hr).2]
        rw [hge, mul_one]
        refine Finset.prod_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (congrArg (fun t : Fin i.1 => t.1) h))
          (fun ⟨r, hr⟩ _ => ⟨⟨r, lt_trans hr i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩)
          (fun r hr => by
            have hlt : r.1 < i.1 := (Finset.mem_filter.mp hr).2
            rw [dif_pos hlt]
            have hxr : xs r = xpref ⟨r.1, hlt⟩ := by rw [← hxpref]; rfl
            rw [hxr])
      · rw [if_neg hx]
        refine Finset.sum_eq_zero fun ys _ => ?_
        rw [if_neg]; intro hc; apply hx
        exact Prod.ext (Prod.mk.inj hc).1 (Prod.ext (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hc).2).2).1
          (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hc).2).2).2).2)
    have hR : (Pn.map (fun z => ((z i).1,
        (InfoTheory.Bridge.prefixVec i (fun r => (z r).1), (fun r => (z r).2 jB, F z))))).pmf (xi, (xpref, yB, fk)) =
        ∑ xs : Fin n → X, if (xs i, InfoTheory.Bridge.prefixVec i xs, f xs) = (xi, xpref, fk) then
          (∏ r : Fin n, P.fst.pmf (xs r)) * (∏ r : Fin n, (sourceChannel P jB (xs r)).pmf (yB r))
        else 0 := by
      dsimp only [ProbDist.map]
      rw [Fintype.sum_equiv eXY _ (fun p =>
        if (p.1 i, (InfoTheory.Bridge.prefixVec i p.1, (fun r => p.2 r jB, f p.1))) = (xi, (xpref, yB, fk)) then
          Pn.pmf (eXY.symm p) else 0) (fun z => by simp [eXY, F])]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun xs _ => ?_
      by_cases hx : (xs i, InfoTheory.Bridge.prefixVec i xs, f xs) = (xi, xpref, fk)
      · rw [if_pos hx]
        have hxpref : InfoTheory.Bridge.prefixVec i xs = xpref := (Prod.mk.inj (Prod.mk.inj hx).2).1
        have hxi : xs i = xi := (Prod.mk.inj hx).1
        have hfk : f xs = fk := (Prod.mk.inj (Prod.mk.inj hx).2).2
        have hys : ∀ ys : Fin n → ∀ l : Fin m, Y l,
            (if (xs i, (InfoTheory.Bridge.prefixVec i xs, (fun r => ys r jB, f xs))) = (xi, (xpref, yB, fk)) then
              Pn.pmf (eXY.symm (xs, ys)) else 0) =
            (∏ r : Fin n, P.fst.pmf (xs r)) *
            ∏ r : Fin n, ∏ l : Fin m,
              if hB : l = jB then (if (hB ▸ ys r l) = yB r then (sourceChannel P l (xs r)).pmf (ys r l) else 0)
              else (sourceChannel P l (xs r)).pmf (ys r l) := fun ys => by
          rw [hpmf_ci]
          by_cases hy : (fun r => ys r jB) = yB
          · rw [if_pos (by simp [hxi, hxpref, hfk, hy])]
            congr 1; refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun l _ => ?_
            by_cases hlB : l = jB
            · subst l; simp [congrFun hy r]
            · simp [hlB]
          · rw [if_neg (fun hc => hy (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hc).2).2).1)]
            have : ∃ r, ys r jB ≠ yB r := by by_contra hall; push Not at hall; exact hy (funext hall)
            rcases this with ⟨r, hr⟩
            have h0 : ∏ r : Fin n, ∏ l : Fin m,
                (if hB : l = jB then (if (hB ▸ ys r l) = yB r then (sourceChannel P l (xs r)).pmf (ys r l) else 0)
                 else (sourceChannel P l (xs r)).pmf (ys r l)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ r) (Finset.prod_eq_zero (Finset.mem_univ jB) (by simp [hr]))
            rw [h0, mul_zero]
        simp_rw [hys, ← Finset.mul_sum]
        rw [← Fintype.prod_sum (fun (r : Fin n) (yr : ∀ l : Fin m, Y l) => ∏ l : Fin m,
          if hB : l = jB then (if (hB ▸ yr l) = yB r then (sourceChannel P l (xs r)).pmf (yr l) else 0)
          else (sourceChannel P l (xs r)).pmf (yr l))]
        congr 1
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [← Fintype.prod_sum (fun (l : Fin m) (yrl : Y l) =>
          if hB : l = jB then (if (hB ▸ yrl) = yB r then (sourceChannel P l (xs r)).pmf yrl else 0)
          else (sourceChannel P l (xs r)).pmf yrl), Finset.prod_eq_single jB]
        · simp
        · intro l _ hneB; simp [hneB, ProbDist.sum_one]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hx]
        refine Finset.sum_eq_zero fun ys _ => ?_
        rw [if_neg]; intro hc; apply hx
        exact Prod.ext (Prod.mk.inj hc).1 (Prod.ext (Prod.mk.inj (Prod.mk.inj hc).2).1
          (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hc).2).2).2)
    rw [hL, hR, Finset.sum_mul]
    refine Finset.sum_congr rfl fun xs _ => ?_
    by_cases hx : (xs i, InfoTheory.Bridge.prefixVec i xs, f xs) = (xi, xpref, fk)
    · rw [if_pos hx, if_pos hx]
    · rw [if_neg hx, if_neg hx, zero_mul]
  have hce := condEntropy_eq_of_kernel_factor Q Ker hQ_fac
  dsimp only [Q] at hce
  rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hce
  exact hce

/-- The explicit single or nested envelope for the nonnegative-input-weight Class I' formula. -/
noncomputable def classIPrimeEnvelopeNonneg {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (b₀ b₂ a₁ a₃ : ℝ) : ℝ := by
  classical
  let w : Fin 4 → ℝ := ![b₀, -a₁, b₂, -a₃]
  exact if a₁ ≤ b₀ then concaveEnvelope (linearEntropyObj P w) P.fst
    else if b₀ + b₂ < a₁ then concaveEnvelope (linearEntropyObj P w) P.fst
    else
      let a₁' := a₁ - b₀
      nestedEnv (linearEntropyObj P ![0, 0, b₂ - a₁', -a₃])
        (linearEntropyObj P ![b₀, -a₁, a₁', 0]) P.fst

private theorem mutualInfo_map_second {Ω U A : Type} [Fintype Ω] [Fintype U] [Fintype A]
    (R : ProbDist Ω) (u : Ω → U) (a : Ω → A) :
    mutualInfo (R.map (fun z => (u z, a z))) =
      shannonEntropy (R.map a) - condEntropy (R.map (fun z => (a z, u z))) := by
  rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
  simp only [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
  rfl

/-- Conditional entropy difference for a product source with an arbitrary block auxiliary. -/
theorem condEntropy_diff_csiszar_prodDist {Ω U A B : Type}
    [Fintype Ω] [Fintype U] [Fintype A] [Fintype B]
    (R : ProbDist Ω) {n : ℕ} (f : (Fin n → Ω) → U) (a : Ω → A) (b : Ω → B) :
    let Rn := prodDist R n
    let V := fun (i : Fin n) (z : Fin n → Ω) =>
      (f z, InfoTheory.Bridge.prefixVec i (fun r => a (z r)),
        InfoTheory.Bridge.suffixVec i (fun r => b (z r)))
    condEntropy (Rn.map (fun z => (fun i => a (z i), f z))) -
        condEntropy (Rn.map (fun z => (fun i => b (z i), f z))) =
      ∑ i : Fin n, (condEntropy (Rn.map (fun z => (a (z i), V i z))) -
        condEntropy (Rn.map (fun z => (b (z i), V i z)))) := by
  intro Rn V
  let Q := Rn.map (fun z => (f z, fun i => a (z i), fun i => b (z i)))
  let R₀ := R.map (fun z => (a z, b z))
  have hiid : Q.map (fun t i => (t.2.1 i, t.2.2 i)) = prodDist R₀ n := by
    dsimp only [Q]
    rw [InfoTheory.Bridge.map_comp_eq]
    exact prodDist_map R (fun z => (a z, b z)) n
  have hdiff := mutualInfo_diff_csiszar Q R₀ hiid
  simp only [Q, InfoTheory.Bridge.map_comp_eq, Function.comp_apply] at hdiff
  change mutualInfo (Rn.map (fun z => (f z, fun i => a (z i)))) -
    mutualInfo (Rn.map (fun z => (f z, fun i => b (z i)))) =
      ∑ i : Fin n, (mutualInfo (Rn.map (fun z => (V i z, a (z i)))) -
        mutualInfo (Rn.map (fun z => (V i z, b (z i))))) at hdiff
  have hBlock {T : Type} [Fintype T] (t : Ω → T) :
      mutualInfo (Rn.map (fun z => (f z, fun i => t (z i)))) =
        (n : ℝ) * shannonEntropy (R.map t) -
          condEntropy (Rn.map (fun z => (fun i => t (z i), f z))) := by
    rw [mutualInfo_map_second, prodDist_map R t n, shannonEntropy_prodDist]
  have hCoord {T : Type} [Fintype T] (t : Ω → T) (i : Fin n) :
      mutualInfo (Rn.map (fun z => (V i z, t (z i)))) =
        shannonEntropy (R.map t) -
          condEntropy (Rn.map (fun z => (t (z i), V i z))) := by
    have hEval : Rn.map (fun z => t (z i)) = R.map t := calc
      _ = (Rn.map (fun z => z i)).map t := (InfoTheory.Bridge.map_comp_eq _ _ _).symm
      _ = _ := congrArg (ProbDist.map t) (prodDist_eval R n i)
    rw [mutualInfo_map_second, hEval]
  rw [hBlock a, hBlock b] at hdiff
  simp_rw [hCoord a, hCoord b, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hdiff ⊢
  linarith only [hdiff]

private theorem blockHistory_markov {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    {n K : ℕ} (f : (Fin n → X) → Fin K) (i : Fin n) :
  let Pci := condIndepCoupling P
  let Pn := prodDist Pci n
  let F : (Fin n → X × (∀ j : Fin 3, Y j)) → Fin K := fun z => f (fun i => (z i).1)
  let U_i := fun z : (Fin n → X × (∀ j : Fin 3, Y j)) =>
    (F z, InfoTheory.Bridge.prefixVec i (fun j => (z j).2 1))
  let V_i := fun z : (Fin n → X × (∀ j : Fin 3, Y j)) =>
    (F z, InfoTheory.Bridge.prefixVec i (fun j => (z j).2 1), InfoTheory.Bridge.suffixVec i (fun j => (z j).2 0))
  Pn.map (fun z => (z i).1) = P.fst ∧
  (∀ j v x y, (Pn.map (fun z => (V_i z, (z i).1, (z i).2 j))).pmf (v, x, y) =
    (Pn.map (fun z => (V_i z, (z i).1))).pmf (v, x) * (sourceChannel P j x).pmf y) ∧
  (∀ j u x y, (Pn.map (fun z => (U_i z, (z i).1, (z i).2 j))).pmf (u, x, y) =
    (Pn.map (fun z => (U_i z, (z i).1))).pmf (u, x) * (sourceChannel P j x).pmf y) := by
  classical
  intro Pci
  have hPci_fst : Pci.fst = P.fst := condIndepCoupling_fst P
  have hPci_marg : ∀ j, Pci.map (fun t => (t.1, t.2 j)) = P.map (fun t => (t.1, t.2 j)) := condIndepCoupling_marg P
  intro Pn F U_i V_i
  have hcoord_X : Pn.map (fun z => (z i).1) = P.fst := by
    have := congrArg (fun d => d.map Prod.fst) (prodDist_eval Pci n i)
    rw [InfoTheory.Bridge.map_comp_eq, ← fst_eq_map, hPci_fst] at this; exact this
  have hsc_bridge : ∀ {G : Type} [Fintype G] (g : (Fin n → X × (∀ j : Fin 3, Y j)) → G)
      (hg : ∀ z₁ z₂, (∀ r, (z₁ r).1 = (z₂ r).1) → (∀ r ≠ i, (z₁ r).2 = (z₂ r).2) → g z₁ = g z₂)
      (j : Fin 3) v x y,
      (Pn.map (fun z => (g z, (z i).1, (z i).2 j))).pmf (v, x, y) =
        (Pn.map (fun z => (g z, (z i).1))).pmf (v, x) * (sourceChannel P j x).pmf y := by
    intro G _ g hg j v x y
    refine (prodDist_otherCoords_markov Pci i g hg j v x y).trans ?_
    by_cases hx0 : 0 < P.fst.pmf x
    · congr 1
      have h1 := congrArg (fun d => d.pmf (x, y)) (sourceChannel_joint Pci j)
      have h2 := congrArg (fun d => d.pmf (x, y)) (sourceChannel_joint P j)
      rw [hPci_marg j] at h1; rw [h1] at h2
      dsimp only [jointOfChannel] at h2; rw [hPci_fst] at h2
      exact mul_left_cancel₀ hx0.ne' h2
    · have hpx0 : P.fst.pmf x = 0 := le_antisymm (not_lt.mp hx0) (P.fst.nonneg x)
      have hle : (Pn.map (fun z => (g z, (z i).1))).pmf (v, x) ≤ P.fst.pmf x := by
        rw [← hcoord_X]; have h2 : (Pn.map (fun z => (g z, (z i).1))).snd = Pn.map (fun z => (z i).1) := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [← h2]; exact Finset.single_le_sum (fun v' _ => ProbDist.nonneg _ (v', x)) (Finset.mem_univ v)
      have hvx0 : (Pn.map (fun z => (g z, (z i).1))).pmf (v, x) = 0 := le_antisymm (by linarith) (ProbDist.nonneg _ _)
      rw [hvx0, zero_mul, zero_mul]
  refine ⟨hcoord_X, hsc_bridge V_i (fun z₁ z₂ hx hy => by
      dsimp only [V_i, F, InfoTheory.Bridge.prefixVec, InfoTheory.Bridge.suffixVec]
      refine Prod.ext (congrArg f (funext hx)) (Prod.ext (funext fun r => ?_) (funext fun r => ?_))
      · exact congrFun (hy ⟨r.1, lt_trans r.2 i.2⟩ (fun hc => (ne_of_lt r.2) (congrArg (fun j : Fin n => j.1) hc))) 1
      · have hr := r.2
        have hi := i.2
        exact congrFun (hy ⟨i.1 + 1 + r.1, by omega⟩
          (fun hc => (ne_of_gt (by omega : i.1 < i.1 + 1 + r.1)) (congrArg (fun j : Fin n => j.1) hc))) 0),
    hsc_bridge U_i (fun z₁ z₂ hx hy => by
      dsimp only [U_i, F, InfoTheory.Bridge.prefixVec]
      refine Prod.ext (congrArg f (funext hx)) (funext fun r => ?_)
      exact congrFun (hy ⟨r.1, lt_trans r.2 i.2⟩ (fun hc => (ne_of_lt r.2) (congrArg (fun j : Fin n => j.1) hc))) 1)⟩

set_option maxHeartbeats 2400000 in
private theorem blockHistory_entropy_bounds {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (hln : LessNoisy (sourceChannel P 1) (sourceChannel P 2))
    {n K : ℕ} (f : (Fin n → X) → Fin K) :
  let Pci := condIndepCoupling P
  let Pn := prodDist Pci n
  let F : (Fin n → X × (∀ j : Fin 3, Y j)) → Fin K := fun z => f (fun i => (z i).1)
  let U_i := fun i : Fin n => fun z : (Fin n → X × (∀ j : Fin 3, Y j)) =>
    (F z, InfoTheory.Bridge.prefixVec i (fun j => (z j).2 1))
  let V_i := fun i : Fin n => fun z : (Fin n → X × (∀ j : Fin 3, Y j)) =>
    (F z, InfoTheory.Bridge.prefixVec i (fun j => (z j).2 1), InfoTheory.Bridge.suffixVec i (fun j => (z j).2 0))
  -- (1) H(Y_2^n | F) = ∑ i, H(Y_{2,i} | U_i)
  condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) =
    ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).2 1, U_i i z))) ∧
  -- (2) ∑ i, H(Y_{3,i} | U_i) ≤ H(Y_3^n | F)
  ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).2 2, U_i i z))) ≤
    condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z))) ∧
  -- (3) H(Y_2^n | F) - H(Y_1^n | F) = ∑ i, (H(Y_{2,i} | V_i) - H(Y_{1,i} | V_i))
  condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) -
    condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) =
    ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) -
      condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z)))) ∧
  -- (4) H(X^n | F) - H(Y_1^n | F) ≤ ∑ i, (H(X_i | V_i) - H(Y_{1,i} | V_i))
  condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) -
    condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) ≤
    ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) -
      condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z)))) ∧
  -- (5) H(X_i | V_i) - H(Y_{1,i} | V_i) ≤ H(X_i | U_i) - H(Y_{1,i} | U_i)
  (∀ i : Fin n,
    condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) - condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) ≤
    condEntropy (Pn.map (fun z => ((z i).1, U_i i z))) - condEntropy (Pn.map (fun z => ((z i).2 0, U_i i z)))) ∧
  -- (6) H(X^n | F) ≤ ∑ i, H(X_i | U_i)
  condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) ≤
    ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).1, U_i i z))) := by
  classical
  intro Pci
  have hPci_fst : Pci.fst = P.fst := condIndepCoupling_fst P
  have hPci_marg : ∀ j, Pci.map (fun t => (t.1, t.2 j)) = P.map (fun t => (t.1, t.2 j)) := condIndepCoupling_marg P
  intro Pn F U_i V_i
  have hcoord_X : ∀ i : Fin n, Pn.map (fun z => (z i).1) = P.fst := fun i => by
    have := congrArg (fun d => d.map Prod.fst) (prodDist_eval Pci n i)
    rw [InfoTheory.Bridge.map_comp_eq, ← fst_eq_map, hPci_fst] at this; exact this
  have hcoord_Y : ∀ (j : Fin 3) (i : Fin n), Pn.map (fun z => (z i).2 j) = P.map (fun t => t.2 j) := fun j i => by
    have := congrArg (fun d => d.map (fun t : X × (∀ l : Fin 3, Y l) => t.2 j)) (prodDist_eval Pci n i)
    rw [InfoTheory.Bridge.map_comp_eq] at this
    have h2 := congrArg (fun d => d.map Prod.snd) (hPci_marg j)
    rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at h2
    exact this.trans h2
  have hOutputMarg (j : Fin 3) : Pci.map (fun t => t.2 j) = P.map (fun t => t.2 j) := by
    have h := congrArg (fun d => d.map Prod.snd) (hPci_marg j)
    rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at h
    exact h
  have hOutputBlockMI (j : Fin 3) :
      mutualInfo (Pn.map (fun z => (F z, fun i => (z i).2 j))) =
        (n : ℝ) * shannonEntropy (P.map (fun t => t.2 j)) -
          condEntropy (Pn.map (fun z => (fun i => (z i).2 j, F z))) := by
    rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond', InfoTheory.Bridge.map_comp_eq]
    change shannonEntropy (Pn.map (fun z => (fun i => (z i).2 j, F z))).fst -
        condEntropy (Pn.map (fun z => (fun i => (z i).2 j, F z))) = _
    rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
    change shannonEntropy (Pn.map (fun z i => (z i).2 j)) - _ = _
    rw [prodDist_map Pci (fun t => t.2 j) n, hOutputMarg j, shannonEntropy_prodDist]
  have hGivenX (i : Fin n) {T : Type} [Fintype T]
      (g : (Fin n → X × (∀ j : Fin 3, Y j)) → T)
      (hmark : ∀ v x y, (Pn.map (fun z => (g z, (z i).1, (z i).2 0))).pmf (v, x, y) =
        (Pn.map (fun z => (g z, (z i).1))).pmf (v, x) * (sourceChannel P 0 x).pmf y) :
      condEntropy (Pn.map (fun z => ((z i).2 0, ((z i).1, g z)))) =
        ∑ x : X, P.fst.pmf x * shannonEntropy (sourceChannel P 0 x) := by
    let Q := Pn.map (fun z => ((z i).2 0, g z, (z i).1))
    have hfac : ∀ y v x, Q.pmf (y, v, x) =
        (Q.map (fun t => (t.2.1, t.2.2))).pmf (v, x) * (sourceChannel P 0 x).pmf y := by
      intro y v x
      dsimp only [Q]
      rw [InfoTheory.Bridge.map_comp_eq]
      change (Pn.map (fun z => ((z i).2 0, g z, (z i).1))).pmf (y, v, x) =
        (Pn.map (fun z => (g z, (z i).1))).pmf (v, x) * (sourceChannel P 0 x).pmf y
      rw [← hmark v x y]
      dsimp only [ProbDist.map]
      refine Finset.sum_congr rfl fun z _ => ?_
      have heq : ((z i).2 0, g z, (z i).1) = (y, v, x) ↔
          (g z, (z i).1, (z i).2 0) = (v, x, y) := by
        simp only [Prod.mk.injEq]
        tauto
      by_cases h : ((z i).2 0, g z, (z i).1) = (y, v, x)
      · rw [if_pos h, if_pos (heq.mp h)]
      · rw [if_neg h, if_neg (fun hn => h (heq.mpr hn))]
    have h := condEntropy_eq_channel_of_factor Q (sourceChannel P 0) hfac
    dsimp only [Q] at h
    rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at h
    change condEntropy (Pn.map (fun z => ((z i).2 0, ((z i).1, g z)))) =
      ∑ x : X, (Pn.map (fun z => (z i).1)).pmf x * shannonEntropy (sourceChannel P 0 x) at h
    rw [hcoord_X i] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) H(Y_2^n | F) = ∑ i, H(Y_{2,i} | U_i)
    rw [condEntropy_pi_eq_sum_prefix]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [InfoTheory.Bridge.map_comp_eq]
    have hswap := condEntropy_map_prodCongr
      (Pn.map (fun z => ((z i).2 1, (InfoTheory.Bridge.prefixVec i (fun j => (z j).2 1), F z))))
      (Equiv.refl (Y 1)) (Equiv.prodComm (Fin i.1 → Y 1) (Fin K))
    rw [InfoTheory.Bridge.map_comp_eq] at hswap
    exact hswap.symm
  · -- (2) ∑ i, H(Y_{3,i} | U_i) ≤ H(Y_3^n | F) via (LN-hist)
    let P0 := Pci.map (fun t => (t.1, t.2 1, t.2 2))
    have hB0 : P0.map (fun t => (t.1, t.2.1)) = jointOfChannel P.fst (sourceChannel P 1) := by
      dsimp only [P0]; rw [InfoTheory.Bridge.map_comp_eq]; exact (hPci_marg 1).trans (sourceChannel_joint P 1)
    have hC0 : P0.map (fun t => (t.1, t.2.2)) = jointOfChannel P.fst (sourceChannel P 2) := by
      dsimp only [P0]; rw [InfoTheory.Bridge.map_comp_eq]; exact (hPci_marg 2).trans (sourceChannel_joint P 2)
    have hln_ex := (lessNoisy_history_exchange_both P.fst (sourceChannel P 1) (sourceChannel P 2) P0 hB0 hC0 f).1 hln
    -- Convert I(F; Y_3^n) ≤ ∑ i, I(U_i; Y_{3,i}) to ∑ i, H(Y_{3,i} | U_i) ≤ H(Y_3^n | F)
    have hP0n : prodDist P0 n = Pn.map (fun z i => ((z i).1, (z i).2 1, (z i).2 2)) :=
      (prodDist_map Pci (fun t => (t.1, t.2 1, t.2 2)) n).symm
    rw [hP0n, InfoTheory.Bridge.map_comp_eq] at hln_ex
    simp_rw [InfoTheory.Bridge.map_comp_eq] at hln_ex
    have hRHS_mi : ∀ i : Fin n, mutualInfo (Pn.map (fun z => (U_i i z, (z i).2 2))) =
        shannonEntropy (P.map (fun t => t.2 2)) - condEntropy (Pn.map (fun z => ((z i).2 2, U_i i z))) := fun i => by
      rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
      have hsw : (Pn.map (fun z => (U_i i z, (z i).2 2))).map Prod.swap =
          Pn.map (fun z => ((z i).2 2, U_i i z)) := by rw [InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hsw]; congr 1
      have hfst : (Pn.map (fun z => ((z i).2 2, U_i i z))).fst = P.map (fun t => t.2 2) := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; exact hcoord_Y 2 i
      rw [hfst]
    change mutualInfo (Pn.map (fun z => (F z, fun i => (z i).2 2))) ≤
      ∑ i : Fin n, mutualInfo (Pn.map (fun z => (U_i i z, (z i).2 2))) at hln_ex
    rw [hOutputBlockMI 2] at hln_ex; simp_rw [hRHS_mi, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hln_ex
    linarith
  · exact condEntropy_diff_csiszar_prodDist Pci F (fun t => t.2 1) (fun t => t.2 0)
  · -- (4) H(X^n | F) - H(Y_1^n | F) ≤ ∑ i, (H(X_i | V_i) - H(Y_{1,i} | V_i)) via degraded_diff_le_ext!
    refine degraded_diff_le_ext Pn (P.map (fun t => (t.1, t.2 0)))
      F (fun z i => (z i).1) (fun z i => (z i).2 0) ?_
      (fun i => Fin i.1 → Y 1) (fun i => Fin K × (Fin i.1 → Y 1) × (Fin (n - 1 - i.1) → Y 0))
      (fun i z => InfoTheory.Bridge.prefixVec i (fun r => (z r).2 1)) V_i ?_ ?_ ?_
    · -- H(Y_1^n | X^n, F) = n * H(Y_1 | X)
      have hdrop : condEntropy (Pn.map (fun z => (fun r => (z r).2 0, (fun r => (z r).1, F z)))) =
          condEntropy (Pn.map (fun z => (fun r => (z r).2 0, fun r => (z r).1))) := by
        let eXF : ((Fin n → X) × Fin K) → (Fin n → X) := Prod.fst
        apply le_antisymm
        · have := InfoTheory.Bridge.condEntropy_le_map_right
            (Pn.map (fun z => (fun r => (z r).2 0, (fun r => (z r).1, F z)))) eXF
          rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
        · have := InfoTheory.Bridge.condEntropy_le_map_right
            (Pn.map (fun z => (fun r => (z r).2 0, fun r => (z r).1))) (fun xs => (xs, f xs))
          rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
      rw [hdrop]
      have hP0 : Pn.map (fun z => (fun r => (z r).2 0, fun r => (z r).1)) =
          (prodDist (P.map (fun t => (t.2 0, t.1))) n).map (fun w => (fun r => (w r).1, fun r => (w r).2)) := by
        have h2 : Pci.map (fun t => (t.2 0, t.1)) = P.map (fun t => (t.2 0, t.1)) := by
          have h := congrArg (fun d => d.map Prod.swap) (hPci_marg 0)
          rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at h
          exact h
        rw [← h2, ← prodDist_map, InfoTheory.Bridge.map_comp_eq]
        rfl
      rw [hP0, condEntropy_prodDist_pair]
      have hsw : (P.map (fun t => (t.1, t.2 0))).map Prod.swap = P.map (fun t => (t.2 0, t.1)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hsw]
    · -- hE_indep: Y_{2,<i} ⊥ X_i | (X_{<i}, Y_1^n, F)
      intro i
      exact prodDist_condIndep_prefix_indep P f 1 0 (by decide) i
    · -- hV_det: V_i = (F, Y_{2,<i}, Y_{1,>i}) is a function of (Y_{2,<i}, X_{<i}, Y_1^n, F)
      intro i
      exact ⟨fun p => (p.2.2.2, p.1, InfoTheory.Bridge.suffixVec i p.2.2.1), fun _ => rfl⟩
    · intro i
      rw [hGivenX i (V_i i) ((blockHistory_markov P f i).2.1 0)]
      have hJ := shannonEntropy_eq_add_kernel (jointOfChannel P.fst (sourceChannel P 0)) (sourceChannel P 0) (fun x y => by
        have hfst : (jointOfChannel P.fst (sourceChannel P 0)).fst = P.fst := by
          apply ProbDist.ext_pmf; funext x'; dsimp only [ProbDist.fst, jointOfChannel]
          rw [← Finset.mul_sum, (sourceChannel P 0 x').sum_one, mul_one]
        rw [hfst]; rfl)
      have hfst : (jointOfChannel P.fst (sourceChannel P 0)).fst = P.fst := by
        apply ProbDist.ext_pmf; funext x'; dsimp only [ProbDist.fst, jointOfChannel]
        rw [← Finset.mul_sum, (sourceChannel P 0 x').sum_one, mul_one]
      rw [hfst] at hJ
      have hce0 : condEntropy ((P.map (fun t => (t.1, t.2 0))).map Prod.swap) =
          shannonEntropy (jointOfChannel P.fst (sourceChannel P 0)) - shannonEntropy P.fst := by
        rw [sourceChannel_joint P 0]; unfold condEntropy
        have hsw := InfoTheory.Bridge.shannonEntropy_map_injective (jointOfChannel P.fst (sourceChannel P 0))
          (f := Prod.swap) (fun _ _ h => Prod.swap_injective h)
        have hsnd : ((jointOfChannel P.fst (sourceChannel P 0)).map Prod.swap).snd = P.fst := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]
          change (jointOfChannel P.fst (sourceChannel P 0)).map Prod.fst = P.fst
          rw [← fst_eq_map]
          exact hfst
        rw [hsw, hsnd]
      linarith
  · intro i
    have hV := condEntropy_sub_eq_cond_sub (Pn.map (fun z => ((z i).1, (z i).2 0, V_i i z)))
    have hU := condEntropy_sub_eq_cond_sub (Pn.map (fun z => ((z i).1, (z i).2 0, U_i i z)))
    simp only [InfoTheory.Bridge.map_comp_eq] at hV hU
    change condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) -
      condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) =
        condEntropy (Pn.map (fun z => ((z i).1, ((z i).2 0, V_i i z)))) -
          condEntropy (Pn.map (fun z => ((z i).2 0, ((z i).1, V_i i z)))) at hV
    change condEntropy (Pn.map (fun z => ((z i).1, U_i i z))) -
      condEntropy (Pn.map (fun z => ((z i).2 0, U_i i z))) =
        condEntropy (Pn.map (fun z => ((z i).1, ((z i).2 0, U_i i z)))) -
          condEntropy (Pn.map (fun z => ((z i).2 0, ((z i).1, U_i i z)))) at hU
    obtain ⟨_, hmarkV, hmarkU⟩ := blockHistory_markov P f i
    rw [hV, hU, hGivenX i (V_i i) (hmarkV 0), hGivenX i (U_i i) (hmarkU 0)]
    apply sub_le_sub_right
    have h := InfoTheory.Bridge.condEntropy_le_map_right
      (Pn.map (fun z => ((z i).1, ((z i).2 0, V_i i z))))
      (fun p => (p.1, p.2.1, p.2.2.1))
    rw [InfoTheory.Bridge.map_comp_eq] at h
    exact h
  · -- The input-channel version of the history exchange bound.
    have hln_id : LessNoisy (detChannel (id : X → X)) (sourceChannel P 1) :=
      identityChannel_lessNoisy (sourceChannel P 1)
    let P0 := Pci.map (fun t => (t.1, t.2 1, t.1))
    have hB0 : P0.map (fun t => (t.1, t.2.1)) = jointOfChannel P.fst (sourceChannel P 1) := by
      dsimp only [P0]; rw [InfoTheory.Bridge.map_comp_eq]; exact (hPci_marg 1).trans (sourceChannel_joint P 1)
    have hC0 : P0.map (fun t => (t.1, t.2.2)) = jointOfChannel P.fst (detChannel (id : X → X)) := by
      dsimp only [P0]; rw [InfoTheory.Bridge.map_comp_eq]
      apply ProbDist.ext_pmf; funext ⟨x1, x2⟩
      dsimp only [ProbDist.map, jointOfChannel, detChannel, pointMass, id, Function.comp_apply]
      by_cases h : x2 = x1
      · subst x2
        simp only [↓reduceIte, mul_one]
        rw [← hPci_fst, fst_eq_map]
        dsimp only [ProbDist.map]
        refine Finset.sum_congr rfl fun t _ => by
          by_cases ht : t.1 = x1 <;> simp [ht]
      · simp only [h, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [if_neg]
        intro hc
        exact h ((Prod.mk.inj hc).2.symm.trans (Prod.mk.inj hc).1)
    have hln_ex := (lessNoisy_history_exchange_both P.fst (sourceChannel P 1) (detChannel (id : X → X)) P0 hB0 hC0 f).2 hln_id
    have hP0n : prodDist P0 n = Pn.map (fun z i => ((z i).1, (z i).2 1, (z i).1)) :=
      (prodDist_map Pci (fun t => (t.1, t.2 1, t.1)) n).symm
    rw [hP0n, InfoTheory.Bridge.map_comp_eq] at hln_ex
    simp_rw [InfoTheory.Bridge.map_comp_eq] at hln_ex
    have hLHS_mi : mutualInfo (Pn.map (fun z => (F z, fun i => (z i).1))) =
        (n : ℝ) * shannonEntropy P.fst - condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) := by
      rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
      have hsw : (Pn.map (fun z => (F z, fun i => (z i).1))).map Prod.swap =
          Pn.map (fun z => (fun i => (z i).1, F z)) := by rw [InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hsw]; congr 1
      have hfst : (Pn.map (fun z => (fun i => (z i).1, F z))).fst = prodDist P.fst n := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
        have := (prodDist_map Pci Prod.fst n).symm
        rw [← fst_eq_map, hPci_fst] at this; exact this.symm
      rw [hfst, shannonEntropy_prodDist]
    have hRHS_mi : ∀ i : Fin n, mutualInfo (Pn.map (fun z => (U_i i z, (z i).1))) =
        shannonEntropy P.fst - condEntropy (Pn.map (fun z => ((z i).1, U_i i z))) := fun i => by
      rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
      have hsw : (Pn.map (fun z => (U_i i z, (z i).1))).map Prod.swap =
          Pn.map (fun z => ((z i).1, U_i i z)) := by rw [InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hsw]; congr 1
      have hfst : (Pn.map (fun z => ((z i).1, U_i i z))).fst = P.fst := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; exact hcoord_X i
      rw [hfst]
    change ∑ i : Fin n, mutualInfo (Pn.map (fun z => (U_i i z, (z i).1))) ≤
      mutualInfo (Pn.map (fun z => (F z, fun i => (z i).1))) at hln_ex
    rw [hLHS_mi] at hln_ex
    simp_rw [hRHS_mi, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hln_ex
    linarith

/-- Conditional entropy chain rule in reverse coordinate order. -/
theorem condEntropy_pi_eq_sum_suffix {A U : Type} [Fintype A] [Fintype U] {n : ℕ}
    (P : ProbDist ((Fin n → A) × U)) :
    condEntropy P = ∑ i : Fin n,
      condEntropy (P.map (fun t => (t.1 i, (InfoTheory.Bridge.suffixVec i t.1, t.2)))) := by
  let rev : (Fin n → A) ≃ (Fin n → A) := Equiv.piCongrLeft' (fun _ => A) Fin.revPerm
  let Prev := P.map (fun t => (rev t.1, t.2))
  calc
    condEntropy P = condEntropy Prev :=
      (condEntropy_map_prodCongr P rev (Equiv.refl U)).symm
    _ = ∑ i : Fin n, condEntropy (P.map (fun t => (t.1 i, (InfoTheory.Bridge.suffixVec i t.1, t.2)))) := by
      rw [condEntropy_pi_eq_sum_prefix]
      refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
      let e : (Fin i.1 → A) ≃ (Fin (n - 1 - i.rev.1) → A) :=
        { toFun := fun g j => g ⟨n - 1 - (i.rev.1 + 1 + j.1), by
            have hi := i.2
            have hj := j.2
            simp only [Fin.val_rev] at hj ⊢
            omega⟩
          invFun := fun g j => g ⟨i.1 - 1 - j.1, by
            have hi := i.2
            have hj := j.2
            simp only [Fin.val_rev]
            omega⟩
          left_inv := fun g => by
            funext ⟨j, hj⟩
            dsimp only
            congr 1
            ext
            have hi := i.2
            simp only [Fin.val_rev]
            omega
          right_inv := fun g => by
            funext ⟨j, hj⟩
            dsimp only
            congr 1
            ext
            have hi := i.2
            simp only [Fin.val_rev] at hj ⊢
            omega }
      let S := Prev.map (fun t => (t.1 i, (InfoTheory.Bridge.prefixVec i t.1, t.2)))
      have hS : S.map (fun t => (t.1, (e t.2.1, t.2.2))) =
          P.map (fun t => (t.1 i.rev, (InfoTheory.Bridge.suffixVec i.rev t.1, t.2))) := by
        dsimp only [S, Prev]
        rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
        congr 1
        funext t
        refine Prod.ext rfl (Prod.ext (funext fun ⟨j, hj⟩ => ?_) rfl)
        change t.1 ((⟨n - 1 - (i.rev.1 + 1 + j), _⟩ : Fin n).rev) =
          t.1 ⟨i.rev.1 + 1 + j, _⟩
        apply congrArg t.1
        apply Fin.ext
        have hi := i.2
        simp only [Fin.val_rev] at hj ⊢
        omega
      have h := (condEntropy_map_prodCongr S (Equiv.refl A)
        (Equiv.prodCongr e (Equiv.refl U))).symm
      change condEntropy S = condEntropy (S.map (fun t => (t.1, (e t.2.1, t.2.2)))) at h
      rw [hS] at h
      exact h

private theorem mutualInfo_jointOfChannel_entropy_gain {V X : Type} [Fintype V] [Fintype X]
    (μ : ProbDist V) (r : Channel V X) :
    mutualInfo (jointOfChannel μ r) =
      shannonEntropy (pushforward μ r) - ∑ v, μ.pmf v * shannonEntropy (r v) := by
  have hfac : ∀ v x, (jointOfChannel μ r).pmf (v, x) =
      (jointOfChannel μ r).fst.pmf v * (r v).pmf x := by
    intro v x
    rw [jointOfChannel_fst]
    rfl
  unfold mutualInfo
  rw [shannonEntropy_eq_add_kernel _ r hfac, jointOfChannel_fst]
  change shannonEntropy μ + shannonEntropy (pushforward μ r) -
    (shannonEntropy μ + ∑ v, μ.pmf v * shannonEntropy (r v)) = _
  ring

/-- Concavity gap of an output mixture is bounded by the input concavity gap. -/
lemma pushforward_mixture_gain_le_input {X Y V : Type} [Fintype X] [Fintype Y] [Fintype V]
    (ν : ProbDist V) (r : V → ProbDist X) (q : ProbDist X)
    (havg : ∀ x, q.pmf x = ∑ v, ν.pmf v * (r v).pmf x) (W : Channel X Y) :
    shannonEntropy (pushforward q W) -
        ∑ v, ν.pmf v * shannonEntropy (pushforward (r v) W) ≤
      shannonEntropy q - ∑ v, ν.pmf v * shannonEntropy (r v) := by
  classical
  let D : DMC X Y := ⟨fun x y => (W x).pmf y, fun x => (W x).nonneg, fun x => (W x).sum_one⟩
  let J := jointOfChannel ν r
  let rY : Channel V Y := fun v => pushforward (r v) W
  have hJY : ((InfoTheory.Bridge.dmcLiftRight (α := V) D).joint J).snd =
      jointOfChannel ν rY := by
    apply ProbDist.ext_pmf
    funext ⟨v, y⟩
    dsimp only [J, rY, D, InfoTheory.Bridge.dmcLiftRight, DMC.joint, jointOfChannel,
      pushforward, ProbDist.snd]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp
      ring
    · intro v' _ hne
      simp [hne]
    · simp
  have hX : pushforward ν r = q := by
    apply ProbDist.ext_pmf
    funext x
    exact (havg x).symm
  have hY : pushforward ν rY = pushforward q W := by
    apply ProbDist.ext_pmf
    funext y
    dsimp only [pushforward, ProbDist.snd, jointOfChannel, rY]
    simp_rw [havg, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  have h := InfoTheory.Bridge.mutualInfo_channel_right_le J D
  rw [hJY, mutualInfo_jointOfChannel_entropy_gain, hY] at h
  dsimp only [J] at h
  rw [mutualInfo_jointOfChannel_entropy_gain, hX] at h
  exact h

private theorem mixture_entropy_gain_nonneg {X V : Type} [Fintype X] [Fintype V]
    (ν : ProbDist V) (r : V → ProbDist X) (q : ProbDist X)
    (havg : ∀ x, q.pmf x = ∑ v, ν.pmf v * (r v).pmf x) :
    0 ≤ shannonEntropy q - ∑ v, ν.pmf v * shannonEntropy (r v) := by
  have hX : pushforward ν r = q := by
    apply ProbDist.ext_pmf
    funext x
    exact (havg x).symm
  have h := InfoTheory.Bridge.mutualInfo_nonneg (jointOfChannel ν r)
  rw [mutualInfo_jointOfChannel_entropy_gain, hX] at h
  exact h

private theorem pushforward_mixture_marginal {X Y V : Type} [Fintype X] [Fintype Y] [Fintype V]
    (ν : ProbDist V) (r : V → ProbDist X) (q : ProbDist X)
    (havg : ∀ x, q.pmf x = ∑ v, ν.pmf v * (r v).pmf x) (W : Channel X Y) :
    ∀ y, (pushforward q W).pmf y = ∑ v, ν.pmf v * (pushforward (r v) W).pmf y := by
  intro y
  dsimp only [pushforward, jointOfChannel, ProbDist.snd]
  simp_rw [havg, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => ?_
  ring

private theorem dot_singleAuxPoint_of_mixture {m : ℕ} {X U : Type} {Y : Fin m → Type}
    [Fintype X] [Fintype U] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (w : Fin (m + 1) → ℝ)
    (μ : ProbDist U) (q : U → ProbDist X) (Q : Channel X U)
    (hHX : condEntropy ((coupleAux P Q).map (fun t => (t.2.1, t.1))) =
      ∑ u, μ.pmf u * shannonEntropy (q u))
    (hHY : ∀ j, condEntropy ((coupleAux P Q).map (fun t => (t.2.2 j, t.1))) =
      ∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P j))) :
    dot w (singleAuxPoint P Q) = ∑ u, μ.pmf u * linearEntropyObj P w (q u) := by
  rw [dot, Fin.sum_univ_succ]
  simp only [singleAuxPoint, Fin.cases_zero, Fin.cases_succ]
  rw [hHX]
  simp_rw [hHY]
  unfold linearEntropyObj
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem classIPrime_block_dot {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [∀ j, Fintype (Y j)] (R : ProbDist (X × (∀ j : Fin 3, Y j)))
    (n K : ℕ) (f : (Fin n → X) → Fin K) (b₀ b₂ a₁ a₃ : ℝ) :
    let Rn := prodDist R n
    let F := fun (z : Fin n → X × (∀ j : Fin 3, Y j)) => f (fun i => (z i).1)
    dot ![b₀, -a₁, b₂, -a₃] (kSourceTuple R n K f) =
      (b₀ * condEntropy (Rn.map (fun z => (fun i => (z i).1, F z))) -
       a₁ * condEntropy (Rn.map (fun z => (fun i => (z i).2 0, F z))) +
       b₂ * condEntropy (Rn.map (fun z => (fun i => (z i).2 1, F z))) -
       a₃ * condEntropy (Rn.map (fun z => (fun i => (z i).2 2, F z)))) / n := by
  intro Rn F
  unfold dot
  rw [Fin.sum_univ_four]
  change b₀ * (condEntropy (Rn.map (fun z => (fun i => (z i).1, F z))) / n) +
    (-a₁) * (condEntropy (Rn.map (fun z => (fun i => (z i).2 0, F z))) / n) +
    b₂ * (condEntropy (Rn.map (fun z => (fun i => (z i).2 1, F z))) / n) +
    (-a₃) * (condEntropy (Rn.map (fun z => (fun i => (z i).2 2, F z))) / n) = _
  ring

set_option maxHeartbeats 3600000 in
theorem partially_degraded_classI_prime_envelope_nonneg {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (hln : LessNoisy (sourceChannel P 1) (sourceChannel P 2))
    (b₀ b₂ a₁ a₃ : ℝ) (hb0 : 0 ≤ b₀) (hb2 : 0 ≤ b₂) (ha1 : 0 ≤ a₁) (ha3 : 0 ≤ a₃) :
    let w : Fin 4 → ℝ := ![b₀, -a₁, b₂, -a₃]
    kSourceSupport P w = classIPrimeEnvelopeNonneg P b₀ b₂ a₁ a₃ ∧
      ∃ v ∈ RmBounded P 2 ((Fintype.card X + 1) ^ 2), dot w v = kSourceSupport P w := by
  classical
  have hB1 : 1 ≤ (Fintype.card X + 1) ^ 2 := Nat.succ_le_of_lt (pow_pos (Nat.succ_pos _) _)
  have hN_le : Fintype.card X + 1 ≤ (Fintype.card X + 1) ^ 2 := by nlinarith
  let Pci := condIndepCoupling P
  have hPci_fst : Pci.fst = P.fst := condIndepCoupling_fst P
  have hPci_marg : ∀ j, Pci.map (fun t => (t.1, t.2 j)) = P.map (fun t => (t.1, t.2 j)) := condIndepCoupling_marg P
  have hPci_sup : ∀ w', kSourceSupport P w' = kSourceSupport Pci w' := fun w' => (kSourceSupport_condIndepCoupling P w').symm
  let w' : Fin 4 → ℝ := ![b₀, -a₁, b₂, -a₃]
  -- Now split into the 3 subcases!
  by_cases hsub1 : a₁ ≤ b₀
  · -- Subcase 1 (b₀ ≥ a₁): single-auxiliary concaveEnvelope via U_i!
    have hsup_le : kSourceSupport P w' ≤ concaveEnvelope (linearEntropyObj P w') P.fst := by
      rw [hPci_sup]
      refine kSourceSupport_le_of_tuple_le Pci w' _ fun {n K} hn hK f => ?_
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      obtain ⟨h1, h2, _, h4, h5, h6⟩ := blockHistory_entropy_bounds P hln f
      let Pn := prodDist Pci n
      let F : (Fin n → X × (∀ j : Fin 3, Y j)) → Fin K := fun z => f (fun i => (z i).1)
      let U_i := fun i : Fin n => fun z : (Fin n → X × (∀ j : Fin 3, Y j)) =>
        (F z, InfoTheory.Bridge.prefixVec i (fun j => (z j).2 1))
      have hdot : dot w' (kSourceTuple Pci n K f) =
          (b₀ * condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) -
           a₁ * condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) +
           b₂ * condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) -
           a₃ * condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z)))) / n := by
        exact classIPrime_block_dot Pci n K f b₀ b₂ a₁ a₃
      rw [hdot, div_le_iff₀ hn_pos]
      have h45 : condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) -
          condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) ≤
          ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).1, U_i i z))) -
            condEntropy (Pn.map (fun z => ((z i).2 0, U_i i z)))) :=
        h4.trans (Finset.sum_le_sum fun i _ => h5 i)
      have hcomb : b₀ * condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) -
          a₁ * condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) +
          b₂ * condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) -
          a₃ * condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z))) ≤
          ∑ i : Fin n, (b₀ * condEntropy (Pn.map (fun z => ((z i).1, U_i i z))) -
            a₁ * condEntropy (Pn.map (fun z => ((z i).2 0, U_i i z))) +
            b₂ * condEntropy (Pn.map (fun z => ((z i).2 1, U_i i z))) -
            a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, U_i i z)))) := by
        have ha : a₁ * (condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) -
            condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z)))) ≤
            a₁ * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).1, U_i i z))) -
              condEntropy (Pn.map (fun z => ((z i).2 0, U_i i z)))) := mul_le_mul_of_nonneg_left h45 ha1
        have hb : (b₀ - a₁) * condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) ≤
            (b₀ - a₁) * ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).1, U_i i z))) :=
          mul_le_mul_of_nonneg_left h6 (by linarith)
        have hc : b₂ * condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) =
            b₂ * ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).2 1, U_i i z))) := congrArg _ h1
        have hd : a₃ * ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).2 2, U_i i z))) ≤
            a₃ * condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z))) := mul_le_mul_of_nonneg_left h2 ha3
        have hsum_rew : ∑ i : Fin n, (b₀ * condEntropy (Pn.map (fun z => ((z i).1, U_i i z))) -
            a₁ * condEntropy (Pn.map (fun z => ((z i).2 0, U_i i z))) +
            b₂ * condEntropy (Pn.map (fun z => ((z i).2 1, U_i i z))) -
            a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, U_i i z)))) =
            a₁ * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).1, U_i i z))) -
              condEntropy (Pn.map (fun z => ((z i).2 0, U_i i z)))) +
            (b₀ - a₁) * ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).1, U_i i z))) +
            b₂ * ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).2 1, U_i i z))) -
            a₃ * ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).2 2, U_i i z))) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        linarith
      refine hcomb.trans ?_
      have hterm : ∀ i : Fin n,
          b₀ * condEntropy (Pn.map (fun z => ((z i).1, U_i i z))) -
          a₁ * condEntropy (Pn.map (fun z => ((z i).2 0, U_i i z))) +
          b₂ * condEntropy (Pn.map (fun z => ((z i).2 1, U_i i z))) -
          a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, U_i i z))) ≤
          concaveEnvelope (linearEntropyObj P w') P.fst := fun i => by
        obtain ⟨hx, _, hmu⟩ := blockHistory_markov P f i
        have hce := condEntropy_single_le_concaveEnvelope P Pn (fun z => (z i).1) (fun j z => (z i).2 j) (U_i i) hx hmu w'
        rw [Fin.sum_univ_three] at hce
        change b₀ * _ + (-a₁ * _ + b₂ * _ + -a₃ * _) ≤ _ at hce
        linarith only [hce]
      calc ∑ i : Fin n, (b₀ * condEntropy (Pn.map (fun z => ((z i).1, U_i i z))) -
            a₁ * condEntropy (Pn.map (fun z => ((z i).2 0, U_i i z))) +
            b₂ * condEntropy (Pn.map (fun z => ((z i).2 1, U_i i z))) -
            a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, U_i i z))))
          ≤ ∑ _i : Fin n, concaveEnvelope (linearEntropyObj P w') P.fst := Finset.sum_le_sum fun i _ => hterm i
        _ = concaveEnvelope (linearEntropyObj P w') P.fst * n := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    -- Attained in RmBounded P 1 (|X| + 1) ⊆ RmBounded P 2 ((|X| + 1)^2)!
    obtain ⟨μ, q, havg, hval⟩ := concaveEnvelope_linear_attained P w' P.fst
    obtain ⟨Q, hHX, hHY⟩ :=
      exists_source_channel_of_convex_decomp P μ.pmf μ.nonneg μ.sum_one q (fun x => (havg x).symm)
    have hv_mem := RmBounded_mono_stages P (by omega : 1 ≤ 2) hB1
        (RmBounded_mono_cap P hN_le (singleAuxPoint_mem_RmBounded1 P Q (by simp)))
    have hv_R : Fin.cases (condEntropy ((coupleAux P Q).map (fun t => (t.2.1, t.1))))
        (fun j => condEntropy ((coupleAux P Q).map (fun t => (t.2.2 j, t.1)))) ∈ kSourceRegion P := by
      obtain ⟨C, c, _, hfeas, hv⟩ := hv_mem
      exact Rm_subset_kSourceRegion P 2 ⟨C, c, hfeas, hv⟩
    have hscore : concaveEnvelope (linearEntropyObj P w') P.fst ≤
        dot w' (singleAuxPoint P Q) := by
      rw [dot_singleAuxPoint_of_mixture P w' μ q Q hHX hHY, hval]
    have hle := dot_le_kSourceSupport P w' hv_R
    refine ⟨?_, _, hv_mem, le_antisymm hle (hsup_le.trans hscore)⟩
    simpa [classIPrimeEnvelopeNonneg, hsub1, w'] using le_antisymm hsup_le (hscore.trans hle)
  · push Not at hsub1 -- b₀ < a₁
    by_cases hsub2 : b₀ + b₂ < a₁
    · -- Subcase 2 (b₀ + b₂ < a₁): single-auxiliary concaveEnvelope via V_i!
      have hsup_le : kSourceSupport P w' ≤ concaveEnvelope (linearEntropyObj P w') P.fst := by
        rw [hPci_sup]
        refine kSourceSupport_le_of_tuple_le Pci w' _ fun {n K} hn hK f => ?_
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        obtain ⟨_, h2, h3, h4, _, _⟩ := blockHistory_entropy_bounds P hln f
        let Pn := prodDist Pci n
        let F : (Fin n → X × (∀ j : Fin 3, Y j)) → Fin K := fun z => f (fun i => (z i).1)
        let U_i := fun i : Fin n => fun z : (Fin n → X × (∀ j : Fin 3, Y j)) =>
          (F z, InfoTheory.Bridge.prefixVec i (fun j => (z j).2 1))
        let V_i := fun i : Fin n => fun z : (Fin n → X × (∀ j : Fin 3, Y j)) =>
          (F z, InfoTheory.Bridge.prefixVec i (fun j => (z j).2 1), InfoTheory.Bridge.suffixVec i (fun j => (z j).2 0))
        have hdot : dot w' (kSourceTuple Pci n K f) =
            (b₀ * condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) -
             a₁ * condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) +
             b₂ * condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) -
             a₃ * condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z)))) / n := by
          exact classIPrime_block_dot Pci n K f b₀ b₂ a₁ a₃
        rw [hdot, div_le_iff₀ hn_pos]
        -- -H(Y_3^n | F) ≤ -∑ H(Y_{3,i} | U_i) ≤ -∑ H(Y_{3,i} | V_i)
        have h2V : ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).2 2, V_i i z))) ≤
            condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z))) := by
          refine le_trans (Finset.sum_le_sum fun i _ => ?_) h2
          have := InfoTheory.Bridge.condEntropy_le_map_right (Pn.map (fun z => ((z i).2 2, V_i i z))) (fun v => (v.1, v.2.1))
          rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
        -- -H(Y_1^n | F) ≤ -∑ H(Y_{1,i} | V_i) (reverse chain rule + conditioning reduces entropy!)
        have hY1V : ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) ≤
            condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) := by
          rw [condEntropy_pi_eq_sum_suffix]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [InfoTheory.Bridge.map_comp_eq]
          have h := InfoTheory.Bridge.condEntropy_le_map_right
            (Pn.map (fun z => ((z i).2 0, V_i i z))) (fun v => (v.2.2, v.1))
          rw [InfoTheory.Bridge.map_comp_eq] at h
          exact h
        have hcomb : b₀ * condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) -
            a₁ * condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) +
            b₂ * condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) -
            a₃ * condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z))) ≤
            ∑ i : Fin n, (b₀ * condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) -
              a₁ * condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) +
              b₂ * condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) -
              a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, V_i i z)))) := by
          have ha := mul_le_mul_of_nonneg_left h4 hb0
          have hb : b₂ * (condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) -
              condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z)))) =
              b₂ * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) -
                condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z)))) := congrArg _ h3
          have hc := mul_le_mul_of_nonneg_left hY1V (by linarith : 0 ≤ a₁ - b₀ - b₂)
          have hd := mul_le_mul_of_nonneg_left h2V ha3
          have hsum_rew : ∑ i : Fin n, (b₀ * condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) -
              a₁ * condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) +
              b₂ * condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) -
              a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, V_i i z)))) =
              b₀ * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) -
                condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z)))) +
              b₂ * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) -
                condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z)))) -
              (a₁ - b₀ - b₂) * ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) -
              a₃ * ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).2 2, V_i i z))) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          linarith
        refine hcomb.trans ?_
        have hterm : ∀ i : Fin n,
            b₀ * condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) -
            a₁ * condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) +
            b₂ * condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) -
            a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, V_i i z))) ≤
            concaveEnvelope (linearEntropyObj P w') P.fst := fun i => by
          obtain ⟨hx, hmv, _⟩ := blockHistory_markov P f i
          have hce := condEntropy_single_le_concaveEnvelope P Pn (fun z => (z i).1) (fun j z => (z i).2 j) (V_i i) hx hmv w'
          rw [Fin.sum_univ_three] at hce
          change b₀ * _ + (-a₁ * _ + b₂ * _ + -a₃ * _) ≤ _ at hce
          linarith only [hce]
        calc ∑ i : Fin n, (b₀ * condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) -
              a₁ * condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) +
              b₂ * condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) -
              a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, V_i i z))))
            ≤ ∑ _i : Fin n, concaveEnvelope (linearEntropyObj P w') P.fst := Finset.sum_le_sum fun i _ => hterm i
          _ = concaveEnvelope (linearEntropyObj P w') P.fst * n := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      obtain ⟨μ, q, havg, hval⟩ := concaveEnvelope_linear_attained P w' P.fst
      obtain ⟨Q, hHX, hHY⟩ :=
        exists_source_channel_of_convex_decomp P μ.pmf μ.nonneg μ.sum_one q (fun x => (havg x).symm)
      have hv_mem := RmBounded_mono_stages P (by omega : 1 ≤ 2) hB1
        (RmBounded_mono_cap P hN_le (singleAuxPoint_mem_RmBounded1 P Q (by simp)))
      have hv_R : Fin.cases (condEntropy ((coupleAux P Q).map (fun t => (t.2.1, t.1))))
          (fun j => condEntropy ((coupleAux P Q).map (fun t => (t.2.2 j, t.1)))) ∈ kSourceRegion P := by
        obtain ⟨C, c, _, hfeas, hv⟩ := hv_mem
        exact Rm_subset_kSourceRegion P 2 ⟨C, c, hfeas, hv⟩
      have hscore : concaveEnvelope (linearEntropyObj P w') P.fst ≤
          dot w' (singleAuxPoint P Q) := by
        rw [dot_singleAuxPoint_of_mixture P w' μ q Q hHX hHY, hval]
      have hle := dot_le_kSourceSupport P w' hv_R
      refine ⟨?_, _, hv_mem, le_antisymm hle (hsup_le.trans hscore)⟩
      simpa [classIPrimeEnvelopeNonneg, not_le.mpr hsub1, hsub2, w'] using
        le_antisymm hsup_le (hscore.trans hle)
    · -- Subcase 3 (b₀ < a₁ ≤ b₀ + b₂): nestedEnv with a₁' = a₁ - b₀ ∈ (0, b₂]!
      push Not at hsub2
      set a₁' := a₁ - b₀
      let aU : Fin 4 → ℝ := ![0, 0, b₂ - a₁', -a₃]
      let aV : Fin 4 → ℝ := ![b₀, -a₁, a₁', 0]
      have hsup_le : kSourceSupport P w' ≤ nestedEnv (linearEntropyObj P aU) (linearEntropyObj P aV) P.fst := by
        rw [hPci_sup]
        refine kSourceSupport_le_of_tuple_le Pci w' _ fun {n K} hn hK f => ?_
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        obtain ⟨h1, h2, h3, h4, _, _⟩ := blockHistory_entropy_bounds P hln f
        let Pn := prodDist Pci n
        let F : (Fin n → X × (∀ j : Fin 3, Y j)) → Fin K := fun z => f (fun i => (z i).1)
        let U_i := fun i : Fin n => fun z : (Fin n → X × (∀ j : Fin 3, Y j)) =>
          (F z, InfoTheory.Bridge.prefixVec i (fun j => (z j).2 1))
        let V_i := fun i : Fin n => fun z : (Fin n → X × (∀ j : Fin 3, Y j)) =>
          (F z, InfoTheory.Bridge.prefixVec i (fun j => (z j).2 1), InfoTheory.Bridge.suffixVec i (fun j => (z j).2 0))
        have hdot : dot w' (kSourceTuple Pci n K f) =
            (b₀ * condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) -
             a₁ * condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) +
             b₂ * condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) -
             a₃ * condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z)))) / n := by
          exact classIPrime_block_dot Pci n K f b₀ b₂ a₁ a₃
        rw [hdot, div_le_iff₀ hn_pos]
        have hcomb : b₀ * condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) -
            a₁ * condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) +
            b₂ * condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) -
            a₃ * condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z))) ≤
            ∑ i : Fin n, (((b₂ - a₁') * condEntropy (Pn.map (fun z => ((z i).2 1, U_i i z))) -
              a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, U_i i z)))) +
              (b₀ * condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) -
               a₁ * condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) +
               a₁' * condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))))) := by
          have ha : (b₂ - a₁') * condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) =
              (b₂ - a₁') * ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).2 1, U_i i z))) := congrArg _ h1
          have hb := mul_le_mul_of_nonneg_left h2 ha3
          have hc := mul_le_mul_of_nonneg_left h4 hb0
          have hd : a₁' * (condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) -
              condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z)))) =
              a₁' * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) -
                condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z)))) := congrArg _ h3
          have hsum_rew : ∑ i : Fin n, (((b₂ - a₁') * condEntropy (Pn.map (fun z => ((z i).2 1, U_i i z))) -
              a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, U_i i z)))) +
              (b₀ * condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) -
               a₁ * condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) +
               a₁' * condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))))) =
              (b₂ - a₁') * ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).2 1, U_i i z))) -
              a₃ * ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).2 2, U_i i z))) +
              b₀ * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) -
                condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z)))) +
              a₁' * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) -
                condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z)))) := by
            simp only [Finset.mul_sum]
            simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by dsimp only [a₁']; ring
          dsimp only [a₁'] at ha hd hsum_rew ⊢; linarith
        refine hcomb.trans ?_
        have hterm : ∀ i : Fin n,
            ((b₂ - a₁') * condEntropy (Pn.map (fun z => ((z i).2 1, U_i i z))) -
             a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, U_i i z)))) +
            (b₀ * condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) -
             a₁ * condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) +
             a₁' * condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z)))) ≤
            nestedEnv (linearEntropyObj P aU) (linearEntropyObj P aV) P.fst := fun i => by
          obtain ⟨hx, hmv, _⟩ := blockHistory_markov P f i
          have hne := condEntropy_pair_le_nestedEnv P Pn (fun z => (z i).1) (fun j z => (z i).2 j)
            (U_i i) (V_i i) hx hmv (fun v => (v.1, v.2.1)) (fun _ => rfl) aU aV
          rw [Fin.sum_univ_three, Fin.sum_univ_three] at hne
          change (0 * _ + (0 * _ + (b₂ - a₁') * _ + -a₃ * _)) +
            (b₀ * _ + (-a₁ * _ + a₁' * _ + 0 * _)) ≤ _ at hne
          linarith only [hne]
        calc ∑ i : Fin n, (((b₂ - a₁') * condEntropy (Pn.map (fun z => ((z i).2 1, U_i i z))) -
              a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, U_i i z)))) +
              (b₀ * condEntropy (Pn.map (fun z => ((z i).1, V_i i z))) -
               a₁ * condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) +
               a₁' * condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z)))))
            ≤ ∑ _i : Fin n, nestedEnv (linearEntropyObj P aU) (linearEntropyObj P aV) P.fst :=
              Finset.sum_le_sum fun i _ => hterm i
          _ = nestedEnv (linearEntropyObj P aU) (linearEntropyObj P aV) P.fst * n := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      -- Achievability in RmBounded P 2 ((|X| + 1)^2) via nestedEnv_linear_attained + mixture_to_NestedChain2!
      obtain ⟨μ, q, ν, r, havg1, havg2, hval, _, _, _⟩ := nestedEnv_linear_attained P aU aV P.fst
      obtain ⟨C, hcardC0, hcardC1, hHX1, hHX2, hHY1, hHY2⟩ :=
        mixture_to_NestedChain2 P μ q ν r havg1 havg2
      have hcardC (s : Fin 2) : Fintype.card (C.U s) ≤ (Fintype.card X + 1) ^ 2 := by
        fin_cases s
        · change Fintype.card (C.U 0) ≤ _
          simpa only [hcardC0, Fintype.card_fin] using hN_le
        · change Fintype.card (C.U 1) ≤ _
          simp only [hcardC1, Fintype.card_fin, pow_two, le_refl]
      -- Costs: c = ![0, 0, H(Y_2|U) - H(Y_2|V), H(X|V) + H(Y_2|U) - H(Y_2|V)]
      let HU2 := condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal 1 t)))
      let HV2 := condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal 2 t)))
      let HXV := condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 2 t)))
      let HXU := condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 1 t)))
      have hI2_nn : 0 ≤ HU2 - HV2 := by
        apply sub_nonneg.mpr
        dsimp only [HU2, HV2]
        rw [hHY1 1, hHY2 1]
        refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (μ.nonneg u)
        exact sub_nonneg.mp (mixture_entropy_gain_nonneg (ν u)
          (fun v => pushforward (r u v) (sourceChannel P 1)) (pushforward (q u) (sourceChannel P 1))
          (pushforward_mixture_marginal (ν u) (r u) (q u) (havg2 u) (sourceChannel P 1)))
      have hI2_le_step1 : HU2 - HV2 ≤ C.stageStepInfo 1 := by
        have hstep1_ge : HXU - HXV ≤ C.stageStepInfo 1 := by
          unfold NestedChain.stageStepInfo
          rw [condMutualInfo_eq_condEntropy_sub']; simp_rw [InfoTheory.Bridge.map_comp_eq]
          have hle := InfoTheory.Bridge.condEntropy_le_map_right
            (C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t)))) Prod.fst
          rw [InfoTheory.Bridge.map_comp_eq] at hle
          change condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t)))) ≤ HXV at hle
          change HXU - HXV ≤ HXU - condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t))))
          exact sub_le_sub_left hle HXU
        have hdpi : HU2 - HV2 ≤ HXU - HXV := by
          dsimp only [HU2, HV2, HXU, HXV]; rw [hHY1 1, hHY2 1, hHX1, hHX2]
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun u _ => ?_
          simp_rw [← mul_sub]
          exact mul_le_mul_of_nonneg_left
            (pushforward_mixture_gain_le_input (ν u) (r u) (q u) (havg2 u) (sourceChannel P 1)) (μ.nonneg u)
        linarith
      have hstep2 : C.stageStepInfo 2 = HXV := by
        unfold NestedChain.stageStepInfo
        rw [condMutualInfo_eq_condEntropy_sub']; simp_rw [InfoTheory.Bridge.map_comp_eq]
        have h0 : condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 3 t, C.stageVal 2 t)))) = 0 := by
          let eX : C.stageType 3 ≃ X := Equiv.cast (by unfold NestedChain.stageType; rfl)
          let M := C.joint.map (fun t => (C.stageVal 3 t, C.stageVal 2 t))
          have hmap : M.map (fun t => (eX t.1, t)) =
              C.joint.map (fun t => (t.2.1, (C.stageVal 3 t, C.stageVal 2 t))) := by
            dsimp only [M]
            rw [InfoTheory.Bridge.map_comp_eq]
            rfl
          rw [← hmap]
          exact condEntropy_eq_zero_of_det M (fun t => eX t.1)
        change HXV - condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 3 t, C.stageVal 2 t)))) = HXV
        rw [h0, sub_zero]
      let c : Fin 4 → ℝ := ![0, 0, HU2 - HV2, HXV + (HU2 - HV2)]
      have hfeas : C.FeasibleCosts c := by
        refine ⟨rfl, fun s => ?_⟩
        fin_cases s
        · change 0 ≤ c 1 - c 0 ∧ c 1 - c 0 ≤ C.stageStepInfo 0
          simp only [c, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, sub_zero]
          exact ⟨le_rfl, InfoTheory.Bridge.condMutualInfo_nonneg _⟩
        · change 0 ≤ c 2 - c 1 ∧ c 2 - c 1 ≤ C.stageStepInfo 1
          simp only [c, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons, sub_zero]
          exact ⟨hI2_nn, hI2_le_step1⟩
        · change 0 ≤ c 3 - c 2 ∧ c 3 - c 2 ≤ C.stageStepInfo 2
          rw [hstep2]
          simp only [c, Matrix.cons_val_three, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
          exact ⟨by linarith [condEntropy_nonneg (C.joint.map (fun t => (t.2.1, C.stageVal 2 t)))], by linarith⟩
      have hv_mem : C.tuple c ∈ RmBounded P 2 ((Fintype.card X + 1) ^ 2) := ⟨C, c, hcardC, hfeas, rfl⟩
      have hv_R : C.tuple c ∈ kSourceRegion P := Rm_subset_kSourceRegion P 2 ⟨C, c, hfeas, rfl⟩
      have hscore : nestedEnv (linearEntropyObj P aU) (linearEntropyObj P aV) P.fst ≤
          dot w' (C.tuple c) := by
        -- Lower-bound dot w' (C.tuple c) ≥ nestedEnv!
        have hv0 : C.tuple c 0 = HXV + (HU2 - HV2) := rfl
        have hv1 : C.tuple c 1 ≤ condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal 2 t))) + (HU2 - HV2) := by
          change Finset.univ.inf' Finset.univ_nonempty
            (fun s : Fin 4 => condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal s t))) + c s) ≤ _
          exact Finset.inf'_le _ (Finset.mem_univ (2 : Fin 4))
        have hv3 : C.tuple c 3 ≤ condEntropy (C.joint.map (fun t => (t.2.2 2, C.stageVal 1 t))) := by
          change Finset.univ.inf' Finset.univ_nonempty
            (fun s : Fin 4 => condEntropy (C.joint.map (fun t => (t.2.2 2, C.stageVal s t))) + c s) ≤ _
          refine (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 4))).trans ?_
          change _ + 0 ≤ _
          simp
        have hv2 : HU2 ≤ C.tuple c 2 := by
          change HU2 ≤ Finset.univ.inf' Finset.univ_nonempty fun s : Fin 4 =>
            condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal s t))) + c s
          rw [Finset.le_inf'_iff]; intro s _; fin_cases s
          · change HU2 ≤ condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal 0 t))) + c 0
            simp only [c, Matrix.cons_val_zero, add_zero]
            let e0 : C.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
            have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.2 1, C.stageVal 0 t))) (Equiv.refl _) e0
            rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h
            rw [← h]
            have hle := condEntropy_le_shannonEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal 1 t)))
            have hfst : (C.joint.map (fun t => (t.2.2 1, C.stageVal 1 t))).fst = C.joint.map (fun t => t.2.2 1) := by
              rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
            rwa [hfst] at hle
          · change HU2 ≤ HU2 + c 1; simp [c]
          · change HU2 ≤ HV2 + c 2; simp only [c, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]; linarith
          · change HU2 ≤ condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal 3 t))) + c 3
            simp only [c, Matrix.cons_val_three, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
            -- H(Y_2 | V) ≤ H(Y_2 | X) + H(X | V) since V - X - Y_2!
            have hY2_X : condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal 3 t))) = sourceHYGivenX P 1 := by
              let eX : C.stageType 3 ≃ X := Equiv.cast (by unfold NestedChain.stageType; simp)
              have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.2 1, C.stageVal 3 t))) (Equiv.refl _) eX
              rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
              have hm : C.joint.map ((fun p => ((Equiv.refl _) p.1, eX p.2)) ∘ fun t => (t.2.2 1, C.stageVal 3 t)) = P.map (fun t => (t.2 1, t.1)) := by
                trans (C.joint.map Prod.snd).map (fun t => (t.2 1, t.1))
                · rw [InfoTheory.Bridge.map_comp_eq]; congr 1
                · rw [C.margXY]
              rw [hm]; rfl
            rw [hY2_X]
            -- HV2 = ∑ u, μ u * ∑ v, ν u v * H(r u v W_2) ≤ H(Y_2|X) + ∑ u, μ u * ∑ v, ν u v * H(r u v) = H(Y_2|X) + HXV
            have hle_sub : HV2 ≤ sourceHYGivenX P 1 + HXV := by
              have hsub : ∀ p : ProbDist X, shannonEntropy (pushforward p (sourceChannel P 1)) ≤
                  (∑ x : X, p.pmf x * shannonEntropy (sourceChannel P 1 x)) + shannonEntropy p := fun p => by
                have hJ := shannonEntropy_eq_add_kernel (jointOfChannel p (sourceChannel P 1)) (sourceChannel P 1) (fun x y => by
                  have hfst : (jointOfChannel p (sourceChannel P 1)).fst = p := by
                    apply ProbDist.ext_pmf; funext x'; dsimp only [ProbDist.fst, jointOfChannel]
                    rw [← Finset.mul_sum, (sourceChannel P 1 x').sum_one, mul_one]
                  rw [hfst]; rfl)
                have hfst : (jointOfChannel p (sourceChannel P 1)).fst = p := by
                  apply ProbDist.ext_pmf; funext x'; dsimp only [ProbDist.fst, jointOfChannel]
                  rw [← Finset.mul_sum, (sourceChannel P 1 x').sum_one, mul_one]
                rw [hfst] at hJ
                have hle_snd : shannonEntropy (pushforward p (sourceChannel P 1)) ≤ shannonEntropy (jointOfChannel p (sourceChannel P 1)) := by
                  unfold pushforward
                  rw [snd_eq_map]
                  exact InfoTheory.Bridge.shannonEntropy_map_le Prod.snd _
                linarith
              dsimp only [HV2, HXV]; rw [hHY2 1, hHX2]
              have hsum1 :
                  (∑ u, μ.pmf u * ∑ v, (ν u).pmf v *
                    shannonEntropy (pushforward (r u v) (sourceChannel P 1))) ≤
                  ∑ u, μ.pmf u * ∑ v, (ν u).pmf v *
                    ((∑ x : X, (r u v).pmf x * shannonEntropy (sourceChannel P 1 x)) +
                      shannonEntropy (r u v)) :=
                Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hsub (r u v)) ((ν u).nonneg v)) (μ.nonneg u)
              have hrew : ∑ u, μ.pmf u * ∑ v, (ν u).pmf v * ((∑ x : X, (r u v).pmf x * shannonEntropy (sourceChannel P 1 x)) + shannonEntropy (r u v)) =
                  (∑ x : X, P.fst.pmf x * shannonEntropy (sourceChannel P 1 x)) + ∑ u, μ.pmf u * ∑ v, (ν u).pmf v * shannonEntropy (r u v) := by
                simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]; congr 1
                have hpull : ∀ u, ∑ v, (ν u).pmf v * ∑ x : X, (r u v).pmf x * shannonEntropy (sourceChannel P 1 x) =
                    ∑ x : X, (q u).pmf x * shannonEntropy (sourceChannel P 1 x) := fun u => by
                  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
                  rw [havg2 u x, Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => by ring
                simp_rw [hpull, Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
                rw [havg1 x, Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => by ring
              have hhy : ∑ x : X, P.fst.pmf x * shannonEntropy (sourceChannel P 1 x) = sourceHYGivenX P 1 := by
                have hJ := shannonEntropy_eq_add_kernel (jointOfChannel P.fst (sourceChannel P 1)) (sourceChannel P 1) (fun x y => by
                  have hfst : (jointOfChannel P.fst (sourceChannel P 1)).fst = P.fst := by
                    apply ProbDist.ext_pmf; funext x'; dsimp only [ProbDist.fst, jointOfChannel]
                    rw [← Finset.mul_sum, (sourceChannel P 1 x').sum_one, mul_one]
                  rw [hfst]; rfl)
                have hfst : (jointOfChannel P.fst (sourceChannel P 1)).fst = P.fst := by
                  apply ProbDist.ext_pmf; funext x'; dsimp only [ProbDist.fst, jointOfChannel]
                  rw [← Finset.mul_sum, (sourceChannel P 1 x').sum_one, mul_one]
                rw [hfst] at hJ
                have hce0 : sourceHYGivenX P 1 = shannonEntropy (jointOfChannel P.fst (sourceChannel P 1)) - shannonEntropy P.fst := by
                  unfold sourceHYGivenX
                  have hsw : P.map (fun t => (t.2 1, t.1)) = (jointOfChannel P.fst (sourceChannel P 1)).map Prod.swap := by
                    rw [← sourceChannel_joint P 1, InfoTheory.Bridge.map_comp_eq]; rfl
                  rw [hsw]; unfold condEntropy
                  have h1 := InfoTheory.Bridge.shannonEntropy_map_injective (jointOfChannel P.fst (sourceChannel P 1))
                    (f := Prod.swap) (fun _ _ h => Prod.swap_injective h)
                  have hsnd : ((jointOfChannel P.fst (sourceChannel P 1)).map Prod.swap).snd = P.fst := by
                    rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]
                    exact (fst_eq_map _).symm.trans hfst
                  rw [h1, hsnd]
                linarith
              linarith
            linarith
        -- Now evaluate dot w' (C.tuple c) ≥ nestedEnv!
        have hdot_ge : dot w' (C.tuple c) ≥
            (b₂ - a₁') * HU2 - a₃ * condEntropy (C.joint.map (fun t => (t.2.2 2, C.stageVal 1 t))) +
            (b₀ * HXV - a₁ * condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal 2 t))) + a₁' * HV2) := by
          unfold dot; rw [Fin.sum_univ_four]
          change _ ≤ b₀ * C.tuple c 0 + (-a₁) * C.tuple c 1 + b₂ * C.tuple c 2 + (-a₃) * C.tuple c 3
          have h1 := mul_le_mul_of_nonneg_left hv1 ha1
          have h2 := mul_le_mul_of_nonneg_left hv2 hb2
          have h3 := mul_le_mul_of_nonneg_left hv3 ha3
          dsimp only [a₁']
          have h0 := congrArg (fun t : ℝ => b₀ * t) hv0
          linarith only [h0, h1, h2, h3]
        rw [← hval]
        refine le_trans (le_of_eq ?_) hdot_ge
        dsimp only [HU2, HV2, HXV]; rw [hHY1 1, hHY1 2, hHX2, hHY2 0, hHY2 1]
        unfold linearEntropyObj
        simp_rw [Fin.sum_univ_three]
        change (∑ u, μ.pmf u *
          ((0 * shannonEntropy (q u) +
             (0 * shannonEntropy (pushforward (q u) (sourceChannel P 0)) +
              (b₂ - a₁') * shannonEntropy (pushforward (q u) (sourceChannel P 1)) +
              (-a₃) * shannonEntropy (pushforward (q u) (sourceChannel P 2)))) +
            ∑ v, (ν u).pmf v *
              (b₀ * shannonEntropy (r u v) +
                ((-a₁) * shannonEntropy (pushforward (r u v) (sourceChannel P 0)) +
                 a₁' * shannonEntropy (pushforward (r u v) (sourceChannel P 1)) +
                 0 * shannonEntropy (pushforward (r u v) (sourceChannel P 2)))))) = _
        simp only [zero_mul, zero_add, add_zero]
        simp only [mul_add, Finset.sum_add_distrib]
        have hs1 : ∑ u, μ.pmf u * ((b₂ - a₁') * shannonEntropy (pushforward (q u) (sourceChannel P 1))) =
            (b₂ - a₁') * ∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 1)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        have hs2 : ∑ u, μ.pmf u * (-a₃ * shannonEntropy (pushforward (q u) (sourceChannel P 2))) =
            -a₃ * ∑ u, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P 2)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        have hs3 : ∑ u, μ.pmf u * ∑ v, (ν u).pmf v * (b₀ * shannonEntropy (r u v)) =
            b₀ * ∑ u, μ.pmf u * ∑ v, (ν u).pmf v * shannonEntropy (r u v) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
        have hs4 : ∑ u, μ.pmf u * ∑ v, (ν u).pmf v * (-a₁ * shannonEntropy (pushforward (r u v) (sourceChannel P 0))) =
            -a₁ * ∑ u, μ.pmf u * ∑ v, (ν u).pmf v * shannonEntropy (pushforward (r u v) (sourceChannel P 0)) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
        have hs5 : ∑ u, μ.pmf u * ∑ v, (ν u).pmf v * (a₁' * shannonEntropy (pushforward (r u v) (sourceChannel P 1))) =
            a₁' * ∑ u, μ.pmf u * ∑ v, (ν u).pmf v * shannonEntropy (pushforward (r u v) (sourceChannel P 1)) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
        linarith only [hs1, hs2, hs3, hs4, hs5]
      have hle := dot_le_kSourceSupport P w' hv_R
      refine ⟨?_, C.tuple c, hv_mem, le_antisymm hle (hsup_le.trans hscore)⟩
      simpa [classIPrimeEnvelopeNonneg, not_le.mpr hsub1, not_lt.mpr hsub2, w', aU, aV, a₁'] using
        le_antisymm hsup_le (hscore.trans hle)

/-- The Class I' envelope including the negative input-weight reduction. -/
noncomputable def classIPrimeEnvelope {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j))) (w : Fin 4 → ℝ) : ℝ := by
  classical
  exact if 0 ≤ w 0 then classIPrimeEnvelopeNonneg P (w 0) (w 2) (-w 1) (-w 3)
    else
      let a₀ := -w 0
      if w 2 ≤ a₀ then ∑ j : Fin 3, w j.succ * sourceHYGivenX P j
      else a₀ * sourceHYGivenX P 1 + classIPrimeEnvelopeNonneg P 0 (w 2 - a₀) (-w 1) (-w 3)

theorem partially_degraded_classI_prime_envelope {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (hln : LessNoisy (sourceChannel P 1) (sourceChannel P 2))
    (w : Fin 4 → ℝ) (hw1 : w 1 ≤ 0) (hw2 : 0 ≤ w 2) (hw3 : w 3 ≤ 0) :
    kSourceSupport P w = classIPrimeEnvelope P w ∧
      ∃ v ∈ RmBounded P 2 ((Fintype.card X + 1) ^ 2), dot w v = kSourceSupport P w := by
  classical
  have hB1 : 1 ≤ (Fintype.card X + 1) ^ 2 := Nat.succ_le_of_lt (pow_pos (Nat.succ_pos _) _)
  have hnonneg (b₀ b₂ a₁ a₃ : ℝ) (hb0 : 0 ≤ b₀) (hb2 : 0 ≤ b₂) (ha1 : 0 ≤ a₁) (ha3 : 0 ≤ a₃) :=
    (partially_degraded_classI_prime_envelope_nonneg P hln b₀ b₂ a₁ a₃ hb0 hb2 ha1 ha3)
  unfold classIPrimeEnvelope
  by_cases hw0 : 0 ≤ w 0
  · have hweq : w = ![w 0, -(-w 1), w 2, -(-w 3)] := by funext i; fin_cases i <;> simp
    rw [if_pos hw0]
    obtain ⟨hFormula, hAttained⟩ := hnonneg (w 0) (w 2) (-w 1) (-w 3) hw0 hw2 (by linarith) (by linarith)
    rw [← hweq] at hFormula hAttained
    exact ⟨hFormula, hAttained⟩
  · rw [if_neg hw0]
    push Not at hw0
    set a₀ := -w 0
    have ha0 : 0 < a₀ := by linarith
    let w_out : Fin 3 → ℝ := fun j => w j.succ
    have hweq : w = Fin.cases (-a₀) w_out := by
      funext i; refine Fin.cases (by dsimp [a₀]; ring) (fun j => rfl) i
    by_cases h2 : w 2 ≤ a₀
    · rw [if_pos h2]
      have hge : ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => 0 < w_out j), w_out j ≤ a₀ := by
        have hsub : Finset.univ.filter (fun j : Fin 3 => 0 < w_out j) ⊆ {1} := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          fin_cases j
          · change 0 < w 1 at hj
            exact (not_lt_of_ge hw1 hj).elim
          · simp
          · change 0 < w 3 at hj
            exact (not_lt_of_ge hw3 hj).elim
        calc ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => 0 < w_out j), w_out j
            ≤ ∑ j ∈ ({1} : Finset (Fin 3)), w_out j :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by
                have : j = 1 := Finset.mem_singleton.mp ‹_›; subst this; exact hw2
          _ = w 2 := by simp [w_out]
          _ ≤ a₀ := h2
      have hsup := kSourceSupport_neg_w0_large_a0 P ha0 w_out hge
      refine ⟨?_, Fin.cases 0 (fun j => sourceHYGivenX P j),
        RmBounded_mono_stages P (by omega) hB1 (zero_encoder_mem_RmBounded P _), ?_⟩
      · rw [hweq]
        exact hsup
      · rw [hweq, hsup]
        unfold dot
        rw [Fin.sum_univ_succ]
        simp
    · rw [if_neg h2]
      push Not at h2
      obtain ⟨hFormula, vStar, hvStar_mem, hvStar_att⟩ :=
        hnonneg 0 (w 2 - a₀) (-w 1) (-w 3) le_rfl (by linarith) (by linarith) (by linarith)
      have hweq0 : Fin.cases 0 (w_out - Pi.single 1 a₀) = ![0, -(-w 1), w 2 - a₀, -(-w 3)] := by
        funext i
        refine Fin.cases (by simp) (fun j => ?_) i
        fin_cases j
        · change w_out 0 - ((Pi.single (1 : Fin 3) a₀ : Fin 3 → ℝ) 0) = -(-w 1)
          simp [w_out, Pi.single_apply]
        · change w_out 1 - ((Pi.single (1 : Fin 3) a₀ : Fin 3 → ℝ) 1) = w 2 - a₀
          simp [w_out, Pi.single_apply]
        · change w_out 2 - ((Pi.single (1 : Fin 3) a₀ : Fin 3 → ℝ) 2) = -(-w 3)
          simp [w_out, Pi.single_apply]
      rw [← hweq0] at hFormula hvStar_att
      have hj : 0 < w_out 1 := by dsimp [w_out]; linarith
      have hdom : ∀ v ∈ kSourceRegion P, ∀ j : Fin 3, 0 < w_out j →
          v j.succ - sourceHYGivenX P j ≤ v (1 : Fin 3).succ - sourceHYGivenX P 1 := by
        intro v _ j hj'
        have hj1 : j = 1 := by
          fin_cases j
          · change 0 < w 1 at hj'
            exact (not_lt_of_ge hw1 hj').elim
          · rfl
          · change 0 < w 3 at hj'
            exact (not_lt_of_ge hw3 hj').elim
        subst hj1
        exact le_rfl
      refine ⟨?_, ?_⟩
      · rw [hweq, kSourceSupport_neg_w0_dominating P ha0 w_out 1 hj hdom, hFormula]
        rfl
      · rw [hweq]
        exact RmBounded_neg_w0_dominating P ha0 w_out 1 hj hdom hvStar_mem hvStar_att

/-- **Theorem 5(b), Class I' (`w₂ ≥ 0, w₁ ≤ 0, w₃ ≤ 0`, arbitrary `w₀`)**:
    Under ONLY `LessNoisy (sourceChannel P 1) (sourceChannel P 2)` (no physical degradedness
    needed), `kSourceSupport P w` is attained in `RmBounded P 2 ((|X| + 1)^2)` (hence in `Rm P 2`). -/
theorem partially_degraded_classI_prime {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (hln : LessNoisy (sourceChannel P 1) (sourceChannel P 2))
    (w : Fin 4 → ℝ) (hw1 : w 1 ≤ 0) (hw2 : 0 ≤ w 2) (hw3 : w 3 ≤ 0) :
    ∃ v ∈ RmBounded P 2 ((Fintype.card X + 1) ^ 2), dot w v = kSourceSupport P w := by
  exact (partially_degraded_classI_prime_envelope P hln w hw1 hw2 hw3).2

/-- On the output plane, the less-noisy Class I slice has the single-auxiliary envelope
    of the signed output entropies, attained by an unbinned point. -/
theorem lessNoisy_classI_output_envelope {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (hln : LessNoisy (sourceChannel P 1) (sourceChannel P 2))
    (b₁ a₂ a₃ : ℝ) (hb1 : 0 ≤ b₁) (hb12 : b₁ ≤ a₂) (ha3 : 0 ≤ a₃) :
    let w : Fin 4 → ℝ := ![0, b₁, -a₂, -a₃]
    kSourceSupport P w = concaveEnvelope (linearEntropyObj P w) P.fst ∧
    ∃ v ∈ S1 P, v ∈ RmBounded P 1 (Fintype.card X + 1) ∧
      dot w v = kSourceSupport P w := by
  classical
  let Pci := condIndepCoupling P
  have hPci_sup : ∀ w', kSourceSupport P w' = kSourceSupport Pci w' := fun w' => (kSourceSupport_condIndepCoupling P w').symm
  let w' : Fin 4 → ℝ := ![0, b₁, -a₂, -a₃]
  have hsup_le : kSourceSupport P w' ≤ concaveEnvelope (linearEntropyObj P w') P.fst := by
    rw [hPci_sup]
    refine kSourceSupport_le_of_tuple_le Pci w' _ fun {n K} hn hK f => ?_
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    let Pn := prodDist Pci n
    let F : (Fin n → X × (∀ j : Fin 3, Y j)) → Fin K := fun z => f (fun i => (z i).1)
    let U_i := fun i : Fin n => fun z : (Fin n → X × (∀ j : Fin 3, Y j)) =>
      (F z, InfoTheory.Bridge.prefixVec i (fun j => (z j).2 1))
    let V_i := fun i : Fin n => fun z : (Fin n → X × (∀ j : Fin 3, Y j)) =>
      (F z, InfoTheory.Bridge.prefixVec i (fun j => (z j).2 1), InfoTheory.Bridge.suffixVec i (fun j => (z j).2 0))
    obtain ⟨hY2, hY3, hdiff, _, _, _⟩ := blockHistory_entropy_bounds P hln f
    have hDrop (j : Fin 3) (i : Fin n) :
        condEntropy (Pn.map (fun z => ((z i).2 j, V_i i z))) ≤
          condEntropy (Pn.map (fun z => ((z i).2 j, U_i i z))) := by
      have h := InfoTheory.Bridge.condEntropy_le_map_right
        (Pn.map (fun z => ((z i).2 j, V_i i z))) (fun v => (v.1, v.2.1))
      rw [InfoTheory.Bridge.map_comp_eq] at h
      exact h
    have hY2V := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hDrop 1 i).trans hY2.symm.le
    have hY3V := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hDrop 2 i).trans hY3
    have hcsi : condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) -
        condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) =
        ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) -
          condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z)))) := by
      have h := congrArg Neg.neg hdiff
      simp only [Finset.sum_sub_distrib, neg_sub] at h ⊢
      exact h
    have hdot : dot w' (kSourceTuple Pci n K f) =
        (b₁ * condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) -
         a₂ * condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) -
         a₃ * condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z)))) / n := by
      unfold dot kSourceTuple; rw [Fin.sum_univ_four]
      dsimp only [w', Fin.cases_zero, Fin.cases_succ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      change 0 * (condEntropy (Pn.map (fun z => (fun i => (z i).1, F z))) / n) +
        b₁ * (condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) / n) +
        (-a₂) * (condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) / n) +
        (-a₃) * (condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z))) / n) = _
      ring
    rw [hdot, div_le_iff₀ hn_pos]
    have hcomb : b₁ * condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) -
        a₂ * condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z))) -
        a₃ * condEntropy (Pn.map (fun z => (fun i => (z i).2 2, F z))) ≤
        ∑ i : Fin n, (b₁ * condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) -
          a₂ * condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) -
          a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, V_i i z)))) := by
      have ha : b₁ * (condEntropy (Pn.map (fun z => (fun i => (z i).2 0, F z))) -
          condEntropy (Pn.map (fun z => (fun i => (z i).2 1, F z)))) =
          b₁ * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) -
            condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z)))) := congrArg _ hcsi
      have hb := mul_le_mul_of_nonneg_left hY2V (by linarith : 0 ≤ a₂ - b₁)
      have hc := mul_le_mul_of_nonneg_left hY3V ha3
      have hsum_rew : ∑ i : Fin n, (b₁ * condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) -
          a₂ * condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) -
          a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, V_i i z)))) =
          b₁ * ∑ i : Fin n, (condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) -
            condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z)))) -
          (a₂ - b₁) * ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) -
          a₃ * ∑ i : Fin n, condEntropy (Pn.map (fun z => ((z i).2 2, V_i i z))) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    refine hcomb.trans ?_
    have hterm : ∀ i : Fin n,
        b₁ * condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) -
        a₂ * condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) -
        a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, V_i i z))) ≤
        concaveEnvelope (linearEntropyObj P w') P.fst := fun i => by
      obtain ⟨hcoord_X, hmv, _⟩ := blockHistory_markov P f i
      have hce := condEntropy_single_le_concaveEnvelope P Pn (fun z => (z i).1)
        (fun j z => (z i).2 j) (V_i i) hcoord_X hmv w'
      rw [Fin.sum_univ_three] at hce
      change 0 * _ + (b₁ * _ + -a₂ * _ + -a₃ * _) ≤ _ at hce
      linarith only [hce]
    calc ∑ i : Fin n, (b₁ * condEntropy (Pn.map (fun z => ((z i).2 0, V_i i z))) -
          a₂ * condEntropy (Pn.map (fun z => ((z i).2 1, V_i i z))) -
          a₃ * condEntropy (Pn.map (fun z => ((z i).2 2, V_i i z))))
        ≤ ∑ _i : Fin n, concaveEnvelope (linearEntropyObj P w') P.fst := Finset.sum_le_sum fun i _ => hterm i
      _ = concaveEnvelope (linearEntropyObj P w') P.fst * n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  obtain ⟨μ, q, havg, hval⟩ := concaveEnvelope_linear_attained P w' P.fst
  obtain ⟨Q, hHX, hHY⟩ :=
    exists_source_channel_of_convex_decomp P μ.pmf μ.nonneg μ.sum_one q (fun x => (havg x).symm)
  let v : Fin 4 → ℝ := Fin.cases (condEntropy ((coupleAux P Q).map (fun t => (t.2.1, t.1))))
    (fun j => condEntropy ((coupleAux P Q).map (fun t => (t.2.2 j, t.1))))
  have hv_S1 : v ∈ S1 P := subset_convexHull ℝ (S1Raw P)
    ⟨Fin (Fintype.card X + 1), inferInstance, Q, rfl⟩
  have hv_R1 : v ∈ RmBounded P 1 (Fintype.card X + 1) := singleAuxPoint_mem_RmBounded1 P Q (by simp)
  have hv_R : v ∈ kSourceRegion P := by
    obtain ⟨C, c, _, hfeas, hv⟩ := hv_R1
    exact Rm_subset_kSourceRegion P 1 ⟨C, c, hfeas, hv⟩
  have hEnv_le : concaveEnvelope (linearEntropyObj P w') P.fst ≤ dot w' v := by
    change _ ≤ dot w' (singleAuxPoint P Q)
    rw [dot_singleAuxPoint_of_mixture P w' μ q Q hHX hHY, hval]
  have hv_le := dot_le_kSourceSupport P w' hv_R
  exact ⟨le_antisymm hsup_le (hEnv_le.trans hv_le),
    v, hv_S1, hv_R1, le_antisymm hv_le (hsup_le.trans hEnv_le)⟩

/-- **Theorem 5(b), final assertion (`w₀ ≤ 0, 0 ≤ w₁ ≤ -w₂, w₃ ≤ 0`)**:
    Under ONLY `LessNoisy (sourceChannel P 1) (sourceChannel P 2)` (no physical degradedness
    needed), `kSourceSupport P w` is attained in `RmBounded P 1 (|X| + 1)` (and in `S1 P` when `w 0 = 0`). -/
theorem partially_degraded_classI_R1 {X : Type} {Y : Fin 3 → Type}
    [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 3, Y j)))
    (hln : LessNoisy (sourceChannel P 1) (sourceChannel P 2))
    (w : Fin 4 → ℝ) (hw0 : w 0 ≤ 0) (hw1 : 0 ≤ w 1) (hw12 : w 1 ≤ -w 2) (hw3 : w 3 ≤ 0) :
    (∃ v ∈ RmBounded P 1 (Fintype.card X + 1), dot w v = kSourceSupport P w) ∧
    (w 0 = 0 → ∃ v ∈ S1 P, dot w v = kSourceSupport P w) := by
  classical
  have hzero (b₁ a₂ a₃ : ℝ) (hb1 : 0 ≤ b₁) (hb12 : b₁ ≤ a₂) (ha3 : 0 ≤ a₃) :=
    (lessNoisy_classI_output_envelope P hln b₁ a₂ a₃ hb1 hb12 ha3).2
  refine ⟨?_, ?_⟩
  · by_cases hw0z : w 0 = 0
    · have hweq : w = ![0, w 1, -(-w 2), -(-w 3)] := by funext i; fin_cases i <;> simp [hw0z]
      rw [hweq]; obtain ⟨v, _, hvR1, hatt⟩ := hzero (w 1) (-w 2) (-w 3) hw1 hw12 (by linarith)
      exact ⟨v, hvR1, hatt⟩
    · have hw0lt : w 0 < 0 := lt_of_le_of_ne hw0 hw0z
      set a₀ := -w 0
      have ha0 : 0 < a₀ := by linarith
      let w_out : Fin 3 → ℝ := fun j => w j.succ
      have hweq : w = Fin.cases (-a₀) w_out := by
        funext i; refine Fin.cases (by dsimp [a₀]; ring) (fun j => rfl) i
      rw [hweq]
      by_cases h1 : w 1 ≤ a₀
      · have hge : ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => 0 < w_out j), w_out j ≤ a₀ := by
          have hsub : Finset.univ.filter (fun j : Fin 3 => 0 < w_out j) ⊆ {0} := by
            intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            fin_cases j
            · simp
            · change 0 < w 2 at hj
              linarith only [hj, hw1, hw12]
            · change 0 < w 3 at hj
              exact (not_lt_of_ge hw3 hj).elim
          calc ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => 0 < w_out j), w_out j
              ≤ ∑ j ∈ ({0} : Finset (Fin 3)), w_out j :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by
                  have : j = 0 := Finset.mem_singleton.mp ‹_›; subst this; exact hw1
            _ = w 1 := by simp [w_out]
            _ ≤ a₀ := h1
        have hsup := kSourceSupport_neg_w0_large_a0 P ha0 w_out hge
        refine ⟨Fin.cases 0 (fun j => sourceHYGivenX P j),
          RmBounded_mono_stages P (by omega) (by omega) (zero_encoder_mem_RmBounded P _), ?_⟩
        rw [hsup]; unfold dot; rw [Fin.sum_univ_succ]; simp
      · push Not at h1
        obtain ⟨vStar, _, hvStar_mem, hvStar_att⟩ := hzero (w 1 - a₀) (-w 2) (-w 3) (by linarith) (by linarith) (by linarith)
        have hweq0 : Fin.cases 0 (w_out - Pi.single 0 a₀) = ![0, w 1 - a₀, -(-w 2), -(-w 3)] := by
          funext i
          refine Fin.cases (by simp) (fun j => ?_) i
          fin_cases j
          · change w_out 0 - ((Pi.single (0 : Fin 3) a₀ : Fin 3 → ℝ) 0) = w 1 - a₀
            simp [w_out, Pi.single_apply]
          · change w_out 1 - ((Pi.single (0 : Fin 3) a₀ : Fin 3 → ℝ) 1) = -(-w 2)
            simp [w_out, Pi.single_apply]
          · change w_out 2 - ((Pi.single (0 : Fin 3) a₀ : Fin 3 → ℝ) 2) = -(-w 3)
            simp [w_out, Pi.single_apply]
        rw [← hweq0] at hvStar_att
        exact RmBounded_neg_w0_dominating P ha0 w_out 0 (by dsimp [w_out]; linarith)
          (fun v _ j hj => by
            have hj0 : j = 0 := by
              fin_cases j
              · rfl
              · change 0 < w 2 at hj
                linarith only [hj, hw1, hw12]
              · change 0 < w 3 at hj
                exact (not_lt_of_ge hw3 hj).elim
            subst hj0; exact le_rfl)
          hvStar_mem hvStar_att
  · intro hw0z
    have hweq : w = ![0, w 1, -(-w 2), -(-w 3)] := by funext i; fin_cases i <;> simp [hw0z]
    rw [hweq]; obtain ⟨v, hvS1, _, hatt⟩ := hzero (w 1) (-w 2) (-w 3) hw1 hw12 (by linarith)
    exact ⟨v, hvS1, hatt⟩

end InfoTheory.PaperProofs.FourSourceEntropyBinning
