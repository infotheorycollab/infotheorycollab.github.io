import Mathlib.Analysis.Calculus.MeanValue
import Lean.Util.CollectAxioms
import InfoTheory.Bridge.ContinuityAndShearer
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.Defs
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.BasicHelpers
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.InfoTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.MultiLetterTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.StochRealize
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.ParallelBinning
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.ConverseTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.BinningClosure

/-!
# Corollary 1 (`cor:three-source`) & Proposition 1 (`prop:structural`)

This file proves:
1. **Corollary 1 (`cor:three-source`)**:
   - `threeSource_w0_zero_formula`: Closed single-auxiliary formula for `s(0, b, -a)` with
     `|V| ≤ |X| + 1`.
   - `threeSource_R1_exact_nonpos_w0`: `s(w) = max_{v ∈ R₁(P)} w · v` for every `w ∈ ℝ³` with `w 0 ≤ 0`.
2. **Proposition 1 (`prop:structural`)**:
   - **(a) `source_refinement_exact`**: Exact source refinement `E(P') = E(P) + [0, H(A|X)] e₀`
     and `s_{P'}(w) = s_P(w) + H(A|X) max(w₀, 0)`.
   - **(b) `coupling_continuity_bound`**: Total-variation coupling continuity
     `|s_P(w) - s_Q(w)| ≤ |w₀| b_{k₀}(δ) + ∑_j |w_j| b_{k_j}(3 δ)`.
   - **(c) `threeSource_projection_gap_two_bits`**: Concrete 4-source witness where `s_P(w) = 0`
     while `(1, 0, 0, 1)` lies in all three 3-source projections and achieves `w · v = 2`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### Corollary 1: Single-Binned Exactness for Three-Sources on `w₀ ≤ 0` -/

/-- Helper: `Rm P 1` is closed under `binningClamp P t` for `0 ≤ t ≤ v 0` (via Remark 1). -/
lemma binningClamp_mem_Rm1 {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j)))
    {v : Fin (m + 1) → ℝ} (hv : v ∈ Rm P 1)
    {t : ℝ} (ht0 : 0 ≤ t) (htv : t ≤ v 0) :
    binningClamp P t v ∈ Rm P 1 := by
  rcases hv with ⟨C, c, ⟨hc0, hcf⟩, rfl⟩
  -- Lower c 2 from v 0 = c 2 to t (non-monotone cost c̃ = ![0, c 1, t]) and apply Remark 1!
  let ctilde : Fin 3 → ℝ := ![0, c 1, t]
  have hct0 : ctilde 0 = 0 := rfl
  have hct_nn : ∀ s : Fin 3, 0 ≤ ctilde s := by
    intro s; fin_cases s
    · exact le_rfl
    · have := (hcf 0).1; dsimp only [ctilde]; simp [hc0] at this ⊢; linarith
    · exact ht0
  have hct_step : ∀ s : Fin 2, ctilde s.succ - ctilde s.castSucc ≤ C.stageStepInfo s := by
    intro s; fin_cases s
    · have h0 := (hcf 0).2
      change c 1 - c 0 ≤ C.stageStepInfo 0 at h0
      change ctilde 1 - ctilde 0 ≤ C.stageStepInfo 0
      dsimp only [ctilde]; simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
      linarith [hc0]
    · have h1 := (hcf 1).2
      change c 2 - c 1 ≤ C.stageStepInfo 1 at h1
      change ctilde 2 - ctilde 1 ≤ C.stageStepInfo 1
      have hct2 : ctilde 2 = t := rfl
      have hct1 : ctilde 1 = c 1 := rfl
      have htv' : t ≤ c 2 := htv
      rw [hct2, hct1]; linarith [h1, htv']
  have hmonoH : ∀ (j : Fin m) (s₁ s₂ : Fin 3), s₁ ≤ s₂ →
      condEntropy (C.joint.map (fun ω => (ω.2.2 j, C.stageVal s₂ ω))) ≤
        condEntropy (C.joint.map (fun ω => (ω.2.2 j, C.stageVal s₁ ω))) := by
    intro j s₁ s₂ hle
    have h0_ge : ∀ s : Fin 3, condEntropy (C.joint.map (fun ω => (ω.2.2 j, C.stageVal s ω))) ≤
        condEntropy (C.joint.map (fun ω => (ω.2.2 j, C.stageVal 0 ω))) := fun s => by
      let eU : C.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
      have h0 := condEntropy_map_prodCongr (C.joint.map (fun ω => (ω.2.2 j, C.stageVal 0 ω))) (Equiv.refl _) eU
      rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h0
      dsimp only [Function.comp_def, Equiv.refl_apply] at h0
      have h0' : shannonEntropy (C.joint.map (fun ω => ω.2.2 j)) =
          condEntropy (C.joint.map (fun ω => (ω.2.2 j, C.stageVal 0 ω))) := h0
      rw [← h0']
      have hfst : (C.joint.map (fun ω => (ω.2.2 j, C.stageVal s ω))).fst = C.joint.map (fun ω => ω.2.2 j) := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [← hfst]; exact condEntropy_le_shannonEntropy _
    have h2_le : condEntropy (C.joint.map (fun ω => (ω.2.2 j, C.stageVal 2 ω))) ≤
        condEntropy (C.joint.map (fun ω => (ω.2.2 j, C.stageVal 1 ω))) := by
      have hcm := C.markovY
      unfold IsMarkovChain at hcm
      have hcm_j : condMutualInfo (C.joint.map (fun t => (t.1, t.2.2 j, t.2.1))) = 0 := by
        apply le_antisymm _ (InfoTheory.Bridge.condMutualInfo_nonneg _)
        have h1 := condMutualInfo_map_snd_le' (C.joint.map (fun t => (t.1, t.2.2, t.2.1))) (fun ys : ∀ k : Fin m, Y k => ys j)
        rw [InfoTheory.Bridge.map_comp_eq] at h1
        have h1' : condMutualInfo (C.joint.map (fun t => (t.1, t.2.2 j, t.2.1))) ≤
            condMutualInfo (C.joint.map (fun t => (t.1, t.2.2, t.2.1))) := h1
        have hcm' : condMutualInfo (C.joint.map (fun t => (t.1, t.2.2, t.2.1))) = 0 := by
          rw [InfoTheory.Bridge.map_comp_eq] at hcm; exact hcm
        linarith
      rw [condMutualInfo_comm', condMutualInfo_eq_condEntropy_sub',
        InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hcm_j
      have hX_eq : condEntropy (C.joint.map (fun ω => (ω.2.2 j, C.stageVal 2 ω))) =
          condEntropy (C.joint.map (fun ω => (ω.2.2 j, ω.2.1))) := by
        let eX : C.stageType 2 ≃ X := Equiv.cast (by unfold NestedChain.stageType; simp)
        have h := condEntropy_map_prodCongr (C.joint.map (fun ω => (ω.2.2 j, C.stageVal 2 ω))) (Equiv.refl _) eX
        rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
        apply congrArg condEntropy; apply congrArg (fun f => C.joint.map f)
        funext t; exact Prod.ext rfl rfl
      have hU_eq : condEntropy (C.joint.map (fun ω => (ω.2.2 j, C.stageVal 1 ω))) =
          condEntropy (C.joint.map (fun ω => (ω.2.2 j, ω.1))) := by
        let eU : C.stageType 1 ≃ (∀ s : Fin 1, C.U s) :=
          (Equiv.cast (by unfold NestedChain.stageType; simp)).trans
            { toFun := fun u s => (show C.U 0 = C.U s by rw [Subsingleton.elim s 0]) ▸ u
              invFun := fun f => f 0
              left_inv := fun _ => rfl
              right_inv := fun f => by funext i; rw [Subsingleton.elim i 0] }
        have h := condEntropy_map_prodCongr (C.joint.map (fun ω => (ω.2.2 j, C.stageVal 1 ω))) (Equiv.refl _) eU
        rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
        apply congrArg condEntropy; apply congrArg (fun f => C.joint.map f)
        funext t; refine Prod.ext rfl ?_; funext i; rw [Subsingleton.elim i 0]; rfl
      have hle_u : condEntropy (C.joint.map (fun t => (t.2.2 j, (t.1, t.2.1)))) ≤
          condEntropy (C.joint.map (fun t => (t.2.2 j, t.1))) := by
        have := InfoTheory.Bridge.condEntropy_le_map_right (C.joint.map (fun t => (t.2.2 j, (t.1, t.2.1)))) Prod.fst
        rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
      simp only [InfoTheory.Bridge.map_comp_eq] at hcm_j
      have hcm_j' : condEntropy (C.joint.map (fun t => (t.2.2 j, t.2.1))) -
          condEntropy (C.joint.map (fun t => (t.2.2 j, (t.1, t.2.1)))) = 0 := hcm_j
      rw [hX_eq, hU_eq]; linarith
    fin_cases s₁ <;> fin_cases s₂
    · exact le_rfl
    · exact h0_ge 1
    · exact h0_ge 2
    · exact absurd hle (by decide)
    · exact le_rfl
    · exact h2_le
    · exact absurd hle (by decide)
    · exact absurd hle (by decide)
    · exact le_rfl
  obtain ⟨c', hc'_feas, hc'_eq⟩ := nestedChain_monotone_equiv C ctilde ⟨hct0, hct_nn, fun s => by linarith [hct_step s]⟩ hmonoH
  have hmem : C.tuple ctilde ∈ Rm P 1 := ⟨C, c', hc'_feas, hc'_eq.symm⟩
  -- Show C.tuple ctilde = binningClamp P t (C.tuple c)
  have hteq : C.tuple ctilde = binningClamp P t (C.tuple c) := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      simp only [NestedChain.tuple, binningClamp, Fin.cases_succ]
      -- LHS = inf'_{s : Fin 3} (H(Y_j | U_s) + ctilde s)
      -- RHS = min (inf'_{s : Fin 3} (H(Y_j | U_s) + c s)) (H(Y_j | X) + t)
      have hH2 : condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal (Fin.last 2) t))) =
          sourceHYGivenX P j := by
        let eX : C.stageType (Fin.last 2) ≃ X :=
          Equiv.cast (by unfold NestedChain.stageType; simp)
        have h1 := condEntropy_map_prodCongr
          (C.joint.map (fun t => (t.2.2 j, C.stageVal (Fin.last 2) t))) (Equiv.refl _) eX
        rw [InfoTheory.Bridge.map_comp_eq] at h1
        have heq : C.joint.map ((fun ab => ((Equiv.refl (Y j)) ab.1, eX ab.2)) ∘ (fun t => (t.2.2 j, C.stageVal (Fin.last 2) t))) =
            P.map (fun t => (t.2 j, t.1)) := by
          have hmarg := congrArg (ProbDist.map (fun t : X × (∀ k : Fin m, Y k) => (t.2 j, t.1))) C.margXY
          rw [InfoTheory.Bridge.map_comp_eq] at hmarg
          rw [← hmarg]; congr 1
        rw [heq] at h1; exact h1.symm
      have hinf3 : ∀ f : Fin 3 → ℝ,
          Finset.univ.inf' Finset.univ_nonempty f = min (min (f 0) (f 1)) (f 2) := by
        intro f
        apply le_antisymm
        · rw [le_min_iff, le_min_iff]
          exact ⟨⟨Finset.inf'_le f (Finset.mem_univ 0), Finset.inf'_le f (Finset.mem_univ 1)⟩,
            Finset.inf'_le f (Finset.mem_univ 2)⟩
        · rw [Finset.le_inf'_iff]; intro s _
          fin_cases s
          · exact le_trans (min_le_left _ _) (min_le_left _ _)
          · exact le_trans (min_le_left _ _) (min_le_right _ _)
          · exact min_le_right _ _
      rw [hinf3, hinf3]
      change min (min (condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 0 t))) + 0)
            (condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 1 t))) + c 1))
            (condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal (Fin.last 2) t))) + t) =
          min (min (min (condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 0 t))) + c 0)
            (condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 1 t))) + c 1))
            (condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal (Fin.last 2) t))) + c 2))
            (sourceHYGivenX P j + t)
      rw [hc0, hH2]
      have htv' : t ≤ c 2 := htv
      rcases le_total (min (condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 0 t))) + 0)
        (condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 1 t))) + c 1)) (sourceHYGivenX P j + t) with h | h
      · rw [min_eq_left h, min_eq_left (le_trans h (by linarith)), min_eq_left h]
      · rw [min_eq_right h, min_eq_right (le_min h (by linarith))]
  rw [← hteq]
  exact hmem

/-- Construct a `NestedChain P 1` from a single reverse channel `Q : Channel X V`. -/
def nestedChainOfChannel {m : ℕ} {X V : Type} {Y : Fin m → Type}
    [Fintype X] [Fintype V] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (Q : Channel X V) :
    NestedChain P 1 where
  U := fun _ => V
  instFin := fun _ => inferInstance
  joint := (coupleAux P Q).map (fun t => (fun _ : Fin 1 => t.1, t.2))
  margXY := by
    rw [InfoTheory.Bridge.map_comp_eq]
    exact coupleAux_marg P Q
  markovY := by
    rw [InfoTheory.Bridge.map_comp_eq]
    have hm := coupleAux_isMarkovChain P Q
    unfold IsMarkovChain at hm ⊢
    rw [InfoTheory.Bridge.map_comp_eq]
    let e1 : V ≃ (Fin 1 → V) :=
      { toFun := fun v _ => v, invFun := fun f => f 0
        left_inv := fun _ => rfl, right_inv := fun f => by funext i; fin_cases i; rfl }
    rw [condMutualInfo_eq_condEntropy_sub',
      InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
    rw [condMutualInfo_eq_condEntropy_sub',
      InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hm
    have ha := condEntropy_map_prodCongr ((coupleAux P Q).map (fun t => (t.1, t.2.1))) e1 (Equiv.refl X)
    have hb := condEntropy_map_prodCongr ((coupleAux P Q).map (fun t => (t.1, (t.2.2, t.2.1)))) e1 (Equiv.refl _)
    rw [InfoTheory.Bridge.map_comp_eq] at ha hb
    dsimp only [Function.comp_def, e1, Equiv.coe_fn_mk, Equiv.refl_apply] at ha hb hm ⊢
    linarith
  markovStep := by
    intro s
    fin_cases s
    -- Prefix {k : Fin 1 // k < 0} is empty (Unique), so condMutualInfo = 0!
    unfold IsMarkovChain
    rw [InfoTheory.Bridge.map_comp_eq, condMutualInfo_eq_condEntropy_sub',
      InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
    haveI : Unique (∀ k : {k : Fin 1 // k.1 < 0}, V) :=
      ⟨⟨fun k => absurd k.2 (Nat.not_lt_zero _)⟩, fun f => funext fun k => absurd k.2 (Nat.not_lt_zero _)⟩
    have h0 : ∀ {β : Type} [Fintype β] (R : ProbDist ((∀ k : {k : Fin 1 // k.1 < 0}, V) × β)), condEntropy R = 0 := by
      intro β _ R
      apply le_antisymm _ (condEntropy_nonneg _)
      calc condEntropy R ≤ shannonEntropy R.fst := condEntropy_le_shannonEntropy R
        _ ≤ log2 (Fintype.card (∀ k : {k : Fin 1 // k.1 < 0}, V) : ℝ) := shannonEntropy_le_log2_card _
        _ = 0 := by rw [Fintype.card_unique]; simp [log2]
    rw [h0, h0, sub_zero]

/-- **Corollary 1 (`cor:three-source`), Part 1**: Single-auxiliary formula for `s(0, b, -a)`
    with `|V| ≤ |X| + 1`, attained in `Rm P 1`. -/
theorem threeSource_w0_zero_formula {X : Type} {Y : Fin 2 → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 2, Y j))) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∃ (V : Type) (_ : Fintype V) (_ : Fintype.card V ≤ Fintype.card X + 1) (Q : Channel X V),
      let J := coupleAux P Q
      kSourceSupport P ![0, b, -a] =
        b * sourceHY P 0 - a * sourceHY P 1 +
          (a * mutualInfo (J.map (fun t => (t.1, t.2.2 1))) -
           min a b * mutualInfo (J.map (fun t => (t.1, t.2.2 0))))) ∧
    (∀ (V : Type) [Fintype V] (Q : Channel X V),
      let J := coupleAux P Q
      b * sourceHY P 0 - a * sourceHY P 1 +
        (a * mutualInfo (J.map (fun t => (t.1, t.2.2 1))) -
         min a b * mutualInfo (J.map (fun t => (t.1, t.2.2 0)))) ≤
      kSourceSupport P ![0, b, -a]) ∧
    (∃ v ∈ Rm P 1, dot ![0, b, -a] v = kSourceSupport P ![0, b, -a]) := by
  classical
  -- Step 1: Achievability in Rm P 1 for ANY finite auxiliary Q : Channel X V
  have hach : ∀ (V : Type) [Fintype V] (Q : Channel X V),
      let J := coupleAux P Q
      ∃ v ∈ Rm P 1,
        b * sourceHY P 0 - a * sourceHY P 1 +
          (a * mutualInfo (J.map (fun t => (t.1, t.2.2 1))) -
           min a b * mutualInfo (J.map (fun t => (t.1, t.2.2 0)))) ≤
        dot ![0, b, -a] v := by
    intro V _ Q J
    let C := nestedChainOfChannel P Q
    have hI_eq : ∀ j : Fin 2,
        mutualInfo (J.map (fun t => (t.1, t.2.2 j))) =
        sourceHY P j - condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 1 t))) := by
      intro j
      rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
      have hfst : ((J.map (fun t => (t.1, t.2.2 j))).map Prod.swap).fst = P.map (fun t => t.2 j) := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
        have hm := congrArg (ProbDist.map (fun t : X × (∀ k : Fin 2, Y k) => t.2 j)) (coupleAux_marg P Q)
        rw [InfoTheory.Bridge.map_comp_eq] at hm; exact hm
      have hsw : condEntropy ((J.map (fun t => (t.1, t.2.2 j))).map Prod.swap) =
          condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 1 t))) := by
        rw [InfoTheory.Bridge.map_comp_eq]
        let eV : V ≃ C.stageType 1 :=
          Equiv.cast (by unfold NestedChain.stageType; dsimp only [C, nestedChainOfChannel]; simp)
        have h := condEntropy_map_prodCongr (J.map (fun t => (t.2.2 j, t.1))) (Equiv.refl _) eV
        rw [InfoTheory.Bridge.map_comp_eq] at h
        dsimp only [Function.comp_def, Equiv.refl_apply] at h
        change condEntropy (J.map (fun t => (t.2.2 j, t.1))) = _
        rw [← h]; congr 1
        symm
        refine (InfoTheory.Bridge.map_comp_eq J (fun t => (fun _ : Fin 1 => t.1, t.2))
          (fun t : (∀ s : Fin 1, C.U s) × X × (∀ k : Fin 2, Y k) => (t.2.2 j, C.stageVal 1 t))).trans ?_
        congr 1
      rw [hfst, hsw]; rfl
    have hH0 : ∀ j : Fin 2,
        condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 0 t))) = sourceHY P j := by
      intro j
      let eU : C.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
      have h := condEntropy_map_prodCongr
        (C.joint.map (fun t => (t.2.2 j, C.stageVal 0 t))) (Equiv.refl _) eU
      rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h
      dsimp only [Function.comp_def, Equiv.refl_apply] at h
      have hm : C.joint.map (fun t => t.2.2 j) = P.map (fun t => t.2 j) := by
        have h' := congrArg (ProbDist.map (fun t : X × (∀ k : Fin 2, Y k) => t.2 j)) C.margXY
        rw [InfoTheory.Bridge.map_comp_eq] at h'; exact h'
      rw [← h]; exact congrArg shannonEntropy hm
    have hH2 : ∀ j : Fin 2,
        condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 2 t))) = sourceHYGivenX P j := by
      intro j
      let eX : C.stageType 2 ≃ X := Equiv.cast (by unfold NestedChain.stageType; simp)
      have h := condEntropy_map_prodCongr
        (C.joint.map (fun t => (t.2.2 j, C.stageVal 2 t))) (Equiv.refl _) eX
      rw [InfoTheory.Bridge.map_comp_eq] at h; dsimp only [Function.comp_def, Equiv.refl_apply] at h
      have hm : C.joint.map (fun t => (t.2.2 j, eX (C.stageVal 2 t))) =
          P.map (fun t => (t.2 j, t.1)) := by
        have h' := congrArg (ProbDist.map (fun t : X × (∀ k : Fin 2, Y k) => (t.2 j, t.1))) C.margXY
        rw [InfoTheory.Bridge.map_comp_eq] at h'
        rw [← h']; congr 1
      rw [hm] at h; exact h.symm
    have hstep0 : C.stageStepInfo 0 = mutualInfo (J.map (fun t => (t.2.1, t.1))) := by
      unfold NestedChain.stageStepInfo
      -- I(X; U_1 | U_0) = I(X; V) since U_0 = Unit
      rw [condMutualInfo_eq_condEntropy_sub', mutualInfo_eq_shannon_sub_cond',
        InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
      have h1 : condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 0 t))) = shannonEntropy (J.map (fun t => (t.2.1, t.1))).fst := by
        let eU : C.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
        have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.1, C.stageVal 0 t))) (Equiv.refl _) eU
        rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h
        dsimp only [Function.comp_def, Equiv.refl_apply] at h
        rw [← h, fst_eq_map, InfoTheory.Bridge.map_comp_eq]
        have hcomp := InfoTheory.Bridge.map_comp_eq J (fun t => (fun _ : Fin 1 => t.1, t.2))
          (fun t : (∀ _ : Fin 1, C.U 0) × X × (∀ j : Fin 2, Y j) => t.2.1)
        exact congrArg shannonEntropy hcomp
      have h2 : condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 1 t, C.stageVal 0 t)))) =
          condEntropy (J.map (fun t => (t.2.1, t.1))) := by
        let eVU : (C.stageType 1 × C.stageType 0) ≃ V :=
          (Equiv.prodCongr (Equiv.cast (by unfold NestedChain.stageType; dsimp only [C, nestedChainOfChannel]; simp))
            (Equiv.cast (by unfold NestedChain.stageType; simp))).trans (Equiv.prodPUnit V)
        have h := condEntropy_map_prodCongr
          (C.joint.map (fun t => (t.2.1, (C.stageVal 1 t, C.stageVal 0 t)))) (Equiv.refl _) eVU
        rw [InfoTheory.Bridge.map_comp_eq] at h
        rw [← h]; congr 1
        refine (InfoTheory.Bridge.map_comp_eq J (fun t => (fun _ : Fin 1 => t.1, t.2))
          ((fun ab => ((Equiv.refl X) ab.1, eVU ab.2)) ∘ (fun t : (∀ s : Fin 1, C.U s) × X × (∀ k : Fin 2, Y k) => (t.2.1, (C.stageVal 1 t, C.stageVal 0 t))))).trans ?_
        congr 1
      change condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 0 t))) -
        condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 1 t, C.stageVal 0 t)))) = _
      rw [h1, h2]
    have hstep1 : C.stageStepInfo 1 = condEntropy (J.map (fun t => (t.2.1, t.1))) := by
      unfold NestedChain.stageStepInfo
      rw [condMutualInfo_eq_condEntropy_sub',
        InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
      have h1 : condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 1 t))) =
          condEntropy (J.map (fun t => (t.2.1, t.1))) := by
        let eV : C.stageType 1 ≃ V := Equiv.cast (by unfold NestedChain.stageType; dsimp only [C, nestedChainOfChannel]; simp)
        have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.1, C.stageVal 1 t))) (Equiv.refl _) eV
        rw [InfoTheory.Bridge.map_comp_eq] at h
        rw [← h]; congr 1
        refine (InfoTheory.Bridge.map_comp_eq J (fun t => (fun _ : Fin 1 => t.1, t.2))
          ((fun ab => ((Equiv.refl X) ab.1, eV ab.2)) ∘ (fun t : (∀ s : Fin 1, C.U s) × X × (∀ k : Fin 2, Y k) => (t.2.1, C.stageVal 1 t)))).trans ?_
        congr 1
      have h2 : condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t)))) = 0 := by
        apply le_antisymm _ (condEntropy_nonneg _)
        let eX : C.stageType 2 ≃ X := Equiv.cast (by unfold NestedChain.stageType; simp)
        unfold condEntropy
        have hs := InfoTheory.Bridge.shannonEntropy_map_injective
          (C.joint.map (fun t => (C.stageVal 2 t, C.stageVal 1 t)))
          (f := fun p => (eX p.1, p)) (fun a b h => (Prod.mk.inj h).2)
        rw [InfoTheory.Bridge.map_comp_eq] at hs
        have hfun : (fun p => (eX p.1, p)) ∘ (fun t => (C.stageVal 2 t, C.stageVal 1 t)) =
            (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t))) := by
          funext t; refine Prod.ext ?_ rfl
          change eX (C.stageVal 2 t) = t.2.1
          unfold NestedChain.stageVal; simp [eX]; exact cast_eq _ _
        rw [hfun] at hs
        have hsnd : (C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t)))).snd =
            C.joint.map (fun t => (C.stageVal 2 t, C.stageVal 1 t)) := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hs, hsnd, sub_self]
      change condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 1 t))) -
        condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t)))) = _
      rw [h1, h2, sub_zero]
    -- Helper: H(Y_j | X) + H(X | V) ≥ H(Y_j | V) (from H(Y_j, X | V) = H(X | V) + H(Y_j | X) ≥ H(Y_j | V))
    have hYXV : ∀ j : Fin 2,
        condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 1 t))) ≤
        sourceHYGivenX P j + condEntropy (J.map (fun t => (t.2.1, t.1))) := by
      intro j
      -- By DPI on V - X - Y_j: I(V; Y_j) ≤ I(V; X), i.e., H(Y_j) - H(Y_j | V) ≤ H(X) - H(X | V) — wait,
      -- even better: H(Y_j | V) ≤ H(Y_j, X | V) = H(X | V) + H(Y_j | X, V) = H(X | V) + H(Y_j | X)!
      have h1 : condEntropy (J.map (fun t => (t.2.2 j, t.1))) ≤
          condEntropy (J.map (fun t => ((t.2.2 j, t.2.1), t.1))) := by
        have hcr := condEntropy_chain_rule J (fun t => t.2.2 j) (fun t => t.2.1) (fun t => t.1)
        linarith [condEntropy_nonneg (J.map (fun t => (t.2.1, (t.2.2 j, t.1))))]
      have h2 : condEntropy (J.map (fun t => ((t.2.2 j, t.2.1), t.1))) =
          condEntropy (J.map (fun t => (t.2.1, t.1))) + condEntropy (J.map (fun t => (t.2.2 j, (t.2.1, t.1)))) := by
        unfold condEntropy
        have hs1 := InfoTheory.Bridge.shannonEntropy_map_injective
          (J.map (fun t => ((t.2.2 j, t.2.1), t.1)))
          (f := fun p => (p.1.1, (p.1.2, p.2)))
          (fun a b h => Prod.ext (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
            (Prod.mk.inj (Prod.mk.inj h).2).2)
        rw [InfoTheory.Bridge.map_comp_eq] at hs1
        have hs2 : (J.map (fun t => (t.2.2 j, (t.2.1, t.1)))).snd = J.map (fun t => (t.2.1, t.1)) := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        have hs3 : (J.map (fun t => ((t.2.2 j, t.2.1), t.1))).snd = (J.map (fun t => (t.2.1, t.1))).snd := by
          rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
        have hs1' : shannonEntropy (J.map (fun t => (t.2.2 j, (t.2.1, t.1)))) =
            shannonEntropy (J.map (fun t => ((t.2.2 j, t.2.1), t.1))) := hs1
        rw [← hs1', hs2, hs3]; ring
      have h3 : condEntropy (J.map (fun t => (t.2.2 j, (t.2.1, t.1)))) ≤ sourceHYGivenX P j := by
        have := InfoTheory.Bridge.condEntropy_le_map_right (J.map (fun t => (t.2.2 j, (t.2.1, t.1)))) Prod.fst
        rw [InfoTheory.Bridge.map_comp_eq] at this
        have hm : J.map (fun t => (t.2.2 j, t.2.1)) = P.map (fun t => (t.2 j, t.1)) := by
          have h' := congrArg (ProbDist.map (fun t : X × (∀ k : Fin 2, Y k) => (t.2 j, t.1))) (coupleAux_marg P Q)
          rw [InfoTheory.Bridge.map_comp_eq] at h'; exact h'
        have this' : condEntropy (J.map (fun t => (t.2.2 j, (t.2.1, t.1)))) ≤
            condEntropy (J.map (fun t => (t.2.2 j, t.2.1))) := this
        rw [hm] at this'; exact this'
      have h4 : condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 1 t))) =
          condEntropy (J.map (fun t => (t.2.2 j, t.1))) := by
        let eV : C.stageType 1 ≃ V := Equiv.cast (by unfold NestedChain.stageType; dsimp only [C, nestedChainOfChannel]; simp)
        have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.2 j, C.stageVal 1 t))) (Equiv.refl _) eV
        rw [InfoTheory.Bridge.map_comp_eq] at h
        rw [← h]; congr 1
        refine (InfoTheory.Bridge.map_comp_eq J (fun t => (fun _ : Fin 1 => t.1, t.2))
          ((fun ab => ((Equiv.refl (Y j)) ab.1, eV ab.2)) ∘ (fun t : (∀ s : Fin 1, C.U s) × X × (∀ k : Fin 2, Y k) => (t.2.2 j, C.stageVal 1 t)))).trans ?_
        congr 1
      linarith
    have hinf3 : ∀ f : Fin 3 → ℝ,
        Finset.univ.inf' Finset.univ_nonempty f = min (min (f 0) (f 1)) (f 2) := by
      intro f
      apply le_antisymm
      · rw [le_min_iff, le_min_iff]
        exact ⟨⟨Finset.inf'_le f (Finset.mem_univ 0), Finset.inf'_le f (Finset.mem_univ 1)⟩,
          Finset.inf'_le f (Finset.mem_univ 2)⟩
      · rw [Finset.le_inf'_iff]; intro s _
        fin_cases s
        · exact le_trans (min_le_left _ _) (min_le_left _ _)
        · exact le_trans (min_le_left _ _) (min_le_right _ _)
        · exact min_le_right _ _
    rcases le_total b a with hba | hab
    · -- Case a ≥ b: unbinned c = ![0, 0, H(X | V)]
      rw [min_eq_right hba]
      let c : Fin 3 → ℝ := ![0, 0, condEntropy (J.map (fun t => (t.2.1, t.1)))]
      have hfeas : C.FeasibleCosts c := by
        refine ⟨rfl, fun s => ?_⟩
        fin_cases s
        · simp [c, hstep0, InfoTheory.Bridge.mutualInfo_nonneg]
        · simp [c, hstep1, condEntropy_nonneg]
      refine ⟨C.tuple c, ⟨C, c, hfeas, rfl⟩, ?_⟩
      unfold dot; rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, zero_mul, zero_add,
        NestedChain.tuple, Fin.cases_succ, hinf3, hH0, hH2, c]
      have hv1 : min (min (sourceHY P 0 + 0) (condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal 1 t))) + 0))
            (sourceHYGivenX P 0 + condEntropy (J.map (fun t => (t.2.1, t.1)))) =
          condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal 1 t))) := by
        have hle0 : condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal 1 t))) ≤ sourceHY P 0 := by
          have := InfoTheory.Bridge.mutualInfo_nonneg (J.map (fun t => (t.1, t.2.2 0)))
          linarith [hI_eq 0]
        rw [add_zero, add_zero, min_eq_right hle0, min_eq_left (hYXV 0)]
      have hv2 : min (min (sourceHY P 1 + 0) (condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal 1 t))) + 0))
            (sourceHYGivenX P 1 + condEntropy (J.map (fun t => (t.2.1, t.1)))) =
          condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal 1 t))) := by
        have hle1 : condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal 1 t))) ≤ sourceHY P 1 := by
          have := InfoTheory.Bridge.mutualInfo_nonneg (J.map (fun t => (t.1, t.2.2 1)))
          linarith [hI_eq 1]
        rw [add_zero, add_zero, min_eq_right hle1, min_eq_left (hYXV 1)]
      change _ ≤ b * min (min (sourceHY P 0 + 0) (condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal 1 t))) + 0))
          (sourceHYGivenX P 0 + condEntropy (J.map (fun t => (t.2.1, t.1)))) +
        (-a) * min (min (sourceHY P 1 + 0) (condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal 1 t))) + 0))
          (sourceHYGivenX P 1 + condEntropy (J.map (fun t => (t.2.1, t.1))))
      rw [hv1, hv2, hI_eq 0, hI_eq 1]
      linarith
    · -- Case a ≤ b: if I(V; Y₂) ≤ I(V; Y₁) take F = const (c = ![0, 0, H(X)]); else c₁ = I(V; Y₁), c₂ = c₁ + H(X|V)
      rw [min_eq_left hab]
      by_cases hI : mutualInfo (J.map (fun t => (t.1, t.2.2 1))) ≤ mutualInfo (J.map (fun t => (t.1, t.2.2 0)))
      · -- Take c = ![0, 0, 0] on trivial chain? Actually C with c = ![0, 0, 0] doesn't give const,
        -- take Q_const : Channel X Unit, c = ![0, 0, H(X)]!
        let C0 := nestedChainOfChannel P (fun _ : X => pointMass ())
        let c0 : Fin 3 → ℝ := ![0, 0, sourceHX P]
        have hfeas0 : C0.FeasibleCosts c0 := by
          refine ⟨rfl, fun s => ?_⟩
          fin_cases s
          · simp [c0, NestedChain.stageStepInfo, InfoTheory.Bridge.condMutualInfo_nonneg]
          · refine ⟨by change 0 ≤ sourceHX P - 0; rw [sub_zero]; exact shannonEntropy_nonneg _, ?_⟩
            change sourceHX P - 0 ≤ C0.stageStepInfo 1
            rw [sub_zero]; unfold NestedChain.stageStepInfo
            rw [condMutualInfo_eq_condEntropy_sub',
              InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
            have h1 : condEntropy (C0.joint.map (fun t => (t.2.1, C0.stageVal 1 t))) = sourceHX P := by
              let eU : C0.stageType 1 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; dsimp only [C0, nestedChainOfChannel]; simp)
              have h := condEntropy_map_prodCongr (C0.joint.map (fun t => (t.2.1, C0.stageVal 1 t))) (Equiv.refl _) eU
              rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h
              dsimp only [Function.comp_def, Equiv.refl_apply] at h
              have hm : C0.joint.map (fun t => t.2.1) = P.fst := by
                have h' := congrArg (ProbDist.map Prod.fst) C0.margXY
                rw [InfoTheory.Bridge.map_comp_eq, ← fst_eq_map] at h'; exact h'
              rw [← h, hm]; rfl
            have h2 : condEntropy (C0.joint.map (fun t => (t.2.1, (C0.stageVal 2 t, C0.stageVal 1 t)))) = 0 := by
              apply le_antisymm _ (condEntropy_nonneg _)
              let eX : C0.stageType 2 ≃ X := Equiv.cast (by unfold NestedChain.stageType; simp)
              unfold condEntropy
              have hs := InfoTheory.Bridge.shannonEntropy_map_injective
                (C0.joint.map (fun t => (C0.stageVal 2 t, C0.stageVal 1 t)))
                (f := fun p => (eX p.1, p)) (fun a b h => (Prod.mk.inj h).2)
              rw [InfoTheory.Bridge.map_comp_eq] at hs
              have hfun : (fun p => (eX p.1, p)) ∘ (fun t => (C0.stageVal 2 t, C0.stageVal 1 t)) =
                  (fun t => (t.2.1, (C0.stageVal 2 t, C0.stageVal 1 t))) := by
                funext t; refine Prod.ext ?_ rfl
                change eX (C0.stageVal 2 t) = t.2.1
                unfold NestedChain.stageVal; simp [eX]; exact cast_eq _ _
              rw [hfun] at hs
              have hsnd : (C0.joint.map (fun t => (t.2.1, (C0.stageVal 2 t, C0.stageVal 1 t)))).snd =
                  C0.joint.map (fun t => (C0.stageVal 2 t, C0.stageVal 1 t)) := by
                rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
              rw [hs, hsnd, sub_self]
            change sourceHX P ≤ condEntropy (C0.joint.map (fun t => (t.2.1, C0.stageVal 1 t))) -
              condEntropy (C0.joint.map (fun t => (t.2.1, (C0.stageVal 2 t, C0.stageVal 1 t))))
            rw [h1, h2, sub_zero]
        refine ⟨C0.tuple c0, ⟨C0, c0, hfeas0, rfl⟩, ?_⟩
        -- C0.tuple c0 j.succ = H(Y_j) for j = 0, 1!
        have hC0_Y : ∀ j : Fin 2, C0.tuple c0 j.succ = sourceHY P j := by
          intro j
          simp only [NestedChain.tuple, Fin.cases_succ, hinf3, c0]
          have h0 : condEntropy (C0.joint.map (fun t => (t.2.2 j, C0.stageVal 0 t))) = sourceHY P j := by
            let eU : C0.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
            have h := condEntropy_map_prodCongr (C0.joint.map (fun t => (t.2.2 j, C0.stageVal 0 t))) (Equiv.refl _) eU
            rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h
            dsimp only [Function.comp_def, Equiv.refl_apply] at h
            have hm : C0.joint.map (fun t => t.2.2 j) = P.map (fun t => t.2 j) := by
              have h' := congrArg (ProbDist.map (fun t : X × (∀ k : Fin 2, Y k) => t.2 j)) C0.margXY
              rw [InfoTheory.Bridge.map_comp_eq] at h'; exact h'
            rw [← h, hm]; rfl
          have h1 : condEntropy (C0.joint.map (fun t => (t.2.2 j, C0.stageVal 1 t))) = sourceHY P j := by
            let eU : C0.stageType 1 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; dsimp only [C0, nestedChainOfChannel]; simp)
            have h := condEntropy_map_prodCongr (C0.joint.map (fun t => (t.2.2 j, C0.stageVal 1 t))) (Equiv.refl _) eU
            rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h
            dsimp only [Function.comp_def, Equiv.refl_apply] at h
            have hm : C0.joint.map (fun t => t.2.2 j) = P.map (fun t => t.2 j) := by
              have h' := congrArg (ProbDist.map (fun t : X × (∀ k : Fin 2, Y k) => t.2 j)) C0.margXY
              rw [InfoTheory.Bridge.map_comp_eq] at h'; exact h'
            rw [← h, hm]; rfl
          have h2 : condEntropy (C0.joint.map (fun t => (t.2.2 j, C0.stageVal 2 t))) = sourceHYGivenX P j := by
            let eX : C0.stageType 2 ≃ X := Equiv.cast (by unfold NestedChain.stageType; simp)
            have h := condEntropy_map_prodCongr (C0.joint.map (fun t => (t.2.2 j, C0.stageVal 2 t))) (Equiv.refl _) eX
            rw [InfoTheory.Bridge.map_comp_eq] at h; dsimp only [Function.comp_def, Equiv.refl_apply] at h
            have hm : C0.joint.map (fun t => (t.2.2 j, eX (C0.stageVal 2 t))) =
                P.map (fun t => (t.2 j, t.1)) := by
              have h' := congrArg (ProbDist.map (fun t : X × (∀ k : Fin 2, Y k) => (t.2 j, t.1))) C0.margXY
              rw [InfoTheory.Bridge.map_comp_eq] at h'
              rw [← h']; congr 1
            rw [hm] at h; exact h.symm
          have hHX_ge : sourceHY P j ≤ sourceHYGivenX P j + sourceHX P := by
            have := (kSourceRegion_universal_bounds P (const_point_mem_kSourceRegion P)).2.2.1 j
            simpa using this
          change min (min (condEntropy (C0.joint.map (fun t => (t.2.2 j, C0.stageVal 0 t))) + 0)
            (condEntropy (C0.joint.map (fun t => (t.2.2 j, C0.stageVal 1 t))) + 0))
            (condEntropy (C0.joint.map (fun t => (t.2.2 j, C0.stageVal 2 t))) + sourceHX P) = sourceHY P j
          rw [h0, h1, h2, add_zero, min_self, min_eq_left hHX_ge]
        unfold dot; rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, zero_mul, zero_add]
        have h0' := hC0_Y 0; have h1' := hC0_Y 1
        change _ ≤ b * C0.tuple c0 (0 : Fin 2).succ + (-a) * C0.tuple c0 (1 : Fin 2).succ
        rw [h0', h1']; nlinarith
      · -- I(V; Y₂) > I(V; Y₁): take c₁ = I(V; Y₁) ≤ I(X; V), c₂ = c₁ + H(X | V)
        push Not at hI
        let c₁ : ℝ := mutualInfo (J.map (fun t => (t.1, t.2.2 0)))
        let c : Fin 3 → ℝ := ![0, c₁, c₁ + condEntropy (J.map (fun t => (t.2.1, t.1)))]
        have hc1_le : c₁ ≤ mutualInfo (J.map (fun t => (t.2.1, t.1))) := by
          -- DPI on V - X - Y₁: I(V; Y₁) ≤ I(V; X) = I(X; V) via H(V | X) = H(V | Y₁, X) ≤ H(V | Y₁)
          have hcm := coupleAux_isMarkovChain P Q
          unfold IsMarkovChain at hcm
          have hcm0 : condMutualInfo (J.map (fun t => (t.1, t.2.2 0, t.2.1))) = 0 := by
            apply le_antisymm _ (InfoTheory.Bridge.condMutualInfo_nonneg _)
            have hle := condMutualInfo_map_snd_le' (J.map (fun t => (t.1, t.2.2, t.2.1))) (fun y : ∀ k : Fin 2, Y k => y 0)
            rw [InfoTheory.Bridge.map_comp_eq] at hle
            have hle' : condMutualInfo (J.map (fun t => (t.1, t.2.2 0, t.2.1))) ≤
                condMutualInfo (J.map (fun t => (t.1, t.2.2, t.2.1))) := hle
            linarith
          rw [condMutualInfo_eq_condEntropy_sub', InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hcm0
          have hcm0' : condEntropy (J.map (fun t => (t.1, t.2.1))) -
              condEntropy (J.map (fun t => (t.1, (t.2.2 0, t.2.1)))) = 0 := hcm0
          have hle_y0 : condEntropy (J.map (fun t => (t.1, (t.2.2 0, t.2.1)))) ≤
              condEntropy (J.map (fun t => (t.1, t.2.2 0))) := by
            have := InfoTheory.Bridge.condEntropy_le_map_right (J.map (fun t => (t.1, (t.2.2 0, t.2.1)))) Prod.fst
            rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
          have hI1 : mutualInfo (J.map (fun t => (t.1, t.2.2 0))) =
              shannonEntropy (J.map (fun t => t.1)) - condEntropy (J.map (fun t => (t.1, t.2.2 0))) := by
            rw [mutualInfo_eq_shannon_sub_cond', fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
          have hI2 : mutualInfo (J.map (fun t => (t.2.1, t.1))) =
              shannonEntropy (J.map (fun t => t.1)) - condEntropy (J.map (fun t => (t.1, t.2.1))) := by
            rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond', fst_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
          dsimp only [c₁]; linarith
        have hfeas : C.FeasibleCosts c := by
          refine ⟨rfl, fun s => ?_⟩
          fin_cases s
          · change 0 ≤ c₁ - 0 ∧ c₁ - 0 ≤ C.stageStepInfo 0
            rw [sub_zero, hstep0]; exact ⟨InfoTheory.Bridge.mutualInfo_nonneg _, hc1_le⟩
          · change 0 ≤ (c₁ + condEntropy (J.map (fun t => (t.2.1, t.1)))) - c₁ ∧
              (c₁ + condEntropy (J.map (fun t => (t.2.1, t.1)))) - c₁ ≤ C.stageStepInfo 1
            rw [hstep1]; exact ⟨by linarith [condEntropy_nonneg (J.map (fun t => (t.2.1, t.1)))], by linarith⟩
        refine ⟨C.tuple c, ⟨C, c, hfeas, rfl⟩, ?_⟩
        unfold dot; rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, zero_mul, zero_add,
          NestedChain.tuple, Fin.cases_succ, hinf3, hH0, hH2, c]
        have hv1 : min (min (sourceHY P 0 + 0) (condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal 1 t))) + c₁))
              (sourceHYGivenX P 0 + (c₁ + condEntropy (J.map (fun t => (t.2.1, t.1))))) = sourceHY P 0 := by
          have heq1 : condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal 1 t))) + c₁ = sourceHY P 0 := by
            dsimp only [c₁]; linarith [hI_eq 0]
          rw [add_zero, heq1, min_self, min_eq_left (by linarith [hYXV 0])]
        have hv2 : min (min (sourceHY P 1 + 0) (condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal 1 t))) + c₁))
              (sourceHYGivenX P 1 + (c₁ + condEntropy (J.map (fun t => (t.2.1, t.1))))) =
            condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal 1 t))) + c₁ := by
          have hlt1 : condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal 1 t))) + c₁ ≤ sourceHY P 1 := by
            dsimp only [c₁]; linarith [hI_eq 1]
          rw [add_zero, min_eq_right hlt1, min_eq_left (by linarith [hYXV 1])]
        change _ ≤ b * min (min (sourceHY P 0 + 0) (condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal 1 t))) + c₁))
            (sourceHYGivenX P 0 + (c₁ + condEntropy (J.map (fun t => (t.2.1, t.1))))) +
          (-a) * min (min (sourceHY P 1 + 0) (condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal 1 t))) + c₁))
            (sourceHYGivenX P 1 + (c₁ + condEntropy (J.map (fun t => (t.2.1, t.1)))))
        rw [hv1, hv2, hI_eq 1]; dsimp only [c₁]; linarith
  -- Hence every auxiliary Q gives a lower bound on s_P(0, b, -a)
  have hlower : ∀ (V : Type) [Fintype V] (Q : Channel X V),
      let J := coupleAux P Q
      b * sourceHY P 0 - a * sourceHY P 1 +
        (a * mutualInfo (J.map (fun t => (t.1, t.2.2 1))) -
         min a b * mutualInfo (J.map (fun t => (t.1, t.2.2 0)))) ≤
      kSourceSupport P ![0, b, -a] := by
    intro V _ Q
    obtain ⟨v, hv, hle⟩ := hach V Q
    have hv_reg : v ∈ kSourceRegion P :=
      RparStoch_clconv_subset_kSourceRegion P (subset_closure (subset_convexHull ℝ _ (Rm_subset_RparStoch P 1 hv)))
    exact le_trans hle (dot_le_kSourceSupport P ![0, b, -a] hv_reg)
  -- Step 2: Converse via Csiszár sum identity + Carathéodory!
  -- Define single-letter objective G : ProbDist X → ℝ by
  -- G(p) := a * (H(Y₂) - H(p W₂)) - min(a, b) * (H(Y₁) - H(p W₁)) = min(a, b) * H(p W₁) - a * H(p W₂) + const
  -- Actually even simpler: G(p) := min a b * H(p W₁) - a * H(p W₂), so
  -- a * I(V; Y₂) - min a b * I(V; Y₁) = a * H(Y₂) - min a b * H(Y₁) + ∑_v P(v) G(p_v)!
  -- Wait: for any deterministic F = f(X^n), we show:
  -- b * (1/n) H(Y₁^n | F) - a * (1/n) H(Y₂^n | F) ≤ b * H(Y₁) - a * H(Y₂) + concaveEnvelope_val!
  let W0 : Channel X (Y 0) := fun x =>
    if hx : 0 < P.fst.pmf x then
      { pmf := fun y => (P.map (fun t => (t.1, t.2 0))).pmf (x, y) / P.fst.pmf x
        nonneg := fun y => div_nonneg ((P.map _).nonneg _) hx.le
        sum_one := by
          rw [← Finset.sum_div, div_eq_one_iff_eq hx.ne']
          change (P.map (fun t => (t.1, t.2 0))).fst.pmf x = P.fst.pmf x
          rw [fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl }
    else pointMass ((Classical.choice (probDist_nonempty P)).2 0)
  let W1 : Channel X (Y 1) := fun x =>
    if hx : 0 < P.fst.pmf x then
      { pmf := fun y => (P.map (fun t => (t.1, t.2 1))).pmf (x, y) / P.fst.pmf x
        nonneg := fun y => div_nonneg ((P.map _).nonneg _) hx.le
        sum_one := by
          rw [← Finset.sum_div, div_eq_one_iff_eq hx.ne']
          change (P.map (fun t => (t.1, t.2 1))).fst.pmf x = P.fst.pmf x
          rw [fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl }
    else pointMass ((Classical.choice (probDist_nonempty P)).2 1)
  let G : ProbDist X → ℝ := fun q => min a b * shannonEntropy (pushforward q W0) - a * shannonEntropy (pushforward q W1)
  -- For any auxiliary Q : Channel X V, a * I(V; Y₂) - min a b * I(V; Y₁) = a * H(Y₂) - min a b * H(Y₁) + ∑_v P(v) G(post v)
  have haux_G : ∀ (V : Type) [Fintype V] (Q : Channel X V),
      let J := coupleAux P Q
      ∃ post : V → ProbDist X,
        (∀ x, ∑ v : V, (J.map Prod.fst).pmf v * (post v).pmf x = P.fst.pmf x) ∧
        a * mutualInfo (J.map (fun t => (t.1, t.2.2 1))) -
          min a b * mutualInfo (J.map (fun t => (t.1, t.2.2 0))) =
        a * sourceHY P 1 - min a b * sourceHY P 0 +
          ∑ v : V, (J.map Prod.fst).pmf v * G (post v) := by
    intro V _ Q J
    obtain ⟨post, hpost, havg⟩ := channel_posterior_decomp P.fst Q
    have hpV_eq : (jointOfChannel P.fst Q).snd = J.map Prod.fst := by
      apply ProbDist.ext_pmf; funext v
      change ∑ x : X, P.fst.pmf x * (Q x).pmf v =
        ∑ t : V × X × (∀ j, Y j), if t.1 = v then P.pmf t.2 * (Q t.2.1).pmf t.1 else 0
      rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
      · simp only [↓reduceIte, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul]; rfl
      · intro v' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨post, fun x => by rw [← hpV_eq]; exact havg x, ?_⟩
    -- Compute H(Y_j | V) = ∑_v P(v) H(pushforward (post v) W_j)
    have hce_W : ∀ (j : Fin 2) (Wj : Channel X (Y j)),
        (∀ x y, 0 < P.fst.pmf x → (Wj x).pmf y = (P.map (fun t => (t.1, t.2 j))).pmf (x, y) / P.fst.pmf x) →
        condEntropy (J.map (fun t => (t.2.2 j, t.1))) =
        ∑ v : V, (J.map Prod.fst).pmf v * shannonEntropy (pushforward (post v) Wj) := by
      intro j Wj hWj
      obtain ⟨sl, hsl, hce⟩ := condEntropy_eq_sum_slice_joint (J.map (fun t => (t.2.2 j, t.1)))
      have hsnd : (J.map (fun t => (t.2.2 j, t.1))).snd = J.map Prod.fst := by
        rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hce, hsnd]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : 0 < (J.map Prod.fst).pmf v
      · congr 1; apply congrArg shannonEntropy; apply ProbDist.ext_pmf; funext y
        rw [hsl v y (by rwa [hsnd]), hsnd]
        dsimp only [pushforward, ProbDist.snd, jointOfChannel]
        have hLHS : (J.map (fun t => (t.2.2 j, t.1))).pmf (y, v) =
            ∑ x : X, (P.map (fun t => (t.1, t.2 j))).pmf (x, y) * (Q x).pmf v := by
          simp only [ProbDist.map, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single v]
          · refine Finset.sum_congr rfl fun x _ => ?_
            dsimp only [J, coupleAux, ProbDist.map]
            rw [Finset.sum_eq_single x]
            · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ys _ => by by_cases h : ys j = y <;> simp [h]
            · intro x' _ hne; exact Finset.sum_eq_zero fun ys _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro v' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hLHS, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hpv' : 0 < (jointOfChannel P.fst Q).snd.pmf v := by rwa [hpV_eq]
        rw [hpost v x hpv', hpV_eq]
        by_cases hx : 0 < P.fst.pmf x
        · rw [hWj x y hx]
          change (P.map (fun t => (t.1, t.2 j))).pmf (x, y) * (Q x).pmf v / (J.map Prod.fst).pmf v =
            P.fst.pmf x * (Q x).pmf v / (J.map Prod.fst).pmf v *
              ((P.map (fun t => (t.1, t.2 j))).pmf (x, y) / P.fst.pmf x)
          field_simp [hx.ne', hv.ne']
        · have hx0 : P.fst.pmf x = 0 := le_antisymm (not_lt.mp hx) (P.fst.nonneg x)
          have hPxy0 : (P.map (fun t => (t.1, t.2 j))).pmf (x, y) = 0 := by
            have hle : (P.map (fun t => (t.1, t.2 j))).pmf (x, y) ≤ P.fst.pmf x := by
              have hfst : (P.map (fun t => (t.1, t.2 j))).fst = P.fst := by
                rw [fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
              rw [← hfst]
              exact Finset.single_le_sum (fun y' _ => (P.map _).nonneg (x, y')) (Finset.mem_univ y)
            exact le_antisymm (by linarith) ((P.map _).nonneg _)
          change (P.map (fun t => (t.1, t.2 j))).pmf (x, y) * (Q x).pmf v / (J.map Prod.fst).pmf v =
            P.fst.pmf x * (Q x).pmf v / (J.map Prod.fst).pmf v * (Wj x).pmf y
          rw [hx0, hPxy0]; simp
      · have hv0 : (J.map Prod.fst).pmf v = 0 := le_antisymm (not_lt.mp hv) ((J.map Prod.fst).nonneg v)
        simp [hv0]
    have hmi_eq : ∀ j : Fin 2, mutualInfo (J.map (fun t => (t.1, t.2.2 j))) =
        sourceHY P j - condEntropy (J.map (fun t => (t.2.2 j, t.1))) := by
      intro j
      rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
      have hsw : (J.map (fun t => (t.1, t.2.2 j))).map Prod.swap = J.map (fun t => (t.2.2 j, t.1)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hfst : (J.map (fun t => (t.2.2 j, t.1))).fst = P.map (fun t => t.2 j) := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq, ← coupleAux_marg P Q, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hsw, hfst]; rfl
    rw [hmi_eq 1, hmi_eq 0,
      hce_W 0 W0 (fun x y hx => by dsimp only [W0]; rw [dif_pos hx]),
      hce_W 1 W1 (fun x y hx => by dsimp only [W1]; rw [dif_pos hx])]
    dsimp only [G]
    have hcomb : ∑ v : V, (J.map Prod.fst).pmf v *
          (min a b * shannonEntropy (pushforward (post v) W0) - a * shannonEntropy (pushforward (post v) W1)) =
        min a b * (∑ v : V, (J.map Prod.fst).pmf v * shannonEntropy (pushforward (post v) W0)) -
        a * (∑ v : V, (J.map Prod.fst).pmf v * shannonEntropy (pushforward (post v) W1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hcomb]; ring
  -- Compactness of simplex + Carathéodory gives an optimal auxiliary Q* on Fin (|X| + 1) maximizing ∑_v P(v) G(post v)!
  let kMax : ℕ := Fintype.card X + 1
  haveI : Nonempty (Fin kMax) := ⟨⟨0, by omega⟩⟩
  -- Define compact domain D of (w, post) ∈ (Fin kMax → ℝ) × (Fin kMax → (X → ℝ)) representing convex decompositions of P.fst
  let D : Set ((Fin kMax → ℝ) × (Fin kMax → X → ℝ)) :=
    { wp | (∀ i, 0 ≤ wp.1 i) ∧ (∑ i, wp.1 i = 1) ∧
           (∀ i x, 0 ≤ wp.2 i x) ∧ (∀ i, ∑ x, wp.2 i x = 1) ∧
           (∀ x, ∑ i, wp.1 i * wp.2 i x = P.fst.pmf x) }
  have hD_ne : D.Nonempty := by
    refine ⟨(Pi.single 0 1, fun _ x => P.fst.pmf x), ?_, ?_, ?_, ?_, ?_⟩
    · intro i; by_cases h : i = 0 <;> simp [Pi.single_apply, h]
    · rw [Finset.sum_eq_single 0] <;> simp [Pi.single_apply]
    · intro _ x; exact P.fst.nonneg x
    · intro _; exact P.fst.sum_one
    · intro x; rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hD_compact : IsCompact D := by
    have hsub : D ⊆ (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) ×ˢ
        (Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) := by
      rintro ⟨w, q⟩ ⟨hw0, hw1, hq0, hq1, _⟩
      refine ⟨fun i _ => ⟨hw0 i, by rw [← hw1]; exact Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)⟩,
        fun i _ x _ => ⟨hq0 i x, by rw [← hq1 i]; exact Finset.single_le_sum (fun y _ => hq0 i y) (Finset.mem_univ x)⟩⟩
    refine ((isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)).of_isClosed_subset ?_ hsub
    have c1 : IsClosed { wp : (Fin kMax → ℝ) × (Fin kMax → X → ℝ) | ∀ i, 0 ≤ wp.1 i } := by
      have hset : { wp : (Fin kMax → ℝ) × (Fin kMax → X → ℝ) | ∀ i, 0 ≤ wp.1 i } =
          ⋂ i, { wp : (Fin kMax → ℝ) × (Fin kMax → X → ℝ) | 0 ≤ wp.1 i } := by ext; simp
      rw [hset]
      exact isClosed_iInter fun i => isClosed_le continuous_const ((continuous_apply i).comp continuous_fst)
    have c2 : IsClosed { wp : (Fin kMax → ℝ) × (Fin kMax → X → ℝ) | ∑ i, wp.1 i = 1 } :=
      isClosed_eq (continuous_finset_sum' _ _ fun i _ => (continuous_apply i).comp continuous_fst) continuous_const
    have c3 : IsClosed { wp : (Fin kMax → ℝ) × (Fin kMax → X → ℝ) | ∀ i x, 0 ≤ wp.2 i x } := by
      have hset : { wp : (Fin kMax → ℝ) × (Fin kMax → X → ℝ) | ∀ i x, 0 ≤ wp.2 i x } =
          ⋂ i, ⋂ x, { wp : (Fin kMax → ℝ) × (Fin kMax → X → ℝ) | 0 ≤ wp.2 i x } := by ext; simp
      rw [hset]
      exact isClosed_iInter fun i => isClosed_iInter fun x =>
        isClosed_le continuous_const ((continuous_apply x).comp ((continuous_apply i).comp continuous_snd))
    have c4 : IsClosed { wp : (Fin kMax → ℝ) × (Fin kMax → X → ℝ) | ∀ i, ∑ x, wp.2 i x = 1 } := by
      have hset : { wp : (Fin kMax → ℝ) × (Fin kMax → X → ℝ) | ∀ i, ∑ x, wp.2 i x = 1 } =
          ⋂ i, { wp : (Fin kMax → ℝ) × (Fin kMax → X → ℝ) | ∑ x, wp.2 i x = 1 } := by ext; simp
      rw [hset]
      exact isClosed_iInter fun i =>
        isClosed_eq (continuous_finset_sum' _ _ fun x _ => (continuous_apply x).comp ((continuous_apply i).comp continuous_snd)) continuous_const
    have c5 : IsClosed { wp : (Fin kMax → ℝ) × (Fin kMax → X → ℝ) | ∀ x, ∑ i, wp.1 i * wp.2 i x = P.fst.pmf x } := by
      have hset : { wp : (Fin kMax → ℝ) × (Fin kMax → X → ℝ) | ∀ x, ∑ i, wp.1 i * wp.2 i x = P.fst.pmf x } =
          ⋂ x, { wp : (Fin kMax → ℝ) × (Fin kMax → X → ℝ) | ∑ i, wp.1 i * wp.2 i x = P.fst.pmf x } := by ext; simp
      rw [hset]
      exact isClosed_iInter fun x =>
        isClosed_eq (continuous_finset_sum' _ _ fun i _ =>
          ((continuous_apply i).comp continuous_fst).mul ((continuous_apply x).comp ((continuous_apply i).comp continuous_snd)))
          continuous_const
    exact c1.inter (c2.inter (c3.inter (c4.inter c5)))
  -- Objective on D: obj(w, q) := ∑ i, w i * (min a b * ∑ y, negPLogP (∑ x, q i x * W0 x y) - a * ∑ y, negPLogP (∑ x, q i x * W1 x y))
  let obj : ((Fin kMax → ℝ) × (Fin kMax → X → ℝ)) → ℝ := fun wp =>
    ∑ i : Fin kMax, wp.1 i *
      (min a b * (∑ y : Y 0, negPLogP (∑ x : X, wp.2 i x * (W0 x).pmf y)) -
       a * (∑ y : Y 1, negPLogP (∑ x : X, wp.2 i x * (W1 x).pmf y)))
  have hnegPLogP_cont : Continuous negPLogP := by
    have heq : negPLogP = fun t => -(max t 0 * Real.log (max t 0)) / Real.log 2 := by
      funext t; unfold negPLogP log2
      by_cases h : t ≤ 0
      · rw [if_pos h, max_eq_right h]; simp
      · rw [if_neg h, max_eq_left (le_of_not_ge h)]; ring
    rw [heq]
    exact ((Real.continuous_mul_log.comp (continuous_id.max continuous_const)).neg).div_const _
  have hobj_cont : Continuous obj := by
    refine continuous_finset_sum' _ _ fun i _ => ((continuous_apply i).comp continuous_fst).mul ?_
    refine Continuous.sub
      (continuous_const.mul (continuous_finset_sum' _ _ fun y _ => hnegPLogP_cont.comp
        (continuous_finset_sum' _ (fun x (wp : (Fin kMax → ℝ) × (Fin kMax → X → ℝ)) => wp.2 i x * (W0 x).pmf y)
          fun x _ => Continuous.mul
            (f := fun wp : (Fin kMax → ℝ) × (Fin kMax → X → ℝ) => wp.2 i x)
            (g := fun _ => (W0 x).pmf y)
            ((continuous_apply x).comp ((continuous_apply i).comp continuous_snd)) continuous_const)))
      (continuous_const.mul (continuous_finset_sum' _ _ fun y _ => hnegPLogP_cont.comp
        (continuous_finset_sum' _ (fun x (wp : (Fin kMax → ℝ) × (Fin kMax → X → ℝ)) => wp.2 i x * (W1 x).pmf y)
          fun x _ => Continuous.mul
            (f := fun wp : (Fin kMax → ℝ) × (Fin kMax → X → ℝ) => wp.2 i x)
            (g := fun _ => (W1 x).pmf y)
            ((continuous_apply x).comp ((continuous_apply i).comp continuous_snd)) continuous_const)))
  obtain ⟨⟨wStar, qStar⟩, hDStar, hmaxStar⟩ := hD_compact.exists_isMaxOn hD_ne hobj_cont.continuousOn
  let postStar : Fin kMax → ProbDist X := fun i =>
    { pmf := qStar i, nonneg := hDStar.2.2.1 i, sum_one := hDStar.2.2.2.1 i }
  obtain ⟨QStar, hQStar⟩ := exists_channel_of_convex_decomp P.fst wStar hDStar.1 hDStar.2.1 postStar hDStar.2.2.2.2
  -- Show any auxiliary (V, Q) has objective ≤ obj (w*, q*) via Carathéodory!
  have hmax_all : ∀ (V : Type) [Fintype V] (Q : Channel X V),
      let J := coupleAux P Q
      a * mutualInfo (J.map (fun t => (t.1, t.2.2 1))) -
        min a b * mutualInfo (J.map (fun t => (t.1, t.2.2 0))) ≤
      a * sourceHY P 1 - min a b * sourceHY P 0 + obj (wStar, qStar) := by
    intro V _ Q J
    obtain ⟨post, havg, hG_eq⟩ := haux_G V Q
    rw [hG_eq]
    obtain ⟨k, hk, w', post', hw'0, hw'1, havg', hval'⟩ :=
      caratheodory_simplex_reduce G P.fst (fun v => (J.map Prod.fst).pmf v)
        (fun v => (J.map Prod.fst).nonneg v) (J.map Prod.fst).sum_one post havg
    -- Pad (w', post') from Fin k to Fin kMax with zero weights!
    let wPad : Fin kMax → ℝ := fun i => if h : i.1 < k then w' ⟨i.1, h⟩ else 0
    let qPad : Fin kMax → X → ℝ := fun i => if h : i.1 < k then (post' ⟨i.1, h⟩).pmf else P.fst.pmf
    have hsum_pad : ∀ (f1 : Fin kMax → ℝ) (f2 : Fin k → ℝ),
        (∀ (i : Fin kMax) (hi : i.1 < k), f1 i = f2 ⟨i.1, hi⟩) →
        (∀ (i : Fin kMax), ¬ i.1 < k → f1 i = 0) →
        ∑ i : Fin kMax, f1 i = ∑ i : Fin k, f2 i := fun f1 f2 hlt hge => by
      have h1 : ∑ i : Fin kMax, f1 i = ∑ i ∈ Finset.univ.filter (fun i : Fin kMax => i.1 < k), f1 i := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => hge i (by simpa using hi)
      rw [h1, ← Finset.sum_attach (Finset.univ.filter (fun i : Fin kMax => i.1 < k))]
      let eK : {i : Fin kMax // i ∈ Finset.univ.filter (fun i : Fin kMax => i.1 < k)} ≃ Fin k :=
        { toFun := fun i => ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
          invFun := fun i => ⟨⟨i.1, lt_of_lt_of_le i.2 hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
          left_inv := fun ⟨⟨i, hi⟩, h⟩ => by apply Subtype.ext; apply Fin.ext; rfl
          right_inv := fun ⟨i, hi⟩ => rfl }
      exact Fintype.sum_equiv eK _ _ fun ⟨i, hi⟩ => hlt i (Finset.mem_filter.mp hi).2
    have hPad_D : (wPad, qPad) ∈ D := by
      refine ⟨fun i => by dsimp only [wPad]; split_ifs with h; exact hw'0 _; exact le_rfl, ?_, ?_, ?_, ?_⟩
      · exact (hsum_pad wPad w' (fun i hi => dif_pos hi) (fun i hi => dif_neg hi)).trans hw'1
      · intro i x; dsimp only [qPad]; split_ifs with h; exact (post' _).nonneg x; exact P.fst.nonneg x
      · intro i; dsimp only [qPad]; split_ifs with h; exact (post' _).sum_one; exact P.fst.sum_one
      · intro x
        exact (hsum_pad (fun i => wPad i * qPad i x) (fun i => w' i * (post' i).pmf x)
          (fun i hi => by dsimp only [wPad, qPad]; rw [dif_pos hi, dif_pos hi])
          (fun i hi => by dsimp only [wPad]; rw [dif_neg hi, zero_mul])).trans (havg' x)
    have hobj_eq : obj (wPad, qPad) = ∑ i : Fin k, w' i * G (post' i) :=
      hsum_pad _ _
        (fun i hi => by dsimp only [wPad, qPad, G, shannonEntropy, pushforward, ProbDist.snd, jointOfChannel]; rw [dif_pos hi, dif_pos hi])
        (fun i hi => by dsimp only [wPad]; rw [dif_neg hi, zero_mul])
    have hle : obj (wPad, qPad) ≤ obj (wStar, qStar) := hmaxStar hPad_D
    linarith [hobj_eq, hval']
  -- Show Q* attains obj (w*, q*)!
  have hQStar_val : let JStar := coupleAux P QStar
      a * mutualInfo (JStar.map (fun t => (t.1, t.2.2 1))) -
        min a b * mutualInfo (JStar.map (fun t => (t.1, t.2.2 0))) =
      a * sourceHY P 1 - min a b * sourceHY P 0 + obj (wStar, qStar) := by
    intro JStar
    have hpV : ∀ i : Fin kMax, (JStar.map Prod.fst).pmf i = wStar i := by
      intro i
      have h1 : (JStar.map Prod.fst).pmf i = (jointOfChannel P.fst QStar).snd.pmf i := by
        dsimp only [JStar, coupleAux, ProbDist.map, jointOfChannel, ProbDist.snd, ProbDist.fst]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
        · simp only [↓reduceIte, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul]
        · intro i' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1]
      change ∑ x : X, (jointOfChannel P.fst QStar).pmf (x, i) = wStar i
      simp_rw [hQStar i, ← Finset.mul_sum, (postStar i).sum_one, mul_one]
    have hce_star : ∀ (j : Fin 2) (Wj : Channel X (Y j)),
        (∀ x y, 0 < P.fst.pmf x → (Wj x).pmf y = (P.map (fun t => (t.1, t.2 j))).pmf (x, y) / P.fst.pmf x) →
        condEntropy (JStar.map (fun t => (t.2.2 j, t.1))) =
        ∑ i : Fin kMax, wStar i * shannonEntropy (pushforward (postStar i) Wj) := by
      intro j Wj hWj
      obtain ⟨sl, hsl, hce⟩ := condEntropy_eq_sum_slice_joint (JStar.map (fun t => (t.2.2 j, t.1)))
      have hsnd : (JStar.map (fun t => (t.2.2 j, t.1))).snd = JStar.map Prod.fst := by
        rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hce, hsnd]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hpV i]
      by_cases hi : 0 < wStar i
      · congr 1; apply congrArg shannonEntropy; apply ProbDist.ext_pmf; funext y
        rw [hsl i y (by rw [hsnd, hpV i]; exact hi), hsnd, hpV i]
        dsimp only [pushforward, ProbDist.snd, jointOfChannel]
        have hLHS : (JStar.map (fun t => (t.2.2 j, t.1))).pmf (y, i) =
            ∑ x : X, (P.map (fun t => (t.1, t.2 j))).pmf (x, y) * (QStar x).pmf i := by
          simp only [ProbDist.map, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single i]
          · refine Finset.sum_congr rfl fun x _ => ?_
            dsimp only [JStar, coupleAux, ProbDist.map]
            rw [Finset.sum_eq_single x]
            · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ys _ => by by_cases h : ys j = y <;> simp [h]
            · intro x' _ hne; exact Finset.sum_eq_zero fun ys _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro i' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hLHS, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hQx := hQStar i x
        change P.fst.pmf x * (QStar x).pmf i = wStar i * (postStar i).pmf x at hQx
        by_cases hx : 0 < P.fst.pmf x
        · rw [hWj x y hx]
          have hQval : (QStar x).pmf i = wStar i * (postStar i).pmf x / P.fst.pmf x := by
            rw [eq_div_iff hx.ne']; linarith
          rw [hQval]; field_simp [hx.ne', hi.ne']
        · have hx0 : P.fst.pmf x = 0 := le_antisymm (not_lt.mp hx) (P.fst.nonneg x)
          have hPxy0 : (P.map (fun t => (t.1, t.2 j))).pmf (x, y) = 0 := by
            have hfst : (P.map (fun t => (t.1, t.2 j))).fst = P.fst := by
              rw [fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
            have hle : (P.map (fun t => (t.1, t.2 j))).pmf (x, y) ≤ P.fst.pmf x := by
              rw [← hfst]; exact Finset.single_le_sum (fun y' _ => (P.map _).nonneg (x, y')) (Finset.mem_univ y)
            exact le_antisymm (by linarith) ((P.map _).nonneg _)
          have hpx0 : (postStar i).pmf x = 0 := by
            rw [hx0, zero_mul] at hQx
            rcases mul_eq_zero.mp hQx.symm with h | h
            · linarith
            · exact h
          rw [hPxy0, hpx0]; simp
      · have hi0 : wStar i = 0 := le_antisymm (not_lt.mp hi) (hDStar.1 i)
        simp [hi0]
    have hmi_eq : ∀ j : Fin 2, mutualInfo (JStar.map (fun t => (t.1, t.2.2 j))) =
        sourceHY P j - condEntropy (JStar.map (fun t => (t.2.2 j, t.1))) := by
      intro j
      rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
      have hsw : (JStar.map (fun t => (t.1, t.2.2 j))).map Prod.swap = JStar.map (fun t => (t.2.2 j, t.1)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hfst : (JStar.map (fun t => (t.2.2 j, t.1))).fst = P.map (fun t => t.2 j) := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
        have h' := congrArg (ProbDist.map (fun t : X × (∀ k : Fin 2, Y k) => t.2 j)) (coupleAux_marg P QStar)
        rw [InfoTheory.Bridge.map_comp_eq] at h'; exact h'
      rw [hsw, hfst]; rfl
    have h1 := hce_star 0 W0 (fun x y hx => by dsimp only [W0]; rw [dif_pos hx])
    have h2 := hce_star 1 W1 (fun x y hx => by dsimp only [W1]; rw [dif_pos hx])
    have hmi1 := hmi_eq 1; have hmi0 := hmi_eq 0
    dsimp only [obj]
    have hsum_obj : ∑ i : Fin kMax, wStar i *
          (min a b * shannonEntropy (pushforward (postStar i) W0) - a * shannonEntropy (pushforward (postStar i) W1)) =
        min a b * condEntropy (JStar.map (fun t => (t.2.2 0, t.1))) -
        a * condEntropy (JStar.map (fun t => (t.2.2 1, t.1))) := by
      rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hobj_eq : ∑ i : Fin kMax, wStar i *
          (min a b * (∑ y : Y 0, negPLogP (∑ x : X, qStar i x * (W0 x).pmf y)) -
           a * (∑ y : Y 1, negPLogP (∑ x : X, qStar i x * (W1 x).pmf y))) =
        ∑ i : Fin kMax, wStar i *
          (min a b * shannonEntropy (pushforward (postStar i) W0) - a * shannonEntropy (pushforward (postStar i) W1)) := rfl
    rw [hmi1, hmi0, hobj_eq, hsum_obj]; ring
  -- Step 3: Multi-letter converse for every v ∈ kSourceSet P via mutualInfo_diff_csiszar!
  have hconv : kSourceSupport P ![0, b, -a] ≤
      b * sourceHY P 0 - a * sourceHY P 1 + (a * sourceHY P 1 - min a b * sourceHY P 0 + obj (wStar, qStar)) := by
    rw [kSourceSupport_le_iff]
    -- Enough to prove for v ∈ kSourceSet P, then pass to closure!
    have hset : ∀ v ∈ kSourceSet P,
        dot ![0, b, -a] v ≤
        b * sourceHY P 0 - a * sourceHY P 1 + (a * sourceHY P 1 - min a b * sourceHY P 0 + obj (wStar, qStar)) := by
      rintro _ ⟨n, K, f, hn, _, rfl⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      let Pn := prodDist P n
      let F : (Fin n → X × (∀ j : Fin 2, Y j)) → Fin K := fun w => f (fun i => (w i).1)
      let Qall : ProbDist (Fin K × (Fin n → Y 1) × (Fin n → Y 0)) :=
        Pn.map (fun w => (F w, (fun i => (w i).2 1), (fun i => (w i).2 0)))
      let P0_10 : ProbDist (Y 1 × Y 0) := P.map (fun t => (t.2 1, t.2 0))
      have hiid : Qall.map (fun t => fun i => (t.2.1 i, t.2.2 i)) = prodDist P0_10 n := by
        dsimp only [Qall, P0_10, Pn]
        rw [InfoTheory.Bridge.map_comp_eq, ← prodDist_map P (fun t => (t.2 1, t.2 0)) n]; rfl
      have hcsi := mutualInfo_diff_csiszar Qall P0_10 hiid
      -- Relate dot ![0, b, -a] (kSourceTuple P n K f) to I(F; Y₂^n) and I(F; Y₁^n):
      -- n * dot ![0, b, -a] v = n * (b * H(Y₁) - a * H(Y₂)) + a * I(F; Y₂^n) - b * I(F; Y₁^n)
      have hdot_eq : (n : ℝ) * dot ![0, b, -a] (kSourceTuple P n K f) =
          (n : ℝ) * (b * sourceHY P 0 - a * sourceHY P 1) +
          (a * mutualInfo (Qall.map (fun t => (t.1, t.2.1))) -
           b * mutualInfo (Qall.map (fun t => (t.1, t.2.2)))) := by
        have hI_j : ∀ j : Fin 2,
            mutualInfo (Pn.map (fun w => (F w, fun i => (w i).2 j))) =
            (n : ℝ) * sourceHY P j - condEntropy (Pn.map (fun w => (fun i => (w i).2 j, F w))) := by
          intro j
          rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
          have hsw : (Pn.map (fun w => (F w, fun i => (w i).2 j))).map Prod.swap =
              Pn.map (fun w => (fun i => (w i).2 j, F w)) := by
            rw [InfoTheory.Bridge.map_comp_eq]; rfl
          have hfst : (Pn.map (fun w => (fun i => (w i).2 j, F w))).fst = prodDist (P.map (fun t => t.2 j)) n := by
            rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq, ← prodDist_map P (fun t => t.2 j) n]; rfl
          rw [hsw, hfst, shannonEntropy_prodDist]; rfl
        have hQ1 : Qall.map (fun t => (t.1, t.2.1)) = Pn.map (fun w => (F w, fun i => (w i).2 1)) := by
          dsimp only [Qall]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
        have hQ0 : Qall.map (fun t => (t.1, t.2.2)) = Pn.map (fun w => (F w, fun i => (w i).2 0)) := by
          dsimp only [Qall]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hQ1, hQ0, hI_j 1, hI_j 0]
        unfold dot kSourceTuple; rw [Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, zero_mul, zero_add,
          Fin.cases_succ]
        change (n : ℝ) * (b * (condEntropy (Pn.map (fun w => (fun i => (w i).2 0, F w))) / (n : ℝ)) +
          (-a) * (condEntropy (Pn.map (fun w => (fun i => (w i).2 1, F w))) / (n : ℝ))) = _
        field_simp [hn_pos.ne']; ring
      -- For each i : Fin n, V_i := (F, Y₂^{<i}, Y₁^{>i}) satisfies V_i - X_i - (Y₁_i, Y₂_i)!
      -- Hence a * I(V_i; Y₂_i) - min a b * I(V_i; Y₁_i) ≤ a * H(Y₂) - min a b * H(Y₁) + obj (w*, q*)!
      have hper_i : ∀ i : Fin n,
          a * mutualInfo (Qall.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.1 i))) -
          min a b * mutualInfo (Qall.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.2 i))) ≤
          a * sourceHY P 1 - min a b * sourceHY P 0 + obj (wStar, qStar) := by
        intro i
        let Vi := Fin K × (Fin i.1 → Y 1) × (Fin (n - 1 - i.1) → Y 0)
        let Ji : ProbDist (Vi × X × (∀ j : Fin 2, Y j)) :=
          Pn.map (fun w => ((F w, InfoTheory.Bridge.prefixVec i (fun k => (w k).2 1),
            InfoTheory.Bridge.suffixVec i (fun k => (w k).2 0)), ((w i).1, (w i).2)))
        have hmarg : Ji.map (fun t => (t.2.1, t.2.2)) = P := by
          dsimp only [Ji, Pn]; rw [InfoTheory.Bridge.map_comp_eq]
          -- Marginal of prodDist P n at coordinate i is P!
          apply ProbDist.ext_pmf; funext xy
          dsimp only [ProbDist.map, prodDist]
          let eI : (Fin n → X × (∀ j : Fin 2, Y j)) ≃ ((X × (∀ j : Fin 2, Y j)) × ({k : Fin n // k ≠ i} → X × (∀ j : Fin 2, Y j))) :=
            { toFun := fun w => (w i, fun k => w k.1)
              invFun := fun p k => if h : k = i then p.1 else p.2 ⟨k, h⟩
              left_inv := fun w => by funext k; dsimp only; split_ifs with h <;> subst_vars <;> rfl
              right_inv := fun ⟨a', g⟩ => Prod.ext (by simp) (funext fun ⟨k, hk⟩ => by simp [hk]) }
          rw [← Fintype.sum_equiv eI.symm (fun p => if p.1 = xy then P.pmf p.1 * ∏ k : {k : Fin n // k ≠ i}, P.pmf (p.2 k) else 0) _]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single xy]
            · simp only [↓reduceIte, ← Finset.mul_sum]
              have hsum1 : ∑ g : ({k : Fin n // k ≠ i} → X × (∀ j : Fin 2, Y j)), ∏ k : {k : Fin n // k ≠ i}, P.pmf (g k) = 1 := by
                rw [← Fintype.prod_sum (fun (_ : {k : Fin n // k ≠ i}) x => P.pmf x)]
                exact Finset.prod_eq_one fun _ _ => P.sum_one
              rw [hsum1, mul_one]
            · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro ⟨a', g⟩
            have hval : (eI.symm (a', g)) i = a' := by simp [eI]
            have hcond : (((fun t : Vi × X × (∀ j : Fin 2, Y j) => (t.2.1, t.2.2)) ∘
                fun w => ((F w, InfoTheory.Bridge.prefixVec i (fun k => (w k).2 1),
                  InfoTheory.Bridge.suffixVec i (fun k => (w k).2 0)), ((w i).1, (w i).2)))
                (eI.symm (a', g))) = a' := by
              change ((eI.symm (a', g) i).1, (eI.symm (a', g) i).2) = a'; rw [hval]
            rw [hcond]
            by_cases h : a' = xy
            · rw [if_pos h, if_pos h]
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hval]
              congr 1; symm
              refine Finset.prod_bij (fun k hk => ⟨k, Finset.ne_of_mem_erase hk⟩)
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun ⟨k, hk⟩ _ => ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩, rfl⟩)
                (fun k hk => by dsimp only [eI, Equiv.coe_fn_symm_mk]; rw [dif_neg (Finset.ne_of_mem_erase hk)])
            · rw [if_neg h, if_neg h]
        -- Construct reverse channel Qi : Channel X Vi directly by sampling {w_k}_{k ≠ i} i.i.d. from P!
        let restDist : ProbDist ({k : Fin n // k ≠ i} → X × (∀ j : Fin 2, Y j)) :=
          { pmf := fun g => ∏ k : {k : Fin n // k ≠ i}, P.pmf (g k)
            nonneg := fun g => Finset.prod_nonneg fun k _ => P.nonneg _
            sum_one := by
              rw [← Fintype.prod_sum (fun (_ : {k : Fin n // k ≠ i}) xy => P.pmf xy)]
              exact Finset.prod_eq_one fun _ _ => P.sum_one }
        let mkVi : X → ({k : Fin n // k ≠ i} → X × (∀ j : Fin 2, Y j)) → Vi := fun x g =>
          (f (fun k => if h : k = i then x else (g ⟨k, h⟩).1),
           fun k => (g ⟨⟨k.1, lt_trans k.2 i.2⟩, by intro heq; have hk : k.1 < i.1 := k.2; have h1 : k.1 = i.1 := congrArg Fin.val heq; omega⟩).2 1,
           fun k => (g ⟨⟨i.1 + 1 + k.1, by have hk : k.1 < n - 1 - i.1 := k.2; omega⟩, by intro heq; have hk : k.1 < n - 1 - i.1 := k.2; have h1 : i.1 + 1 + k.1 = i.1 := congrArg Fin.val heq; omega⟩).2 0)
        let Qi : Channel X Vi := fun x => restDist.map (mkVi x)
        have hQi : coupleAux P Qi = Ji := by
          let eI : (Fin n → X × (∀ j : Fin 2, Y j)) ≃ ((X × (∀ j : Fin 2, Y j)) × ({k : Fin n // k ≠ i} → X × (∀ j : Fin 2, Y j))) :=
            { toFun := fun w => (w i, fun k => w k.1)
              invFun := fun p k => if h : k = i then p.1 else p.2 ⟨k, h⟩
              left_inv := fun w => by funext k; dsimp only; split_ifs with h <;> subst_vars <;> rfl
              right_inv := fun ⟨a', g⟩ => Prod.ext (by simp) (funext fun ⟨k, hk⟩ => by simp [hk]) }
          apply ProbDist.ext_pmf; funext ⟨v, x, y⟩
          dsimp only [coupleAux, Qi, Ji, ProbDist.map]
          rw [Finset.mul_sum]
          symm
          rw [← Fintype.sum_equiv eI.symm (fun p =>
            if (mkVi p.1.1 p.2, p.1) = (v, (x, y)) then P.pmf p.1 * restDist.pmf p.2 else 0) _]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single (x, y)]
            · refine Finset.sum_congr rfl fun g _ => by by_cases h : mkVi x g = v <;> simp [h]
            · intro xy' _ hne; exact Finset.sum_eq_zero fun g _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro ⟨xy', g⟩
            have hpmf : Pn.pmf (eI.symm (xy', g)) = P.pmf xy' * restDist.pmf g := by
              dsimp only [Pn, prodDist, restDist, eI, Equiv.coe_fn_symm_mk]
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
              simp only [↓reduceDIte]; congr 1
              refine Finset.prod_bij (fun k hk => ⟨k, Finset.ne_of_mem_erase hk⟩)
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun ⟨k, hk⟩ _ => ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩, rfl⟩)
                (fun k hk => by rw [dif_neg (Finset.ne_of_mem_erase hk)])
            have hval : ((F (eI.symm (xy', g)),
                InfoTheory.Bridge.prefixVec i (fun k => (eI.symm (xy', g) k).2 1),
                InfoTheory.Bridge.suffixVec i (fun k => (eI.symm (xy', g) k).2 0)),
                eI.symm (xy', g) i) = (mkVi xy'.1 g, xy') := by
              refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (by simp [eI])
              · dsimp only [F, mkVi, eI, Equiv.coe_fn_symm_mk]
                congr 1; funext k; split_ifs <;> rfl
              · funext k; dsimp only [InfoTheory.Bridge.prefixVec, mkVi, eI, Equiv.coe_fn_symm_mk]
                rw [dif_neg (by intro heq; have hk : k.1 < i.1 := k.2; have h1 : k.1 = i.1 := congrArg Fin.val heq; omega)]
              · funext k; dsimp only [InfoTheory.Bridge.suffixVec, mkVi, eI, Equiv.coe_fn_symm_mk]
                rw [dif_neg (by intro heq; have hk : k.1 < n - 1 - i.1 := k.2; have h1 : i.1 + 1 + k.1 = i.1 := congrArg Fin.val heq; omega)]
            have hiff : (((F (eI.symm (xy', g)),
                InfoTheory.Bridge.prefixVec i (fun k => (eI.symm (xy', g) k).2 1),
                InfoTheory.Bridge.suffixVec i (fun k => (eI.symm (xy', g) k).2 0)),
                eI.symm (xy', g) i) = (v, (x, y))) ↔ ((mkVi xy'.1 g, xy') = (v, (x, y))) := by
              rw [hval]
            rw [hpmf]; by_cases hc : (mkVi xy'.1 g, xy') = (v, (x, y))
            · rw [if_pos hc, if_pos (hiff.mpr hc)]
            · rw [if_neg hc, if_neg (fun h => hc (hiff.mp h))]
        have hle := hmax_all Vi Qi
        dsimp only at hle; rw [hQi] at hle
        have hm1 : Ji.map (fun t => (t.1, t.2.2 1)) =
            Qall.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.1 i)) := by
          dsimp only [Ji, Qall]; rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
        have hm0 : Ji.map (fun t => (t.1, t.2.2 0)) =
            Qall.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.2 i)) := by
          dsimp only [Ji, Qall]; rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hm1, hm0] at hle
        exact hle
      -- Combine via Csiszár sum identity:
      -- If a ≥ b: a I(F; Y₂^n) - b I(F; Y₁^n) = (a-b) I(F; Y₂^n) + b (I(F; Y₂^n) - I(F; Y₁^n))
      --   ≤ ∑_i [(a-b) I(V_i; Y₂_i) + b (I(V_i; Y₂_i) - I(V_i; Y₁_i))] = ∑_i [a I(V_i; Y₂_i) - b I(V_i; Y₁_i)]!
      -- If a < b: a I(F; Y₂^n) - b I(F; Y₁^n) ≤ a (I(F; Y₂^n) - I(F; Y₁^n)) = ∑_i [a I(V_i; Y₂_i) - a I(V_i; Y₁_i)]!
      have hJ_le : a * mutualInfo (Qall.map (fun t => (t.1, t.2.1))) -
            b * mutualInfo (Qall.map (fun t => (t.1, t.2.2))) ≤
          (n : ℝ) * (a * sourceHY P 1 - min a b * sourceHY P 0 + obj (wStar, qStar)) := by
        have hsum_bd : ∑ i : Fin n,
            (a * mutualInfo (Qall.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.1 i))) -
             min a b * mutualInfo (Qall.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.2 i)))) ≤
            (n : ℝ) * (a * sourceHY P 1 - min a b * sourceHY P 0 + obj (wStar, qStar)) := by
          calc _ ≤ ∑ _i : Fin n, (a * sourceHY P 1 - min a b * sourceHY P 0 + obj (wStar, qStar)) :=
                Finset.sum_le_sum fun i _ => hper_i i
            _ = (n : ℝ) * (a * sourceHY P 1 - min a b * sourceHY P 0 + obj (wStar, qStar)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rcases le_total b a with hba | hab
        · rw [min_eq_right hba] at hsum_bd ⊢
          have hiid1 : (Qall.map (fun t => (t.1, t.2.1))).snd = prodDist P0_10.fst n := by
            rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq, fst_eq_map, ← prodDist_map, ← hiid,
              InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
            dsimp only [Qall]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
          have hchain1 := mutualInfo_iid_chain (Qall.map (fun t => (t.1, t.2.1))) P0_10.fst hiid1
          have hle_Vi : mutualInfo (Qall.map (fun t => (t.1, t.2.1))) ≤
              ∑ i : Fin n, mutualInfo (Qall.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.1 i))) := by
            rw [hchain1]
            refine Finset.sum_le_sum fun i _ => ?_
            let Qloc := Qall.map (fun t => (t.2.1 i, (t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2)))
            have hce : condEntropy Qloc ≤ condEntropy (Qloc.map (fun p => (p.1, (p.2.1, p.2.2.1)))) :=
              InfoTheory.Bridge.condEntropy_le_map_right Qloc (fun p => (p.1, p.2.1))
            have hL1 : (Qall.map (fun t => (t.1, t.2.1))).map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2), t.2 i)) =
                (Qloc.map (fun p => (p.1, (p.2.1, p.2.2.1)))).map Prod.swap := by
              dsimp only [Qloc]; simp only [InfoTheory.Bridge.map_comp_eq]; rfl
            have hR1 : Qall.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.1 i)) =
                Qloc.map Prod.swap := by
              dsimp only [Qloc]; simp only [InfoTheory.Bridge.map_comp_eq]; rfl
            rw [hL1, hR1, ← mutualInfo_comm' (Qloc.map (fun p => (p.1, (p.2.1, p.2.2.1)))),
              ← mutualInfo_comm' Qloc,
              mutualInfo_eq_shannon_sub_cond', mutualInfo_eq_shannon_sub_cond']
            have hfst : (Qloc.map (fun p => (p.1, (p.2.1, p.2.2.1)))).fst = Qloc.fst := by
              rw [fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
            rw [hfst]; linarith
          have hrew : a * mutualInfo (Qall.map (fun t => (t.1, t.2.1))) -
                b * mutualInfo (Qall.map (fun t => (t.1, t.2.2))) =
              (a - b) * mutualInfo (Qall.map (fun t => (t.1, t.2.1))) +
              b * (mutualInfo (Qall.map (fun t => (t.1, t.2.1))) - mutualInfo (Qall.map (fun t => (t.1, t.2.2)))) := by ring
          rw [hrew, hcsi]
          have h1 : (a - b) * mutualInfo (Qall.map (fun t => (t.1, t.2.1))) ≤
              (a - b) * ∑ i : Fin n, mutualInfo (Qall.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.1 i))) :=
            mul_le_mul_of_nonneg_left hle_Vi (by linarith)
          have h2 : (a - b) * ∑ i : Fin n, mutualInfo (Qall.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.1 i))) +
              b * ∑ i : Fin n, (mutualInfo (Qall.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.1 i))) -
                mutualInfo (Qall.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.2 i)))) =
              ∑ i : Fin n, (a * mutualInfo (Qall.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.1 i))) -
                b * mutualInfo (Qall.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.2 i)))) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          linarith
        · rw [min_eq_left hab] at hsum_bd ⊢
          have hnn := InfoTheory.Bridge.mutualInfo_nonneg (Qall.map (fun t => (t.1, t.2.2)))
          have h1 : a * mutualInfo (Qall.map (fun t => (t.1, t.2.1))) -
                b * mutualInfo (Qall.map (fun t => (t.1, t.2.2))) ≤
              a * (mutualInfo (Qall.map (fun t => (t.1, t.2.1))) - mutualInfo (Qall.map (fun t => (t.1, t.2.2)))) := by
            nlinarith
          rw [hcsi, Finset.mul_sum] at h1
          have h2 : ∑ i : Fin n, a * (mutualInfo (Qall.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.1 i))) -
                mutualInfo (Qall.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.2 i)))) =
              ∑ i : Fin n, (a * mutualInfo (Qall.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.1 i))) -
                a * mutualInfo (Qall.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.2 i)))) :=
            Finset.sum_congr rfl fun i _ => by ring
          linarith
      nlinarith
    intro v hv
    -- Pass from kSourceSet P to closure = kSourceRegion P by continuity of dot ![0, b, -a]
    have hcont : Continuous (fun u : Fin 3 → ℝ => dot ![0, b, -a] u) :=
      continuous_finset_sum' _ _ fun i _ => continuous_const.mul (continuous_apply i)
    have hcl : IsClosed { u : Fin 3 → ℝ | dot ![0, b, -a] u ≤
        b * sourceHY P 0 - a * sourceHY P 1 + (a * sourceHY P 1 - min a b * sourceHY P 0 + obj (wStar, qStar)) } :=
      isClosed_le hcont continuous_const
    exact closure_minimal (s := kSourceSet P) (fun u hu => hset u hu) hcl hv
  -- Step 4: Put everything together!
  have hQStar_eq : kSourceSupport P ![0, b, -a] =
      b * sourceHY P 0 - a * sourceHY P 1 +
        (a * mutualInfo ((coupleAux P QStar).map (fun t => (t.1, t.2.2 1))) -
         min a b * mutualInfo ((coupleAux P QStar).map (fun t => (t.1, t.2.2 0)))) :=
    le_antisymm (by linarith [hconv, hQStar_val]) (hlower (Fin kMax) QStar)
  obtain ⟨vStar, hvStar_R1, hvStar_ge⟩ := hach (Fin kMax) QStar
  have hvStar_reg : vStar ∈ kSourceRegion P :=
    RparStoch_clconv_subset_kSourceRegion P (subset_closure (subset_convexHull ℝ _ (Rm_subset_RparStoch P 1 hvStar_R1)))
  refine ⟨⟨Fin kMax, inferInstance, by simp [kMax], QStar, hQStar_eq⟩, hlower,
    ⟨vStar, hvStar_R1, le_antisymm (dot_le_kSourceSupport P ![0, b, -a] hvStar_reg) (by linarith)⟩⟩

/-- Helper: both `id` point `(0, H(Y_j|X))` and `const` point `(H(X), H(Y_j))` lie in `Rm P 1`. -/
lemma id_point_mem_Rm1 {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) :
    Fin.cases (0 : ℝ) (fun j => sourceHYGivenX P j) ∈ Rm P 1 := by
  let C := nestedChainOfChannel P (fun _ : X => pointMass ())
  let c : Fin 3 → ℝ := ![0, 0, 0]
  have hfeas : C.FeasibleCosts c := by
    refine ⟨rfl, fun s => ?_⟩
    fin_cases s <;> simp [c, NestedChain.stageStepInfo, InfoTheory.Bridge.condMutualInfo_nonneg]
  refine ⟨C, c, hfeas, ?_⟩
  funext i; refine Fin.cases rfl (fun j => ?_) i
  simp only [NestedChain.tuple, Fin.cases_succ]
  have hH2 : condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 2 t))) = sourceHYGivenX P j := by
    let eX : C.stageType 2 ≃ X := Equiv.cast (by unfold NestedChain.stageType; simp)
    have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.2 j, C.stageVal 2 t))) (Equiv.refl _) eX
    rw [InfoTheory.Bridge.map_comp_eq] at h; dsimp only [Function.comp_def, Equiv.refl_apply] at h
    have hm : C.joint.map (fun t => (t.2.2 j, eX (C.stageVal 2 t))) =
        P.map (fun t => (t.2 j, t.1)) := by
      have h' := congrArg (ProbDist.map (fun t : X × (∀ k : Fin m, Y k) => (t.2 j, t.1))) C.margXY
      rw [InfoTheory.Bridge.map_comp_eq] at h'
      rw [← h']; congr 1
    rw [hm] at h; exact h.symm
  have hle_all : ∀ s : Fin 3, sourceHYGivenX P j ≤ condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal s t))) + c s := by
    intro s
    have hcs : c s = 0 := by fin_cases s <;> rfl
    rw [hcs, add_zero]
    fin_cases s <;> dsimp only
    · -- s = 0: H(Y_j | U_0) = H(Y_j) ≥ H(Y_j | X)
      let eU : C.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
      have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.2 j, C.stageVal 0 t))) (Equiv.refl _) eU
      rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h
      dsimp only [Function.comp_def, Equiv.refl_apply] at h
      have hm : C.joint.map (fun t => t.2.2 j) = P.map (fun t => t.2 j) := by
        have h' := congrArg (ProbDist.map (fun t : X × (∀ k : Fin m, Y k) => t.2 j)) C.margXY
        rw [InfoTheory.Bridge.map_comp_eq] at h'; exact h'
      change sourceHYGivenX P j ≤ condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 0 t)))
      rw [← h, hm]
      have hfst : (P.map (fun t => (t.2 j, t.1))).fst = P.map (fun t => t.2 j) := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [← hfst]; exact condEntropy_le_shannonEntropy _
    · -- s = 1: H(Y_j | Unit) = H(Y_j) ≥ H(Y_j | X)
      let eU : C.stageType 1 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; dsimp only [C, nestedChainOfChannel]; simp)
      have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.2 j, C.stageVal 1 t))) (Equiv.refl _) eU
      rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h
      dsimp only [Function.comp_def, Equiv.refl_apply] at h
      have hm : C.joint.map (fun t => t.2.2 j) = P.map (fun t => t.2 j) := by
        have h' := congrArg (ProbDist.map (fun t : X × (∀ k : Fin m, Y k) => t.2 j)) C.margXY
        rw [InfoTheory.Bridge.map_comp_eq] at h'; exact h'
      change sourceHYGivenX P j ≤ condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 1 t)))
      rw [← h, hm]
      have hfst : (P.map (fun t => (t.2 j, t.1))).fst = P.map (fun t => t.2 j) := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [← hfst]; exact condEntropy_le_shannonEntropy _
    · change sourceHYGivenX P j ≤ condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 2 t)))
      rw [hH2]
  symm; apply le_antisymm
  · have hle := Finset.inf'_le (f := fun s : Fin 3 => condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal s t))) + c s)
      (Finset.mem_univ (2 : Fin 3))
    rw [hH2] at hle; exact le_trans hle (by simp [c])
  · rw [Finset.le_inf'_iff]; intro s _; exact hle_all s

lemma const_point_mem_Rm1 {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) :
    Fin.cases (sourceHX P) (fun j => sourceHY P j) ∈ Rm P 1 := by
  let C := nestedChainOfChannel P (fun _ : X => pointMass ())
  let c : Fin 3 → ℝ := ![0, 0, sourceHX P]
  have hfeas : C.FeasibleCosts c := by
    refine ⟨rfl, fun s => ?_⟩
    fin_cases s
    · simp [c, NestedChain.stageStepInfo, InfoTheory.Bridge.condMutualInfo_nonneg]
    · refine ⟨by change 0 ≤ sourceHX P - 0; rw [sub_zero]; exact shannonEntropy_nonneg _, ?_⟩
      change sourceHX P - 0 ≤ C.stageStepInfo 1
      rw [sub_zero]; unfold NestedChain.stageStepInfo
      rw [condMutualInfo_eq_condEntropy_sub',
        InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
      have h1 : condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 1 t))) = sourceHX P := by
        let eU : C.stageType 1 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; dsimp only [C, nestedChainOfChannel]; simp)
        have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.1, C.stageVal 1 t))) (Equiv.refl _) eU
        rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h
        dsimp only [Function.comp_def, Equiv.refl_apply] at h
        have hm : C.joint.map (fun t => t.2.1) = P.fst := by
          have h' := congrArg (ProbDist.map Prod.fst) C.margXY
          rw [InfoTheory.Bridge.map_comp_eq, ← fst_eq_map] at h'; exact h'
        rw [← h, hm]; rfl
      have h2 : condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t)))) = 0 := by
        apply le_antisymm _ (condEntropy_nonneg _)
        let eX : C.stageType 2 ≃ X := Equiv.cast (by unfold NestedChain.stageType; simp)
        unfold condEntropy
        have hs := InfoTheory.Bridge.shannonEntropy_map_injective
          (C.joint.map (fun t => (C.stageVal 2 t, C.stageVal 1 t)))
          (f := fun p => (eX p.1, p)) (fun a b h => (Prod.mk.inj h).2)
        rw [InfoTheory.Bridge.map_comp_eq] at hs
        have hfun : (fun p => (eX p.1, p)) ∘ (fun t => (C.stageVal 2 t, C.stageVal 1 t)) =
            (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t))) := by
          funext t; refine Prod.ext ?_ rfl
          change eX (C.stageVal 2 t) = t.2.1
          unfold NestedChain.stageVal; simp [eX]; exact cast_eq _ _
        rw [hfun] at hs
        have hsnd : (C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t)))).snd =
            C.joint.map (fun t => (C.stageVal 2 t, C.stageVal 1 t)) := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hs, hsnd, sub_self]
      change sourceHX P ≤ condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 1 t))) -
        condEntropy (C.joint.map (fun t => (t.2.1, (C.stageVal 2 t, C.stageVal 1 t))))
      rw [h1, h2, sub_zero]
  refine ⟨C, c, hfeas, ?_⟩
  funext i; refine Fin.cases rfl (fun j => ?_) i
  simp only [NestedChain.tuple, Fin.cases_succ]
  have hH0 : condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 0 t))) = sourceHY P j := by
    let eU : C.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
    have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.2 j, C.stageVal 0 t))) (Equiv.refl _) eU
    rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h
    dsimp only [Function.comp_def, Equiv.refl_apply] at h
    have hm : C.joint.map (fun t => t.2.2 j) = P.map (fun t => t.2 j) := by
      have h' := congrArg (ProbDist.map (fun t : X × (∀ k : Fin m, Y k) => t.2 j)) C.margXY
      rw [InfoTheory.Bridge.map_comp_eq] at h'; exact h'
    rw [← h, hm]; rfl
  have hH1 : condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 1 t))) = sourceHY P j := by
    let eU : C.stageType 1 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; dsimp only [C, nestedChainOfChannel]; simp)
    have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.2 j, C.stageVal 1 t))) (Equiv.refl _) eU
    rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h
    dsimp only [Function.comp_def, Equiv.refl_apply] at h
    have hm : C.joint.map (fun t => t.2.2 j) = P.map (fun t => t.2 j) := by
      have h' := congrArg (ProbDist.map (fun t : X × (∀ k : Fin m, Y k) => t.2 j)) C.margXY
      rw [InfoTheory.Bridge.map_comp_eq] at h'; exact h'
    rw [← h, hm]; rfl
  have hH2 : condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 2 t))) = sourceHYGivenX P j := by
    let eX : C.stageType 2 ≃ X := Equiv.cast (by unfold NestedChain.stageType; simp)
    have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.2 j, C.stageVal 2 t))) (Equiv.refl _) eX
    rw [InfoTheory.Bridge.map_comp_eq] at h; dsimp only [Function.comp_def, Equiv.refl_apply] at h
    have hm : C.joint.map (fun t => (t.2.2 j, eX (C.stageVal 2 t))) =
        P.map (fun t => (t.2 j, t.1)) := by
      have h' := congrArg (ProbDist.map (fun t : X × (∀ k : Fin m, Y k) => (t.2 j, t.1))) C.margXY
      rw [InfoTheory.Bridge.map_comp_eq] at h'
      rw [← h']; congr 1
    rw [hm] at h; exact h.symm
  have hge : sourceHY P j ≤ sourceHYGivenX P j + sourceHX P := by
    have := (kSourceRegion_universal_bounds P (const_point_mem_kSourceRegion P)).2.2.1 j
    simpa using this
  symm; apply le_antisymm
  · have hle := Finset.inf'_le (f := fun s : Fin 3 => condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal s t))) + c s)
      (Finset.mem_univ (0 : Fin 3))
    rw [hH0] at hle; exact le_trans hle (by simp [c])
  · rw [Finset.le_inf'_iff]; intro s _
    fin_cases s <;> dsimp only
    · change sourceHY P j ≤ condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 0 t))) + c 0
      rw [hH0]; simp [c]
    · change sourceHY P j ≤ condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 1 t))) + c 1
      rw [hH1]; simp [c]
    · change sourceHY P j ≤ condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 2 t))) + c 2
      rw [hH2]; simpa [c] using hge

private lemma swapNestedChain1_mem_Rm {X : Type} {Y : Fin 2 → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 2, Y j)))
    (eSwap : (∀ j : Fin 2, Y j) ≃ (∀ j : Fin 2, Y (1 - j)))
    (he0 : ∀ y, (eSwap.symm y) 0 = (show Y (1 - 1) = Y 0 from rfl) ▸ y 1)
    (he1 : ∀ y, (eSwap.symm y) 1 = (show Y (1 - 0) = Y 1 from rfl) ▸ y 0)
    {vsw : Fin 3 → ℝ} (hvsw : vsw ∈ Rm (P.map (fun t => (t.1, eSwap t.2))) 1) :
    (![vsw 0, vsw 2, vsw 1] : Fin 3 → ℝ) ∈ Rm P 1 := by
  rcases hvsw with ⟨C, c, hfeas, rfl⟩
  let C' : NestedChain P 1 :=
    { U := C.U, instFin := C.instFin
      joint := C.joint.map (fun t => (t.1, (t.2.1, eSwap.symm t.2.2)))
      margXY := by
        rw [InfoTheory.Bridge.map_comp_eq]
        have h1 : C.joint.map (fun t => (t.2.1, eSwap.symm t.2.2)) =
            (P.map (fun t => (t.1, eSwap t.2))).map (fun t => (t.1, eSwap.symm t.2)) := by
          have h' := congrArg (ProbDist.map (fun t => (t.1, eSwap.symm t.2))) C.margXY
          rw [InfoTheory.Bridge.map_comp_eq] at h'; exact h'
        change C.joint.map (fun t => (t.2.1, eSwap.symm t.2.2)) = P
        rw [h1, InfoTheory.Bridge.map_comp_eq]
        have hid : (fun t : X × (∀ j : Fin 2, Y j) => (t.1, eSwap.symm (eSwap t.2))) = id := by
          funext ⟨x, y⟩; exact Prod.ext rfl (eSwap.symm_apply_apply y)
        change P.map (fun t => (t.1, eSwap.symm (eSwap t.2))) = P
        rw [hid]; exact map_id_eq P
      markovY := by
        have hm := C.markovY
        unfold IsMarkovChain at hm ⊢
        simp only [InfoTheory.Bridge.map_comp_eq] at hm ⊢
        rw [condMutualInfo_eq_condEntropy_sub'] at hm ⊢
        simp only [InfoTheory.Bridge.map_comp_eq] at hm ⊢
        have hb := condEntropy_map_prodCongr
          (C.joint.map (fun t => (t.1, (t.2.2, t.2.1)))) (Equiv.refl _) (Equiv.prodCongr eSwap.symm (Equiv.refl X))
        rw [InfoTheory.Bridge.map_comp_eq] at hb
        simp only [Function.comp_def, Equiv.refl_apply, Equiv.prodCongr_apply, Prod.map_apply] at hm hb ⊢
        linarith
      markovStep := fun s => by
        have hs := C.markovStep s
        have hsame : (C.joint.map (fun t => (t.1, (t.2.1, eSwap.symm t.2.2)))).map
            (fun t => ((fun k : {k : Fin 1 // k.1 < s.1} => t.1 k.1), t.1 s,
              ((fun k : {k : Fin 1 // s.1 < k.1} => t.1 k.1), t.2.1))) =
          C.joint.map (fun t => ((fun k : {k : Fin 1 // k.1 < s.1} => t.1 k.1), t.1 s,
            ((fun k : {k : Fin 1 // s.1 < k.1} => t.1 k.1), t.2.1))) := by
          rw [InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hsame]; exact hs }
  have hC'j : C'.joint = C.joint.map (fun t => (t.1, (t.2.1, eSwap.symm t.2.2))) := rfl
  have hstage : ∀ (s : Fin 3) (t : (∀ k : Fin 1, C.U k) × X × (∀ j : Fin 2, Y (1 - j))),
      C'.stageVal s (t.1, (t.2.1, eSwap.symm t.2.2)) = C.stageVal s t := fun s t => by
    fin_cases s <;> rfl
  have hfeas' : C'.FeasibleCosts c := by
    refine ⟨hfeas.1, fun s => ?_⟩
    have hstep : C'.stageStepInfo s = C.stageStepInfo s := by
      unfold NestedChain.stageStepInfo
      rw [hC'j, InfoTheory.Bridge.map_comp_eq]
      apply congrArg condMutualInfo; apply congrArg (fun f => C.joint.map f)
      funext t; exact Prod.ext rfl (Prod.ext (hstage s.succ t) (hstage s.castSucc t))
    rw [hstep]; exact hfeas.2 s
  refine ⟨C', c, hfeas', ?_⟩
  symm; funext i; fin_cases i
  · rfl
  · change C'.tuple c (0 : Fin 2).succ = C.tuple c (1 : Fin 2).succ
    unfold NestedChain.tuple; simp only [Fin.cases_succ]
    refine Finset.inf'_congr Finset.univ_nonempty rfl fun s _ => ?_
    congr 1
    apply congrArg condEntropy; rw [hC'j, InfoTheory.Bridge.map_comp_eq]
    apply congrArg (fun f => C.joint.map f); funext t
    exact Prod.ext (he0 t.2.2) (hstage s t)
  · change C'.tuple c (1 : Fin 2).succ = C.tuple c (0 : Fin 2).succ
    unfold NestedChain.tuple; simp only [Fin.cases_succ]
    refine Finset.inf'_congr Finset.univ_nonempty rfl fun s _ => ?_
    congr 1
    apply congrArg condEntropy; rw [hC'j, InfoTheory.Bridge.map_comp_eq]
    apply congrArg (fun f => C.joint.map f); funext t
    exact Prod.ext (he1 t.2.2) (hstage s t)

/-- **Corollary 1 (`cor:three-source`), Part 2**: For every three-source `P` and every
    `w : Fin 3 → ℝ` with `w 0 ≤ 0`, `s_P(w)` is attained in `Rm P 1`. -/
theorem threeSource_R1_exact_nonpos_w0 {X : Type} {Y : Fin 2 → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin 2, Y j))) (w : Fin 3 → ℝ) (hw0 : w 0 ≤ 0) :
    (∃ v ∈ Rm P 1, dot w v = kSourceSupport P w) ∧
    (∀ v ∈ Rm P 1, dot w v ≤ kSourceSupport P w) := by
  have hle_all : ∀ v ∈ Rm P 1, dot w v ≤ kSourceSupport P w := fun v hv =>
    dot_le_kSourceSupport P w (RparStoch_clconv_subset_kSourceRegion P
      (subset_closure (subset_convexHull ℝ _ (Rm_subset_RparStoch P 1 hv))))
  refine ⟨?_, hle_all⟩
  -- Helper: w 0 = 0 case for all sign patterns of (w 1, w 2)
  have hw0_zero : ∀ w1 w2 : ℝ, ∃ v ∈ Rm P 1, dot ![0, w1, w2] v = kSourceSupport P ![0, w1, w2] := by
    intro w1 w2
    by_cases h1 : 0 ≤ w1
    · by_cases h2 : 0 ≤ w2
      · -- Both ≥ 0: Theorem 1(e) + binningClamp of const_point_mem_Rm1!
        obtain ⟨v₀, _, hv0_nn, hv0_le, hsup⟩ := (kSourceSupport_nonneg_out P).2 ![0, w1, w2] (fun j => by fin_cases j <;> assumption)
        have hcl := binningClamp_mem_Rm1 P (const_point_mem_Rm1 P) hv0_nn (by simpa using hv0_le)
        refine ⟨_, hcl, ?_⟩
        rw [hsup]; unfold dot; rw [Fin.sum_univ_succ]; simp [binningClamp]
      · -- w1 ≥ 0, w2 < 0: direct from threeSource_w0_zero_formula!
        have ha : 0 ≤ -w2 := by linarith
        obtain ⟨_, _, v, hv, hdot⟩ := threeSource_w0_zero_formula P ha h1
        have heq : (![0, w1, -(-w2)] : Fin 3 → ℝ) = ![0, w1, w2] := by ext i; fin_cases i <;> simp
        rw [heq] at hdot; exact ⟨v, hv, hdot⟩
    · by_cases h2 : 0 ≤ w2
      · -- w1 < 0, w2 ≥ 0: swap the two outputs Y 0 and Y 1 and apply threeSource_w0_zero_formula!
        let eSwap : (∀ j : Fin 2, Y j) ≃ (∀ j : Fin 2, Y (1 - j)) :=
          { toFun := fun y j => y (1 - j)
            invFun := fun y j => (show Y (1 - (1 - j)) = Y j by fin_cases j <;> rfl) ▸ y (1 - j)
            left_inv := fun y => by funext j; fin_cases j <;> rfl
            right_inv := fun y => by funext j; fin_cases j <;> rfl }
        let Pswap : ProbDist (X × (∀ j : Fin 2, Y (1 - j))) := P.map (fun t => (t.1, eSwap t.2))
        have ha : 0 ≤ -w1 := by linarith
        obtain ⟨_, _, vsw, hvsw, hdotsw⟩ := threeSource_w0_zero_formula Pswap ha h2
        let swapVec : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun v => ![v 0, v 2, v 1]
        have hRm_back : swapVec vsw ∈ Rm P 1 :=
          swapNestedChain1_mem_Rm P eSwap (fun _ => rfl) (fun _ => rfl) hvsw
        have hsup_eq : kSourceSupport Pswap ![0, w2, -(-w1)] = kSourceSupport P ![0, w1, w2] := by
          -- kSourceRegion Pswap = swapVec '' kSourceRegion P!
          have hreg : kSourceRegion Pswap = swapVec '' kSourceRegion P := by
            let eSwV : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) :=
              { toFun := swapVec, invFun := swapVec
                left_inv := fun v => by funext i; fin_cases i <;> rfl
                right_inv := fun v => by funext i; fin_cases i <;> rfl
                continuous_toFun := by
                  rw [continuous_pi_iff]; intro i; fin_cases i <;> exact continuous_apply _
                continuous_invFun := by
                  rw [continuous_pi_iff]; intro i; fin_cases i <;> exact continuous_apply _ }
            unfold kSourceRegion
            rw [show swapVec '' closure (kSourceSet P) = eSwV '' closure (kSourceSet P) from rfl, eSwV.image_closure]
            congr 1; ext u
            have hset_eq : ∀ n K f, kSourceTuple Pswap n K f = swapVec (kSourceTuple P n K f) := by
              intro n K f
              have hprod : prodDist Pswap n = (prodDist P n).map (fun z i => ((z i).1, eSwap (z i).2)) :=
                (prodDist_map P (fun t => (t.1, eSwap t.2)) n).symm
              funext i; fin_cases i
              · change condEntropy ((prodDist Pswap n).map (fun z => (fun i => (z i).1, f (fun i => (z i).1)))) / (n : ℝ) =
                    condEntropy ((prodDist P n).map (fun z => (fun i => (z i).1, f (fun i => (z i).1)))) / (n : ℝ)
                rw [hprod, InfoTheory.Bridge.map_comp_eq]; rfl
              · change condEntropy ((prodDist Pswap n).map (fun z => (fun i => (z i).2 0, f (fun i => (z i).1)))) / (n : ℝ) =
                    condEntropy ((prodDist P n).map (fun z => (fun i => (z i).2 1, f (fun i => (z i).1)))) / (n : ℝ)
                rw [hprod, InfoTheory.Bridge.map_comp_eq]; rfl
              · change condEntropy ((prodDist Pswap n).map (fun z => (fun i => (z i).2 1, f (fun i => (z i).1)))) / (n : ℝ) =
                    condEntropy ((prodDist P n).map (fun z => (fun i => (z i).2 0, f (fun i => (z i).1)))) / (n : ℝ)
                rw [hprod, InfoTheory.Bridge.map_comp_eq]; rfl
            constructor
            · rintro ⟨n, K, f, hn, hK, rfl⟩
              exact ⟨kSourceTuple P n K f, ⟨n, K, f, hn, hK, rfl⟩, (hset_eq n K f).symm⟩
            · rintro ⟨v, ⟨n, K, f, hn, hK, rfl⟩, rfl⟩
              exact ⟨n, K, f, hn, hK, (hset_eq n K f).symm⟩
          unfold kSourceSupport
          rw [hreg]; congr 1; ext val
          constructor
          · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
            refine ⟨v, hv, ?_⟩
            unfold dot swapVec; rw [Fin.sum_univ_three, Fin.sum_univ_three]; simp; ring
          · rintro ⟨v, hv, rfl⟩
            refine ⟨swapVec v, ⟨v, hv, rfl⟩, ?_⟩
            unfold dot swapVec; rw [Fin.sum_univ_three, Fin.sum_univ_three]; simp; ring
        refine ⟨swapVec vsw, hRm_back, ?_⟩
        rw [← hsup_eq, ← hdotsw]
        unfold dot swapVec; rw [Fin.sum_univ_three, Fin.sum_univ_three]; simp; ring
      · -- Both < 0: attained at id_point_mem_Rm1!
        have hsup := kSourceSupport_neg_w0_nonpos_out P le_rfl ![w1, w2] (fun j => by fin_cases j <;> simp <;> linarith)
        rw [neg_zero] at hsup
        have hweq : Fin.cases (0 : ℝ) ![w1, w2] = ![0, w1, w2] := by ext i; fin_cases i <;> rfl
        rw [hweq] at hsup
        refine ⟨_, id_point_mem_Rm1 P, ?_⟩
        rw [hsup]; unfold dot; rw [Fin.sum_univ_succ]; simp
  -- Now handle general w 0 ≤ 0!
  have hweq : w = Fin.cases (w 0) (fun j => w j.succ) := by
    funext i; refine Fin.cases rfl (fun _ => rfl) i
  by_cases h0 : w 0 = 0
  · obtain ⟨v, hv, hdot⟩ := hw0_zero (w 1) (w 2)
    have heq : (![0, w 1, w 2] : Fin 3 → ℝ) = w := by ext i; fin_cases i <;> simp [h0]
    rw [heq] at hdot; exact ⟨v, hv, hdot⟩
  · have ha₀ : 0 < -w 0 := lt_of_le_of_ne (by linarith) (by intro h; apply h0; linarith)
    let a₀ := -w 0
    let w_out : Fin 2 → ℝ := fun j => w j.succ
    have hw_rew : w = Fin.cases (-a₀) w_out := by
      funext i; refine Fin.cases (by simp [a₀]) (fun _ => rfl) i
    by_cases h1 : 0 < w 1
    · by_cases h2 : 0 < w 2
      · -- Both > 0: Theorem 1(e) + binningClamp of const_point_mem_Rm1!
        obtain ⟨v₀, _, hv0_nn, hv0_le, hsup⟩ := (kSourceSupport_nonneg_out P).2 w (fun j => by fin_cases j <;> [exact h1.le; exact h2.le])
        have hcl := binningClamp_mem_Rm1 P (const_point_mem_Rm1 P) hv0_nn (by simpa using hv0_le)
        refine ⟨_, hcl, ?_⟩
        rw [hsup]; unfold dot; rw [Fin.sum_univ_succ]; simp [binningClamp]
      · -- Singleton P_+ = {0}: Theorem 1(c) + binningClamp_mem_Rm1!
        have hsing := kSourceSupport_neg_w0_singleton P ha₀ w_out 0 h1 (fun j hj => by fin_cases j; exact absurd rfl hj; exact not_lt.mp h2)
        let w' := w_out - Pi.single 0 a₀
        obtain ⟨vStar, hvStar, hdotStar⟩ := hw0_zero (w' 0) (w' 1)
        have hw'eq : (![0, w' 0, w' 1] : Fin 3 → ℝ) = Fin.cases 0 w' := by ext i; fin_cases i <;> rfl
        rw [hw'eq] at hdotStar
        have hvStar_reg : vStar ∈ kSourceRegion P :=
          RparStoch_clconv_subset_kSourceRegion P (subset_closure (subset_convexHull ℝ _ (Rm_subset_RparStoch P 1 hvStar)))
        have hbStar := kSourceRegion_universal_bounds P hvStar_reg
        let t := vStar 1 - sourceHYGivenX P 0
        have ht0 : 0 ≤ t := by have h := (hbStar.2.1 0).1; change sourceHYGivenX P 0 ≤ vStar 1 at h; linarith
        have htv : t ≤ vStar 0 := by have h := hbStar.2.2.1 0; change vStar 1 - vStar 0 ≤ sourceHYGivenX P 0 at h; linarith
        have hcl := binningClamp_mem_Rm1 P hvStar ht0 htv
        refine ⟨_, hcl, le_antisymm (hle_all _ hcl) ?_⟩
        rw [hw_rew, hsing, ← hdotStar]
        unfold dot; rw [Fin.sum_univ_three, Fin.sum_univ_three]
        have hm0 : min (vStar 1) (sourceHYGivenX P 0 + t) = vStar 1 := by rw [min_eq_left (by dsimp only [t]; linarith)]
        have hm1 : w 2 * min (vStar 2) (sourceHYGivenX P 1 + t) ≥ w 2 * vStar 2 :=
          mul_le_mul_of_nonpos_left (min_le_left _ _) (not_lt.mp h2)
        have h1s : (1 : Fin 3) = (0 : Fin 2).succ := rfl
        have h2s : (2 : Fin 3) = (1 : Fin 2).succ := rfl
        rw [h1s, h2s]
        simp only [Fin.cases_zero, Fin.cases_succ, w', w_out, Pi.sub_apply, Pi.single_apply,
          binningClamp, a₀, ↓reduceIte, Fin.one_eq_zero_iff, zero_mul, zero_add]
        rw [if_neg (by decide : (2 : ℕ) ≠ 1), sub_zero, ← h1s, ← h2s, hm0]
        dsimp only [t]; linarith
    · by_cases h2 : 0 < w 2
      · -- Singleton P_+ = {1}: Theorem 1(c) + binningClamp_mem_Rm1!
        have hsing := kSourceSupport_neg_w0_singleton P ha₀ w_out 1 h2 (fun j hj => by fin_cases j; exact not_lt.mp h1; exact absurd rfl hj)
        let w' := w_out - Pi.single 1 a₀
        obtain ⟨vStar, hvStar, hdotStar⟩ := hw0_zero (w' 0) (w' 1)
        have hw'eq : (![0, w' 0, w' 1] : Fin 3 → ℝ) = Fin.cases 0 w' := by ext i; fin_cases i <;> rfl
        rw [hw'eq] at hdotStar
        have hvStar_reg : vStar ∈ kSourceRegion P :=
          RparStoch_clconv_subset_kSourceRegion P (subset_closure (subset_convexHull ℝ _ (Rm_subset_RparStoch P 1 hvStar)))
        have hbStar := kSourceRegion_universal_bounds P hvStar_reg
        let t := vStar 2 - sourceHYGivenX P 1
        have ht0 : 0 ≤ t := by have h := (hbStar.2.1 1).1; change sourceHYGivenX P 1 ≤ vStar 2 at h; linarith
        have htv : t ≤ vStar 0 := by have h := hbStar.2.2.1 1; change vStar 2 - vStar 0 ≤ sourceHYGivenX P 1 at h; linarith
        have hcl := binningClamp_mem_Rm1 P hvStar ht0 htv
        refine ⟨_, hcl, le_antisymm (hle_all _ hcl) ?_⟩
        rw [hw_rew, hsing, ← hdotStar]
        unfold dot; rw [Fin.sum_univ_three, Fin.sum_univ_three]
        have hm1 : min (vStar 2) (sourceHYGivenX P 1 + t) = vStar 2 := by rw [min_eq_left (by dsimp only [t]; linarith)]
        have hm0 : w 1 * min (vStar 1) (sourceHYGivenX P 0 + t) ≥ w 1 * vStar 1 :=
          mul_le_mul_of_nonpos_left (min_le_left _ _) (not_lt.mp h1)
        have h1s : (1 : Fin 3) = (0 : Fin 2).succ := rfl
        have h2s : (2 : Fin 3) = (1 : Fin 2).succ := rfl
        rw [h1s, h2s]
        simp only [Fin.cases_zero, Fin.cases_succ, w', w_out, Pi.sub_apply, Pi.single_apply,
          binningClamp, a₀, ↓reduceIte, Fin.zero_eq_one_iff, zero_mul, zero_add]
        rw [if_neg (by decide : (2 : ℕ) ≠ 1), sub_zero, ← h1s, ← h2s, hm1]
        dsimp only [t]; linarith
      · -- P_+ = ∅: id_point_mem_Rm1!
        have hsup := kSourceSupport_neg_w0_nonpos_out P ha₀.le w_out (fun j => by fin_cases j <;> exact not_lt.mp (by assumption))
        refine ⟨_, id_point_mem_Rm1 P, ?_⟩
        rw [hw_rew, hsup]; unfold dot; rw [Fin.sum_univ_succ]; simp

end InfoTheory.PaperProofs.FourSourceEntropyBinning

open Lean InfoTheory.PaperProofs.FourSourceEntropyBinning in
run_cmd do
  for decl in [``threeSource_w0_zero_formula, ``threeSource_R1_exact_nonpos_w0] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
