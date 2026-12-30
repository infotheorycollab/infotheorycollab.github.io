import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.ConditionalEntropyDifference
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.TwoErasurePart2c
import Lean.Util.CollectAxioms

/-! The dominating-output case of the negative-input support reduction. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

private lemma blockConditionalEntropy {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    (P : ProbDist Ω) (pair : Ω → A × B) (n : ℕ) :
    condEntropy ((prodDist P n).map (fun z => (fun i => (pair (z i)).1, fun i => (pair (z i)).2))) =
      (n : ℝ) * condEntropy (P.map pair) := by
  let split : (Fin n → A × B) → (Fin n → A) × (Fin n → B) :=
    fun z => (fun i => (z i).1, fun i => (z i).2)
  have hm : ((prodDist (P.map pair) n).map split) =
      (prodDist P n).map (fun z => (fun i => (pair (z i)).1, fun i => (pair (z i)).2)) := by
    rw [← prodDist_map P pair n, InfoTheory.Bridge.map_comp_eq]
    rfl
  rw [← hm]
  exact condEntropy_prodDist_pair (P.map pair) n

set_option maxHeartbeats 1200000 in
/-- A pairwise source marginal degraded through another output has no larger entropy gain. The
    equality is required only under the actual input law. -/
lemma degraded_marginal_dominates {k : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin k, Y j))) {j₁ j₂ : Fin k}
    (D : Channel (Y j₁) (Y j₂))
    (hdeg : P.map (fun t => (t.1, t.2 j₂)) =
      jointOfChannel P.fst (compChannel (sourceChannel P j₁) D)) :
    ∀ v ∈ kSourceRegion P,
      v j₂.succ - sourceHYGivenX P j₂ ≤ v j₁.succ - sourceHYGivenX P j₁ := by
  classical
  let Hset : Set (Fin (k + 1) → ℝ) :=
    { v | v j₂.succ - sourceHYGivenX P j₂ ≤ v j₁.succ - sourceHYGivenX P j₁ }
  have hH_closed : IsClosed Hset :=
    isClosed_le ((continuous_apply j₂.succ).sub continuous_const) ((continuous_apply j₁.succ).sub continuous_const)
  have hsub : kSourceRegion P ⊆ Hset := by
    unfold kSourceRegion; refine closure_minimal ?_ hH_closed
    rintro _ ⟨n, K, f, hn, hK, rfl⟩
    change kSourceTuple P n K f j₂.succ - sourceHYGivenX P j₂ ≤ kSourceTuple P n K f j₁.succ - sourceHYGivenX P j₁
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    -- Couple X - Y_{j₁} - Y_{j₂} physically: P₀(x, y₁, y₂) = PX(x) W₁(y₁|x) D(y₂|y₁)
    let P₀ : ProbDist (X × Y j₁ × Y j₂) :=
      { pmf := fun t => P.fst.pmf t.1 * (sourceChannel P j₁ t.1).pmf t.2.1 * (D t.2.1).pmf t.2.2
        nonneg := fun t => mul_nonneg (mul_nonneg (P.fst.nonneg _) ((sourceChannel P j₁ _).nonneg _)) ((D _).nonneg _)
        sum_one := by
          rw [Fintype.sum_prod_type]
          trans ∑ x : X, P.fst.pmf x
          · refine Finset.sum_congr rfl fun x _ => ?_
            rw [Fintype.sum_prod_type]
            trans ∑ y₁ : Y j₁, P.fst.pmf x * (sourceChannel P j₁ x).pmf y₁
            · refine Finset.sum_congr rfl fun y₁ _ => ?_
              change (∑ y₂, P.fst.pmf x * (sourceChannel P j₁ x).pmf y₁ * (D y₁).pmf y₂) = _
              rw [← Finset.mul_sum, (D y₁).sum_one, mul_one]
            · rw [← Finset.mul_sum, (sourceChannel P j₁ x).sum_one, mul_one]
          · exact P.fst.sum_one }
    have hm1 : P₀.map (fun t => (t.1, t.2.1)) = P.map (fun t => (t.1, t.2 j₁)) := by
      rw [sourceChannel_joint P j₁]; apply ProbDist.ext_pmf; funext ⟨x, y₁⟩
      dsimp only [ProbDist.map, P₀, jointOfChannel]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single y₁]
        · simp only [↓reduceIte, ← Finset.mul_sum, (D y₁).sum_one, mul_one]
        · intro y' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hm2 : P₀.map (fun t => (t.1, t.2.2)) = P.map (fun t => (t.1, t.2 j₂)) := by
      rw [hdeg]; apply ProbDist.ext_pmf; funext ⟨x, y₂⟩
      dsimp only [ProbDist.map, P₀, jointOfChannel, compChannel, pushforward, ProbDist.snd]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single y₂]
        · simp only [↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y₁ _ => by ring
        · intro y' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- By DPI on (F, X^n) - Y_{j₁}^n - Y_{j₂}^n: I(X^n; Y_{j₂}^n | F) ≤ I(X^n; Y_{j₁}^n | F)!
    -- Equivalently: H(Y_{j₂}^n | F) - H(Y_{j₂}^n | X^n) ≤ H(Y_{j₁}^n | F) - H(Y_{j₁}^n | X^n)!
    let Pn := prodDist P₀ n
    have hmark : condMutualInfo (Pn.map (fun z => ((fun i => (z i).1, f (fun i => (z i).1)), fun i => (z i).2.2, fun i => (z i).2.1))) = 0 := by
      refine condMutualInfo_eq_zero_of_factor _
        (fun xf y1 => if f xf.1 = xf.2 then ∏ i : Fin n, (P.fst.pmf (xf.1 i) * (sourceChannel P j₁ (xf.1 i)).pmf (y1 i)) else 0)
        (fun y1 y2 => ∏ i : Fin n, (D (y1 i)).pmf (y2 i))
        (fun xf y1 => by
          split_ifs
          · exact Finset.prod_nonneg fun _ _ => mul_nonneg (P.fst.nonneg _) ((sourceChannel P j₁ _).nonneg _)
          · exact le_rfl)
        (fun y1 y2 => Finset.prod_nonneg fun _ _ => (D _).nonneg _)
        (fun xf y2 y1 => by
          dsimp only [ProbDist.map, Pn, prodDist, P₀]
          by_cases hf : f xf.1 = xf.2
          · simp only [hf, ↓reduceIte]
            rw [Finset.sum_eq_single (fun i => (xf.1 i, y1 i, y2 i))]
            · have he : ((xf.1, f xf.1), y2, y1) = (xf, y2, y1) := Prod.ext (Prod.ext rfl hf) rfl
              rw [ite_eq_left he, ← Finset.prod_mul_distrib]
            · intro z _ hne
              simp [show ((fun i => (z i).1, f (fun i => (z i).1)), fun i => (z i).2.2, fun i => (z i).2.1) ≠ (xf, y2, y1) from fun h => by
                apply hne; funext i
                have h1 := congrFun (Prod.mk.inj (Prod.mk.inj h).1).1 i
                have h2 := congrFun (Prod.mk.inj (Prod.mk.inj h).2).1 i
                have h3 := congrFun (Prod.mk.inj (Prod.mk.inj h).2).2 i
                exact Prod.ext h1 (Prod.ext h3 h2)]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hf, ↓reduceIte, zero_mul]
            refine Finset.sum_eq_zero fun z _ => ?_
            apply ite_eq_right
            intro he
            have hxf := congrArg Prod.fst he
            have hx := congrArg Prod.fst hxf
            have hF := congrArg Prod.snd hxf
            exact hf ((congrArg f hx).symm.trans hF))
    rw [condMutualInfo_comm', condMutualInfo_eq_condEntropy_sub'] at hmark
    simp only [InfoTheory.Bridge.map_comp_eq] at hmark
    change condEntropy (Pn.map (fun z => (fun i => (z i).2.2, fun i => (z i).2.1))) -
      condEntropy (Pn.map (fun z => (fun i => (z i).2.2, (fun i => (z i).1, f (fun i => (z i).1)), fun i => (z i).2.1))) =
      0 at hmark
    have hfull := (sub_eq_zero.mp hmark).symm
    -- Remove either X^n or F from the Markov conditioning using entropy monotonicity.
    have hH2_given_1F : condEntropy (Pn.map (fun z => (fun i => (z i).2.2, (fun i => (z i).2.1, f (fun i => (z i).1))))) =
        condEntropy (Pn.map (fun z => (fun i => (z i).2.2, fun i => (z i).2.1))) := by
      apply le_antisymm
      · have hle := InfoTheory.Bridge.condEntropy_le_map_right
          (Pn.map (fun z => (fun i => (z i).2.2, (fun i => (z i).2.1, f (fun i => (z i).1))))) Prod.fst
        rw [InfoTheory.Bridge.map_comp_eq] at hle; exact hle
      · have hle := InfoTheory.Bridge.condEntropy_le_map_right
          (Pn.map (fun z => (fun i => (z i).2.2, ((fun i => (z i).1, f (fun i => (z i).1)), fun i => (z i).2.1))))
          (fun p => (p.2, p.1.2))
        rw [InfoTheory.Bridge.map_comp_eq] at hle
        exact hfull.ge.trans hle
    have hH2_given_1X : condEntropy (Pn.map (fun z => (fun i => (z i).2.2, (fun i => (z i).2.1, fun i => (z i).1)))) =
        condEntropy (Pn.map (fun z => (fun i => (z i).2.2, fun i => (z i).2.1))) := by
      apply le_antisymm
      · have hle := InfoTheory.Bridge.condEntropy_le_map_right
          (Pn.map (fun z => (fun i => (z i).2.2, (fun i => (z i).2.1, fun i => (z i).1)))) Prod.fst
        rw [InfoTheory.Bridge.map_comp_eq] at hle; exact hle
      · have hle := InfoTheory.Bridge.condEntropy_le_map_right
          (Pn.map (fun z => (fun i => (z i).2.2, ((fun i => (z i).1, f (fun i => (z i).1)), fun i => (z i).2.1))))
          (fun p => (p.2, p.1.1))
        rw [InfoTheory.Bridge.map_comp_eq] at hle
        exact hfull.ge.trans hle
    -- Apply the conditional-entropy difference identity for F and X^n.
    have hsubF := condEntropy_diff_eq_conditioned_diff (Pn.map (fun z => (fun i => (z i).2.2, fun i => (z i).2.1, f (fun i => (z i).1))))
    have hsubX := condEntropy_diff_eq_conditioned_diff (Pn.map (fun z => (fun i => (z i).2.2, fun i => (z i).2.1, fun i => (z i).1)))
    simp only [InfoTheory.Bridge.map_comp_eq] at hsubF hsubX
    change condEntropy (Pn.map (fun z => (fun i => (z i).2.2, f (fun i => (z i).1)))) -
      condEntropy (Pn.map (fun z => (fun i => (z i).2.1, f (fun i => (z i).1)))) =
      condEntropy (Pn.map (fun z => (fun i => (z i).2.2, (fun i => (z i).2.1, f (fun i => (z i).1))))) -
      condEntropy (Pn.map (fun z => (fun i => (z i).2.1, (fun i => (z i).2.2, f (fun i => (z i).1))))) at hsubF
    change condEntropy (Pn.map (fun z => (fun i => (z i).2.2, fun i => (z i).1))) -
      condEntropy (Pn.map (fun z => (fun i => (z i).2.1, fun i => (z i).1))) =
      condEntropy (Pn.map (fun z => (fun i => (z i).2.2, (fun i => (z i).2.1, fun i => (z i).1)))) -
      condEntropy (Pn.map (fun z => (fun i => (z i).2.1, (fun i => (z i).2.2, fun i => (z i).1)))) at hsubX
    rw [hH2_given_1F] at hsubF
    rw [hH2_given_1X] at hsubX
    -- Notice H(Y₁^n | Y₂^n, X^n) ≤ H(Y₁^n | Y₂^n, F) since F = f(X^n) is deterministic given X^n!
    have h1_given_2 : condEntropy (Pn.map (fun z => (fun i => (z i).2.1, (fun i => (z i).2.2, fun i => (z i).1)))) ≤
        condEntropy (Pn.map (fun z => (fun i => (z i).2.1, (fun i => (z i).2.2, f (fun i => (z i).1))))) := by
      have hle := InfoTheory.Bridge.condEntropy_le_map_right
        (Pn.map (fun z => (fun i => (z i).2.1, (fun i => (z i).2.2, fun i => (z i).1))))
        (fun p => (p.1, f p.2))
      rw [InfoTheory.Bridge.map_comp_eq] at hle; exact hle
    have hdiff_n : condEntropy (Pn.map (fun z => (fun i => (z i).2.2, f (fun i => (z i).1)))) -
        condEntropy (Pn.map (fun z => (fun i => (z i).2.2, fun i => (z i).1))) ≤
        condEntropy (Pn.map (fun z => (fun i => (z i).2.1, f (fun i => (z i).1)))) -
        condEntropy (Pn.map (fun z => (fun i => (z i).2.1, fun i => (z i).1))) := by
      linarith only [hsubF, hsubX, h1_given_2]
    have hm1n : (prodDist P₀ n).map (fun z => fun i => ((z i).1, (z i).2.1)) =
        (prodDist P n).map (fun z => fun i => ((z i).1, (z i).2 j₁)) := by
      rw [prodDist_map P₀ (fun t => (t.1, t.2.1)) n, prodDist_map P (fun t => (t.1, t.2 j₁)) n, hm1]
    have hm2n : (prodDist P₀ n).map (fun z => fun i => ((z i).1, (z i).2.2)) =
        (prodDist P n).map (fun z => fun i => ((z i).1, (z i).2 j₂)) := by
      rw [prodDist_map P₀ (fun t => (t.1, t.2.2)) n, prodDist_map P (fun t => (t.1, t.2 j₂)) n, hm2]
    -- Transfer the two block marginals back to the original source.
    have hY1F : Pn.map (fun z => (fun i => (z i).2.1, f (fun i => (z i).1))) =
        (prodDist P n).map (fun z => (fun i => (z i).2 j₁, f (fun i => (z i).1))) := by
      dsimp only [Pn]; trans ((prodDist P₀ n).map (fun z => fun i => ((z i).1, (z i).2.1))).map (fun z => (fun i => (z i).2, f (fun i => (z i).1)))
      · rw [InfoTheory.Bridge.map_comp_eq]; rfl
      · rw [hm1n, InfoTheory.Bridge.map_comp_eq]; rfl
    have hY2F : Pn.map (fun z => (fun i => (z i).2.2, f (fun i => (z i).1))) =
        (prodDist P n).map (fun z => (fun i => (z i).2 j₂, f (fun i => (z i).1))) := by
      dsimp only [Pn]; trans ((prodDist P₀ n).map (fun z => fun i => ((z i).1, (z i).2.2))).map (fun z => (fun i => (z i).2, f (fun i => (z i).1)))
      · rw [InfoTheory.Bridge.map_comp_eq]; rfl
      · rw [hm2n, InfoTheory.Bridge.map_comp_eq]; rfl
    have hm1YX := congrArg (fun Q : ProbDist (X × Y j₁) => Q.map Prod.swap) hm1
    simp only [InfoTheory.Bridge.map_comp_eq] at hm1YX
    change P₀.map (fun z => (z.2.1, z.1)) = P.map (fun z => (z.2 j₁, z.1)) at hm1YX
    have hm2YX := congrArg (fun Q : ProbDist (X × Y j₂) => Q.map Prod.swap) hm2
    simp only [InfoTheory.Bridge.map_comp_eq] at hm2YX
    change P₀.map (fun z => (z.2.2, z.1)) = P.map (fun z => (z.2 j₂, z.1)) at hm2YX
    have hY1X : condEntropy (Pn.map (fun z => (fun i => (z i).2.1, fun i => (z i).1))) =
        (n : ℝ) * sourceHYGivenX P j₁ := by
      rw [sourceHYGivenX, ← hm1YX]
      exact blockConditionalEntropy P₀ (fun z => (z.2.1, z.1)) n
    have hY2X : condEntropy (Pn.map (fun z => (fun i => (z i).2.2, fun i => (z i).1))) =
        (n : ℝ) * sourceHYGivenX P j₂ := by
      rw [sourceHYGivenX, ← hm2YX]
      exact blockConditionalEntropy P₀ (fun z => (z.2.2, z.1)) n
    rw [hY1F, hY2F, hY1X, hY2X] at hdiff_n
    simp only [kSourceTuple, Fin.cases_succ]
    have hdiv := div_le_div_of_nonneg_right hdiff_n hn_pos.le
    rwa [sub_div, sub_div, mul_div_cancel_left₀ _ hn_pos.ne', mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv
  exact hsub

/-- Theorem 1(c), when the positive-weight marginals have a common dominating observation. -/
theorem kSourceSupport_neg_w0_degraded {k : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin k, Y j))) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (w_out : Fin k → ℝ) (jStar : Fin k) (hjStar : 0 < w_out jStar)
    (hdeg : ∀ j : Fin k, 0 < w_out j → j ≠ jStar → ∃ D : Channel (Y jStar) (Y j),
      P.map (fun t => (t.1, t.2 j)) = jointOfChannel P.fst (compChannel (sourceChannel P jStar) D)) :
    kSourceSupport P (Fin.cases (-a₀) w_out) =
      a₀ * sourceHYGivenX P jStar + kSourceSupport P (Fin.cases 0 (w_out - Pi.single jStar a₀)) := by
  apply kSourceSupport_neg_w0_dominating P ha₀ w_out jStar hjStar
  intro v hv j hj
  by_cases h : j = jStar
  · subst j
    exact le_rfl
  · obtain ⟨D, hD⟩ := hdeg j hj h
    exact degraded_marginal_dominates P D hD v hv

/-- Theorem 1(c) with the Markov factorization of the original observations. -/
theorem kSourceSupport_neg_w0_markov {k : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin k, Y j))) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (w_out : Fin k → ℝ) (jStar : Fin k) (hjStar : 0 < w_out jStar)
    (hmarkov : ∀ j : Fin k, 0 < w_out j → j ≠ jStar → ∃ D : Channel (Y jStar) (Y j),
      ∀ x y z, (P.map (fun t => (t.1, t.2 jStar, t.2 j))).pmf (x, y, z) =
        P.fst.pmf x * (sourceChannel P jStar x).pmf y * (D y).pmf z) :
    kSourceSupport P (Fin.cases (-a₀) w_out) =
      a₀ * sourceHYGivenX P jStar + kSourceSupport P (Fin.cases 0 (w_out - Pi.single jStar a₀)) := by
  classical
  apply kSourceSupport_neg_w0_degraded P ha₀ w_out jStar hjStar
  intro j hj hne
  obtain ⟨D, hD⟩ := hmarkov j hj hne
  refine ⟨D, ?_⟩
  let R := P.map (fun t => (t.1, t.2 jStar, t.2 j))
  have hProj : R.map (fun t => (t.1, t.2.2)) = P.map (fun t => (t.1, t.2 j)) := by
    rw [show R = P.map (fun t => (t.1, t.2 jStar, t.2 j)) from rfl, InfoTheory.Bridge.map_comp_eq] <;> rfl
  rw [← hProj]
  apply ProbDist.ext_pmf
  funext ⟨x, z⟩
  dsimp only [ProbDist.map, jointOfChannel, compChannel, pushforward, ProbDist.snd]
  change ∀ x y z, R.pmf (x, y, z) =
    P.fst.pmf x * (sourceChannel P jStar x).pmf y * (D y).pmf z at hD
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single z]
    · simp [hD, Finset.mul_sum, mul_assoc]
    · intro z' _ hz
      exact Finset.sum_eq_zero fun _ _ => if_neg (fun h => hz (Prod.mk.inj h).2)
    · exact fun hz => (hz (Finset.mem_univ z)).elim
  · intro x' _ hx
    exact Finset.sum_eq_zero fun _ _ => if_neg (fun h => hx (Prod.mk.inj h).1)
  · exact fun hx => (hx (Finset.mem_univ x)).elim

open Lean in
run_cmd do
  for result in #[``degraded_marginal_dominates, ``kSourceSupport_neg_w0_degraded, ``kSourceSupport_neg_w0_markov] do
    let axioms ← collectAxioms result
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {result}: {axioms}"

end InfoTheory.PaperProofs.FourSourceEntropyBinning
