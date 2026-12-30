import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ConcaveEnvelope
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.CoopAndMartonAlgebraic

/-! # The one-letter BSSC dual optimizer -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.BinarySkewSymmetricBc

/-- On the BSSC, the average output entropy `(1/2)(H(Y) + H(Z))` at any binary input
`P : ProbDist Bool` is at most `h(1/4)`. -/
theorem bssc_avg_output_entropy_le (P : ProbDist Bool) :
    (1 / 2 : ℝ) * shannonEntropy (((Known.Operational.marginalFst binarySkewSymmetricBC).joint P).snd) +
    (1 / 2 : ℝ) * shannonEntropy (((Known.Operational.marginalSnd binarySkewSymmetricBC).joint P).snd) ≤
      binaryEntropy (1 / 4) := by
  have hs : P.pmf true + P.pmf false = 1 := by rw [← Fintype.sum_bool]; exact P.sum_one
  have hp0 : 0 ≤ P.pmf true := P.nonneg true
  have hp1 : P.pmf true ≤ 1 := by linarith [P.nonneg false]
  have hf : P.pmf false = 1 - P.pmf true := by linarith
  have hY : shannonEntropy (((Known.Operational.marginalFst binarySkewSymmetricBC).joint P).snd) =
      binaryEntropy (P.pmf true / 2) := by
    unfold shannonEntropy binaryEntropy
    simp only [Known.joint_snd_pmf, Fintype.sum_bool,
      Known.Certificates.BinarySkewSymmetricBc.zChannel₁_trans]
    simp only [ite_true, Bool.true_eq_false, ite_false, mul_one, mul_zero, zero_add, add_zero, hf]
    have h1 : P.pmf true * (1 / 2 : ℝ) = P.pmf true / 2 := by ring
    have h2 : P.pmf true / 2 + (1 - P.pmf true) = 1 - P.pmf true / 2 := by ring
    rw [h1, h2]
  have hZ : shannonEntropy (((Known.Operational.marginalSnd binarySkewSymmetricBC).joint P).snd) =
      binaryEntropy ((1 - P.pmf true) / 2) := by
    unfold shannonEntropy binaryEntropy
    simp only [Known.joint_snd_pmf, Fintype.sum_bool,
      Known.Certificates.BinarySkewSymmetricBc.zChannel₂_trans]
    simp only [ite_true, Bool.false_eq_true, ite_false, mul_one, mul_zero, zero_add, add_zero, hf]
    have h1 : (1 - P.pmf true) * (1 / 2 : ℝ) = (1 - P.pmf true) / 2 := by ring
    have h2 : P.pmf true + (1 - P.pmf true) / 2 = 1 - (1 - P.pmf true) / 2 := by ring
    rw [h1, h2]; ring
  rw [hY, hZ]
  have hmem1 : P.pmf true / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hmem2 : (1 - P.pmf true) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hc := concaveOn_binaryEntropy.2 hmem1 hmem2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  have hcomb : (1 / 2 : ℝ) * (P.pmf true / 2) + (1 / 2 : ℝ) * ((1 - P.pmf true) / 2) = 1 / 4 := by ring
  rw [hcomb] at hc
  exact hc

/-- **Theorem 4(a), one-letter dual evaluation on `T_0 = bssc`:**
For the `U = X` (`V` constant) branch at `X ~ Bern(q)` and `(α, b) = (1/2, 0)`,
`G_{bssc}(1/2, 0; P) = (1/2) h(q/2) - (1/2) h((1 - q)/2) - q`. -/
theorem bssc_dual_branch_eval {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    dualFuncG binarySkewSymmetricBC (1 / 2) (fun _ => 0)
      ((ProbDist.bernoulli q hq0 hq1).map (fun x => (x, (), x))) =
      (1 / 2 : ℝ) * binaryEntropy (q / 2) - (1 / 2 : ℝ) * binaryEntropy ((1 - q) / 2) - q := by
  unfold dualFuncG
  simp only [mul_zero, Finset.sum_const_zero, add_zero]
  set P := ProbDist.bernoulli q hq0 hq1
  set Pux := P.map (fun x => (x, (), x))
  set J := bcDualJoint binarySkewSymmetricBC Pux
  have hHY : shannonEntropy (J.map (fun z => z.2.1)) = binaryEntropy (q / 2) := by
    unfold shannonEntropy binaryEntropy
    simp only [ProbDist.map, J, bcDualJoint, Pux, P, ProbDist.bernoulli, binarySkewSymmetricBC,
      Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique]
    norm_num
    have h1 : q * (1 / 2 : ℝ) = q / 2 := by ring
    have h2 : q / 2 + ((1 - q) * (1 / 2 : ℝ) + (1 - q) * (1 / 2 : ℝ)) = 1 - q / 2 := by ring
    rw [h1, h2]
  have hHZ : shannonEntropy (J.map (fun z => z.2.2)) = binaryEntropy ((1 - q) / 2) := by
    unfold shannonEntropy binaryEntropy
    simp only [ProbDist.map, J, bcDualJoint, Pux, P, ProbDist.bernoulli, binarySkewSymmetricBC,
      Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique]
    norm_num
    have h1 : (1 - q) * (1 / 2 : ℝ) = (1 - q) / 2 := by ring
    have h2 : q * (1 / 2 : ℝ) + q * (1 / 2 : ℝ) + (1 - q) / 2 = 1 - (1 - q) / 2 := by ring
    rw [h1, h2]; ring
  have hIUY : mutualInfo (J.map (fun z => (z.1.1, z.2.1))) = binaryEntropy (q / 2) - q := by
    have heq : J.map (fun z => (z.1.1, z.2.1)) =
        (Known.Operational.marginalFst binarySkewSymmetricBC).joint P := by
      refine probDist_eq_of_pmf_eq fun xy => ?_
      cases xy with | mk x y =>
      cases x <;> cases y <;>
        simp [ProbDist.map, J, bcDualJoint, Pux, P, ProbDist.bernoulli, DMC.joint,
          Known.Operational.marginalFst, binarySkewSymmetricBC, Fintype.sum_prod_type,
          Fintype.sum_bool, Fintype.sum_unique] <;> ring
    rw [heq]
    have hmi := Known.Certificates.BinarySkewSymmetricBc.zChannel₁_mutualInfo P
    unfold DMC.mutualInfo at hmi
    rw [hmi]
    simp only [P, ProbDist.bernoulli, ↓reduceIte, binaryEntropy]
  have hIVZ : mutualInfo (J.map (fun z => (z.1.2.1, z.2.2))) = 0 := by
    set Q := J.map (fun z => (z.1.2.1, z.2.2))
    unfold mutualInfo
    have hfst0 : shannonEntropy Q.fst = 0 := by
      unfold shannonEntropy
      rw [Fintype.sum_unique]
      have h1 : Q.fst.pmf default = 1 := by
        have hs := Q.fst.sum_one; rwa [Fintype.sum_unique] at hs
      rw [h1, Known.Certificates.BinarySkewSymmetricBc.negPLogP_one]
    have hsnd_eq : shannonEntropy Q.snd = shannonEntropy Q := by
      have hm : Q.snd = Q.map (Equiv.punitProd Bool) := by
        classical
        refine probDist_eq_of_pmf_eq fun b => ?_
        simp only [ProbDist.snd, ProbDist.map, Fintype.sum_unique, Fintype.sum_prod_type,
          Equiv.punitProd_apply]
        rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [hb']
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hm, Bridge.shannonEntropy_map_equiv (Equiv.punitProd Bool)]
    rw [hfst0, hsnd_eq]; ring
  have hIUV : mutualInfo (Pux.map (fun t => (t.1, t.2.1))) = 0 := by
    set Q := Pux.map (fun t => (t.1, t.2.1))
    unfold mutualInfo
    have hsnd0 : shannonEntropy Q.snd = 0 := by
      unfold shannonEntropy
      rw [Fintype.sum_unique]
      have h1 : Q.snd.pmf default = 1 := by
        have hs := Q.snd.sum_one; rwa [Fintype.sum_unique] at hs
      rw [h1, Known.Certificates.BinarySkewSymmetricBc.negPLogP_one]
    have hfst_eq : shannonEntropy Q.fst = shannonEntropy Q := by
      have hm : Q.fst = Q.map (Equiv.prodPUnit Bool) := by
        classical
        refine probDist_eq_of_pmf_eq fun b => ?_
        simp only [ProbDist.fst, ProbDist.map, Fintype.sum_unique, Fintype.sum_prod_type,
          Equiv.prodPUnit_apply]
        rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [hb']
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hm, Bridge.shannonEntropy_map_equiv (Equiv.prodPUnit Bool)]
    rw [hsnd0, hfst_eq]; ring
  rw [hHY, hHZ, hIUY, hIVZ, hIUV]
  ring

private lemma oneLetterMutualInfo_le_fst {A B : Type*} [Fintype A] [Fintype B]
    (P : ProbDist (A × B)) : mutualInfo P ≤ shannonEntropy P.fst := by
  have h := Bridge.condEntropy_nonneg P
  unfold condEntropy at h
  unfold mutualInfo
  linarith

/-- Evaluation of the `V = X` (`U` constant) branch of `dualFuncG` on `T_0 = bssc`. -/
theorem bssc_dual_branch_snd_eval {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    dualFuncG binarySkewSymmetricBC (1 / 2) (fun _ => 0)
      ((ProbDist.bernoulli q hq0 hq1).map (fun x => ((), x, x))) =
      (1 / 2 : ℝ) * binaryEntropy ((1 - q) / 2) - (1 / 2 : ℝ) * binaryEntropy (q / 2) - (1 - q) := by
  unfold dualFuncG
  simp only [mul_zero, Finset.sum_const_zero, add_zero]
  set P := ProbDist.bernoulli q hq0 hq1
  set Pvx := P.map (fun x => ((), x, x))
  set J := bcDualJoint binarySkewSymmetricBC Pvx
  have hHY : shannonEntropy (J.map (fun z => z.2.1)) = binaryEntropy (q / 2) := by
    unfold shannonEntropy binaryEntropy
    simp only [ProbDist.map, J, bcDualJoint, Pvx, P, ProbDist.bernoulli, binarySkewSymmetricBC,
      Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique]
    norm_num
    have h1 : q * (1 / 2 : ℝ) = q / 2 := by ring
    have h2 : q / 2 + ((1 - q) * (1 / 2 : ℝ) + (1 - q) * (1 / 2 : ℝ)) = 1 - q / 2 := by ring
    rw [h1, h2]
  have hHZ : shannonEntropy (J.map (fun z => z.2.2)) = binaryEntropy ((1 - q) / 2) := by
    unfold shannonEntropy binaryEntropy
    simp only [ProbDist.map, J, bcDualJoint, Pvx, P, ProbDist.bernoulli, binarySkewSymmetricBC,
      Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique]
    norm_num
    have h1 : (1 - q) * (1 / 2 : ℝ) = (1 - q) / 2 := by ring
    have h2 : q * (1 / 2 : ℝ) + q * (1 / 2 : ℝ) + (1 - q) / 2 = 1 - (1 - q) / 2 := by ring
    rw [h1, h2]; ring
  have hIVZ : mutualInfo (J.map (fun z => (z.1.2.1, z.2.2))) = binaryEntropy ((1 - q) / 2) - (1 - q) := by
    have heq : J.map (fun z => (z.1.2.1, z.2.2)) =
        (Known.Operational.marginalSnd binarySkewSymmetricBC).joint P := by
      refine probDist_eq_of_pmf_eq fun xz => ?_
      cases xz with | mk x z =>
      cases x <;> cases z <;>
        simp [ProbDist.map, J, bcDualJoint, Pvx, P, ProbDist.bernoulli, DMC.joint,
          Known.Operational.marginalSnd, binarySkewSymmetricBC, Fintype.sum_prod_type,
          Fintype.sum_bool, Fintype.sum_unique] <;> ring
    rw [heq]
    have hmi := Known.Certificates.BinarySkewSymmetricBc.zChannel₂_mutualInfo P
    unfold DMC.mutualInfo at hmi
    rw [hmi]
    simp only [P, ProbDist.bernoulli, ↓reduceIte, Bool.false_eq_true, binaryEntropy]
  have hIUY : mutualInfo (J.map (fun z => (z.1.1, z.2.1))) = 0 := by
    apply le_antisymm _ (Bridge.mutualInfo_nonneg _)
    calc mutualInfo (J.map (fun z => (z.1.1, z.2.1)))
        ≤ shannonEntropy ((J.map (fun z => (z.1.1, z.2.1))).fst) :=
          oneLetterMutualInfo_le_fst _
      _ ≤ log2 (Fintype.card Unit) := Bridge.shannonEntropy_le_log2_card _
      _ = 0 := by simp [log2]
  have hIUV : mutualInfo (Pvx.map (fun t => (t.1, t.2.1))) = 0 := by
    apply le_antisymm _ (Bridge.mutualInfo_nonneg _)
    calc mutualInfo (Pvx.map (fun t => (t.1, t.2.1)))
        ≤ shannonEntropy ((Pvx.map (fun t => (t.1, t.2.1))).fst) :=
          oneLetterMutualInfo_le_fst _
      _ ≤ log2 (Fintype.card Unit) := Bridge.shannonEntropy_le_log2_card _
      _ = 0 := by simp [log2]
  rw [hHY, hHZ, hIUY, hIVZ, hIUV]
  ring

/-- The expression maximized in the first clause of Theorem 4(a). -/
noncomputable def bsscOneLetterDualBranch (q : ℝ) : ℝ :=
  (1 / 2 : ℝ) * binaryEntropy (q / 2) - (1 / 2 : ℝ) * binaryEntropy ((1 - q) / 2) - q

private lemma bsscOneLetterDualBranch_eq (q : ℝ) :
    bsscOneLetterDualBranch q = (1 / 2 : ℝ) * D_a (1 / 2) q - 1 / 2 := by
  unfold bsscOneLetterDualBranch D_a f_a
  have hq : (1 / 2 : ℝ) * q = q / 2 := by ring
  have hq' : (1 / 2 : ℝ) * (1 - q) = (1 - q) / 2 := by ring
  rw [hq, hq', Known.binaryEntropy_half]
  ring

private lemma bssc_bool_bernoulli (P : ProbDist Bool) :
    ∃ (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1), P = ProbDist.bernoulli q hq0 hq1 := by
  have hSum := P.sum_one
  rw [Fintype.sum_bool] at hSum
  refine ⟨P.pmf true, P.nonneg true, by linarith [P.nonneg false], ?_⟩
  refine probDist_eq_of_pmf_eq ?_
  intro x
  cases x
  · simpa [ProbDist.bernoulli] using (show P.pmf false = 1 - P.pmf true by linarith)
  · rfl

/-- The printed one-letter dual maximum is attained uniquely at the algebraic RTD parameter. -/
theorem bssc_dualFuncB_value_and_unique (hGJNW : GengJogNairWang13 binarySkewSymmetricBC) :
    let qstar := q_a (1 / 2)
    qstar ∈ Set.Icc (0 : ℝ) 1 ∧
    dualFuncB binarySkewSymmetricBC (1 / 2) (fun _ => 0) = bsscOneLetterDualBranch qstar ∧
    (∀ q ∈ Set.Icc (0 : ℝ) 1, q ≠ qstar → bsscOneLetterDualBranch q < bsscOneLetterDualBranch qstar) ∧
    binaryEntropy (1 / 4) + dualFuncB binarySkewSymmetricBC (1 / 2) (fun _ => 0) =
      martonSumRate binarySkewSymmetricBC := by
  intro qstar
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨hqstar, hD, hUnique⟩ := D_a_unique_max ha0 ha1
  have hq0 : 0 ≤ qstar := hqstar.1.le
  have hq1 : qstar ≤ 1 := hqstar.2.le.trans ha1.le
  have hStrict (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hne : q ≠ qstar) :
      bsscOneLetterDualBranch q < bsscOneLetterDualBranch qstar := by
    have hDlt := lt_of_le_of_ne (hD q hq) (fun hEq => hne (hUnique q hq hEq))
    rw [bsscOneLetterDualBranch_eq, bsscOneLetterDualBranch_eq]
    linarith
  have hMax (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : bsscOneLetterDualBranch q ≤ bsscOneLetterDualBranch qstar := by
    by_cases h : q = qstar
    · rw [h]
    · exact (hStrict q ⟨hq0, hq1⟩ h).le
  let valuesY := {v : ℝ | ∃ P : ProbDist Bool,
    v = dualFuncG binarySkewSymmetricBC (1 / 2) (fun _ => 0) (P.map (fun x => (x, (), x)))}
  let valuesZ := {v : ℝ | ∃ P : ProbDist Bool,
    v = dualFuncG binarySkewSymmetricBC (1 / 2) (fun _ => 0) (P.map (fun x => ((), x, x)))}
  have hAttainY : bsscOneLetterDualBranch qstar ∈ valuesY := by
    refine ⟨ProbDist.bernoulli qstar hq0 hq1, ?_⟩
    exact (bssc_dual_branch_eval hq0 hq1).symm
  have hBoundY : bsscOneLetterDualBranch qstar ∈ upperBounds valuesY := by
    rintro _ ⟨P, rfl⟩
    obtain ⟨q, h0, h1, rfl⟩ := bssc_bool_bernoulli P
    rw [bssc_dual_branch_eval]
    exact hMax q h0 h1
  have hAttainZ : bsscOneLetterDualBranch qstar ∈ valuesZ := by
    refine ⟨ProbDist.bernoulli (1 - qstar) (by linarith) (by linarith), ?_⟩
    rw [bssc_dual_branch_snd_eval, sub_sub_cancel] <;> rfl
  have hBoundZ : bsscOneLetterDualBranch qstar ∈ upperBounds valuesZ := by
    rintro _ ⟨P, rfl⟩
    obtain ⟨q, h0, h1, rfl⟩ := bssc_bool_bernoulli P
    rw [bssc_dual_branch_snd_eval]
    have h := hMax (1 - q) (by linarith) (by linarith)
    simpa [bsscOneLetterDualBranch] using h
  have hEqY : sSup valuesY = bsscOneLetterDualBranch qstar := (IsGreatest.csSup_eq ⟨hAttainY, hBoundY⟩)
  have hEqZ : sSup valuesZ = bsscOneLetterDualBranch qstar := (IsGreatest.csSup_eq ⟨hAttainZ, hBoundZ⟩)
  have hValue : dualFuncB binarySkewSymmetricBC (1 / 2) (fun _ => 0) = bsscOneLetterDualBranch qstar := by
    rw [hGJNW.dual_binary_branches]
    change max (sSup valuesY) (sSup valuesZ) = _
    rw [hEqY, hEqZ, max_self]
  refine ⟨⟨hq0, hq1⟩, hValue, hStrict, ?_⟩
  rw [hValue, bssc_martonSumRate_eq_rtd hGJNW]
  unfold bsscOneLetterDualBranch
  ring

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_avg_output_entropy_le,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_dualFuncB_value_and_unique] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
