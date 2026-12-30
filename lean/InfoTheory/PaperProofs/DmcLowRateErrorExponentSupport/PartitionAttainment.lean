import InfoTheory.PaperProofs.DmcLowRateErrorExponentSupport.PartitionBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Semicontinuity.Basic

/-! Attainment in the finite-channel variational formulas. -/

noncomputable section

namespace InfoTheory.PaperProofs.DmcLowRateErrorExponent

open InfoTheory Set
open scoped BigOperators

private def compatibleMatrices {β : Type*} [Fintype β] (W : DMC Bool β) :
    Set (Bool × β → ℝ) :=
  {v | (∀ xy, 0 ≤ v xy) ∧ (∀ x, ∑ y, v (x, y) = 1) ∧
    (∀ xy, W.trans xy.1 xy.2 = 0 → v xy = 0)}

private lemma isCompact_compatibleMatrices {β : Type*} [Fintype β] (W : DMC Bool β) :
    IsCompact (compatibleMatrices W) := by
  have hn : IsClosed {v : Bool × β → ℝ | ∀ xy, 0 ≤ v xy} := by
    rw [show {v : Bool × β → ℝ | ∀ xy, 0 ≤ v xy} =
      ⋂ xy : Bool × β, {v : Bool × β → ℝ | 0 ≤ v xy} by ext; simp]
    exact isClosed_iInter fun xy => isClosed_le continuous_const (continuous_apply xy)
  have hs : IsClosed {v : Bool × β → ℝ | ∀ x, ∑ y, v (x, y) = 1} := by
    rw [show {v : Bool × β → ℝ | ∀ x, ∑ y, v (x, y) = 1} =
      ⋂ x : Bool, {v : Bool × β → ℝ | ∑ y, v (x, y) = 1} by ext; simp]
    exact isClosed_iInter fun x =>
      isClosed_eq (continuous_finsetSum _ fun y _ => continuous_apply (x, y)) continuous_const
  have hz : IsClosed {v : Bool × β → ℝ | ∀ xy, W.trans xy.1 xy.2 = 0 → v xy = 0} := by
    rw [show {v : Bool × β → ℝ | ∀ xy, W.trans xy.1 xy.2 = 0 → v xy = 0} =
      ⋂ xy : {xy : Bool × β // W.trans xy.1 xy.2 = 0}, {v : Bool × β → ℝ | v xy.val = 0} by
        ext v
        simp]
    exact isClosed_iInter fun xy => isClosed_eq (continuous_apply xy.val) continuous_const
  have hc : IsCompact (univ.pi fun _ : Bool × β => Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hc.of_isClosed_subset (hn.inter (hs.inter hz)) ?_
  intro v hv xy _
  refine ⟨hv.1 xy, ?_⟩
  calc
    v xy ≤ ∑ y, v (xy.1, y) := by
      simpa using Finset.single_le_sum (fun y (_ : y ∈ Finset.univ) => hv.1 (xy.1, y))
        (Finset.mem_univ xy.2)
    _ = 1 := hv.2.1 xy.1

private def matrixChannel {β : Type*} [Fintype β] {W : DMC Bool β}
    {v : Bool × β → ℝ} (hv : v ∈ compatibleMatrices W) : DMC Bool β where
  trans := fun x y => v (x, y)
  nonneg := fun x y => hv.1 (x, y)
  sum_one := hv.2.1

private def entropyOfMass {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  ∑ a, -(f a * Real.log (f a)) / Real.log 2

private lemma entropyOfMass_eq {α : Type*} [Fintype α] (P : ProbDist α) :
    entropyOfMass P.pmf = shannonEntropy P := by
  unfold entropyOfMass shannonEntropy
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold negPLogP
  rcases (P.nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  · simp only [hx.not_ge, ite_false, log2]
    ring

private lemma continuous_entropyOfMass {α : Type*} [Fintype α] :
    Continuous (entropyOfMass : (α → ℝ) → ℝ) := by
  unfold entropyOfMass
  exact continuous_finsetSum _ fun a _ =>
    ((Real.continuous_mul_log.comp (continuous_apply a)).neg).div_const _

private def partitionObjective {β : Type*} [Fintype β] (W : DMC Bool β) (ρ : ℝ)
    (p : Bool → ℝ) (v : Bool × β → ℝ) : ℝ :=
  let j := fun xy : Bool × β => p xy.1 * v xy
  (∑ x : Bool, p x * ∑ y : β,
    (v (x, y) * Real.log (v (x, y)) - v (x, y) * Real.log (W.trans x y)) / Real.log 2) +
      ρ * (entropyOfMass (fun x : Bool => ∑ y : β, j (x, y)) +
        entropyOfMass (fun y : β => ∑ x : Bool, j (x, y)) - entropyOfMass j)

private lemma partitionObjective_eq {β : Type*} [Fintype β] (W V : DMC Bool β)
    (P : ProbDist Bool) (ρ : ℝ) (hV : SupportCompat W V) :
    partitionObjective W ρ P.pmf (fun xy => V.trans xy.1 xy.2) =
      condKL P V W + ρ * V.mutualInfo P := by
  have hKL : (∑ x : Bool, P.pmf x * ∑ y : β,
      (V.trans x y * Real.log (V.trans x y) - V.trans x y * Real.log (W.trans x y)) /
        Real.log 2) = condKL P V W := by
    unfold condKL
    refine Finset.sum_congr rfl fun x _ => congrArg (P.pmf x * ·) ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    rcases (V.nonneg x y).eq_or_lt with hz | hp
    · simp [← hz]
    · have hwp : W.trans x y ≠ 0 := fun hw => hp.ne' (hV x y hw)
      rw [ite_eq_right hp.not_ge, log2, Real.log_div hp.ne' hwp]
      ring
  unfold partitionObjective DMC.mutualInfo mutualInfo
  rw [← entropyOfMass_eq (V.joint P).fst, ← entropyOfMass_eq (V.joint P).snd,
    ← entropyOfMass_eq (V.joint P)]
  exact congrArg (fun d => d + ρ * (entropyOfMass (V.joint P).fst.pmf +
    entropyOfMass (V.joint P).snd.pmf - entropyOfMass (V.joint P).pmf)) hKL

private lemma continuous_partitionObjective {β : Type*} [Fintype β] (W : DMC Bool β) (ρ : ℝ) :
    Continuous (fun z : (Bool → ℝ) × (Bool × β → ℝ) => partitionObjective W ρ z.1 z.2) := by
  unfold partitionObjective
  let Ω := (Bool → ℝ) × (Bool × β → ℝ)
  have hp (x : Bool) : Continuous (fun z : Ω => z.1 x) :=
    (continuous_apply x).comp continuous_fst
  have hv (xy : Bool × β) : Continuous (fun z : Ω => z.2 xy) :=
    (continuous_apply xy).comp continuous_snd
  have hj (xy : Bool × β) : Continuous (fun z : Ω => z.1 xy.1 * z.2 xy) :=
    (hp xy.1).mul (hv xy)
  have hfst : Continuous (fun z : Ω => fun x : Bool => ∑ y : β, z.1 x * z.2 (x, y)) :=
    continuous_pi fun x => continuous_finsetSum _ fun y _ => hj (x, y)
  have hsnd : Continuous (fun z : Ω => fun y : β => ∑ x : Bool, z.1 x * z.2 (x, y)) :=
    continuous_pi fun y => continuous_finsetSum _ fun x _ => hj (x, y)
  have hd : Continuous (fun z : Ω => ∑ x : Bool, z.1 x * ∑ y : β,
      (z.2 (x, y) * Real.log (z.2 (x, y)) - z.2 (x, y) * Real.log (W.trans x y)) / Real.log 2) :=
    continuous_finsetSum _ fun x _ => (hp x).mul (continuous_finsetSum _ fun y _ =>
      ((Real.continuous_mul_log.comp (hv (x, y))).sub
        ((hv (x, y)).mul_const (Real.log (W.trans x y)))).div_const _)
  exact hd.add ((((continuous_entropyOfMass.comp hfst).add (continuous_entropyOfMass.comp hsnd)).sub
    (continuous_entropyOfMass.comp (continuous_pi hj))).const_mul ρ)

private lemma matrix_mem_compat {β : Type*} [Fintype β] (W V : DMC Bool β)
    (hV : SupportCompat W V) : (fun xy : Bool × β => V.trans xy.1 xy.2) ∈ compatibleMatrices W :=
  ⟨fun xy => V.nonneg xy.1 xy.2, V.sum_one, fun xy => hV xy.1 xy.2⟩

set_option maxHeartbeats 800000 in
/-- The infimum defining the constant-composition dual is a minimum on the
compact support-compatible channel class. -/
theorem gp_attained {β : Type*} [Fintype β] (W : DMC Bool β) (P : ProbDist Bool)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ V : DMC Bool β, SupportCompat W V ∧ GP W P ρ = condKL P V W + ρ * V.mutualInfo P := by
  have hW : SupportCompat W W := fun _ _ h => h
  have hc : Continuous (partitionObjective W ρ P.pmf) := by
    have hp : Continuous (fun v : Bool × β → ℝ => (P.pmf, v)) :=
      continuous_const.prodMk continuous_id
    have hcomp := (continuous_partitionObjective W ρ).comp hp
    simpa only [Function.comp_def] using hcomp
  obtain ⟨v, hv, hmin⟩ := (isCompact_compatibleMatrices W).exists_isMinOn
    ⟨_, matrix_mem_compat W W hW⟩ hc.continuousOn
  let V := matrixChannel hv
  have hV : SupportCompat W V := fun x y => hv.2.2 (x, y)
  refine ⟨V, hV, ?_⟩
  have hn (U : DMC Bool β) : 0 ≤ U.mutualInfo P :=
    InfoTheory.Bridge.mutualInfo_nonneg (U.joint P)
  refine le_antisymm (GP_le_of_compat W P ρ hρ V hV fun U _ => hn U) ?_
  unfold GP
  refine le_csInf ⟨_, V, hV, rfl⟩ ?_
  rintro _ ⟨U, hU, rfl⟩
  have hle := isMinOn_iff.1 hmin _ (matrix_mem_compat W U hU)
  have hVeq : condKL P V W + ρ * V.mutualInfo P = partitionObjective W ρ P.pmf v :=
    (partitionObjective_eq W V P ρ hV).symm
  simpa only [hVeq, partitionObjective_eq W U P ρ hU] using hle

private def binaryMass (q : ℝ) (x : Bool) : ℝ :=
  if x then q else 1 - q

private lemma binaryMass_of_probDist (P : ProbDist Bool) : binaryMass (P.pmf true) = P.pmf := by
  have hsum := P.sum_one
  rw [Fintype.sum_bool] at hsum
  funext x
  cases x
  · simp [binaryMass]
    linarith
  · rfl

private lemma gp_eq_iInf {β : Type*} [Fintype β] (W : DMC Bool β) (P : ProbDist Bool) (ρ : ℝ) :
    GP W P ρ = ⨅ V : {U : DMC Bool β // SupportCompat W U},
      partitionObjective W ρ (binaryMass (P.pmf true)) (fun xy => V.val.trans xy.1 xy.2) := by
  rw [binaryMass_of_probDist]
  unfold GP iInf
  congr 1
  ext z
  constructor
  · rintro ⟨V, hV, rfl⟩
    exact ⟨⟨V, hV⟩, partitionObjective_eq W V P ρ hV⟩
  · rintro ⟨⟨V, hV⟩, rfl⟩
    exact ⟨V, hV, partitionObjective_eq W V P ρ hV⟩

set_option maxHeartbeats 800000 in
private lemma gp_maximizer {β : Type*} [Fintype β] (W : DMC Bool β)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ P : ProbDist Bool, ∀ Q : ProbDist Bool, GP W Q ρ ≤ GP W P ρ := by
  let C := {U : DMC Bool β // SupportCompat W U}
  let f (V : C) (q : ℝ) := partitionObjective W ρ (binaryMass q) (fun xy => V.val.trans xy.1 xy.2)
  let g (q : ℝ) := ⨅ V : C, f V q
  have hp : Continuous binaryMass := by
    refine continuous_pi fun x => ?_
    cases x
    · have hc : Continuous (fun q : ℝ => 1 - q) := continuous_const.sub continuous_id
      simpa [binaryMass] using hc
    · change Continuous (id : ℝ → ℝ)
      exact continuous_id
  have hcont (V : C) : Continuous (f V) := by
    have hpv : Continuous (fun q : ℝ => (binaryMass q, fun xy : Bool × β =>
        V.val.trans xy.1 xy.2)) := hp.prodMk continuous_const
    have hcomp := (continuous_partitionObjective W ρ).comp hpv
    simpa only [Function.comp_def, f] using hcomp
  have hbdd (q : ℝ) (hq : q ∈ Icc 0 1) : BddBelow (range fun V : C => f V q) := by
    let P := ProbDist.bernoulli q hq.1 hq.2
    refine ⟨0, ?_⟩
    rintro _ ⟨V, rfl⟩
    have heq : binaryMass q = P.pmf := rfl
    change 0 ≤ partitionObjective W ρ (binaryMass q) (fun xy => V.val.trans xy.1 xy.2)
    rw [heq, partitionObjective_eq W V.val P ρ V.property]
    exact add_nonneg (condKL_nonneg P V.val W V.property)
      (mul_nonneg hρ (InfoTheory.Bridge.mutualInfo_nonneg (V.val.joint P)))
  have hsemi : UpperSemicontinuousOn g (Icc 0 1) :=
    upperSemicontinuousOn_ciInf (s := Icc (0 : ℝ) 1) (f := f) hbdd fun V =>
      (hcont V).continuousOn.upperSemicontinuousOn
  have hI : (Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨q, hq, hmax⟩ := hsemi.exists_isMaxOn hI isCompact_Icc
  let P := ProbDist.bernoulli q hq.1 hq.2
  refine ⟨P, fun Q => ?_⟩
  have hsum := Q.sum_one
  rw [Fintype.sum_bool] at hsum
  have hQ : Q.pmf true ∈ Icc 0 1 := ⟨Q.nonneg true, by linarith [Q.nonneg false]⟩
  have hle : g (Q.pmf true) ≤ g q := isMaxOn_iff.1 hmax _ hQ
  rw [gp_eq_iInf W P ρ, gp_eq_iInf W Q ρ]
  exact hle

/-- The maximum over input laws in Lemma 3(1) is attained and equals `A_W`. -/
theorem partition_dual_max_attained {β : Type*} [Fintype β] (W : DMC Bool β)
    (hW : DistinctOverlapping W) (hSion : SionSlaterInput W) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ P : ProbDist Bool, GP W P ρ = AW W ρ ∧ ∀ Q : ProbDist Bool, GP W Q ρ ≤ GP W P ρ := by
  obtain ⟨P, hP⟩ := gp_maximizer W hρ
  refine ⟨P, ?_, hP⟩
  rw [← (partition_duality_of_overlap W hW hSion).2.1 ρ hρ]
  refine le_antisymm (le_csSup ?_ ⟨P, rfl⟩) (csSup_le ⟨_, P, rfl⟩ ?_)
  · refine ⟨GP W P ρ, ?_⟩
    rintro v ⟨Q, rfl⟩
    exact hP Q
  · rintro v ⟨Q, rfl⟩
    exact hP Q

run_cmd do
  for result in #[``gp_attained, ``partition_dual_max_attained] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DmcLowRateErrorExponent
