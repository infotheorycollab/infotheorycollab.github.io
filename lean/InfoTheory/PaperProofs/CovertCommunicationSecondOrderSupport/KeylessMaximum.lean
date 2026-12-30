import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KeyedAsymptotics
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KeylessAchievable
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellTestingBook

/-! Theorem 2(2). Operational maxima with key cardinality one. -/
open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n w M : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]


theorem keyless_maximum (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    {ε s α : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hg : KeylessGap B W ε)
    (hs : 0 < s) (hα : 0 < α) (hα' : α < 1)
    (cover : (n : ℕ) → ProbDist (Fin n → Z) → Prop)
    (himp : ∀ n R, keylessBudgets W s α R → cover n R) :
    let a := s / √(chiSqDivergence (dmcRow W true) (dmcRow W false))
    let D := klNats (dmcRow B true) (dmcRow B false)
    let V := binaryVariance B
    (∃ L > 0, ∀ᶠ n : ℕ in atTop,
      let S := {M | KeyedMeasure B W ε n (cover n) M}
      let M := sSup S
      IsGreatest S M ∧ |log M - binaryRate D V ε (a*√n)| ≤ L ∧
        |log M - thirdOrderRate D V ε a n| ≤ L) →
    ∃ L > 0, ∀ᶠ n : ℕ in atTop,
      let S := {M | KeylessMeasure B W ε n (cover n) M}
      let M := sSup S
      IsGreatest S M ∧ |log M - binaryRate D V ε (a*√n)| ≤ L ∧
        |log M - thirdOrderRate D V ε a n| ≤ L := by
  intro a D V hkeyed
  obtain ⟨P,hP,hlo⟩ := keyless_achievable B W hb hw hne hD hε hε' hg hs hα hα'
  obtain ⟨Q,hQ,hhi⟩ := hkeyed
  refine ⟨P+2*Q,by positivity,?_⟩
  filter_upwards [hlo,hhi] with n hl hh
  intro S M
  let U := {m | KeyedMeasure B W ε n (cover n) m}
  let N := sSup U
  obtain ⟨m,⟨hm,enc,dec,herr,hco⟩,hlog⟩ := hl
  have hm' : m ∈ S := ⟨hm,enc,dec,herr,himp n _ hco⟩
  have hu : ∀ k ∈ S, k ≤ N := fun k hk =>
    hh.1.2 (KeylessMeasure.keyed (show KeylessMeasure B W ε n (cover n) k from hk))
  have hbd : BddAbove S := ⟨N,fun {_} hk => hu _ hk⟩
  have hM : IsGreatest S M := ⟨Nat.sSup_mem ⟨m,hm'⟩ hbd,fun _ hk => le_csSup hbd hk⟩
  have hpos : 0 < M := hm.trans_le (hM.2 hm')
  have h₁ := log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr (hM.2 hm'))
  have h₂ := log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr (hu _ hM.1))
  change binaryRate D V ε (a*√n) ≤ log m + P at hlog
  have h₃ : |log N - binaryRate D V ε (a*√n)| ≤ Q := hh.2.1
  have h₄ : |log N - thirdOrderRate D V ε a n| ≤ Q := hh.2.2
  refine ⟨hM,abs_le.mpr ?_,abs_le.mpr ?_⟩
  all_goals constructor <;>
    linarith only [hP,hQ,h₁,h₂,hlog,(abs_le.mp h₃).1,(abs_le.mp h₃).2,
      (abs_le.mp h₄).1,(abs_le.mp h₄).2]

theorem keylessTV_thirdOrder
    (B : DMC Bool Y) (W : DMC Bool Z) (hb : ∀ y, 0 < B.trans false y)
    (hw : ∀ z, 0 < W.trans false z) (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hδ : 0 < δ) (hδ' : δ < 1) (hg : KeylessGap B W ε) :
    let s := 2 * gaussQinv ((1-δ)/2)
    let a := s / √(chiSqDivergence (dmcRow W true) (dmcRow W false))
    let D := klNats (dmcRow B true) (dmcRow B false)
    let V := binaryVariance B
    ∃ L > 0, ∀ᶠ n : ℕ in atTop,
      let S := {M | KeylessMeasure B W ε n
        (fun R => finiteTV R.pmf (iidDist (dmcRow W false) n).pmf ≤ δ) M}
      let M := sSup S
      IsGreatest S M ∧ |log M - binaryRate D V ε (a*√n)| ≤ L ∧
        |log M - thirdOrderRate D V ε a n| ≤ L := by
  intro s a D V
  obtain ⟨hs,ht⟩ := multiShell_tv_threshold hδ hδ'
  refine keyless_maximum B W hb hw hne hD hε hε' hg hs
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    (fun n R => finiteTV R.pmf (iidDist (dmcRow W false) n).pmf ≤ δ) ?_ ?_
  · intro n R hR
    exact hR.2.1.trans_eq ht
  exact keyedTV_thirdOrder petrov_berryEsseen_finite petrov_berryEsseen_finite
    B W hb hw hne hD hε hε' hδ hδ'

theorem keylessMD_thirdOrder (randomized : Bool)
    (B : DMC Bool Y) (W : DMC Bool Z) (hb : ∀ y, 0 < B.trans false y)
    (hw : ∀ z, 0 < W.trans false z) (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    {ε α δ : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hα : 0 < α) (hδ : 0 < δ) (hδ' : δ < 1 - α) (hg : KeylessGap B W ε) :
    let s := gaussQinv α - gaussQinv (α+δ)
    let a := s / √(chiSqDivergence (dmcRow W true) (dmcRow W false))
    let D := klNats (dmcRow B true) (dmcRow B false)
    let V := binaryVariance B
    ∃ L > 0, ∀ᶠ n : ℕ in atTop,
      let S := {M | KeylessMeasure B W ε n
        (fun R => 1 - α - δ ≤ testingBeta randomized α (iidDist (dmcRow W false) n) R) M}
      let M := sSup S
      IsGreatest S M ∧ |log M - binaryRate D V ε (a*√n)| ≤ L ∧
        |log M - thirdOrderRate D V ε a n| ≤ L := by
  intro s a D V
  obtain ⟨hs,ht⟩ := multiShell_md_threshold hα hδ hδ'
  refine keyless_maximum B W hb hw hne hD hε hε' hg hs hα (by linarith)
    (fun n R => 1-α-δ ≤ testingBeta randomized α (iidDist (dmcRow W false) n) R) ?_ ?_
  · intro n R hR
    refine ht.symm.le.trans ?_
    cases randomized
    · exact hR.2.2.2
    · exact hR.2.2.1
  exact keyedMD_thirdOrder randomized petrov_berryEsseen_finite petrov_berryEsseen_finite
    B W hb hw hne hD hε hε' hα hδ hδ'

theorem keylessKL_thirdOrder
    (B : DMC Bool Y) (W : DMC Bool Z) (hb : ∀ y, 0 < B.trans false y)
    (hw : ∀ z, 0 < W.trans false z) (hne : dmcRow W true ≠ dmcRow W false)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    {ε δ : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hδ : 0 < δ) (hg : KeylessGap B W ε) :
    let a := √(2*δ) / √(chiSqDivergence (dmcRow W true) (dmcRow W false))
    let D := klNats (dmcRow B true) (dmcRow B false)
    let V := binaryVariance B
    ∃ L > 0, ∀ᶠ n : ℕ in atTop,
      let S := {M | KeylessMeasure B W ε n (fun R => klNats R (iidDist (dmcRow W false) n) ≤ δ) M}
      let M := sSup S
      IsGreatest S M ∧ |log M - binaryRate D V ε (a*√n)| ≤ L ∧
        |log M - thirdOrderRate D V ε a n| ≤ L := by
  intro a D V
  have hs : 0 < √(2*δ) := by positivity
  refine keyless_maximum B W hb hw hne hD hε hε' hg hs
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    (fun n R => klNats R (iidDist (dmcRow W false) n) ≤ δ) ?_ ?_
  · intro n R hR
    exact hR.1.trans_eq (by rw [Real.sq_sqrt (by positivity)]; ring)
  exact keyedKL_thirdOrder petrov_berryEsseen_finite B W hb hw hne hD hε hε' hδ


end
open Lean in
run_cmd do
  for decl in [``keyless_maximum,
      ``keylessTV_thirdOrder,
      ``keylessMD_thirdOrder,
      ``keylessKL_thirdOrder] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
