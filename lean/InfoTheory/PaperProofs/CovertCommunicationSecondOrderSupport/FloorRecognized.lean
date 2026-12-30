import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FloorJoint

/-! Unit-interval change of measure for the deterministic warden test. Equality is counted as recognition, and zero-mass active outputs never trigger recognition. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

def floorRecognized (W : DMC Bool Z) (s : Finset (Fin n)) (m : ℝ) :=
  univ.filter fun z : Fin n → Z => 0 < wordMass W s z ∧ m ≤ wordScore W s z

def floorHidden (W : DMC Bool Z) (s : Finset (Fin n)) (m : ℝ) :=
  univ.filter fun z : Fin n → Z => wordScore W s z < m

theorem floor_recognized (W : DMC Bool Z) (hw : ∀ z, 0 < W.trans false z)
    (hv : 0 < binaryVariance W) :
    ∃ C > 0, ∀ {n : ℕ} (s : Finset (Fin n)), 0 < s.card → ∀ m : ℝ,
      eventMass (iidDist (dmcRow W false) n) (floorRecognized W s m) ≤ C/√s.card*exp (-m) := by
  obtain ⟨H,hH,h⟩ := activeScore_unitInterval petrov_berryEsseen_finite W hv
  have hd : 0 < 1-exp (-1) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  refine ⟨H/(1-exp (-1)),by positivity,?_⟩
  intro n s hs m
  let N := iidDist (dmcRow W false) n
  let R := fun i => dmcRow W (shellInput s i)
  let F := fun x : Fin s.card → Z => if m ≤ activeScoreSum W x then exp (-activeScoreSum W x) else 0
  have ht := activeTiltTail_le W s.card m (show 0 ≤ H/√s.card by positivity) (h _ hs)
  rw [div_right_comm] at ht
  refine le_trans ?_ ht
  have he := one_active_projection W s rfl F
  have hf : activeTiltTail W s.card m = ∑ x, (iidDist (dmcRow W true) s.card).pmf x * F x := by
    simp only [activeTiltTail,F,mul_ite,mul_zero]
  rw [hf,← he,eventMass,floorRecognized,sum_filter]
  refine sum_le_sum fun z _ => ?_
  split
  · rename_i hz
    have hp := hz.1
    have hn : 0 < N.pmf z := prod_pos (s := univ) fun i _ => hw (z i)
    have hl : log (wordMass W s z/N.pmf z) = wordScore W s z := by
      refine (trueWord_log (dmcRow W false) R hw z hp.ne').trans ?_
      rw [wordScore,← sum_add_sum_compl s]
      have he : (∑ i ∈ sᶜ, trueRowLog (dmcRow W false) (R i) (z i)) = 0 := by
        refine sum_eq_zero fun i hi => ?_
        simp [R,shellInput,mem_compl.mp hi,trueRowLog,
          div_self (show (dmcRow W false).pmf (z i) ≠ 0 from (hw _).ne')]
      rw [he,add_zero]
      refine sum_congr rfl fun i hi => ?_
      simp [R,shellInput,hi]
      <;> rfl
    unfold F
    rw [restrict_score,ite_eq_left (show m ≤ ∑ i ∈ s, activeScore W (z i) from hz.2)]
    change N.pmf z ≤ wordMass W s z * exp (-wordScore W s z)
    rw [← hl,exp_neg,exp_log (div_pos hp hn),inv_div,mul_div_cancel₀ _ hp.ne']
  · exact mul_nonneg ((W.power n).nonneg _ _) (by unfold F; split <;> positivity)

theorem floor_hidden (W : DMC Bool Z) (hv : 0 < binaryVariance W) :
    ∃ C ≥ 0, ∀ {n : ℕ} (s : Finset (Fin n)), 0 < s.card → ∀ m : ℝ,
      eventMass (dmcRow (W.power n) (shellInput s)) (floorHidden W s m) ≤
        stdNormalCDF ((m-klNats (dmcRow W true) (dmcRow W false)*s.card) /
          (√s.card*√(binaryVariance W))) + C/√s.card := by
  obtain ⟨C,hC,h⟩ := activeScore_cdf petrov_berryEsseen_finite W hv
  refine ⟨C,hC,?_⟩
  intro n s hs m
  let F := fun x : Fin s.card → Z => if activeScoreSum W x < m then (1:ℝ) else 0
  have he := one_active_projection W s rfl F
  simp only [F,restrict_score,mul_ite,mul_one,mul_zero] at he
  rw [eventMass,floorHidden,sum_filter]
  exact he.trans_le (sub_le_iff_le_add'.mp (abs_le.mp (h _ hs m)).2)

end
open Lean in
run_cmd do
  for decl in [``floorRecognized,
      ``floorHidden,
      ``floor_recognized,
      ``floor_hidden] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
