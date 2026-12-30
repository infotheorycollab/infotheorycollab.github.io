import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.RevealedCapacity
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.ExtractSlots
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.AlternatingMean
import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.RunConcentration

open Set
open scoped BigOperators

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

noncomputable def revealedRunCode {X Y : Type*} {T N : ℕ} (s : Fin N → Bool)
    (p : AlternatingProtocol X Y T) : RevealedSimulation X Y T N where
  schedule := s
  tapes := 1
  law := ProbDist.uniform
  fixed _ e := if h : T+1 ≤ runCount (deliveredSpeakers s e) then
    (Classical.choice (plan_of_run_count s e h)).strategy p
    else {
      schedule := s
      alice := fun _ _ _ => false
      bob := fun _ _ _ => false
      decodeAlice := fun _ _ _ => false
      decodeBob := fun _ _ _ => false }
  schedule_fixed := by
    intro a e
    split <;> rfl

theorem revealedRunCode_error {X Y : Type*} {T N : ℕ} (s : Fin N → Bool)
    (p : AlternatingProtocol X Y T) (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (x : X) (y : Y) :
    (revealedRunCode s p).error ε hε hε' p x y ≤ maskExpect ε hε hε'
      (fun e => if (runCount (deliveredSpeakers s e) : ℝ) ≤ T then 1 else 0) := by
  classical
  unfold RevealedSimulation.error
  apply (Finset.sum_le_sum (fun a _ => ?_)).trans_eq
  · rw [← Finset.sum_mul, (revealedRunCode s p).law.sum_one, one_mul]
  · apply mul_le_mul_of_nonneg_left _ ((revealedRunCode s p).law.nonneg a)
    apply maskExpect_mono
    intro e
    by_cases h : T+1 ≤ runCount (deliveredSpeakers s e)
    · have h' : ¬ (runCount (deliveredSpeakers s e) : ℝ) ≤ T := by exact_mod_cast (by omega :
          ¬ runCount (deliveredSpeakers s e) ≤ T)
      simp [revealedRunCode, h, h', SlotPlan.outputs]
    · have h' : (runCount (deliveredSpeakers s e) : ℝ) ≤ T := by exact_mod_cast (by omega :
          runCount (deliveredSpeakers s e) ≤ T)
      rw [ite_eq_left h']
      split <;> norm_num

theorem revealedAchievable_of_lt (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε < 1) {R : ℝ}
    (hR : 0 < R) (hlt : R < (1-ε)/(1+ε)) :
    RevealedAchievable ε hε hε'.le R := by
  let rate := (1-ε)/(1+ε)
  let g := rate-R
  have hg : 0 < g := sub_pos.mpr hlt
  have hr : rate ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
  refine ⟨⟨hR,hlt.le.trans hr⟩, ?_⟩
  intro δ hδ
  let L : ℝ := max (2*R/g) (16/(δ*g^2))
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt ((L+1)*R)
  refine ⟨T₀, fun T hT => ?_⟩
  let N := ⌊(T : ℝ)/R⌋₊
  have hnonneg : 0 ≤ (T : ℝ)/R := by positivity
  have hN : (N : ℝ) ≤ T/R := Nat.floor_le hnonneg
  have hTL : (L+1)*R < T := hT₀.trans_le (by exact_mod_cast hT)
  have hTNR : (T : ℝ) < ((N : ℝ)+1)*R :=
    (div_lt_iff₀ hR).mp (Nat.lt_floor_add_one _)
  have hLN : L < N := by
    by_contra! hn
    have hh : ((N : ℝ)+1)*R ≤ (L+1)*R :=
      mul_le_mul_of_nonneg_right (add_le_add hn le_rfl) hR.le
    exact (not_lt_of_ge hh) (hTL.trans hTNR)
  have hNR : 2*R < (N : ℝ)*g :=
    (div_lt_iff₀ hg).mp ((le_max_left _ _).trans_lt hLN)
  have hNδ : 16 < (N : ℝ)*(δ*g^2) :=
    (div_lt_iff₀ (mul_pos hδ (sq_pos_of_pos hg))).mp ((le_max_right _ _).trans_lt hLN)
  have hNp : 0 < (N : ℝ) :=
    lt_of_not_ge fun hn => (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn hg.le))
      ((by positivity : 0 ≤ 2*R).trans_lt hNR)
  let s := alternatingSchedule N
  let p := treeProtocol T
  let m := meanRuns (hε := hε) (hε' := hε'.le) s
  have hm : (N : ℝ)*rate ≤ m := alternating_mean_lower hε hε'.le N
  have hgap : (N : ℝ)*g/2 < m-T := by dsimp [g] at hNR ⊢; nlinarith only [hm,hTNR,hNR]
  have hgpos : 0 < (N : ℝ)*g/2 := by positivity
  have hsquare := pow_le_pow_left₀ hgpos.le hgap.le 2
  have hb : 4*(N : ℝ) ≤ δ*(m-T)^2 := by
    have h1 := mul_lt_mul_of_pos_left hNδ hNp
    have h2 := mul_le_mul_of_nonneg_left hsquare hδ.le
    nlinarith only [h1,h2]
  refine ⟨N,hN,revealedRunCode s p,fun x y => ?_⟩
  apply (revealedRunCode_error s p ε hε hε'.le x y).trans
  apply (maskLowerTail_le_variance (f := fun e => ↑(runCount (deliveredSpeakers s e)))
    (show (T : ℝ) < m by linarith only [hgap,hgpos])).trans
  apply (div_le_iff₀ (sq_pos_of_pos (hgpos.trans hgap))).2
  exact (runCount_variance ε hε hε'.le s).trans hb

theorem revealed_capacity_lower (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε < 1) :
    (1-ε)/(1+ε) ≤ revealedCapacity ε hε hε'.le := by
  have hb : BddAbove (insert 0 {R | RevealedAchievable ε hε hε'.le R}) :=
    ⟨1, by rintro r (rfl | hr); exact zero_le_one; exact hr.1.2⟩
  by_contra! hn
  have hz : 0 ≤ revealedCapacity ε hε hε'.le := le_csSup hb (mem_insert _ _)
  obtain ⟨R, hR₁, hR₂⟩ := exists_between hn
  have ha := revealedAchievable_of_lt ε hε hε' (hz.trans_lt hR₁) hR₂
  exact (not_lt_of_ge (le_csSup hb (mem_insert_of_mem _ ha))) hR₁

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
