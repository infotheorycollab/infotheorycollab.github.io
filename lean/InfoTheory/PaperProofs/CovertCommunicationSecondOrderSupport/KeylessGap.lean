import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.KeylessPrune
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MLReliability

/-! The binary rate gap at the printed midpoint threshold. -/
open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n w M : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]


def KeylessGap (B : DMC Bool Y) (W : DMC Bool Z) (ε : ℝ) : Prop :=
  let D := klNats (dmcRow B true) (dmcRow B false)
  let E := klNats (dmcRow W true) (dmcRow W false)
  E < D ∨ (D = E ∧ binaryVariance W = 0 ∧ 0 < √(binaryVariance B)*gaussQinv (1-ε))

theorem keylessGap_rate (B : DMC Bool Y) (W : DMC Bool Z) (ε L : ℝ)
    (hg : KeylessGap B W ε) :
    let D := klNats (dmcRow B true) (dmcRow B false)
    let E := klNats (dmcRow W true) (dmcRow W false)
    ∃ a > 0, ∀ᶠ w : ℕ in atTop, ∀ M : ℕ,
      |log M - binaryRate D (binaryVariance B) ε w| ≤ L →
      E*w + 4*a*√w ≤ log M ∧ (binaryVariance W = 0 ∨ E*w + 4*a*w ≤ log M) := by
  intro D E
  let V := binaryVariance B
  rcases hg with h | ⟨h,hv,hb⟩
  · let a := (D-E)/8
    have ha : 0 < a := div_pos (sub_pos.mpr h) (by norm_num)
    obtain ⟨N,hN⟩ := binaryRate_large (show 0 < (D-E)/2 by unfold a at ha; linarith) V ε L
    refine ⟨a,ha,?_⟩
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with w hw hw' M hm
    have he : E*w + 4*a*w ≤ log M := by
      have hl := hN w hw
      have h₁ := (abs_le.mp hm).1
      unfold a
      unfold V at hl
      unfold binaryRate at hl h₁
      linarith only [hl,h₁]
    have hw₁ : (1:ℝ) ≤ w := by exact_mod_cast hw'
    exact ⟨le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_self_iff.mpr (Or.inr hw₁)) (by positivity : 0 ≤ 4*a)) _) he,Or.inr he⟩
  · let b := √V*gaussQinv (1-ε)
    have hp : 0 < b := hb
    have he : D = E := h
    refine ⟨b/8,by positivity,?_⟩
    have ht : Tendsto (fun w : ℕ => √(w:ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (eventually_ge_atTop (2*L/b)),eventually_ge_atTop 1]
      with w hw hw' M hm
    refine ⟨?_,Or.inl hv⟩
    have hw₁ : (1:ℝ) ≤ w := by exact_mod_cast hw'
    have hw₂ : 2*L ≤ √w*b := (div_le_iff₀ hp).mp hw
    have hlog : 0 ≤ (if 0 < V then (1:ℝ)/2 else 0)*log w :=
      mul_nonneg (by split <;> norm_num) (log_nonneg hw₁)
    have h₁ := (abs_le.mp hm).1
    rw [binaryRate,he] at h₁
    unfold b at hw₂ ⊢
    unfold V at hw₂ hlog ⊢
    linarith only [h₁,hw₂,hlog]

theorem keylessGap_decay (B : DMC Bool Y) (W : DMC Bool Z)
    (hW : ∀ z, 0 < W.trans false z) (ε L : ℝ) (hg : KeylessGap B W ε) :
    let D := klNats (dmcRow B true) (dmcRow B false)
    let E := klNats (dmcRow W true) (dmcRow W false)
    ∃ c > 0, ∀ᶠ w : ℕ in atTop, ∀ (n : ℕ) (S : ShellWord n w) (M : ℕ), 0 < M →
      |log M - binaryRate D (binaryVariance B) ε w| ≤ L →
      let T := (log M + E*w)/2
      let r := exp (-(c*√w))
      1/√M ≤ r ∧ √(exp T / M) ≤ r ∧
      multiDeletedMass (dmcRow W false) (keylessRows W S) T ≤ r := by
  intro D E
  obtain ⟨a,ha,hr⟩ := keylessGap_rate B W ε L hg
  obtain ⟨d,hd,hd'⟩ := keylessDeleted_linear W hW ha
  let c := min a d
  have hc : 0 < c := lt_min ha hd
  have hE : 0 ≤ E := mul_nonneg (Real.log_nonneg (by norm_num))
    (InfoTheory.Bridge.klDivergence_nonneg _ _ fun z hz => ((hW z).ne' hz).elim)
  refine ⟨c,hc,?_⟩
  filter_upwards [hr,eventually_ge_atTop 1] with w hr' hw n S M hm hlog T r
  obtain ⟨hlo,hgap⟩ := hr' M hlog
  change E*w + 4*a*√w ≤ log M at hlo
  have hm' : 0 < (M:ℝ) := by exact_mod_cast hm
  have he : 0 ≤ E*w := mul_nonneg hE (Nat.cast_nonneg _)
  have hca := mul_le_mul_of_nonneg_right (show c ≤ a from min_le_left _ _) (Real.sqrt_nonneg (w:ℝ))
  have ht : 0 ≤ T := by unfold T; linarith only [he,hlo,mul_nonneg ha.le (sqrt_nonneg (w:ℝ))]
  have hv : √(exp T / M) ≤ r := by
    rw [show exp T / M = exp (T-log M) by rw [Real.exp_sub,Real.exp_log hm'],
      ← Real.exp_half]
    refine Real.exp_le_exp.mpr ?_
    unfold T
    linarith only [hca,hlo]
  refine ⟨le_trans ?_ hv,hv,?_⟩
  · rw [Real.sqrt_div (exp_pos T).le]
    exact div_le_div_of_nonneg_right (Real.one_le_sqrt.mpr (Real.one_le_exp ht)) (sqrt_nonneg _)
  rcases hgap with hv₀ | hg'
  · have hT : (w:ℝ)*E ≤ T := by
      unfold T
      linarith only [hlo,mul_nonneg ha.le (sqrt_nonneg (w:ℝ))]
    rw [keylessDeleted_zero W S hW hv₀ hT]
    exact (exp_pos _).le
  change E*w + 4*a*w ≤ log M at hg'
  refine (hd' w n S T ?_).trans (Real.exp_le_exp.mpr ?_)
  · change (w:ℝ)*E + a*w ≤ T
    unfold T
    linarith only [hg',mul_nonneg ha.le (Nat.cast_nonneg w)]
  exact neg_le_neg (mul_le_mul (min_le_right a d)
    (Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hw))) (sqrt_nonneg _) hd.le)

end
open Lean in
run_cmd do
  for decl in [``KeylessGap,
      ``keylessGap_rate,
      ``keylessGap_decay] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

