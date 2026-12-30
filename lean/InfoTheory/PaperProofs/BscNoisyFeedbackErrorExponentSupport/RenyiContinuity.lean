import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RenyiConstant
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ExponentComparison
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.OptimizedConverse
import Mathlib.Analysis.Asymptotics.Lemmas

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real Filter Topology Asymptotics
noncomputable section

theorem phi_pos {p q : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2)
    (α : ℝ) : 0 < renyiPhi p q α := by
  have h₀ := hp.1
  have h₁ : 0 < 1-p := by linarith [hp.2]
  have h₂ : 0 < 1+(1-2*p)*(1-2*q) := by linarith [(simulated_bias hp hq).1]
  have h₃ := sub_pos.mpr (simulated_bias hp hq).2
  have h₄ : 0 < 1+(1-2*q) := by linarith [hq.2]
  have h₅ : 0 < 1-(1-2*q) := by linarith [hq.1]
  unfold renyiPhi
  dsimp
  positivity

theorem renyi_linearized {p q : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 1/4 ≤ q ∧ q < 1/2)
    (upper : Bool) (M : ℕ → ℕ) (hM : ∀ᶠ n in atTop, 2 ≤ M n) :
    let E := asymptoticExponent upper p (1/2) M
    let r := 1-2*q
    asymptoticExponent upper p q M ≤ E + renyiConstant p E * r + 4*r^2 := by
  intro E r
  have hq' : 0 < q ∧ q < 1/2 := ⟨by linarith [hq.1],hq.2⟩
  have hr : 0 < r ∧ r ≤ 1/2 := by unfold r; constructor <;> linarith [hq.1,hq.2]
  have hl : (asymptoticExponent upper p q M - E - 4*r^2)/r ≤ renyiConstant p E := by
    unfold renyiConstant
    refine le_csInf ⟨_,(1:ℝ),Set.mem_Ioi.mpr zero_lt_one,rfl⟩ ?_
    rintro _ ⟨c,hc,rfl⟩
    change 0 < c at hc
    let α := 1+c/r
    have hα : 1 < α := lt_add_of_pos_right _ (div_pos hc hr.1)
    have h := renyi_asymptotic upper hp hq' hα M hM
    have ht := log_le_log (phi_pos hp hq' α) (renyi_phi_upper hp hr hc)
    rw [log_mul (renyi_limit_pos ⟨hp.1,by linarith [hp.2]⟩ _).ne' (exp_pos _).ne',
      log_exp] at ht
    have h' : log (renyiPhi p q α) ≤ log (renyiLimit p c) + 4*c*r := ht
    rw [div_le_iff₀ hr.1]
    have hb := h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right h'
      (sub_nonneg.mpr hα.le)))
    apply sub_le_iff_le_add.mpr
    apply sub_le_iff_le_add.mpr
    refine hb.trans_eq ?_
    change α/(α-1)*E + (log (renyiLimit p c)+4*c*r)/(α-1) =
      renyiObjective p E c * r + 4*r^2 + E
    rw [show α-1 = c/r by unfold α; ring]
    unfold α renyiObjective
    have := hr.1
    field_simp
    ring
  linarith only [(div_le_iff₀ hr.1).mp hl]

theorem positive_rate_growth {R : ℝ} (hR : 0 < R) :
    ∀ᶠ n in atTop, 2 ≤ rateMessages R n := by
  have ht : Tendsto (rateMessages R) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (Real.tendsto_exp_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hR))
  exact ht.eventually (eventually_ge_atTop 2)

theorem rate_constant_bound {p R : ℝ} (hp : 0 < p ∧ p < 1/2) (upper : Bool) (hR : 0 < R) :
    let E := asymptoticExponent upper p (1/2) (rateMessages R)
    0 ≤ E ∧ renyiConstant p E ≤ 2*sqrt (2*E) := by
  let X := fun n => blockExponent p (1/2) n (rateMessages R n)
  have H : ∀ᶠ n in atTop, 0 ≤ X n ∧ X n ≤ log 2 - log (p*(1/4)) := by
    filter_upwards [positive_rate_growth hR,eventually_gt_atTop 0] with n hm hn
    obtain ⟨h₁,h₂,h₃,_⟩ := block_bounds hp (q:=1/4) (by norm_num) hn hm
    exact ⟨h₁,h₂.trans h₃⟩
  have hX₀ : IsBoundedUnder (· ≥ ·) atTop X :=
    isBoundedUnder_of_eventually_ge (a := 0) (H.mono fun _ h => h.1)
  have hX : IsBoundedUnder (· ≤ ·) atTop X :=
    isBoundedUnder_of_eventually_le (a := log 2 - log (p*(1/4))) (H.mono fun _ h => h.2)
  have hL : 0 ≤ liminf X atTop := le_liminf_of_le hX.isCoboundedUnder_ge (H.mono fun _ h => h.1)
  have hE : 0 ≤ asymptoticExponent upper p (1/2) (rateMessages R) := by
    cases upper
    · exact hL
    · exact hL.trans (liminf_le_limsup hX hX₀)
  exact ⟨hE,constant_bound ⟨hp.1,by linarith [hp.2]⟩ hE⟩

theorem rate_linearized {p q R : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 1/4 ≤ q ∧ q < 1/2)
    (upper : Bool) (hR : 0 < R) :
    let E := asymptoticExponent upper p (1/2) (rateMessages R)
    let r := 1-2*q
    asymptoticExponent upper p q (rateMessages R) ≤ E + renyiConstant p E * r + 4*r^2 :=
  renyi_linearized hp hq upper _ (positive_rate_growth hR)

/-- Any positive-rate interval, including the full interval below capacity. -/
theorem uniform_rate_continuity {p C : ℝ} (hp : 0 < p ∧ p < 1/2)
    (upper : Bool) (hC : 0 < C) :
    (fun q => sSup ((fun R =>
      |asymptoticExponent upper p q (rateMessages R) -
        asymptoticExponent upper p (1/2) (rateMessages R)|) '' Set.Ioo 0 C))
      =O[𝓝[<] (1/2:ℝ)] (fun q => 1-2*q) := by
  refine IsBigO.of_bound 2 ?_
  have hi : Set.Ioi ((1:ℝ)/4) ∈ 𝓝[<] ((1:ℝ)/2) := nhdsWithin_le_nhds
    (Ioi_mem_nhds (show (1:ℝ)/4 < 1/2 by norm_num))
  filter_upwards [self_mem_nhdsWithin,hi] with q hq hq'
  let S := (fun R => |asymptoticExponent upper p q (rateMessages R) -
        asymptoticExponent upper p (1/2) (rateMessages R)|) '' Set.Ioo 0 C
  have hh : ∀ x ∈ S, x ≤ 2*(1-2*q) := by
    rintro _ ⟨R,hR,rfl⟩
    exact uniform_exponent_bound upper hp ⟨le_of_lt hq',hq⟩ _ (positive_rate_growth hR.1)
  have hs : S.Nonempty := (Set.nonempty_Ioo.mpr hC).image _
  have h₀ : 0 ≤ sSup S := by
    obtain ⟨x,hx⟩ := hs
    refine le_trans ?_ (le_csSup ⟨_,hh⟩ hx)
    obtain ⟨R,_,rfl⟩ := hx
    exact abs_nonneg _
  change ‖sSup S‖ ≤ 2*‖1-2*q‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h₀]
  exact (csSup_le hs hh).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

end
open Lean Elab Command in
run_cmd do
  for result in #[``rate_constant_bound,``rate_linearized,``uniform_rate_continuity] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
