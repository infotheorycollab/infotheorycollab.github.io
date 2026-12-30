import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ClosedRate
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RivalCount
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ThresholdTransfer

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

variable {M K n m l : ℕ} {τ : ℝ}

def rivalMargin (B τ : ℝ) := rivalComplexity τ + (rivalComplexity τ+1/2)*rivalPenalty B τ

theorem rival_penalty_pos {B τ : ℝ} (hb : 0 < B) (ht : 0 < τ) : 0 < rivalPenalty B τ := by
  unfold rivalPenalty rivalSlack normBudget
  positivity

theorem rival_finite {p q R : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q < 1/2)
    (ht : RivalGrid K τ) (hR : 0 < R ∧ R ≤ 1)
    (hn : n = m+l) (hm : 0 < m)
    (hs : m*ksGain ((1-2*p)*(1-2*q))*angularFactor ≤ l*bscB p)
    (hk : (K:ℝ)+2 ≤ exp (n*R)) :
    maximalCode p q n (rateMessages R n)
      (exp (-(m:ℝ)*rivalCore (bscB p) (ksGain ((1-2*p)*(1-2*q))) τ +
        n*sqrt R*rivalMargin (bscB p) τ)) := by
  let L := rivalComplexity τ*(n*R)
  let ε := L / sqrt R + n*sqrt R/2
  let M := rateMessages R n
  let u := (1-2*p)*(1-2*q)
  let A := ksGain u
  have hB := (random_parameters hp).2.2.1.trans (random_parameters hp).2.2.2
  have h₀ := hR.1
  have ha := sqrt_pos.mpr h₀
  have hd : 0 ≤ rivalComplexity τ := by linarith [rival_complexity_lower τ]
  have hL : 0 ≤ L := by unfold L; positivity
  have hM : 2 ≤ M ∧ (M:ℝ) ≤ 2*exp (n*R) := rate_count h₀ (by omega)
  obtain ⟨h₁,h₂,h₃⟩ := rival_count K τ (X:=n*R) (by positivity) hk
    (show 1 ≤ M by omega) hM.2
  obtain ⟨x,hx⟩ := flat_prefix M m ha hL h₁
  have he : L / sqrt R + m*sqrt R/2 ≤ ε := by
    unfold ε
    gcongr
    omega
  have hx' : FlatPrefix x ε :=
    ⟨hx.nonneg.trans he,fun i j h => (hx.pair i j h).trans he,
      fun i j k r a b c => (hx.four i j k r a b c).trans he⟩
  obtain ⟨c,hc⟩ := rival_rounding ht l ha h₂
  have he' : L / sqrt R + l*sqrt R/2 ≤ ε := by
    unfold ε
    gcongr
    omega
  have h : maximalCode p q n M (M*rivalErrorBound M K m (bscB p) A τ ε) := by
    rw [hn]
    exact rival_code hp hq ht hx' hm (by omega) c (fun i j hij s t =>
      (sub_le_sub le_rfl he').trans (hc i j hij s t)) hs
  obtain ⟨E,D,hD⟩ := h
  refine ⟨E,D,fun i => (hD i).trans ?_⟩
  rw [rivalErrorBound,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h₃ (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  have hr : R ≤ sqrt R := by nlinarith [sq_sqrt h₀.le,hR.2]
  have hε : ε = (rivalComplexity τ+1/2)*(n*sqrt R) := by
    unfold ε L
    rw [show rivalComplexity τ*(n*R)/sqrt R = rivalComplexity τ*n*sqrt R by
      rw [div_eq_iff ha.ne']
      nlinarith only [congrArg (fun x : ℝ => rivalComplexity τ*n*x) (sq_sqrt h₀.le)]]
    ring
  rw [hε,rivalMargin]
  change L + (-(m:ℝ)*rivalCore (bscB p) A τ + _) ≤ _
  unfold L A u
  linarith only [mul_le_mul_of_nonneg_left hr (mul_nonneg hd (Nat.cast_nonneg (α:=ℝ) n))]

end
open Lean Elab Command in
run_cmd do
  for result in #[``rival_finite,``rival_penalty_pos] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

variable {K : ℕ} {τ : ℝ}

def rivalRatio (B A : ℝ) := 1+angularFactor*A/B
def rivalRate (B A τ : ℝ) := B/2+(1-2*τ)*A/rivalRatio B A
def rivalCeiling (B : ℝ) := B/2+angularFactor/8+1/4

theorem rival_gain_unit {u : ℝ} (hu : 0 < u ∧ u < 1) :
    0 < ksGain u ∧ ksGain u ≤ 1/4 := by
  obtain ⟨ha,hb,_⟩ := ks_gain_bounds hu
  exact ⟨lt_of_lt_of_le (by have := hu.1; positivity) ha,by nlinarith [hu.1,hu.2]⟩

theorem rival_ratio_ge_one {B A : ℝ} (hb : 0 < B) (ha : 0 ≤ A) : 1 ≤ rivalRatio B A := by
  have := angular_pos
  exact le_add_of_nonneg_right (by positivity)

theorem rival_core_bounds {B A : ℝ} (hb : 0 < B) (ha : 0 < A ∧ A ≤ 1/4)
    (ht : RivalGrid K τ) :
    0 < rivalCore B A τ ∧ rivalCore B A τ ≤ rivalCeiling B ∧
      rivalCore B A τ = rivalRate B A τ*rivalRatio B A := by
  have h₀ := ha.1
  have h₁ := angular_pos
  have h₂ : 0 < 1-2*τ := by linarith [ht.small]
  have hd : 0 < rivalRatio B A := lt_of_lt_of_le zero_lt_one (rival_ratio_ge_one hb ha.1.le)
  unfold rivalCore rivalCeiling rivalRate
  refine ⟨by positivity,?_,?_⟩
  · linarith only [ha.2,mul_nonneg ht.pos.le ha.1.le,mul_le_mul_of_nonneg_right ha.2 h₁.le]
  · rw [add_mul,div_mul_cancel₀ _ hd.ne',rivalRatio]
    field_simp

theorem rival_split {B A : ℝ} (hb : 0 < B) (ha : 0 < A ∧ A ≤ 1/4)
    (ht : RivalGrid K τ) {n : ℕ} (hn : rivalRatio B A ≤ n) :
    ∃ m l : ℕ, n=m+l ∧ 0 < m ∧ m*A*angularFactor ≤ l*B ∧
      n*rivalRate B A τ - rivalCeiling B ≤ m*rivalCore B A τ := by
  let d := rivalRatio B A
  have hd : 1 ≤ d := rival_ratio_ge_one hb ha.1.le
  have hd' : 0 < d := by linarith
  let m := ⌊(n:ℝ)/d⌋₊
  have hl : (m:ℝ)*d ≤ n := (le_div_iff₀ hd').mp (Nat.floor_le (by positivity))
  have hu : (n:ℝ) < (m+1:ℝ)*d := (div_lt_iff₀ hd').mp (Nat.lt_floor_add_one _)
  have hm : m ≤ n := by
    exact_mod_cast (show (m:ℝ) ≤ n by linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) m)])
  have hm' : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one,le_div_iff₀ hd',one_mul]; exact hn)
  refine ⟨m,n-m,by omega,hm',?_,?_⟩
  · rw [Nat.cast_sub hm]
    have h := mul_le_mul_of_nonneg_right hl hb.le
    have he : (m:ℝ)*d*B = m*B + m*A*angularFactor := by
      unfold d rivalRatio
      field_simp
    rw [he] at h
    linarith
  · obtain ⟨hc,hc',he⟩ := rival_core_bounds hb ha ht
    have hr : 0 < rivalRate B A τ := pos_of_mul_pos_left (he ▸ hc) hd'.le
    have hh := mul_le_mul_of_nonneg_right hu.le hr.le
    have e : ((m:ℝ)+1)*d*rivalRate B A τ = ((m:ℝ)+1)*rivalCore B A τ := by
      rw [he]; unfold d; ring
    rw [e] at hh
    linarith

end
open Lean Elab Command in
run_cmd do
  for result in #[``rival_core_bounds,``rival_split,``rival_gain_unit,``rival_ratio_ge_one] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open Filter Topology InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
variable {K : ℕ} {τ : ℝ}

def rivalLoss (B τ : ℝ) := rivalMargin B τ + rivalCeiling B

theorem rival_loss_pos {B : ℝ} (hb : 0 < B) (ht : RivalGrid K τ) :
    0 < rivalMargin B τ ∧ 0 < rivalCeiling B := by
  have hd : 0 < rivalComplexity τ := by linarith [rival_complexity_lower τ]
  have he := rival_penalty_pos hb ht.pos
  have ha := angular_pos
  unfold rivalMargin rivalCeiling
  exact ⟨by positivity,by positivity⟩

theorem rival_eventually {p q R : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q < 1/2)
    (ht : RivalGrid K τ) (hR : 0 < R) :
    let B := bscB p
    let A := ksGain ((1-2*p)*(1-2*q))
    ∀ᶠ n : ℕ in atTop, maximalCode p q n (rateMessages R n)
      (exp (rivalCeiling B)*exp (-(n:ℝ)*(rivalRate B A τ-rivalLoss B τ*sqrt R))) := by
  intro B A
  have hB := (random_parameters hp).2.2.1.trans (random_parameters hp).2.2.2
  have ha : 0 < A ∧ A ≤ 1/4 := rival_gain_unit (rival_signal hp hq)
  obtain ⟨h₁,h₂⟩ := rival_loss_pos hB ht
  have h₃ : 0 < rivalLoss B τ := add_pos h₁ h₂
  have hu := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const hR
  filter_upwards [eventually_gt_atTop 0,(tendsto_exp_atTop.comp hu).eventually
    (eventually_ge_atTop ((K:ℝ)+2)),(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (rivalRatio B A))] with n hn hk hd
  rw [← exp_add]
  by_cases hr : R ≤ 1
  · obtain ⟨m,l,he,hm,hs,hgain⟩ := rival_split hB ha ht hd
    obtain ⟨E,D,hD⟩ := rival_finite hp hq ht ⟨hR,hr⟩ he hm hs hk
    refine ⟨E,D,fun i => (hD i).trans (exp_le_exp.mpr ?_)⟩
    change -(m:ℝ)*rivalCore B A τ+n*sqrt R*rivalMargin B τ ≤ _
    rw [rivalLoss]
    linarith only [hgain,mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sqrt_nonneg R)) h₂.le]
  · have hM := (rate_count hR hn).1
    refine maximal_unit p q n _ (by omega) (one_le_exp ?_)
    obtain ⟨hc,hc',he⟩ := rival_core_bounds hB ha ht
    have hf : 0 < rivalRate B A τ :=
      pos_of_mul_pos_left (he ▸ hc) (zero_le_one.trans (rival_ratio_ge_one hB ha.1.le))
    have hg : rivalRate B A τ ≤ rivalCeiling B := (le_mul_of_one_le_right hf.le
      (rival_ratio_ge_one hB ha.1.le)).trans (he.ge.trans hc')
    have hs : 1 ≤ sqrt R := by nlinarith [sq_sqrt hR.le,sqrt_nonneg R]
    have hh : rivalRate B A τ ≤ rivalLoss B τ * sqrt R :=
      hg.trans ((le_add_of_nonneg_left h₁.le).trans (le_mul_of_one_le_right h₃.le hs))
    exact add_nonneg h₂.le (mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr (by positivity)) (sub_nonpos.mpr hh))

theorem rival_achieve {p q R : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 ≤ q ∧ q < 1/2)
    (ht : RivalGrid K τ) (hR : 0 < R) :
    rivalRate (bscB p) (ksGain ((1-2*p)*(1-2*q))) τ-rivalLoss (bscB p) τ*sqrt R ≤
      lowerRate p q R := by
  refine achieve_limit hp hq hR (exp_pos (rivalCeiling (bscB p))) ?_
  filter_upwards [rival_eventually hp hq ht hR,eventually_gt_atTop 0] with n hv hn
  exact maximal_to_average (lt_of_lt_of_le (by decide : 0 < 2) (rate_count hR hn).1) hv

end
open Lean Elab Command in
run_cmd do
  for result in #[``maximal_unit,``rival_eventually,``rival_achieve,``rival_loss_pos] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
