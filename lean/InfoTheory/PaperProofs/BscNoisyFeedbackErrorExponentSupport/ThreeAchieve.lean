import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.FixedExpansion
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.ExponentComparison
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CycleCode

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Filter Topology Asymptotics Real
noncomputable section

theorem plotkin_three : plotkinFraction 3 = 2/3 := by norm_num [plotkinFraction]

theorem three_upper {p q : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2) :
    asymptoticExponent false p q (fun _ => 3) ≤ asymptoticExponent true p q (fun _ => 3) ∧
      asymptoticExponent true p q (fun _ => 3) ≤ couplingUpper p q (2/3) := by
  have h : ∀ᶠ n : ℕ in atTop, 0 ≤ blockExponent p q n 3 ∧
      blockExponent p q n 3 ≤ log 2 - log (p*q) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨h₁,h₂,h₃,_⟩ := block_bounds hp hq hn (m:=3) (by norm_num)
    exact ⟨h₁.trans h₂,h₃⟩
  rw [← plotkin_three]
  refine ⟨?_,fixed_message_converse hp hq 3 (by norm_num)⟩
  exact liminf_le_limsup
    (isBoundedUnder_of_eventually_le (a:=log 2 - log (p*q)) (h.mono fun _ ht => ht.2))
    (isBoundedUnder_of_eventually_ge (a:=0) (h.mono fun _ ht => ht.1))

theorem three_upper_expansion {p : ℝ} (hp : 0 < p ∧ p < 1/2) :
    (fun r : ℝ => couplingUpper p ((1-r)/2) (2/3) -
      (2/3*(-log (2*sqrt (p*(1-p))))+(1-2*p)^2*r^2/9)) =O[𝓝[>] 0] (fun r => r^4) := by
  have h := fixed_message_expansion hp 3 (by norm_num)
  have he (r : ℝ) : leadingTerm p r (2/3) =
      2/3*(-log (2*sqrt (p*(1-p))))+(1-2*p)^2*r^2/9 := by
    rw [leadingTerm,bern_half ⟨hp.1,by linarith [hp.2]⟩]
    ring
  simpa only [plotkin_three,he] using h

end
open Lean Elab Command in
run_cmd do
  for result in #[``three_upper,``three_upper_expansion,``plotkin_three] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

def threeRate (B A : ℝ) := 2*B/3 + (2*A/3)/(1+4*A/B)

theorem cycle_split {B A : ℝ} (hB : 0 < B) (hA : 0 ≤ A) (N : ℕ) :
    ∃ m n r : ℕ, N = (m+(m+m))+((n+(n+n))+r) ∧ m*A ≤ n*B/2 ∧
      3*cycleError B A m n ≤
        3*((N:ℝ)+1)^2 * exp (4*B + 4*A - N*threeRate B A) := by
  let k := N/3
  let d := 1 + 4*A/B
  have hd : 1 ≤ d := le_add_of_nonneg_right (by positivity)
  have hd₀ : 0 < d := by linarith
  let m := ⌊(k:ℝ)/d⌋₊
  have hm : (m:ℝ)*d ≤ k := (le_div_iff₀ hd₀).mp (Nat.floor_le (by positivity))
  have hk : m ≤ k := by
    exact_mod_cast (show (m:ℝ) ≤ k by nlinarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) m)])
  let n := k-m
  have hmn : (m:ℝ)+n = k := by exact_mod_cast (show m+n=k by unfold n; omega)
  have hmn' : (N:ℝ) ≤ 3*k+2 := by exact_mod_cast (show N ≤ 3*k+2 by unfold k; omega)
  have hA' : (m:ℝ)*A*4 ≤ n*B := by
    have h' := mul_le_mul_of_nonneg_right hm hB.le
    unfold d at h'
    have hh : m*(1+4*A/B)*B = (m:ℝ)*B+m*A*4 := by field_simp
    rw [hh,← hmn] at h'
    linarith
  have hL : (N:ℝ)/d ≤ 3*m+6 := by
    have hl : (k:ℝ) < (m+1:ℝ)*d := (div_lt_iff₀ hd₀).mp (Nat.lt_floor_add_one _)
    rw [div_le_iff₀ hd₀]
    linarith
  refine ⟨m,n,N%3,by unfold n; unfold k at *; omega,by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hA],?_⟩
  unfold cycleError
  rw [← mul_assoc]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2)
    (by norm_num)) (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
  · exact add_le_add_left (Nat.cast_le.mpr (show n ≤ N by unfold n k; omega)) _
  · have he : (N:ℝ)*threeRate B A = 2*N*B/3 + (N/d)*(2*A/3) := by
      unfold threeRate d
      ring
    rw [he,hmn]
    linarith only [mul_le_mul_of_nonneg_right hL hA,mul_le_mul_of_nonneg_right hmn' hB.le,hB]

theorem three_maximal {p q : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2)
    (N : ℕ) :
    let B := bscB p
    let A := ksGain ((1-2*p)*(1-2*q))
    maximalCode p q N 3 (3*((N:ℝ)+1)^2 * exp (4*B + 4*A - N*threeRate B A)) := by
  intro B A
  have hB := (random_parameters hp).2.2.1.trans (random_parameters hp).2.2.2
  have hA : 0 ≤ A := le_trans (by positivity) (ks_gain_bounds (cycle_signal hp hq)).1
  obtain ⟨m,n,r,he,hs,hd⟩ := cycle_split hB hA N
  have h : maximalCode p q N 3 (3*cycleError B A m n) := by
    rw [he]
    exact cycle_code hp hq r hs
  obtain ⟨E,D,hD⟩ := h
  exact ⟨E,D,fun i => (hD i).trans hd⟩

end
open Lean Elab Command in
run_cmd do
  for result in #[``cycle_split,``three_maximal] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open Filter Topology

theorem polynomial_loss {E D : ℝ} (h : D < E) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, 3*((n:ℝ)+1)^2 * exp (C-n*E) ≤ exp (-(n:ℝ)*D) := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_exp_iff.mpr (sub_pos.mpr h))
  have hp : 0 < 12*exp C := by positivity
  filter_upwards [eventually_ge_atTop 1,ht.eventually (ge_mem_nhds (inv_pos.mpr hp))] with n hn hh
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : (n:ℝ)^2 / exp (E-D)^n ≤ (12*exp C)⁻¹ := hh
  rw [← exp_nat_mul,div_le_iff₀ (exp_pos _),inv_mul_eq_div,le_div_iff₀ hp] at he
  calc
    _ ≤ 3*(2*(n:ℝ))^2 * exp (C-n*E) := by
      gcongr
      linarith
    _ = ((n:ℝ)^2 * (12*exp C)) * exp (-(n:ℝ)*E) := by
      rw [sub_eq_add_neg,exp_add]
      ring_nf
    _ ≤ exp (n*(E-D)) * exp (-(n:ℝ)*E) := mul_le_mul_of_nonneg_right he (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem three_maximal_eventually {p q D : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2)
    (hD : D < threeRate (bscB p) (ksGain ((1-2*p)*(1-2*q)))) :
    ∀ᶠ n : ℕ in atTop, maximalCode p q n 3 (exp (-(n:ℝ)*D)) := by
  filter_upwards [polynomial_loss hD (4*bscB p+4*ksGain ((1-2*p)*(1-2*q)))] with n hn
  obtain ⟨E,dec,hd⟩ := three_maximal hp hq n
  exact ⟨E,dec,fun i => (hd i).trans hn⟩

theorem three_sandwich {p q : ℝ} (hp : 0 < p ∧ p < 1/2) (hq : 0 < q ∧ q < 1/2) :
    threeRate (bscB p) (ksGain ((1-2*p)*(1-2*q))) ≤ asymptoticExponent false p q (fun _ => 3) ∧
    asymptoticExponent false p q (fun _ => 3) ≤ asymptoticExponent true p q (fun _ => 3) ∧
    asymptoticExponent true p q (fun _ => 3) ≤ couplingUpper p q (2/3) := by
  refine ⟨?_,three_upper hp hq⟩
  change _ ≤ liminf (fun n => blockExponent p q n 3) atTop
  have hb := isBoundedUnder_of_eventually_le (a:=log 2 - log (p*q))
    (u:=fun n => blockExponent p q n 3) (f:=atTop)
    ((eventually_gt_atTop 0).mono fun _ hn => (block_bounds hp hq hn (m:=3) (by decide)).2.2.1)
  by_contra! hh
  obtain ⟨D,hL,hD⟩ := exists_between hh
  apply hL.not_ge
  refine le_liminf_of_le hb.isCoboundedUnder_ge ?_
  filter_upwards [eventually_gt_atTop 0,three_maximal_eventually hp hq hD] with n hn hc
  have hp' := hp.1
  have hq' := hq.1
  have he := noisy_error_lower (n:=n) (m:=3) hp hq (by decide)
  have hl := log_le_log (lt_of_lt_of_le (by positivity) he) (maximal_to_average (by decide) hc)
  rw [log_exp] at hl
  unfold blockExponent
  rw [le_div_iff₀ (by positivity)]
  linarith

end
open Lean Elab Command in
run_cmd do
  for result in #[``three_maximal_eventually,``three_sandwich,``polynomial_loss] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open Filter Topology Asymptotics

theorem ks_fraction_error {u c : ℝ} (hu : 0 < u ∧ u < 1) (hc : 0 ≤ c) :
    |ksGain u / (1+c*ksGain u) - u^2/8| ≤ (1+c)*u^4 := by
  obtain ⟨hl,hh,hr⟩ := ks_gain_bounds hu
  have hA : 0 ≤ ksGain u := le_trans (by positivity) hl
  have hd : 1 ≤ 1+c*ksGain u := le_add_of_nonneg_right (by positivity)
  have hd₀ : 0 < 1+c*ksGain u := by linarith
  have hL : ksGain u / (1+c*ksGain u) ≤ ksGain u := div_le_self hA hd
  have he : ksGain u - ksGain u / (1+c*ksGain u) =
      c*(ksGain u)^2/(1+c*ksGain u) := by field_simp; ring
  have hU : ksGain u - ksGain u / (1+c*ksGain u) ≤ c*u^4 := by
    rw [he]
    refine (div_le_self (by positivity) hd).trans (mul_le_mul_of_nonneg_left ?_ hc)
    rw [show u^4 = (u^2)^2 by ring]
    exact pow_le_pow_left₀ hA (by linarith [sq_nonneg u]) 2
  rw [abs_le]
  constructor <;> linarith only [hL,hU,hl,hr,pow_nonneg hu.1.le 4,
    mul_nonneg hc (pow_nonneg hu.1.le 4)]

theorem ks_fraction_expansion {p c : ℝ} (hp : 0 < p ∧ p < 1/2) (hc : 0 ≤ c) :
    (fun r : ℝ => ksGain ((1-2*p)*r)/(1+c*ksGain ((1-2*p)*r)) -
      (1-2*p)^2*r^2/8) =O[𝓝[>] 0] (fun r : ℝ => r^4) := by
  refine IsBigO.of_bound ((1+c)*(1-2*p)^4) ?_
  have hi : Set.Iio (1:ℝ) ∈ 𝓝[>] (0:ℝ) := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin,hi] with r hr hr'
  have hu : 0 < (1-2*p)*r ∧ (1-2*p)*r < 1 := by
    have ha : 0 < 1-2*p := by linarith [hp.2]
    exact ⟨mul_pos ha hr,(mul_lt_of_lt_one_left (show 0 < r from hr)
      (show 1-2*p < 1 by linarith [hp.1])).trans hr'⟩
  have h := ks_fraction_error hu hc
  rw [mul_pow,mul_pow,← mul_assoc] at h
  simp only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (show 0 ≤ r from le_of_lt hr) 4)]
  exact h

theorem three_lower_expansion {p : ℝ} (hp : 0 < p ∧ p < 1/2) :
    (fun r : ℝ => threeRate (bscB p) (ksGain ((1-2*p)*r)) -
      (2*bscB p/3+(1-2*p)^2*r^2/12)) =O[𝓝[>] 0] (fun r : ℝ => r^4) := by
  have hB := (random_parameters hp).2.2.1.trans (random_parameters hp).2.2.2
  have h := (ks_fraction_expansion hp (show 0 ≤ 4/bscB p by positivity)).const_mul_left (2/3:ℝ)
  refine h.congr (fun r => ?_) (fun _ => rfl)
  dsimp only [threeRate]
  rw [show 4/bscB p * ksGain ((1-2*p)*r) = 4*ksGain ((1-2*p)*r)/bscB p by ring]
  ring

end
open Lean Elab Command in
run_cmd do
  for result in #[``ks_fraction_error,``ks_fraction_expansion,``three_lower_expansion] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
