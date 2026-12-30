import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexSignedAverage
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexSignedProgram

/-! Transfer estimated supports to exact signed recovery at strict local slack. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset Filter
open scoped Topology

private theorem small_tail {L b ε δ : ℝ} (hL : 1 ≤ L) (hb : 0 < b) (he : 0 < ε)
    (hd : 0 < δ) {D : ℕ} (hD : (D:ℝ) ≤ b*L)
    (hm : 12*(b+1)^2 / (δ*ε^3) ≤ L) :
    2*((D+1:ℝ)^2 * Real.exp (-ε*L)) ≤ δ := by
  have hl : 0 < L := by linarith
  have h₁ : (D+1:ℝ)^2 ≤ ((b+1)*L)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h₂ := Real.pow_div_factorial_le_exp (ε*L) (mul_pos he hl).le 3
  norm_num [Nat.factorial] at h₂
  rw [neg_mul, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ hd.le)
  have ha := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : 0 < δ*ε^3)).mp hm)
    (sq_nonneg L)
  linarith only [ha]

private theorem eventual_degree {a b γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hg : 0 < γ)
    {D : ℕ → ℕ} (hD : Tendsto (fun n => (D n : ℝ)/Real.log n) atTop (𝓝 b)) :
    ∀ᶠ n : ℕ in atTop, (a+2*(γ/4))*Real.log n*b ≤ (D n:ℝ)*(a+γ) := by
  have hr : (a+2*(γ/4))*b < b*(a+γ) := by nlinarith
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(hD.mul_const (a+γ)).eventually_const_lt hr,
    hL.eventually_gt_atTop 0] with n h hn
  rw [div_mul_eq_mul_div, lt_div_iff₀ hn] at h
  linarith only [h]

/-- Ordinary design, fixed seed mask, and an initializer. No assumption
on correctness or complexity is hidden in this record. -/
structure Instance (n : ℕ) where
  tests : ℕ
  pool : Fin tests → Finset (Fin n)
  active : Finset (Fin n)
  degree : ℕ
  budget : ℕ
  initial : (Fin tests → Bool) → Finset (Fin n)

def Instance.decode {n : ℕ} (I : Instance n) (c : ℚ) (b : Fin I.tests → Bool) :=
  (runRound I.pool b I.active I.degree c)^[n] (I.initial b)

/-- A single rational cutoff works for every sequence of fixed designs
satisfying the three stated conditions. Each decoder calls its initializer
once and then evaluates n simultaneous rounds of integer expressions. -/
theorem signed_recovery_transfer {θ p x β : ℝ}
    (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (hp : p ∈ Set.Ioo (0:ℝ) (1/2))
    (hx : 0 < x) (hβ : 0 < β) (hl : spexLocalStrict θ p x β) :
    ∃ c : ℚ, 0 < c ∧ ∃ η > (0:ℝ), ∃ ε > (0:ℝ),
      ∀ (I : ∀ n, Instance n) (k : ℕ → ℕ), (∀ᶠ n in atTop, k n ≤ n) →
      Tendsto (fun n => ((I n).degree:ℝ)/Real.log n) atTop (𝓝 (β*x)) →
      (∀ᶠ n in atTop, Expands (I n).pool (I n).active (I n).degree (I n).budget η) →
      Tendsto (fun n => meanRisk p (I n).pool (I n).active (k n) (I n).degree
        (I n).budget x θ ε (Real.log n) (I n).initial) atTop (𝓝 0) →
      ∀ δ > (0:ℝ), ∀ᶠ n in atTop, 1-δ ≤ originalDecoderSuccess p (I n).pool (k n)
        (fun U b => if U = (I n).decode c b then 1 else 0) := by
  obtain ⟨c,hc,η,hη,γ,hg,hs⟩ := spex_signed_threshold hθ hp hx hβ hl
  refine ⟨c,hc,η,hη,γ/4,by positivity,?_⟩
  intro I k hk hD he hr δ hd
  have hb := mul_pos hβ hx
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp' : p ∈ Set.Ioo (0:ℝ) 1 := ⟨hp.1,by linarith [hp.2]⟩
  filter_upwards [hk, he, eventual_degree hθ.1 hb hg hD,
    eventual_degree zero_lt_one hb hg hD, hL.eventually_ge_atTop 1,
    hL.eventually_ge_atTop (12*(β*x+1+1)^2 / ((δ/2)*(γ/4)^3)),
    hD.eventually_const_lt hb, hD.eventually_lt_const (lt_add_one (β*x)),
    hr.eventually_lt_const (half_pos hd)] with n hkn hen h₁ h₀ hn hm hpos hup hrn
  have hln : 0 < Real.log n := zero_lt_one.trans_le hn
  have hd₀ : 0 < (I n).degree := by
    have h := (lt_div_iff₀ hln).mp hpos
    rw [zero_mul] at h
    exact_mod_cast h
  have htail := small_tail hn (by positivity : 0 < β*x+1) (by positivity : 0 < γ/4)
    (half_pos hd) ((div_lt_iff₀ hln).mp hup).le hm
  simp only [Instance.decode, runRound_eq]
  apply le_trans _ (average_success hkn hp' hd₀ hb h₁ h₀ hen hs (I n).initial)
  linarith only [htail,hrn]

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``signed_recovery_transfer
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
