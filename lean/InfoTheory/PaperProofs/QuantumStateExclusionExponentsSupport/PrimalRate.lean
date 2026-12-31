module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Commuting
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Reflection

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq J]
variable {a : J → ℂ} {L : X → J → ℝ} {R S ε : ℝ}

theorem absorb_exponential {R S : ℝ} (hrs : S < R) (C : ℝ) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (n+1:ℝ)^d * exp (-n*R) ≤ exp (-n*S) := by
  filter_upwards [poly_small (sub_pos.mpr hrs) d C] with n hn
  apply (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

theorem strict_absorb {R S : ℝ} (hrs : S < R) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * exp (-n*R) < exp (-n*S) := by
  filter_upwards [absorb_exponential hrs (C+1) 0] with n hn
  rw [pow_zero,mul_one] at hn
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (lt_add_one _) (exp_pos _)) hn

theorem achieve_rate (ha : star a ⬝ᵥ a = 1) (hl : ∀ x j, 0 ≤ L x j)
    (h : safe (weights a) L R) (hrs : S < R) :
    ∀ᶠ n : ℕ in atTop, optimal a (diagR ∘ L) 1 (fun _ => 1) n ≤ exp (-n*S) := by
  let ε := (R-S)/2
  have hε : 0 < ε := by unfold ε; linarith
  have ht : S < R-ε := by unfold ε; linarith
  let r : ℝ := Fintype.card X
  filter_upwards [block_upper (weights_law ha) hl h hε,
    absorb_exponential ht (1+2*r*(r+1)) (Fintype.card J)] with n hn hu
  apply (block_criterion ha hl R n).1.trans
  apply le_trans _ hu
  have he : exp (-n*R) ≤ (n+1:ℝ)^Fintype.card J * exp (-n*(R-ε)) :=
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) (by simp))).trans
      (le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ (by simp)))
  have hr : 0 ≤ r*(r+1) := by unfold r; positivity
  change _ + r*((r+1)*_) ≤ _
  linarith only [hn,mul_le_mul_of_nonneg_left (add_le_add he hn) hr]

theorem converse_rate (ha : star a ⬝ᵥ a = 1) (hl : ∀ x j, 0 ≤ L x j)
    (h : ¬safe (weights a) L R) :
    ∀ᶠ n : ℕ in atTop, exp (-n*R) < optimal a (diagR ∘ L) 1 (fun _ => 1) n := by
  obtain ⟨S,hs,hh⟩ := block_lower (weights_law ha) hl h
  let r : ℝ := Fintype.card X
  filter_upwards [hh,strict_absorb hs ((1+2*r)*((r+1)*(1+1)))] with n hn ht
  by_contra! he
  have hk := hn.trans ((block_criterion ha hl R n).2 he)
  apply ht.not_ge
  convert hk using 1
  ring

theorem rate_of_exponentials {f : ℕ → ℝ} {E : ℝ}
    (hu : ∀ R < E, ∀ᶠ n : ℕ in atTop, f n ≤ exp (-n*R))
    (hl : ∀ R > E, ∀ᶠ n : ℕ in atTop, exp (-n*R) < f n) :
    Tendsto (rate f) atTop (𝓝 E) := by
  apply tendsto_order.mpr
  constructor
  · intro R hR
    obtain ⟨S,h₁,h₂⟩ := exists_between hR
    filter_upwards [hu S h₂,hl (E+1) (lt_add_one _),eventually_gt_atTop 0] with n hn hh h₀
    have hv := log_le_log ((exp_pos _).trans hh) hn
    rw [log_exp] at hv
    exact h₁.trans_le ((le_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr (by linarith))
  · intro R hR
    filter_upwards [hl R hR,eventually_gt_atTop 0] with n hn h₀
    have hv := log_lt_log (exp_pos _) hn
    rw [log_exp] at hv
    exact (div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mpr (by linarith)

theorem weighted_lower {w c : ℝ} {p : X → ℝ} {ρ : X → Op J} (hρ : ∀ x, (ρ x).PosSemidef)
    (hc : 0 ≤ c) (hw : c ≤ w) (hp : ∀ x, c ≤ p x) (n : ℕ) :
    c * optimal a ρ 1 (fun _ => 1) n ≤ optimal a ρ w p n := by
  obtain ⟨M,hM,he,_⟩ := optimal_attained a ρ w p n
  obtain ⟨_,_,_,hh⟩ := optimal_attained a ρ 1 (fun _ => 1) n
  rw [← he]
  exact (mul_le_mul_of_nonneg_left (hh M hM) hc).trans (prior_compare hM _
    (fun x => tensor_psd (hρ x)) hw hp)

theorem commuting_rate [Nonempty X] (ha : star a ⬝ᵥ a = 1) (hl : ∀ x j, 0 ≤ L x j)
    (h : commonLetter (weights a) L) {w : ℝ} {p : X → ℝ} (hw : w ∈ Set.Ioc (0:ℝ) 1)
    (hp : ∀ x, p x ∈ Set.Ioc (0:ℝ) 1) :
    ∃ E : ℝ, IsGreatest {R | 0 ≤ R ∧ primal (weights a) L R} E ∧
      gamma (weights a) L E = E ∧
      Tendsto (rate (optimal a (diagR ∘ L) w p)) atTop (𝓝 E) := by
  obtain ⟨E,hE,he,_,hg⟩ := fixed_point (weights_law ha) h
  have hρ : ∀ x, ((diagR ∘ L) x).PosSemidef := fun x => diag_positive (hl x)
  refine ⟨E,hg,he,rate_of_exponentials (fun R hR => ?_) (fun R hR => ?_)⟩
  · filter_upwards [achieve_rate ha hl ((safe_iff (weights_law ha)).mpr hg.1.2) hR] with n hn
    exact (optimal_le_unweighted _ a hρ hw.2 (fun x => (hp x).2) n).trans hn
  obtain ⟨S,h₁,h₂⟩ := exists_between hR
  have hu : ¬ safe (weights a) L S := fun hh => h₁.not_ge (hg.2 (show S ∈
    {R | 0 ≤ R ∧ primal (weights a) L R} from ⟨hE.trans h₁.le,(safe_iff (weights_law ha)).mp hh⟩))
  obtain ⟨x,_,hx⟩ := exists_min_image univ p univ_nonempty
  let c := min w (p x)
  have hc : 0 < c := lt_min hw.1 (hp x).1
  have hh i : c ≤ p i := (min_le_right _ _).trans (hx i (mem_univ _))
  filter_upwards [converse_rate ha hl hu,strict_absorb h₂ c⁻¹] with n hn ht
  rw [inv_mul_lt_iff₀ hc] at ht
  exact (ht.trans (mul_lt_mul_of_pos_left hn hc)).trans_le
    (weighted_lower hρ hc.le (min_le_left _ _) hh n)

/-- Infinite exponent stated as decay above every finite rate, so the
statement remains valid when the error is exactly zero. -/
theorem commuting_infinite (ha : star a ⬝ᵥ a = 1) (hl : ∀ x j, 0 ≤ L x j)
    (h : ¬commonLetter (weights a) L) {w : ℝ} {p : X → ℝ} (hw : w ∈ Set.Ioc (0:ℝ) 1)
    (hp : ∀ x, p x ∈ Set.Ioc (0:ℝ) 1) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, optimal a (diagR ∘ L) w p n ≤ exp (-n*R) := by
  filter_upwards [achieve_rate ha hl (safe_all h _) (lt_add_one R)] with n hn
  exact (optimal_le_unweighted _ a (fun x => diag_positive (hl x)) hw.2 (fun x => (hp x).2) n).trans hn

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
