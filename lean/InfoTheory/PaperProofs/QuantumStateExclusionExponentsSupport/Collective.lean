module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Block

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J K X : Type} {A Z : Op J} {B W : Op K}

variable [Fintype J] [DecidableEq J] [Fintype X] {a : J → ℂ} {M : X → Op J} {μ : ℝ}
variable {n : ℕ} {ρ : X → Op J} {s p q : X → ℝ} {Y : Type} [Fintype Y]
variable {m : ℕ} {R S : ℝ} [Nonempty X]

theorem repeated_cost (hρ : ∀ x, (ρ x).PosSemidef) (ht : ∀ x, (ρ x).trace = 1)
    (hp : ∀ x, 0 ≤ p x) (hs : law s)
    {F : Y → Op (Fin m → J)} (hf : F ∈ fullPOVM Y (Fin m → J)) (k n : ℕ) :
    ∃ M ∈ fullPOVM X (Fin (m*k+n) → J),
      exclusionCost (tensor (m*k+n) ∘ ρ) p M ≤ overlapCoeff s p * blockCoeff ρ m s F ^ k := by
  classical
  induction k generalizing p with
  | zero =>
    obtain ⟨x,hx⟩ := overlap_min hs hp
    rw [mul_zero,zero_add,pow_zero,mul_one]
    refine ⟨_,full_simple x,?_⟩
    simpa [exclusionCost,apply_ite,mul_ite,trace_tensor,ht] using hx
  | succ k ih =>
    let g y x := obs (tensor m (ρ x)) (F y)
    have hg y x : 0 ≤ g y x := obs_nonneg (tensor_psd (hρ x)) (hf.1 y)
    choose G hG hk using fun y => ih (p := fun x => p x * g y x)
      (fun x => mul_nonneg (hp x) (hg y x))
    rw [show m*(k+1)+n = m+(m*k+n) by ring]
    obtain ⟨M,hM,he⟩ := block_repeat_step hρ hf hG p
    refine ⟨M,hM,he.le.trans ((sum_le_sum fun y _ => hk y).trans_eq ?_)⟩
    simp_rw [fun y => overlap_mul hp (hg y) s]
    rw [← sum_mul,← mul_sum,pow_succ',mul_assoc]
    rfl

theorem block_error_le (hρ : ∀ x, (ρ x).PosSemidef) (ht : ∀ x, (ρ x).trace = 1)
    (hp : ∀ x, p x ∈ Set.Ioc (0:ℝ) 1) (hm : 0 < m) (h : R ∈ blockRates ρ m) (n : ℕ) :
    errorProb ρ p n ≤ exp (m*|R|)*exp (-n*R) := by
  obtain ⟨Y,i,F,hF,s,hs,hb⟩ := h
  let := i
  obtain ⟨M,hM,he⟩ := repeated_cost hρ ht (fun x => (hp x).1.le) hs hF (n/m) (n%m)
  have hk : errorProb ρ p (m*(n/m)+n%m) ≤ overlapCoeff s p * blockCoeff ρ m s F ^ (n/m) := by
    apply le_trans _ he
    refine csInf_le ?_ (Set.mem_image_of_mem _ hM)
    refine ⟨0,?_⟩
    rintro _ ⟨N,hN,rfl⟩
    exact sum_nonneg fun x _ => mul_nonneg (hp x).1.le (trace_pos (tensor_psd (hρ x)) (hN.1 x))
  rw [Nat.div_add_mod n m] at hk
  have hc : 0 ≤ blockCoeff ρ m s F := sum_nonneg fun _ _ => overlap_nonneg _ _
  apply hk.trans
  apply (mul_le_of_le_one_left (pow_nonneg hc _) (overlap_le_one hs (fun x => (hp x).2))).trans
  apply (pow_le_pow_left₀ hc hb (n/m)).trans
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  have h₁ : (m:ℝ)*(n/m:ℕ)+(n%m:ℕ) = (n:ℝ) := by exact_mod_cast Nat.div_add_mod n m
  have h₂ : ((n%m:ℕ):ℝ) ≤ m := by exact_mod_cast (Nat.mod_lt n hm).le
  linarith only [congrArg (fun x => x*R) h₁,
    mul_le_mul_of_nonneg_left (le_abs_self R) (show 0 ≤ ((n%m:ℕ):ℝ) by positivity),
    mul_le_mul_of_nonneg_right h₂ (abs_nonneg R)]

theorem regularized_achieve (hρ : ∀ x, (ρ x).PosSemidef) (ht : ∀ x, (ρ x).trace = 1)
    (hp : ∀ x, p x ∈ Set.Ioc (0:ℝ) 1) (h : R ∈ regularizedRates ρ) (hs : S < R) :
    ∀ᶠ n : ℕ in atTop, errorProb ρ p n < exp (-n*S) := by
  obtain ⟨m,hm,hb⟩ := h
  filter_upwards [strict_absorb hs (exp (m*|R|))] with n hn
  exact (block_error_le hρ ht hp hm hb n).trans_lt hn

theorem regularized_bound (hρ : ∀ x, (ρ x).PosSemidef) (ht : ∀ x, (ρ x).trace = 1)
    (hp : ∀ x, p x ∈ Set.Ioc (0:ℝ) 1) (h : R ∈ regularizedRates ρ)
    (hz : ∀ᶠ n in atTop, 0 < errorProb ρ p n)
    (hb : IsBoundedUnder (· ≤ ·) atTop (rate (errorProb ρ p))) :
    R ≤ liminf (rate (errorProb ρ p)) atTop := by
  by_contra! he
  obtain ⟨S,hs,hr⟩ := exists_between he
  apply hs.not_ge
  refine le_liminf_of_le hb.isCoboundedUnder_ge ?_
  filter_upwards [regularized_achieve hρ ht hp h hr,hz,eventually_gt_atTop 0] with n hn h₀ h₁
  have hh := log_le_log h₀ hn.le
  rw [log_exp] at hh
  exact (le_div_iff₀ (show 0 < (n:ℝ) by positivity)).mpr (by linarith)

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
