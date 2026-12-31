module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Strictness

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J K X : Type} {A Z : Op J} {B W : Op K}

variable [Fintype J] [DecidableEq J] [Fintype X] {a : J → ℂ} {M : X → Op J} {μ : ℝ}
variable {t p q : ℝ}

def contribution (t p q : ℝ) := p * exp (t*(log p-log q))

def moment (t : ℝ) (A : Op J) (a : J → ℂ) (M : X → Op J) :=
  ∑ x, contribution t (Q (M x) a) (obs A (M x))

theorem moment_jensen (ha : star a ⬝ᵥ a = 1) (hM : M ∈ fullPOVM X J) (A : Op J) (t : ℝ) :
    exp (t * information A a M) ≤ moment t A a M := by
  let f x := -(t*(log (Q (M x) a)-log (obs A (M x))))
  have ht : ∑ x, Q (M x) a * f x ≤ -(t*information A a M) := by
    simp only [information,divergence,Function.comp_apply,f,Finset.mul_sum,← sum_neg_distrib]
    exact le_of_eq (sum_congr rfl fun i _ => by ring)
  simpa only [f,neg_neg,moment,contribution] using exp_expectation (measured_pure_law hM ha) ht

theorem contribution_pos (hp : 0 ≤ p) (q t : ℝ) : 0 ≤ contribution t p q :=
  mul_nonneg hp (exp_pos _).le

theorem log_ratio_floor (hμ : 0 < μ) (hp : 0 < p) (h : μ*p ≤ q) :
    log p - log q ≤ -log μ := by
  have hh := log_le_log (mul_pos hμ hp) h
  rw [log_mul hμ.ne' hp.ne'] at hh
  linarith

theorem moment_ceiling (_hA : A.PosDef) (ha : star a ⬝ᵥ a = 1)
    (hM : M ∈ fullPOVM X J) (hμ : 0 < μ) (h : (μ:ℂ) • (1:Op J) ≤ A) (ht : 0 < t) :
    moment t A a M ≤ exp (t * -log μ) := by
  have hp := measured_pure_law hM ha
  conv_rhs => rw [← one_mul (exp _),← hp.2,Finset.sum_mul]
  refine sum_le_sum fun x _ => ?_
  rcases (hp.1 x).eq_or_lt with he|he
  · change 0 = Q (M x) a at he
    simp [contribution,← he]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (log_ratio_floor hμ he (likelihood_floor ha hμ.le h (hM.1 x))) ht.le)) (hp.1 x)

def renyiScores (t : ℝ) (A : Op J) (a : J → ℂ) :=
  {r : ℝ | ∃ (Y : Type) (i : Fintype Y), letI := i; ∃ N : Y → Op J,
    N ∈ fullPOVM Y J ∧ log (moment t A a N) / t = r}

/-- Measured Rényi divergence of order 1+t. -/
def measuredR (t : ℝ) (A : Op J) (a : J → ℂ) := sSup (renyiScores t A a)

theorem renyi_zero (ha : star a ⬝ᵥ a = 1) (ht : A.trace = 1) (t : ℝ) :
    0 ∈ renyiScores t A a := by
  refine ⟨Unit,inferInstance,fun _ => 1,⟨fun _ => PosSemidef.one,by simp⟩,?_⟩
  simp [moment,contribution,Q,quad,ha,obs,ht]

theorem renyi_bounded (hA : A.PosDef) (ha : star a ⬝ᵥ a = 1) (ht : 0 < t) :
    BddAbove (renyiScores t A a) := by
  let := anchor_nonempty ha
  obtain ⟨μ,hμ,h⟩ := spectral_floor hA
  refine ⟨-log μ,?_⟩
  rintro r ⟨Y,i,N,hn,rfl⟩
  let := i
  have hm := (exp_pos _).trans_le (moment_jensen ha hn A t)
  have hh := log_le_log hm (moment_ceiling hA ha hn hμ h ht)
  rw [log_exp,mul_comm t] at hh
  exact (div_le_iff₀ ht).mpr hh

theorem measured_le_R (hA : A.PosDef) (ha : star a ⬝ᵥ a = 1)
    (hT : A.trace = 1) (ht : 0 < t) : measured A a ≤ measuredR t A a := by
  apply csSup_le ⟨_,score_zero ha hT⟩
  rintro r ⟨Y,i,N,hn,rfl⟩
  let := i
  refine le_trans ?_ (le_csSup (renyi_bounded hA ha ht)
    (show log (moment t A a N)/t ∈ renyiScores t A a from ⟨Y,i,N,hn,rfl⟩))
  have hh := log_le_log (exp_pos _) (moment_jensen ha hn A t)
  rw [log_exp,mul_comm t] at hh
  exact (le_div_iff₀ ht).mpr hh

theorem moment_bound (hA : A.PosDef) (ha : star a ⬝ᵥ a = 1)
    (ht : 0 < t) (hM : M ∈ fullPOVM X J) :
    moment t A a M ≤ exp (t*measuredR t A a) := by
  have he := le_csSup (renyi_bounded hA ha ht)
    (show log (moment t A a M)/t ∈ renyiScores t A a from ⟨X,inferInstance,M,hM,rfl⟩)
  rw [div_le_iff₀ ht,mul_comm _ t] at he
  exact (log_le_iff_le_exp ((exp_pos _).trans_le (moment_jensen ha hM A t))).mp he

theorem contribution_scale (hc : 0 ≤ μ) (hp : 0 ≤ p) (hq : 0 < p → 0 < q) (t : ℝ) :
    contribution t (μ*p) (μ*q) = μ * contribution t p q := by
  rcases hc.eq_or_lt with h|h
  · simp [contribution,← h]
  rcases hp.eq_or_lt with h'|h'
  · simp [contribution,← h']
  rw [contribution,contribution,log_mul h.ne' h'.ne',log_mul h.ne' (hq h').ne',
    add_sub_add_left_eq_sub,mul_assoc]

theorem moment_partial (hA : A.PosDef) (ha : star a ⬝ᵥ a = 1)
    (ht : 0 < t) (hM : M ∈ feasible X J) :
    moment t A a M ≤ exp (t*measuredR t A a) := by
  let N := fun x : Option X => Option.elim x (remainder M) M
  have hn : N ∈ fullPOVM (Option X) J := by
    refine ⟨?_,?_⟩
    · rintro (_|x)
      · exact ((feasible_iff _).mp hM).1
      · exact (hM.1 x).posSemidef
    · simp [N,Fintype.sum_option,remainder]
  have hh := moment_bound hA ha ht hn
  rw [moment,Fintype.sum_option] at hh
  exact (le_add_of_nonneg_left (contribution_pos (Q_nonneg (hn.1 none) a) _ _)).trans hh

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
