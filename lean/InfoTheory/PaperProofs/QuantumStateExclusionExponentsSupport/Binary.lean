module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Product

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Finset Real
variable {p : ℝ}

def fair (_ : Bool) : ℝ := 1/2

def flipPair (p : ℝ) (x j : Bool) := if x = j then p else 1-p

def pureProfile (p t : ℝ) := -log ((p^t + (1-p)^t)/2)

def mixedProfile (p t : ℝ) := -log (p^t*(1-p)^(1-t) + (1-p)^t*p^(1-t))

def binaryD (p : ℝ) := -(1/2)*log (p*(1-p))

theorem fair_law : law fair := by
  constructor
  · intro x; norm_num [fair]
  · norm_num [fair,Fintype.sum_bool]

theorem flip_exact (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    IsGreatest {R | 0 ≤ R ∧ primal fair (flipPair p) R} (binaryD p) := by
  have hs : ∀ x, supported fair (flipPair p x) := by
    intro x j _
    unfold flipPair
    split
    · exact hp.1
    · linarith [hp.2]
  have hl : ∀ x j, flipPair p x j ≤ 1 := by
    intro x j
    unfold flipPair
    split <;> linarith [hp.1,hp.2]
  have hq : 0 < 1-p := sub_pos.mpr hp.2
  have hd : ∀ x, average fair (jointCost (flipPair p) x) = binaryD p := by
    rintro (_|_) <;> simp [average,jointCost,flipPair,fair,binaryD,
      log_mul hp.1.ne' hq.ne'] <;> ring
  obtain ⟨E,_,he,_,hg⟩ := fixed_point fair_law (common_full hs fair_law)
  have hh := (equal_divergence fair_law hs hl he hd).2
  have ht : E = binaryD p := by
    apply hh.mpr
    refine ⟨fair,fair_law,p^((1:ℝ)/2)*(1-p)^((1:ℝ)/2),?_⟩
    rintro (_|_) _ <;> simp [flipPair,fair,mul_comm]
  exact ht ▸ hg

theorem pure_chernoff (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    IsGreatest (pureProfile p '' Set.Icc (0:ℝ) 1) (log 2) := by
  have hq : 0 < 1-p := sub_pos.mpr hp.2
  have he : pureProfile p 1 = log 2 := by
    simp [pureProfile,add_sub_cancel,one_div]
  refine ⟨⟨1,by simp,he⟩,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  rw [← he,pureProfile,pureProfile]
  apply neg_le_neg
  apply log_le_log (by rw [rpow_one,rpow_one]; linarith)
  exact div_le_div_of_nonneg_right
    (add_le_add (rpow_le_rpow_of_exponent_ge hp.1 hp.2.le ht.2)
      (rpow_le_rpow_of_exponent_ge hq (by linarith [hp.1]) ht.2)) (by norm_num)

theorem mixed_chernoff (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    IsGreatest (mixedProfile p '' Set.Icc (0:ℝ) 1) (binaryD p - log 2) := by
  have hq : 0 < 1-p := sub_pos.mpr hp.2
  have h₀ := hp.1
  have he : -log (2*√(p*(1-p))) = binaryD p - log 2 := by
    rw [binaryD,log_mul (by norm_num) (by positivity),log_sqrt (by positivity)]
    ring
  rw [← he]
  constructor
  · refine ⟨1/2,by constructor <;> norm_num,?_⟩
    rw [mixedProfile,show (1:ℝ)-1/2 = 1/2 by norm_num,mul_comm ((1-p)^((1:ℝ)/2)),
      ← two_mul,← mul_rpow h₀.le hq.le,sqrt_eq_rpow]
  · rintro _ ⟨t,_,rfl⟩
    rw [mixedProfile]
    apply neg_le_neg
    apply log_le_log (by positivity)
    let u := p^t * (1-p)^(1-t)
    let v := (1-p)^t * p^(1-t)
    have he' : u*v = p*(1-p) := by
      unfold u v
      rw [show p^t * (1-p)^(1-t) * ((1-p)^t * p^(1-t)) =
        p^t*p^(1-t)*((1-p)^t*(1-p)^(1-t)) by ring,
        ← rpow_add h₀,← rpow_add hq,add_sub_cancel,rpow_one,rpow_one]
    have hu : 0 < u := by unfold u; positivity
    have hv : 0 < v := by unfold v; positivity
    change 2*√(p*(1-p)) ≤ u+v
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (u-v)]

theorem binary_gap (hp : p ∈ Set.Ioo (0:ℝ) 1) (hne : p ≠ 1/2) :
    max (log 2) (binaryD p - log 2) < binaryD p := by
  have hq : 0 < 1-p := sub_pos.mpr hp.2
  have ht := log_pos (by norm_num : (1:ℝ)<2)
  refine max_lt ?_ (by linarith)
  have hh : p*(1-p) < ((2:ℝ)⁻¹)^2 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  have he := log_lt_log (mul_pos hp.1 hq) hh
  rw [log_pow,log_inv] at he
  unfold binaryD
  norm_num at he
  linarith

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
