module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Overlap

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J K X : Type} {A Z : Op J} {B W : Op K}

variable {p : ℝ} {E : Op (Fin 2)}


def endpoint : ℝ := 348/10000
def oddsLog (p : ℝ) := log ((1-p)/p)
def tiltLog (p : ℝ) := log (2*(1-2*p))

theorem endpoint_mem : endpoint ∈ Set.Ioo (0:ℝ) (1/2) := by
  constructor <;> norm_num [endpoint]

theorem odds_pos (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) : 0 < oddsLog p :=
  log_pos ((one_lt_div hp.1).mpr (show p < 1-p by linarith [hp.2]))

theorem small_starQ (hp : p ∈ Set.Ioc (0:ℝ) endpoint) :
    starQ p = 2*(1-2*p)*√(p*(1-p)) := by
  have h := hp.2
  unfold endpoint at h
  exact ite_eq_left (by nlinarith [sq_nonneg p] : 8*p*(1-p) ≤ 1)

theorem small_theta (hp : p ∈ Set.Ioc (0:ℝ) endpoint) :
    thetaQ p = 1/2 - tiltLog p / oddsLog p := by
  have hp' := hp.1
  have hh := hp.2.trans_lt endpoint_mem.2
  have hq : 0 < 1-p := by linarith
  have ha : 0 < 2*(1-2*p) := by linarith
  have hl := odds_pos (show p ∈ Set.Ioo 0 (1/2) from ⟨hp',hh⟩)
  rw [thetaQ,small_starQ hp,log_div hq.ne' (by positivity),log_mul ha.ne' (by positivity),
    log_sqrt (mul_pos hp' hq).le,log_mul hp'.ne' hq.ne',tiltLog]
  change _ / oddsLog p = _
  field_simp
  unfold oddsLog
  rw [log_div hq.ne' hp'.ne']
  ring

theorem endpoint_ratio : 0 < tiltLog endpoint ∧
    2*endpoint*oddsLog endpoint ≤ (1-2*endpoint)*tiltLog endpoint := by
  have ht : 1-(2*(1-2*endpoint))⁻¹ ≤ tiltLog endpoint :=
    one_sub_inv_le_log_of_pos (by norm_num [endpoint])
  have hh : oddsLog endpoint < 5 := by
    apply (log_lt_iff_lt_exp (by norm_num [endpoint])).mpr
    have he : (2:ℝ)^5 < exp 1^5 := pow_lt_pow_left₀ (by linarith [Real.add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0)]) (by norm_num) (by norm_num)
    rw [← exp_nat_mul] at he
    norm_num at he
    exact lt_trans (by norm_num [endpoint]) he
  unfold endpoint at *
  norm_num at ht hh ⊢
  constructor <;> linarith

theorem odds_increment (hp : p ∈ Set.Ioc (0:ℝ) endpoint) :
    (endpoint-p)/endpoint ≤ oddsLog p - oddsLog endpoint := by
  have h := endpoint_mem.1
  have he : 0 < 1-endpoint := by linarith [endpoint_mem.2]
  have hh := hp.1
  have hk : 0 < 1-p := by linarith [hp.2]
  have ht := one_sub_inv_le_log_of_pos (div_pos h hh)
  rw [inv_div,log_div h.ne' hh.ne'] at ht
  rw [oddsLog,oddsLog,log_div hk.ne' hh.ne', log_div he.ne' h.ne',
    sub_div,div_self h.ne']
  linarith [log_le_log he (show 1-endpoint ≤ 1-p by linarith [hp.2])]

theorem tilt_increment (hp : p ∈ Set.Ioc (0:ℝ) endpoint) :
    tiltLog p - tiltLog endpoint ≤ 2*(endpoint-p)/(1-2*endpoint) := by
  have h : 0 < 1-2*endpoint := by norm_num [endpoint]
  have ha : 0 < 2*(1-2*endpoint) := by linarith
  have hb : 0 < 2*(1-2*p) := by linarith [hp.2]
  have ht := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne'] at ht
  exact ht.trans_eq (by field_simp; ring)

theorem theta_order (hp : p ∈ Set.Ioc (0:ℝ) endpoint) :
    thetaQ endpoint ≤ thetaQ p ∧ thetaQ p ≤ 1/2 := by
  have h := endpoint_mem.1
  have hk := odds_pos (show p ∈ Set.Ioo 0 (1/2) from ⟨hp.1,hp.2.trans_lt endpoint_mem.2⟩)
  have h₀ := odds_pos endpoint_mem
  have ha : 0 < 1-2*endpoint := by norm_num [endpoint]
  have h₁ := mul_le_mul_of_nonneg_right (tilt_increment hp) h₀.le
  have h₂ := mul_le_mul_of_nonneg_right (odds_increment hp) endpoint_ratio.1.le
  have h₃ : 2*(endpoint-p)/(1-2*endpoint)*oddsLog endpoint ≤
      (endpoint-p)/endpoint * tiltLog endpoint := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right endpoint_ratio.2 (sub_nonneg.mpr hp.2)]
  rw [small_theta ⟨h,le_rfl⟩,small_theta hp]
  constructor
  · rw [sub_le_sub_iff_left,div_le_div_iff₀ hk h₀]
    linarith
  · have hb : endpoint < 1/4 := by norm_num [endpoint]
    exact sub_le_self _ (div_nonneg (log_nonneg (by linarith [hp.2])) hk.le)

theorem entropy_order {u v : ℝ} (hu : 0 < u) (h : u ≤ v) (hv : v ≤ 1/2) :
    binaryEntropy u ≤ binaryEntropy v := by
  have h₁ := hu.trans_le h
  have h₂ : 0 < 1-v := by linarith
  have h₃ : 0 < 1-u := by linarith
  have ht (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      a*(log b-log a) ≤ b-a := by
    have hh := log_le_sub_one_of_pos (div_pos hb ha)
    rw [log_div hb.ne' ha.ne'] at hh
    have hk := mul_le_mul_of_nonneg_left hh ha.le
    rwa [mul_sub a (b/a),mul_div_cancel₀ _ ha.ne',mul_one] at hk
  unfold binaryEntropy
  linarith only [ht u v hu h₁,ht (1-u) (1-v) h₃ h₂,mul_le_mul_of_nonneg_left
    (log_le_log h₁ (show v ≤ 1-v by linarith)) (sub_nonneg.mpr h)]

def gain (p : ℝ) := log (1-2*p) + binaryEntropy (thetaQ p) - 1/2*log 3

theorem gain_min (hp : p ∈ Set.Ioc (0:ℝ) endpoint) : gain endpoint ≤ gain p := by
  obtain ⟨hh,ht⟩ := theta_order hp
  exact sub_le_sub (add_le_add (log_le_log (by norm_num [endpoint]) (by linarith [hp.2]))
    (entropy_order (thetaQ_bounds endpoint_mem).1 hh ht)) le_rfl

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
