import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.TrialLaw
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.GeometricApprox

/-! Binomial-to-Poisson convergence for an arbitrary filter, including
means equal to zero and independently varying integer cutoffs. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter
open scoped Topology
noncomputable section

variable {ι : Type*} {l : Filter ι} {q : ι → ℝ} {K : ι → ℕ} {r : ℝ}

lemma choose_real_step (n k : ℕ) (q : ℝ) :
    (n.choose (k+1):ℝ)*q^(k+1) =
      ((n.choose k:ℝ)*q^k)*(((n-k:ℕ):ℝ)*q)/(k+1) := by
  have h : (n.choose (k+1):ℝ)*(k+1) = (n.choose k:ℝ)*((n-k:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  apply (eq_div_iff (by positivity : (k:ℝ)+1 ≠ 0)).mpr
  rw [pow_succ]
  linear_combination (q^k*q)*h

lemma choose_weight_limit (hp : ∀ᶠ i in l, 0 ≤ q i) (hq : Tendsto q l (𝓝 0))
    (hr : Tendsto (fun i => (K i:ℝ)*q i) l (𝓝 r)) (k : ℕ) :
    Tendsto (fun i => ((K i).choose k:ℝ)*(q i)^k) l (𝓝 (r^k/k.factorial)) := by
  induction k with
  | zero => simp; exact tendsto_const_nhds
  | succ k ih =>
    have hk : Tendsto (fun i => ((K i-k:ℕ):ℝ)*q i) l (𝓝 r) := by
      have hh := hr.sub (hq.const_mul (k:ℝ))
      rw [mul_zero,sub_zero] at hh
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh hr ?_ ?_
      · filter_upwards [hp] with i hi
        rw [← sub_mul]
        exact mul_le_mul_of_nonneg_right (by rw [sub_le_iff_le_add]; exact_mod_cast (show K i ≤ (K i-k)+k by omega)) hi
      filter_upwards [hp] with i hi
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) hi
    simp_rw [choose_real_step]
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    convert (ih.mul hk).div_const ((k:ℝ)+1) using 2
    field_simp <;> ring

lemma geometric_limit (hp : ∀ᶠ i in l, 0 ≤ q i) (hq : Tendsto q l (𝓝 0))
    (hr : Tendsto (fun i => (K i:ℝ)*q i) l (𝓝 r)) :
    Tendsto (fun i => (1-q i)^(K i)) l (𝓝 (Real.exp (-r))) := by
  have hzero := hr.mul hq
  rw [mul_zero] at hzero
  have he : Tendsto (fun i => (1-q i)^(K i)-Real.exp (-((K i:ℝ)*q i))) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun i => abs_nonneg _) ?_
    filter_upwards [hp,hq.eventually (gt_mem_nhds zero_lt_one)] with i hi hu
    rw [← neg_mul,mul_assoc,← pow_two]
    exact geometric_exp hi (le_of_lt hu) _
  have he' : Tendsto (fun i => Real.exp (-((K i:ℝ)*q i))) l (𝓝 (Real.exp (-r))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hr.neg
  simpa only [sub_add_cancel,zero_add] using he.add he'

def poissonAtom (r : ℝ) (k : ℕ) := Real.exp (-r)*(r^k/k.factorial)

theorem trial_poisson (hp : ∀ᶠ i in l, 0 ≤ q i) (hq : Tendsto q l (𝓝 0))
    (hr : Tendsto (fun i => (K i:ℝ)*q i) l (𝓝 r)) (k : ℕ) :
    Tendsto (fun i => trialTest (q i) (K i) (fun j => j = k)) l (𝓝 (poissonAtom r k)) := by
  have hd := hq.const_sub 1
  rw [sub_zero] at hd
  have hx := hq.div hd one_ne_zero
  have hy := hr.div hd one_ne_zero
  rw [zero_div] at hx
  rw [div_one] at hy
  have hh : Tendsto (fun i => (K i:ℝ)*(q i/(1-q i))) l (𝓝 r) := by
    exact hy.congr (fun i => by rw [Pi.div_apply,mul_div_assoc])
  have hv := choose_weight_limit (q := fun i => q i/(1-q i)) (K := K) (by
    filter_upwards [hp,hq.eventually (gt_mem_nhds zero_lt_one)] with i hi hu
    exact div_nonneg hi (sub_nonneg.mpr (le_of_lt hu))) hx hh k
  refine ((geometric_limit hp hq hr).mul hv).congr' ?_
  filter_upwards [hq.eventually (gt_mem_nhds zero_lt_one)] with i hi
  exact (trial_atom (show q i < 1 from hi) _ _).symm

end
run_cmd do
  for result in #[``choose_real_step, ``choose_weight_limit, ``geometric_limit, ``trial_poisson] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
