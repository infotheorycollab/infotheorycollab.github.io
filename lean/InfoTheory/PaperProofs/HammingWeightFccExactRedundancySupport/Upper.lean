module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.WilsonData
/-! # Upper bound in Theorem 3, checked including the integer witness -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real Set
open scoped Topology FourierTransform
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line.Wilson

theorem sig_kernel (v : List ℤ) (f F : ℕ → ℝ → ℝ) (h : ∀ n, Kernel (f n) (F n)) :
    Kernel (fun x => sig v (fun n => f n x)) (fun w => sig v (fun n => F n w)) := by
  induction v generalizing f F with
  | nil =>
    simp only [sig]
    exact ⟨⟨continuous_const,vanish_compact (by simp [HasCompactSupport]),fun _ => rfl,
      integrable_zero _ _ _,by funext x;simp [cm,Real.fourier_eq]⟩,
      by simp [HasCompactSupport],integrable_zero _ _ _⟩
  | cons a v ih =>
    simp only [sig]
    exact ((h 0).scale a).add (ih (fun n => f (n+1)) (fun n => F (n+1)) (fun n => h _))

theorem sig_mass (v : List ℤ) (f F : ℕ → ℝ → ℝ) (h : ∀ n, Kernel (f n) (F n)) :
    (∫ x, sig v (fun n => f n x)) = sig v (fun n => ∫ x, f n x) := by
  induction v generalizing f F with
  | nil => simp [sig]
  | cons a v ih =>
    have hh := sig_kernel v (fun n => f (n+1)) (fun n => F (n+1)) (fun n => h _)
    simp only [sig]
    rw [integral_add ((h 0).scale _).int hh.int,integral_const_mul,
      ih (fun n => f (n+1)) (fun n => F (n+1)) (fun n => h _)]

theorem sig_moment (v : List ℤ) (f F : ℕ → ℝ → ℝ) (h : ∀ n, Kernel (f n) (F n)) :
    moment (fun x => sig v (fun n => f n x)) = sig v (fun n => moment (f n)) := by
  induction v generalizing f F with
  | nil => simp [sig,moment]
  | cons a v ih =>
    have hh := sig_kernel v (fun n => f (n+1)) (fun n => F (n+1)) (fun n => h _)
    simp only [sig]
    rw [moment_add ((h 0).scale _) hh,moment_mul,
      ih (fun n => f (n+1)) (fun n => F (n+1)) (fun n => h _)]

def spatial (n : ℕ) (x : ℝ) := (mult n:ℝ)*bump cubic n x
def frequency (n : ℕ) (w : ℝ) := (mult n:ℝ)*(cos (-2*π*n*w)*power (tent 1) w)
def density (v : List ℤ) (x : ℝ) := sig v (fun n => spatial n x)
def hat (v : List ℤ) (w : ℝ) := sig v (fun n => frequency n w)

theorem spatial_kernel (n : ℕ) : Kernel (spatial n) (frequency n) :=
  (cubic_kernel.bump_kernel n).scale _

theorem density_kernel (v : List ℤ) : Kernel (density v) (hat v) :=
  sig_kernel v spatial frequency spatial_kernel

theorem density_nn {v : List ℤ} (hv : ∀ a ∈ v, 0 ≤ a) (x : ℝ) : 0 ≤ density v x := by
  apply sig_nn v hv
  intro n
  exact mul_nonneg (by unfold mult;split <;> norm_num) (bump_pos cubic_pos _ _)

theorem hat_nn (a : List ℤ) (w : ℝ) : 0 ≤ hat (corr a) w := by
  have he (n : ℕ) : frequency n w = power (tent 1) w*T (-2*π*w) n := by
    rw [frequency,T,C,show n*(-2*π*w) = -2*π*n*w by ring]
    ring
  unfold hat
  simp_rw [he]
  rw [sig_mul,energy]
  exact mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem density_mass (v : List ℤ) : (∫ x, density v x) = (isum v mult:ℝ) := by
  unfold density
  rw [sig_mass v spatial frequency spatial_kernel,cast_isum]
  simp only [spatial,integral_const_mul,bump_mass cubic_kernel.int,cubic_mass,mul_one]

theorem density_origin (v : List ℤ) :
    density v 0 = (1/6:ℝ)*(isum v originWeight:ℝ) := by
  rw [density,cast_isum,← sig_mul]
  congr 1
  funext n
  rw [spatial,spline_origin]
  unfold mult originWeight
  split_ifs <;> norm_num

theorem density_moment (v : List ℤ) :
    moment (density v) = (1/60:ℝ)*(isum v momentWeight:ℝ) := by
  unfold density
  rw [sig_moment v spatial frequency spatial_kernel,cast_isum,← sig_mul]
  congr 1
  funext n
  unfold spatial momentWeight mult
  rw [moment_mul,spline_moment]
  split_ifs <;> norm_num; ring

theorem spline_bound (a : List ℤ) (h : ∀ b ∈ corr a, 0 ≤ b)
    (hm : 0 < isum (corr a) mult) :
    dStar ≤ 4*32*((isum (corr a) mult:ℝ)⁻¹*(1/6*(isum (corr a) originWeight:ℝ))) +
      2*((isum (corr a) mult:ℝ)⁻¹*(1/60*(isum (corr a) momentWeight:ℝ)))/32 := by
  let v := corr a
  let c := (isum v mult:ℝ)⁻¹
  have hc : 0 < c := inv_pos.mpr (by exact_mod_cast hm)
  have hk := (density_kernel v).scale c
  have hd : Dual (fun x => c*density v x) (fun w => c*hat v w) := by
    refine ⟨hk.toPair,fun x => mul_nonneg hc.le (density_nn h x),
      fun w => mul_nonneg hc.le (hat_nn a w),?_,hk.finite⟩
    rw [integral_const_mul,density_mass]
    exact inv_mul_cancel₀ (by exact_mod_cast hm.ne')
  have ht := (hd.rescaled (by norm_num : (0:ℝ) < 32)).upper
  rw [rescaled_cost _ (by norm_num : (0:ℝ) < 32),moment_mul,density_origin,density_moment] at ht
  exact ht

def certifiedUpper : ℝ := 2233989236298002047235171/711111117360708112620500

theorem upper : dStar ≤ certifiedUpper ∧ certifiedUpper < 3.1415474 ∧
    3.1415474 < π ∧ 0.000045317 < π-dStar := by
  obtain ⟨ha,hb,hc,hd⟩ := data
  have hp : ∀ a ∈ corr vector, 0 ≤ a := by
    intro a h
    have he := List.all_eq_true.mp ha a h
    simp only [decide_eq_true_eq] at he
    linarith
  have hh := spline_bound vector hp (by rw [hb];norm_num)
  rw [hb,hc,hd] at hh
  have hu : dStar ≤ certifiedUpper := by
    apply hh.trans
    norm_num [certifiedUpper]
  refine ⟨hu,by norm_num [certifiedUpper],by linarith [pi_gt_d20],?_⟩
  unfold certifiedUpper at hu
  linarith [pi_gt_d20]

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line.Wilson
