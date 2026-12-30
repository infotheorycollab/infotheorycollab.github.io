module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Attain
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Separation
/-! # Finite superpositions of symmetric translated tents -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Complex Real Finset
open scoped Topology FourierTransform ComplexConjugate
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line

structure Kernel (f F : ℝ → ℝ) : Prop extends Pair f F where
  supp : HasCompactSupport f
  hat : Integrable F

def profile (a y x : ℝ) := (1/2:ℝ)*(tent a (x-y) + tent a (x-(-y)))
def harmonic (a y w : ℝ) := Real.cos (-2*π*y*w) * spec (box a) w ^ 2
variable {f F g G : ℝ → ℝ} {a : ℝ}

theorem raw_add (hf : Integrable f) (hg : Integrable g) :
    𝓕 (cm (fun x => f x + g x)) = fun w => 𝓕 (cm f) w + 𝓕 (cm g) w := by
  funext w
  rw [Real.fourier_eq,Real.fourier_eq,Real.fourier_eq,
    ← integral_add ((Real.fourierIntegral_convergent_iff w).mpr (cInt hf))
      ((Real.fourierIntegral_convergent_iff w).mpr (cInt hg))]
  simp only [cm,ofReal_add,smul_add]

theorem raw_scale (c : ℝ) (f : ℝ → ℝ) :
    𝓕 (cm (fun x => c*f x)) = fun w => (c:ℂ) * 𝓕 (cm f) w := by
  funext w
  rw [Real.fourier_eq,Real.fourier_eq,← integral_const_mul]
  simp only [cm,ofReal_mul,Circle.smul_def,smul_eq_mul,mul_left_comm]

theorem Kernel.add (hf : Kernel f F) (hg : Kernel g G) :
    Kernel (fun x => f x + g x) (fun y => F y + G y) where
  cont := hf.cont.add hg.cont
  even x := by rw [hf.even,hg.even]
  vanish := vanish_compact (hf.supp.add hg.supp)
  int := hf.int.add hg.int
  ft := by rw [raw_add hf.int hg.int,hf.ft,hg.ft];funext x;simp [cm]
  supp := hf.supp.add hg.supp
  hat := hf.hat.add hg.hat

theorem Kernel.scale (hf : Kernel f F) (c : ℝ) :
    Kernel (fun x => c*f x) (fun y => c*F y) where
  cont := continuous_const.mul hf.cont
  even x := by rw [hf.even]
  vanish := vanish_compact (HasCompactSupport.mul_left (f := fun _ => c) hf.supp)
  int := hf.int.const_mul c
  ft := by rw [raw_scale,hf.ft];funext x;simp [cm]
  supp := HasCompactSupport.mul_left (f := fun _ => c) hf.supp
  hat := hf.hat.const_mul c

theorem kernel_sum {ι : Type} (S : Finset ι) {f F : ι → ℝ → ℝ}
    (h : ∀ i, Kernel (f i) (F i)) :
    Kernel (fun x => ∑ i ∈ S, f i x) (fun y => ∑ i ∈ S, F i y) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨⟨continuous_const,tendsto_const_nhds,fun _ => rfl,integrable_zero _ _ _,
      by funext x; simp [cm,Real.fourier_eq]⟩,by simp [HasCompactSupport],integrable_zero _ _ _⟩
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

theorem shift_compact (a y : ℝ) : HasCompactSupport (fun x => tent a (x-y)) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := y-a) (b := y+a))
  intro x hx
  change max (a - |x-y|) 0 ≠ 0 at hx
  have h := lt_of_not_ge (mt max_eq_right hx)
  have hh := abs_lt.mp (sub_pos.mp h)
  exact ⟨by linarith,by linarith⟩

theorem phase_sym (y w : ℝ) :
    (1/2:ℂ)*(phase y w + phase (-y) w) = (Real.cos (-2*π*y*w):ℂ) := by
  have h : phase (-y) w = conj (phase y w) := by
    simp only [phase,← exp_conj, map_mul,conj_ofReal,conj_I]
    rw [mul_neg,mul_neg,neg_mul,ofReal_neg,neg_mul]
  rw [h,Complex.add_conj,phase,Complex.exp_ofReal_mul_I_re]
  push_cast; ring

theorem profile_kernel (a y : ℝ) : Kernel (profile a y) (harmonic a y) := by
  have hc : Continuous (profile a y) :=
    continuous_const.mul (((tent_cont a).comp (continuous_id.sub continuous_const)).add
      ((tent_cont a).comp (continuous_id.sub continuous_const)))
  have hs : HasCompactSupport (profile a y) := HasCompactSupport.mul_left (f := fun _ => 1/2)
    ((shift_compact a y).add (shift_compact a (-y)))
  refine ⟨⟨hc,vanish_compact hs,?_,hc.integrable_of_hasCompactSupport hs,?_⟩,hs,?_⟩
  · intro x
    simp only [profile,show -x-y = -(x-(-y)) by ring,show -x-(-y) = -(x-y) by ring,
      (tent_pair a).even,add_comm]
  · funext w
    unfold profile
    rw [raw_scale,raw_add ((tent_pair a).int.comp_sub_right y)
      ((tent_pair a).int.comp_sub_right (-y))]
    dsimp only
    rw [ft_shift (tent a) y w,ft_shift (tent a) (-y) w,(tent_pair a).ft,← add_mul,
      ← mul_assoc,ofReal_div,ofReal_one,ofReal_ofNat,phase_sym]
    simp [cm,harmonic]
  · exact (tent_int a).bdd_mul (c := 1) (by fun_prop)
      (ae_of_all _ fun w => Real.abs_cos_le_one _)

theorem profile_pos (a y x : ℝ) : 0 ≤ profile a y x :=
  mul_nonneg (by norm_num) (add_nonneg (tent_pos _ _) (tent_pos _ _))

theorem profile_zero (a y : ℝ) : profile a y 0 = max (a-|y|) 0 := by
  simp only [profile,tent,zero_sub,abs_neg]
  ring

theorem profile_mass (ha : 0 ≤ a) (y : ℝ) : (∫ x, profile a y x) = a^2 := by
  unfold profile
  rw [integral_const_mul,integral_add ((tent_pair a).int.comp_sub_right y)
    ((tent_pair a).int.comp_sub_right (-y)),integral_sub_right_eq_self,
    integral_sub_right_eq_self,tent_area ha]
  ring

theorem shift_integrable (a y : ℝ) : Integrable (fun x => |x+y| * tent a x) :=
  ((continuous_id.add continuous_const).abs.mul (tent_cont a)).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_left (f := fun x => |x+y|) (tent_compact a))

theorem shift_abs (a y : ℝ) :
    (∫ x, |x| * tent a (x-y)) = ∫ x, |x+y| * tent a x := by
  rw [← integral_add_right_eq_self (fun x => |x| * tent a (x-y)) y]
  simp

theorem profile_moment (ha : 0 ≤ a) (y : ℝ) : moment (profile a y) ≤ max a |y| * a^2 := by
  have hi (t : ℝ) : Integrable (fun x => |x| * tent a (x-t)) :=
    moment_compact ((tent_cont a).comp (continuous_id.sub continuous_const)) (shift_compact _ _)
  have he (x : ℝ) : |x| * profile a y x =
      1/2 * (|x| * tent a (x-y) + |x| * tent a (x-(-y))) := by unfold profile; ring
  unfold moment
  simp only [he]
  rw [integral_const_mul,integral_add (hi _) (hi _),shift_abs,shift_abs,
    ← integral_add (shift_integrable a y) (shift_integrable a (-y)),
    ← integral_const_mul,← tent_area ha,← integral_const_mul]
  apply integral_mono (((shift_integrable a y).add (shift_integrable a (-y))).const_mul _)
    ((tent_pair a).int.const_mul _)
  intro x
  dsimp
  by_cases hx : a ≤ |x|
  · simp [tent,max_eq_right (sub_nonpos.mpr hx)]
  rw [← add_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (tent_pos a x)
  have h1 := (not_le.mp hx).trans_le (le_max_left a |y|)
  have h2 := le_max_right a |y|
  have h3 := abs_lt.mp h1
  have h4 := abs_le.mp h2
  rw [abs_eq_max_neg,abs_eq_max_neg]
  generalize max a |y| = R at *
  simp only [max_def]
  split_ifs <;> linarith

variable {m : ℕ}
def lag (a : ℝ) (i j : Fin m) := a*((i.val:ℝ)-j.val)
def mix (a : ℝ) (Y : Fin m → Fin m → ℝ) (x : ℝ) :=
  ∑ i, ∑ j, Y i j * profile a (lag a i j) x
def trigon (a : ℝ) (Y : Fin m → Fin m → ℝ) (w : ℝ) :=
  ∑ i, ∑ j, Y i j * harmonic a (lag a i j) w

theorem mix_kernel (a : ℝ) (Y : Fin m → Fin m → ℝ) :
    Kernel (mix a Y) (trigon a Y) :=
  kernel_sum univ fun i => kernel_sum univ fun j => (profile_kernel a _).scale (Y i j)

theorem mix_mass (ha : 0 ≤ a) (Y : Fin m → Fin m → ℝ) :
    (∫ x, mix a Y x) = (∑ i, ∑ j, Y i j) * a^2 := by
  have hi (i j : Fin m) := (profile_kernel a (lag a i j)).int.const_mul (Y i j)
  unfold mix
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),sum_mul]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j),sum_mul]
  simp only [integral_const_mul,profile_mass ha]

theorem mix_moment (a : ℝ) (Y : Fin m → Fin m → ℝ) :
    moment (mix a Y) = ∑ i, ∑ j, Y i j * moment (profile a (lag a i j)) := by
  have hi (i j : Fin m) : Integrable (fun x => |x| * (Y i j * profile a (lag a i j) x)) :=
    moment_compact ((profile_kernel _ _).scale _).cont ((profile_kernel _ _).scale _).supp
  unfold mix moment
  simp only [mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  apply sum_congr rfl
  intro j _
  rw [← integral_const_mul]
  simp only [mul_left_comm]

theorem trigon_pos {Y : Fin m → Fin m → ℝ}
    (h : ∀ z : Fin m → ℝ, 0 ≤ ∑ i, ∑ j, Y i j * (z i * z j)) (a w : ℝ) :
    0 ≤ trigon a Y w := by
  let θ (i : Fin m) := -2*π*a*(i.val:ℝ)*w
  have he (i j : Fin m) : -2*π*lag a i j*w = θ i - θ j := by unfold lag θ; ring
  have hh := mul_nonneg (add_nonneg (h (fun i => Real.cos (θ i)))
    (h (fun i => Real.sin (θ i)))) (sq_nonneg (spec (box a) w))
  simp only [trigon,harmonic,he,Real.cos_sub]; simpa only [mul_add,sum_add_distrib,add_mul,
    sum_mul,mul_assoc] using hh
