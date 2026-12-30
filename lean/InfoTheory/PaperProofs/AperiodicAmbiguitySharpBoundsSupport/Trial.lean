module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Fold
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Roots

/-! Centered eigenfunctions and compact windows in the actual variational
problem, including the exact inequality for every competing weight. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
open Real MeasureTheory Set

variable {α β b u v c : ℝ} {f : ℝ → ℝ}

theorem weight_adm (w : Weight α) : Admissible α w.w := by
  exact ⟨by rw [cm_eq];exact w.integrable,by rw [cm_eq];exact w.sqInt⟩

theorem full_eq (ha : α ≤ 1) (b : ℝ) (w : Weight α) :
    form α (fullK b) w.w w.w = 2*J w 2 - (4-b)*J w 1 := by
  rw [(full_kernel b).form_eq (weight_adm w).int (weight_adm w).int,cm_eq,J,J,
    ← integral_const_mul,← integral_const_mul,← integral_sub
      ((kernel_int w 2 ha).const_mul _) ((kernel_int w 1 ha).const_mul _)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [fullK,pow_one]
  rw [← sq_abs (z.1-z.2)]
  ring

theorem norm2_weight (w : Weight α) : norm2 α w.w = energyW w := by rw [norm2,cm_eq];rfl

theorem variational_upper (ha : 0 < α) (ha' : α ≤ 1) (_hc : 0 < c) {m n : ℝ} {g p : Fn}
    (he : Top (α/2) (evenK b) m g) (ho : Top (α/2) (oddK b) n p)
    (hle : n ≤ m) (hmc : m ≤ c⁻¹) : variational 2 c α ≤ 4-b := by
  have := weight_exists ha
  apply ciSup_le
  intro w
  have hh := (full_upper ha (weight_adm w) he ho hle).trans
    (mul_le_mul_of_nonneg_right hmc (integral_nonneg fun _ => sq_nonneg _))
  rw [full_eq ha',norm2_weight] at hh
  rw [functional,div_le_iff₀ (J_pos w 1 ha')]
  norm_num [Nat.factorial]
  linarith

def mirror (α : ℝ) (g : Fn) (x : ℝ) := g |x-α/2|

theorem mirror_plus {x : ℝ} (hx : 0 ≤ x) (α : ℝ) (g : Fn) :
    plus α (mirror α g) x = 2*g x ∧ minus α (mirror α g) x = 0 := by
  simp [plus,minus,mirror,show α/2-x-α/2 = -x by ring,abs_of_nonneg hx,two_mul]

theorem mirror_eigen (ha : 0 < α) {m : ℝ} (hf : Continuous f)
    (he : Eigen (α/2) (evenK b) m f) :
    Eigen α (fullK b) m (mirror α f) := by
  have hg : Admissible α (mirror α f) := continuous_adm (by unfold mirror;fun_prop)
  have hs (x) (hx : x ∈ Icc 0 (α/2)) :
      op α (fullK b) (mirror α f) (α/2+x) = m*f x ∧
      op α (fullK b) (mirror α f) (α/2-x) = m*f x := by
    have hp : op (α/2) (evenK b) (plus α (mirror α f)) x = 2*(m*f x) := by
      rw [← he x hx,op,op,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [(mirror_plus hy.1 _ _).1,mul_assoc]
    have hm : op (α/2) (oddK b) (minus α (mirror α f)) x = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      simp only [(mirror_plus hy.1 _ _).2,zero_mul,Pi.zero_apply]
    obtain ⟨h₁,h₂⟩ := parity_op ha hg b hx.1
    rw [h₁,plus] at hp
    rw [h₂,minus] at hm
    constructor <;> linarith
  intro x hx
  conv_rhs => unfold mirror
  by_cases h : α/2 ≤ x
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    simpa only [add_sub_cancel] using (hs (x-α/2) ⟨by linarith,by linarith [hx.2]⟩).1
  rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)),neg_sub]
  simpa only [sub_sub_cancel] using (hs (α/2-x) ⟨by linarith,by linarith [hx.1]⟩).2

theorem mirror_mass (ha : 0 < α) (hf : Continuous f) :
    (∫ x, mirror α f x ∂cm α) = 2*(∫ x, f x ∂cm (α/2)) := by
  rw [(slices ha (continuous_adm (h := α)
    (show Continuous (mirror α f) by unfold mirror;fun_prop)).int).2.2,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact (mirror_plus hx.1 _ _).1

theorem window_integral (h : β ≤ α) (f : Fn) :
    (∫ x, (Icc 0 β).indicator f x ∂cm α) = ∫ x, f x ∂cm β := by
  rw [integral_indicator measurableSet_Icc]
  unfold cm
  rw [Measure.restrict_restrict measurableSet_Icc,
    inter_eq_self_of_subset_left (Icc_subset_Icc_right h)]

theorem window_square (h : β ≤ α) (f : Fn) :
    norm2 α ((Icc 0 β).indicator f) = norm2 β f := by
  have hh (x) : ((Icc 0 β).indicator f x)^2 = (Icc 0 β).indicator (fun y => f y^2) x :=
    by by_cases hx : x ∈ Icc 0 β <;> simp [indicator,hx]
  simp only [norm2,hh,window_integral h]

theorem window_form (h : β ≤ α) (f : Fn) (k : Ker) :
    form α k ((Icc 0 β).indicator f) ((Icc 0 β).indicator f) = form β k f f := by
  have ho (x) : op α k ((Icc 0 β).indicator f) x = op β k f x := by
    unfold op
    rw [← window_integral h]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by by_cases hy : y ∈ Icc 0 β <;> simp [indicator,hy]
  unfold form
  rw [← window_integral h]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by by_cases hx : x ∈ Icc 0 β <;> simp [indicator,hx,ho]

def window (h : β ≤ α) (hf : Continuous f) (hp : ∀ x ∈ Icc 0 β, 0 ≤ f x)
    (hm : 0 < ∫ x, f x ∂cm β) : Weight α where
  w := (Icc 0 β).indicator f
  nonneg x := indicator_nonneg hp _
  integrable := by
    rw [← cm_eq]
    exact (continuous_adm hf).int.indicator measurableSet_Icc
  sqInt := by
    rw [← cm_eq]
    apply ((continuous_adm hf).sq.indicator (show MeasurableSet (Icc 0 β) from measurableSet_Icc)).congr
    exact ae_of_all _ fun y => by by_cases hy : y ∈ Icc 0 β <;> simp [indicator,hy]
  mass := by rw [← cm_eq,window_integral h];exact hm

theorem trial (ha' : α ≤ 1) (h : β ≤ α) (hc : 0 < c)
    (hf : Continuous f) (hp : ∀ x ∈ Icc 0 β, 0 ≤ f x)
    (hm : 0 < ∫ x, f x ∂cm β) {m : ℝ} (he : Eigen β (fullK b) m f) :
    (c⁻¹ ≤ m → 4-b ≤ variational 2 c α) ∧ (c⁻¹ < m → 4-b < variational 2 c α) := by
  let w := window h hf hp hm
  have hh : form α (fullK b) w.w w.w = m*norm2 α w.w := by
    change form α _ ((Icc 0 β).indicator f) ((Icc 0 β).indicator f) = m*norm2 α ((Icc 0 β).indicator f)
    rw [window_form h,window_square h,he.exact]
  rw [full_eq ha',norm2_weight] at hh
  have hy : 0 < energyW w := by
    rw [← norm2_weight]
    exact norm2_pos (weight_adm w) (by rw [cm_eq];exact w.mass)
  have hs : functional 2 c w ≤ variational 2 c α :=
    le_ciSup (functional_bdd ha' (by decide : 1 ≤ 2) hc) w
  constructor
  · intro hm'
    apply le_trans _ hs
    rw [functional,le_div_iff₀ (J_pos w 1 ha')]
    norm_num [Nat.factorial]
    linarith [mul_le_mul_of_nonneg_right hm' hy.le]
  intro hm'
  apply lt_of_lt_of_le _ hs
  rw [functional,lt_div_iff₀ (J_pos w 1 ha')]
  norm_num [Nat.factorial]
  linarith [mul_lt_mul_of_pos_right hm' hy]

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
