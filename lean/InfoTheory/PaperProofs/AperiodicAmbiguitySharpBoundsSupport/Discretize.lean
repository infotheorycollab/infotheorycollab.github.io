module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Growing
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.Floor

/-! Continuum transfer by integrating over cells. Omitting the terminal partial
cell avoids an enlarged diagonal penalty. Dominated convergence handles the
omission even for unbounded nonnegative L² representatives. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open MeasureTheory Filter Finset
open scoped Topology

abbrev law (α : ℝ) := volume.restrict (Set.Ico 0 α)

structure Weight (α : ℝ) where
  w : ℝ → ℝ
  nonneg : ∀ x, 0 ≤ w x
  integrable : Integrable w (law α)
  sqInt : Integrable (fun x => w x ^ 2) (law α)
  mass : 0 < ∫ x, w x ∂law α

variable {α : ℝ}

def energyW (w : Weight α) := ∫ x, w.w x ^ 2 ∂law α

def J (w : Weight α) (p : ℕ) :=
  ∫ z : ℝ × ℝ, w.w z.1 * w.w z.2 * (1 - |z.1-z.2|)^p ∂(law α).prod (law α)

def cell (n i : ℕ) : Set ℝ := {x | ⌊x * n⌋₊ = i}

theorem cell_meas (n i : ℕ) : MeasurableSet (cell n i) :=
  measurableSet_eq_fun (measurable_id.mul_const (n : ℝ) |>.nat_floor) measurable_const

def part (w : Weight α) (n i : ℕ) := (cell n i).indicator w.w

def massAt (w : Weight α) (n : ℕ) (i : Fin ⌊α*n⌋₊) := ∫ x, part w n i.val x ∂law α

theorem part_nonneg (w : Weight α) (n i : ℕ) (x : ℝ) : 0 ≤ part w n i x :=
  Set.indicator_nonneg (fun _ _ => w.nonneg _) _

theorem mass_nonneg (w : Weight α) (n : ℕ) (i : Fin ⌊α*n⌋₊) : 0 ≤ massAt w n i :=
  integral_nonneg (part_nonneg w n i.val)

theorem part_integrable (w : Weight α) (n i : ℕ) : Integrable (part w n i) (law α) :=
  w.integrable.indicator (cell_meas n i)

theorem area (n i : ℕ) (hn : 0 < (n : ℝ)) :
    (law α).real (cell n i) ≤ 1/(n : ℝ) := by
  rw [measureReal_restrict_apply (cell_meas _ _)]
  have h : cell n i ∩ Set.Ico 0 α ⊆ Set.Ico ((i : ℝ)/n) ((i+1 : ℝ)/n) := by
    rintro x ⟨hx,hx',_⟩
    change ⌊x*n⌋₊ = i at hx
    subst i
    exact ⟨(div_le_iff₀ hn).mpr (Nat.floor_le (mul_nonneg hx' hn.le)),
      (lt_div_iff₀ hn).mpr (Nat.lt_floor_add_one _)⟩
  apply le_trans (measureReal_mono h (by simp [Real.volume_Ico]))
  rw [Real.volume_real_Ico, ← sub_div, add_sub_cancel_left, max_eq_left (by positivity)]

theorem cell_energy (w : Weight α) (n : ℕ) (hn : 0 < (n : ℝ)) (i : Fin ⌊α*n⌋₊) :
    n * massAt w n i ^ 2 ≤ ∫ x, (cell n i.val).indicator (fun y => w.w y ^ 2) x ∂law α := by
  let c := (n : ℝ) * massAt w n i
  have hi := (integrable_const (μ := law α) (c^2)).indicator (cell_meas n i.val)
  have hs := w.sqInt.indicator (cell_meas n i.val)
  have h := integral_mono ((part_integrable w n i.val).const_mul (2*c)) (hs.add hi) (by
    intro x
    simp only [Pi.add_apply, part, Set.indicator]
    split <;> nlinarith [sq_nonneg (w.w x-c)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add hs hi, integral_indicator_const _ (cell_meas _ _),
    smul_eq_mul] at h
  have hb := mul_le_mul_of_nonneg_right (area (α := α) n i.val hn) (sq_nonneg c)
  rw [show 1/(n : ℝ)*c^2 = n*massAt w n i^2 by unfold c; field_simp] at hb
  unfold c at h hb
  unfold massAt at *
  linarith only [h,hb]

theorem energy_bound (w : Weight α) (n : ℕ) (hn : 0 < (n : ℝ)) :
    n * squares (massAt w n) ≤ energyW w := by
  rw [squares, mul_sum]
  apply (sum_le_sum fun i _ => cell_energy w n hn i).trans
  rw [← integral_finsetSum _ (fun i _ => w.sqInt.indicator (cell_meas n i.val))]
  refine integral_mono (integrable_finsetSum _ (fun i _ => w.sqInt.indicator
    (cell_meas n i.val))) w.sqInt fun x => ?_
  by_cases h : ⌊x*n⌋₊ < ⌊α*n⌋₊
  · rw [sum_eq_single_of_mem (⟨⌊x*n⌋₊,h⟩ : Fin ⌊α*n⌋₊) (mem_univ _)]
    · simp [cell]
    · intro i _ hi
      exact Set.indicator_of_notMem (fun he => hi (Fin.ext (Eq.symm he))) _
  · rw [sum_eq_zero]
    · exact sq_nonneg _
    · intro i _
      exact Set.indicator_of_notMem (fun he : x ∈ cell n i.val => h (lt_of_eq_of_lt he i.isLt)) _

def approx (w : Weight α) (n p d : ℕ) (z : ℝ × ℝ) :=
  ∑ i : Fin ⌊α*n⌋₊, ∑ j : Fin ⌊α*n⌋₊, part w n i.val z.1 * part w n j.val z.2 *
    (((overlap n i j - d : ℕ) : ℝ)/n)^p

theorem approx_int (w : Weight α) (n p d : ℕ) :
    Integrable (approx w n p d) ((law α).prod (law α)) := by
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((part_integrable w n i.val).mul_prod (part_integrable w n j.val)).mul_const _

theorem collapse (w : Weight α) (n p d : ℕ) (z : ℝ × ℝ) :
    approx w n p d z =
    if ⌊z.1*n⌋₊ < ⌊α*n⌋₊ ∧ ⌊z.2*n⌋₊ < ⌊α*n⌋₊ then
      w.w z.1 * w.w z.2 *
      (((n - ((⌊z.1*n⌋₊ : ℤ) - ⌊z.2*n⌋₊).natAbs - d : ℕ) : ℝ) / n)^p
    else 0 := by
  unfold approx
  by_cases h : ⌊z.1*n⌋₊ < ⌊α*n⌋₊ ∧ ⌊z.2*n⌋₊ < ⌊α*n⌋₊
  · rw [ite_eq_left h, sum_eq_single_of_mem (⟨_,h.1⟩ : Fin ⌊α*n⌋₊) (mem_univ _)]
    · rw [sum_eq_single_of_mem (⟨_,h.2⟩ : Fin ⌊α*n⌋₊) (mem_univ _)]
      · simp [part, cell, overlap]
      · intro j _ hj
        have hh : z.2 ∉ cell n j.val := fun he => hj (Fin.ext (Eq.symm he))
        simp [part, hh]
    · intro i _ hi
      have hh : z.1 ∉ cell n i.val := fun he => hi (Fin.ext (Eq.symm he))
      simp [part, hh]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases hx : z.1 ∈ cell n i.val
    · have hy : z.2 ∉ cell n j.val := fun he =>
        h ⟨lt_of_eq_of_lt hx i.isLt,lt_of_eq_of_lt he j.isLt⟩
      simp [part, hy]
    · simp [part, hx]

theorem approx_formula (w : Weight α) (n p d : ℕ) :
    (∫ z, approx w n p d z ∂(law α).prod (law α)) =
      weighted (massAt w n) n (fun m => (((m-d : ℕ) : ℝ)/n)^p) := by
  have hi (i j : Fin ⌊α*n⌋₊) := ((part_integrable w n i.val).mul_prod
    (part_integrable w n j.val)).mul_const ((((overlap n i j - d : ℕ) : ℝ)/n)^p)
  unfold approx weighted
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact sum_congr rfl fun j _ => by rw [integral_mul_const, integral_prod_mul]; rfl

theorem ae_pair (α : ℝ) : ∀ᵐ z : ℝ × ℝ ∂(law α).prod (law α),
    z.1 ∈ Set.Ico 0 α ∧ z.2 ∈ Set.Ico 0 α :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ico)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ico))

theorem clipped_limit (d : ℕ) {x y : ℝ} (hx : x ∈ Set.Ico 0 α) (hy : y ∈ Set.Ico 0 α)
    (ha : α ≤ 1) :
    Tendsto (fun n : ℕ =>
      (((n - ((⌊x*n⌋₊ : ℤ) - ⌊y*n⌋₊).natAbs - d : ℕ) : ℝ)/n)) atTop (𝓝 (1-|x-y|)) := by
  have hx' := (tendsto_nat_floor_mul_div_atTop hx.1).comp tendsto_natCast_atTop_atTop
  have hy' := (tendsto_nat_floor_mul_div_atTop hy.1).comp tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n : ℕ => (d : ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hx'.sub hy').abs).sub hd
  rw [sub_zero] at ht
  have hp : 0 < 1 - |x-y| := by
    rw [sub_pos, abs_lt]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  apply ht.congr'
  filter_upwards [ht.eventually (lt_mem_nhds hp), eventually_ge_atTop 1] with n h hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let a := ((⌊x*n⌋₊ : ℤ) - ⌊y*n⌋₊).natAbs
  have he : |(⌊x*n⌋₊ : ℝ)/n - (⌊y*n⌋₊ : ℝ)/n| = (a : ℝ)/n := by
    rw [← sub_div, abs_div, abs_of_pos hn']
    simp [a]
  simp only [Function.comp_apply, he] at h ⊢
  have h' : a+d ≤ n := by
    field_simp at h
    exact_mod_cast (show (a : ℝ)+d ≤ n by linarith)
  change _ = ((n-a-d : ℕ) : ℝ) / n
  rw [Nat.cast_sub (by omega : d ≤ n-a), Nat.cast_sub (by omega : a ≤ n)]
  field_simp

theorem eventually_slot {x : ℝ} (hx : x ∈ Set.Ico 0 α) :
    ∀ᶠ n : ℕ in atTop, ⌊x*n⌋₊ < ⌊α*n⌋₊ := by
  have h₁ := (tendsto_nat_floor_mul_div_atTop hx.1).comp tendsto_natCast_atTop_atTop
  have h₂ := (tendsto_nat_floor_mul_div_atTop (hx.1.trans hx.2.le)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h₁.eventually_lt h₂ hx.2, eventually_ge_atTop 1] with n h hn
  simpa only [Function.comp_apply, div_lt_div_iff_of_pos_right (show 0 < (n : ℝ) by positivity),
    Nat.cast_lt] using h

theorem approx_limit (w : Weight α) (p d : ℕ) (ha : α ≤ 1) :
    Tendsto (fun n : ℕ => weighted (massAt w n) n (fun m => (((m-d : ℕ) : ℝ)/n)^p))
      atTop (𝓝 (J w p)) := by
  simp_rw [← approx_formula]
  apply tendsto_integral_of_dominated_convergence (fun z : ℝ × ℝ => w.w z.1 * w.w z.2)
    (fun n => (approx_int w n p d).aestronglyMeasurable) (w.integrable.mul_prod w.integrable)
  · intro n
    apply Eventually.of_forall
    intro z
    have hp := mul_nonneg (w.nonneg z.1) (w.nonneg z.2)
    rw [collapse]
    split
    · have hb (a : ℕ) (h : a ≤ n) : (a : ℝ) / n ≤ 1 := by
        by_cases hn : n = 0
        · simp [hn]
        exact (div_le_one (by positivity : 0 < (n : ℝ))).mpr (by exact_mod_cast h)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right hp (pow_le_one₀ (by positivity) (hb _ (by omega)))
    · simpa using hp
  · filter_upwards [ae_pair α] with z h
    apply ((tendsto_const_nhds (x := w.w z.1 * w.w z.2)).mul
      ((clipped_limit d h.1 h.2 ha).pow p)).congr'
    filter_upwards [eventually_slot h.1, eventually_slot h.2] with n h₁ h₂
    rw [collapse, ite_eq_left ⟨h₁,h₂⟩]

theorem kernel_pos (ha : α ≤ 1) :
    ∀ᵐ z : ℝ × ℝ ∂(law α).prod (law α), 0 < 1 - |z.1-z.2| := by
  filter_upwards [ae_pair α] with z h
  rw [sub_pos, abs_lt]
  constructor <;> linarith [h.1.1,h.1.2,h.2.1,h.2.2]

theorem kernel_int (w : Weight α) (p : ℕ) (ha : α ≤ 1) :
    Integrable (fun z : ℝ × ℝ => w.w z.1 * w.w z.2 * (1 - |z.1-z.2|)^p)
      ((law α).prod (law α)) := by
  have hi := w.integrable.mul_prod w.integrable
  apply hi.mono' (hi.aestronglyMeasurable.mul
    (show Continuous (fun z : ℝ × ℝ => (1 - |z.1-z.2|)^p) by fun_prop).aestronglyMeasurable)
  filter_upwards [kernel_pos ha] with z hz
  have h := mul_nonneg (w.nonneg z.1) (w.nonneg z.2)
  simp only [Pi.mul_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h (pow_nonneg hz.le p))]
  exact mul_le_of_le_one_right h (pow_le_one₀ hz.le (sub_le_self _ (abs_nonneg _)))

theorem J_pos (w : Weight α) (p : ℕ) (ha : α ≤ 1) : 0 < J w p := by
  have hp : 0 ≤ᵐ[(law α).prod (law α)]
      fun z : ℝ × ℝ => w.w z.1 * w.w z.2 * (1 - |z.1-z.2|)^p := by
    filter_upwards [kernel_pos ha] with z h
    exact mul_nonneg (mul_nonneg (w.nonneg _) (w.nonneg _)) (pow_nonneg h.le _)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hp) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hp (kernel_int w p ha)).mp he.symm
  have hz' : (fun z : ℝ × ℝ => w.w z.1 * w.w z.2) =ᵐ[(law α).prod (law α)] 0 := by
    filter_upwards [hz,kernel_pos ha] with z h h'
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ h'.ne')
  have hh := integral_congr_ae hz'
  rw [integral_prod_mul] at hh
  exact (mul_pos w.mass w.mass).ne' (by simpa using hh)

theorem J_le (w : Weight α) (p : ℕ) (hp : 1 ≤ p) (ha : α ≤ 1) : J w p ≤ J w 1 := by
  apply integral_mono_ae (kernel_int w p ha) (kernel_int w 1 ha)
  filter_upwards [kernel_pos ha] with z h
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h.le
    (sub_le_self _ (abs_nonneg _)) hp) (mul_nonneg (w.nonneg _) (w.nonneg _))

def functional (r : ℕ) (c : ℝ) (w : Weight α) :=
  (r.factorial * J w r - c⁻¹ * energyW w) / J w 1

def variational (r : ℕ) (c α : ℝ) := ⨆ w : Weight α, functional r c w

theorem functional_bdd (ha : α ≤ 1) {r : ℕ} (hr : 1 ≤ r) {c : ℝ} (hc : 0 < c) :
    BddAbove (Set.range (fun w : Weight α => functional r c w)) := by
  refine ⟨(r.factorial : ℝ), ?_⟩
  rintro _ ⟨w,rfl⟩
  apply (div_le_iff₀ (J_pos w _ ha)).mpr
  exact (sub_le_self _ (mul_nonneg (inv_nonneg.mpr hc.le)
    (integral_nonneg fun _ => sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (J_le w _ hr ha) (Nat.cast_nonneg _))

theorem weight_exists (h : 0 < α) : Nonempty (Weight α) := by
  refine ⟨⟨fun _ => 1, fun _ => zero_le_one, integrable_const _, integrable_const _, ?_⟩⟩
  simpa [law, Real.volume_real_Ico, h.le] using h

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
