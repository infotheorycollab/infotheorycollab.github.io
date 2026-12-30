module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Transfer
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Uniform windows, the two cubic crossover tests, and the high-density limit. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open MeasureTheory Filter
open scoped Topology

variable {α b c : ℝ}

theorem cell_length (hb : 0 < b) (h : b ≤ α) :
    (law α).real (Set.Ico 0 b) = b := by
  rw [measureReal_restrict_apply measurableSet_Ico, Set.inter_eq_self_of_subset_left
    (Set.Ico_subset_Ico_right h), Real.volume_real_Ico_of_le hb.le, sub_zero]

theorem square_indicator (b : ℝ) :
    (fun x => ((Set.Ico 0 b).indicator (fun _ => (1 : ℝ)) x)^2) =
      (Set.Ico 0 b).indicator (fun _ => 1) := by
  ext x
  by_cases h : x ∈ Set.Ico 0 b <;> simp [Set.indicator, h]

def uniformWeight (hb : 0 < b) (h : b ≤ α) : Weight α where
  w := (Set.Ico 0 b).indicator (fun _ => (1 : ℝ))
  nonneg x := by by_cases hx : x ∈ Set.Ico 0 b <;> simp [Set.indicator, hx]
  integrable := (integrable_const (μ := law α) (1 : ℝ)).indicator (show MeasurableSet (Set.Ico 0 b) from measurableSet_Ico)
  sqInt := by
    rw [square_indicator]
    exact (integrable_const (μ := law α) (1 : ℝ)).indicator (show MeasurableSet (Set.Ico 0 b) from measurableSet_Ico)
  mass := by
    rw [integral_indicator_const _ (show MeasurableSet (Set.Ico 0 b) from measurableSet_Ico),
      cell_length hb h, smul_eq_mul, mul_one]
    exact hb

theorem uniform_energy (hb : 0 < b) (h : b ≤ α) : energyW (uniformWeight hb h) = b := by
  unfold energyW
  change (∫ x, ((Set.Ico 0 b).indicator (fun _ => (1 : ℝ)) x)^2 ∂law α) = b
  rw [square_indicator, integral_indicator_const _ measurableSet_Ico, cell_length hb h, smul_eq_mul, mul_one]

theorem inner_window (p : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 b) :
    (∫ y in (0 : ℝ)..b, (1 - |x-y|)^p) =
      (2 - (1-x)^(p+1) - (1-b+x)^(p+1)) / (p+1 : ℝ) := by
  have hc : Continuous (fun y => (1 - |x-y|)^p) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 x) (hc.intervalIntegrable x b)]
  have hl : (∫ y in (0 : ℝ)..x, (1 - |x-y|)^p) = ∫ y in (0 : ℝ)..x, (1-x+y)^p := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hx.1]
    intro y hy
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr hy.2), sub_sub_eq_add_sub, add_sub_right_comm]
  have hr : (∫ y in x..b, (1 - |x-y|)^p) = ∫ y in x..b, (1+x-y)^p := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hx.2]
    intro y hy
    dsimp only
    rw [abs_of_nonpos (sub_nonpos.mpr hy.1), sub_neg_eq_add, ← add_sub_assoc]
  rw [hl, hr, intervalIntegral.integral_comp_add_left (fun y => y^p),
    intervalIntegral.integral_comp_sub_left (fun y => y^p), integral_pow, integral_pow,
    add_sub_cancel_right, sub_add_cancel, add_zero, add_sub_right_comm]
  ring

theorem J_uniform (p : ℕ) (hb : 0 < b) (h : b ≤ α) :
    J (uniformWeight hb h) p =
      (2*b + 2*((1-b)^(p+2)-1)/(p+2 : ℝ))/(p+1 : ℝ) := by
  let U := Set.Ico 0 b
  let F := fun z : ℝ × ℝ => (1 - |z.1-z.2|)^p
  have hU : MeasurableSet U := measurableSet_Ico
  have he : J (uniformWeight hb h) p = ∫ z, F z ∂(law b).prod (law b) := by
    have he' : (law b) = (law α).restrict U := by
      rw [Measure.restrict_restrict hU, Set.inter_eq_self_of_subset_left
        (show U ⊆ Set.Ico 0 α from Set.Ico_subset_Ico_right h)]
    rw [he', Measure.prod_restrict, ← integral_indicator (hU.prod hU)]
    unfold J
    apply integral_congr_ae
    apply Eventually.of_forall
    intro z
    by_cases hx : z.1 ∈ U <;> by_cases hy : z.2 ∈ U <;>
      simp [uniformWeight, Set.indicator, F, ← show U = Set.Ico 0 b from rfl, hx, hy]
  have hi : Integrable F ((law b).prod (law b)) := by
    rw [Measure.prod_restrict]
    unfold F
    exact (show Continuous (fun z : ℝ × ℝ => (1 - |z.1-z.2|)^p) by fun_prop).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc) |>.mono_set (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
  rw [he, integral_prod F hi]
  unfold law F
  simp_rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb.le]
  have he'' : (∫ x in (0 : ℝ)..b, ∫ y in (0 : ℝ)..b, (1-|x-y|)^p) =
      ∫ x in (0 : ℝ)..b, (2 - (1-x)^(p+1) - (1-b+x)^(p+1)) / (p+1 : ℝ) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hb.le]
    exact fun _ hx => inner_window p hx
  rw [he'', intervalIntegral.integral_div,
    intervalIntegral.integral_sub (by exact (by fun_prop : Continuous (fun x : ℝ => 2 - (1-x)^(p+1))).intervalIntegrable _ _)
      (by exact (by fun_prop : Continuous (fun x : ℝ => (1-b+x)^(p+1))).intervalIntegrable _ _),
    intervalIntegral.integral_sub intervalIntegrable_const
      (by exact (by fun_prop : Continuous (fun x : ℝ => (1-x)^(p+1))).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_comp_sub_left (fun x => x^(p+1)),
    intervalIntegral.integral_comp_add_left (fun x => x^(p+1)), integral_pow, integral_pow,
    sub_add_cancel, add_zero, sub_zero]
  push_cast
  simp only [smul_eq_mul, one_pow]
  ring

def cubicTest (c b : ℝ) :=
  (6*(1-b+b^2/2-b^3/10) - 1/(c*b))/(1-b/3)

theorem uniform_bound (ha : α ≤ 1) (hc : 0 < c) (hb : 0 < b) (h : b ≤ α) :
    cubicTest c b ≤ variational 3 c α := by
  apply le_trans _ (le_ciSup (functional_bdd ha (by decide : 1 ≤ 3) hc) (uniformWeight hb h))
  unfold functional cubicTest
  rw [uniform_energy, J_uniform, J_uniform]
  have hd : 0 < 1-b/3 := by linarith
  have he : (2*b + 2*((1-b)^(1+2)-1)/(↑(1 : ℕ)+2 : ℝ))/(↑(1 : ℕ)+1 : ℝ) = b^2*(1-b/3) := by
    norm_num
    ring
  rw [he]
  norm_num [Nat.factorial]
  exact le_of_eq (by field_simp; ring)

theorem cubic_crossover (ha : α ≤ 1) (hb : 0.289 ≤ α) (hc : 3.8992 < c) :
    4 < variational 3 c α := by
  apply lt_of_lt_of_le _ (uniform_bound ha (by linarith : 0 < c)
    (by norm_num : (0 : ℝ) < 0.28825) (by linarith))
  have hp : 0 < c := by linarith
  unfold cubicTest
  field_simp
  linarith

theorem high_density (ha : α ≤ 1) (hp : 0 < α) :
    Tendsto (fun c => variational 3 c α) atTop (𝓝 6) := by
  have hu (c : ℝ) (hc : 0 < c) : variational 3 c α ≤ 6 := by
    let _ : Nonempty (Weight α) := weight_exists hp
    apply ciSup_le
    intro w
    apply (div_le_iff₀ (J_pos w _ ha)).mpr
    have he : 0 ≤ energyW w := integral_nonneg fun _ => sq_nonneg _
    norm_num [Nat.factorial]
    nlinarith [J_le w 3 (by decide) ha, mul_nonneg (inv_nonneg.mpr hc.le) he]
  apply tendsto_order.mpr
  constructor
  · intro l hl
    let g := fun b : ℝ => 6*(1-b+b^2/2-b^3/10)/(1-b/3)
    have hg : ContinuousAt g 0 := by unfold g; fun_prop (disch := norm_num)
    have he : ∀ᶠ b : ℝ in 𝓝[>] 0, l < g b := by
      exact (hg.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (lt_mem_nhds (by simpa [g] using hl))
    obtain ⟨b,hb,hba,hlb⟩ := (eventually_mem_nhdsWithin.and
      (((eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds).and he)).exists
    change 0 < b at hb
    have ht : Tendsto (fun c => cubicTest c b) atTop (𝓝 (g b)) := by
      have ht' : Tendsto (fun c : ℝ => 1 / (c*b)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const hb)
      simpa [cubicTest, g] using ((tendsto_const_nhds (x := 6*(1-b+b^2/2-b^3/10))).sub ht').div_const (1-b/3)
    filter_upwards [ht.eventually (lt_mem_nhds hlb), eventually_gt_atTop 0] with c h hc
    exact h.trans_le (uniform_bound ha hc hb hba.le)
  · intro u hu'
    filter_upwards [eventually_gt_atTop 0] with c hc
    exact (hu c hc).trans_lt hu'

theorem uniform_sup (ha : α ≤ 1) (hp : 0 < α) (hc : 0 < c) :
    (⨆ b : Set.Ioc 0 α, cubicTest c b) ≤ variational 3 c α := by
  let _ : Nonempty (Set.Ioc 0 α) := ⟨⟨α, hp, le_rfl⟩⟩
  exact ciSup_le (fun b => uniform_bound ha hc b.property.1 b.property.2)

theorem peak_density (ha : α ≤ 1) (hp : 0 < α) :
    Tendsto (fun c => Real.sqrt (Real.sqrt (variational 3 c α))) atTop
      (𝓝 (Real.sqrt (Real.sqrt 6))) := (high_density ha hp).sqrt.sqrt

def penalty (n : ℕ) := 11/20 + 1/(4*(n : ℝ)^2) + 1/(5*(n : ℝ)^4)

theorem penalty_limit : Tendsto penalty atTop (𝓝 (11/20)) := by
  have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h' := ((tendsto_const_nhds (x := (11/20 : ℝ))).add
    ((h.pow 2).div_const 4)).add ((h.pow 4).div_const 5)
  simp only [zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 4 ≠ 0),
    zero_div, add_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  unfold penalty
  field_simp

theorem oversampled_cubic (ha : α ≤ 1) (hp : 0 < α) (hc : 0 < c)
    {D : ℕ → Set Circle}
    (hD : ∀ n : ℕ, 2 ≤ n → ∃ q : ℕ, ∃ _ : NeZero q, 3*n ≤ q ∧ domain q ⊆ D n) :
    liminfGe (fun n => dopplerTheta ⌊c*n⌋₊ n ⌊α*n⌋₊ (D n) ^ 4 / (n : ℝ)^2)
      (variational 3 (20/11*c) α) := by
  let k := fun n : ℕ => ⌊c*n⌋₊
  let d := fun n : ℕ => penalty n * (n / (k n : ℝ))
  have hd : Tendsto d atTop (𝓝 ((20/11*c)⁻¹)) := by
    have hk : Tendsto (fun n : ℕ => (k n : ℝ)/n) atTop (𝓝 c) :=
      (tendsto_nat_floor_mul_div_atTop hc.le).comp tendsto_natCast_atTop_atTop
    have hh := penalty_limit.mul (hk.inv₀ hc.ne')
    simp only [inv_div] at hh
    convert hh using 2
    field_simp
  have hh := transfer hp ha (by decide : 2 ≤ 3) k d
    (fun n => dopplerTheta (k n) n ⌊α*n⌋₊ (D n) ^ 4) (by
      filter_upwards [eventually_ge_atTop 2, (tendsto_nat_floor_mul_atTop c hc).eventually
        (eventually_ge_atTop 1)] with n hn hkn
      change 1 ≤ k n at hkn
      let _ : NeZero (k n) := ⟨by omega⟩
      let _ : NeZero n := ⟨by omega⟩
      obtain ⟨q,hq,hqn,hqd⟩ := hD n hn
      have h₀ : (k n : ℝ) ≠ 0 := by positivity
      refine ⟨hkn, by unfold d penalty; positivity, by positivity, ?_⟩
      intro w hw hw'
      have h := doppler_converse (r := 3) (by decide) (Or.inl (le_refl _))
        (by omega : 3*(n-1)<q) hqd hw hw'
      have he : d n * k n * (n : ℝ)^(3+1) = (11*(n : ℝ)^5 + 5*(n : ℝ)^3 + 4*n)/20 := by
        unfold d penalty
        field_simp
        ring
      rw [he]
      norm_num [sixth_count] at h ⊢
      exact h) hd
  exact hh

theorem oversampled_crossover (ha : α ≤ 1) (hb : 0.289 ≤ α) (hc : 2.1446 < c) :
    4 < variational 3 (20/11*c) α :=
  cubic_crossover ha hb (by linarith)

/-- Positive-denominator part of the threshold test, before taking the reciprocal. -/
def gain (b : ℝ) := b * (6*(1-b+b^2/2-b^3/10)-4*(1-b/3))

theorem exact_crossover (hc : 0 < c) (hb : 0 < b) (hb' : b ≤ 1) :
    4 < cubicTest c b ↔ 1 < c * gain b := by
  have hd : 0 < 1 - b/3 := by linarith
  unfold cubicTest gain
  rw [lt_div_iff₀ hd]
  field_simp
  constructor <;> intro h <;> linarith

theorem crossover_optimizer :
    ∃ b : ℝ, 0.288245 < b ∧ b < 0.28825 ∧ 1 < 3.8992 * gain b ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ≠ b → gain x < gain b := by
  let f := fun x : ℝ => 2-28/3*x+9*x^2-12/5*x^3
  obtain ⟨b,h,hb⟩ := intermediate_value_Icc' (f := f)
    (by norm_num : (0.288245 : ℝ) ≤ 0.28825) (by fun_prop)
    (show (0 : ℝ) ∈ Set.Icc (f 0.28825) (f 0.288245) by norm_num [f,Set.mem_Icc])
  have hl : 0.288245 < b := h.1.lt_of_ne (by intro e; rw [← e] at hb; norm_num [f] at hb)
  have hu : b < 0.28825 := h.2.lt_of_ne (by intro e; rw [e] at hb; norm_num [f] at hb)
  have hmax (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hne : x ≠ b) : gain x < gain b := by
    have hpos : 0 < 14/3 - 3*(x+2*b) + 3/5*(x^2+2*b*x+3*b^2) := by
      nlinarith [mul_nonneg (show 0 ≤ b by linarith) hx,
        sq_nonneg x, sq_nonneg (b - 0.288245)]
    have hdiff : gain b - gain x =
        (x-b)^2 * (14/3 - 3*(x+2*b) + 3/5*(x^2+2*b*x+3*b^2)) := by
      unfold f at hb
      unfold gain
      linear_combination (b-x) * hb
    exact sub_pos.mp (hdiff.symm ▸ mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hpos)
  refine ⟨b,hl,hu,?_,hmax⟩
  have hh := hmax 0.28825 (by norm_num) (by norm_num) hu.ne'
  have hl' : 1 < 3.8992*gain 0.28825 := by norm_num [gain]
  linarith

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
