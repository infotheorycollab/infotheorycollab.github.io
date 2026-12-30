import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.WindowWeights
import Mathlib.Analysis.Convex.Jensen
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped NNReal ENNReal
open scoped ProbabilityTheory
open Bridge
variable {b : ℕ} {T : ℝ} {u : Fin b → ℝ}
open ScalarIntegral
variable {m h k : ℕ} [NeZero b] {δ s : ℝ}

theorem grid_shift {j : ℕ} (hj : j < h) (hk : k+h ≤ b) (hl : (h:ℝ)*δ = 7/5) :
    clocks b δ (ix b (k+j)) = clocks b δ (ix b k) + 7/5*(j/(h:ℝ)) := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
  rw [clocks,clocks,ix_val (by omega),ix_val (by omega),Nat.cast_add,← hl]
  field_simp

theorem grid_remaining (hδ : 0 < δ) (hk : k+h ≤ b) (hl : (h:ℝ)*δ = 7/5) :
    7/5 ≤ (b:ℝ)*δ - clocks b δ (ix b k) := by
  have hh : h ≠ 0 := by intro he; norm_num [he] at hl
  rw [clocks,ix_val (by omega),← hl,le_sub_iff_add_le,← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show h+k ≤ b by omega)) hδ.le

theorem local_floor {v w t r : ℝ} (hv : 7/5 ≤ t-v)
    (hw : w = v+7/5*r) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    v ≤ w ∧ 2*(7/5)*r*(1-r) ≤ 2*(w-v)*((t-w)/(t-v)) := by
  have hp : 0 < t-v := by linarith
  have hn := hr.1
  refine ⟨by linarith,?_⟩
  rw [← mul_div_assoc (2*(w-v)) (t-w) (t-v),le_div_iff₀ hp,hw]
  linarith [mul_le_mul_of_nonneg_right hv (sq_nonneg r)]

noncomputable def score (h : ℕ) (s : ℝ) (P : Space b m) (k j : ℕ) :=
  clip s (P (ix b (k+j))) * psi (j/(h:ℝ))

theorem weighted_local (hδ : 0 < δ) (hs : 0 < s) (P : Space b m)
    {j : ℕ} (hj : j < h) (hk : k+h ≤ b) (hl : (h:ℝ)*δ = 7/5) :
    (∫ p, initialWeight δ s P k (differences p) *
        exp ((h:ℝ)*weight δ s P (k+j) (differences p)) ∂twins (b*δ) (clocks b δ))
      ≤ affinity δ s P k * (1-score h s P k j) := by
  have hx : (j:ℝ)/h ∈ Set.Icc (0:ℝ) 1 := by
    have hh : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
    exact ⟨by positivity,(div_le_one hh).mpr (Nat.cast_le.mpr hj.le)⟩

  have hv := grid_remaining hδ hk hl
  have hf := local_floor hv (grid_shift hj hk hl) hx
  have he := residual_decay (P (ix b (k+j))) hs hx
    (show 0 < (b:ℝ)*δ from mul_pos (Nat.cast_pos.mpr (NeZero.pos b)) hδ) (clocks_range hδ)
    (show clocks b δ (ix b k) < (b:ℝ)*δ by linarith)
    hf.1 hf.2 (initialWeight_measurable (δ := δ) (s := s) P k)
    (fun p => ⟨(initialWeight_range hδ hs P k p).1.le,(initialWeight_range hδ hs P k p).2⟩)
  simp_rw [initialWeight_history hδ] at he
  have e (p : Twins b) : exp ((h:ℝ)*weight δ s P (k+j) (differences p)) =
      decay (7/5 * intensity s (P (ix b (k+j))) / 2) (delta (ix b (k+j)) p) := by
    unfold weight differences decay
    rw [← hl]
    congr 1
    ring
  simp_rw [e]
  exact he

theorem window_jensen (hδ : 0 < δ) (hs : 0 < s) (P : Space b m) (z : Fin b → ℝ)
    (hh : 0 < h) (k : ℕ) :
    initialWeight δ s P (k+h) z ≤
      ∑ j ∈ Finset.range h, (h:ℝ)⁻¹ * (initialWeight δ s P k z *
        exp (h*weight δ s P (k+j) z)) := by
  have hh' : 0 < (h:ℝ) := by exact_mod_cast hh
  have hw : (∑ _j ∈ Finset.range h, (h:ℝ)⁻¹) = 1 := by simp [hh.ne']
  have he := convexOn_exp.map_sum_le (fun _ _ => inv_nonneg.mpr hh'.le) hw
    (fun j _ => Set.mem_univ ((h:ℝ)*weight δ s P (k+j) z))
  simp only [smul_eq_mul,← mul_assoc,inv_mul_cancel₀ hh'.ne',one_mul] at he
  unfold initialWeight
  rw [Finset.sum_range_add,exp_add]
  refine le_trans (mul_le_mul_of_nonneg_left he (exp_pos _).le) ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => le_of_eq (by ring)

noncomputable def windowScore (h : ℕ) (s : ℝ) (P : Space b m) (k : ℕ) :=
  (∑ j ∈ Finset.range h, score h s P k j)/(h:ℝ)

theorem window_decay (hδ : 0 < δ) (hs : 0 < s) (P : Space b m)
    (hk : k+h ≤ b) (hl : (h:ℝ)*δ = 7/5) :
    affinity δ s P (k+h) ≤ affinity δ s P k * (1-windowScore h s P k) := by
  have hh : 0 < h := Nat.pos_of_ne_zero (by intro he; norm_num [he] at hl)
  let μ := twins (b*δ) (clocks b δ)
  let f (j : ℕ) (p : Twins b) := initialWeight δ s P k (differences p) *
      exp (h*weight δ s P (k+j) (differences p))
  have hi (j) : Integrable (f j) μ := by
    apply bounded_integrable
    · have hm := initialWeight_measurable (δ := δ) (s := s) P k
      have hv := differences_measurable (b := b)
      unfold f weight
      fun_prop
    intro p
    have hr := initialWeight_range hδ hs P k (differences p)
    have hu := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg (α := ℝ) h) (weight_nonpos hδ hs P (k+j) (differences p)))
    exact ⟨mul_nonneg hr.1.le (exp_pos _).le,(mul_le_of_le_one_right hr.1.le hu).trans hr.2⟩
  have ha : Integrable (fun p => initialWeight δ s P (k+h) (differences p)) μ :=
    bounded_integrable ((initialWeight_measurable P _).comp differences_measurable)
      (fun p => ⟨(initialWeight_range hδ hs P _ _).1.le,(initialWeight_range hδ hs P _ _).2⟩)
  have h₁ := integral_mono ha (integrable_finsetSum (Finset.range h)
    (fun j _ => (hi j).const_mul (h:ℝ)⁻¹)) (fun p => window_jensen hδ hs P (differences p) hh k)
  rw [integral_finsetSum _ (fun j _ => (hi j).const_mul _)] at h₁
  refine le_trans h₁ ?_
  simp_rw [integral_const_mul]
  refine le_trans (Finset.sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (weighted_local hδ hs P (Finset.mem_range.mp hj) hk hl)
      (by positivity : 0 ≤ (h:ℝ)⁻¹)) ?_
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,mul_one,windowScore]
  exact le_of_eq (by field_simp)

run_cmd do
  for result in #[``grid_shift, ``grid_remaining, ``local_floor, ``weighted_local, ``window_jensen, ``window_decay] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Profile
