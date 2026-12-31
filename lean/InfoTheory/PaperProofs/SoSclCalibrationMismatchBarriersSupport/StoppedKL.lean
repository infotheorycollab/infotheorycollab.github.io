import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.ProductBits
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.BmsQuantilesDispersion

/-! Fine-label divergence under a first-pruning frontier. At information
nodes refining a label incurs a posterior KL increment. At frozen nodes
refining the estimate charges the log-likelihood of the imposed branch.
The frontier may vary with the observation. -/
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Frontier
open Real MeasureTheory
open scoped Classical

def posterior (x y u v : ℝ) :=
  term (x/(x+y)) (u/(u+v)) + term (y/(x+y)) (v/(u+v))

theorem branch {x y X Y : ℝ} (hx : 0 ≤ x) (hs : 0 < x → 0 < y)
    (ht : 0 < x → 0 < X) (hu : 0 < x → 0 < Y) :
    term x y = x*log (X/Y) + X*term (x/X) (y/Y) := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,term]
  have hy := hs h
  have hX := ht h
  have hY := hu h
  rw [term,term, ← mul_assoc X, mul_div_cancel₀ _ hX.ne',
    ← mul_add, ← log_mul (div_pos hX hY).ne' (div_pos (div_pos h hX) (div_pos hy hY)).ne']
  congr 2
  field_simp

theorem split {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : 0 < x → 0 < u) (ht : 0 < y → 0 < v) :
    term x u + term y v = term (x+y) (u+v) + (x+y)*posterior x y u v := by
  rw [branch hx hs (fun h => add_pos_of_pos_of_nonneg h hy)
    (fun h => add_pos_of_pos_of_nonneg (hs h) hv),
    branch hy ht (fun h => add_pos_of_nonneg_of_pos hx h)
    (fun h => add_pos_of_nonneg_of_pos hu (ht h))]
  unfold posterior term
  ring

theorem frozen {x u v : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v) (hs : 0 < x → 0 < u) :
    term x ((u+v)/2) = term x u + x*log (2*u/(u+v)) := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,term]
  have hu := hs h
  have ht := add_pos_of_pos_of_nonneg hu hv
  rw [term,term,← mul_add,← log_mul (div_pos h hu).ne' (div_pos (by positivity) ht).ne']
  congr 2
  field_simp

/-- An exact finite tree for the suffix of a single first-pruned prefix.
A frozen node has one valid child, with the other unrestricted subtree
represented by its likelihood v after discounting subsequent checks. -/
inductive Suffix where
  | leaf (w : ℝ) (hw : 0 ≤ w)
  | check (child : Suffix) (v : ℝ) (hv : 0 ≤ v)
  | info (zero one : Suffix)

namespace Suffix

def x : Suffix → ℝ
  | leaf w _ => w
  | check t _ _ => t.x
  | info a b => a.x+b.x

def y : Suffix → ℝ
  | leaf w _ => w
  | check t v _ => (t.y+v)/2
  | info a b => a.y+b.y

def earned : Suffix → ℝ
  | leaf _ _ => 0
  | check t v _ => t.earned + t.x*log (2*t.y/(t.y+v))
  | info a b => a.earned+b.earned

def paid : Suffix → ℝ
  | leaf _ _ => 0
  | check t _ _ => t.paid
  | info a b => a.paid+b.paid + (a.x+b.x)*posterior a.x b.x a.y b.y

theorem valid (t : Suffix) : 0 ≤ t.x ∧ 0 ≤ t.y ∧ (0 < t.x → 0 < t.y) := by
  induction t with
  | leaf w hw => exact ⟨hw,hw,id⟩
  | check t v hv ih =>
    exact ⟨ih.1,div_nonneg (add_nonneg ih.2.1 hv) (by norm_num),fun h =>
      div_pos (add_pos_of_pos_of_nonneg (ih.2.2 h) hv) (by norm_num)⟩
  | info a b ha hb =>
    refine ⟨add_nonneg ha.1 hb.1,add_nonneg ha.2.1 hb.2.1,?_⟩
    rw [x,y]
    intro h
    by_cases he : 0 < a.x
    · exact add_pos_of_pos_of_nonneg (ha.2.2 he) hb.2.1
    exact add_pos_of_nonneg_of_pos ha.2.1 (hb.2.2 (by linarith))

theorem chain (t : Suffix) : term t.x t.y = t.earned - t.paid := by
  induction t with
  | leaf w hw =>
    rcases hw.eq_or_lt with h|h
    · simp [term,x,y,earned,paid,← h]
    simp [term,x,y,earned,paid,h.ne']
  | check t v hv ih =>
    rw [x,y,earned,paid,frozen t.valid.1 hv t.valid.2.2,ih]
    ring
  | info a b ha hb =>
    rw [x,y,earned,paid]
    have h := split a.valid.1 b.valid.1 a.valid.2.1 b.valid.2.1 a.valid.2.2 b.valid.2.2
    linarith only [h,ha,hb]

theorem paid_nonneg (t : Suffix) : 0 ≤ t.paid := by
  induction t with
  | leaf => exact le_rfl
  | check _ _ _ ih => exact ih
  | info a b ha hb =>
    rw [paid]
    apply add_nonneg (add_nonneg ha hb)
    have h := split a.valid.1 b.valid.1 a.valid.2.1 b.valid.2.1 a.valid.2.2 b.valid.2.2
    have h' := log_sum (fun z : Bool => if z then a.x else b.x)
      (fun z => if z then a.y else b.y)
      (by intro z; cases z; exact b.valid.1; exact a.valid.1)
      (by intro z; cases z; exact b.valid.2.1; exact a.valid.2.1)
      (by intro z; cases z; exact b.valid.2.2; exact a.valid.2.2)
    simp at h'
    linarith only [h,h']

end Suffix

theorem labels {P : Type*} [Fintype P] (t : P → Suffix) :
    term (∑ i, (t i).x) (∑ i, (t i).y) ≤ ∑ i, term (t i).x (t i).y ∧
    (∑ i, term (t i).x (t i).y) = (∑ i, (t i).earned) - ∑ i, (t i).paid ∧
    0 ≤ ∑ i, (t i).paid := by
  refine ⟨log_sum _ _ (fun i => (t i).valid.1) (fun i => (t i).valid.2.1)
    (fun i => (t i).valid.2.2),?_, Finset.sum_nonneg fun i _ => (t i).paid_nonneg⟩
  simp_rw [Suffix.chain, Finset.sum_sub_distrib]


def gain (u v : ℝ) := log 2 - binEntropy (u/(u+v))

theorem gain_eq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u * log (2*u/(u+v)) + v * log (2*v/(u+v)) = (u+v)*gain u v := by
  rcases hu.eq_or_lt with hu|hu
  · rcases hv.eq_or_lt with hv|hv
    · simp [← hu,← hv]
    simp [← hu,gain,hv.ne']
  rcases hv.eq_or_lt with hv|hv
  · simp [← hv,gain,hu.ne']
  have h := add_pos hu hv
  rw [gain, binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def,
    show 1 - u/(u+v) = v/(u+v) by field_simp; ring,
    mul_div_assoc, mul_div_assoc,
    log_mul (by norm_num) (div_pos hu h).ne',
    log_mul (by norm_num) (div_pos hv h).ne']
  field_simp
  ring

theorem gain_swap {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : gain u v = gain v u := by
  by_cases h : 0 < u+v
  · apply mul_left_cancel₀ h.ne'
    rw [← gain_eq hu hv, add_comm u v, ← gain_eq hv hu]
    ring
  have he : u = v := by linarith
  rw [he]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Symmetrize the released true branch by the current frozen-bit flip. -/
theorem gain_integral (u v : Ω → ℝ) (hu : ∀ y, 0 ≤ u y) (hv : ∀ y, 0 ≤ v y)
    (flip : Ω ≃ᵐ Ω) (pres : MeasurePreserving flip μ μ)
    (sw : ∀ y, u (flip y) = v y) (sw' : ∀ y, v (flip y) = u y)
    (ik : Integrable (fun y => u y * log (2*u y/(u y+v y))) μ)
    (ig : Integrable (fun y => u y * gain (u y) (v y)) μ) :
    (∫ y, u y * log (2*u y/(u y+v y)) ∂μ) = ∫ y, u y * gain (u y) (v y) ∂μ := by
  let f (y : Ω) := u y * log (2*u y/(u y+v y)) - u y * gain (u y) (v y)
  have h (y : Ω) : f (flip y) = -f y := by
    unfold f
    rw [sw,sw',add_comm (v y),gain_swap (hv y) (hu y)]
    linarith only [gain_eq (hu y) (hv y)]
  have h' := pres.integral_comp' f
  simp_rw [h] at h'
  rw [integral_neg] at h'
  have hh : (∫ y, f y ∂μ) = 0 := by linarith
  unfold f at hh
  rw [integral_sub ik ig] at hh
  exact sub_eq_zero.mp hh

/-- Average over all future frozen syndromes before applying the
single-bit exchange above. The factor includes the earlier stop event. -/
theorem release_integral {ι : Type*} {R : ι → Type*}
    [∀ i, Fintype (R i)] [∀ i, AddGroup (R i)]
    (G : Translation μ R) (i : ι) (x f : Ω → ℝ)
    (ix : Integrable (fun y => x y*f y) μ)
    (inv : ∀ r y, f (G.shift i r y) = f y) :
    (∫ y, x y*f y ∂μ) = ∫ y, G.avg i x y*f y ∂μ := by
  rw [← G.avg_integral i ix]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  simp only [Translation.avg, inv, div_mul_eq_mul_div, Finset.sum_mul]

theorem log_bound {x u v R : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hr : 0 ≤ R) (dom : x ≤ R*u) :
    |x * log (2*u/(u+v))| ≤ x*log 2 + R*(u+v) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have h0 := mul_nonneg hr (add_nonneg hu hv)
  have h1 := mul_nonneg hx hl.le
  rcases hu.eq_or_lt with hu|hu
  · have he : x = 0 := by rw [← hu,mul_zero] at dom; exact le_antisymm dom hx
    simpa [he] using h0
  have ht := add_pos_of_pos_of_nonneg hu hv
  have h2 := tangent hu.le (by positivity : 0 ≤ (u+v)/2) (fun _ => by positivity)
  rw [term,show u/((u+v)/2) = 2*u/(u+v) by field_simp] at h2
  refine abs_le.mpr ⟨?_,?_⟩
  · by_cases h : 0 ≤ log (2*u/(u+v))
    · exact (neg_nonpos.mpr (add_nonneg h1 h0)).trans (mul_nonneg hx h)
    have h3 := mul_le_mul_of_nonpos_right dom (le_of_not_ge h)
    linarith only [h1,h3,mul_le_mul_of_nonneg_left h2 hr,mul_nonneg hr hu.le,h0]
  have h3 := log_le_log (div_pos (by positivity : 0 < 2*u) ht)
    (show 2*u/(u+v) ≤ 2 by rw [div_le_iff₀ ht]; linarith)
  exact (mul_le_mul_of_nonneg_left h3 hx).trans (le_add_of_nonneg_right h0)

theorem log_int {x u v : Ω → ℝ} (hx : ∀ y, 0 ≤ x y) (hu : ∀ y, 0 ≤ u y)
    (hv : ∀ y, 0 ≤ v y) (ix : Integrable x μ) (iu : Integrable u μ) (iv : Integrable v μ)
    {R : ℝ} (hr : 0 ≤ R) (dom : ∀ y, x y ≤ R*u y) :
    Integrable (fun y => x y*log (2*u y/(u y+v y))) μ := by
  apply ((ix.mul_const (log 2)).add ((iu.add iv).const_mul R)).mono'
  · exact (ix.aemeasurable.mul (((iu.const_mul 2).aemeasurable.div
      (iu.add iv).aemeasurable).log)).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro y
  rw [norm_eq_abs]
  exact log_bound (hx y) (hu y) (hv y) hr (dom y)

theorem gain_int {x u v : Ω → ℝ} (hx : ∀ y, 0 ≤ x y) (hu : ∀ y, 0 ≤ u y)
    (hv : ∀ y, 0 ≤ v y) (ix : Integrable x μ) (iu : Integrable u μ) (iv : Integrable v μ) :
    Integrable (fun y => x y*gain (u y) (v y)) μ := by
  apply (ix.mul_const (log 2)).mono'
  · exact (ix.aemeasurable.mul (aemeasurable_const.sub
      (binEntropy_continuous.measurable.comp_aemeasurable
        (iu.aemeasurable.div (iu.add iv).aemeasurable)))).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro y
  have h := Mass.unit (hu y) (le_add_of_nonneg_right (hv y))
  rw [gain,norm_eq_abs,abs_of_nonneg (mul_nonneg (hx y) (sub_nonneg.mpr binEntropy_le_log_two))]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (binEntropy_nonneg h.1 h.2)) (hx y)

theorem exchange {ι : Type*} {R : ι → Type*}
    [∀ i, Fintype (R i)] [∀ i, AddGroup (R i)]
    (G : Translation μ R) (i : ι) (x v : Ω → ℝ)
    (hx : ∀ y, 0 ≤ x y) (hv : ∀ y, 0 ≤ v y) (ix : Integrable x μ) (iv : Integrable v μ)
    (flip : Ω ≃ᵐ Ω) (pres : MeasurePreserving flip μ μ)
    (sw : ∀ y, G.avg i x (flip y) = v y) (sw' : ∀ y, v (flip y) = G.avg i x y)
    (inv : ∀ r y, v (G.shift i r y) = v y) :
    (∫ y, x y * log (2*G.avg i x y/(G.avg i x y+v y)) ∂μ) =
    ∫ y, x y * gain (G.avg i x y) (v y) ∂μ := by
  have hu := G.avg_nonneg i hx
  have iu := G.avg_integrable i ix
  have dom (y : Ω) : x y ≤ Fintype.card (R i) * G.avg i x y := by
    rw [Translation.avg,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    have h := Finset.single_le_sum (f := fun r => x (G.shift i r y))
      (fun r _ => hx _) (Finset.mem_univ (0 : R i))
    rwa [G.zero] at h
  rw [release_integral G i x (fun y => log (2*G.avg i x y/(G.avg i x y+v y)))
      (log_int hx hu hv ix iu iv (Nat.cast_nonneg _) dom) (by intro r y; simp [G.avg_shift,inv]),
      release_integral G i x (fun y => gain (G.avg i x y) (v y))
      (gain_int hx hu hv ix iu iv) (by intro r y; simp [G.avg_shift,inv])]
  exact gain_integral _ _ hu hv flip pres sw sw'
    (log_int hu hu hv iu iu iv zero_le_one (by intro y; simp)) (gain_int hu hu hv iu iu iv)

end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Frontier
