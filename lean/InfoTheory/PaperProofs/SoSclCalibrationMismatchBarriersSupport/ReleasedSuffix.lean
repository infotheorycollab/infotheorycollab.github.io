module
public import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.FiniteLengthCalibration

/-! The released decoder in syndrome coordinates. The input is indexed by the
information vector c. At depth i the future frozen syndromes have group R i.
The translation of the output by the corresponding coset representative acts
on the density of each information vector. The symmetry needed here is that
suffix translations preserve the first-pruning event. PrefixFibers derives
it from the entire score history through the step in question. -/

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers
open MeasureTheory Filter
open scoped Classical

variable {Ω C ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {R : ι → Type*} [∀ i, Fintype (R i)] [∀ i, AddGroup (R i)]

structure Translation (μ : Measure Ω) (R : ι → Type*) [∀ i, AddGroup (R i)] where
  shift : ∀ i, R i → Ω ≃ᵐ Ω
  preserve : ∀ i r, MeasurePreserving (shift i r) μ μ
  zero : ∀ i y, shift i 0 y = y
  act : ∀ i r t y, shift i r (shift i t y) = shift i (r + t) y

namespace Translation

variable (G : Translation μ R)

def avg (i : ι) (w : Ω → ℝ) (y : Ω) :=
  (∑ r : R i, w (G.shift i r y)) / Fintype.card (R i)

theorem avg_shift (i : ι) (w : Ω → ℝ) (r : R i) (y : Ω) :
    G.avg i w (G.shift i r y) = G.avg i w y := by
  simp only [avg, G.act]
  exact congrArg (· / (Fintype.card (R i) : ℝ))
    (Equiv.sum_comp (Equiv.addRight r) (fun t => w (G.shift i t y)))

theorem avg_nonneg (i : ι) {w : Ω → ℝ} (hw : ∀ y, 0 ≤ w y) (y : Ω) :
    0 ≤ G.avg i w y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => hw _) (Nat.cast_nonneg _)

theorem avg_pos (i : ι) {w : Ω → ℝ} (hw : ∀ y, 0 ≤ w y) {y : Ω} (h : 0 < w y) :
    0 < G.avg i w y := by
  apply div_pos _ (Nat.cast_pos.mpr Fintype.card_pos)
  exact Finset.sum_pos' (fun _ _ => hw _) ⟨0, Finset.mem_univ _, by rwa [G.zero]⟩

theorem avg_integrable (i : ι) {w : Ω → ℝ} (hw : Integrable w μ) :
    Integrable (G.avg i w) μ :=
  (integrable_finsetSum Finset.univ (f := fun r y => w (G.shift i r y))
    (fun r _ => (G.preserve i r).integrable_comp_of_integrable hw)).div_const _

theorem avg_integral (i : ι) {w : Ω → ℝ} (hw : Integrable w μ) :
    (∫ y, G.avg i w y ∂μ) = ∫ y, w y ∂μ := by
  unfold avg
  rw [integral_div, integral_finsetSum _ (f := fun r y => w (G.shift i r y))
    (fun r _ => (G.preserve i r).integrable_comp_of_integrable hw)]
  simp_rw [fun r => (G.preserve i r).integral_comp' w]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

end Translation

/-- 'fiber i c' indexes all information vectors with the same prefix as c.
Their translated words cover the unrestricted suffix exactly once. Scores
omit the common positive normalization, immaterial for deterministic ties. -/
def scores (G : Translation μ R) (w : C → Ω → ℝ) (fiber : ι → C → Finset C)
    (i : ι) (y : Ω) (c : C) := ∑ b ∈ fiber i c, G.avg i (w b) y

structure Decoder (μ : Measure Ω) (C : Type*) (R : ι → Type*)
    [∀ i, Fintype (R i)] [∀ i, AddGroup (R i)] where
  G : Translation μ R
  w : C → Ω → ℝ
  wi : ∀ c, Integrable (w c) μ
  wn : ∀ c y, 0 ≤ w c y
  cut : ι → C → Set Ω
  measurable : ∀ i c, MeasurableSet (cut i c)
  cut_shift : ∀ i c r y, G.shift i r y ∈ cut i c ↔ y ∈ cut i c
  disjoint : ∀ i j c y, y ∈ cut i c → y ∈ cut j c → i = j
  winner : Ω → C
  selected : ∀ c, MeasurableSet {y | winner y = c}
  kept : ∀ y i, y ∉ cut i (winner y)

namespace Decoder
variable (d : Decoder μ C R)

variable [Fintype C]

def loss (i : ι) (y : Ω) := ∑ c, (d.cut i c).indicator (d.w c) y
def released (i : ι) (y : Ω) := ∑ c, (d.cut i c).indicator (d.G.avg i (d.w c)) y
def survivor (c : C) := (⋃ i, d.cut i c)ᶜ
def B (y : Ω) := ∑ c, (d.survivor c).indicator (d.w c) y
def A (y : Ω) := d.w (d.winner y) y

theorem loss_nonneg (i : ι) (y : Ω) : 0 ≤ d.loss i y :=
  Finset.sum_nonneg fun c _ => Set.indicator_nonneg (fun _ _ => d.wn c _) _

theorem loss_integrable (i : ι) : Integrable (d.loss i) μ :=
  integrable_finsetSum _ (f := fun c => (d.cut i c).indicator (d.w c))
    (fun c _ => (d.wi c).indicator (d.measurable i c))

theorem released_eq (i : ι) : d.released i = d.G.avg i (d.loss i) := by
  funext y
  unfold released Translation.avg loss
  rw [Finset.sum_comm (s := Finset.univ (α := R i)), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : y ∈ d.cut i c
  · simp [Set.indicator, d.cut_shift, h]
  · simp [Set.indicator, d.cut_shift, h]

theorem symmetry (i : ι) : (∫ y, d.released i y ∂μ) = ∫ y, d.loss i y ∂μ := by
  rw [d.released_eq]
  exact d.G.avg_integral i (d.loss_integrable i)

variable [Fintype ι]

theorem partition (y : Ω) : d.B y + ∑ i, d.loss i y = ∑ c, d.w c y := by
  unfold B loss
  rw [Finset.sum_comm (s := Finset.univ (α := ι)), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : ∃ i, y ∈ d.cut i c
  · obtain ⟨i, hi⟩ := h
    have h' : y ∉ d.survivor c := fun hy => hy (Set.mem_iUnion.mpr ⟨i, hi⟩)
    rw [Set.indicator_of_notMem h', zero_add, Finset.sum_eq_single i,
      Set.indicator_of_mem hi]
    · exact fun j _ hj => Set.indicator_of_notMem (fun h => hj (d.disjoint j i c y h hi)) _
    · simp
  · push Not at h
    simp [survivor, Set.indicator, h]

omit [Fintype ι] in
theorem A_le_B (y : Ω) : d.A y ≤ d.B y := by
  have h : y ∈ d.survivor (d.winner y) := by simp [survivor, d.kept]
  unfold A B
  exact (Set.indicator_of_mem h (d.w (d.winner y))).ge.trans
    (Finset.single_le_sum (f := fun c => (d.survivor c).indicator (d.w c) y)
      (fun c _ => Set.indicator_nonneg (fun _ _ => d.wn c _) _) (Finset.mem_univ _))

omit [Fintype ι] in
theorem iA : Integrable d.A μ := by
  have ha : d.A = fun y => ∑ c, {z | d.winner z = c}.indicator (d.w c) y := by
    funext y
    simp [A, Set.indicator]
  rw [ha]
  exact integrable_finsetSum _ (f := fun c => {z | d.winner z = c}.indicator (d.w c))
    (fun c _ => (d.wi c).indicator (d.selected c))

omit [Fintype ι] in
theorem released_nonneg (i : ι) (y : Ω) : 0 ≤ d.released i y := by
  rw [d.released_eq]
  exact d.G.avg_nonneg i (d.loss_nonneg i) y

def raw (y : Ω) : Mass where
  A := d.A y
  B := d.B y
  M := ∑ i, d.loss i y
  H := ∑ i, d.released i y
  ha := d.wn _ _
  hab := d.A_le_B y
  hm := Finset.sum_nonneg fun _ _ => d.loss_nonneg _ y
  hh := Finset.sum_nonneg fun _ _ => d.released_nonneg _ y

def densities : Densities μ ι where
  X := d.raw
  actual := d.loss
  released := d.released
  actual_sum _ := rfl
  released_sum _ := rfl
  actual_nonneg := d.loss_nonneg
  released_nonneg := d.released_nonneg
  ia := d.loss_integrable
  ir i := by
    rw [d.released_eq]
    exact d.G.avg_integrable i (d.loss_integrable i)
  iT := by
    change Integrable (fun y => d.B y + ∑ i, d.loss i y) μ
    simp_rw [d.partition]
    exact integrable_finsetSum _ (fun c _ => d.wi c)
  iA := d.iA

theorem support (y : Ω) (hm : 0 < (d.raw y).M) : 0 < (d.raw y).H := by
  obtain ⟨i, h⟩ : ∃ i, 0 < d.loss i y := by
    by_contra! he
    exact (not_le.mpr hm) (Finset.sum_nonpos fun i _ => he i)
  have hi := Finset.mem_univ i
  apply Finset.sum_pos' (fun i _ => d.released_nonneg i y)
  refine ⟨i, hi, ?_⟩
  rw [d.released_eq]
  exact d.G.avg_pos i (d.loss_nonneg i) h

theorem estimator_pos (y : Ω) (ht : 0 < (d.raw y).T) : 0 < (d.raw y).B + (d.raw y).H := by
  rcases (d.raw y).hm.eq_or_lt with h|h
  · unfold Mass.T at ht
    rw [← h, add_zero] at ht
    exact add_pos_of_pos_of_nonneg ht (d.raw y).hh
  · exact add_pos_of_nonneg_of_pos (d.raw y).bnonneg (d.support y h)

theorem mse :
    (∫ y, ((d.raw y).est-(d.raw y).q)^2 * (d.raw y).T ∂μ) ≤ d.densities.W ∧
    d.densities.W ≤ 5/4 * ∫ y, (d.raw y).M ∂μ :=
  d.densities.mse d.symmetry

theorem strict (h : 0 < ∫ y, (d.raw y).M ∂μ) :
    d.densities.W < 5/4 * ∫ y, (d.raw y).M ∂μ :=
  d.densities.W_strict d.symmetry d.support h

end Decoder
end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers
