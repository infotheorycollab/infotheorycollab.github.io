module
public import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.Trace
public import Mathlib.MeasureTheory.Integral.Pi

/-! BMS likelihoods relative to the sum of the two transition measures.
This reference has mass two. The word reference below divides its product
by the code size. Thus product likelihoods are exactly uncoded posterior
masses and simultaneously joint densities for a uniform transmitted word. -/

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Prefix.Code
open MeasureTheory
open scoped Classical ENNReal

structure Binary {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) where
  turn : ZMod 2 → Y ≃ᵐ Y
  keep : ∀ b, MeasurePreserving (turn b) ν ν
  zero : ∀ y, turn 0 y = y
  add : ∀ a b y, turn a (turn b y) = turn (a+b) y
  w : ZMod 2 → Y → ℝ
  sum : ∀ y, w 0 y + w 1 y = 1
  cov : ∀ a b y, w a (turn b y) = w (a+b) y
  pos : ∀ a y, 0 ≤ w a y
  measurable : ∀ a, Measurable (w a)
  norm : ∀ a, (∫ y, w a y ∂ν) = 1

section
variable {n : ℕ} {A : Set (Fin n)}

def possible (A : Set (Fin n)) (L : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => i ∈ A ∧ L < 2 ^ Fintype.card {j : A // j.val ≤ i}

theorem candidate_bound (i : Fin n) (s : Finset (Info A)) :
    (s.image (truncInfo i)).card ≤ 2 ^ Fintype.card {j : A // j.val ≤ i} := by
  let f (c : Info A) : {j : A // j.val ≤ i} → ZMod 2 := fun j => c j.val
  have h : (s.image (truncInfo i)).card ≤ (Finset.univ.image f).card := by
    apply Finset.card_le_card_of_injOn f
    · intro c _
      exact Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩
    intro b hb c hc e
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hc
    apply (trunc_same _ _ _).mpr
    intro j hj
    simpa [truncInfo,f,hj] using congrFun e ⟨j,hj⟩
  apply h.trans
  simpa only [Fintype.card_fun, ZMod.card] using Finset.card_le_univ (Finset.univ.image f)

theorem cut_possible {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (d : Code A)
    (W : WordChannel μ (Fin n)) (L : ℕ) (i : Fin n) (c : Info A) (y : Ω)
    (hy : y ∈ d.cutAt W L i c) : i ∈ possible A L := by
  obtain ⟨hc,hd⟩ := hy
  rw [active, dite_eq_left i.isLt, Fin.eta, step] at hd
  split at hd
  · rename_i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,?_⟩
    let S := (d.active W L y i.val).image (truncInfo i)
    let t := S.filter (fun b => d.key W i y b < d.key W i y (truncInfo i c))
    have hlt : t.card < S.card := by
      apply Finset.card_lt_card
      refine ⟨Finset.filter_subset _ _,?_⟩
      intro he
      have hm := he (Finset.mem_image.mpr ⟨c,hc,rfl⟩)
      exact lt_irrefl _ (Finset.mem_filter.mp hm).2
    have hle : L ≤ t.card := le_of_not_gt fun h => hd (Finset.mem_filter.mpr ⟨hc,h⟩)
    exact lt_of_le_of_lt hle (hlt.trans_le (candidate_bound _ _))
  exact False.elim (hd hc)

end

namespace Binary

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
  {n : ℕ} (B : Binary ν) (A : Set (Fin n))
  (E : (Fin n → ZMod 2) ≃+ (Fin n → ZMod 2))

def product (ν : Measure Y) (n : ℕ) := Measure.pi (fun _ : Fin n => ν)

def ref (ν : Measure Y) := (Fintype.card (Info A) : ℝ≥0∞)⁻¹ • product ν n

def wN (u : Fin n → ZMod 2) (y : Fin n → Y) :=
  ∏ j, B.w (E u j) (y j)

def turnN (u : Fin n → ZMod 2) : (Fin n → Y) ≃ᵐ (Fin n → Y) :=
  MeasurableEquiv.piCongrRight fun j => B.turn (E u j)

theorem keepN (u : Fin n → ZMod 2) :
    MeasurePreserving (B.turnN E u) (ref A ν) (ref A ν) := by
  have h : MeasurePreserving (B.turnN E u) (product ν n) (product ν n) :=
    measurePreserving_pi _ _ (f := fun j => B.turn (E u j)) fun j => B.keep _
  refine ⟨h.measurable, ?_⟩
  rw [ref, Measure.map_smul, h.map_eq]
  exact h.measurable.aemeasurable

omit [IsFiniteMeasure ν] in
theorem int (b : ZMod 2) : Integrable (B.w b) ν := by
  by_contra h
  exact one_ne_zero ((B.norm b).symm.trans (integral_undef h))

theorem intN (u : Fin n → ZMod 2) : Integrable (B.wN E u) (ref A ν) := by
  have h : Integrable (B.wN E u) (product ν n) :=
    Integrable.fintype_prod_dep (f := fun j => B.w (E u j)) fun j => B.int _
  exact h.smul_measure (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

theorem normN (u : Fin n → ZMod 2) :
    (∫ y, B.wN E u y ∂ref A ν) = (Fintype.card (Info A) : ℝ)⁻¹ := by
  rw [ref, integral_smul_measure, product]
  unfold wN
  rw [integral_fintype_prod_eq_prod (fun j => B.w (E u j))]
  simp [B.norm]

def channel : WordChannel (ref A ν) (Fin n) where
  shift := B.turnN E
  preserve := B.keepN A E
  zero y := by
    funext j
    change B.turn (E 0 j) (y j) = _
    rw [map_zero, Pi.zero_apply, B.zero]
  add a b y := by
    funext j
    change B.turn (E a j) (B.turn (E b j) (y j)) = B.turn (E (a+b) j) (y j)
    rw [B.add, map_add, Pi.add_apply]
  density := B.wN E
  covariant a b y := by
    apply Finset.prod_congr rfl
    intro j _
    change B.w (E a j) (B.turn (E b j) (y j)) = B.w (E (a+b) j) (y j)
    rw [B.cov, map_add, Pi.add_apply]
  nonneg _ _ := Finset.prod_nonneg fun _ _ => B.pos _ _
  integrable := B.intN A E

theorem measurableN (u : Fin n → ZMod 2) : Measurable ((B.channel A E).density u) :=
  Finset.measurable_fun_prod Finset.univ (f := fun j (y : Fin n → Y) => B.w (E u j) (y j))
    fun j _ => (B.measurable (E u j)).comp (measurable_pi_apply j)

variable {A} (d : Code A) {L : ℕ}

def run (hL : 0 < L) :=
  d.decoder (B.channel A E) (d.scl (B.channel A E) (B.measurableN A E) hL)

theorem total (hL : 0 < L) (y : Fin n → Y) :
    ((B.run E d hL).raw y).T = ∑ c : Info A, B.wN E (d.fill c) y :=
  (B.run E d hL).partition y

theorem probability (hL : 0 < L) :
    (∫ y, ((B.run E d hL).raw y).T ∂ref A ν) = 1 := by
  simp_rw [B.total E d hL]
  rw [integral_finsetSum _ (f := fun c => B.wN E (d.fill c)) (fun c _ => B.intN A E _)]
  simp_rw [B.normN A E]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

theorem error (hL : 0 < L) (y : Fin n → Y) :
    ((B.run E d hL).raw y).T - ((B.run E d hL).raw y).A =
      ∑ c ∈ Finset.univ.erase ((B.run E d hL).winner y), B.wN E (d.fill c) y := by
  rw [B.total, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  rfl

/-- Conditional on the information vector, P_i randomizes exactly the
future frozen syndrome. By suffixEquiv this is uniform over unrestricted
suffixes when conditioned only on the valid prefix. -/
theorem released_density (hL : 0 < L) (i : Fin n) (y : Fin n → Y) :
    (B.run E d hL).released i y =
      ∑ c : Info A, if y ∈ d.cutAt (B.channel A E) L i c then
        (∑ r : Future A i, B.wN E (d.released i c r) y) /
        (Fintype.card (Future A i) : ℝ) else 0 := by
  unfold Decoder.released
  apply Finset.sum_congr rfl
  intro c _
  change Set.indicator (d.cutAt (B.channel A E) L i c)
    ((translations A (B.channel A E)).avg i (B.wN E (d.fill c))) y = _
  simp only [Set.indicator, Translation.avg]
  congr 1
  apply congrArg (· / (Fintype.card (Future A i) : ℝ))
  apply Finset.sum_congr rfl
  intro r _
  exact (B.channel A E).covariant _ _ _

theorem released_zero (hL : 0 < L) (i : Fin n) (hi : i ∉ possible A L) (y : Fin n → Y) :
    (B.run E d hL).released i y = 0 := by
  rw [B.released_density]
  exact Finset.sum_eq_zero fun c _ =>
    ite_eq_right (fun h => hi (d.cut_possible (B.channel A E) L i c y h))

theorem loss_zero (hL : 0 < L) (i : Fin n) (hi : i ∉ possible A L) (y : Fin n → Y) :
    (B.run E d hL).loss i y = 0 :=
  Finset.sum_eq_zero fun c _ =>
    Set.indicator_of_notMem (fun h => hi (d.cut_possible (B.channel A E) L i c y h)) _

theorem weighted (hL : 0 < L) (f : (Fin n → Y) → ℝ≥0∞) (hf : Measurable f) :
    let R := B.run E d hL
    (∫⁻ y, f y * ENNReal.ofReal ((R.raw y).h * (R.raw y).T) ∂ref A ν) =
    ∑ i ∈ possible A L, ∫⁻ y, f y * ENNReal.ofReal
      (if 0 < (R.raw y).T then R.released i y else 0) ∂ref A ν := by
  intro R
  refine (R.densities.weighted_com f hf).trans ?_
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  simp [R, B.released_zero E d hL i hi]

theorem exact_misdetection (hL : 0 < L) (s : Set (Fin n → Y)) (τ : ℝ)
    (hp : 0 < ∫ y in s, ((B.run E d hL).raw y).T ∂ref A ν) :
    let R := B.run E d hL
    let P := ∫ y in s, (R.raw y).T ∂ref A ν
    let err := ∫ y in s, ∑ c ∈ Finset.univ.erase (R.winner y), B.wN E (d.fill c) y ∂ref A ν
    max (err/P-τ) 0 =
    max ((∫ y in s, (1-(R.raw y).est-τ)*(R.raw y).T ∂ref A ν) +
      ∑ i ∈ possible A L, ((∫ y in s, (R.raw y).est * R.loss i y ∂ref A ν) -
         (∫ y in s, (R.raw y).est * R.released i y ∂ref A ν))) 0 / P := by
  dsimp only
  simp_rw [← B.error E d hL]
  refine ((B.run E d hL).densities.exact_md s τ hp).trans ?_
  congr 3
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  simp [B.released_zero E d hL i hi, B.loss_zero E d hL i hi]

theorem exact_bias (hL : 0 < L) (s : Set (Fin n → Y)) :
    let R := B.run E d hL
    (∫ y in s, ((R.raw y).est - (R.raw y).q) * (R.raw y).T ∂ref A ν) =
      ∑ i ∈ possible A L, ((∫ y in s, (R.raw y).est * R.loss i y ∂ref A ν) -
         (∫ y in s, (R.raw y).est * R.released i y ∂ref A ν)) := by
  intro R
  refine (R.densities.bias s).trans ?_
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  simp [R, B.released_zero E d hL i hi, B.loss_zero E d hL i hi]

theorem released_probability (i : Fin n) :
    (∫ y, ∑ c : Info A, (∑ r : Future A i, B.wN E (d.released i c r) y) /
      (Fintype.card (Future A i) : ℝ) ∂ref A ν) = 1 := by
  have h (c : Info A) : Integrable (fun y => ∑ r, B.wN E (d.released i c r) y) (ref A ν) :=
    integrable_finsetSum _ (f := fun r => B.wN E (d.released i c r)) fun _ _ => B.intN A E _
  rw [integral_finsetSum _ (fun c _ => (h c).div_const _)]
  have eq (c : Info A) :
      (∫ y, (∑ r : Future A i, B.wN E (d.released i c r) y) /
        (Fintype.card (Future A i) : ℝ) ∂ref A ν) = (Fintype.card (Info A) : ℝ)⁻¹ := by
    rw [integral_div, integral_finsetSum _ (f := fun r => B.wN E (d.released i c r))
      (fun _ _ => B.intN A E _)]
    simp_rw [B.normN A E]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  simp_rw [eq]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

end Binary
end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Prefix.Code
