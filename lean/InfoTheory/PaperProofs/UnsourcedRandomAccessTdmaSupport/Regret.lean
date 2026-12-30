import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Lik

/-! Success probabilities as integrals against the output law, and the regret of each user against
the receiver that knows all other messages. -/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped RealInnerProductSpace ENNReal NNReal
open DeletionSubstitutionLoss
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {M : ℕ}

/-- Normalized posterior loss of announcing `l` when the clean observation is `v`. -/
noncomputable def cost (C : Fin M → F) (l : Fin M) (v : F) : ℝ :=
  (maxLik C v - lik (C l) v) / ∑ m, lik (C m) v

lemma sum_lik_pos [NeZero M] (C : Fin M → F) (v : F) : 0 < ∑ m, lik (C m) v :=
  Finset.sum_pos (fun _ _ => lik_pos _ _) Finset.univ_nonempty

lemma cost_nonneg [NeZero M] (C : Fin M → F) (l : Fin M) (v : F) : 0 ≤ cost C l v :=
  div_nonneg (sub_nonneg.2 (le_maxLik C v l)) (sum_lik_pos C v).le

lemma cost_le_one [NeZero M] (C : Fin M → F) (l : Fin M) (v : F) : cost C l v ≤ 1 := by
  rw [cost, div_le_one (sum_lik_pos C v)]
  linarith [maxLik_le_sum C v, lik_pos (C l) v]

lemma continuous_cost_comp [NeZero M] {X : Type*} [TopologicalSpace X] {C : X → Fin M → F}
    {y : X → F} (hC : ∀ m, Continuous fun x => C x m) (hy : Continuous y) (l : Fin M) :
    Continuous fun x => cost (C x) l (y x) := by
  unfold cost
  have h1 : ∀ m, Continuous fun x => lik (C x m) (y x) := fun m => by
    have := hC m
    unfold lik; fun_prop
  exact ((continuous_maxLik_comp hC hy).sub (h1 l)).div
    (continuous_finsetSum _ fun m _ => h1 m) fun x => (sum_lik_pos (C x) (y x)).ne'

lemma continuous_cost [NeZero M] (C : Fin M → F) (l : Fin M) : Continuous (cost C l) :=
  continuous_cost_comp (C := fun _ => C) (fun _ => continuous_const) continuous_id l

lemma integrable_lik_mul (a : F) {g : F → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ y, |g y| ≤ B) :
    Integrable (fun y => lik a y * g y) (stdGaussian F) :=
  (integrable_lik a).mul_bdd (c := B) hg.aestronglyMeasurable (Filter.Eventually.of_forall hB)

lemma integral_lik_sq (q : F) : ∫ z, lik q z ^ 2 ∂stdGaussian F = exp (‖q‖ ^ 2) := by
  have := Shift.likelihood_second q q
  rw [real_inner_self_eq_norm_sq] at this
  rw [← this]; exact integral_congr_ae (Filter.Eventually.of_forall fun z => sq _)

lemma integrable_lik_sq (q : F) : Integrable (fun z => lik q z ^ 2) (stdGaussian F) := by
  refine (Shift.likelihood_prod_integrable q q).congr (Filter.Eventually.of_forall fun z => (sq _).symm)

/-- Cost of a translation: a bounded nonnegative loss that is small on average stays small after
the output is translated by `q`. -/
theorem shift_bound (m q : F) {Φ : F → ℝ} (hΦ : Measurable Φ) (h0 : ∀ y, 0 ≤ Φ y)
    (h1 : ∀ y, Φ y ≤ 1) {B : ℝ} (hB : 0 < B) :
    ∫ y, lik m y * Φ (y + q) ∂stdGaussian F ≤
      B * ∫ y, lik m y * Φ y ∂stdGaussian F + exp (‖q‖ ^ 2) / B := by
  have habs : ∀ y, |Φ y| ≤ 1 := fun y => by rw [abs_of_nonneg (h0 y)]; exact h1 y
  have e1 : ∫ y, lik m y * Φ (y + q) ∂stdGaussian F = ∫ y, lik m y * (lik q (y - m) * Φ y) ∂stdGaussian F := by
    rw [← integral_shift' m (g := fun y => Φ (y + q)) (by fun_prop)]
    simp_rw [show ∀ z, m + z + q = (m + q) + z from fun z => by abel]
    rw [integral_shift' (m + q) hΦ]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
      show lik (m + q) y * Φ y = lik m y * (lik q (y - m) * Φ y)
      rw [lik_add]; ring)
  have hsm : Measurable fun y => lik q (y - m) ^ 2 := by unfold lik; fun_prop
  have e2 : ∫ y, lik m y * lik q (y - m) ^ 2 ∂stdGaussian F = exp (‖q‖ ^ 2) := by
    rw [← integral_shift' m hsm]
    simp_rw [add_sub_cancel_left]
    exact integral_lik_sq q
  have i2 : Integrable (fun y => lik m y * lik q (y - m) ^ 2) (stdGaussian F) := by
    rw [← integrable_shift m hsm]
    simp_rw [add_sub_cancel_left]
    exact integrable_lik_sq q
  have i1 := integrable_lik_mul m hΦ habs
  rw [e1, ← e2, ← integral_const_mul, ← integral_div, ← integral_add (i1.const_mul B) (i2.div_const B)]
  have i3 : Integrable (fun y => B * (lik m y * Φ y) + lik m y * lik q (y - m) ^ 2 / B)
      (stdGaussian F) := (i1.const_mul B).add (i2.div_const B)
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y =>
    mul_nonneg (lik_pos _ _).le (mul_nonneg (lik_pos _ _).le (h0 y))) i3
    (Filter.Eventually.of_forall fun y => ?_)
  show lik m y * (lik q (y - m) * Φ y) ≤ B * (lik m y * Φ y) + lik m y * lik q (y - m) ^ 2 / B
  have hx := lik_pos q (y - m)
  have key : lik q (y - m) * Φ y ≤ B * Φ y + lik q (y - m) ^ 2 / B := by
    have h2 : Φ y ^ 2 ≤ Φ y := by nlinarith [h0 y, h1 y]
    have h3 : lik q (y - m) * Φ y ≤ B * Φ y ^ 2 + lik q (y - m) ^ 2 / B := by
      have : 0 ≤ (B * Φ y - lik q (y - m)) ^ 2 / B := by positivity
      have e : (B * Φ y - lik q (y - m)) ^ 2 / B
          = B * Φ y ^ 2 + lik q (y - m) ^ 2 / B - 2 * (lik q (y - m) * Φ y) := by
        field_simp; ring
      nlinarith [mul_nonneg hx.le (h0 y)]
    nlinarith
  calc _ ≤ lik m y * (B * Φ y + lik q (y - m) ^ 2 / B) :=
        mul_le_mul_of_nonneg_left key (lik_pos _ _).le
    _ = _ := by ring
end

section
variable {n K M : ℕ}

/-- Average over all message vectors. -/
noncomputable def avg (f : (Fin K → Fin M) → ℝ) : ℝ := (∑ w, f w) / (M : ℝ) ^ K

lemma avg_mono {f g : (Fin K → Fin M) → ℝ} (h : ∀ w, f w ≤ g w) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => h w) (by positivity)

lemma avg_add (f g : (Fin K → Fin M) → ℝ) : avg (fun w => f w + g w) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, add_div]

lemma avg_sub (f g : (Fin K → Fin M) → ℝ) : avg (fun w => f w - g w) = avg f - avg g := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]

lemma avg_const_mul (r : ℝ) (f : (Fin K → Fin M) → ℝ) : avg (fun w => r * f w) = r * avg f := by
  simp only [avg, ← Finset.mul_sum, mul_div_assoc]

lemma avg_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin K → Fin M) → ℝ) :
    avg (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, avg (f i) := by
  simp only [avg]; rw [Finset.sum_comm, Finset.sum_div]

lemma avg_const [NeZero M] (r : ℝ) : avg (fun _ : Fin K → Fin M => r) = r := by
  have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  simp [avg, this]

/-- Resampling one message does not change a uniform average. -/
lemma avg_resample [NeZero M] (i : Fin K) (f : (Fin K → Fin M) → ℝ) :
    avg f = avg fun w => (∑ l, f (Function.update w i l)) / M := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have key : ∑ w : Fin K → Fin M, ∑ l, f (Function.update w i l) = M * ∑ w, f w := by
    let e : (Fin K → Fin M) × Fin M → (Fin K → Fin M) × Fin M :=
      fun p => (Function.update p.1 i p.2, p.1 i)
    have he : Function.Involutive e := fun p => by simp [e]
    rw [← Fintype.sum_prod_type' (f := fun w l => f (Function.update w i l))]
    have := Equiv.sum_comp he.toPerm fun p : (Fin K → Fin M) × Fin M => f p.1
    simp only [Function.Involutive.coe_toPerm, e] at this
    rw [this, Fintype.sum_prod_type]
    simp [Finset.mul_sum]
  simp only [avg]
  rw [← Finset.sum_div, key]
  field_simp

/-- The signal of all users except `i`. -/
noncomputable def rest (c : Codebooks n K M) (i : Fin K) (w : Fin K → Fin M) : Euc n :=
  ∑ j ∈ Finset.univ.erase i, c j (w j)

lemma signal_eq (c : Codebooks n K M) (i : Fin K) (w : Fin K → Fin M) :
    signal c w = rest c i w + c i (w i) := by
  rw [signal, rest, Finset.sum_erase_add _ _ (Finset.mem_univ i)]

lemma rest_update (c : Codebooks n K M) (i : Fin K) (w : Fin K → Fin M) (l : Fin M) :
    rest c i (Function.update w i l) = rest c i w :=
  Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma signal_update (c : Codebooks n K M) (i : Fin K) (w : Fin K → Fin M) (l : Fin M) :
    signal c (Function.update w i l) = rest c i w + c i l := by
  rw [signal_eq c i, rest_update, Function.update_self]

lemma lik_signal_update (c : Codebooks n K M) (i : Fin K) (w : Fin K → Fin M) (l : Fin M)
    (y : Euc n) : lik (signal c (Function.update w i l)) y =
      lik (rest c i w) y * lik (c i l) (y - rest c i w) := by
  rw [signal_update, lik_add]

lemma Decoder.le_one (d : Decoder n K M) (y : Euc n) (i : Fin K) (m : Fin M) : d.b y i m ≤ 1 := by
  rw [← d.sum_one y i]
  exact Finset.single_le_sum (f := fun m => d.b y i m) (fun m _ => d.nonneg y i m) (Finset.mem_univ m)

lemma Decoder.abs_le (d : Decoder n K M) (y : Euc n) (i : Fin K) (m : Fin M) : |d.b y i m| ≤ 1 := by
  rw [abs_of_nonneg (d.nonneg y i m)]; exact d.le_one y i m

lemma success_eq (c : Codebooks n K M) (d : Decoder n K M) (i : Fin K) :
    success c d i = avg fun w => ∫ y, lik (signal c w) y * d.b y i (w i) ∂stdGaussian (Euc n) := by
  unfold success avg
  congr 1
  exact Finset.sum_congr rfl fun w _ =>
    integral_shift' (signal c w) (g := fun y => d.b y i (w i)) (d.measurable i (w i))

/-- Loss of user `i` on the event that the messages are `w` and the output is `y`. -/
noncomputable def loss (c : Codebooks n K M) (d : Decoder n K M) (i : Fin K) (w : Fin K → Fin M)
    (y : Euc n) : ℝ := ∑ l, d.b y i l * cost (c i) l (y - rest c i w)

lemma loss_nonneg [NeZero M] (c : Codebooks n K M) (d : Decoder n K M) (i w y) :
    0 ≤ loss c d i w y :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (d.nonneg _ _ _) (cost_nonneg _ _ _)

lemma loss_le_one [NeZero M] (c : Codebooks n K M) (d : Decoder n K M) (i w y) :
    loss c d i w y ≤ 1 := by
  rw [← d.sum_one y i]
  exact Finset.sum_le_sum fun l _ => mul_le_of_le_one_right (d.nonneg _ _ _) (cost_le_one _ _ _)

lemma measurable_loss [NeZero M] (c : Codebooks n K M) (d : Decoder n K M) (i w) :
    Measurable (loss c d i w) :=
  Finset.measurable_sum _ fun l _ => (d.measurable i l).mul
    ((continuous_cost (c i) l).measurable.comp (measurable_id.sub_const _))

/-- Expected loss of user `i`. -/
noncomputable def regret (c : Codebooks n K M) (d : Decoder n K M) (i : Fin K) : ℝ :=
  avg fun w => ∫ y, lik (signal c w) y * loss c d i w y ∂stdGaussian (Euc n)

lemma regret_nonneg [NeZero M] (c : Codebooks n K M) (d : Decoder n K M) (i) : 0 ≤ regret c d i :=
  div_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
    mul_nonneg (lik_pos _ _).le (loss_nonneg _ _ _ _ _)) (by positivity)

/-- The success probability of a user is the single-user optimum for its own codebook minus its
regret. -/
theorem success_eq_Pc_sub [NeZero M] (c : Codebooks n K M) (d : Decoder n K M) (i : Fin K) :
    success c d i = Pc (c i) - regret c d i := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  suffices h : success c d i + regret c d i = Pc (c i) by linarith
  rw [success_eq, regret, avg_resample i, avg_resample i (fun w => ∫ y, _ ∂_), ← avg_add]
  rw [← avg_const (K := K) (M := M) (Pc (c i))]
  congr 1; funext w
  have hcm := continuous_maxLik (c i)
  have i1 : ∀ l, Integrable (fun y => lik (signal c (Function.update w i l)) y *
      d.b y i (Function.update w i l i)) (stdGaussian (Euc n)) := fun l =>
    integrable_lik_mul _ (d.measurable i _) fun y => d.abs_le y i _
  have i2 : ∀ l, Integrable (fun y => lik (signal c (Function.update w i l)) y *
      loss c d i (Function.update w i l) y) (stdGaussian (Euc n)) := fun l =>
    integrable_lik_mul _ (measurable_loss c d i _) (B := 1) fun y => by
      rw [abs_of_nonneg (loss_nonneg ..)]; exact loss_le_one ..
  rw [← integral_finsetSum _ fun l _ => i1 l, ← integral_finsetSum _ fun l _ => i2 l, ← add_div,
    ← integral_add (integrable_finsetSum _ fun l _ => i1 l) (integrable_finsetSum _ fun l _ => i2 l),
    Pc]
  congr 1
  have hs := integral_shift' (rest c i w) (g := fun y => maxLik (c i) (y - rest c i w))
    (hcm.measurable.comp (measurable_id.sub_const _))
  simp_rw [add_sub_cancel_left] at hs
  rw [hs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show (∑ l, lik (signal c (Function.update w i l)) y * d.b y i (Function.update w i l i)) +
    ∑ l, lik (signal c (Function.update w i l)) y * loss c d i (Function.update w i l) y = _
  simp only [lik_signal_update, Function.update_self, loss, rest_update]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  set v := y - rest c i w
  have hS := sum_lik_pos (c i) v
  have e : (∑ m, lik (c i m) v) * ∑ l, d.b y i l * cost (c i) l v =
      ∑ l, d.b y i l * (maxLik (c i) v - lik (c i l) v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold cost; field_simp
  have e3 : ∑ l, d.b y i l * (maxLik (c i) v - lik (c i l) v) =
      maxLik (c i) v - ∑ l, lik (c i l) v * d.b y i l := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, d.sum_one, one_mul]
    congr 1; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [mul_assoc, e, e3]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]; ring

/-- Removing fixed offsets from the codebooks does not change performance. -/
def Decoder.translate (d : Decoder n K M) (U : Euc n) : Decoder n K M where
  b y := d.b (y + U)
  measurable i m := (d.measurable i m).comp (measurable_id.add_const U)
  nonneg y := d.nonneg (y + U)
  sum_one y := d.sum_one (y + U)

theorem success_translate (c : Codebooks n K M) (d : Decoder n K M) (u : Fin K → Euc n) (i : Fin K) :
    success (fun i m => c i m - u i) (d.translate (∑ j, u j)) i = success c d i := by
  unfold success Decoder.translate
  congr 1
  refine Finset.sum_congr rfl fun w _ => integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  show d.b (signal _ w + z + ∑ j, u j) i (w i) = _
  have h : signal (fun i m => c i m - u i) w + z + ∑ j, u j = signal c w + z := by
    simp only [signal, Finset.sum_sub_distrib]; abel
  rw [h]

end
end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
