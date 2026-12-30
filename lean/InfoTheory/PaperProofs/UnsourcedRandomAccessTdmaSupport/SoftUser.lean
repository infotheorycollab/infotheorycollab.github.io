import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Frames
import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Compact
import InfoTheory.PaperProofs.UnsourcedRandomAccessTdmaSupport.Tilt

/-! A user whose success probability is close to the single-user optimum has almost no conditional
variance left in the clean statistics of its codebook. -/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
open MeasureTheory ProbabilityTheory Real InnerProductSpace Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

variable {n K M : ℕ} [NeZero M]

/-- A pointwise bound for two copies bounds the conditional variance. -/
theorem condVar_le (c : Codebooks n K M) {T G : (Fin K → Fin M) → Euc n → ℝ} (hT : ∀ w, Tame (T w))
    (hG : ∀ w, Tame (G w)) (h : ∀ w w' y, (T w y - T w' y) ^ 2 ≤ G w y + G w' y) :
    condVar c T ≤ avg fun w => ∫ y, lik (signal c w) y * G w y ∂stdGaussian (Euc n) := by
  unfold condVar avg
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have i1 : ∀ w, Integrable (fun y => lik (signal c w) y * (T w y - postMean c T y) ^ 2)
      (stdGaussian (Euc n)) := fun w => (((hT w).sub (tame_postMean c hT)).pow 2).integrable_lik _
  have i2 : ∀ w, Integrable (fun y => lik (signal c w) y * G w y) (stdGaussian (Euc n)) :=
    fun w => (hG w).integrable_lik _
  rw [← integral_finsetSum _ fun w _ => i1 w, ← integral_finsetSum _ fun w _ => i2 w]
  refine integral_mono (integrable_finsetSum _ fun w _ => i1 w) (integrable_finsetSum _ fun w _ => i2 w) fun y => ?_
  show ∑ w, lik (signal c w) y * (T w y - postMean c T y) ^ 2 ≤ ∑ w, lik (signal c w) y * G w y
  rw [sum_lik_dev_sq]
  have := sum_pairWeight c y fun w => G w y
  have h2 : ∑ w, ∑ w', pairWeight c w w' y * (T w y - T w' y) ^ 2 ≤
      ∑ w, ∑ w', pairWeight c w w' y * (G w y + G w' y) :=
    Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun w' _ =>
      mul_le_mul_of_nonneg_left (h w w' y) (pairWeight_nonneg _ _ _ _)
  linarith

lemma dir_reduction {d : ℕ} (ι : Euc d →ₗᵢ[ℝ] Euc n) (u : Euc n) (C : Fin M → Euc d)
    (c : Codebooks n K M) (i : Fin K) (hc : ∀ m, c i m = u + ι (C m)) {α : Fin M → ℝ}
    (h0 : ∑ m, α m = 0) : dir c i α = ι (∑ m, α m • C m) := by
  simp only [dir, hc, smul_add, Finset.sum_add_distrib, map_sum, map_smul]
  rw [← Finset.sum_smul, h0, zero_smul, zero_add]

lemma inner_comb {d : ℕ} (C : Fin M → Euc d) {α : Fin M → ℝ} (h0 : ∑ m, α m = 0) {a₀ η : ℝ}
    (ha : ∀ m, |α m| ≤ a₀) (D : Euc d) (h : ∀ a b, |⟪C a - C b, D⟫| ≤ η) (hη : 0 ≤ η) :
    |⟪∑ m, α m • C m, D⟫| ≤ M * (a₀ * η) := by
  have e : ⟪∑ m, α m • C m, D⟫ = ∑ m, α m * ⟪C m - C 0, D⟫ := by
    rw [sum_inner]
    simp_rw [real_inner_smul_left, inner_sub_left, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, h0, zero_mul, sub_zero]
  rw [e]
  calc _ ≤ ∑ m, |α m * ⟪C m - C 0, D⟫| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m : Fin M, a₀ * η := Finset.sum_le_sum fun m _ => by
      rw [abs_mul]; exact mul_le_mul (ha m) (h m 0) (abs_nonneg _) ((abs_nonneg _).trans (ha m))
    _ = _ := by simp

lemma norm_comb {d : ℕ} (C : Fin M → Euc d) {α : Fin M → ℝ} {a₀ A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ m, |α m| ≤ a₀) (hC : ∀ m, ‖C m‖ ^ 2 ≤ A) : ‖∑ m, α m • C m‖ ≤ M * (a₀ * √A) := by
  calc _ ≤ ∑ m, ‖α m • C m‖ := norm_sum_le _ _
    _ ≤ ∑ _m : Fin M, a₀ * √A := Finset.sum_le_sum fun m _ => by
      rw [norm_smul]
      exact mul_le_mul (ha m) (le_sqrt_of_sq_le (hC m)) (norm_nonneg _) ((abs_nonneg _).trans (ha m))
    _ = _ := by simp

lemma integral_split {Ω I : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {l X : Ω → ℝ} {Y : I → Ω → ℝ}
    {S : Finset I} (h1 : Integrable l ν) (h1' : ∫ y, l y ∂ν = 1) (h2 : ∀ q, Integrable (fun y => l y * Y q y) ν)
    (h3 : Integrable (fun y => l y * X y) ν) (a b e : ℝ) :
    ∫ y, l y * (a + b * ∑ q ∈ S, Y q y + e * X y) ∂ν =
      a + b * ∑ q ∈ S, ∫ y, l y * Y q y ∂ν + e * ∫ y, l y * X y ∂ν := by
  have j1 := h1.const_mul a
  have j2 := (integrable_finsetSum S fun q _ => h2 q).const_mul b
  have j3 := h3.const_mul e
  have h : ∀ y, l y * (a + b * ∑ q ∈ S, Y q y + e * X y) =
      (a * l y + b * ∑ q ∈ S, l y * Y q y) + e * (l y * X y) := fun y => by
    rw [← Finset.mul_sum]; ring
  simp_rw [h]
  have e1 : ∫ y, (a * l y + b * ∑ q ∈ S, l y * Y q y) + e * (l y * X y) ∂ν =
      ∫ y, a * l y + b * ∑ q ∈ S, l y * Y q y ∂ν + ∫ y, e * (l y * X y) ∂ν := integral_add (j1.add j2) j3
  rw [e1, integral_add j1 j2, integral_const_mul, integral_const_mul,
    integral_const_mul, h1', mul_one, integral_finsetSum _ fun q _ => h2 q]

/-- Fourth moment of the noise in `ℝ^d`. -/
noncomputable def m4 (d : ℕ) : ℝ := ∫ g : Euc d, ‖g‖ ^ 4 ∂stdGaussian (Euc d)

lemma integral_fourth {d : ℕ} (ι : Euc d →ₗᵢ[ℝ] Euc n) (u : Euc n) (hu : ∀ x, ⟪u, ι x⟫ = 0)
    (C : Fin M → Euc d) (c : Codebooks n K M) (i : Fin K) (hc : ∀ m, c i m = u + ι (C m)) {A : ℝ}
    (hC : ∀ m, ‖C m‖ ^ 2 ≤ A) (w : Fin K → Fin M) :
    ∫ y, lik (signal c w) y * ‖ContinuousLinearMap.adjoint ι.toContinuousLinearMap (y - rest c i w)‖ ^ 4
      ∂stdGaussian (Euc n) ≤ 8 * (A ^ 2 + m4 d) := by
  set ad := ContinuousLinearMap.adjoint ι.toContinuousLinearMap
  have h0 : ad u = 0 := by
    refine ext_inner_right ℝ fun x => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]; simpa using hu x
  have hι : ∀ x, ad (ι x) = x := fun x => by
    refine ext_inner_right ℝ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]; exact ι.inner_map_map x y
  rw [← integral_shift' (signal c w) (g := fun y => ‖ad (y - rest c i w)‖ ^ 4) (by fun_prop)]
  have e : ∀ z, ad (signal c w + z - rest c i w) = C (w i) + ad z := fun z => by
    rw [signal_eq c i, hc, show rest c i w + (u + ι (C (w i))) + z - rest c i w = u + ι (C (w i)) + z by abel,
      map_add, map_add, h0, hι, zero_add]
  simp_rw [e]
  have hint : Integrable (fun g : Euc d => ‖g‖ ^ 4) (stdGaussian (Euc d)) := integrable_norm_pow 4
  have hmap := map_adjoint ι
  have i1 : Integrable (fun z => ‖ad z‖ ^ 4) (stdGaussian (Euc n)) := by
    rw [← hmap] at hint
    exact (integrable_map_measure (μ := stdGaussian (Euc n)) (f := ⇑ad) (g := fun g : Euc d => ‖g‖ ^ 4)
      (by fun_prop) ad.continuous.measurable.aemeasurable).1 hint
  have e2 : ∫ z, ‖ad z‖ ^ 4 ∂stdGaussian (Euc n) = m4 d := by
    rw [m4, ← hmap, integral_map (by fun_prop) (by fun_prop)]
  calc _ ≤ ∫ z, 8 * (A ^ 2 + ‖ad z‖ ^ 4) ∂stdGaussian (Euc n) := by
        refine integral_mono_of_nonneg (.of_forall fun z => by positivity)
          (((integrable_const _).add i1).const_mul 8) (.of_forall fun z => ?_)
        show ‖C (w i) + ad z‖ ^ 4 ≤ 8 * (A ^ 2 + ‖ad z‖ ^ 4)
        have h1 := norm_add_le (C (w i)) (ad z)
        have h2 := hC (w i)
        have h3 : ‖C (w i) + ad z‖ ^ 4 ≤ (‖C (w i)‖ + ‖ad z‖) ^ 4 := by gcongr
        have h4 : (‖C (w i)‖ ^ 2) ^ 2 ≤ A ^ 2 := by gcongr
        nlinarith [sq_nonneg (‖C (w i)‖ - ‖ad z‖), sq_nonneg (‖C (w i)‖ ^ 2 - ‖ad z‖ ^ 2),
          sq_nonneg (‖C (w i)‖ + ‖ad z‖), mul_nonneg (sq_nonneg (‖C (w i)‖ - ‖ad z‖)) (sq_nonneg (‖C (w i)‖ + ‖ad z‖)),
          mul_nonneg (sq_nonneg (‖C (w i)‖ - ‖ad z‖)) (sq_nonneg (‖C (w i)‖ - ‖ad z‖)),
          mul_nonneg (sq_nonneg (‖C (w i)‖ - ‖ad z‖)) (add_nonneg (sq_nonneg ‖C (w i)‖) (sq_nonneg ‖ad z‖))]
    _ = _ := by
        rw [integral_const_mul, integral_add (integrable_const _) i1, e2]; simp

/-- **Quantitative per-user bound**, with all auxiliary parameters explicit. -/
theorem condVar_stat_le {d : ℕ} (ι : Euc d →ₗᵢ[ℝ] Euc n) (u : Euc n) (hu : ∀ x, ⟪u, ι x⟫ = 0)
    (C : Fin M → Euc d) (c : Codebooks n K M) (dec : Decoder n K M) (i : Fin K)
    (hc : ∀ m, c i m = u + ι (C m)) {A : ℝ} (hA : 0 ≤ A) (hC : ∀ m, ‖C m‖ ^ 2 ≤ A)
    {α : Fin M → ℝ} (h0 : ∑ m, α m = 0) {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (ha : ∀ m, |α m| ≤ a₀)
    {R η κ B : ℝ} (hR : 0 < R) (hη : 0 < η) (hκ : 0 < κ) (hB : 0 < B) (Q : Finset (Euc d))
    (hQ : ∀ ξ ξ' : Euc d, ‖ξ‖ ≤ R → ‖ξ'‖ ≤ R → (∃ a b, η ≤ |⟪C a - C b, ξ' - ξ⟫|) →
      ∃ q ∈ Q, ∀ l, κ ≤ cost C l (ξ + q) + cost C l (ξ' + q)) :
    condVar c (stat c i (dir c i α) id) ≤ (M * (a₀ * η)) ^ 2 +
      4 * (M * (a₀ * √A)) ^ 2 * R ^ 2 / κ * ∑ q ∈ Q, (B * regret c dec i + exp (‖q‖ ^ 2) / B) +
      4 * (M * (a₀ * √A)) ^ 2 / R ^ 2 * (8 * (A ^ 2 + m4 d)) := by
  set ad := ContinuousLinearMap.adjoint ι.toContinuousLinearMap with had
  set b := (M:ℝ) * (a₀ * √A) with hb
  have hb0 : 0 ≤ b := by positivity
  have hι : ∀ x, ad (ι x) = x := fun x => by
    refine ext_inner_right ℝ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]; exact ι.inner_map_map x y
  have hdir := dir_reduction ι u C c i hc h0
  let ξ : (Fin K → Fin M) → Euc n → Euc d := fun w y => ad (y - rest c i w)
  have hstat : ∀ w y, stat c i (dir c i α) id w y = ⟪∑ m, α m • C m, ξ w y⟫ := fun w y => by
    simp only [stat, hdir, id, ξ]
    exact (ContinuousLinearMap.adjoint_inner_right ι.toContinuousLinearMap _ _).symm
  have hcost : ∀ l v, cost (c i) l v = cost C l (ad v) := fun l v => by
    have e1 : c i = fun m => u + ι (C m) := funext hc
    unfold cost
    rw [e1, maxLik_isometry ι u hu]
    simp_rw [lik_isometry ι u hu]
    rw [← mul_sub, ← Finset.mul_sum, mul_div_mul_left _ _ (lik_pos u v).ne']
  let L : Euc d → (Fin K → Fin M) → Euc n → ℝ := fun q w y => loss c dec i w (y + ι q)
  have hL : ∀ q w y, L q w y = ∑ l, dec.b (y + ι q) i l * cost C l (ξ w y + q) := fun q w y => by
    simp only [L, loss, hcost]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 2
    simp only [ξ]
    rw [show y + ι q - rest c i w = (y - rest c i w) + ι q by abel, map_add, hι]
  have hL0 : ∀ q w y, 0 ≤ L q w y := fun q w y => loss_nonneg ..
  have hLt : ∀ q w, Tame (L q w) := fun q w =>
    .of_bdd ((measurable_loss c dec i w).comp (measurable_id.add_const _)) (B := 1) fun y => by
      rw [abs_of_nonneg (hL0 q w y)]; exact loss_le_one ..
  let G : (Fin K → Fin M) → Euc n → ℝ := fun w y => (M * (a₀ * η)) ^ 2 +
    4 * b ^ 2 * R ^ 2 / κ * ∑ q ∈ Q, L q w y + 4 * b ^ 2 / R ^ 2 * ‖ξ w y‖ ^ 4
  have hξt : ∀ w, Tame fun y => ‖ξ w y‖ := fun w =>
    ((Tame.norm_sub (rest c i w)).const_mul ‖ad‖).mono (by simp only [ξ]; fun_prop) fun y => by
      rw [abs_of_nonneg (norm_nonneg _)]; exact ad.le_opNorm _
  have hGt : ∀ w, Tame (G w) := fun w =>
    ((Tame.const _).add ((Tame.sum Q fun q _ => hLt q w).const_mul _)).add (((hξt w).pow 4).const_mul _)
  have hTt : ∀ w, Tame (stat c i (dir c i α) id w) := fun w => by
    refine ((hξt w).const_mul b).mono (by unfold stat; fun_prop) fun y => ?_
    rw [hstat]
    refine (abs_real_inner_le_norm _ _).trans ?_
    gcongr; exact norm_comb C hA ha hC
  have hpair : ∀ w w' y, (stat c i (dir c i α) id w y - stat c i (dir c i α) id w' y) ^ 2 ≤ G w y + G w' y := by
    intro w w' y
    rw [hstat, hstat, ← inner_sub_right]
    have hS : ∀ v, 0 ≤ ∑ q ∈ Q, L q v y := fun v => Finset.sum_nonneg fun q _ => hL0 q v y
    have hp1 : ∀ v, 0 ≤ 4 * b ^ 2 * R ^ 2 / κ * ∑ q ∈ Q, L q v y := fun v => mul_nonneg (by positivity) (hS v)
    have hp2 : ∀ v, 0 ≤ 4 * b ^ 2 / R ^ 2 * ‖ξ v y‖ ^ 4 := fun v => by positivity
    have hp3 : 0 ≤ ((M:ℝ) * (a₀ * η)) ^ 2 := sq_nonneg _
    have hgen : ⟪∑ m, α m • C m, ξ w y - ξ w' y⟫ ^ 2 ≤ b ^ 2 * (‖ξ w y‖ + ‖ξ w' y‖) ^ 2 := by
      rw [← mul_pow, ← sq_abs]
      gcongr
      refine (abs_real_inner_le_norm _ _).trans ?_
      gcongr
      · exact norm_comb C hA ha hC
      · exact norm_sub_le _ _
    by_cases hsmall : ∀ a a', |⟪C a - C a', ξ w' y - ξ w y⟫| ≤ η
    · have h1 := inner_comb C h0 ha (ξ w y - ξ w' y) (η := η) (fun a a' => by
        rw [← neg_sub (ξ w' y), inner_neg_right, abs_neg]; exact hsmall a a') hη.le
      have h2 : ⟪∑ m, α m • C m, ξ w y - ξ w' y⟫ ^ 2 ≤ (M * (a₀ * η)) ^ 2 := by
        rw [← sq_abs]; gcongr
      simp only [G]; linarith [hp1 w, hp1 w', hp2 w, hp2 w']
    push Not at hsmall
    obtain ⟨a, a', haa⟩ := hsmall
    by_cases hin : ‖ξ w y‖ ≤ R ∧ ‖ξ w' y‖ ≤ R
    · obtain ⟨q, hq, hql⟩ := hQ (ξ w y) (ξ w' y) hin.1 hin.2 ⟨a, a', haa.le⟩
      have h1 : κ ≤ L q w y + L q w' y := by
        rw [hL, hL, ← Finset.sum_add_distrib]
        calc κ = ∑ l, dec.b (y + ι q) i l * κ := by rw [← Finset.sum_mul, dec.sum_one, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun l _ => by
            rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hql l) (dec.nonneg _ _ _)
      have h2 : ∀ v, L q v y ≤ ∑ q ∈ Q, L q v y := fun v =>
        Finset.single_le_sum (f := fun q => L q v y) (fun q _ => hL0 q v y) hq
      have h3 : b ^ 2 * (‖ξ w y‖ + ‖ξ w' y‖) ^ 2 ≤ 4 * b ^ 2 * R ^ 2 := by
        have : (‖ξ w y‖ + ‖ξ w' y‖) ^ 2 ≤ (R + R) ^ 2 := by gcongr; exacts [hin.1, hin.2]
        nlinarith [sq_nonneg b]
      have h4 : 4 * b ^ 2 * R ^ 2 ≤ 4 * b ^ 2 * R ^ 2 / κ * (∑ q ∈ Q, L q w y + ∑ q ∈ Q, L q w' y) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
        exact mul_le_mul_of_nonneg_left (by linarith [h2 w, h2 w']) (by positivity)
      simp only [G]; linarith [hp2 w, hp2 w', mul_add (4 * b ^ 2 * R ^ 2 / κ) (∑ q ∈ Q, L q w y) (∑ q ∈ Q, L q w' y)]
    · have h1 : R ^ 2 ≤ ‖ξ w y‖ ^ 2 + ‖ξ w' y‖ ^ 2 := by
        rw [not_and_or, not_le, not_le] at hin
        rcases hin with h | h
        · nlinarith [sq_nonneg ‖ξ w' y‖]
        · nlinarith [sq_nonneg ‖ξ w y‖]
      have h2 : (‖ξ w y‖ + ‖ξ w' y‖) ^ 2 * R ^ 2 ≤ 4 * (‖ξ w y‖ ^ 4 + ‖ξ w' y‖ ^ 4) := by
        calc _ ≤ (‖ξ w y‖ + ‖ξ w' y‖) ^ 2 * (‖ξ w y‖ ^ 2 + ‖ξ w' y‖ ^ 2) := by gcongr
          _ ≤ (2 * (‖ξ w y‖ ^ 2 + ‖ξ w' y‖ ^ 2)) * (‖ξ w y‖ ^ 2 + ‖ξ w' y‖ ^ 2) := by
            gcongr; nlinarith [sq_nonneg (‖ξ w y‖ - ‖ξ w' y‖)]
          _ ≤ _ := by nlinarith [sq_nonneg (‖ξ w y‖ ^ 2 - ‖ξ w' y‖ ^ 2)]
      have h3 : b ^ 2 * (‖ξ w y‖ + ‖ξ w' y‖) ^ 2 ≤ 4 * b ^ 2 / R ^ 2 * (‖ξ w y‖ ^ 4 + ‖ξ w' y‖ ^ 4) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg b)]
      simp only [G]; linarith [hp1 w, hp1 w', mul_add (4 * b ^ 2 / R ^ 2) (‖ξ w y‖ ^ 4) (‖ξ w' y‖ ^ 4)]
  refine (condVar_le c hTt hGt hpair).trans ?_
  have hsplit : ∀ w, ∫ y, lik (signal c w) y * G w y ∂stdGaussian (Euc n) =
      (M * (a₀ * η)) ^ 2 + 4 * b ^ 2 * R ^ 2 / κ * ∑ q ∈ Q, ∫ y, lik (signal c w) y * L q w y ∂stdGaussian (Euc n) +
      4 * b ^ 2 / R ^ 2 * ∫ y, lik (signal c w) y * ‖ξ w y‖ ^ 4 ∂stdGaussian (Euc n) := by
    intro w
    have j2 : ∀ q, Integrable (fun y => lik (signal c w) y * L q w y) (stdGaussian (Euc n)) :=
      fun q => (hLt q w).integrable_lik _
    exact integral_split (integrable_lik (signal c w)) (integral_lik (signal c w)) j2
      (((hξt w).pow 4).integrable_lik (signal c w)) _ _ _
  simp_rw [hsplit]
  rw [avg_add, avg_add, avg_const, avg_const_mul, avg_const_mul, avg_sum]
  gcongr with q hq
  · have hs : ∀ w, ∫ y, lik (signal c w) y * L q w y ∂stdGaussian (Euc n) ≤
        B * ∫ y, lik (signal c w) y * loss c dec i w y ∂stdGaussian (Euc n) + exp (‖q‖ ^ 2) / B := fun w => by
      have := shift_bound (signal c w) (ι q) (measurable_loss c dec i w) (fun y => loss_nonneg ..)
        (fun y => loss_le_one ..) hB
      rwa [ι.norm_map] at this
    refine (avg_mono hs).trans (le_of_eq ?_)
    rw [avg_add, avg_const_mul, avg_const, regret]
  · refine (avg_mono fun w => integral_fourth ι u hu C c i hc hC w).trans (le_of_eq (avg_const _))

end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
