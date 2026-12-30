import InfoTheory.PaperProofs.LessNoisyBcFourReceiversSupport.Region

/-! Fano's inequality for the four decoders of a block code. -/

noncomputable section
namespace InfoTheory.PaperProofs.LessNoisyBcFourReceivers
open InfoTheory.Problems.LessNoisyBcFourReceivers InfoTheory.Bridge

variable {X Y Y' Y₁ Y₂ Y₃ Y₄ D U Q : Type} [Fintype X] [Fintype Y] [Fintype Y'] [Fintype Y₁]
  [Fintype Y₂] [Fintype Y₃] [Fintype Y₄] [Fintype D] [Fintype U] [Fintype Q]

/-- Unnormalized Fano inequality with a uniform message. -/
lemma fano_mi [DecidableEq D] [Nonempty D] (m : D → Y → ℝ) (hm : ∀ d y, 0 ≤ m d y) {c : ℝ} (hc : 0 < c)
    (hr : ∀ d, ∑ y, m d y = c) (dec : Y → D) :
    c * Fintype.card D * (log2 (Fintype.card D) - 1) -
      log2 (Fintype.card D) * ∑ d, ∑ y, (if dec y ≠ d then m d y else 0) ≤ mi m := by
  let N : ℝ := Fintype.card D
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hcN : 0 < c * N := mul_pos hc hN
  let P : ProbDist (D × Y) :=
    { pmf := fun p => m p.1 p.2 / (c * N)
      nonneg := fun p => div_nonneg (hm _ _) hcN.le
      sum_one := by
        rw [← Finset.sum_div, Fintype.sum_prod_type]
        simp only [hr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [mul_comm]
        exact div_self hcN.ne' }
  have e : mi m = c * N * mutualInfo P := by
    rw [← mi_dist, ← mi_smul hcN.le fun _ _ => P.nonneg _]
    congr 1
    funext d y
    exact (mul_div_cancel₀ _ hcN.ne').symm
  have hf := fano_inequality_card P dec
  have hb := Known.binaryEntropy_le_one (estErrorProb_nonneg P dec) (estErrorProb_le_one P dec)
  have h1 : P.fst = ProbDist.uniform := by
    have : P.fst.pmf = (ProbDist.uniform : ProbDist D).pmf := by
      funext d
      change ∑ y, m d y / (c * N) = 1 / N
      rw [← Finset.sum_div, hr]
      field_simp
    cases h : P.fst; cases h' : (ProbDist.uniform : ProbDist D)
    simp_all
  have h2 : shannonEntropy P.fst = log2 N := by rw [h1]; exact Known.shannonEntropy_uniform
  have h3 : estErrorProb P dec * (c * N) = ∑ d, ∑ y, (if dec y ≠ d then m d y else 0) := by
    unfold estErrorProb
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : dec y = d
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, if_true]
      exact div_mul_cancel₀ _ hcN.ne'
  have h4 : log2 N - 1 - estErrorProb P dec * log2 N ≤ mutualInfo P := by
    unfold mutualInfo
    unfold condEntropy at hf
    rw [h2]
    change _ ≤ _ + _ * log2 N at hf
    linarith
  rw [e, ← h3]
  have := mul_le_mul_of_nonneg_left h4 hcN.le
  change c * N * (log2 N - 1) - log2 N * (estErrorProb P dec * (c * N)) ≤ _
  linarith

open Classical in
/-- Marginalizing the outputs of a memoryless block channel letter by letter. -/
lemma power_marg (W : DMC X Y) (W' : DMC X Y') (π : Y → Y')
    (h : ∀ x y', (∑ y, if π y = y' then W.trans x y else 0) = W'.trans x y') {n : ℕ}
    (x : Fin n → X) (g : (Fin n → Y') → Prop) [DecidablePred g] :
    ∑ y, (if g (fun i => π (y i)) then (W.power n).trans x y else 0) =
      ∑ y', (if g y' then (W'.power n).trans x y' else 0) := by
  have k (y' : Fin n → Y') : (W'.power n).trans x y' =
      ∑ y : Fin n → Y, if (∀ i, π (y i) = y' i) then (W.power n).trans x y else 0 := by
    change ∏ i, W'.trans (x i) (y' i) = _
    simp only [← h]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.prod_ite_zero]
    simp [DMC.power]
  simp only [k]
  have : ∀ y' : Fin n → Y', (if g y' then ∑ y : Fin n → Y,
      (if (∀ i, π (y i) = y' i) then (W.power n).trans x y else 0) else 0) =
      ∑ y : Fin n → Y, if (fun i => π (y i)) = y' then
        (if g (fun i => π (y i)) then (W.power n).trans x y else 0) else 0 := by
    intro y'
    by_cases hg : g y'
    · rw [if_pos hg]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases e : (fun i => π (y i)) = y'
      · subst e; simp [hg]
      · rw [if_neg e, if_neg fun h => e (funext h)]
    · rw [if_neg hg]
      symm
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases e : (fun i => π (y i)) = y'
      · subst e; simp [hg]
      · rw [if_neg e]
  simp only [this]
  rw [Finset.sum_comm]
  simp

open Classical in
lemma marg_eq1 (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) (x : X) (y : Y₁) :
    (∑ z, if z.1 = y then W.trans x z else 0) = (bc4Marg1 W).trans x y := by
  simp only [bc4Marg1, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single y]
  · simp
  · intro b _ hb; simp [hb]
  · simp

open Classical in
lemma marg_eq2 (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) (x : X) (y : Y₂) :
    (∑ z, if z.2.1 = y then W.trans x z else 0) = (bc4Marg2 W).trans x y := by
  simp only [bc4Marg2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_eq_single y]
  · simp
  · intro b _ hb; simp [hb]
  · simp

open Classical in
lemma marg_eq3 (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) (x : X) (y : Y₃) :
    (∑ z, if z.2.2.1 = y then W.trans x z else 0) = (bc4Marg3 W).trans x y := by
  simp only [bc4Marg3, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_eq_single y]
  · simp
  · intro b _ hb; simp [hb]
  · simp

open Classical in
lemma marg_eq4 (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) (x : X) (y : Y₄) :
    (∑ z, if z.2.2.2 = y then W.trans x z else 0) = (bc4Marg4 W).trans x y := by
  simp only [bc4Marg4, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_eq_single y]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- Average error probability of a four-receiver block code. -/
def codeErr (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) {n : ℕ} {M₁ M₂ M₃ M₄ : ℕ}
    (enc : Fin M₁ → Fin M₂ → Fin M₃ → Fin M₄ → Fin n → X)
    (dec₁ : (Fin n → Y₁) → Fin M₁) (dec₂ : (Fin n → Y₂) → Fin M₂)
    (dec₃ : (Fin n → Y₃) → Fin M₃) (dec₄ : (Fin n → Y₄) → Fin M₄) : ℝ :=
  ((1 : ℝ) / ((M₁ * M₂ * M₃ * M₄ : ℕ) : ℝ)) *
    ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ m₃ : Fin M₃, ∑ m₄ : Fin M₄,
      ∑ y : Fin n → Y₁ × Y₂ × Y₃ × Y₄,
        if dec₁ (fun i => (y i).1) ≠ m₁ ∨ dec₂ (fun i => (y i).2.1) ≠ m₂ ∨
           dec₃ (fun i => (y i).2.2.1) ≠ m₃ ∨ dec₄ (fun i => (y i).2.2.2) ≠ m₄
        then (W.power n).trans (enc m₁ m₂ m₃ m₄) y else 0

lemma sum_ite_le {ι : Type} [Fintype ι] {p q : ι → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ i, p i → q i) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ i, (if p i then f i else 0) ≤ ∑ i, if q i then f i else 0 := by
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hp : p i
  · rw [if_pos hp, if_pos (h i hp)]
  · rw [if_neg hp]; split_ifs
    · exact hf i
    · exact le_rfl

open Classical in
/-- Input vector that puts mass `c` at `x`. -/
def pt (x : X) (c : ℝ) : X → ℝ := Pi.single x c

lemma pt_nonneg (x : X) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ pt x c := by
  classical
  exact Pi.single_nonneg.mpr hc

lemma out_pt (A : DMC X Y) (x : X) (c : ℝ) (y : Y) : out A (pt x c) y = c * A.trans x y := by
  classical
  simp [out, pt, Pi.single_apply, ite_mul]

open Classical in
lemma prof_pt (A : DMC X Y) (x : X) {c : ℝ} (hc : 0 ≤ c) : prof A (pt x c) = 0 := by
  unfold pt; exact prof_point A x hc

lemma pt_total (x : X) (c : ℝ) : ∑ z, pt x c z = c := by
  classical
  simp [pt, Pi.single_apply]

/-- Fano's inequality for one message `d`, given earlier messages `b`, with the remaining
messages `r` averaged out. All messages are uniform and independent. -/
lemma fano_level {B R : Type} [DecidableEq D] [Fintype B] [Fintype R] [Nonempty B] [Nonempty D] [Nonempty R]
    (A : DMC X Y) (x : B → D → R → X) {w e : ℝ}
    (hw : w * (Fintype.card B * (Fintype.card D * Fintype.card R)) = 1) (dec : Y → D)
    (he : w * ∑ b, ∑ d, ∑ r, ∑ y, (if dec y ≠ d then A.trans (x b d r) y else 0) ≤ e) :
    (1 - e) * log2 (Fintype.card D) - 1 ≤
      ∑ b, gap (prof A) (fun d => ∑ r, pt (x b d r) w) := by
  have cB : (0:ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  have cD : (0:ℝ) < Fintype.card D := Nat.cast_pos.mpr Fintype.card_pos
  have cR : (0:ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
  have w0 : 0 < w := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h)
      (by positivity : (0:ℝ) ≤ Fintype.card B * (Fintype.card D * Fintype.card R))
    linarith
  have lg : 0 ≤ log2 (Fintype.card D : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card D)))
      (Real.log_pos one_lt_two).le
  have v0 (b d) : 0 ≤ ∑ r, pt (x b d r) w := Finset.sum_nonneg fun r _ => pt_nonneg _ w0.le
  have f (b : B) := fano_mi (fun d => out A (∑ r, pt (x b d r) w))
    (fun d => out_nonneg A (v0 b d)) (mul_pos w0 cR)
    (fun d => by
      rw [out_total, mass_sum]
      simp only [pt_total, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring) dec
  simp only [← gap_prof] at f
  refine le_trans ?_ (Finset.sum_le_sum fun b _ => f b)
  have t : ∑ b, ∑ d, ∑ y, (if dec y ≠ d then out A (∑ r, pt (x b d r) w) y else 0) =
      w * ∑ b, ∑ d, ∑ r, ∑ y, (if dec y ≠ d then A.trans (x b d r) y else 0) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : dec y = d
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, if_true, out_sum, out_pt]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, t]
  have a := mul_le_mul_of_nonneg_left he lg
  have b : (Fintype.card B : ℝ) * (w * Fintype.card R * Fintype.card D *
      (log2 (Fintype.card D) - 1)) = log2 (Fintype.card D) - 1 := by
    linear_combination (log2 (Fintype.card D : ℝ) - 1) * hw
  linarith

lemma sum_rev {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d := by
  have h2 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (g : α → β → γ → ℝ) :
      ∑ a, ∑ b, ∑ c, g a b c = ∑ c, ∑ a, ∑ b, g a b c :=
    (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
  calc _ = ∑ a, ∑ d, ∑ b, ∑ c, f a b c d := Finset.sum_congr rfl fun a _ => h2 _
    _ = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := Finset.sum_comm
    _ = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun d _ => h2 _
    _ = _ := Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm

section code
variable (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) {n M₁ M₂ M₃ M₄ : ℕ}
  (enc : Fin M₁ → Fin M₂ → Fin M₃ → Fin M₄ → Fin n → X)

/-- The tower of block input vectors generated by a code. -/
def codeTower (k : Fin M₄) (l : Fin M₃) (m : Fin M₂) : (Fin n → X) → ℝ :=
  ∑ i : Fin M₁, pt (enc i m l k) ((1 : ℝ) / ((M₁ * M₂ * M₃ * M₄ : ℕ) : ℝ))

lemma codeTower_nonneg (k l m) : 0 ≤ codeTower enc k l m :=
  Finset.sum_nonneg fun i _ => pt_nonneg _ (by positivity)

set_option maxHeartbeats 1000000 in
/-- The four Fano bounds of a block code. -/
theorem code_fano [NeZero M₁] [NeZero M₂] [NeZero M₃] [NeZero M₄]
    (dec₁ : (Fin n → Y₁) → Fin M₁) (dec₂ : (Fin n → Y₂) → Fin M₂)
    (dec₃ : (Fin n → Y₃) → Fin M₃) (dec₄ : (Fin n → Y₄) → Fin M₄) {e : ℝ}
    (he : codeErr W enc dec₁ dec₂ dec₃ dec₄ ≤ e) {a₁ a₂ a₃ a₄ : ℝ}
    (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (h3 : 0 ≤ a₃) (h4 : 0 ≤ a₄) :
    a₁ * ((1 - e) * log2 M₁ - 1) + a₂ * ((1 - e) * log2 M₂ - 1) +
      a₃ * ((1 - e) * log2 M₃ - 1) + a₄ * ((1 - e) * log2 M₄ - 1) ≤
    tv (fun v => a₁ * prof ((bc4Marg1 W).power n) v) (fun v => a₂ * prof ((bc4Marg2 W).power n) v)
      (fun v => a₃ * prof ((bc4Marg3 W).power n) v) (fun v => a₄ * prof ((bc4Marg4 W).power n) v)
      (codeTower enc) := by
  classical
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (1:ℝ) / ((M₁ * M₂ * M₃ * M₄ : ℕ) : ℝ) := ⟨_, rfl⟩
  have p1 : (M₁:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M₁)
  have p2 : (M₂:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M₂)
  have p3 : (M₃:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M₃)
  have p4 : (M₄:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M₄)
  have w0 : 0 ≤ w := by rw [hw]; positivity
  have ew : w = 1 / (M₁ * M₂ * M₃ * M₄) := by rw [hw]; push_cast; rfl
  have er0 (i j l k) (y : Fin n → Y₁ × Y₂ × Y₃ × Y₄) :
    0 ≤ (W.power n).trans (enc i j l k) y := (W.power n).nonneg _ _
  unfold codeErr at he
  rw [sum_rev, ← hw] at he
  have E1 : w * ∑ k, ∑ l, ∑ j, ∑ i, ∑ y, (if dec₁ y ≠ i then
      ((bc4Marg1 W).power n).trans (enc i j l k) y else 0) ≤ e := by
    refine (mul_le_mul_of_nonneg_left ?_ w0).trans he
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun i _ => ?_
    rw [← power_marg W (bc4Marg1 W) (fun y => y.1)
      (marg_eq1 W) _ fun y => dec₁ y ≠ i]
    exact sum_ite_le (fun y h => Or.inl h) (er0 i j l k)
  have E2 : w * ∑ k, ∑ l, ∑ j, ∑ i, ∑ y, (if dec₂ y ≠ j then
      ((bc4Marg2 W).power n).trans (enc i j l k) y else 0) ≤ e := by
    refine (mul_le_mul_of_nonneg_left ?_ w0).trans he
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun i _ => ?_
    rw [← power_marg W (bc4Marg2 W) (fun y => y.2.1)
      (marg_eq2 W) _ fun y => dec₂ y ≠ j]
    exact sum_ite_le (fun y h => Or.inr (Or.inl h)) (er0 i j l k)
  have E3 : w * ∑ k, ∑ l, ∑ j, ∑ i, ∑ y, (if dec₃ y ≠ l then
      ((bc4Marg3 W).power n).trans (enc i j l k) y else 0) ≤ e := by
    refine (mul_le_mul_of_nonneg_left ?_ w0).trans he
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun i _ => ?_
    rw [← power_marg W (bc4Marg3 W) (fun y => y.2.2.1)
      (marg_eq3 W) _ fun y => dec₃ y ≠ l]
    exact sum_ite_le (fun y h => Or.inr (Or.inr (Or.inl h))) (er0 i j l k)
  have E4 : w * ∑ k, ∑ l, ∑ j, ∑ i, ∑ y, (if dec₄ y ≠ k then
      ((bc4Marg4 W).power n).trans (enc i j l k) y else 0) ≤ e := by
    refine (mul_le_mul_of_nonneg_left ?_ w0).trans he
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ =>
      Finset.sum_le_sum fun i _ => ?_
    rw [← power_marg W (bc4Marg4 W) (fun y => y.2.2.2)
      (marg_eq4 W) _ fun y => dec₄ y ≠ k]
    exact sum_ite_le (fun y h => Or.inr (Or.inr (Or.inr h))) (er0 i j l k)
  have F1 := fano_level (B := Fin M₄ × Fin M₃ × Fin M₂) (R := Unit) (e := e) (w := w)
    ((bc4Marg1 W).power n) (fun b i _ => enc i b.2.2 b.2.1 b.1)
    (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, Nat.cast_mul, Nat.cast_one]
        rw [ew]; field_simp) dec₁ (by
      simp only [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
      exact E1)
  have F2 := fano_level (B := Fin M₄ × Fin M₃) (R := Fin M₁) (e := e) (w := w)
    ((bc4Marg2 W).power n) (fun b j i => enc i j b.2 b.1)
    (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, Nat.cast_mul, Nat.cast_one]
        rw [ew]; field_simp) dec₂ (by
      simp only [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
      exact E2)
  have F3 := fano_level (B := Fin M₄) (R := Fin M₂ × Fin M₁) (e := e) (w := w)
    ((bc4Marg3 W).power n) (fun b l r => enc r.2 r.1 l b)
    (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, Nat.cast_mul, Nat.cast_one]
        rw [ew]; field_simp) dec₃ (by
      simp only [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
      exact E3)
  have F4 := fano_level (B := Unit) (R := Fin M₃ × Fin M₂ × Fin M₁) (e := e) (w := w)
    ((bc4Marg4 W).power n) (fun _ k r => enc r.2.2 r.2.1 r.1 k)
    (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, Nat.cast_mul, Nat.cast_one]
        rw [ew]; field_simp) dec₄ (by
      simp only [Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton]
      exact E4)
  have z (A : DMC (Fin n → X) (Fin n → Y₁)) (x : Fin n → X) : prof A (pt x w) = 0 :=
    prof_pt A x w0
  have tw (k l m) : ∑ i, pt (enc i m l k) w = codeTower enc k l m := by
    rw [hw]; rfl
  simp only [gap, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, z,
    Finset.sum_const_zero, sub_zero, tw, Fintype.card_fin, Finset.sum_sub_distrib] at F1 F2 F3 F4
  have G1 := mul_le_mul_of_nonneg_left F1 h1
  have G2 := mul_le_mul_of_nonneg_left F2 h2
  have G3 := mul_le_mul_of_nonneg_left F3 h3
  have G4 := mul_le_mul_of_nonneg_left F4 h4
  unfold tv
  simp only [← Finset.mul_sum]
  linarith

lemma codeTower_mass [NeZero M₁] [NeZero M₂] [NeZero M₃] [NeZero M₄] :
    mass (codeTower enc) = 1 := by
  have p1 : (M₁:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M₁)
  have p2 : (M₂:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M₂)
  have p3 : (M₃:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M₃)
  have p4 : (M₄:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M₄)
  unfold mass codeTower
  simp only [mass_sum, pt_total, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
end code

/-- Rounded message-set size. -/
def size (n : ℕ) (r : ℝ) : ℕ := Nat.max 1 (Nat.floor ((2:ℝ)^((n:ℝ)*r)))

lemma size_log (n : ℕ) (r : ℝ) : (n:ℝ)*r - 1 ≤ log2 (size n r) := by
  let z := (2:ℝ)^((n:ℝ)*r)
  have h1 : (1:ℝ) ≤ size n r := by exact_mod_cast Nat.le_max_left _ _
  have hm : (Nat.floor z : ℝ) ≤ size n r := by exact_mod_cast Nat.le_max_right _ _
  have hz : 0 < z := by positivity
  have hlo : z ≤ 2 * (size n r : ℝ) := by linarith [Nat.sub_one_lt_floor z]
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := Real.log_le_log hz hlo
  rw [Real.log_mul two_ne_zero (by linarith), Real.log_rpow two_pos] at h
  unfold log2
  rw [le_div_iff₀ h2]
  linarith

/-- A block bound on every weighted sum of rates bounds every achievable rate vector. -/
theorem rate_le_of_bnd (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) {a₁ a₂ a₃ a₄ g : ℝ}
    (h1 : 0 ≤ a₁) (h2 : 0 ≤ a₂) (h3 : 0 ≤ a₃) (h4 : 0 ≤ a₄)
    (hb : ∀ n : ℕ, Bnd ((bc4Marg1 W).power n) ((bc4Marg2 W).power n) ((bc4Marg3 W).power n)
      ((bc4Marg4 W).power n) a₁ a₂ a₃ a₄ (n * g))
    {r₁ r₂ r₃ r₄ : ℝ} (hr : IsBC4Achievable W r₁ r₂ r₃ r₄) :
    a₁ * r₁ + a₂ * r₂ + a₃ * r₃ + a₄ * r₄ ≤ g := by
  obtain ⟨p1, p2, p3, p4, hr⟩ := hr
  let s := a₁ * r₁ + a₂ * r₂ + a₃ * r₃ + a₄ * r₄
  let b := a₁ + a₂ + a₃ + a₄
  have hs : 0 ≤ s := by positivity
  have hb0 : 0 ≤ b := by positivity
  -- for every error level, compare at large blocklength
  have key (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) : (1 - e) * s ≤ g := by
    obtain ⟨N, hN⟩ := hr e he
    apply le_of_forall_pos_le_add
    intro δ hδ
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * b / δ)
    let n := N + k + 1
    have n0 : (0:ℝ) < n := by positivity
    have hn : 2 * b ≤ n * δ := by
      have : (k:ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
      exact (div_le_iff₀ hδ).mp (hk.le.trans this)
    obtain ⟨enc, d₁, d₂, d₃, d₄, herr⟩ := hN n (by omega)
    have nz (r : ℝ) : NeZero (Nat.max 1 (Nat.floor ((2:ℝ)^((n:ℝ)*r)))) :=
      ⟨(lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)).ne'⟩
    have := nz r₁; have := nz r₂; have := nz r₃; have := nz r₄
    have A := code_fano W enc d₁ d₂ d₃ d₄ (e := e) (by
      refine le_trans (le_of_eq ?_) herr
      unfold codeErr
      congr 1) h1 h2 h3 h4
    have B := hb n _ _ _ (codeTower enc) (codeTower_nonneg enc)
    rw [codeTower_mass, mul_one] at B
    have C := A.trans B
    have sz {a r : ℝ} (ha : 0 ≤ a) : a * ((1 - e) * (n * r) - 2) ≤
        a * ((1 - e) * log2 (size n r) - 1) := by
      apply mul_le_mul_of_nonneg_left _ ha
      have := mul_le_mul_of_nonneg_left (size_log n r) (by linarith : 0 ≤ 1 - e)
      linarith
    have D := add_le_add (add_le_add (add_le_add (sz (r := r₁) h1) (sz (r := r₂) h2))
      (sz (r := r₃) h3)) (sz (r := r₄) h4)
    have E : (n:ℝ) * ((1 - e) * s) ≤ n * (g + δ) := by
      have : n * ((1 - e) * s) - 2 * b ≤ n * g := by
        refine le_trans (le_of_eq ?_) (D.trans C)
        simp only [s, b]
        ring
      linarith
    exact le_of_mul_le_mul_left E n0
  apply le_of_forall_pos_le_add
  intro δ hδ
  have d1 : 0 < δ / (s + δ) := by positivity
  have d2 : δ / (s + δ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have := key _ d1 d2
  have d3 : δ / (s + δ) * s ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end InfoTheory.PaperProofs.LessNoisyBcFourReceivers
end
