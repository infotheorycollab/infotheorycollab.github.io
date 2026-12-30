import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.UpperNet

/-!
# Conditional risk bound of the pilot-selected estimator
-/

open scoped BigOperators ENNReal NNReal
open Set Filter Topology

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {k : ℕ} {α : Type*} [Fintype α]

open Classical in
/-- Error budget contributed by coordinate `i`, as a function of the scaled pilot error `S`. -/
noncomputable def budget (T K₁ η ρ' Bk h S : ℝ) : ℝ :=
  2 / T * K₁ + (if T / 2 ≤ |S| then 2 / T * K₁ + T / 2 else 0) +
    (if h / 2 ≤ |S| then (if 2 * T < h then crude η (2 * T) h else 0) else 0) +
    (if T ≤ |S| then Bk else 0) + (if ρ' ≤ |S| then Bk else 0)

open Classical in
/-- Conditional risk of the estimator for a fixed pilot vector `x`. Coordinates with scaled pilot
value at most `T` use the bounded actions `V`; the others use the floored linear statistic. -/
theorem cond_bound {q : α → ℝ} (h0 : ∀ a, 0 ≤ q a) (h1 : ∑ a, q a = 1) {n : ℕ} {T η K₁ ρ A : ℝ}
    (hT : 0 < T) (hη : 0 < η) (hK₁ : 0 ≤ K₁) (hA : 0 ≤ A) (hn : 0 < n)
    (p x : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (X : Fin k → (Fin n → α) → ℝ)
    (hX : ∀ i, EE q n (fun y => (X i y - Real.sqrt n * p i) ^ 2) ≤ K₁)
    (V : (Fin n → α) → Fin k → ℝ) (hV : ∀ y i, η ≤ V y i ∧ V y i ≤ 2 * T)
    (hcore : (∀ i, |x i - p i| < ρ) →
      (∀ i ∈ Finset.univ.filter (fun i => Real.sqrt n * x i ≤ T), Real.sqrt n * p i ≤ 2 * T) →
      EE q n (fun y => ∑ i ∈ Finset.univ.filter (fun i => Real.sqrt n * x i ≤ T),
        phi (Real.sqrt n * p i) (V y i)) ≤ A) :
    EE q n (fun y => ∑ i, phi (Real.sqrt n * p i)
      (if Real.sqrt n * x i ≤ T then V y i else max (T / 2) (X i y))) ≤
      A + ∑ i, budget T K₁ η (ρ * Real.sqrt n) (k * crude η (2 * T) (2 * T)) (Real.sqrt n * p i)
        (Real.sqrt n * (x i - p i)) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  set s := Real.sqrt n
  let h : Fin k → ℝ := fun i => s * p i
  let S : Fin k → ℝ := fun i => s * (x i - p i)
  have hh : ∀ i, 0 ≤ h i := fun i => mul_nonneg hs.le (hp i)
  have hSx : ∀ i, s * x i = h i + S i := fun i => by simp only [h, S]; ring
  set Z := Finset.univ.filter (fun i => s * x i ≤ T)
  set Bk := k * crude η (2 * T) (2 * T)
  have h2T : 0 ≤ 2 * T := by linarith
  have hcr : 0 ≤ crude η (2 * T) (2 * T) := crude_nonneg h2T h2T
  have hBk : 0 ≤ Bk := by positivity
  have hc1 : 0 ≤ 2 / T * K₁ := by positivity
  -- three nonnegative partial budgets
  let b₁ : Fin k → ℝ := fun i => 2 / T * K₁ + (if T / 2 ≤ |S i| then 2 / T * K₁ + T / 2 else 0)
  let b₂ : Fin k → ℝ := fun i => if h i / 2 ≤ |S i| then (if 2 * T < h i then crude η (2 * T) (h i) else 0) else 0
  let b₃ : Fin k → ℝ := fun i => (if T ≤ |S i| then Bk else 0)
  let b₄ : Fin k → ℝ := fun i => (if ρ * s ≤ |S i| then Bk else 0)
  have hb₁ : ∀ i, 0 ≤ b₁ i := fun i => by simp only [b₁]; split_ifs <;> positivity
  have hb₂ : ∀ i, 0 ≤ b₂ i := fun i => by
    simp only [b₂]; split_ifs <;> first | exact crude_nonneg h2T (hh i) | exact le_rfl
  have hb₃ : ∀ i, 0 ≤ b₃ i := fun i => by simp only [b₃]; split_ifs <;> first | exact hBk | exact le_rfl
  have hb₄ : ∀ i, 0 ≤ b₄ i := fun i => by simp only [b₄]; split_ifs <;> first | exact hBk | exact le_rfl
  have hbud : ∑ i, budget T K₁ η (ρ * s) Bk (h i) (S i) =
      ∑ i, b₁ i + (∑ i, b₂ i + ∑ i, b₃ i + ∑ i, b₄ i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [budget, b₁, b₂, b₃, b₄]; ring
  have hsplit : ∀ y, ∑ i, phi (h i) (if s * x i ≤ T then V y i else max (T / 2) (X i y)) =
      ∑ i ∈ Z, phi (h i) (V y i) +
        ∑ i ∈ Finset.univ.filter (fun i => ¬ s * x i ≤ T), phi (h i) (max (T / 2) (X i y)) := by
    intro y
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => s * x i ≤ T)]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_filter.mp hi).2]
    · exact Finset.sum_congr rfl fun i hi => by rw [if_neg (Finset.mem_filter.mp hi).2]
  -- unselected coordinates
  have hpart2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ s * x i ≤ T),
      EE q n (fun y => phi (h i) (max (T / 2) (X i y))) ≤ ∑ i, b₁ i := by
    refine (Finset.sum_le_sum fun i hi => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => hb₁ i)
    have hi' : T < h i + S i := by rw [← hSx]; exact not_le.mp (Finset.mem_filter.mp hi).2
    have hq : EE q n (fun y => 2 / T * (X i y - h i) ^ 2) ≤ 2 / T * K₁ := by
      rw [EE_const_mul]; exact mul_le_mul_of_nonneg_left (hX i) (by positivity)
    rcases le_total (T / 2) (h i) with hc | hc
    · refine ((EE_mono h0 fun y => phi_floor_large hT hc).trans hq).trans ?_
      simp only [b₁]; split_ifs
      · have : 0 ≤ 2 / T * K₁ + T / 2 := by positivity
        linarith
      · linarith
    · have hS : T / 2 ≤ |S i| := le_trans (by linarith) (le_abs_self _)
      have h3 : EE q n (fun y => phi (h i) (max (T / 2) (X i y))) ≤ 2 / T * K₁ + T / 2 := by
        refine (EE_mono h0 fun y => phi_floor_small hT (hh i) hc).trans ?_
        rw [EE_add, EE_const h1]; linarith
      refine h3.trans ?_
      simp only [b₁, if_pos hS]; linarith
  -- selected coordinates
  have hpart1 : EE q n (fun y => ∑ i ∈ Z, phi (h i) (V y i)) ≤
      A + (∑ i, b₂ i + ∑ i, b₃ i + ∑ i, b₄ i) := by
    have s2 : 0 ≤ ∑ i, b₂ i := Finset.sum_nonneg fun i _ => hb₂ i
    have s3 : 0 ≤ ∑ i, b₃ i := Finset.sum_nonneg fun i _ => hb₃ i
    have s4 : 0 ≤ ∑ i, b₄ i := Finset.sum_nonneg fun i _ => hb₄ i
    by_cases hg1 : ∀ i, |x i - p i| < ρ
    · by_cases hg2 : ∀ i ∈ Z, h i ≤ 2 * T
      · have := hcore hg1 hg2
        linarith
      · push Not at hg2
        obtain ⟨i₀, hi₀, hlarge⟩ := hg2
        have hsel : h i₀ + S i₀ ≤ T := by rw [← hSx]; exact (Finset.mem_filter.mp hi₀).2
        have hS : T ≤ |S i₀| := le_trans (by linarith) (neg_le_abs (S i₀))
        have hb : Bk ≤ ∑ i, b₃ i := by
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun i _ => hb₃ i) (Finset.mem_univ i₀))
          simp only [b₃, if_pos hS]
        have := crude_part h0 h1 hT hη hh V hV hSx Z rfl
        linarith
    · push Not at hg1
      obtain ⟨i₀, hi₀⟩ := hg1
      have hS : ρ * s ≤ |S i₀| := by
        simp only [S]; rw [abs_mul, abs_of_pos hs, mul_comm]; exact mul_le_mul_of_nonneg_left hi₀ hs.le
      have hb : Bk ≤ ∑ i, b₄ i := by
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun i _ => hb₄ i) (Finset.mem_univ i₀))
        simp only [b₄, if_pos hS]
      have := crude_part h0 h1 hT hη hh V hV hSx Z rfl
      linarith
  calc _ = EE q n (fun y => ∑ i ∈ Z, phi (h i) (V y i) +
        ∑ i ∈ Finset.univ.filter (fun i => ¬ s * x i ≤ T), phi (h i) (max (T / 2) (X i y))) :=
        congrArg (EE q n) (funext hsplit)
    _ ≤ A + (∑ i, b₁ i + (∑ i, b₂ i + ∑ i, b₃ i + ∑ i, b₄ i)) := by
        rw [EE_add]
        refine (add_le_add hpart1 ((EE_sum (q := q) (n := n) _
          fun i y => phi (h i) (max (T / 2) (X i y))).le.trans hpart2)).trans (by linarith)
    _ = _ := by rw [← hbud]
where
  crude_part {q : α → ℝ} (h0 : ∀ a, 0 ≤ q a) (h1 : ∑ a, q a = 1) {n : ℕ} {T η s : ℝ}
      (hT : 0 < T) (hη : 0 < η) {h S x : Fin k → ℝ} (hh : ∀ i, 0 ≤ h i)
      (V : (Fin n → α) → Fin k → ℝ) (hV : ∀ y i, η ≤ V y i ∧ V y i ≤ 2 * T)
      (hSx : ∀ i, s * x i = h i + S i) (Z : Finset (Fin k))
      (hZ : Z = Finset.univ.filter (fun i => s * x i ≤ T)) :
      EE q n (fun y => ∑ i ∈ Z, phi (h i) (V y i)) ≤ k * crude η (2 * T) (2 * T) +
        ∑ i, (if h i / 2 ≤ |S i| then (if 2 * T < h i then crude η (2 * T) (h i) else 0) else 0) := by
    have h2T : 0 ≤ 2 * T := by linarith
    have hcr : 0 ≤ crude η (2 * T) (2 * T) := crude_nonneg h2T h2T
    have hb : ∀ i, 0 ≤ (if h i / 2 ≤ |S i| then (if 2 * T < h i then crude η (2 * T) (h i) else 0) else 0) :=
      fun i => by split_ifs <;> first | exact crude_nonneg h2T (hh i) | exact le_rfl
    calc EE q n (fun y => ∑ i ∈ Z, phi (h i) (V y i))
        ≤ EE q n (fun _ => ∑ i ∈ Z, crude η (2 * T) (h i)) := EE_mono h0 fun y =>
          Finset.sum_le_sum fun i _ => phi_le_crude hη (hh i) (hV y i).1 (hV y i).2
      _ = ∑ i ∈ Z, crude η (2 * T) (h i) := EE_const h1 _
      _ ≤ ∑ i ∈ Z, (crude η (2 * T) (2 * T) +
          (if h i / 2 ≤ |S i| then (if 2 * T < h i then crude η (2 * T) (h i) else 0) else 0)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [hZ] at hi
          have hsel : h i + S i ≤ T := by rw [← hSx]; exact (Finset.mem_filter.mp hi).2
          rcases le_or_gt (h i) (2 * T) with hc | hc
          · have := crude_mono (B := 2 * T) hη (hh i) hc
            linarith [hb i]
          · have hS : h i / 2 ≤ |S i| := le_trans (by linarith) (neg_le_abs (S i))
            rw [if_pos hS, if_pos hc]; linarith
      _ ≤ ∑ i, (crude η (2 * T) (2 * T) +
          (if h i / 2 ≤ |S i| then (if 2 * T < h i then crude η (2 * T) (h i) else 0) else 0)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
            add_nonneg hcr (hb i)
      _ = _ := by simp [Finset.sum_add_distrib]

open Classical in
/-- Expected budget over the pilot sample, by Chebyshev's inequality. -/
theorem budget_mean {q : α → ℝ} (h0 : ∀ a, 0 ≤ q a) (h1 : ∑ a, q a = 1) {n : ℕ}
    {T K₁ η ρ' Bk h V : ℝ} (hT : 0 < T) (hη : 0 < η) (hK₁ : 0 ≤ K₁) (hρ : 0 < ρ') (hBk : 0 ≤ Bk)
    (S : (Fin n → α) → ℝ) (hS : EE q n (fun y => S y ^ 2) ≤ V) :
    EE q n (fun y => budget T K₁ η ρ' Bk h (S y)) ≤ 2 / T * K₁ +
      (2 / T * K₁ + T / 2) * (V / (T / 2) ^ 2) + 4 * V * (2 / (Real.sqrt η * Real.sqrt T) + 1 / T) +
      Bk * (V / T ^ 2) + Bk * (V / ρ' ^ 2) := by
  have hV : 0 ≤ V := (EE_nonneg h0 fun y => sq_nonneg _).trans hS
  simp only [budget]
  rw [EE_add, EE_add, EE_add, EE_add, EE_const h1]
  have e1 := EE_cheb (P := fun y => T / 2 ≤ |S y|) h0 (half_pos hT)
    (by positivity : 0 ≤ 2 / T * K₁ + T / 2) (fun y hy => hy) hS
  have e3 := EE_cheb (P := fun y => T ≤ |S y|) h0 hT hBk (fun y hy => hy) hS
  have e4 := EE_cheb (P := fun y => ρ' ≤ |S y|) h0 hρ hBk (fun y hy => hy) hS
  have e2 : EE q n (fun y => if h / 2 ≤ |S y| then (if 2 * T < h then crude η (2 * T) h else 0) else 0) ≤
      4 * V * (2 / (Real.sqrt η * Real.sqrt T) + 1 / T) := by
    by_cases hc : 2 * T < h
    · have hh : 0 < h := by linarith
      simp only [if_pos hc]
      refine (EE_cheb (P := fun y => h / 2 ≤ |S y|) h0 (half_pos hh)
        (crude_nonneg (by linarith : 0 ≤ 2 * T) hh.le) (fun y hy => hy) hS).trans ?_
      have hsη := Real.sqrt_pos.mpr hη
      have hsT := Real.sqrt_pos.mpr hT
      have hsh := Real.sqrt_pos.mpr hh
      have a1 : crude η (2 * T) h * (V / (h / 2) ^ 2) =
          4 * V * (2 * Real.sqrt (h / η) / h + 2 * T / h ^ 2) := by
        unfold crude; field_simp; ring
      rw [a1]
      have a2 : 2 * Real.sqrt (h / η) / h ≤ 2 / (Real.sqrt η * Real.sqrt T) := by
        have b1 : 2 * Real.sqrt (h / η) / h = 2 / (Real.sqrt η * Real.sqrt h) := by
          rw [Real.sqrt_div hh.le]
          nth_rewrite 2 [← Real.mul_self_sqrt hh.le]
          field_simp
        rw [b1]
        have b2 : Real.sqrt T ≤ Real.sqrt h := Real.sqrt_le_sqrt (by linarith)
        gcongr
      have a3 : 2 * T / h ^ 2 ≤ 1 / T := by
        rw [div_le_div_iff₀ (by positivity) hT]; nlinarith
      gcongr
    · simp only [if_neg hc, ite_self]
      rw [EE_const h1]; positivity
  linarith

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
