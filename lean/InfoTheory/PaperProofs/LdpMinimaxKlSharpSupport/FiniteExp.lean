import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.ChannelRisk

/-!
# Finite expectations over i.i.d. samples, Chebyshev bounds, and two-stage estimators
-/

open scoped BigOperators ENNReal NNReal
open Set Filter Topology

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {α : Type*} [Fintype α]

/-- `E_{Yⁿ ~ q^{⊗n}} f(Yⁿ)`. -/
def EE (q : α → ℝ) (n : ℕ) (f : (Fin n → α) → ℝ) : ℝ := ∑ y, (∏ r, q (y r)) * f y

section
variable {q : α → ℝ} (h0 : ∀ a, 0 ≤ q a) (h1 : ∑ a, q a = 1) {n : ℕ}
include h0

lemma EE_mono {f g : (Fin n → α) → ℝ} (h : ∀ y, f y ≤ g y) : EE q n f ≤ EE q n g :=
  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (Finset.prod_nonneg fun _ _ => h0 _)

lemma EE_nonneg {f : (Fin n → α) → ℝ} (h : ∀ y, 0 ≤ f y) : 0 ≤ EE q n f :=
  Finset.sum_nonneg fun y _ => mul_nonneg (Finset.prod_nonneg fun _ _ => h0 _) (h y)

omit h0

lemma EE_add (f g : (Fin n → α) → ℝ) : EE q n (fun y => f y + g y) = EE q n f + EE q n g := by
  simp only [EE, mul_add, Finset.sum_add_distrib]

lemma EE_const_mul (c : ℝ) (f : (Fin n → α) → ℝ) : EE q n (fun y => c * f y) = c * EE q n f := by
  simp only [EE, Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring

lemma EE_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin n → α) → ℝ) :
    EE q n (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, EE q n (f i) := by
  simp only [EE, Finset.mul_sum]; exact Finset.sum_comm

include h1 in
lemma EE_const (c : ℝ) : EE q n (fun _ => c) = c := by
  unfold EE
  rw [← Finset.sum_mul, ← Fintype.sum_pow, h1, one_pow, one_mul]

lemma EE_succ (f : (Fin (n + 1) → α) → ℝ) :
    EE q (n + 1) f = ∑ a, q a * EE q n (fun y => f (Fin.cons a y)) := by
  unfold EE
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => α).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have : (Fin.consEquiv fun _ : Fin (n + 1) => α) (a, y) = Fin.cons a y := rfl
  rw [this, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]; ring

lemma EE_split (n₁ n₂ : ℕ) (f : (Fin (n₁ + n₂) → α) → ℝ) :
    EE q (n₁ + n₂) f = EE q n₁ fun y₁ => EE q n₂ fun y₂ => f (Fin.append y₁ y₂) := by
  unfold EE
  rw [← (Fin.appendEquiv (α := α) n₁ n₂).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  have : Fin.appendEquiv (α := α) n₁ n₂ (y₁, y₂) = Fin.append y₁ y₂ := rfl
  rw [this, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]; ring

include h1

/-- Sum of centered i.i.d. terms: mean zero and additive second moment. -/
lemma EE_centered {g : α → ℝ} (hg : ∑ a, q a * g a = 0) :
    EE q n (fun y => ∑ r, g (y r)) = 0 ∧
      EE q n (fun y => (∑ r, g (y r)) ^ 2) = n * ∑ a, q a * g a ^ 2 := by
  induction n with
  | zero => simp [EE]
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih
    constructor
    · rw [EE_succ]
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have : ∀ a, EE q n (fun y => g a + ∑ r, g (y r)) = g a := fun a => by
        rw [EE_add, i1, EE_const h1, add_zero]
      simp only [this, hg]
    · rw [EE_succ]
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have : ∀ a, EE q n (fun y => (g a + ∑ r, g (y r)) ^ 2) = g a ^ 2 + n * ∑ a, q a * g a ^ 2 := by
        intro a
        have e : ∀ y : Fin n → α, (g a + ∑ r, g (y r)) ^ 2 =
            g a ^ 2 + ((2 * g a) * ∑ r, g (y r) + (∑ r, g (y r)) ^ 2) := fun y => by ring
        simp only [e]
        rw [EE_add, EE_add, EE_const_mul, i1, i2, EE_const h1]; ring
      simp only [this, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h1]
      push_cast; ring

include h0

/-- Second-moment bound for normalized linear statistics. -/
lemma EE_sq_stat (hn : 0 < n) (g : α → ℝ) {s : ℝ} :
    EE q n (fun y => (s * ((n : ℝ)⁻¹ * ∑ r, g (y r) - ∑ a, q a * g a)) ^ 2) ≤
      s ^ 2 / n * ∑ a, q a * g a ^ 2 := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  set m := ∑ a, q a * g a
  have hc : ∑ a, q a * (g a - m) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1]; simp [m]
  have e : ∀ y : Fin n → α, (s * ((n : ℝ)⁻¹ * ∑ r, g (y r) - m)) ^ 2 =
      (s / n) ^ 2 * (∑ r, (g (y r) - m)) ^ 2 := by
    intro y
    rw [Finset.sum_sub_distrib]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  simp only [e]
  rw [EE_const_mul, (EE_centered h1 hc).2]
  have hv : ∑ a, q a * (g a - m) ^ 2 ≤ ∑ a, q a * g a ^ 2 := by
    have : ∑ a, q a * (g a - m) ^ 2 = ∑ a, q a * g a ^ 2 - m ^ 2 := by
      have e2 : ∀ a, q a * (g a - m) ^ 2 = q a * g a ^ 2 - 2 * m * (q a * g a) + q a * m ^ 2 :=
        fun a => by ring
      simp only [e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, h1]
      change _ - 2 * m * m + _ = _; ring
    rw [this]; linarith [sq_nonneg m]
  calc (s / n) ^ 2 * (n * ∑ a, q a * (g a - m) ^ 2) = s ^ 2 / n * ∑ a, q a * (g a - m) ^ 2 := by
        field_simp
    _ ≤ _ := by gcongr

omit h1 in
/-- Chebyshev's inequality in finite form. -/
lemma EE_cheb {P : (Fin n → α) → Prop} [DecidablePred P] {S : (Fin n → α) → ℝ} {V x c : ℝ}
    (hx : 0 < x) (hc : 0 ≤ c) (hP : ∀ y, P y → x ≤ |S y|) (hV : EE q n (fun y => S y ^ 2) ≤ V) :
    EE q n (fun y => if P y then c else 0) ≤ c * (V / x ^ 2) := by
  calc EE q n (fun y => if P y then c else 0) ≤ EE q n (fun y => c / x ^ 2 * S y ^ 2) := by
        refine EE_mono h0 fun y => ?_
        split_ifs with h
        · have := pow_le_pow_left₀ hx.le (hP y h) 2
          rw [sq_abs] at this
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left this hc
        · positivity
    _ = c / x ^ 2 * EE q n (fun y => S y ^ 2) := EE_const_mul _ _
    _ ≤ c / x ^ 2 * V := by gcongr
    _ = _ := by ring

end

/-! ### Two-stage estimators -/

variable {k : ℕ}

lemma expRisk_eq_EE (Q : DMC (Fin k) α) (n : ℕ) (est : (Fin n → α) → FullDist k)
    (p : ProbDist (Fin k)) :
    expRisk Q n est p = EE (outputMarginal Q p.pmf) n fun y => klNat p.pmf (est y).1.pmf := rfl

/-- Normalize a positive weight vector. -/
noncomputable def normW (hk : 0 < k) (w : Fin k → ℝ) (hw : ∀ i, 0 < w i) : FullDist k :=
  have hs : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  ⟨⟨fun i => w i / ∑ i, w i, fun i => (div_pos (hw i) hs).le, by
    rw [← Finset.sum_div, div_self hs.ne']⟩, fun i => div_pos (hw i) hs⟩

lemma normW_loss (hk : 0 < k) {w : Fin k → ℝ} (hw : ∀ i, 0 < w i) {s : ℝ} (hs : 0 < s)
    (p : ProbDist (Fin k)) :
    s * klNat p.pmf (normW hk w hw).1.pmf ≤ ∑ i, phi (s * p.pmf i) (w i) := by
  have hw' : ∀ i, 0 < w i / s := fun i => div_pos (hw i) hs
  have hsum : 0 < ∑ i, w i / s := Finset.sum_pos (fun i _ => hw' i) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have h := klNat_normalization_le p.pmf (fun i => w i / s) p.sum_one hw' hsum
  have e : (fun i => w i / s / ∑ i, w i / s) = (normW hk w hw).1.pmf := by
    funext i
    simp only [normW]
    rw [← Finset.sum_div]; field_simp
  simp only [e] at h
  have h2 := mul_le_mul_of_nonneg_left h hs.le
  refine h2.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← phi_homog hs]; congr 1; field_simp

/-- Risk of a two-stage estimator given by positive weights. -/
theorem minimaxRisk_two_stage (hk : 0 < k) (Q : DMC (Fin k) α) (n₁ n₂ : ℕ) {s : ℝ} (hs : 0 < s)
    (w : (Fin n₁ → α) → (Fin n₂ → α) → Fin k → ℝ) (hw : ∀ y₁ y₂ i, 0 < w y₁ y₂ i) {B : ℝ}
    (hB : ∀ p : ProbDist (Fin k), EE (outputMarginal Q p.pmf) n₁ (fun y₁ =>
      EE (outputMarginal Q p.pmf) n₂ fun y₂ => ∑ i, phi (s * p.pmf i) (w y₁ y₂ i)) ≤ B) :
    ENNReal.ofReal s * minimaxRisk Q (n₁ + n₂) ≤ ENNReal.ofReal B := by
  let est : (Fin (n₁ + n₂) → α) → FullDist k := fun y =>
    normW hk (w (fun r => y (Fin.castAdd n₂ r)) fun r => y (Fin.natAdd n₁ r)) (hw _ _)
  have h1 : minimaxRisk Q (n₁ + n₂) ≤ ⨆ p : ProbDist (Fin k), ENNReal.ofReal (expRisk Q _ est p) :=
    iInf_le _ est
  refine (mul_le_mul_right h1 _).trans ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun p => ?_
  rw [← ENNReal.ofReal_mul hs.le]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hB p))
  have hq := fun y => outputMarginal_nonneg Q p.nonneg y
  rw [expRisk_eq_EE, ← EE_const_mul, EE_split]
  refine EE_mono hq fun y₁ => EE_mono hq fun y₂ => ?_
  have e1 : (fun r => Fin.append y₁ y₂ (Fin.castAdd n₂ r)) = y₁ := by funext r; simp
  have e2 : (fun r => Fin.append y₁ y₂ (Fin.natAdd n₁ r)) = y₂ := by funext r; simp
  have := normW_loss hk (hw y₁ y₂) hs p
  simp only [est]
  simpa only [e1, e2] using this

/-- Additional samples do not increase the minimax risk. -/
theorem minimaxRisk_add_le (Q : DMC (Fin k) α) (n₁ n₂ : ℕ) :
    minimaxRisk Q (n₁ + n₂) ≤ minimaxRisk Q n₁ := by
  refine le_iInf fun est => (iInf_le _ fun y => est fun r => y (Fin.castAdd n₂ r)).trans ?_
  refine iSup_mono fun p => ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h1 : ∑ y, outputMarginal Q p.pmf y = 1 := by rw [sum_outputMarginal]; exact p.sum_one
  rw [expRisk_eq_EE, expRisk_eq_EE, EE_split]
  congr 1
  funext y₁
  have e1 : ∀ y₂ : Fin n₂ → α, (fun r => Fin.append y₁ y₂ (Fin.castAdd n₂ r)) = y₁ := fun y₂ => by
    funext r; simp
  simp only [e1]
  exact EE_const h1 _

theorem minimaxRisk_antitone (Q : DMC (Fin k) α) : Antitone (minimaxRisk Q) := by
  intro n₁ n h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  exact minimaxRisk_add_le Q n₁ m

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
