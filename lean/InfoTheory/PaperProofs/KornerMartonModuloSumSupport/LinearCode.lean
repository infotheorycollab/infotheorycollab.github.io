import InfoTheory.PaperProofs.KornerMartonModuloSumSupport.LinearConverse

/-!
# Block codes: Fano's inequality and the converse for affine encoders
-/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known Real
open InfoTheory.Problems.KornerMartonModuloSum (moduloSumError)

namespace InfoTheory.PaperProofs.KornerMartonModuloSum

attribute [local instance] boolAddGroup

variable (P : ProbDist (Bool × Bool))

section Fano

variable {n M₁ M₂ : ℕ} (enc₁ : (Fin n → Bool) → Fin M₁) (enc₂ : (Fin n → Bool) → Fin M₂)
  (dec : Fin M₁ × Fin M₂ → Fin n → Bool)

lemma error_eq : estErrorProb ((wordLaw P n).map
    (fun t => (xorWord t.1 t.2, (enc₁ t.1, enc₂ t.2)))) dec =
    moduloSumError P n M₁ M₂ enc₁ enc₂ dec := by
  classical
  unfold estErrorProb
  refine (Finset.sum_congr rfl fun ab _ => ?_ : _ = ∑ ab : (Fin n → Bool) × (Fin M₁ × Fin M₂),
      ((wordLaw P n).map (fun t => (xorWord t.1 t.2, (enc₁ t.1, enc₂ t.2)))).pmf ab *
        (if dec ab.2 ≠ ab.1 then 1 else 0)).trans ?_
  · split_ifs <;> simp
  rw [map_expect _ _ (fun ab : (Fin n → Bool) × (Fin M₁ × Fin M₂) =>
    if dec ab.2 ≠ ab.1 then (1 : ℝ) else 0)]
  unfold wordLaw
  rw [map_expect _ _ (fun t : (Fin n → Bool) × (Fin n → Bool) =>
    if dec (enc₁ t.1, enc₂ t.2) ≠ xorWord t.1 t.2 then (1 : ℝ) else 0)]
  unfold moduloSumError
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [iidDist]
  rfl

lemma binaryEntropy_le_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : binaryEntropy x ≤ 1 := by
  let q : ProbDist Bool :=
    { pmf := fun b => if b then x else 1 - x
      nonneg := fun b => by cases b <;> simp <;> linarith
      sum_one := by simp }
  have h := shannonEntropy_le_log2_card q
  have h2 : log2 (Fintype.card Bool : ℝ) = 1 := by
    have := log_two_pos.ne'
    simp [log2, this]
  rw [h2, shannonEntropy_eq_sum_negMulLog] at h
  refine le_trans (le_of_eq ?_) h
  simp only [q, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  unfold binaryEntropy
  rw [negPLogP_eq_negMulLog h0, negPLogP_eq_negMulLog (by linarith), add_div]

/-- Fano: `H(Z^n | U, V) ≤ 1 + n ε`. -/
lemma fano_code :
    ent (wordLaw P n) (fun t => (xorWord t.1 t.2, (enc₁ t.1, enc₂ t.2))) -
      ent (wordLaw P n) (fun t => (enc₁ t.1, enc₂ t.2)) ≤
      1 + n * moduloSumError P n M₁ M₂ enc₁ enc₂ dec := by
  have h := fano_inequality_card ((wordLaw P n).map
    (fun t => (xorWord t.1 t.2, (enc₁ t.1, enc₂ t.2)))) dec
  rw [error_eq] at h
  unfold condEntropy at h
  rw [snd_eq_map, map_comp_eq] at h
  have h1 : log2 (Fintype.card (Fin n → Bool) : ℝ) = n := by
    have := log_two_pos.ne'
    simp [log2, log_pow, this]
  rw [h1] at h
  have h0 : 0 ≤ moduloSumError P n M₁ M₂ enc₁ enc₂ dec := by
    rw [← error_eq]; exact estErrorProb_nonneg _ _
  have h2 : moduloSumError P n M₁ M₂ enc₁ enc₂ dec ≤ 1 := by
    rw [← error_eq]; exact estErrorProb_le_one _ _
  have h3 := binaryEntropy_le_one h0 h2
  unfold ent
  simp only [Function.comp_def] at h
  linarith

lemma ent_le_log_card {Ω : Type*} [Fintype Ω] (p : ProbDist Ω) {M : ℕ} (f : Ω → Fin M) :
    ent p f ≤ log2 M := by
  have : Nonempty (Fin M) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have : IsEmpty Ω := ⟨fun ω => hne.false (f ω)⟩
    have := p.sum_one
    simp at this
  have := shannonEntropy_le_log2_card (p.map f)
  unfold ent
  simpa using this

end Fano

/-- An encoder is affine if, up to a relabelling of its output by `k`-bit strings, it is a linear
map over `GF(2)` followed by a shift. -/
def IsAffineEncoder {n M : ℕ} (enc : (Fin n → Bool) → Fin M) : Prop :=
  ∃ (k : ℕ) (A : (Fin n → Bool) →+ (Fin k → Bool)) (a : Fin k → Bool)
    (e : (Fin k → Bool) ≃ Fin M), ∀ x, enc x = e (A x + a)

/-- The hypotheses of the linear converse on the source. -/
structure InLinearRegion : Prop where
  rho_ne : rhoZ P ≠ 0
  rho_lt : |rhoZ P| < 1
  plus : |muX P + muY P| ≤ |rhoZ P| * (1 + rhoZ P)
  minus : |muX P - muY P| ≤ |rhoZ P| * (1 - rhoZ P)
  tau : 2 * (muX P ^ 2 + muY P ^ 2 - 2 * rhoZ P * muX P * muY P) ≤
    rhoZ P ^ 2 * (1 - rhoZ P ^ 2)

variable {P}

lemma InLinearRegion.muCond_le (h : InLinearRegion P) (b : Bool) : |muCond P b| ≤ |rhoZ P| := by
  have h1 := one_add_rho_pos P h.rho_lt b
  unfold muCond
  rw [abs_div, abs_of_pos h1, div_le_iff₀ h1]
  cases b
  · simpa [sgn] using h.plus
  · simpa [sgn, sub_eq_add_neg] using h.minus

lemma InLinearRegion.tau_le (h : InLinearRegion P) : 2 * tauP P ≤ 1 := by
  have h1 : 0 < 1 - rhoZ P ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (rhoZ P), h.rho_lt]
  have h2 : 0 < rhoZ P ^ 2 := by have := h.rho_ne; positivity
  unfold tauP
  rw [mul_div_assoc', div_le_one (mul_pos h2 h1)]; exact h.tau

/-- **Converse for affine encoders at every block length.** -/
theorem affine_code_converse (h : InLinearRegion P) {n M₁ M₂ : ℕ}
    (enc₁ : (Fin n → Bool) → Fin M₁) (enc₂ : (Fin n → Bool) → Fin M₂)
    (dec : Fin M₁ × Fin M₂ → Fin n → Bool) (h₁ : IsAffineEncoder enc₁) (h₂ : IsAffineEncoder enc₂) :
    n * (2 * entZ P) - 2 * (1 + n * moduloSumError P n M₁ M₂ enc₁ enc₂ dec) ≤
      log2 M₁ + log2 M₂ := by
  obtain ⟨k, A, a, e, hA⟩ := h₁
  obtain ⟨l, B, b, e', hB⟩ := h₂
  set p := wordLaw P n with hp
  have hF := fano_code P enc₁ enc₂ dec
  have hx := ah_affine_excess P h.rho_ne h.rho_lt h.muCond_le A B a b
  have h3 : 0 ≤ (1 - 2 * tauP P) * (log2 (Nat.card (A.prod B).range) -
      ent p (fun t => (A.prod B) (t.1 + t.2))) := by
    have := entropy_map_le_rank (A.prod B) (zLaw p)
    unfold zLaw at this
    rw [map_comp_eq] at this
    have h5 : ent p (fun t => (A.prod B) (t.1 + t.2)) ≤ log2 (Nat.card (A.prod B).range) := this
    exact mul_nonneg (by linarith [h.tau_le]) (by linarith)
  rw [ahObj_point] at hx
  have e1 : ent p (fun t => (xorWord t.1 t.2, (enc₁ t.1, enc₂ t.2))) =
      ent p (fun t => (xorWord t.1 t.2, (A t.1 + a, B t.2 + b))) :=
    ent_eq_of_fun _ _ _ (fun s => (s.1, (e.symm s.2.1, e'.symm s.2.2)))
      (fun s => (s.1, (e s.2.1, e' s.2.2))) (fun t => by simp [hA, hB]) (fun t => by simp [hA, hB])
  have e2 : ent p (fun t => (enc₁ t.1, enc₂ t.2)) = ent p (fun t => (A t.1 + a, B t.2 + b)) :=
    ent_eq_of_fun _ _ _ (fun s => (e.symm s.1, e'.symm s.2))
      (fun s => (e s.1, e' s.2)) (fun t => by simp [hA, hB]) (fun t => by simp [hA, hB])
  have h4 := ent_subadd p (fun t => enc₁ t.1) (fun t => enc₂ t.2)
  have h5 := ent_le_log_card p (fun t => enc₁ t.1)
  have h6 := ent_le_log_card p (fun t => enc₂ t.2)
  rw [← e1, ← e2] at hx
  linarith

/-- Rates of affine codes: for every `ε > 0` there are affine codes of arbitrarily large block
length with error at most `ε` and rates at most `R₁ + ε`, `R₂ + ε`. -/
def IsAffinelyAchievable (P : ProbDist (Bool × Bool)) (R₁ R₂ : ℝ) : Prop :=
  ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, ∃ (M₁ M₂ : ℕ) (enc₁ : (Fin n → Bool) → Fin M₁)
    (enc₂ : (Fin n → Bool) → Fin M₂) (dec : Fin M₁ × Fin M₂ → Fin n → Bool),
    IsAffineEncoder enc₁ ∧ IsAffineEncoder enc₂ ∧ log2 M₁ ≤ n * (R₁ + ε) ∧ log2 M₂ ≤ n * (R₂ + ε) ∧
      moduloSumError P n M₁ M₂ enc₁ enc₂ dec ≤ ε

/-- Affine codes with vanishing error have sum rate at least `2 H(Z)`. -/
theorem affine_sum_rate_ge (h : InLinearRegion P) {R₁ R₂ : ℝ} (hR : IsAffinelyAchievable P R₁ R₂) :
    2 * entZ P ≤ R₁ + R₂ := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / δ)
  obtain ⟨n, hn, M₁, M₂, enc₁, enc₂, dec, h1, h2, h3, h4, h5⟩ := hR (δ / 8) (by linarith) (N + 1)
  have hc := affine_code_converse h enc₁ enc₂ dec h1 h2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.succ_pos N).trans_le hn
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast (Nat.le_succ N).trans hn
  have h6 : 4 < n * δ := by
    rw [div_lt_iff₀ hδ] at hN; nlinarith
  have h7 := mul_le_mul_of_nonneg_left h5 hn0.le
  have h8 : n * (2 * entZ P) ≤ n * (R₁ + R₂ + δ) := by nlinarith
  exact le_of_mul_le_mul_left h8 hn0

end InfoTheory.PaperProofs.KornerMartonModuloSum
