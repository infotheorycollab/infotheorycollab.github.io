import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Model

/-!
# Entropy, zero counts and the deficit function `g = 1 - h₂`

All entropies are in bits. `Hu p S = W p S * H(S)` is the unnormalized entropy of the posterior on `S`,
and `Zu p S = W p S * E[Z]` the unnormalized expected number of zeros among active coordinates.
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Finset Real

variable {n : ℕ}

/-- Binary entropy in bits. -/
noncomputable def h2 (y : ℝ) : ℝ := binEntropy y / log 2

/-- The deficit `g(y) = 1 - h₂(y)`. -/
noncomputable def g (y : ℝ) : ℝ := 1 - h2 y

/-- Its derivative `g'(y) = log₂ (y / (1 - y))`. -/
noncomputable def g' (y : ℝ) : ℝ := (log y - log (1 - y)) / log 2

/-- The one-test surplus `L_k(y) = g(y) + k t y`. -/
noncomputable def Lk (k : ℕ) (t y : ℝ) : ℝ := g y + k * t * y

/-- Tangent line of `g` at `z`. -/
noncomputable def ell (z y : ℝ) : ℝ := g z + g' z * (y - z)

/-- Unnormalized entropy (bits) of the posterior on `S`. -/
noncomputable def Hu (p : ℝ) (S : Finset (Word n)) : ℝ :=
  ((∑ x ∈ S, negMulLog (wt p x)) - negMulLog (W p S)) / log 2

/-- Unnormalized expected number of zeros among the active coordinates. -/
noncomputable def Zu (p : ℝ) (S : Finset (Word n)) : ℝ :=
  ∑ x ∈ S, wt p x * (((act S).filter fun i => x i = false).card : ℝ)

lemma log_two_pos' : 0 < log (2 : ℝ) := log_pos (by norm_num)

/-! ### Properties of `g` -/

lemma h2_le_one (y : ℝ) : h2 y ≤ 1 := by
  unfold h2; rw [div_le_one log_two_pos']; exact binEntropy_le_log_two

lemma g_nonneg (y : ℝ) : 0 ≤ g y := by unfold g; linarith [h2_le_one y]

lemma g_zero : g 0 = 1 := by simp [g, h2]

lemma g_one_sub (y : ℝ) : g (1 - y) = g y := by simp [g, h2]

/-- `g` is antitone on `[0, 1/2]`. -/
lemma g_anti {y y' : ℝ} (hy : 0 ≤ y) (hyy' : y ≤ y') (hy' : y' ≤ 1 / 2) : g y' ≤ g y := by
  unfold g h2
  have : binEntropy y ≤ binEntropy y' :=
    binEntropy_strictMonoOn.monotoneOn ⟨hy, by linarith⟩ ⟨by linarith, by linarith⟩ hyy'
  have := div_le_div_of_nonneg_right this log_two_pos'.le
  linarith

/-- Tangent-line (convexity) inequality: `g ≥ ℓ_z` on `[0,1]` for `z ∈ (0,1)`. -/
lemma g_ge_ell {z y : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ell z y ≤ g y := by
  have hd := hasDerivAt_binEntropy hz0.ne' (by linarith : z ≠ 1)
  have hc := strictConcave_binEntropy.concaveOn
  have key : binEntropy y ≤ binEntropy z + (log (1 - z) - log z) * (y - z) := by
    rcases lt_trichotomy y z with h | h | h
    · have := hc.le_slope_of_hasDerivAt ⟨hy0, hy1⟩ ⟨hz0.le, hz1.le⟩ h hd
      rw [slope_def_field] at this
      rw [le_div_iff₀ (by linarith)] at this
      nlinarith
    · subst h; simp
    · have := hc.slope_le_of_hasDerivAt ⟨hz0.le, hz1.le⟩ ⟨hy0, hy1⟩ h hd
      rw [slope_def_field] at this
      rw [div_le_iff₀ (by linarith)] at this
      nlinarith
  unfold ell g g' h2
  have hl := log_two_pos'
  rw [div_mul_eq_mul_div]
  have : binEntropy y / log 2 ≤ binEntropy z / log 2 - (log z - log (1 - z)) * (y - z) / log 2 := by
    rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hl.le
  linarith

/-- On `[0,w]`, `L_k` is bounded below by its value at `w` when its slope at `w` is nonpositive. -/
lemma Lk_ge_of_le {k : ℕ} {t w y : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hy0 : 0 ≤ y) (hyw : y ≤ w)
    (hslope : g' w + k * t ≤ 0) : Lk k t w ≤ Lk k t y := by
  have := g_ge_ell hw0 hw1 hy0 (by linarith)
  unfold ell at this; unfold Lk
  nlinarith

/-! ### Chain rules -/

lemma negMulLog_chain {a b : ℝ} (hc : 0 < a + b) :
    (a + b) * binEntropy (a / (a + b)) = negMulLog a + negMulLog b - negMulLog (a + b) := by
  set c := a + b with hcdef
  have hb : b / c = 1 - a / c := by field_simp; linarith
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← hb]
  have ha' : negMulLog a = c * negMulLog (a / c) + a / c * negMulLog c := by
    rw [← negMulLog_mul]; congr 1; field_simp
  have hb' : negMulLog b = c * negMulLog (b / c) + b / c * negMulLog c := by
    rw [← negMulLog_mul]; congr 1; field_simp
  have hsum : a / c * negMulLog c + b / c * negMulLog c = negMulLog c := by
    rw [← add_mul, ← add_div, ← hcdef, div_self hc.ne', one_mul]
  linarith

/-- Entropy chain rule for a test: `H(S) = h₂(y) + y H(S₀) + (1-y) H(S₁)`, unnormalized. -/
lemma Hu_split (p : ℝ) (S : Finset (Word n)) (T : Finset (Fin n)) (hW : 0 < W p S) :
    Hu p S = Hu p (negS S T) + Hu p (posS S T) + W p S * h2 (W p (negS S T) / W p S) := by
  have hsplit := W_split p S T
  have hc := negMulLog_chain (a := W p (negS S T)) (b := W p (posS S T)) (by rw [hsplit]; exact hW)
  rw [hsplit] at hc
  have hs : ∑ x ∈ S, negMulLog (wt p x) =
      ∑ x ∈ negS S T, negMulLog (wt p x) + ∑ x ∈ posS S T, negMulLog (wt p x) := by
    rw [← Finset.sum_union (disjoint_negS_posS S T), negS_union_posS]
  unfold Hu h2
  rw [hs, mul_div_assoc', hc]
  field_simp
  ring

/-- Zero-count chain rule: a negative answer removes the `k` pooled active coordinates. -/
lemma Zu_split {p : ℝ} {S : Finset (Word n)} (hS : Closed S) {T : Finset (Fin n)}
    (hT : Informative S T) :
    Zu p S = Zu p (negS S T) + Zu p (posS S T) + (T ∩ act S).card * W p (negS S T) := by
  have hs : Zu p S = ∑ x ∈ negS S T, wt p x * (((act S).filter fun i => x i = false).card : ℝ)
      + ∑ x ∈ posS S T, wt p x * (((act S).filter fun i => x i = false).card : ℝ) := by
    unfold Zu; rw [← Finset.sum_union (disjoint_negS_posS S T), negS_union_posS]
  rw [hs]
  unfold Zu
  rw [act_negS hS hT.1, act_posS hS hT.2]
  have h0 : ∀ x ∈ negS S T, (((act S).filter fun i => x i = false).card : ℝ)
      = (((act S \ T).filter fun i => x i = false).card : ℝ) + (T ∩ act S).card := by
    intro x hx
    obtain ⟨_, hx0⟩ := mem_negS.1 hx
    have e : (act S).filter (fun i => x i = false)
        = ((act S \ T).filter fun i => x i = false) ∪ (T ∩ act S) := by
      ext i; simp only [mem_filter, mem_union, mem_sdiff, mem_inter]
      constructor
      · rintro ⟨ha, hxi⟩; by_cases hi : i ∈ T
        · exact Or.inr ⟨hi, ha⟩
        · exact Or.inl ⟨⟨ha, hi⟩, hxi⟩
      · rintro (⟨⟨ha, _⟩, hxi⟩ | ⟨hi, ha⟩)
        · exact ⟨ha, hxi⟩
        · exact ⟨ha, hx0 i hi⟩
    rw [e, card_union_of_disjoint]
    · push_cast; ring
    · rw [Finset.disjoint_left]; intro i hi hi'
      exact (mem_sdiff.1 (mem_filter.1 hi).1).2 (mem_inter.1 hi').1
  rw [Finset.sum_congr rfl fun x hx => by rw [h0 x hx]]
  unfold W
  rw [Finset.mul_sum]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun x _ => mul_comm (wt p x) ((T ∩ act S).card : ℝ)]
  ring

/-- One test plus the new value of `H - tZ` equals the old value plus `W · L_k(y)`. -/
lemma HZ_split {p : ℝ} (t : ℝ) {S : Finset (Word n)} (hS : Closed S) {T : Finset (Fin n)}
    (hT : Informative S T) (hW : 0 < W p S) :
    W p S + (Hu p (negS S T) - t * Zu p (negS S T)) + (Hu p (posS S T) - t * Zu p (posS S T))
      = Hu p S - t * Zu p S
        + W p S * Lk (T ∩ act S).card t (W p (negS S T) / W p S) := by
  rw [Hu_split p S T hW, Zu_split hS hT]
  unfold Lk g
  field_simp
  ring

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting
