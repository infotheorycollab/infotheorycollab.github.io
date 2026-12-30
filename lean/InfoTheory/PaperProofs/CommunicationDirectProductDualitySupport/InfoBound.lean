import InfoTheory.PaperProofs.CommunicationDirectProductDualitySupport.RV

/-! The information bound `I(S; X^k Y^k) ≤ log₂ (1/p)` of the tilted law (Section III):
a generic density statement. -/

namespace InfoTheory.PaperProofs.CommunicationDirectProductDuality

open InfoTheory InfoTheory.Bridge

noncomputable section

variable {Ω : Type} [Fintype Ω]

lemma map_sum_mul (P : ProbDist Ω) {γ : Type} [Fintype γ] (F : Ω → γ) (h : γ → ℝ) :
    ∑ g, (P.map F).pmf g * h g = ∑ ω, P.pmf ω * h (F ω) := by
  classical
  unfold ProbDist.map
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_ite_eq]
  simp

lemma negPLogP_eq_mul {a : ℝ} (ha : 0 ≤ a) : negPLogP a = a * (-log2 a) := by
  unfold negPLogP
  split_ifs with h
  · have : a = 0 := le_antisymm h ha
    simp [this]
  · ring

/-- Gibbs in cross-entropy form (bits). -/
lemma ent_le_cross {σ : Type} [Fintype σ] (A w : ProbDist σ)
    (hac : ∀ i, 0 < A.pmf i → 0 < w.pmf i) :
    shannonEntropy A ≤ ∑ i, A.pmf i * (-log2 (w.pmf i)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ i, negPLogP (A.pmf i) - A.pmf i * (-log2 (w.pmf i)) ≤
      (w.pmf i - A.pmf i) / Real.log 2 := by
    intro i
    rcases (A.nonneg i).lt_or_eq with ha | ha
    · have hw := hac i ha
      rw [negPLogP_eq_mul ha.le]
      unfold log2
      have hlog := Real.log_le_sub_one_of_pos (div_pos hw ha)
      rw [Real.log_div hw.ne' ha.ne'] at hlog
      rw [le_div_iff₀ hl2]
      have : A.pmf i * (Real.log (w.pmf i) - Real.log (A.pmf i)) ≤ A.pmf i * (w.pmf i / A.pmf i - 1) :=
        mul_le_mul_of_nonneg_left hlog ha.le
      have e : A.pmf i * (w.pmf i / A.pmf i - 1) = w.pmf i - A.pmf i := by field_simp
      have e2 : (A.pmf i * -(Real.log (A.pmf i) / Real.log 2) -
          A.pmf i * -(Real.log (w.pmf i) / Real.log 2)) * Real.log 2 =
          A.pmf i * (Real.log (w.pmf i) - Real.log (A.pmf i)) := by field_simp; ring
      rw [e2]; linarith
    · rw [← ha]
      simp [negPLogP]
      exact div_nonneg (w.nonneg i) hl2.le
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, w.sum_one, A.sum_one,
    sub_self, zero_div] at hsum
  unfold shannonEntropy
  linarith

lemma map_id_cdpd (P : ProbDist Ω) : P.map id = P := by
  classical
  apply probDist_ext_cdpd
  intro ω
  unfold ProbDist.map
  simp

lemma ent_eq_of_injective (P : ProbDist Ω) {α : Type} [Fintype α] (F : Ω → α)
    (hF : Function.Injective F) : ent P F = shannonEntropy P := by
  have := ent_comp_injective P (fun ω => ω) F hF
  unfold ent at this ⊢
  rw [show (fun ω => F ω) = F from rfl] at this
  rw [this, show (fun ω : Ω => ω) = id from rfl, map_id_cdpd]

/-- **Information bound of a tilted law.** If `P(ω) ∈ {0, Q(Z ω) w(S ω) / q(Z ω)}` with
`q ≥ p > 0`, `Z ~ Q` under `P` and `(S, Z)` injective, then `I(S; Z) ≤ log₂ (1/p)`. -/
theorem info_le_log_inv {σ γ : Type} [Fintype σ] [Fintype γ] (P : ProbDist Ω) (S : Ω → σ)
    (Zf : Ω → γ) (hinj : Function.Injective fun ω => (S ω, Zf ω)) (w : ProbDist σ)
    (Q : ProbDist γ) (hQ : P.map Zf = Q) (q : γ → ℝ) (p : ℝ) (hp : 0 < p)
    (hq : ∀ g, p ≤ q g)
    (hdens : ∀ ω, P.pmf ω = 0 ∨ P.pmf ω = Q.pmf (Zf ω) * w.pmf (S ω) / q (Zf ω)) :
    ent P S + ent P Zf - ent P (fun ω => (S ω, Zf ω)) ≤ log2 (1 / p) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hqpos : ∀ g, 0 < q g := fun g => lt_of_lt_of_le hp (hq g)
  -- positivity on the support
  have hsupp : ∀ ω, 0 < P.pmf ω → 0 < w.pmf (S ω) ∧ 0 < Q.pmf (Zf ω) := by
    intro ω hω
    rcases hdens ω with h | h
    · rw [h] at hω; exact absurd hω (lt_irrefl 0)
    · rw [h] at hω
      have hq' := hqpos (Zf ω)
      have h1 : 0 < Q.pmf (Zf ω) * w.pmf (S ω) := by
        by_contra hc; push_neg at hc
        have := div_nonpos_of_nonpos_of_nonneg hc hq'.le; linarith
      constructor
      · by_contra hc; push_neg at hc
        have := mul_nonpos_of_nonneg_of_nonpos (Q.nonneg (Zf ω)) hc; linarith
      · by_contra hc; push_neg at hc
        have := mul_nonpos_of_nonpos_of_nonneg hc (w.nonneg (S ω)); linarith
  -- H(S) ≤ cross entropy
  have hS : ent P S ≤ ∑ ω, P.pmf ω * (-log2 (w.pmf (S ω))) := by
    unfold ent
    refine le_trans (ent_le_cross (P.map S) w ?_) (le_of_eq (map_sum_mul P S _))
    intro i hi
    classical
    unfold ProbDist.map at hi
    simp only at hi
    obtain ⟨ω, -, hω⟩ := Finset.exists_lt_of_sum_lt (by simpa using hi :
      ∑ ω : Ω, (0 : ℝ) < ∑ ω, if S ω = i then P.pmf ω else 0)
    by_cases hSi : S ω = i
    · rw [if_pos hSi] at hω; rw [← hSi]; exact (hsupp ω hω).1
    · rw [if_neg hSi] at hω; exact absurd hω (lt_irrefl 0)
  have hZ : ent P Zf = ∑ ω, P.pmf ω * (-log2 (Q.pmf (Zf ω))) := by
    unfold ent
    rw [hQ, ← map_sum_mul P Zf (fun g => -log2 (Q.pmf g)), hQ]
    unfold shannonEntropy
    exact Finset.sum_congr rfl fun g _ => negPLogP_eq_mul (Q.nonneg g)
  have hSZ : ent P (fun ω => (S ω, Zf ω)) = ∑ ω, P.pmf ω * (-log2 (P.pmf ω)) := by
    rw [ent_eq_of_injective P _ hinj]
    unfold shannonEntropy
    exact Finset.sum_congr rfl fun ω _ => negPLogP_eq_mul (P.nonneg ω)
  rw [hSZ, hZ]
  have hterm : ∀ ω, P.pmf ω * (-log2 (w.pmf (S ω))) + P.pmf ω * (-log2 (Q.pmf (Zf ω)))
      - P.pmf ω * (-log2 (P.pmf ω)) ≤ P.pmf ω * log2 (1 / p) := by
    intro ω
    rcases (P.nonneg ω).lt_or_eq with hpos | hzero
    · obtain ⟨hw, hQp⟩ := hsupp ω hpos
      rcases hdens ω with h | h
      · rw [h] at hpos; exact absurd hpos (lt_irrefl 0)
      have hq' := hqpos (Zf ω)
      have hlogP : log2 (P.pmf ω) = log2 (Q.pmf (Zf ω)) + log2 (w.pmf (S ω)) - log2 (q (Zf ω)) := by
        rw [h]; unfold log2
        rw [Real.log_div (mul_pos hQp hw).ne' hq'.ne', Real.log_mul hQp.ne' hw.ne']
        ring
      rw [hlogP]
      have : log2 (1 / q (Zf ω)) ≤ log2 (1 / p) := by
        unfold log2
        exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
          (one_div_le_one_div_of_le hp (hq _))) hl2.le
      have e : log2 (1 / q (Zf ω)) = -log2 (q (Zf ω)) := by
        unfold log2; rw [one_div, Real.log_inv]; ring
      rw [e] at this
      nlinarith
    · rw [← hzero]; simp
  have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hterm ω
  rw [← Finset.sum_mul, P.sum_one, one_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  linarith

end

end InfoTheory.PaperProofs.CommunicationDirectProductDuality
