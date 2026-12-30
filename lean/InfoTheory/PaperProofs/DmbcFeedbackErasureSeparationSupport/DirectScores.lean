import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.DirectLikelihood

/-! Simultaneous score control for all receivers under the conditional covering law. -/
open InfoTheory.Bridge Finset Filter
namespace InfoTheory.PaperProofs.Dmbc.Direct
noncomputable section
open scoped Classical

variable {A B S I : Type} [Fintype A] [Fintype B] [Fintype S] [Fintype I] {n : ℕ}

def product (p : Fin n → ProbDist B) : ProbDist (Fin n → B) where
  pmf b := ∏ i, (p i).pmf (b i)
  nonneg _ := prod_nonneg fun _ _ => ProbDist.nonneg _ _
  sum_one := by rw [← Fintype.prod_sum]; simp [ProbDist.sum_one]

def pair (P : ProbDist A) (p : A → ProbDist B) : ProbDist (A × B) where
  pmf x := P.pmf x.1 * (p x.1).pmf x.2
  nonneg _ := mul_nonneg (P.nonneg _) (ProbDist.nonneg _ _)
  sum_one := by rw [Fintype.sum_prod_type]; simp [← mul_sum, ProbDist.sum_one]

lemma avg_pair_iid (P : ProbDist A) (p : A → ProbDist B) (f : (Fin n → A × B) → ℝ) :
    avg (iidDist P n) (fun x =>
      avg (product (fun i => p (x i))) (fun y => f (fun i => (x i,y i)))) =
      avg (iidDist (pair P p) n) f := by
  unfold avg
  rw [← Equiv.sum_comp (zipEquiv A B n) (fun a => (iidDist (pair P p) n).pmf a * f a),
      Fintype.sum_prod_type]
  simp [iidDist, product, pair, zipEquiv, prod_mul_distrib, mul_sum, mul_assoc]

def typical (P : ProbDist A) (f : I → A → ℝ) (ε : ℝ) (x : Fin n → A) :=
  (∀ t, 0 < P.pmf (x t)) ∧ ∀ i, ∑ t, f i (x t) ≤ n * (avg P (f i) + ε)

lemma simultaneous (P : ProbDist A) (f : I → A → ℝ) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, avg (iidDist P n) (fun x => flag (¬typical P f ε x)) ≤ δ := by
  let η := δ / (Fintype.card I + 1 : ℝ)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [Filter.eventually_all.mpr (fun i => score_tail P (f i) hε hη)] with n hn
  let bad (i : I) (x : Fin n → A) := n * (avg P (f i) + ε) < ∑ t, f i (x t)
  refine le_trans (b := avg (iidDist P n) (fun x => ∑ i, flag (bad i x))) ?_ ?_
  · apply sum_le_sum
    intro x _
    by_cases h : ∀ t, 0 < P.pmf (x t)
    · apply mul_le_mul_of_nonneg_left _ ((iidDist P n).nonneg _)
      apply union_le
      intro hb
      simpa [typical,h,bad] using hb
    · push Not at h
      obtain ⟨t,ht⟩ := h
      have hzero : (iidDist P n).pmf x = 0 := prod_eq_zero (mem_univ t)
        (le_antisymm ht (P.nonneg _))
      rw [hzero,zero_mul,zero_mul]
  · rw [avg_sum]
    apply le_trans (sum_le_sum (s := univ) fun i _ => hn i)
    simp only [sum_const, card_univ, nsmul_eq_mul]
    have h : ((Fintype.card I : ℝ) + 1) * η = δ := by
      unfold η
      field_simp
    linarith

end
end InfoTheory.PaperProofs.Dmbc.Direct
