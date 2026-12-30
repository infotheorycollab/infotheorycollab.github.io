import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Charges

namespace InfoTheory.PaperProofs.Dmbc
open Solutions.WiretapWithFeedbackCapacitySupport Finset Bridge
open scoped Classical
noncomputable section

variable {I X Y Z : Type} {Xp Yp Zp M : I → Type} {n : ℕ}
  (φ : X → Z ≃ Y) (ψ : ∀ i, Xp i → Zp i ≃ Yp i)
  [Fintype I] [Fintype Y] [Fintype Z] [∀ i, Fintype (Yp i)]
  [∀ i, Fintype (Zp i)] [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)]
  (μ : ProbDist (Bundle Z Zp))
  (e : Enc M (Bundle Z Zp) (Bundle X Xp) n)

variable [Nonempty X] [Nonempty Y] [∀ i, Nonempty (Xp i)] [∀ i, Nonempty (Yp i)]

lemma aux_bounds {a : ℝ × (I → ℝ)} (ha : a ∈ auxSet μ) :
    0 ≤ a.1 ∧ ∀ i, 0 ≤ a.2 i ∧ a.2 i ≤ a.1 := by
  obtain ⟨U,inst,K,hK,rfl⟩ := ha
  exact ⟨gains_nonneg μ proj K hK,gains_bounds μ proj K hK⟩

lemma word_log {A : Type} [Fintype A] :
    log2 (Fintype.card (Fin n → A)) = (n:ℝ) * log2 (Fintype.card A) := by
  unfold log2
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow,mul_div_assoc]

theorem finite_block (d : Dec M Y Yp n) (hn : 0 < n)
    {a : ℝ × (I → ℝ)} (ha : Charges φ ψ μ e a)
    {δ : ℝ} (herr : error φ ψ μ e d ≤ δ) :
    a.1 ≤ common μ ∧ ∃ s : I → ℝ, (∀ i, 0 ≤ s i) ∧
      (∑ i, s i) ≤ (n:ℝ) * (common μ - a.1) ∧
      ∀ i, (1 - δ) * log2 (Fintype.card (M i)) ≤
        s i + (n:ℝ) * (baseline μ i + a.2 i) + 1 := by
  let P := sampleLaw M μ n
  let C := publicWord φ ψ e
  let s := fun i ↦ log2 (Fintype.card (M i)) - Hc P (fun w ↦ w.1 i) C
  have hs (i) : 0 ≤ s i := sub_nonneg.mpr (Hc_card P _ _)
  have hm : P.map Prod.fst = ProbDist.uniform := by
    unfold P sampleLaw law
    rw [Known.Operational.map_fst_eq_fst,prod_fst']
  have hsum : (∑ i, s i) ≤ (n:ℝ) * (common μ - a.1) := by
    refine (common_budget P Prod.fst hm C).trans ?_
    have h := H_word P C
    rw [← Fintype.card_congr (φ (Classical.arbitrary X))] at h
    change H P C - Hc (sampleLaw M μ n) (publicWord φ ψ e) Prod.fst ≤ _
    rw [ha.1,common]
    linarith
  refine ⟨?_,s,hs,hsum,fun i ↦ ?_⟩
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
      ((sum_nonneg (fun i _ ↦ hs i)).trans hsum) (by positivity))
  have h := private_rate P (fun w ↦ w.1 i) (privateWord φ ψ e i) C (d i)
    ((error_event φ ψ μ e d i).trans herr)
  rw [word_log,← Fintype.card_congr (ψ i (Classical.arbitrary (Xp i)))] at h
  have h' : (n:ℝ) * ((base μ proj).2 i - a.2 i) ≤
      Hc P (privateWord φ ψ e i) (fun w ↦ (w.1 i,C w)) := ha.2 i
  rw [baseline_eq]
  unfold s
  linarith

lemma count_log (n : ℕ) (r : ℝ) : (n:ℝ) * r - 1 ≤ log2 (count n r) := by
  have h : (2:ℝ) ^ ((n:ℝ)*r-1) ≤ (count n r:ℝ) := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    have h1 : (1:ℝ) ≤ count n r := by exact_mod_cast le_max_left 1 _
    have h2 : (⌊(2:ℝ)^((n:ℝ)*r)⌋₊:ℝ) ≤ count n r := by exact_mod_cast le_max_right 1 _
    linarith [Nat.lt_floor_add_one ((2:ℝ)^((n:ℝ)*r))]
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_rpow (by norm_num : (0:ℝ)<2)] at hl
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr hl

end
end InfoTheory.PaperProofs.Dmbc
