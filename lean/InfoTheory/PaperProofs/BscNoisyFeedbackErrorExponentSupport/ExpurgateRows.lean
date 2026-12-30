import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.MLAffinity

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
noncomputable section
variable {K M n : ℕ}

theorem select_rows (hK : K = 2*M) (f : Fin K → ℝ) (hf : ∀ i, 0 ≤ f i)
    (h : ∑ i, f i ≤ (M:ℝ)) :
    ∃ e : Fin M ↪ Fin K, ∀ i, f (e i) < 1 := by
  classical
  let S := Finset.univ.filter fun i => 1 ≤ f i
  have hs : (S.card:ℝ) ≤ M := by
    calc
      _ = ∑ _i ∈ S, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ S, f i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i, f i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hf i)
      _ ≤ _ := h
  have hs' : S.card ≤ M := by exact_mod_cast hs
  have ht : Fintype.card (Fin M) ≤ Fintype.card ↥(Sᶜ : Finset (Fin K)) := by
    rw [Fintype.card_fin,Fintype.card_coe,Finset.card_compl,Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ht
  refine ⟨e.trans (Function.Embedding.subtype _),fun i => ?_⟩
  have hi := (e i).property
  simpa [S] using hi

def clipped (p q L : ℝ) (E : FeedbackEncoder K n) (i j : Fin K) :=
  if j = i then 0 else min 1 (L*affinity p q E i j)

def maximalCode (p q : ℝ) (n M : ℕ) (B : ℝ) :=
  ∃ (enc : FeedbackEncoder M n) (dec : Decoder M n), ∀ i, messageError p q enc dec i ≤ B

theorem clipped_nonneg (p q : ℝ) {L : ℝ} (hL : 0 < L) (E : FeedbackEncoder K n)
    (i j : Fin K) : 0 ≤ clipped p q L E i j := by
  unfold clipped
  split
  · exact le_rfl
  · exact le_min zero_le_one (mul_nonneg hL.le (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))

/-- Expurgate using the clipped affinity. Every retained row is below one,
so every pair in that row is in the linear part of the clipping function. -/
theorem expurgate_rows (p q : ℝ) (hK : K = 2*M) (hM : 0 < M)
    (E : FeedbackEncoder K n) {L : ℝ} (hL : 0 < L)
    (h : (∑ i, ∑ j, clipped p q L E i j) ≤ (M:ℝ)) :
    maximalCode p q n M L⁻¹ := by
  classical
  obtain ⟨e,he⟩ := select_rows hK (fun i => ∑ j, clipped p q L E i j)
    (fun _ => Finset.sum_nonneg fun _ _ => clipped_nonneg p q hL E _ _) h
  let E' : FeedbackEncoder M n := fun t i => E t (e i)
  obtain ⟨dec,hd⟩ := ml_affinity p q hM E'
  refine ⟨E',dec,fun i => (hd i).trans ?_⟩
  rw [← one_div,le_div_iff₀ hL,mul_comm,Finset.mul_sum]
  have hf (j : Fin M) : L*(if j = i then 0 else affinity p q E' i j) =
      clipped p q L E (e i) (e j) := by
    have ht : clipped p q L E (e i) (e j) < 1 :=
      (Finset.single_le_sum (f:=clipped p q L E (e i))
        (fun _ _ => clipped_nonneg p q hL E _ _) (Finset.mem_univ (e j))).trans_lt (he i)
    by_cases hji : j = i
    · simp [clipped,hji]
    · simp only [clipped,e.injective.eq_iff,ite_eq_right hji] at ht ⊢
      rw [min_eq_right (lt_of_not_ge (fun hu => ht.not_ge (le_min le_rfl hu))).le]
      rfl
  simp_rw [hf]
  rw [← Finset.sum_image e.injective.injOn]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => clipped_nonneg p q hL E _ _)).trans (he i).le

theorem maximal_to_average {p q B : ℝ} (hM : 0 < M) (h : maximalCode p q n M B) :
    noisyMinError p q n M ≤ B := by
  obtain ⟨E,D,hD⟩ := h
  refine (noisyMin_le_code E D).trans ?_
  change 1/(M:ℝ) * ∑ i, messageError p q E D i ≤ B
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hD i))
    (show 0 ≤ 1/(M:ℝ) by positivity)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

end
open Lean Elab Command in
run_cmd do
  for result in #[``expurgate_rows,``maximal_to_average] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
