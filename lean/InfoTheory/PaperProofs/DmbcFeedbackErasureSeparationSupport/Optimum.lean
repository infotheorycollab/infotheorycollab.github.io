import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Correlation

namespace InfoTheory.PaperProofs.Dmbc
open Finset Bridge Solutions.WiretapWithFeedbackCapacitySupport
open scoped Classical
noncomputable section
variable {I Z : Type} [Fintype I] [Fintype Z] {Zp : I → Type} [∀ i, Fintype (Zp i)]
  (μ : ProbDist (Bundle Z Zp))

abbrev gainAt (c : ℝ) :=
  sumCap (region (baseline μ) c (auxSet μ)) - ((∑ i, baseline μ i) + c)

lemma min_price :
    IsLeast (Prod.fst '' {a ∈ auxSet μ | T a = total μ}) (wyner (auxSet μ) (total μ)) := by
  have hi := (isCompact_tuples μ (@proj I Zp)).inter_right
    (isClosed_eq (show Continuous (@T I _) by unfold T; fun_prop)
      (continuous_const (y := total μ)))
  obtain ⟨a,ha,h⟩ := hi.exists_isMinOn ⟨_,tuples_base μ proj,rfl⟩ continuous_fst.continuousOn
  have hm : IsLeast (Prod.fst '' {a ∈ auxSet μ | T a = total μ}) a.1 := by
    refine ⟨⟨a,ha,rfl⟩,?_⟩
    rintro _ ⟨b,hb,rfl⟩
    exact h hb
  unfold wyner
  rw [hm.csInf_eq]
  exact hm

variable [Nonempty I] {c : ℝ}

lemma max_gain (hc : 0 ≤ c) :
    IsGreatest (T '' {a ∈ auxSet μ | a.1 ≤ c}) (gainAt μ c) := by
  obtain ⟨a,_,_,hg,he⟩ := sumCap_region (baseline_nonneg μ) hc
    (isCompact_tuples μ proj) (tuples_zero μ proj) (fun _ ha i ↦ ((aux_bounds μ ha).2 i).1)
  unfold gainAt auxSet
  rw [he,add_sub_cancel_left]
  exact hg

theorem relaxed_attained (hc : 0 ≤ c) :
    IsLeast ((fun a ↦ total μ - T a) '' {a ∈ auxSet μ | a.1 ≤ c})
      (total μ - gainAt μ c) := by
  obtain ⟨a,ha,he⟩ := (max_gain μ hc).1
  refine ⟨⟨a,ha,by simp only [he]⟩,?_⟩
  rintro _ ⟨b,hb,rfl⟩
  exact sub_le_sub_left ((max_gain μ hc).2 ⟨b,hb,rfl⟩) _

theorem sum_formula (hc : 0 ≤ c) :
    sumCap (region (baseline μ) c (auxSet μ)) = (∑ i, baseline μ i) + c + total μ -
      relaxed (auxSet μ) (total μ) c := by
  rw [relaxed,(relaxed_attained μ hc).csInf_eq]
  unfold gainAt
  ring

lemma gain_bounds (hc : 0 ≤ c) :
    0 ≤ gainAt μ c ∧ gainAt μ c ≤ min (((Fintype.card I:ℝ)-1)*c) (total μ) := by
  have h := max_gain μ hc
  refine ⟨h.2 ⟨0,⟨tuples_zero μ proj,hc⟩,by simp [T]⟩,?_⟩
  obtain ⟨a,⟨ha,hl⟩,he⟩ := h.1
  rw [← he]
  exact le_min ((linear_bound μ ha).trans (mul_le_mul_of_nonneg_left hl
    (sub_nonneg.mpr (by exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := I)))))) (total_bound μ ha)

theorem threshold (hc : 0 ≤ c) :
    gainAt μ c = total μ ↔ wyner (auxSet μ) (total μ) ≤ c := by
  have h := max_gain μ hc
  have l := min_price μ
  constructor
  · intro e
    obtain ⟨a,⟨ha,hl⟩,he⟩ := h.1
    exact (l.2 ⟨a,⟨ha,he.trans e⟩,rfl⟩).trans hl
  · intro e
    obtain ⟨a,⟨ha,ht⟩,he⟩ := l.1
    exact le_antisymm ((gain_bounds μ hc).2.trans (min_le_right _ _))
      (h.2 ⟨a,⟨ha,he.le.trans e⟩,ht⟩)

end
end InfoTheory.PaperProofs.Dmbc
