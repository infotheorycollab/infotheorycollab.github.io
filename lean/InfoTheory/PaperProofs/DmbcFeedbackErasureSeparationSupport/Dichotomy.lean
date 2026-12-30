import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Optimum

namespace InfoTheory.PaperProofs.Dmbc
open Finset Bridge Solutions.WiretapWithFeedbackCapacitySupport
open scoped Classical
noncomputable section
variable {I Z : Type} [Fintype I] [Fintype Z] {Zp : I → Type} [∀ i, Fintype (Zp i)]
  (μ : ProbDist (Bundle Z Zp))

variable [Nonempty I] {c : ℝ}

def rmin := univ.inf' univ_nonempty (omitPrice μ)

lemma minimal_projection : ∃ a ∈ auxSet μ, a.1 = rmin μ ∧ T a = total μ := by
  obtain ⟨j,_,he⟩ := exists_mem_eq_inf' univ_nonempty (omitPrice μ)
  rw [rmin,he]
  exact omit_aux μ j

theorem sandwich (hc : 0 ≤ c) (ht : 0 < total μ) :
    0 < total μ / ((Fintype.card I:ℝ)-1) ∧
    total μ / ((Fintype.card I:ℝ)-1) ≤ rmin μ ∧
    total μ * min 1 (c / rmin μ) ≤ gainAt μ c ∧
    gainAt μ c ≤ min (((Fintype.card I:ℝ)-1)*c) (total μ) := by
  obtain ⟨a,ha,he,ht'⟩ := minimal_projection μ
  have hb := linear_bound μ ha
  rw [he,ht'] at hb
  have hp := (aux_bounds μ ha).1
  rw [he] at hp
  have hk := pos_of_mul_pos_left (ht.trans_le hb) hp
  have hr := pos_of_mul_pos_right (ht.trans_le hb) hk.le
  refine ⟨div_pos ht hk,(div_le_iff₀ hk).mpr (by rwa [mul_comm]),?_,(gain_bounds μ hc).2⟩
  let x := min 1 (c / rmin μ)
  have hx : 0 ≤ x := le_min zero_le_one (div_nonneg hc hr.le)
  have hl : x * rmin μ ≤ c := (le_div_iff₀ hr).mp (min_le_right _ _)
  refine (max_gain μ hc).2 ⟨x • a,⟨scale_aux μ hx (min_le_left _ _) ha,?_⟩,?_⟩
  · change x*a.1 ≤ c
    rwa [he]
  · change T (x • a) = total μ * x
    rw [← ht']
    simp only [T,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,Prod.smul_fst,← mul_sum]
    ring

theorem strict_gain (hc : 0 ≤ c) :
    0 < gainAt μ c ↔ 0 < c ∧ 0 < total μ := by
  constructor
  · intro hg
    obtain ⟨hl,hr⟩ := le_min_iff.mp (gain_bounds μ hc).2
    refine ⟨?_,hg.trans_le hr⟩
    rcases hc.eq_or_lt with he|he
    · rw [← he,mul_zero] at hl
      rw [← he] at hg
      exact False.elim (hg.not_ge hl)
    exact he
  · rintro ⟨hc',ht⟩
    obtain ⟨hp,hl,h,_⟩ := sandwich μ hc ht
    exact (mul_pos ht (lt_min zero_lt_one (div_pos hc' (hp.trans_le hl)))).trans_le h

theorem cuts {R : I → ℝ} (hr : R ∈ region (baseline μ) c (auxSet μ)) :
    (∀ i, R i ≤ baseline μ i + c) ∧
    (∑ i, R i) ≤ (∑ i, baseline μ i) + c + total μ := by
  obtain ⟨a,ha,_,_,h⟩ := hr
  constructor
  · intro i
    have hi := h {i} (singleton_nonempty _)
    simp only [sum_singleton,Pi.add_apply] at hi
    linarith [((aux_bounds μ ha).2 i).2]
  · have hs := h _ univ_nonempty
    simp only [Pi.add_apply,sum_add_distrib] at hs
    have ht := total_bound μ ha
    unfold T at ht
    linarith

end
end InfoTheory.PaperProofs.Dmbc
