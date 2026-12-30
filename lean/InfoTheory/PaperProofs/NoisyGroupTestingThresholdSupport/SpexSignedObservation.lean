import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexSignedCleanup
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexSignedTail
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.TrimmingSimulator

/-! On the actual product-noise experiment, convert the two sign-tail
estimates to a uniform margin for simultaneous cleanup. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset

noncomputable section

variable {n T : ℕ}

def displayedProb (p : ℝ) (pool : Fin T → Finset (Fin n)) (S : Finset (Fin n))
    (j : Fin T) : ℝ := if (pool j ∩ S).Nonempty then 1-p else p

theorem observation_eq (p : ℝ) (pool : Fin T → Finset (Fin n)) (S : Finset (Fin n))
    (b : Fin T → Bool) :
    (∏ j, noisyRowMass p (pool j) S (b j)) = bernoulliCubeMass (displayedProb p pool S) b := by
  apply prod_congr rfl
  intro j _
  cases b j <;> by_cases h : (pool j ∩ S).Nonempty <;> simp [noisyRowMass, displayedProb, h]

theorem displayedProb_clean (p : ℝ) {pool : Fin T → Finset (Fin n)} {S : Finset (Fin n)}
    {i : Fin n} {j : Fin T} (hj : j ∈ clean pool S i) :
    displayedProb p pool S j = if i ∈ S then 1-p else p := by
  obtain ⟨hi,hd⟩ := (mem_filter.mp hj).2
  have he : (pool j ∩ S).Nonempty ↔ i ∈ S := by
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨hp,hs⟩ := mem_inter.mp hk
      by_cases hki : k = i
      · exact hki ▸ hs
      · exact (disjoint_left.mp hd (mem_erase.mpr ⟨hki,hp⟩) hs).elim
    · exact fun hs => ⟨i,mem_inter.mpr ⟨hi,hs⟩⟩
  simp only [displayedProb, he]

open scoped Classical in
def observationProb (p : ℝ) (pool : Fin T → Finset (Fin n)) (S : Finset (Fin n))
    (P : (Fin T → Bool) → Prop) : ℝ :=
  ∑ b, if P b then ∏ j, noisyRowMass p (pool j) S (b j) else 0

private theorem mass_witness {ι : Type*} {A : Finset ι} {m : ℝ}
    (hm : 0 ≤ m) (P : ι → Prop) [DecidablePred P] (h : ∃ i ∈ A, P i) :
    m ≤ ∑ i ∈ A, if P i then m else 0 := by
  obtain ⟨i,hi,hp⟩ := h
  have hs := single_le_sum (f := fun k => if P k then m else 0)
    (fun k (_ : k ∈ A) => by split <;> first | exact le_rfl | exact hm) hi
  simpa [hp] using hs

theorem separation_union {p η : ℝ} {c : ℚ} {pool : Fin T → Finset (Fin n)}
    {S active : Finset (Fin n)} {D : ℕ} (hD : 0 < D)
    (hu : ∀ j, displayedProb p pool S j ∈ Set.Icc (0:ℝ) 1) :
    observationProb p pool S (fun b => ¬Separated pool b active S D c η) ≤
      (∑ i ∈ active ∩ S, tailMass pool S D (displayedProb p pool S) (fun t => t ≤ c+η) i) +
      (∑ i ∈ active \ S, tailMass pool S D (displayedProb p pool S) (fun t => c-η ≤ t) i) := by
  classical
  unfold tailMass observationProb
  rw [sum_comm (s := active ∩ S), sum_comm (s := active \ S), ← sum_add_distrib]
  apply sum_le_sum
  intro b _
  rw [observation_eq]
  have hm := bernoulliCubeMass_nonneg _ (fun j => (hu j).1) (fun j => (hu j).2) b
  have ha (A : Finset (Fin n)) (P : Fin n → Prop) [DecidablePred P] :
      0 ≤ ∑ i ∈ A, if P i then bernoulliCubeMass (displayedProb p pool S) b else 0 :=
    sum_nonneg fun _ _ => by split <;> first | exact hm | exact le_rfl
  split
  · rename_i h
    unfold Separated at h
    push Not at h
    obtain ⟨i,hi,he⟩ := h
    by_cases hs : i ∈ S
    · have he' : (signedCount pool b S i : ℝ) ≤ ((c:ℝ)+η)*D := by
        by_contra! hn
        exact (he (fun _ => hn)).1 hs
      refine le_add_of_le_of_nonneg (mass_witness hm _ ?_) (ha _ _)
      exact ⟨i,mem_inter.mpr ⟨hi,hs⟩,(div_le_iff₀ (by positivity)).mpr he'⟩
    · have he' := (he (fun h => (hs h).elim)).2
      refine le_add_of_nonneg_of_le (ha _ _) (mass_witness hm _ ?_)
      exact ⟨i,mem_sdiff.mpr ⟨hi,hs⟩,(le_div_iff₀ (by positivity)).mpr he'⟩
  · exact add_nonneg (ha _ _) (ha _ _)

/-- Once the two pre-noise type counts are controlled, the probability
of any insufficient margin is small under the original BSC observations.
The initializer can use these very same observations. -/
theorem separation_failure_le {D : ℕ} {θ p x β γ η ε L : ℝ} {c : ℚ}
    {pool : Fin T → Finset (Fin n)} {S active : Finset (Fin n)}
    (hp : p ∈ Set.Ioo (0:ℝ) 1) (hD : 0 < D) (hβx : 0 < β*x)
    (hd₁ : (θ+2*ε)*L*(β*x) ≤ D*(θ+γ))
    (hd₀ : (1+2*ε)*L*(β*x) ≤ D*(1+γ))
    (he₁ : TypeEnvelope pool S (active ∩ S) D x θ ε L)
    (he₀ : TypeEnvelope pool S (active \ S) D x 1 ε L)
    (hs : ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ z ∈ Set.Icc (0:ℝ) 1,
        (y*(2*z-1) ≤ (c:ℝ)+η → θ+γ ≤ spexA p x β y z) ∧
        ((c:ℝ)-η ≤ y*(2*z-1) → 1+γ ≤ spexB p x β y z)) :
    observationProb p pool S (fun b => ¬Separated pool b active S D c η) ≤
      2*((D+1:ℝ)^2 * Real.exp (-ε*L)) := by
  have hq : 1-p ∈ Set.Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self _ hp.1⟩
  have hu (j) : displayedProb p pool S j ∈ Set.Icc (0:ℝ) 1 := by
    unfold displayedProb
    split
    · exact Set.Ioo_subset_Icc_self hq
    · exact Set.Ioo_subset_Icc_self hp
  rw [two_mul]
  refine (separation_union hD hu).trans (add_le_add
    (tailMass_sum hD hβx hd₁ he₁ hu hq ?_ (fun y hy z hz => (hs y hy z hz).1))
    (tailMass_sum hD hβx hd₀ he₀ hu hp ?_ (fun y hy z hz => (hs y hy z hz).2)))
  · intro i hi j hj
    simp [displayedProb_clean p hj, (mem_inter.mp hi).2]
  · intro i hi j hj
    simp [displayedProb_clean p hj, (mem_sdiff.mp hi).2]

end

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  for result in [``observation_eq, ``displayedProb_clean, ``separation_failure_le] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
