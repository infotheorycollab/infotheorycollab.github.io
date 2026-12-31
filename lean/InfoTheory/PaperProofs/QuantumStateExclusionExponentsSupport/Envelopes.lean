module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Laplace

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Finset Real Filter Topology
variable {J X : Type} [Fintype J] [Fintype X]
variable {P q l : J → ℝ} {L : X → J → ℝ} {R S : ℝ}

theorem divergence_self (P : J → ℝ) : divergence P P = 0 := by simp [divergence]

theorem le_F (hp : law P) {c : ℝ}
    (h : ∀ q, law q → supported q P → c ≤ divergence q P + penalty q l R) : c ≤ F P l R := by
  refine le_csInf ⟨_,Set.mem_image_of_mem _ (show P ∈ {q | law q ∧ supported q P} from
    ⟨hp,fun _ h => h⟩)⟩ ?_
  rintro _ ⟨q,⟨hq,hs⟩,rfl⟩
  exact h q hq hs

theorem F_nonneg (hp : law P) (l : J → ℝ) (R : ℝ) : 0 ≤ F P l R := by
  refine le_F hp fun q hq hs => add_nonneg (divergence_nonneg hp hq hs) ?_
  unfold penalty
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem F_missing (hp : law P) (hl : ¬supported P l) (R : ℝ) : F P l R = 0 := by
  apply le_antisymm _ (F_nonneg hp l R)
  simpa [divergence_self, penalty, hl] using F_le hp hp (fun _ h => h) l R

theorem F_vanish (hp : law P) (h : R + average P (fun j => log (l j)) ≤ 0) :
    F P l R = 0 := by
  apply le_antisymm _ (F_nonneg hp l R)
  apply (F_le hp hp (fun _ h => h) l R).trans
  rw [divergence_self,zero_add,penalty]
  split
  · exact max_le le_rfl h
  · exact le_rfl

theorem F_shift (hp : law P) (l : J → ℝ) (hrs : R ≤ S) :
    F P l R ≤ F P l S ∧ F P l S ≤ F P l R + (S-R) := by
  constructor
  · refine le_F hp fun q hq hs => (F_le hp hq hs l R).trans (add_le_add_right ?_ _)
    unfold penalty
    split
    · exact max_le_max le_rfl (by linarith)
    · exact le_rfl
  · rw [← sub_le_iff_le_add]
    refine le_F hp fun q hq hs => ?_
    have ht := F_le hp hq hs l S
    by_cases hs' : supported q l
    · rw [penalty,ite_eq_left hs'] at ht ⊢
      have hv : max 0 (S + ∑ j, q j * log (l j)) ≤ max 0 (R + ∑ j, q j * log (l j)) + (S-R) := by
        apply max_le <;> linarith [le_max_left (0:ℝ) (R + ∑ j, q j * log (l j)),
          le_max_right (0:ℝ) (R + ∑ j, q j * log (l j))]
      linarith
    · rw [penalty,ite_eq_right hs'] at ht ⊢
      linarith

def binaryCosts (l : J → ℝ) (R : ℝ) (i : Bool) (j : J) := if i then R + log (l j) else 0

theorem binary_average (hq : law q) (l : J → ℝ) (R : ℝ) :
    average q (binaryCosts l R true) = R + average q (fun j => log (l j)) := by
  simp [average,binaryCosts,mul_add,sum_add_distrib,← sum_mul,hq.2]

theorem F_equiv (hp : law P) (hs : supported P l) (R : ℝ) :
    F P l R = saddleValue P (binaryCosts l R) := by
  have ht : 0 < ∑ j, P j := hp.2.symm ▸ zero_lt_one
  have hk := saddle_iff hp.1 ht (binaryCosts l R)
  apply le_antisymm
  · apply (hk _).mpr
    intro q hq hu
    have hv := F_le hp hq hu l R
    rw [penalty,ite_eq_left (show supported q l from fun j hj => hs j (hu j hj))] at hv
    change F P l R ≤ divergence q P + max 0 (R+average q (fun j => log (l j))) at hv
    rcases le_total (R+average q (fun j => log (l j))) 0 with h|h
    · refine ⟨false,?_⟩
      rw [max_eq_left h] at hv
      simpa [average,binaryCosts] using hv
    · exact ⟨true,by rw [binary_average hq]; rwa [max_eq_right h] at hv⟩
  · refine le_F hp fun q hq hu => ?_
    obtain ⟨i,hi⟩ := (hk _).mp le_rfl q hq hu
    rw [penalty,ite_eq_left (show supported q l from fun j hj => hs j (hu j hj))]
    apply hi.trans
    apply add_le_add_right
    cases i
    · simp [average,binaryCosts]
    · rw [binary_average hq]
      exact le_max_right _ _

theorem F_attained (hp : law P) (l : J → ℝ) (R : ℝ) :
    ∃ q, law q ∧ supported q P ∧ divergence q P + penalty q l R = F P l R := by
  by_cases hs : supported P l
  · obtain ⟨q,hq,hu,hh⟩ := (saddle hp.1 (by rw [hp.2]; norm_num) (binaryCosts l R)).2
    refine ⟨q,hq,hu,le_antisymm ?_ (F_le hp hq hu l R)⟩
    rw [F_equiv hp hs,penalty,ite_eq_left (show supported q l from fun j hj => hs j (hu j hj)),
      add_max, max_le_iff]
    exact ⟨by simpa [average,binaryCosts] using hh false,by simpa only [binary_average hq] using! hh true⟩
  exact ⟨P,hp,fun _ h => h,by simp [penalty,hs,divergence_self,F_missing hp hs]⟩

theorem F_dual (hp : law P) (hs : supported P l) (R : ℝ) :
    IsGreatest ((fun t => t*R - log (∑ j, P j * exp (-t*log (l j)))) '' Set.Icc (0:ℝ) 1)
      (F P l R) := by
  rw [F_equiv hp hs]
  convert (saddle hp.1 (by rw [hp.2]; norm_num) (binaryCosts l R)).1 using 1
  have he s : pressure P (binaryCosts l R) s =
      s true*R - log (∑ j, P j * exp (-s true*log (l j))) := by
    have hh : partitionSum P (blend (binaryCosts l R) s) 1 =
        exp (-s true*R) * (∑ j, P j * exp (-s true*log (l j))) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_left_comm, ← exp_add]
      simp [blend,binaryCosts]
      ring_nf
      exact Or.inl trivial
    have hz : 0 < ∑ j, P j * exp (-s true*log (l j)) :=
      partition_pos hp.1 (by rw [hp.2]; norm_num) _ _
    rw [pressure,hh,log_mul (exp_pos _).ne' hz.ne', log_exp]
    ring
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    let s (i : Bool) := if i then t else 1-t
    refine ⟨s,⟨?_,?_⟩,he s⟩
    · rintro (_|_) <;> simp [s,ht.1,ht.2]
    · simp [s]
  · rintro ⟨s,hs,rfl⟩
    exact ⟨s true,law_bound hs _,(he s).symm⟩

/-- S₀ enters through a subnormalized reference weight. -/
def masked (P : J → ℝ) (L : X → J → ℝ) (j : J) : ℝ := by
  classical
  exact if ∀ x, 0 < L x j then P j else 0

def commonLetter (P : J → ℝ) (L : X → J → ℝ) := ∃ j, 0 < P j ∧ ∀ x, 0 < L x j

theorem masked_nonneg (hp : law P) (L : X → J → ℝ) (j : J) : 0 ≤ masked P L j := by
  unfold masked
  split
  · exact hp.1 _
  · exact le_rfl

theorem masked_pos (hp : law P) (h : commonLetter P L) : 0 < ∑ j, masked P L j := by
  obtain ⟨j,hj,hh⟩ := h
  exact sum_pos' (fun i _ => masked_nonneg hp L i) ⟨j,mem_univ _,by simp [masked,hh,hj]⟩

omit [Fintype J] in
theorem supported_masked : supported q (masked P L) ↔ supported q P ∧ ∀ x, supported q (L x) := by
  constructor
  · intro h
    have hh j (hj : 0 < q j) : 0 < P j ∧ ∀ x, 0 < L x j := by
      have ht := h j hj
      unfold masked at ht
      split at ht
      · exact ⟨ht,by assumption⟩
      · exact False.elim ((lt_irrefl _) ht)
    exact ⟨fun j hj => (hh j hj).1,fun x j hj => (hh j hj).2 x⟩
  · rintro ⟨hs,h⟩ j hj
    simp [masked,show ∀ x, 0 < L x j from fun x => h x j hj,hs j hj]

theorem divergence_masked (hq : law q) (h : ∀ x, supported q (L x)) :
    divergence q (masked P L) = divergence q P := by
  refine sum_congr rfl fun j _ => ?_
  rcases (hq.1 j).eq_or_lt with h₀|h₀
  · simp [← h₀]
  · simp [masked,show ∀ x, 0 < L x j from fun x => h x j h₀]

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
