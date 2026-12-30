import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.PositiveContinuous

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
open Real Set Filter Topology Structure Global Divergence
open InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open scoped Classical

variable {d η : ℝ}

private lemma dual_to_root {g j k : ℝ} (hk : 0 < k) (hη : 0 < η)
    (h : ∀ t : ℝ, 0 ≤ t → 2*t*g ≤ j + t^2*((1+η)^2/k)) :
    g ≤ (1+η)*Real.sqrt (j/k) := by
  by_cases hg : g ≤ 0
  · exact hg.trans (by positivity)
  have hp : 0 < g := lt_of_not_ge hg
  have h₁ := h (g*k/(1+η)^2) (by positivity)
  have hv : 0 < 1+η := by linarith
  field_simp at h₁
  rw [← div_le_iff₀' hv]
  apply Real.le_sqrt_of_sq_le
  field_simp
  linarith

def bound (eg : Bool) (d η C : ℝ) (P : Post) :=
  (eg = true → X P = 0) →
    gain d P ≤ (1+η)*Real.sqrt (J d P/(gamma eg*K)) + C*J d P

lemma near_zero (hd : 0 < d) (hd' : d < 1/2) (eg : Bool) (hη : 0 < η)
    (U : Post) (hj : J d U = 0) (hg : 0 ≤ gain d U) :
    ∀ᶠ P in 𝓝 U, bound eg d η 1 P := by
  obtain ⟨o,h⟩ := zero_law hd hd' U hj hg
  have ha := h.range
  have hb : 0 < b U ∧ b U < 1 := by rw [←h.ca];exact ha
  have hv := mf_cont h.cov ha.1 ha.2 hb.1 hb.2
  have hk := mul_pos (gamma_pos eg) K_pos
  have hm : normSq eg d o U U < (1+η)^2/(gamma eg*K) := by
    rw [norm_optimal hd hd' eg hj h]
    exact div_lt_div_of_pos_right (by nlinarith) hk
  filter_upwards [(norm_cont hd hd' eg h).eventually (gt_mem_nhds hm),
    (mix_cont o).continuousAt.eventually (lt_mem_nhds (show 0 < mix o U by rw [h.mix_eq]; exact s_pos)),
    hv.eventually (lt_mem_nhds (show 0 < mf U by rw [h.mf_eq];exact K_pos)),
    a_cont.continuousAt.eventually (lt_mem_nhds ha.1),
    a_cont.continuousAt.eventually (gt_mem_nhds ha.2),
    b_cont.continuousAt.eventually (lt_mem_nhds hb.1),
    b_cont.continuousAt.eventually (gt_mem_nhds hb.2)]
    with P hM hmix hf ha₁ ha₂ hb₁ hb₂
  intro hX
  apply le_add_of_le_of_nonneg _ (mul_nonneg zero_le_one (J_nonneg hd hd' P))
  refine dual_to_root hk hη fun t ht => ?_
  exact (gain_young hd hd' eg U P hX h.ori (le_of_lt hmix) hf ha₁ ha₂ hb₁ hb₂ t ht).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (le_of_lt hM) (sq_nonneg t)) _)

lemma near_any (hd : 0 < d) (hd' : d < 1/2) (eg : Bool) (hη : 0 < η)
    (U : Post) : ∃ C > 0, ∀ᶠ P in 𝓝 U, bound eg d η C P := by
  suffices h : J d U = 0 ∧ 0 ≤ gain d U ∨ ∃ C > 0, gain d U < C*J d U by
    rcases h with ⟨hj,hg⟩|⟨C,hC,hg⟩
    · exact ⟨1,one_pos,near_zero hd hd' eg hη U hj hg⟩
    refine ⟨C,hC,?_⟩
    have he : ∀ᶠ P in 𝓝 U, gain d P < C*J d P :=
      (isOpen_lt (gain_cont d) (continuous_const.mul (J_cont hd hd'))).mem_nhds hg
    filter_upwards [he] with P hP
    intro _
    exact le_add_of_nonneg_of_le (by positivity) hP.le
  rcases (J_nonneg hd hd' U).eq_or_lt with hj|hj
  · rcases le_or_gt 0 (gain d U) with hg|hg
    · exact Or.inl ⟨hj.symm,hg⟩
    exact Or.inr ⟨1,one_pos,by linarith⟩
  refine Or.inr ⟨1+|gain d U|/J d U,by positivity,?_⟩
  rw [add_mul,div_mul_cancel₀ _ hj.ne']
  linarith [le_abs_self (gain d U)]

theorem uniform (eg : Bool) (hd : 0 < d) (hd' : d < 1/2) : Uniform eg d := by
  intro η hη
  let good (S : Set Post) := ∃ C > 0, ∀ P ∈ S, bound eg d η C P
  haveI : CompactSpace (Table Cell) :=
    isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ _)
  have hu : good univ := by
    apply (isCompact_univ (X := Post)).induction_on (p := good)
    · exact ⟨1,one_pos,by simp⟩
    · rintro S T h ⟨C,hC,hT⟩
      exact ⟨C,hC,fun P hP => hT P (h hP)⟩
    · rintro S T ⟨A,hA,hS⟩ ⟨B,hB,hT⟩
      refine ⟨max A B,lt_max_of_lt_left hA,fun P hP hX => ?_⟩
      rcases hP with hP|hP
      · exact (hS P hP hX).trans (add_le_add_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (J_nonneg hd hd' P)) _)
      exact (hT P hP hX).trans (add_le_add_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (J_nonneg hd hd' P)) _)
    intro U _
    obtain ⟨C,hC,h⟩ := near_any hd hd' eg hη U
    exact ⟨{P | bound eg d η C P}, mem_nhdsWithin_of_mem_nhds h,C,hC,fun P hP => hP⟩
  obtain ⟨C,hC,h⟩ := hu
  refine ⟨C,hC,fun t ht => ?_⟩
  obtain ⟨P,rfl⟩ := all_atoms t
  rw [slack_eq hd hd',gain_eq]
  exact ⟨J_nonneg hd hd' P,h P (mem_univ P) (fun e => (x_fair P).mp (ht e))⟩

open Lean in
run_cmd do
  for n in #[``near_zero, ``near_any, ``uniform] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Positive
end
