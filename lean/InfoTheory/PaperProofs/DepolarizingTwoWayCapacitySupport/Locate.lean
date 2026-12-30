import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Tilt
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Kernel
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
variable {p f K : ℝ} {n : ℕ}

theorem interior_max {F : ℝ → ℝ} (h : Continuous F)
    (h₀ : F 0 = 0) (h₁ : F 1 = 0)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hf : 0 < F p) :
    ∃ q, 0 < q ∧ q < 1 ∧ 0 < F q ∧ ∀ x ∈ Set.Icc (0:ℝ) 1, F x ≤ F q := by
  obtain ⟨q,hq,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨p,hp⟩ h.continuousOn
  have he := hf.trans_le (hm hp)
  refine ⟨q,lt_of_le_of_ne hq.1 ?_,lt_of_le_of_ne hq.2 ?_,he,fun _ hx => hm hx⟩
  · rintro rfl
    exact he.ne' h₀
  rintro rfl
  exact he.ne' h₁

theorem local_witness (hp : 0 < p) (hu : p < 1/2)
    (hf : 0 < f) (ht : OneShot n p f (1/K)) (k m : ℕ) :
    ∃ (F : ℝ → ℝ) (q : ℝ), 0 < q ∧ q < 1 ∧ 0 < F q ∧
      Block (k*n+m+2) ((1/K)^k*2^m*9) F ∧
      (∀ x ∈ Set.Icc (0:ℝ) 1, F x ≤ F q) ∧
      f^k * (p*(1-p)) ≤ F q ∧ F q ≤ ramp p q^m := by
  obtain ⟨c,v,hc,hb,hv,he⟩ := ht
  have hw : Block n (1/K) (expect n c) := ⟨c,v,hc,fun i hi => (hb i hi).1,hv,rfl⟩
  let F := localized (expect n c) p k m
  have hF : F p = f^k * (p*(1-p)) := by simp [F,localized,he,ramp]
  have hpp : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp.le,by linarith⟩
  have ht' : Continuous F := by
    have h := continuous_expect n c
    unfold F localized ramp
    fun_prop (disch := linarith)
  have he' : 0 < F p := by
    have : 0 < 1-p := by linarith
    rw [hF]
    positivity
  obtain ⟨q,hq,hq',heq,hm⟩ := interior_max ht' (by simp [F,localized])
    (by simp [F,localized]) hpp he'
  refine ⟨F,q,hq,hq',heq,localized_block hp hu hw k m,hm,hF.ge.trans (hm p hpp),?_⟩
  have hqq : q ∈ Set.Icc (0:ℝ) 1 := ⟨hq.le,hq'.le⟩
  have hx := hw.nonneg hqq
  have hy := ramp_pos hu hq.le
  have hz : q*(1-q) ≤ 1 := by nlinarith
  exact (mul_le_of_le_one_right (by positivity) hz).trans
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hx (expect_le_one hb hqq)))

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.interior_max, ``PPT.local_witness] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
