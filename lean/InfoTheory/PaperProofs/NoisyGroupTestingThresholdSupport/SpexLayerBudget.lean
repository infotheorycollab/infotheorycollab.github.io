import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexLayerExpansion

/-! A positive linear error budget suffices for expansion in a layered
design with logarithmic degree. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

theorem layer_budget (b η : ℝ) (hb : 0 < b) (hη : 0 < η) :
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∀ n D : ℕ,
      b * Real.log (n+1:ℝ) ≤ D → 4 ≤ η*D →
      ∃ h : ℕ, (h:ℝ) ≤ η*D/2 ∧ (n+1:ℝ)^9*(2^D*ρ^h) ≤ 1 := by
  let C := (Real.log 2 + 9/b) * 4 / η
  have hc : 0 < C := by
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    unfold C
    positivity
  refine ⟨Real.exp (-C), ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩, ?_⟩
  intro n D hd hηD
  let h := ⌈η*D/4⌉₊
  have hh : η*D/4 ≤ (h:ℝ) := Nat.le_ceil _
  have hu : (h:ℝ) < η*D/4 + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨h,by linarith only [hu,hηD],?_⟩
  have he : η*D/4*C = D*(Real.log 2 + 9/b) := by unfold C; field_simp
  have hbudget := mul_le_mul_of_nonneg_right hh hc.le
  rw [he] at hbudget
  have hs := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 9/b)
  rw [show b*Real.log (n+1:ℝ)*(9/b) = 9*Real.log (n+1:ℝ) by field_simp] at hs
  rw [← Real.exp_log (by positivity : (0:ℝ) < n+1), ← Real.exp_log (by norm_num : (0:ℝ) < 2),
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
    ← Real.exp_add, Real.exp_le_one_iff]
  push_cast
  linarith only [hbudget,hs]

theorem logarithmic_expansion (b η : ℝ) (hb : 0 < b) (hη : 0 < η) :
    ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∀ {n T D B : ℕ} [Nonempty (Fin B)]
      {row : Fin n → Fin D → Fin B → Fin T}, Aligned row →
      ∀ (active : Finset (Fin n)) (budget : ℕ), (budget:ℝ) ≤ B*ρ →
      b * Real.log (n+1:ℝ) ≤ D → 4 ≤ η*D →
      weight (fun x => ¬Expands (pools (layers row) x) active D budget η) ≤
        (Fintype.card (Fin n → Fin D → Fin B):ℝ)*(2/(n+1:ℝ)) := by
  obtain ⟨ρ,hρ,hw⟩ := layer_budget b η hb hη
  refine ⟨ρ,hρ,?_⟩
  intro n T D B _ row hr active budget hbud hD hd
  obtain ⟨h,hh,hs⟩ := hw n D hD hd
  exact layered_expansion_probability hr active hbud hh hρ.1.le hs

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  let axs ← collectAxioms ``logarithmic_expansion
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
