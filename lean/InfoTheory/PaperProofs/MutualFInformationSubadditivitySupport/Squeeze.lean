import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Sep

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


theorem joined_limit {D L U : ℝ → ℝ} {a b : ℝ}
    (hl : Tendsto L (𝓝[≠] 0) (𝓝 a)) (hu : Tendsto U (𝓝[≠] 0) (𝓝 b))
    (hr : ∀ᶠ t in 𝓝[>] 0, L t ≤ D t ∧ D t ≤ U t)
    (hn : ∀ᶠ t in 𝓝[<] 0, U t ≤ D t ∧ D t ≤ L t) :
    Tendsto D (𝓝[≠] 0) (𝓝 a) := by
  have hlr := hl.mono_left (nhdsGT_le_nhdsNE 0)
  have hll := hl.mono_left (nhdsLT_le_nhdsNE 0)
  have hur := hu.mono_left (nhdsGT_le_nhdsNE 0)
  have hul := hu.mono_left (nhdsLT_le_nhdsNE 0)
  have he : a = b := le_antisymm
    (le_of_tendsto_of_tendsto hlr hur (hr.mono fun t h => h.1.trans h.2))
    (le_of_tendsto_of_tendsto hul hll (hn.mono fun t h => h.1.trans h.2))
  subst b
  rw [← Iio_union_Ioi,nhdsWithin_union,tendsto_sup]
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hul hll
    (hn.mono fun t h => h.1) (hn.mono fun t h => h.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlr hur
    (hr.mono fun t h => h.1) (hr.mono fun t h => h.2)⟩

theorem corrected_limit {g : ℝ → ℝ} {a : ℝ} (h0 : g 0 = 0)
    (h : HasDerivAt g a 0) : Tendsto (fun t => g t / t) (𝓝[≠] 0) (𝓝 a) := by
  simpa [h0,smul_eq_mul,div_eq_inv_mul] using h.tendsto_slope_zero

theorem derivative_squeeze {g h : ℝ → ℝ} {a b m n : ℝ}
    (hg : g 0 = 0) (hh : h 0 = 0) (hg' : Separates g m) (hh' : Separates h n)
    (hp : HasDerivAt (fun u => g u + (f (1+u)-f 1)/6) a 0)
    (hn : HasDerivAt (fun u => h u - (f (1+u)-f 1)/6) b 0) :
    DifferentiableAt ℝ f 1 := by
  have hp' := corrected_limit (by simp [hg]) hp
  have hn' := corrected_limit (by simp [hh]) hn
  have hl := (hp'.sub_const m).const_mul 6
  have hu := (hn'.const_sub n).const_mul 6
  suffices hd : HasDerivAt f (6*(a-m)) 1 from hd.differentiableAt
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [smul_eq_mul,← div_eq_inv_mul]
  apply joined_limit hl hu
  · filter_upwards [hg'.1,hh'.1] with t ht ht'
    simp only [div_eq_mul_inv] at ht ht' ⊢
    constructor <;> linarith
  · filter_upwards [hg'.2,hh'.2] with t ht ht'
    simp only [div_eq_mul_inv] at ht ht' ⊢
    constructor <;> linarith

open Lean in
run_cmd do
  for n in #[``joined_limit, ``corrected_limit, ``derivative_squeeze] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
