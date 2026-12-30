import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.GridDensity
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open Real InfoTheory MeasureTheory Filter Topology
variable {b m k R L : ℕ} {δ s T B H h ρ : ℝ}
noncomputable section

def gridCap (T B δ s : ℝ) := (domain (2*T) (2*B)).indicator (fun _ => 4*(√(δ*s))⁻¹)

theorem gridCap_integrable (T B δ s : ℝ) : Integrable (gridCap T B δ s) :=
  envelope_integrable _ _ _

theorem grid_bound (hd : 0 < δ) (hs : 0 < s) (u : Bins b m)
    (ht : (b:ℝ)*δ = T) (hB : ((m:ℝ)+1)*s = B)
    (hH : 0 < H) (hh : 0 < h) (hr : (R:ℝ)/H ≤ 2*δ) (hl : (L:ℝ)/h ≤ 2*s)
    (ha : ρ^4*H*h ≤ 2) (hc : √(δ*s)/(R/H*(L/h)) ≤ 2*(√(δ*s))⁻¹)
    (z : ℝ × ℝ) :
    |scaledGrid k H h ρ δ s u z - idealGrid H h δ s R L u z| ≤ gridCap T B δ s z := by
  have hp : 0 < √(δ*s) := by positivity
  by_cases hz : z ∈ domain (2*T) (2*B)
  · rw [gridCap,Set.indicator_of_mem hz]
    have hu : |scaledGrid k H h ρ δ s u z| ≤ 2*(√(δ*s))⁻¹ := by
      rw [scaledGrid,grid_value hH hh]
      split
      next =>
        rw [abs_of_nonneg (by positivity),mul_assoc,box_squared hd hs]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (by positivity))
        have hbox (t) : boxTest δ s u t ≤ (√(δ*s))⁻¹ := by
          by_cases hx : t ∈ boxSet δ s u
          · rw [boxTest,Set.indicator_of_mem hx]
          rw [boxTest,Set.indicator_of_notMem hx]
          positivity
        exact mul_le_mul_of_nonneg_left (hbox _) (by positivity)
      rw [mul_zero,abs_zero]
      positivity
    have hv : |idealGrid H h δ s R L u z| ≤ 2*(√(δ*s))⁻¹ := by
      by_cases h₀ : z ∈ boxSet (R/H) (L/h) u
      · rw [idealGrid,Set.indicator_of_mem h₀,abs_of_nonneg (by positivity)]
        exact hc
      rw [idealGrid,Set.indicator_of_notMem h₀,abs_zero]
      positivity
    linarith [abs_sub (scaledGrid k H h ρ δ s u z) (idealGrid H h δ s R L u z)]
  have ht' : z ∉ domain T B := fun h₀ => hz
    ⟨⟨h₀.1.1,by linarith [h₀.1.1,h₀.1.2]⟩,⟨h₀.2.1,by linarith [h₀.2.1,h₀.2.2]⟩⟩
  have hi : z ∉ boxSet (R/H) (L/h) u := by
    intro h₀
    apply hz
    have hw {N : ℕ} (i : Fin N) {y v d : ℝ} (hy : y ∈ bandCell v i.val)
        (hv : 0 ≤ v) (hu : v ≤ 2*d) : y ∈ Set.Ico 0 (2*(N*d)) := by
      refine ⟨(mul_nonneg (Nat.cast_nonneg _) hv).trans hy.1, hy.2.trans_le ?_⟩
      rw [show 2*((N:ℝ)*d) = N*(2*d) by ring]
      exact mul_le_mul (by exact_mod_cast i.isLt) hu hv (by positivity)
    rw [← ht,← hB]
    exact ⟨hw u.1 h₀.1 (by positivity) hr,by
      simpa using hw u.2 h₀.2 (by positivity) hl⟩
  rw [scaledGrid,grid_off hH hh _ (box_regular hd hs ht hB u) _ ht',
    idealGrid, Set.indicator_of_notMem hi,gridCap,Set.indicator_of_notMem hz]
  simp

end

run_cmd do
  for result in #[``gridCap_integrable, ``grid_bound] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
