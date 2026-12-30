import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Independent
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Parametric

namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance
open Set Parametric

/-- Convexity survives inversion of the strictly decreasing EGC curve
and continuation by zero on the redundant-information half-line. -/
theorem inverse_convex (Φ ψ : ℝ → ℝ) (hmono : AntitoneOn Φ (Ici 0))
    (hnn : ∀ x, 0 ≤ x → 0 ≤ Φ x)
    (hc : ConvexOn ℝ (Icc 0 threshold) ψ)
    (ha : StrictAntiOn ψ (Icc 0 threshold)) (hz : ψ 0 = 1)
    (hi : ∀ r ∈ Icc (0:ℝ) 1, Φ r / 2 ∈ Icc 0 threshold ∧ ψ (Φ r / 2) = r) :
    ConvexOn ℝ (Ici 0) Φ := by
  have h₁ := hi 1 (right_mem_Icc.mpr zero_le_one)
  have h₀ : 0 ∈ Icc 0 threshold := ⟨le_rfl,h₁.1.1.trans h₁.1.2⟩
  have hΦ : Φ 1 = 0 := by
    have hh := ha.injOn h₁.1 h₀ (h₁.2.trans hz.symm)
    linarith
  have htr (x : ℝ) (hx : 0 ≤ x) (ht : 1 ≤ x) : Φ x = 0 :=
    le_antisymm ((hmono (show 1 ∈ Ici (0:ℝ) from by simp) hx ht).trans_eq hΦ) (hnn x hx)
  have hpiece (x : ℝ) (hx : 0 ≤ x) : Φ x/2 ∈ Icc 0 threshold ∧ ψ (Φ x/2) ≤ x := by
    rcases le_total x 1 with h|h
    · exact ⟨(hi x ⟨hx,h⟩).1,(hi x ⟨hx,h⟩).2.le⟩
    rw [htr x hx h, zero_div, hz]
    exact ⟨h₀,h⟩
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha' hb' hab
  have hx' := hpiece x hx
  have hy' := hpiece y hy
  have hm := hc.1 hx'.1 hy'.1 ha' hb' hab
  have hh := hc.2 hx'.1 hy'.1 ha' hb' hab
  simp only [smul_eq_mul] at hm hh ⊢
  have hxy : 0 ≤ a*x+b*y := add_nonneg (mul_nonneg ha' hx) (mul_nonneg hb' hy)
  rcases le_total (a*x+b*y) 1 with h|h
  · have hg := hi _ ⟨hxy,h⟩
    have hle := hh.trans (add_le_add (mul_le_mul_of_nonneg_left hx'.2 ha')
      (mul_le_mul_of_nonneg_left hy'.2 hb'))
    rw [← hg.2] at hle
    have := le_of_not_gt (fun ht => (ha hm hg.1 ht).not_ge hle)
    linarith
  · rw [htr _ hxy h]
    linarith [hm.1]

/-- Averages over independent pairs use their total information budget. -/
theorem average_jensen {n : ℕ} (hn : 0 < n) {A B : Type} [Fintype A] [Fintype B]
    (P : Fin n → ProbDist (A × B)) (D : Fin n → ℝ) (Φ : ℝ → ℝ)
    (hc : ConvexOn ℝ (Ici 0) Φ) (ha : AntitoneOn Φ (Ici 0))
    (hd : ∀ i, Φ (mutualInfo (P i)) ≤ D i) {r : ℝ}
    (hr : mutualInfo ((Bridge.piProdDist P).map unzip) ≤ (n:ℝ)*r) :
    Φ r ≤ (∑ i, D i) / n := by
  rw [independent_info] at hr
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  let w := fun _ : Fin n => (1:ℝ)/n
  have hw (i : Fin n) : 0 ≤ w i := by unfold w; positivity
  have h1 : ∑ i, w i = 1 := by simp [w,hp.ne']
  have hI (i : Fin n) := Bridge.mutualInfo_nonneg (P i)
  have hJ := hc.map_sum_le (t := Finset.univ) (w := w) (p := fun i => mutualInfo (P i))
    (fun i _ => hw i) h1 (fun i _ => hI i)
  simp only [smul_eq_mul] at hJ
  have he : ∑ i, w i * mutualInfo (P i) ≤ r := by
    unfold w
    rw [← Finset.mul_sum, one_div, ← div_eq_inv_mul, div_le_iff₀ hp, mul_comm r]
    exact hr
  have hz : 0 ≤ ∑ i, w i * mutualInfo (P i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hI i)
  refine (ha (show _ ∈ Ici (0:ℝ) from hz) (hz.trans he) he).trans (hJ.trans ?_)
  rw [div_eq_inv_mul, ← one_div, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hd i) (hw i)

run_cmd do
  for result in [``inverse_convex,``average_jensen] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance
