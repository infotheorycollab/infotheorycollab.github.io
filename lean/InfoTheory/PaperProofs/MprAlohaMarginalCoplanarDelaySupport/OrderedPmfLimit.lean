import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.TightPmfLimit
import Lean.Util.CollectAxioms

/-! Proper limits of tight probability laws with decreasing lower-box probabilities. -/

open Set Filter MeasureTheory Finset
open scoped BigOperators ENNReal Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

/-- A natural-valued observation of a proper limiting PMF is eventually tight. -/
theorem mpr_pmf_nat_tail_of_pointwise {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (P : ℕ → PMF X) (π : PMF X)
    (hlim : ∀ q, Tendsto (fun n => (P n q).toReal) atTop (𝓝 (π q).toReal))
    (f : X → ℕ) (δ : ℝ) (hδ : 0 < δ) : ∃ b : ℕ, ∀ᶠ n in atTop, (P n).toMeasure.real {q | b < f q} ≤ δ := by
  classical
  obtain ⟨s, hs⟩ := pmf_eventually_tight_of_pointwise P π hlim δ hδ
  let b := s.sup f
  let E : Set X := {q | f q ≤ b}
  have hSub : (s : Set X) ⊆ E := fun q hq => Finset.le_sup (f := f) hq
  have hComp : Eᶜ = {q | b < f q} := by
    ext q
    simp [E, not_le]
  refine ⟨b, ?_⟩
  filter_upwards [hs] with n hn
  have hMass : (P n).toMeasure.real (s : Set X) = ∑ q ∈ s, (P n q).toReal := by
    rw [measureReal_def, PMF.toMeasure_apply_finset, ENNReal.toReal_sum (fun q _ => (P n).apply_ne_top q)]
  have hGood : 1 - δ ≤ (P n).toMeasure.real E := by
    calc
      _ ≤ ∑ q ∈ s, (P n q).toReal := hn
      _ = (P n).toMeasure.real (s : Set X) := hMass.symm
      _ ≤ _ := measureReal_mono hSub
  have hr := measureReal_add_measureReal_compl (μ := (P n).toMeasure) (MeasurableSet.of_discrete : MeasurableSet E)
  rw [hComp, probReal_univ] at hr
  linarith

/-- A finite collection of eventual coordinate tail bounds gives finite
tightness of the full queue laws. -/
theorem mpr_pmf_finite_tightness_of_coordinate_tails {N : ℕ} (P : ℕ → PMF (Fin N → ℕ))
    (h : ∀ (i : Fin N) (δ : ℝ), 0 < δ → ∃ b : ℕ, ∀ᶠ n in atTop,
      (P n).toMeasure.real {q | b < q i} ≤ δ) :
    ∀ ε : ℝ, 0 < ε → ∃ B : Finset (Fin N → ℕ), ∀ᶠ n in atTop,
      1 - ε ≤ ∑ q ∈ B, (P n q).toReal := by
  classical
  intro ε hε
  let δ := ε / ((N : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  choose b hb using fun i => h i δ hδ
  let B := Fintype.piFinset (fun i => Finset.range (b i + 1))
  have hBox : (B : Set (Fin N → ℕ)) = Iic b := by
    ext q
    simp only [B, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range,
      Set.mem_Iic, Pi.le_def, Nat.lt_succ_iff]
  have hTail : (Iic b)ᶜ = ⋃ i : Fin N, {q | b i < q i} := by
    ext q
    simp [Pi.le_def, not_forall, not_le]
  have hδN : (N : ℝ) * δ ≤ ε := by
    calc
      _ ≤ ((N : ℝ) + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε := by dsimp only [δ]; field_simp [(show (N : ℝ) + 1 ≠ 0 by positivity)]
  refine ⟨B, ?_⟩
  filter_upwards [Filter.eventually_all.mpr hb] with n hn
  have hMass : (P n).toMeasure.real (Iic b) = ∑ q ∈ B, (P n q).toReal := by
    rw [← hBox, measureReal_def, PMF.toMeasure_apply_finset,
      ENNReal.toReal_sum (fun q _ => (P n).apply_ne_top q)]
  have hComp := measureReal_add_measureReal_compl (μ := (P n).toMeasure)
    (MeasurableSet.of_discrete : MeasurableSet (Iic b))
  rw [hTail, probReal_univ] at hComp
  have hSmall : (P n).toMeasure.real (⋃ i : Fin N, {q | b i < q i}) ≤ ε := by
    calc
      _ ≤ ∑ i : Fin N, (P n).toMeasure.real {q | b i < q i} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin N, δ := Finset.sum_le_sum (fun i _ => hn i)
      _ ≤ ε := by simpa [nsmul_eq_mul] using hδN
  rw [← hMass]
  linarith

/-- On a finite queue vector, convergence of all lower-box probabilities
fixes every atom by induction on the sum of the queue coordinates. -/
theorem mpr_pmf_limit_of_antitone_boxes {N : ℕ} (P : ℕ → PMF (Fin N → ℕ))
    (hCDF : ∀ b : Fin N → ℕ, Antitone (fun n => (P n).toMeasure.real (Iic b)))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ s : Finset (Fin N → ℕ), ∀ᶠ n in atTop,
      1 - ε ≤ ∑ x ∈ s, (P n x).toReal) :
    ∃ π : PMF (Fin N → ℕ), ∀ q, Tendsto (fun n => (P n q).toReal) atTop (𝓝 (π q).toReal) := by
  classical
  let mass := fun q : Fin N → ℕ => ∑ i, q i
  let box := fun q : Fin N → ℕ => Fintype.piFinset (fun i => Finset.range (q i + 1))
  have hbox (q : Fin N → ℕ) : ((box q : Finset (Fin N → ℕ)) : Set (Fin N → ℕ)) = Iic q := by
    ext y
    simp only [box, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range,
      Set.mem_Iic, Pi.le_def, Nat.lt_succ_iff]
  have hsum (q : Fin N → ℕ) (n : ℕ) :
      (P n).toMeasure.real (Iic q) = ∑ y ∈ box q, (P n y).toReal := by
    rw [← hbox, measureReal_def, PMF.toMeasure_apply_finset,
      ENNReal.toReal_sum (fun x _ => (P n).apply_ne_top x)]
  have hpt (k : ℕ) : ∀ q : Fin N → ℕ, mass q = k →
      ∃ g : ℝ, Tendsto (fun n => (P n q).toReal) atTop (𝓝 g) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro q hq
      let s := (box q).erase q
      have hqbox : q ∈ box q := by
        change q ∈ ((box q : Finset (Fin N → ℕ)) : Set (Fin N → ℕ))
        rw [hbox]
        exact Set.mem_Iic.mpr (show q ≤ q from le_rfl)
      have hs (y : Fin N → ℕ) (hy : y ∈ s) : mass y < k := by
        obtain ⟨hne, hybox⟩ := Finset.mem_erase.mp hy
        have hle : y ≤ q := by
          change y ∈ ((box q : Finset (Fin N → ℕ)) : Set (Fin N → ℕ)) at hybox
          simpa only [hbox, Set.mem_Iic] using hybox
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
        rw [← hq]
        exact Finset.sum_lt_sum (fun j _ => hle j)
          ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) hi⟩
      choose L hL using fun y hy => ih (mass y) (hs y hy) y rfl
      let v (y : Fin N → ℕ) := if hy : y ∈ s then L y hy else 0
      have hrest : Tendsto (fun n => ∑ y ∈ s, (P n y).toReal) atTop (𝓝 (∑ y ∈ s, v y)) := by
        apply tendsto_finsetSum _ fun y hy => ?_
        simpa only [v, dif_pos hy] using hL y hy
      let F := fun n => (P n).toMeasure.real (Iic q)
      have hF : Tendsto F atTop (𝓝 (⨅ n, F n)) :=
        tendsto_atTop_ciInf (hCDF q) ⟨0, by rintro _ ⟨n,rfl⟩; exact measureReal_nonneg⟩
      have he (n : ℕ) : (P n q).toReal = F n - ∑ y ∈ s, (P n y).toReal := by
        dsimp only [F]
        rw [hsum, ← Finset.sum_erase_add _ _ hqbox]
        simp [s]
      exact ⟨_, by simpa only [he] using hF.sub hrest⟩
  choose g hg using fun q => hpt (mass q) q rfl
  obtain ⟨π, hπ⟩ := pmf_limit_of_finite_tightness P g hg ht
  exact ⟨π, fun q => by rw [hπ q]; exact hg q⟩

open Lean Elab Command in
run_cmd do
  for n in [``mpr_pmf_nat_tail_of_pointwise, ``mpr_pmf_finite_tightness_of_coordinate_tails,
      ``mpr_pmf_limit_of_antitone_boxes] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
