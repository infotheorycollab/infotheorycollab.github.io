import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Characteristic

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Equiv Real Finset
variable {n : ℕ} {ι : Type} [Fintype ι]

noncomputable def mark (s : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ s then 1 else 0
noncomputable def ctr (s : Finset (Fin n)) (i : Fin n) := mark s i - s.card/(n:ℝ)

theorem mark_sum (s : Finset (Fin n)) : ∑ i, mark s i = s.card := by
  simp [mark, ← Finset.sum_filter]

theorem ctr_sum (hn : 0 < n) (s : Finset (Fin n)) : ∑ i, ctr s i = 0 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  simp only [ctr,sum_sub_distrib,mark_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  <;> ring

theorem ctr_cov (hn : 0 < n) (s t : Finset (Fin n)) :
    ∑ i, ctr s i * ctr t i = ((s ∩ t).card:ℝ) - (s.card:ℝ)*t.card/n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have h (i : Fin n) : mark s i * mark t i = mark (s ∩ t) i := by
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [mark,hs,ht]
  simp only [ctr, sub_mul,mul_sub,h,sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,
    mark_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  <;> ring

noncomputable def contrast (s : ι → Finset (Fin n)) (t : ι → ℝ) (w : ℝ) :=
  fun i => ∑ j, (t j/w)*ctr (s j) i

theorem contrast_sum (hn : 0 < n) (s : ι → Finset (Fin n)) (t : ι → ℝ) (w : ℝ) :
    ∑ i, contrast s t w i = 0 := by
  unfold contrast
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum,ctr_sum hn]

theorem contrast_bound (hn : 0 < n) (s : ι → Finset (Fin n)) (t : ι → ℝ)
    {w : ℝ} (hw : 0 < w) (i : Fin n) : |contrast s t w i| ≤ (∑ j, |t j|)/w := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  unfold contrast
  rw [div_eq_mul_inv,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  have he : |ctr (s j) i| ≤ 1 := by
    have hs : (s j).card ≤ n := by simpa using (s j).card_le_univ
    have h1 : ((s j).card:ℝ)/n ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hs)
    have h0 : (0:ℝ) ≤ (s j).card/(n:ℝ) := by positivity
    unfold ctr mark
    split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [abs_mul,abs_div,abs_of_pos hw,← div_eq_mul_inv]
  exact mul_le_of_le_one_right (by positivity) he

theorem contrast_energy (hn : 0 < n) (s : ι → Finset (Fin n)) (t : ι → ℝ) (w : ℝ) :
    energy (contrast s t w) = ∑ j, ∑ l,
      ((t j/w)*(t l/w))*(((s j ∩ s l).card:ℝ) - (s j).card*(s l).card/(n:ℝ)) := by
  unfold energy contrast
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [← ctr_cov hn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

noncomputable def deviation (x : Fin n → ℝ) (k w : ℝ) (s : Finset (Fin n)) :=
  ((∑ i ∈ s, x i)-k*s.card/n)/w

theorem contrast_score (s : ι → Finset (Fin n)) (t : ι → ℝ) (w : ℝ)
    (x : Fin n → ℝ) {k : ℝ} (hk : ∑ i, x i = k) :
    score (contrast s t w) x = ∑ j, t j * deviation x k w (s j) := by
  unfold score contrast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_assoc,← Finset.mul_sum, ctr, sub_mul, sum_sub_distrib,hk]
  have hs : ∑ i, mark (s j) i * x i = ∑ i ∈ s j, x i := by
    simp [mark,ite_mul,← Finset.sum_filter]
  rw [hs]
  unfold deviation
  ring

run_cmd do
  for result in #[``mark_sum, ``ctr_sum, ``ctr_cov, ``contrast_sum, ``contrast_bound,
      ``contrast_energy, ``contrast_score] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
