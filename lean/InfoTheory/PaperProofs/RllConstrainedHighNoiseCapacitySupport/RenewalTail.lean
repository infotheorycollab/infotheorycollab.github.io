import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.WindowScale

/-! Uniform accumulated error beyond two cell scales. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Filter Finset
open scoped Topology
noncomputable section

def errorConstant (n : ℕ) := 9+16*(1+2*((n:ℝ)+1+7))

lemma renewal_error_estimate (n : ℕ) {L : ℕ} (hL : 0 < L)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : L*ρ ≤ 1) :
    0 ≤ renewalError n L ρ ∧ L*renewalError n L ρ ≤ errorConstant n := by
  have hd : 0 ≤ renewalDelta n L := by
    rw [renewalDelta]
    exact div_nonneg (by positivity) (Blocks.mean_pos _).le
  have hh := (le_div_iff₀ (show (0:ℝ)<L by positivity)).mp (renewal_delta_le n hL).2.2
  have he : (L:ℝ)*(9/L) = 9 := by field_simp
  unfold renewalError errorConstant
  exact ⟨by positivity,by linarith only [hh,hu,he]⟩

lemma tail_estimate {F : ℝ → ℝ} {J : ℝ} (hF : ShortProfile F J)
    (hf : ∀ x, 0 ≤ x → x ≤ 1 → F x ≤ x) (n : ℕ)
    {L m : ℕ} (hL : 0 < L) (hm : 2*L ≤ m) {ρ : ℝ} (hρ : 0 ≤ ρ) (hu : L*ρ ≤ 1) :
    let f := fun j => F (renewalEnvelope n L ρ (j+1))
    0 ≤ ((∑ j ∈ range m, f j)-(∑ j ∈ range (2*L), f j))/(L:ℝ) ∧
    ((∑ j ∈ range m, f j)-(∑ j ∈ range (2*L), f j))/(L:ℝ) ≤
      (m:ℝ)^2/(L:ℝ)^3 * errorConstant n := by
  intro f
  have he : (∑ j ∈ range m, f j)-(∑ j ∈ range (2*L), f j) =
      ∑ j ∈ range (m-2*L), f (2*L+j) := by
    rw [← add_sub_cancel_left (∑ j ∈ range (2*L), f j)
      (∑ j ∈ range (m-2*L), f (2*L+j)),← sum_range_add,Nat.add_sub_of_le hm]
  rw [he]
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => hF.nonneg _) (by positivity)
  obtain ⟨ha,hb⟩ := renewal_error_estimate n hL hρ hu
  have ht (j : ℕ) : f (2*L+j) ≤ renewalError n L ρ := by
    obtain ⟨h0,h1⟩ := renewalEnvelope_mem n L hρ (2*L+j+1)
    apply (hf _ h0 h1).trans
    rw [renewalEnvelope,profileAt_zero n hL (by omega),zero_add]
    exact min_le_right _ _
  have hs : (∑ j ∈ range (m-2*L), f (2*L+j)) ≤ m*renewalError n L ρ := by
    apply (sum_le_sum fun j _ => ht j).trans
    rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m (2*L)) ha
  apply (div_le_div_of_nonneg_right hs (by positivity : (0:ℝ) ≤ L)).trans
  have hml : (L:ℝ) ≤ m := by exact_mod_cast (show L ≤ m by omega)
  have hc : 0 ≤ errorConstant n := by unfold errorConstant; positivity
  have hd := mul_le_mul_of_nonneg_left
    (mul_le_mul hb hml (by positivity) hc) (by positivity : (0:ℝ) ≤ m)
  field_simp
  linarith only [hd]

end
run_cmd do
  for result in #[``renewal_error_estimate, ``tail_estimate] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
