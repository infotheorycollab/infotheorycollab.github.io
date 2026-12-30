import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellPairPhase

/-! Pair moments of the physical repaired input, including the exact
exceptional value for starts of consecutive cells. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section

def pairSpin {T : ℕ} (i k : ℕ) (x : Words T) := spin (bitAt i x) * spin (bitAt (i+k) x)

lemma cell_pair_offset (n k : ℕ) (hk : 0 < k) (θ : Fin (n+1)) :
    av (iidDist fairSeed (k+1+1)) (pairSpin 0 k ∘ cellRead θ (k+1)) =
      pairAtOffset n k θ.val := by
  let j := paddedIndex θ (0 : Fin (k+1))
  let l := paddedIndex θ (Fin.last k)
  have hj : j.val = 0 := by simp [j,paddedIndex,Nat.div_eq_of_lt θ.isLt]
  have hl : l.val = (θ.val+k)/(n+1) := rfl
  have hb : l.val = 0 → (θ.val+k)%(n+1) ≠ 0 := by
    intro h h'
    have e := Nat.mod_add_div (θ.val+k) (n+1)
    rw [← hl,h,h'] at e
    omega
  have he := cellZ_pair n θ.val ((θ.val+k)%(n+1)) j l hj hb
  rw [hl] at he
  unfold pairAtOffset
  refine Eq.trans (congrArg (av (iidDist fairSeed (k+1+1))) ?_) he
  funext x
  simp [Function.comp,pairSpin,bitAt,cellRead,cellZ,j,l,paddedIndex,Nat.mod_eq_of_lt θ.isLt,
    Nat.div_eq_of_lt θ.isLt]

lemma cell_pair_average (n T i k : ℕ) (hk : 0 < k) (hi : i+k < T) :
    av (cellLaw n T) (pairSpin i k) =
      ((n:ℝ)+1)⁻¹ * ∑ a : Fin (n+1), pairAtOffset n k a.val := by
  have he : @pairSpin T i k = pairSpin 0 k ∘ sectionWord i (k+1) := by
    funext x
    simp [pairSpin, Function.comp, bitAt, sectionWord]
  rw [he]
  change (∑ x, (cellLaw n T).pmf x * pairSpin 0 k (sectionWord i (k+1) x)) = _
  rw [sum_pmf_mul_comp, cell_window n T i (k+1) (by omega)]
  change av (cellLaw n (k+1)) (pairSpin 0 k) = _
  rw [av_cellLaw,mul_sum]
  refine sum_congr rfl fun θ _ => ?_
  rw [Fintype.card_fin,Nat.cast_succ,cell_pair_offset n k hk]

theorem cell_pair_short (n T i k : ℕ) (hk : 0 < k) (hi : i+k < T) (hl : k < n+1) :
    av (cellLaw n T) (pairSpin i k) = (-1:ℝ)^k * (1 - (k:ℝ)/(n+1)) := by
  rw [cell_pair_average n T i k hk hi,short_phase_sum n k hk hl]
  field_simp

theorem cell_pair_long (n T i k : ℕ) (hi : i+k < T) (hl : n+1 ≤ k) :
    av (cellLaw n T) (pairSpin i k) =
      ((n:ℝ)+1)⁻¹ * (if n+1 ∣ k then
        if k = n+1 then (1-(-1:ℝ)^n)/4 else 1/4
      else 0) := by
  rw [cell_pair_average n T i k (by omega) hi,long_phase_sum n k hl]

theorem cell_pair_bound (n T i k : ℕ) (hi : i+k < T) (hl : n+1 ≤ k) :
    |av (cellLaw n T) (pairSpin i k)| ≤ 1/(2*((n:ℝ)+1)) := by
  rw [cell_pair_long n T i k hi hl, abs_mul,abs_of_pos (by positivity : 0 < ((n:ℝ)+1)⁻¹)]
  conv => rhs; rw [one_div,mul_inv_rev]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp : |(-1:ℝ)^n| = 1 := by rw [abs_pow]; norm_num
  have h := abs_le.mp hp.le
  split
  · split
    · rw [abs_le]
      constructor <;> linarith
    norm_num
  norm_num

end
run_cmd do
  for result in #[``cell_pair_offset, ``cell_pair_average, ``cell_pair_short, ``cell_pair_long,
      ``cell_pair_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
