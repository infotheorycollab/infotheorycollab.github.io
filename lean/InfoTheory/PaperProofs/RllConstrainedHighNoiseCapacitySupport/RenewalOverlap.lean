import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalRead
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalArea

/-! The same-cell event is determined at the left endpoint by the
descriptor and current position. A single sum over the block suffices. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section

variable {n L : ℕ}

def cellEnd (n L u i : ℕ) :=
  let j := (cellNumber n L i).val
  j*L + (if j = n then L+u else L)

def sameCell (x : Descriptor n L) (k p : ℕ) : Prop :=
  6 ≤ p ∧ p-6+k < cellEnd n L x.1.val (p-6)

instance (x : Descriptor n L) (k p : ℕ) : Decidable (sameCell x k p) := by
  unfold sameCell
  infer_instance

def overlap (n L k : ℕ) :=
  av (renewalBlocks n L).stationary
    (fun z => if sameCell z.1 k z.2.val then 1 else 0)

lemma cellEnd_upper (n L u i : ℕ) : cellEnd n L u i ≤ (n+1)*L+u := by
  unfold cellEnd
  have he := Nat.mul_le_mul_right L (show (cellNumber n L i).val ≤ n by omega)
  rw [Nat.succ_mul]
  dsimp only
  split <;> omega

lemma portion_count (hL : 0 < L) (u k : ℕ) (j : Fin (n+1)) :
    let d := if j.val = n then L+u else L
    (∑ i ∈ range d, if j.val*L+i+k < cellEnd n L u (j.val*L+i) then (1:ℝ) else 0)
      = ↑(d-k) := by
  intro d
  have he (i : ℕ) (hi : i ∈ range d) :
      j.val*L+i+k < cellEnd n L u (j.val*L+i) ↔ i < d-k := by
    have h := mem_range.mp hi
    have ho : i < L ∨ j.val = n := by unfold d at h; split at h <;> omega
    unfold cellEnd
    rw [cellNumber_local hL j ho]
    change j.val*L+i+k < j.val*L+d ↔ _
    omega
  rw [sum_congr rfl (fun i hi => if_congr (he i hi) rfl rfl),← sum_filter]
  have hs : (range d).filter (fun i => i < d-k) = range (d-k) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  simp [hs]

lemma data_portion_count (hL : 0 < L) (n u k : ℕ) :
    (∑ i ∈ range ((n+1)*L+u), if i+k < cellEnd n L u i then (1:ℝ) else 0) =
      n*↑(L-k) + ↑(L+u-k) := by
  have he (m : ℕ) (hm : m ≤ n) :
      (∑ i ∈ range (m*L), if i+k < cellEnd n L u i then (1:ℝ) else 0) = m*↑(L-k) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hp := portion_count hL u k (⟨m,by omega⟩ : Fin (n+1))
      simp only [ite_eq_right (show m ≠ n by omega)] at hp
      rw [Nat.succ_mul,sum_range_add, ih (by omega),hp,Nat.cast_succ]
      ring
  have hp := portion_count hL u k (Fin.last n)
  simp only [Fin.val_last,↓reduceIte] at hp
  rw [Nat.succ_mul,add_assoc,sum_range_add,he n le_rfl,hp]

lemma marker_portion_count (hL : 0 < L) (x : Descriptor n L) (k : ℕ) :
    (∑ p : Fin ((renewalBlocks n L).last x+1), if sameCell x k p.val then (1:ℝ) else 0) =
      n*↑(L-k) + ↑(L+x.1.val-k) := by
  let D := (n+1)*L+x.1.val
  let f := fun p => if sameCell x k p then (1:ℝ) else 0
  change ∑ i : Fin (D+7+1), f i.val = _
  rw [Fin.sum_univ_eq_sum_range f,show D+7+1 = 6+D+2 by omega,sum_range_add,sum_range_add]
  have h1 : ∑ p ∈ range 6, f p = 0 := sum_eq_zero (fun i hi =>
    ite_eq_right (fun h => (not_le_of_gt (mem_range.mp hi)) h.1))
  have h2 : ∑ p ∈ range 2, f (6+D+p) = 0 := by
    apply sum_eq_zero
    intro i _
    apply ite_eq_right
    intro h
    have h' : 6+D+i-6+k < D := h.2.trans_le (cellEnd_upper _ _ _ _)
    omega
  rw [h1,h2,zero_add,add_zero,← data_portion_count hL n x.1.val k]
  exact sum_congr rfl (fun i _ => by simp [f,sameCell])

def lastOverlap (L k : ℕ) := av (ProbDist.uniform (α := Fin (L+1)))
  (fun u => (↑(L+u.val-k) : ℝ))

theorem overlap_formula (hL : 0 < L) (n k : ℕ) :
    overlap n L k = (n*↑(L-k)+lastOverlap L k) / (renewalBlocks n L).mean := by
  unfold overlap
  rw [Blocks.average,renewal_average]
  congr 1
  simp only [marker_portion_count hL,av_const]
  unfold lastOverlap av
  simp only [mul_add,sum_add_distrib,← sum_mul,ProbDist.sum_one,one_mul]

theorem overlap_zero (hL : 0 < L) (n : ℕ) {k : ℕ} (hk : 2*L ≤ k) :
    overlap n L k = 0 := by
  have ht : lastOverlap L k = 0 := by
    have he (u : Fin (L+1)) : L+u.val-k = 0 := by omega
    simp [lastOverlap,he,av_const]
  rw [overlap_formula hL,ht,show L-k = 0 by omega]
  simp

end
run_cmd do
  for result in #[``cellEnd_upper, ``portion_count, ``data_portion_count, ``marker_portion_count,
      ``overlap_formula, ``overlap_zero] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
