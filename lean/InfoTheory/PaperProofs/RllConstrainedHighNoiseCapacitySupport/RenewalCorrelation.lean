import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalRaw
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalOverlap
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalData

/-! Exact two-point expectation before repairing cell cuts. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section
variable {n L : ℕ}

lemma same_cell_index (hL : 0 < L) (n u i k : ℕ) :
    i+k < cellEnd n L u i ↔ i+k < (n+1)*L+u ∧
      cellNumber n L (i+k) = cellNumber n L i := by
  obtain ⟨j,o,rfl,ho⟩ := data_position n i hL
  have he := cellEnd_upper n L u (j.val*L+o)
  unfold cellEnd at *
  simp only [cellNumber_local hL j ho] at *
  by_cases hj : j.val = n
  · rw [ite_eq_left hj,Nat.add_assoc,cellNumber_local hL j (.inr hj),
      hj,Nat.succ_mul,add_assoc (n*L)]
    simp
  rw [ite_eq_right hj] at he ⊢
  constructor
  · intro hi
    refine ⟨hi.trans_le he,?_⟩
    rw [Nat.add_assoc,cellNumber_local hL j (.inl (by omega))]
  rintro ⟨_,hh⟩
  by_contra! hi
  have h : j.val+1 ≤ (j.val*L+o+k)/L :=
    (Nat.le_div_iff_mul_le hL).mpr (by rw [Nat.succ_mul]; exact hi)
  have hm := congrArg Fin.val hh
  simp only [cellNumber] at hm
  omega

lemma rawData_pair (hL : 0 < L) (n i k : ℕ) :
    av (iidDist fairSeed (n+1)) (fun x => rawData L x i * rawData L x (i+k)) =
      if cellNumber n L (i+k) = cellNumber n L i then (-1:ℝ)^k else 0 := by
  by_cases h : cellNumber n L (i+k) = cellNumber n L i
  · have hl : (cellNumber n L i).val*L ≤ i :=
      (Nat.le_div_iff_mul_le hL).mp (min_le_left _ _)
    have he (x : Words (n+1)) : rawData L x i * rawData L x (i+k) = (-1:ℝ)^k := by
      simp only [rawData,h,show i+k-(cellNumber n L i).val*L =
        i-(cellNumber n L i).val*L+k by omega,pow_add]
      cases x (cellNumber n L i) <;> simp [spin] <;> ring_nf <;> simp
    simp only [he,av_const,h,↓reduceIte]
  rw [ite_eq_right h]
  let f := fun a b => ((-1:ℝ)^(i-(cellNumber n L i).val*L)*spin a) *
    ((-1:ℝ)^(i+k-(cellNumber n L (i+k)).val*L)*spin b)
  exact (fair_two _ _ (Ne.symm h) f).trans (by simp only [f,spin]; norm_num)

lemma rawBlock_pair (hL : 0 < L) (n p k : ℕ) (u : Fin (L+1)) :
    av (iidDist fairSeed (n+1)) (fun x => rawBlock (u,x) p * rawBlock (u,x) (p+k)) =
      if 6 ≤ p ∧ p-6+k < cellEnd n L u.val (p-6) then (-1:ℝ)^k else 0 := by
  simp only [same_cell_index hL]
  by_cases hp : 6 ≤ p
  · by_cases he : p+k < (n+1)*L+u.val+6
    · have h1 : 6 ≤ p ∧ p < (n+1)*L+u.val+6 := by omega
      have h2 : 6 ≤ p+k ∧ p+k < (n+1)*L+u.val+6 := by omega
      simp only [rawBlock,h1,h2,↓reduceIte,show p+k-6 = p-6+k by omega,
        rawData_pair hL,show p-6+k < (n+1)*L+u.val by omega,true_and]
    have h2 : ¬ (6 ≤ p+k ∧ p+k < (n+1)*L+u.val+6) := by omega
    simp only [rawBlock,h2,↓reduceIte,mul_zero,av_const,
      show ¬ p-6+k < (n+1)*L+u.val by omega,false_and,and_false]
  simp [rawBlock,hp,av_const]

theorem raw_corr (hL : 0 < L) (n k : ℕ) :
    av (renewalBlocks n L).stationary (fun z => rawSign z *
      (renewalBlocks n L).chain.act k rawSign z) = (-1:ℝ)^k * overlap n L k := by
  unfold overlap
  rw [Blocks.average,Blocks.average,← mul_div_assoc,renewal_average,renewal_average,
    ← av_scale]
  congr 2
  funext u
  change av (iidDist fairSeed (n+1)) (fun x => ∑ i : Fin ((n+1)*L+u.val+7+1),
    rawBlock (u,x) i.val * (renewalBlocks n L).chain.act k rawSign ⟨(u,x),i⟩) = _
  have he (x : Words (n+1)) (i : Fin ((n+1)*L+u.val+7+1)) :
      (renewalBlocks n L).chain.act k rawSign ⟨(u,x),i⟩ = rawBlock (u,x) (i.val+k) :=
    raw_future k (u,x) i
  simp only [he]
  rw [av_sum _ (fun (i : Fin ((n+1)*L+u.val+7+1)) (x : Words (n+1)) =>
    rawBlock (u,x) i.val * rawBlock (u,x) (i.val+k))]
  change _ = (-1:ℝ)^k * av (iidDist fairSeed (n+1)) (fun _ =>
    ∑ i : Fin ((n+1)*L+u.val+7+1), if 6 ≤ i.val ∧ i.val-6+k < cellEnd n L u.val (i.val-6) then (1:ℝ) else 0)
  simp only [rawBlock_pair hL,sameCell,av_const,mul_sum,mul_ite,mul_one,mul_zero]

end
run_cmd do
  for result in #[``same_cell_index, ``rawData_pair, ``rawBlock_pair, ``raw_corr] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
