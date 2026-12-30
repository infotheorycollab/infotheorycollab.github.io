import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.RenewalRead
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.HiddenEvolution

/-! Raw centered signs have zero expectation at a fresh regenerative
time followed by any deterministic offset. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section
variable {n L : ℕ}

def rawData (L : ℕ) (x : Words (n+1)) (i : ℕ) : ℝ :=
  let j := cellNumber n L i
  (-1:ℝ)^(i-j.val*L)*spin (x j)

def rawBlock (x : Descriptor n L) (p : ℕ) :=
  if 6 ≤ p ∧ p < (n+1)*L+x.1.val+6 then rawData L x.2 (p-6) else (0:ℝ)

def rawSign (z : (renewalBlocks n L).State) : ℝ := rawBlock z.1 z.2.val

lemma rawData_zero (n L i : ℕ) :
    av (iidDist fairSeed (n+1)) (fun x => rawData L x i) = 0 := by
  let j := cellNumber n L i
  rw [← av_const (iidDist fairSeed (n+1)) 0]
  apply fair_flip j
  intro x
  change (-1:ℝ)^(i-j.val*L)*spin (x j)+(-1:ℝ)^(i-j.val*L)*spin (flipSeed j x j) = _
  cases h : x j <;> simp [flipSeed,h,spin]

lemma rawBlock_zero (n : ℕ) (u : Fin (L+1)) (p : ℕ) :
    av (iidDist fairSeed (n+1)) (fun x => rawBlock (u,x) p) = 0 := by
  by_cases h : 6 ≤ p ∧ p < (n+1)*L+u.val+6
  · simp only [rawBlock,h,true_and,↓reduceIte,rawData_zero]
  simp only [rawBlock,h,↓reduceIte,av_const]

lemma rawBlock_fresh (n L k : ℕ) :
    av (renewalBlocks n L).fresh (fun x =>
      (renewalBlocks n L).chain.act k (rawSign (n := n) (L := L))
        ((renewalBlocks n L).start x)) = 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [renewal_average,← av_const (ProbDist.uniform (α := Fin (L+1))) 0]
    congr 1
    funext u
    by_cases h : k ≤ (n+1)*L+u.val+7
    · have he (x : Words (n+1)) :
          (renewalBlocks n L).chain.act k rawSign ((renewalBlocks n L).start (u,x)) =
          rawBlock (u,x) k := by
        rw [Blocks.start,Blocks.inside_act _ k _ _ _ (by simpa [renewalBlocks] using h)]
        simp [rawSign]
      simp only [he,rawBlock_zero]
    have he (x : Words (n+1)) :
        (renewalBlocks n L).chain.act k rawSign ((renewalBlocks n L).start (u,x)) = 0 := by
      rw [Blocks.start,Blocks.beyond_act _ k _ _ _ (by simpa [renewalBlocks] using lt_of_not_ge h)]
      apply ih
      simp only [Fin.val_zero,zero_add,renewalBlocks]
      omega
    simp only [he,av_const]

lemma raw_future (k : ℕ) (x : Descriptor n L) (i : Fin ((renewalBlocks n L).last x+1)) :
    (renewalBlocks n L).chain.act k rawSign ⟨x,i⟩ = rawBlock x (i.val+k) := by
  by_cases hi : i.val+k ≤ (renewalBlocks n L).last x
  · rw [Blocks.inside_act _ k _ _ _ hi]
    rfl
  rw [Blocks.beyond_act _ k _ _ _ (lt_of_not_ge hi),rawBlock_fresh]
  change ¬ i.val+k ≤ (n+1)*L+x.1.val+7 at hi
  exact (ite_eq_right (show ¬ (6 ≤ i.val+k ∧
    i.val+k < (n+1)*L+x.1.val+6) by omega)).symm

end
run_cmd do
  for result in #[``rawData_zero, ``rawBlock_zero, ``rawBlock_fresh, ``raw_future] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
