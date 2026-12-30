import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.NegacyclicFHLT

/-! The initial conditions characterize the bi-infinite sequence in Theorem 6(2). -/

noncomputable section

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

variable (p s : ℕ) [Fact (Nat.Prime p)]

/-- The integer-valued indices satisfy the same backward and forward recurrence. -/
theorem fhltSeq_rec (hs : 1 ≤ s) (z : ℤ) :
    fhltSeq p s (z + ((p ^ s + 1 : ℕ) : ℤ)) = fhltSeq p s (z + 1) - fhltSeq p s z := by
  let m : ℕ := p ^ s * (p ^ s + 1) + 1
  let r : ℕ := p ^ s + 1
  have hperiod (j : ℤ) : fhltSeq p s (j + 2 * (m : ℤ)) = fhltSeq p s j := by
    rw [show j + 2 * (m : ℤ) = (j + (m : ℤ)) + (m : ℤ) by ring]
    have hneg (x : ℤ) : fhltSeq p s (x + (m : ℤ)) = -fhltSeq p s x :=
      fhltSeq_negacyclic p s hs x
    rw [hneg, hneg, neg_neg]
  have hshift (j : ℤ) (t : ℕ) : fhltSeq p s (j + 2 * (m : ℤ) * (t : ℤ)) = fhltSeq p s j := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 by exact Nat.cast_succ t,
        show j + 2 * (m : ℤ) * ((t : ℤ) + 1) =
        (j + 2 * (m : ℤ) * (t : ℤ)) + 2 * (m : ℤ) by ring, hperiod, ih]
  let t := z.natAbs
  let d := 2 * (m : ℤ) * (t : ℤ)
  have hzbound : -(t : ℤ) ≤ z := by dsimp [t]; omega
  have hm : (1 : ℤ) ≤ 2 * (m : ℤ) := by
    have h : 0 < m := Nat.succ_pos _
    exact_mod_cast (show 1 ≤ 2 * m by omega)
  have ht : (0 : ℤ) ≤ (t : ℤ) := Int.natCast_nonneg _
  have htd : (t : ℤ) ≤ d := by
    simpa only [one_mul, d] using mul_le_mul_of_nonneg_right hm ht
  have hznonneg : 0 ≤ z + d := by omega
  let j := (z + d).toNat
  have hj : (j : ℤ) = z + d := Int.toNat_of_nonneg hznonneg
  have hrec : fhltSeq p s ((j : ℤ) + (r : ℤ)) =
      fhltSeq p s ((j : ℤ) + 1) - fhltSeq p s (j : ℤ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (show fhltSeq p s ((j + r : ℕ) : ℤ) =
      fhltSeq p s ((j + 1 : ℕ) : ℤ) - fhltSeq p s (j : ℤ) from by
        rw [fhltSeq_nat p s hs, fhltSeq_nat p s hs, fhltSeq_nat p s hs]
        exact fhltNat_rec p s j)
  rw [hj, show z + d + (r : ℤ) = (z + (r : ℤ)) + d by ring,
    show z + d + 1 = (z + 1) + d by ring] at hrec
  simpa only [d, hshift] using hrec

/-- The recurrence and the initial block determine the sequence on all of `ℤ`. -/
theorem fhltSeq_existsUnique (hs : 1 ≤ s) :
    ∃! f : ℤ → ZMod p, f 0 = 1 ∧
      (∀ j : ℕ, 1 ≤ j → j < p ^ s + 1 → f (j : ℤ) = 0) ∧
      (∀ z : ℤ, f (z + ((p ^ s + 1 : ℕ) : ℤ)) = f (z + 1) - f z) := by
  let r := p ^ s + 1
  have hp := (Fact.out : Nat.Prime p).two_le
  have hr : 2 ≤ r := by dsimp [r]; have := Nat.one_le_pow s p (by omega); omega
  have hf0 : fhltSeq p s 0 = 1 := by
    simpa only [Nat.cast_zero, fhltNat_zero] using fhltSeq_nat p s hs 0
  have hfi (j : ℕ) (hj : 1 ≤ j) (hjr : j < r) : fhltSeq p s (j : ℤ) = 0 :=
    (fhltSeq_nat p s hs j).trans (fhltNat_init p s hj hjr)
  refine ⟨fhltSeq p s, ⟨hf0, hfi, fhltSeq_rec p s hs⟩, ?_⟩
  rintro g ⟨hg0, hgi, hgr⟩
  have hpos (j : ℕ) : g (j : ℤ) = fhltSeq p s (j : ℤ) := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases h0 : j = 0
      · subst j; simp only [Nat.cast_zero, hg0, hf0]
      by_cases hlt : j < r
      · exact (hgi j (by omega) hlt).trans (hfi j (by omega) hlt).symm
      have hji : j - r < j := by omega
      have hjis : j - r + 1 < j := by omega
      have hadd : (j : ℤ) = ((j - r : ℕ) : ℤ) + (r : ℤ) := by omega
      rw [hadd, hgr, fhltSeq_rec p s hs]
      rw [← Nat.cast_succ, ih _ hjis, ih _ hji]
  have hnonneg (z : ℤ) (hz : 0 ≤ z) : g z = fhltSeq p s z := by
    rw [← Int.toNat_of_nonneg hz]
    exact hpos z.toNat
  have hneg (d : ℕ) : g (-(d : ℤ)) = fhltSeq p s (-(d : ℤ)) := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      have hshift (a : ℕ) (ha : 0 < a) :
          g (-(d : ℤ) + (a : ℤ)) = fhltSeq p s (-(d : ℤ) + (a : ℤ)) := by
        by_cases h : a ≤ d
        · have heq : -(d : ℤ) + (a : ℤ) = -((d - a : ℕ) : ℤ) := by omega
          rw [heq]
          exact ih (d - a) (by omega)
        · exact hnonneg _ (by omega)
      have h1 := hshift 1 (by norm_num)
      have h2 := hshift r (by omega)
      have hg := hgr (-(d : ℤ))
      have hf := fhltSeq_rec p s hs (-(d : ℤ))
      change g (-(d : ℤ) + (r : ℤ)) = _ at hg
      change fhltSeq p s (-(d : ℤ) + (r : ℤ)) = _ at hf
      rw [h2, hf] at hg
      change g (-(d : ℤ) + 1) = fhltSeq p s (-(d : ℤ) + 1) at h1
      rw [h1] at hg
      exact (sub_right_inj.mp hg).symm
  funext z
  by_cases hz : 0 ≤ z
  · exact hnonneg z hz
  · have hz' : z = -(z.natAbs : ℤ) := by omega
    calc
      g z = g (-(z.natAbs : ℤ)) := congrArg g hz'
      _ = fhltSeq p s (-(z.natAbs : ℤ)) := hneg z.natAbs
      _ = fhltSeq p s z := congrArg (fhltSeq p s) hz'.symm

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
