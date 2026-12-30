import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ExitSymmetry

/-! Specializing the cited Boolean influence inequalities to symmetric
extrinsic erasure events. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Set
open scoped BigOperators Classical
open CssStabilizerGvBarriers

/-- Russo's formula for the monotone extrinsic erasure family. -/
def ErasureRussoFormula : Prop :=
  ∀ (n : ℕ) (C : BitSubspace n) (i : Fin n) (p : ℝ), p ∈ Ioo 0 1 →
    deriv (extrinsicExit C i) p = ∑ j : OtherCoord i, pivotalMass C i j p

/-- Talagrand's variance inequality on a Boolean erasure event, with
the two norms written in terms of the probability of a pivotal bit.
Zero-pivotal-mass summands are zero. -/
def ErasureTalagrandBound : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (C : BitSubspace n) (i : Fin n) (p : ℝ), p ∈ Ioo 0 1 →
    let u := p*(1-p)
    extrinsicExit C i p * (1 - extrinsicExit C i p) ≤
      K * Real.log (2/u) * ∑ j : OtherCoord i,
        let t := pivotalMass C i j p
        if t = 0 then 0 else u*t / (1 + Real.log (1/(4*u*t))/2)

private theorem otherCoord_card {n : ℕ} (i : Fin n) :
    Fintype.card (OtherCoord i) = n-1 := by
  rw [Fintype.card_subtype_compl (fun j : Fin n => j=i),Fintype.card_fin,Fintype.card_subtype_eq]

theorem symmetricErasureInfluence_of_russo_talagrand
    (hRusso : ErasureRussoFormula) (hTalagrand : ErasureTalagrandBound) :
    SymmetricErasureInfluence := by
  obtain ⟨K,hK,hTal⟩ := hTalagrand
  refine ⟨K,hK,?_⟩
  intro n C hn hDT p hp hh
  have hn' : 0 < n := by omega
  let i : Fin n := ⟨0,hn'⟩
  have hcount := otherCoord_card i
  have hJ : 0 < Fintype.card (OtherCoord i) := by rw [hcount]; omega
  let j : OtherCoord i := Classical.choice (Fintype.card_pos_iff.1 hJ)
  let u := p*(1-p)
  let t := pivotalMass C i j p
  let M := (n:ℝ)-1
  let g := meanExtrinsicExit C p
  let I := M*t
  have hmean : meanExtrinsicExit C = extrinsicExit C i :=
    funext (transitive_mean_exit_eq hDT hn i)
  have hsym (k : OtherCoord i) : pivotalMass C i k p = t :=
    doubly_transitive_pivotal_mass_eq hDT k j p
  have hNreal : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hM : 0 < M := by dsimp [M]; linarith
  have hrange : t ∈ Icc 0 1 := pivotalMass_range C i j (Ioo_subset_Icc_self hp)
  have hscl : (Fintype.card (OtherCoord i):ℝ) = M := by
    rw [hcount, Nat.cast_sub (by omega : 1 ≤ n)]
    simp [M]
  have hder : deriv (meanExtrinsicExit C) p = I := by
    rw [hmean, hRusso n C i p hp]
    simp_rw [hsym, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hscl]
    rfl
  have hvar := hTal n C i p hp
  dsimp only at hvar
  simp_rw [hsym] at hvar
  rw [← hmean] at hvar
  have hv : 0 < g*(1-g) := mul_pos hh.1 (sub_pos.2 hh.2)
  have ht : 0 < t := by
    apply lt_of_le_of_ne hrange.1
    intro he
    simp [← he] at hvar
    exact hv.not_ge hvar
  have hu : 0 < u := mul_pos hp.1 (sub_pos.2 hp.2)
  have hu4 : 4*u ≤ 1 := by dsimp [u]; nlinarith [sq_nonneg (p-1/2)]
  let B := 1 + Real.log (1/(4*u*t))/2
  let A := 1 + Real.log (M/I)/2
  have hI : 0 < I := mul_pos hM ht
  have hIle : I ≤ M := by simpa only [I,mul_one] using mul_le_mul_of_nonneg_left hrange.2 hM.le
  have hA : 0 < A := by
    have hlog := Real.log_nonneg ((one_le_div hI).2 hIle)
    dsimp [A]
    linarith
  have hAB : A ≤ B := by
    have hratio : M/I = 1/t := by dsimp [I]; field_simp [hM.ne',ht.ne']
    have hden : 0 < 4*u*t := by positivity
    have hle : 4*u*t ≤ t := by simpa using mul_le_mul_of_nonneg_right hu4 ht.le
    unfold A B
    rw [hratio]
    have hlog := Real.log_le_log (one_div_pos.2 ht) (one_div_le_one_div_of_le hden hle)
    linarith
  have hB : 0 < B := hA.trans_le hAB
  have hulog : u * Real.log (2/u) ≤ 2 := by
    have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ) < 2) hu)) hu.le
    have he : u * (2/u-1) = 2-u := by field_simp [hu.ne']
    rw [he] at hh
    linarith
  have hvB : g*(1-g) ≤ K * Real.log (2/u) * (M * (u*t/B)) := by
    simpa only [u, t, B, ht.ne', ite_false, Finset.sum_const, Finset.card_univ,nsmul_eq_mul,hscl] using hvar
  have hv' : g*(1-g) ≤ (2*K*I)/A := by
    calc
      _ ≤ K * Real.log (2/u) * (M * (u*t/B)) := hvB
      _ = (u * Real.log (2/u)) * (K * I) / B := by unfold I; ring
      _ ≤ (2*K*I)/B := by
        apply div_le_div_of_nonneg_right _ hB.le
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hulog (mul_nonneg hK.le hI.le)
      _ ≤ (2*K*I)/A := div_le_div_of_nonneg_left (by positivity) hA hAB
  rw [hder]
  exact ⟨hI,hIle,(le_div_iff₀ hA).1 hv'⟩

open Lean in
run_cmd do
  for ax in ← collectAxioms ``symmetricErasureInfluence_of_russo_talagrand do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
