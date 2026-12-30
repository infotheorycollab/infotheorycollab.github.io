import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.KvColumn
import Mathlib.Algebra.BigOperators.Intervals

/-! Exact weighted-degree count with strict score cutoff, including S = 0. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.KV
open Finset

def lattice (D S : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range ((S-1)/D+1)).sigma fun v => range (S-D*v)

theorem mem_lattice {D S u v : ℕ} (hD : 0 < D) :
    ⟨v,u⟩ ∈ lattice D S ↔ u+D*v < S := by
  simp only [lattice,mem_sigma,mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hD]
  rw [mul_comm v]
  omega

lemma index_le {D S j v : ℕ} (hD : 0 < D) (hj : j = (S-1)/D)
    (hv : v ∈ range (j+1)) : D*v ≤ S := by
  rw [mem_range,Nat.lt_succ_iff,hj,Nat.le_div_iff_mul_le hD,mul_comm] at hv
  omega

theorem lattice_count {D S j : ℕ} (hD : 0 < D) (hj : j = (S-1)/D) :
    ((lattice D S).card:ℝ) = (j+1:ℝ)*S-D*j*(j+1)/2 := by
  have hi : (∑ v ∈ range (j+1), (v:ℝ))*2 = (j+1:ℝ)*j := by
    have hh := Finset.sum_range_id_mul_two (j+1)
    rw [Nat.add_sub_cancel] at hh
    have hcast := congrArg (fun n : ℕ => (n:ℝ)) hh
    push_cast at hcast
    exact hcast
  rw [lattice,card_sigma,← hj,Nat.cast_sum]
  calc
    _ = ∑ v ∈ range (j+1), ((S:ℝ)-D*v) := by
      refine sum_congr rfl fun v hv => ?_
      rw [card_range,Nat.cast_sub (index_le hD hj hv),Nat.cast_mul]
    _ = _ := by
      rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,← mul_sum]
      linarith only [congrArg (fun z => (D:ℝ)*z) hi]

variable {A I : Type} [Fintype A] [Fintype I]

def Certified (D : ℕ) (m : I → A → ℕ) (x : I → A) : Prop :=
  (∑ i, cost (m i)) < ((lattice D (∑ i, m i (x i))).card:ℝ)

theorem score_cut {D : ℕ} (hD : 0 < D) {m : I → A → ℕ} {x : I → A}
    (h : Certified D m x) : D < ∑ i, score (m i) (x i) := by
  let j := ((∑ i, m i (x i))-1)/D
  have hc := sum_le_sum (s:=univ) fun i _ => column (m i) (x i) j
  rw [sum_sub_distrib,← mul_sum,← sum_div,← mul_sum] at hc
  unfold Certified at h
  rw [lattice_count (j:=j) hD rfl,Nat.cast_sum] at h
  by_contra! hn
  linarith only [hc,h,mul_le_mul_of_nonneg_left hn (show 0 ≤ (j:ℝ)*(j+1) by positivity)]

open Lean in
run_cmd do
  for n in #[``lattice, ``mem_lattice, ``index_le, ``lattice_count, ``Certified,
      ``score_cut] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.KV
end
