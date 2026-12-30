import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassOffset
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassMean

/-! A fixed-fraction shell schedule for passes of a common limiting inner rate. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
open Real Set

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    {m : ℕ} {α r ξ η : ℝ}

def blockPlan (B : Finset I) (h : Offset (u r) ξ η) (hm : 1 ≤ ξ*m) :
    Schedule I m where
  r i := if i ∈ B then rounded m ξ (u r) else 0
  bound i := by
    split
    · exact (h.round hm (right_mem_Icc.mpr h.base)).2.1
    · exact Nat.zero_le _

lemma block_budget (B : Finset I) (h : Offset (u r) ξ η) (hm : 1 ≤ ξ*m)
    (hb : (B.card:ℝ) ≤ α * Fintype.card I) :
    ((∑ i, (blockPlan B h hm).r i : ℕ):ℝ) ≤ α*(u r+2*ξ)*m*Fintype.card I := by
  have hi := (h.round hm (right_mem_Icc.mpr h.base)).1
  simp only [blockPlan,Fintype.sum_ite_mem,Finset.sum_const,smul_eq_mul,Nat.cast_mul]
  have hx : 0 ≤ α * Fintype.card I := (Nat.cast_nonneg _).trans hb
  exact (mul_le_mul hb hi (Nat.cast_nonneg _) hx).trans_eq (by ring)

lemma block_rare (B : Finset I) (h : Offset (u r) ξ η) (hm : 1 ≤ ξ*m) (hm' : 0 < m)
    (hr : r ∈ Ioc (0:ℝ) 1) (φ : I → A → Bits m)
    (Z : Rule I A (Bits m)) (hz : 0 < Z.size) (hx : r-η/2 ≤ effective m Z)
    (i : I) (hi : i ∈ B) : (shell φ (blockPlan B h hm)).mean Z i ≤ delta m (η/2) := by
  apply shell_drop φ _ Z hz hm'
  simp only [blockPlan,hi,if_pos]
  have hh := (h.round hm (right_mem_Icc.mpr h.base)).2.2
  rw [c_u (Ioc_subset_Icc_self hr)] at hh
  linarith only [hh,hx]

def Common (r η γ R α : ℝ) :=
  0 < r-η/2 ∧ (r+η/2)*(1-α+3*γ) ≤ R

lemma common_sparse (B : Finset I) (h : Offset (u r) ξ η) (hm : 1 ≤ ξ*m)
    (hm' : 0 < m) (hr : r ∈ Ioc (0:ℝ) 1) (φ : I → A → Bits m)
    (Z : Rule I A (Bits m)) (hz : 0 < Z.size) (hx : r-η/2 ≤ effective m Z)
    {d : ℕ} {γ : ℝ}
    (hcut : (1-α+3*γ)*Fintype.card I ≤ Z.cut)
    (hb : α * Fintype.card I ≤ (B.card:ℝ)+1)
    (hg : 1 ≤ γ*Fintype.card I) (hd : (d:ℝ) ≤ γ*Fintype.card I) :
    Sparse (shell φ (blockPlan B h hm)) Z (delta m (η/2)) γ d := by
  refine ⟨Bᶜ,fun i hi => block_rare B h hm hm' hr φ Z hz hx i (by simpa using hi),?_⟩
  rw [Finset.card_compl,Nat.cast_sub (Finset.card_le_univ B)]
  linarith only [hcut,hb,hg,hd]

lemma block_subset (I : Type) [Fintype I] (ha : α ∈ Icc (0:ℝ) 1) :
    ∃ B : Finset I, (B.card:ℝ) ≤ α*Fintype.card I ∧ α*Fintype.card I ≤ (B.card:ℝ)+1 := by
  have hu : ⌊α*Fintype.card I⌋₊ ≤ (Finset.univ : Finset I).card := by
    rw [Finset.card_univ]
    exact Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) ha.2)
  obtain ⟨B,_,he⟩ := Finset.exists_subset_card_eq hu
  exact ⟨B,by rw [he];exact Nat.floor_le (mul_nonneg ha.1 (Nat.cast_nonneg _)),
    by rw [he];exact (Nat.lt_floor_add_one _).le⟩

open Lean in
run_cmd do
  for n in #[``blockPlan, ``block_budget, ``block_rare, ``Common, ``common_sparse,
      ``block_subset] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
end
