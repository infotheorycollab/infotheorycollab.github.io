import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.DecodeRate
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.DecodeThreshold

/-! All the finite preconditions hold beyond one common threshold and
along multiples of a fixed denominator. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
open Mesh Real

variable {p z R : ℝ} {x : ℚ} {L : List (Piece p)}

structure Large (L : List (Piece p)) (x : ℚ) (δ : ℝ) (J m N : ℕ) (R : ℝ) : Prop where
  block : 0 < m
  length : 0 < N
  strict : dim m x < m
  indices : 2*Fintype.card (Passes L) < 2^m
  levels : ∀ D ∈ L, dim m D.e ≤ dim m x
  active : ∀ D ∈ L, Active D δ J m N
  rate : R*m*N*log 2 < log (volume L (count m N))

lemma large (d : Design p L x z) (hz : R < z) :
    ∃ δ : ℚ, 0 < (δ:ℝ) ∧ ∃ J : ℕ, 2 ≤ J*(δ:ℝ) ∧
      ∃ B : ℕ, 0 < B ∧ ∃ n : ℕ, ∀ m N, n ≤ m → n ≤ N → B ∣ m → Large L x δ J m N R := by
  obtain ⟨ε,he,ht⟩ := positive_margin L
  obtain ⟨δ,hd,hδ⟩ := exists_rat_btwn he
  obtain ⟨J,hJ⟩ := exists_nat_gt (2/(δ:ℝ))
  have h₁ := (div_lt_iff₀ hd).mp hJ
  have h₂ : 0 < J := Nat.cast_pos.mp ((div_pos (by norm_num : (0:ℝ)<2) hd).trans hJ)
  obtain ⟨B,hB,hb⟩ := denominator L
  obtain ⟨k,hk⟩ := family_threshold L hd h₂ (fun D hD => by linarith [ht D hD])
  obtain ⟨l,hl⟩ := exists_nat_gt (1/(z-R))
  refine ⟨δ,hd,J,h₁.le,B,hB,k+l+2*Fintype.card (Passes L)+1,?_⟩
  intro m N hm hn hm'
  have hp : 0 < m := by omega
  have hx : (0:ℝ) ≤ x := by
    cases d with
    | nil => simp
    | cons _ D _ => exact D.valid.mem.1
  refine ⟨hp,by omega,?_,?_,fun D hD => dim_mono m ((end_bounds d).2 D hD),
    fun D hD => hk m N (by omega) (by omega) D hD (hb _ hm' D hD),
    exceeds d hp (hb _ hm') ?_⟩
  · exact (Nat.floor_lt (mul_nonneg hx (Nat.cast_nonneg m))).mpr
      (mul_lt_of_lt_one_left (Nat.cast_pos.mpr hp) (end_bounds d).1)
  · exact lt_trans (show 2*Fintype.card (Passes L) < m by omega) (Nat.lt_two_pow_self)
  · rw [mul_comm]
    exact (div_lt_iff₀ (sub_pos.mpr hz)).mp (hl.trans_le (Nat.cast_le.mpr (show l ≤ N by omega)))

open Lean in
run_cmd do
  for n in #[``Large, ``large] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
end
