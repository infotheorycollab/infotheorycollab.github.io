module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Typical

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq J]
variable {A : Op J} {n : ℕ}
variable {R S B E δ : ℝ} {a : J → ℂ} {ρ : X → Op J} {s : X → ℝ}

/-- A common upper bound on the positive part of the single-site
excess suffices. The scalar threshold can be negative. -/
theorem good_upper (D : Spectral A) (hB : ∀ j, D.energyLevel j ≤ R+B)
    (v : (Fin n → J) → ℂ) :
    ∑ k : Fin n, Q (slotOp k D.hamiltonian) v ≤
      n*R * sizeSq v + n*B * Q (D.good n R) v := by
  rw [← Q_sum,Spectral.hamiltonian,slot_sum,Spectral.good,(D.lift n).scale_eval,
    Spectral.functional_eval,Spectral.functional_eval]
  simp only [average,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm ((n:ℝ)*B),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold Spectral.flag
  split
  · rw [mul_one,← mul_add]
    simpa only [total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (sum_le_sum (s := univ) (fun k _ => hB (i k)))
  · rw [mul_zero,add_zero]; exact (lt_of_not_ge (by assumption)).le

theorem slot_lower (H : X → Op J) (h : (E:ℂ) • (1 : Op J) ≤ mixOp s H)
    (v : (Fin n → J) → ℂ) :
    n*E * sizeSq v ≤ ∑ x, s x * ∑ k : Fin n, Q (slotOp k (H x)) v := by
  simp only [Finset.mul_sum]
  rw [sum_comm]
  have hh (k : Fin n) : E * sizeSq v ≤ ∑ x, s x * Q (slotOp k (H x)) v := by
    have ht := Q_mono (slot_mono h k) v
    rwa [slot_smul,slot_one,Q_scale,slot_mix,mixQ] at ht
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul, mul_assoc] using
    (sum_le_sum (s := univ) fun k _ => hh k)

theorem ground_gap (D : ∀ x, Spectral (ρ x)) (hs : law s)
    (h : (E:ℂ) • (1 : Op J) ≤ mixOp s (fun x => (D x).hamiltonian))
    (hB : 0 < B) (hb : ∀ x j, (D x).energyLevel j ≤ R+B)
    (hδ : 2*δ * B ≤ E-R) (hn : 0 < n) {r : X → ℝ} (hr : ∀ x, 0 < s x → r x = R)
    (v : (Fin n → J) → ℂ) :
    2*δ * sizeSq v ≤ Q (mixOp s (fun x => (D x).good n (r x))) v := by
  have hl := slot_lower _ h v
  have hu : n*E * sizeSq v ≤ ∑ x, s x *
      (n*R * sizeSq v + n*B * Q ((D x).good n (r x)) v) := by
    apply hl.trans
    refine sum_le_sum fun x _ => ?_
    rcases (hs.1 x).eq_or_lt with hx|hx
    · simp [← hx]
    rw [hr x hx]
    exact mul_le_mul_of_nonneg_left (good_upper _ (hb x) v) hx.le
  rw [mixQ]
  simp only [mul_add,sum_add_distrib,← sum_mul,hs.2,one_mul,mul_left_comm (s _) ((n:ℝ)*B),
    ← mul_sum] at hu
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)*B by positivity)
  linarith only [hu, mul_le_mul_of_nonneg_right hδ
    (mul_nonneg (Nat.cast_nonneg n) (size_nonneg v))]

theorem ground_achieve (D : ∀ x, Spectral (ρ x)) (hρ : ∀ x, (ρ x).PosDef)
    (he : ∀ x j, 0 < (D x).s j) (ha : star a ⬝ᵥ a = 1) (hs : law s)
    (h : (E:ℂ) • (1 : Op J) ≤ mixOp s (fun x => (D x).hamiltonian))
    (hD : ∀ x, 0 < s x → E ≤ Q (D x).hamiltonian a)
    {w : ℝ} {p : X → ℝ} (hw : w ≤ 1) (hp : ∀ x, p x ≤ 1) (hS : S < E) :
    ∀ᶠ n : ℕ in atTop, optimal a ρ w p n ≤ exp (-n*S) := by
  obtain ⟨R,hr,hR⟩ := exists_between hS
  let r x := if 0 < s x then R else Q (D x).hamiltonian a - 1
  have h₁ x : 0 < s x → r x = R := fun hx => ite_eq_left hx
  have h₂ x : r x < Q (D x).hamiltonian a := by
    unfold r
    split
    · exact hR.trans_le (hD x (by assumption))
    · linarith
  obtain ⟨b,hb⟩ := (Set.finite_range (fun ij : X × J => (D ij.1).energyLevel ij.2)).bddAbove
  let B := |b-R|+1
  have hB : 0 < B := by unfold B; positivity
  have hm x j : (D x).energyLevel j ≤ R+B := by
    unfold B
    linarith [show (D x).energyLevel j ≤ b from hb ⟨(x,j),rfl⟩,le_abs_self (b-R)]
  let δ := min 1 ((E-R)/(2*B))
  have hδ : 0 < δ := lt_min one_pos (div_pos (sub_pos.mpr hR) (by positivity))
  have hh : 2*δ * B ≤ E-R := by
    rw [mul_comm 2,mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hc : (1 + δ^2/4)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith [sq_pos_of_pos hδ])
  filter_upwards [eventually_all.mpr (fun x => good_typical (D x) ha (h₂ x) hc),
    eventually_gt_atTop 0,strict_absorb hr 2] with n ht hn hu
  have hi x := (D x).good_props n (r x)
  have h₀ : star (copies n a) ⬝ᵥ copies n a = 1 := by rw [copies_inner,ha,one_pow]
  obtain ⟨M,hM,hf⟩ := filter_achieve (ρ := tensor n ∘ ρ) h₀ hs (fun x => (hi x).1)
    (fun x => (hi x).2.1) (fun x => (hi x).2.2) hδ (min_le_left _ _) ht
    (ground_gap D hs h hB hm hh hn h₁) (exp_pos (-n*R)).le
    (fun x hx v hv => (D x).good_cost (he x) R v (by rwa [h₁ x hx] at hv))
  obtain ⟨_,_,_,hk⟩ := optimal_attained a ρ 1 (fun _ => 1) n
  exact (optimal_le_unweighted ρ a (fun x => (hρ x).posSemidef) hw hp n).trans
    ((hk M hM).trans (hf.trans hu.le))

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
