module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Trials

/-! A finite four-phase construction via the sum of exponential potentials. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Finset AddChar Real

theorem potential {α β : Type} [Fintype α] [Fintype β] [Nonempty α]
    (X : α → β → ℝ) (r : ℝ) (hb : 1 < (Fintype.card β : ℝ))
    (h : ∀ j, ∑ i, exp (X i j) ≤ Fintype.card α * exp r) :
    ∃ i, ∀ j, X i j ≤ log (Fintype.card β) + r := by
  by_contra! hn
  have hu (i) : Fintype.card β * exp r < ∑ j, exp (X i j) := by
    obtain ⟨j,hj⟩ := hn i
    have he := exp_lt_exp.mpr hj
    rw [exp_add,exp_log (by linarith : 0 < (Fintype.card β : ℝ))] at he
    exact he.trans_le (single_le_sum (f := fun j => exp (X i j))
      (fun _ _ => (exp_pos _).le) (mem_univ _))
  have hl := sum_lt_sum_of_nonempty (univ_nonempty (α := α)) (fun i _ => hu i)
  rw [sum_comm (f := fun i j => exp (X i j))] at hl
  have hh := hl.trans_le (sum_le_sum (s := univ) fun j _ => h j)
  simp only [sum_const,card_univ,nsmul_eq_mul] at hh
  linarith

variable {K N Z L : ℕ} [NeZero N]

theorem cos_pos_net (hL : 3 ≤ L) : 0 < cos (π/L) := by
  have hl : 3 ≤ (L : ℝ) := by exact_mod_cast hL
  have hl0 : 0 < (L : ℝ) := by linarith
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · exact lt_trans (by linarith [pi_pos]) (by positivity : 0 < π / (L : ℝ))
  rw [div_lt_iff₀ hl0]
  nlinarith [pi_pos]

theorem random_finite [NeZero K] (hL : 3 ≤ L) (hm : 1 ≤ trials K N Z) :
    theta K N Z ≤ (cos (π/L))⁻¹ * √(N * log ((L : ℝ) * trials K N Z)) := by
  have hl : 3 ≤ (L : ℝ) := by exact_mod_cast hL
  have hM : 1 ≤ (trials K N Z : ℝ) := by exact_mod_cast hm
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  let _ : NeZero L := ⟨by omega⟩
  let J := ZMod L × ZMod N × Trial K Z
  have hj : (Fintype.card J : ℝ) = L * (trials K N Z : ℝ) := by
    rw [show Fintype.card J = L * trials K N Z by
      unfold J; rw [Fintype.card_prod, ZMod.card, trials_count]]
    push_cast
    rfl
  have hh : 1 < (Fintype.card J : ℝ) := by rw [hj]; nlinarith
  rw [← hj]
  let M : ℝ := log (Fintype.card J)
  have hM0 : 0 < M := log_pos hh
  let b := 2 * √(N*M) / N
  have hb : 0 < b := by unfold b; positivity
  let f := fun (x : Outcome K N) (v : ZMod N) (w : Trial K Z) =>
    row (draw x (unpack w).1) (draw x (unpack w).2.1) (unpack w).2.2 v
  let X := fun (x : Outcome K N) (j : J) =>
    ((b : ℂ) * ZMod.stdAddChar j.1 * f x j.2.1 j.2.2).re
  have h (j : J) : ∑ x, exp (X x j) ≤ Fintype.card (Outcome K N) * exp (N * b^2/4) := by
    simpa only [X,f,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,
      ZMod.stdAddChar_apply,Circle.norm_coe,mul_one] using
      trial_exp j.2.2 j.2.1 (↑b * ZMod.stdAddChar j.1)
  obtain ⟨x,hx⟩ := potential X _ hh h
  have hc := cos_pos_net hL
  apply rotate_family (by positivity) (draw x) (by simp [draw,ZMod.stdAddChar_apply])
  intro v w
  obtain ⟨j,hj'⟩ := direction hL (f x v w)
  have hr : b * (ZMod.stdAddChar j * f x v w).re ≤ M + N*b^2/4 := by
    simpa only [X, mul_assoc,Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hx (j,v,w)
  rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  apply le_of_mul_le_mul_left _ hb
  refine (mul_le_mul_of_nonneg_left hj' hb.le).trans (hr.trans ?_)
  change M + N*b^2/4 ≤ b * √(N*M)
  unfold b
  field_simp
  nlinarith [Real.sq_sqrt (show 0 ≤ M*N by positivity)]

theorem trials_positive [NeZero K] (hz : 1 ≤ Z) (h : ¬(K = 1 ∧ Z = 1)) :
    1 ≤ trials K N Z := by
  have hk : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  apply Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne N))
  by_cases hh : Z = 1
  · have hp := Nat.mul_pos (Nat.choose_pos (show 2 ≤ K by omega)) (show 0 < 2*Z-1 by omega)
    omega
  · have hp := Nat.mul_pos hk (show 0 < Z-1 by omega)
    omega

theorem singleton : theta 1 N 1 = 0 := by
  have he : Fintype.card (Trial 1 1) = 0 := by
    simp [Trial,Fintype.card_subtype,Fintype.card_product_filter_lt]
  let _ : IsEmpty (Trial 1 1) := Fintype.card_eq_zero_iff.mp he
  apply le_antisymm
  · exact rotate_family le_rfl (flat 1 N).s (flat 1 N).unit (fun _ w => isEmptyElim w)
  let _ : Nonempty (Family 1 N) := ⟨flat 1 N⟩
  exact le_ciInf fun F => peak_nonneg F 1

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
