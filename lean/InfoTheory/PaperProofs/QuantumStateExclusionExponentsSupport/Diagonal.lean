module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Calibration
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Tilt

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset
open scoped ComplexOrder MatrixOrder
variable {X J : Type} [Fintype X] [Fintype J] [DecidableEq J]
variable {a : J → ℂ} {L : X → J → ℝ} {z : ℝ}

omit [DecidableEq J] in
theorem weights_law (ha : star a ⬝ᵥ a = 1) : law (weights a) := by
  exact ⟨fun _ => sq_nonneg _,Complex.ofReal_injective
    ((weights_sum a).symm.trans (ha.trans Complex.ofReal_one.symm))⟩

omit [Fintype J] in
theorem diag_positive {l : J → ℝ} (hl : ∀ j, 0 ≤ l j) : (diagR l).PosSemidef :=
  PosSemidef.diagonal fun j => Complex.zero_le_real.mpr (hl j)

theorem share_inverse {l : J → ℝ} (hl : ∀ j, 0 ≤ l j) (hz : 0 < z) :
    (resolvent z (diagR l))⁻¹ = diagR (fun j => share z (l j)) := by
  let D : Spectral (diagR l) := ⟨1,l,by simp,by simp,hl,by simp⟩
  simpa [D, share] using D.inverse_resolvent hz.le

theorem diag_inv {l : J → ℝ} (hl : ∀ j, 0 < l j) :
    (diagR l)⁻¹ = diagR (fun j => (l j)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  by_cases h : i = j
  · subst j
    simp [diagR,(hl i).ne']
  · simp [diagR,h]

theorem diag_risk (a : J → ℂ) (L : X → J → ℝ) (W : Partition X J) :
    risk a (diagR ∘ L) 1 (fun _ => 1) (pou W a) =
      (∑ j, weights a j * (1 - ∑ x, W.w x j)) +
      ∑ x, (∑ j, weights a j * ((W.w x j)^2 * L x j)) / (∑ j, weights a j * W.w x j) := by
  rw [risk, (universal_partition W a).2.2.2, one_mul, Complex.ofReal_re]
  congr 1
  · exact sum_congr rfl fun j _ => mul_comm _ _
  refine sum_congr rfl fun x _ => ?_
  rw [one_mul, Function.comp_apply, pou, member, Matrix.smul_mul, trace_smul, smul_eq_mul,
    trace_mul_comm, trace_ket, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← Q, Q_diagR, div_eq_mul_inv,
    mul_comm]
  have he : energy (W.w x) a = ∑ j, weights a j * W.w x j :=
    sum_congr rfl fun j _ => mul_comm _ _
  rw [he]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp [weighted, weights, mul_pow]
  ring

theorem commuting_achieve (ha : star a ⬝ᵥ a = 1) (hl : ∀ x j, 0 ≤ L x j) (hz : 0 < z) :
    let b x := base (weights a) (L x) z
    let T := scalarCost (weights a) L b
    ∃ M ∈ feasible X J, risk a (diagR ∘ L) 1 (fun _ => 1) M ≤
      T + Fintype.card X * ((Fintype.card X + 1 : ℝ) * (z⁻¹ + T)) := by
  let b x := base (weights a) (L x) z
  let T := scalarCost (weights a) L b
  obtain ⟨W,hh,hx⟩ := calibration hl hz (weights_law ha)
  refine ⟨pou W a,(feasible_iff _).mpr (universal_partition W a).1,?_⟩
  rw [diag_risk]
  apply add_le_add hh
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) (fun x _ => (hx x).2)

def scaleDiag (L : X → J → ℝ) (b : X → ℝ) (z : ℝ) (j : J) :=
  z⁻¹ + ∑ x, (1+1)*b x * share z (L x j)

omit [DecidableEq J] [Fintype J] in
theorem scale_positive {b : X → ℝ} (hl : ∀ x j, 0 ≤ L x j) (hz : 0 < z)
    (hb : ∀ x, 0 < b x) (j : J) : 0 < scaleDiag L b z j :=
  add_pos_of_pos_of_nonneg (inv_pos.mpr hz) (sum_nonneg fun x _ =>
    mul_nonneg (mul_nonneg (by norm_num) (hb x).le) (share_props hz (hl x j)).1.le)

omit [DecidableEq J] [Fintype J] in
theorem scale_estimate {b : X → ℝ} (hl : ∀ x j, 0 ≤ L x j) (hz : 0 < z)
    (hb : ∀ x, 0 < b x) (j : J) :
    scalarMin L b j ≤ ((1+2*Fintype.card X)*z⁻¹) * (scaleDiag L b z j)⁻¹ := by
  obtain ⟨_,hh,hx,_⟩ := scalarMin_spec hl hb j
  rw [← div_eq_mul_inv, le_div_iff₀ (scale_positive hl hz hb j)]
  have hi (x : X) : scalarMin L b j * ((1+1)*b x * share z (L x j)) ≤ 2*z⁻¹ := by
    have ht := share_props hz (hl x j)
    linarith only [(mul_le_mul_of_nonneg_right (hx x) ht.1.le).trans ht.2.2]
  have ht := sum_le_sum (s := univ) fun x _ => hi x
  rw [sum_const,card_univ,nsmul_eq_mul] at ht
  rw [scaleDiag,mul_add,mul_sum]
  linarith only [ht,mul_le_of_le_one_left (inv_pos.mpr hz).le hh]

theorem scale_identity (hl : ∀ x j, 0 ≤ L x j) (hz : 0 < z) (b : X → ℝ) :
    ((z⁻¹ : ℝ) : ℂ) • (1 : Op J) +
      ∑ x, (((1 + 1) * b x : ℝ) : ℂ) • (resolvent z (diagR (L x)))⁻¹ =
      diagR (scaleDiag L b z) := by
  ext i j
  simp_rw [fun x => share_inverse (hl x) hz]
  by_cases h : i = j
  · subst j
    simp [scaleDiag, Matrix.sum_apply, diagR]
  · simp [Matrix.sum_apply, diagR, h]

theorem commuting_converse (ha : star a ⬝ᵥ a = 1) (hl : ∀ x j, 0 ≤ L x j) (hz : 0 < z)
    {M : X → Op J} (hm : M ∈ feasible X J)
    (he : risk a (diagR ∘ L) 1 (fun _ => 1) M ≤ z⁻¹) :
    scalarCost (weights a) L (fun x => base (weights a) (L x) z) ≤
      ((1+2*Fintype.card X)*z⁻¹) * ((Fintype.card X + 1 : ℝ) * (1+1)) := by
  let b x := base (weights a) (L x) z
  have hb x : 0 < b x := base_pos (weights_law ha) (hl x) hz
  have hu x : Q (resolvent z ((diagR ∘ L) x))⁻¹ a ≤ b x := by
    rw [Function.comp_apply,share_inverse (hl x) hz,Q_diagR]
    exact le_rfl
  have hh := resolvent_converse hm a (ρ := diagR ∘ L) (fun x => diag_positive (hl x)) hz
    one_pos (by rwa [mul_one]) b hb hu
  simp only [Function.comp_apply] at hh
  rw [scale_identity hl hz, diag_inv (scale_positive hl hz hb), Q_diagR] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun j _ => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (scale_estimate hl hz hb j) (sq_nonneg _)

def blockCost (P : J → ℝ) (L : X → J → ℝ) (R : ℝ) (n : ℕ) :=
  scalarCost (mass (n := n) P) (fun x => mass (L x)) (fun x =>
    base (mass P) (mass (n := n) (L x)) (Real.exp (n*R)))

theorem block_criterion (ha : star a ⬝ᵥ a = 1) (hl : ∀ x j, 0 ≤ L x j) (R : ℝ) (n : ℕ) :
    let f := optimal a (diagR ∘ L) 1 (fun _ => 1) n
    let T := blockCost (weights a) L R n
    let r := (Fintype.card X : ℝ)
    f ≤ T + r * ((r+1)*(Real.exp (-n*R) + T)) ∧
      (f ≤ Real.exp (-n*R) → T ≤ ((1+2*r)*Real.exp (-n*R))*((r+1)*(1+1))) := by
  have h₀ : star (copies n a) ⬝ᵥ copies n a = 1 := by rw [copies_inner,ha,one_pow]
  have hm x : ∀ i : Fin n → J, 0 ≤ mass (L x) i := mass_nonneg (hl x)
  have he : tensor n ∘ (diagR ∘ L) = diagR ∘ fun x => mass (n := n) (L x) :=
    funext fun x => tensor_diagR (L x)
  obtain ⟨M,hM,hf,hopt⟩ := optimal_attained a (diagR ∘ L) 1 (fun _ => 1) n
  rw [he] at hf hopt
  have hw : weights (copies n a) = mass (weights a) := funext (copies_weights a)
  obtain ⟨N,hN,hn⟩ := commuting_achieve h₀ hm (Real.exp_pos (n*R))
  rw [hw] at hn
  constructor
  · rw [neg_mul, Real.exp_neg]
    exact (hopt N hN).trans hn
  intro h
  rw [neg_mul, Real.exp_neg] at h ⊢
  have ht := commuting_converse h₀ hm (Real.exp_pos (n*R)) hM (hf.le.trans h)
  rw [hw] at ht
  exact ht

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
