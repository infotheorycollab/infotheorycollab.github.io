module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Ground

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq J]
variable {A : Op J} {n : ℕ}
variable {R S B E δ : ℝ} {a : J → ℂ} {ρ : X → Op J} {s : X → ℝ}

theorem Spectral.ham_pos (D : Spectral A) (ht : A.trace = 1) :
    D.hamiltonian.PosSemidef := by
  have h : ∑ j, D.s j = 1 := by
    have he := congrArg Matrix.trace D.eq
    rw [trace_mul_cycle,D.left,one_mul,diagR,trace_diagonal,← Complex.ofReal_sum,ht] at he
    exact_mod_cast he.symm
  exact (diag_positive (fun i => neg_nonneg.mpr (log_nonpos (D.nonneg i)
    ((single_le_sum (f := D.s) (fun j _ => D.nonneg j) (mem_univ i)).trans_eq h)))).mul_mul_conjTranspose_same D.U

theorem weak_stein (D : ∀ x, Spectral (ρ x)) (hρ : ∀ x, (ρ x).PosDef)
    (he : ∀ x j, 0 < (D x).s j) (ha : star a ⬝ᵥ a = 1) (hR : 0 < R)
    (hd : ∀ x, Q (D x).hamiltonian a < R) :
    ∀ᶠ n : ℕ in atTop, exp (-n*R) < optimal a ρ 1 (fun _ => 1) n := by
  let r : ℝ := Fintype.card X
  have hr : 0 ≤ r := Nat.cast_nonneg _
  let ε := (4*(r+1))⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  filter_upwards [eventually_all.mpr (fun x => resolvent_small (D x) (he x) ha (hd x) hε),
    strict_absorb hR ε⁻¹] with n hn ht
  rw [mul_zero,exp_zero,inv_mul_lt_iff₀ hε,mul_one] at ht
  by_contra! h
  obtain ⟨M,hM,hf,_⟩ := optimal_attained a ρ 1 (fun _ => 1) n
  obtain ⟨h₀,hx⟩ := risk_parts hM (copies n a) (ρ := tensor n ∘ ρ)
    (fun x => tensor_psd (hρ x).posSemidef)
  have hm : ∑ x, Q (M x) (copies n a) ≤ r * (2*ε) := by
    have hh x : Q (M x) (copies n a) ≤ 2*ε := by
      have hu : (M x * tensor n (ρ x)).trace.re ≤ (exp (n*R))⁻¹ * 1 := by
        rw [mul_one,← exp_neg,← neg_mul]
        exact ((hx x).trans_eq hf).trans h
      have hk := (individual_cost (hM.1 x).posSemidef (member_le hM x)
        (tensor_psd (hρ x).posSemidef) (copies n a) (exp_pos _) one_pos hu).2
      linarith [hn x]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s := univ) fun x _ => hh x)
  have hh : Q (1:Op (Fin n → J)) (copies n a) = 1 :=
    size_unit (by rw [copies_inner,ha,one_pow])
  rw [remainder,Q_sub,hh,Q_sum,hf] at h₀
  have he' : 4*(r+1)*ε = 1 := mul_inv_cancel₀ (by positivity)
  nlinarith

theorem barycentric_bound [Nonempty X] (D : ∀ x, Spectral (ρ x))
    (hρ : ∀ x, (ρ x).PosDef) (ht : ∀ x, (ρ x).trace = 1)
    (he : ∀ x j, 0 < (D x).s j) (ha : star a ⬝ᵥ a = 1)
    (hd : ∀ x, Q (D x).hamiltonian a ≤ E)
    {w : ℝ} {p : X → ℝ} (hw : 0 < w) (hp : ∀ x, 0 < p x) (hr : E < R) :
    ∀ᶠ n : ℕ in atTop, exp (-n*R) < optimal a ρ w p n := by
  obtain ⟨x,_,hx⟩ := exists_min_image univ p univ_nonempty
  let c := min w (p x)
  have hc : 0 < c := lt_min hw (hp x)
  have hh i : c ≤ p i := (min_le_right _ _).trans (hx i (mem_univ _))
  obtain ⟨S,h₁,h₂⟩ := exists_between hr
  have hs := lt_of_le_of_lt (Q_nonneg ((D x).ham_pos (ht x)) a) ((hd x).trans_lt h₁)
  filter_upwards [weak_stein D hρ he ha hs (fun i => (hd i).trans_lt h₁),
    strict_absorb h₂ c⁻¹] with n hn hu
  rw [inv_mul_lt_iff₀ hc] at hu
  exact (hu.trans (mul_lt_mul_of_pos_left hn hc)).trans_le
    (weighted_lower (fun i => (hρ i).posSemidef) hc.le (min_le_left _ _) hh n)

def ground (D : ∀ x, Spectral (ρ x)) (a : J → ℂ) (s : X → ℝ) :=
  let H x := (D x).hamiltonian
  ((∑ x, s x * Q (H x) a : ℝ) : ℂ) • (1:Op J) ≤ mixOp s H

theorem modular_achievability (D : ∀ x, Spectral (ρ x))
    (hρ : ∀ x, (ρ x).PosDef) (he : ∀ x j, 0 < (D x).s j)
    (ha : star a ⬝ᵥ a = 1) (hs : law s) (hg : ground D a s)
    (hd : ∀ x, 0 < s x → E ≤ Q (D x).hamiltonian a)
    {w : ℝ} {p : X → ℝ} (hw : w ≤ 1) (hp : ∀ x, p x ≤ 1) (hS : S < E) :
    ∀ᶠ n : ℕ in atTop, optimal a ρ w p n ≤ exp (-n*S) := by
  have hh : E ≤ ∑ x, s x * Q (D x).hamiltonian a := by
    calc
      E = ∑ x, s x * E := by rw [← sum_mul,hs.2,one_mul]
      _ ≤ _ := sum_le_sum fun x _ => by
        rcases (hs.1 x).eq_or_lt with h|h
        · simp [← h]
        exact mul_le_mul_of_nonneg_left (hd x h) h.le
  refine ground_achieve D hρ he ha hs (le_trans ?_ hg) hd hw hp hS
  rw [Matrix.le_iff,← sub_smul,← Complex.ofReal_sub]
  exact PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hh))

theorem modular_exact [Nonempty X] (D : ∀ x, Spectral (ρ x))
    (hρ : ∀ x, (ρ x).PosDef) (ht : ∀ x, (ρ x).trace = 1)
    (he : ∀ x j, 0 < (D x).s j) (ha : star a ⬝ᵥ a = 1)
    (hs : law s) (hg : ground D a s) (hd : ∀ x, Q (D x).hamiltonian a ≤ E)
    (hm : ∀ x, 0 < s x → E ≤ Q (D x).hamiltonian a)
    {w : ℝ} {p : X → ℝ} (hw : w ∈ Set.Ioc (0:ℝ) 1)
    (hp : ∀ x, p x ∈ Set.Ioc (0:ℝ) 1) :
    Tendsto (rate (optimal a ρ w p)) atTop (𝓝 E) :=
  rate_of_exponentials (fun _ => modular_achievability D hρ he ha hs hg hm hw.2 (fun x => (hp x).2))
    (fun _ => barycentric_bound D hρ ht he ha hd hw.1 (fun x => (hp x).1))

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
