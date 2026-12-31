module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.SpinBlocks
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Signals

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {n : ℕ} {p ε δ μ : ℝ}

def spinMass (p : ℝ) (n : ℕ) (y : spinOutcome n) :=
  p^(y.1.val+y.2.val) * (1-p)^(n-(y.1.val+y.2.val))

/-- Qubit Schur basis in two quantization directions. The input gives
the basis, an axis change within each spin copy, and eigenvalue lists. -/
structure SpinReadout (n : ℕ) (p ε : ℝ) where
  X : ∀ y : spinOutcome n, Fin (multiplicity n y.1) → (Fin n → Fin 2) → ℂ
  Z : ∀ y : spinOutcome n, Fin (multiplicity n y.1) → (Fin n → Fin 2) → ℂ
  unit : ∀ y j, star (X y j) ⬝ᵥ X y j = 1
  complete : ∑ y, ∑ j, ket (X y j) = 1
  sameSpin : ∀ y j, (∑ r, ket (Z ⟨y.1,r⟩ j)) *ᵥ X y j = X y j
  diagZ : ∀ y j, tensor n (noisy ε) *ᵥ Z y j = (spinMass ε n y:ℂ) • Z y j
  diagX : ∀ y j, tensor n (signal p) *ᵥ X y j = (spinMass p n y:ℂ) • X y j
  reverseX : ∀ y j, tensor n (perturb p 0) *ᵥ X y j = (spinMass (1-p) n y:ℂ) • X y j

theorem spin_range (y : spinOutcome n) : y.1.val + y.2.val + y.1.val ≤ n := by
  have hk : y.1.val < n/2+1 := y.1.isLt
  have hu : y.2.val < n - 2*y.1.val + 1 := y.2.isLt
  omega

theorem spin_mass_bound (hp : p ∈ Set.Ioo (0:ℝ) 1) (y : spinOutcome n) :
    spinMass p n y ≤ (p*(1-p))^y.1.val := by
  have hq : 1-p ∈ Set.Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hp.2,by linarith [hp.1]⟩
  rw [spinMass,mul_pow]
  exact mul_le_mul (pow_le_pow_of_le_one hp.1.le hp.2.le (by omega))
    (pow_le_pow_of_le_one hq.1.le hq.2.le (by have := spin_range y; omega))
    (pow_nonneg hq.1.le _) (pow_nonneg hp.1.le _)

theorem spin_mass_flip (p : ℝ) (y : spinOutcome n) :
    spinMass p n y * spinMass (1-p) n y = (p*(1-p))^n := by
  rw [spinMass,spinMass,sub_sub_cancel,mul_pow]
  have he (x : ℝ) : x^(y.1.val+y.2.val)*x^(n-(y.1.val+y.2.val)) = x^n := by
    rw [← pow_add,Nat.add_sub_of_le (by have := spin_range y; omega)]
  calc
    _ = (p^(y.1.val+y.2.val)*p^(n-(y.1.val+y.2.val)))*
        ((1-p)^(y.1.val+y.2.val)*(1-p)^(n-(y.1.val+y.2.val))) := by ring
    _ = _ := by rw [he,he]

theorem compression_bound {J R : Type} [Fintype J] [Fintype R]
    {A : Op J} {v : J → ℂ} {z : R → J → ℂ} {a : R → ℝ} {b : ℝ}
    (hv : star v ⬝ᵥ v = 1) (hc : (∑ r, ket (z r)) *ᵥ v = v)
    (he : ∀ r, A *ᵥ z r = (a r:ℂ) • z r) (hl : ∀ r, a r ≤ b) : Q A v ≤ b := by
  have heq : A * (∑ r, ket (z r)) = ∑ r, (a r:ℂ) • ket (z r) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun r _ => by rw [ket,mul_vecMulVec,he,smul_vecMulVec]
  have hb : Q (∑ r, ket (z r)) v = 1 := by rw [Q,quad,hc,hv,Complex.one_re]
  have hh : Q A v = Q (A * (∑ r, ket (z r))) v := by rw [Q,Q,quad,quad,← mulVec_mulVec,hc]
  rw [hh,heq,Q_sum]
  conv_rhs => rw [← mul_one b,← hb,Q_sum,mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [Q_scale]
  exact mul_le_mul_of_nonneg_right (hl r) (Q_nonneg (ket_pos _) _)

namespace SpinReadout

variable (D : SpinReadout n p ε)
def effects (y : spinOutcome n) := ∑ j, ket (D.X y j)

theorem valid : D.effects ∈ fullPOVM (spinOutcome n) (Fin n → Fin 2) :=
  ⟨fun _ => (sum_nonneg fun _ _ => (ket_pos _).nonneg).posSemidef,D.complete⟩

theorem first_bound (hε : ε ∈ Set.Ioo (0:ℝ) 1) (y : spinOutcome n) :
    obs (tensor n (noisy ε)) (D.effects y) ≤ (multiplicity n y.1:ℝ) * (ε*(1-ε))^y.1.val := by
  rw [effects,obs_sum]
  have he j : obs (tensor n (noisy ε)) (ket (D.X y j)) ≤ (ε*(1-ε))^y.1.val := by
    rw [obs,trace_mul_comm,trace_ket,← Q]
    exact compression_bound (D.unit y j) (D.sameSpin y j) (fun r => D.diagZ ⟨y.1,r⟩ j)
      (fun r => spin_mass_bound hε ⟨y.1,r⟩)
  simpa using sum_le_sum (s := univ) (fun j _ => he j)

theorem readout (y : spinOutcome n) {A : Op (Fin n → Fin 2)} {u : ℝ}
    (h : ∀ j, A *ᵥ D.X y j = (u:ℂ) • D.X y j) :
    obs A (D.effects y) = (multiplicity n y.1:ℝ) * u := by
  have he j : obs A (ket (D.X y j)) = u := by
    rw [obs,trace_mul_comm,trace_ket,quad,h,dotProduct_smul,D.unit,
      smul_eq_mul,mul_one,Complex.ofReal_re]
  simp [effects,obs_sum,he]

end SpinReadout
end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
