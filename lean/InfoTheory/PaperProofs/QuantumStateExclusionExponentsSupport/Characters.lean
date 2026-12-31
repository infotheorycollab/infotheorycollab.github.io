module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Plateau
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Sector

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {n : ℕ}
abbrev spinIndex (n : ℕ) := Fin (n+1)
def charge (i : spinIndex n) : Fin 3 := ⟨i.val % 3,Nat.mod_lt _ (by norm_num)⟩
def spinPhase (n : ℕ) (a : Fin 3) : Op (spinIndex n) :=
  diagonal (fun i => root3 (a * charge i))
def spinOrbit (A : Op (spinIndex n)) (a : Fin 3) := rotate (spinPhase n a) A

def spinSeeds (n : ℕ) :=
  {M : Op (spinIndex n) | M.PosSemidef ∧
    ∀ x, residue n x * M * residue n x = (3:ℂ)⁻¹ • residue n x}
def spinValue (A : Op (spinIndex n)) :=
  sInf ((fun M => (M*A).trace.re) '' spinSeeds n)

theorem char_sum (i j : Fin 3) :
    ∑ a, root3 (a*i) * star (root3 (a*j)) = if i=j then 3 else 0 := by
  by_cases h : i = j
  · subst j; simp only [root_norm,ite_true,sum_const,card_univ,Fintype.card_fin]; norm_num
  have hc : star omega3 = -1-omega3 := omega_conj
  have he : omega3^2 + omega3 + 1 = 0 := by rw [omega_sq,omega_conj]; ring
  have hh : omega3 * omega3 = star omega3 := by rw [← sq,omega_sq]
  rw [ite_eq_right h,Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals norm_num [Fin.mul_def,root3]
  all_goals simp only [← Complex.star_def,hh,hc]; first | ring1 | linear_combination he

theorem spinPhase_left (n : ℕ) (a : Fin 3) : (spinPhase n a)ᴴ * spinPhase n a = 1 := by
  ext i j
  rw [spinPhase,diagonal_conjTranspose,diagonal_mul_diagonal]
  by_cases h : i=j
  · subst j
    rw [diagonal_apply_eq,Pi.star_apply,mul_comm,root_norm,Matrix.one_apply_eq]
  rw [diagonal_apply_ne _ h,Matrix.one_apply_ne h]

theorem spinPhase_right (n : ℕ) (a : Fin 3) : spinPhase n a * (spinPhase n a)ᴴ = 1 :=
  mul_eq_one_comm.mp (spinPhase_left n a)

theorem spin_entry (A : Op (spinIndex n)) (a : Fin 3) (i j : spinIndex n) :
    spinOrbit A a i j = root3 (a*charge i) * A i j * star (root3 (a*charge j)) := by
  rw [spinOrbit,rotate,spinPhase,diagonal_conjTranspose,Matrix.mul_diagonal,
    Matrix.diagonal_mul,Pi.star_apply]

theorem residue_entry (A : Op (spinIndex n)) (a : Fin 3) (i j : spinIndex n) :
    (residue n a * A * residue n a) i j =
      if charge i = a ∧ charge j = a then A i j else 0 := by
  rw [residue,Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [charge,← Fin.val_inj]
  split_ifs <;> simp_all

theorem spin_seed_entry {M : Op (spinIndex n)} (hm : M ∈ spinSeeds n)
    {i j : spinIndex n} (h : charge i = charge j) :
    M i j = (3:ℂ)⁻¹ * (1:Op (spinIndex n)) i j := by
  have hh := congrArg (fun B : Op (spinIndex n) => B i j) (hm.2 (charge j))
  simp only [residue_entry,h,eq_self,and_self,ite_true,Matrix.smul_apply,smul_eq_mul] at hh
  rw [hh]
  by_cases he : i=j
  · subst i; simp [residue,charge]
  simp [residue,he]

theorem spin_povm {M : Op (spinIndex n)} (hm : M ∈ spinSeeds n) :
    spinOrbit M ∈ fullPOVM (Fin 3) (spinIndex n) := by
  refine ⟨fun a => hm.1.mul_mul_conjTranspose_same _,?_⟩
  ext i j
  simp only [Matrix.sum_apply,spin_entry,mul_comm _ (M i j),mul_assoc,← Finset.mul_sum,char_sum]
  by_cases h : charge i = charge j
  · rw [ite_eq_left h,spin_seed_entry hm h]; ring
  rw [ite_eq_right h,mul_zero,Matrix.one_apply_ne (fun he => h (congrArg charge he))]

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
