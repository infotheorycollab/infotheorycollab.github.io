module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Stein

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J X : Type} [Fintype J] [Fintype X] [DecidableEq J]
variable {A : Op J} {n : ℕ}
variable {a : J → ℂ}

def Spectral.reflected (D : Spectral A) (ha : star a ⬝ᵥ a = 1) :
    Spectral (sandwich (reflection a) A) where
  U := reflection a * D.U
  s := D.s
  left := by
    rw [conjTranspose_mul,(reflection_adj _).eq,Matrix.mul_assoc,
      ← Matrix.mul_assoc (reflection a),reflection_invol ha,one_mul,D.left]
  right := by
    rw [conjTranspose_mul,(reflection_adj _).eq,Matrix.mul_assoc,
      ← Matrix.mul_assoc D.U,D.right,one_mul,reflection_invol ha]
  nonneg := D.nonneg
  eq := by
    conv_lhs => rw [sandwich,D.eq]
    simp only [conjTranspose_mul,(reflection_adj a).eq,Matrix.mul_assoc]

theorem reflected_log (D : Spectral A) (ha : star a ⬝ᵥ a = 1) :
    (D.reflected ha).hamiltonian = sandwich (reflection a) D.hamiltonian := by
  simp only [Spectral.hamiltonian,Spectral.functional,Spectral.reflected,
    rotate,sandwich,conjTranspose_mul,(reflection_adj a).eq,Matrix.mul_assoc]
  rfl

def reflectFamily (A : Op J) (a : J → ℂ) : Bool → Op J
  | true => A
  | false => sandwich (reflection a) A

def reflectData (D : Spectral A) (ha : star a ⬝ᵥ a = 1) :
    ∀ i, Spectral (reflectFamily A a i)
  | true => D
  | false => D.reflected ha

theorem reflect_D (D : Spectral A) (ha : star a ⬝ᵥ a = 1) (x : Bool) :
    Q (reflectData D ha x).hamiltonian a = Q D.hamiltonian a := by
  cases x
  · change Q (D.reflected ha).hamiltonian a = _
    rw [reflected_log,Q,sandwich_fixes (reflection_adj _) (reflection_fixes ha)]
    rfl
  · rfl

theorem reflect_average (A : Op J) (a : J → ℂ) :
    (1/2:ℂ) • A + (1/2:ℂ) • sandwich (reflection a) A =
      quad A a • ket a + sandwich (perp a) A := by
  rw [← smul_add,reflection_sum,ket_sandwich]
  rw [add_assoc (_ + _) _ _]
  rw [smul_add,smul_add,smul_add,← add_smul,← add_smul,show (1/2:ℂ)+1/2 = 1 by norm_num,one_smul,one_smul]

theorem reflect_ground (D : Spectral A) (ha : star a ⬝ᵥ a = 1) (ht : A.trace = 1) :
    ground (reflectData D ha) a (fun _ => 1/2) ↔
    quad D.hamiltonian a • perp a ≤ sandwich (perp a) D.hamiltonian := by
  unfold ground
  simp only [Fintype.sum_bool,mixOp,reflect_D]
  change (((1/2:ℝ)*Q D.hamiltonian a + (1/2:ℝ)*Q D.hamiltonian a : ℝ) : ℂ) • (1:Op J) ≤
    ((1/2:ℝ):ℂ) • D.hamiltonian + ((1/2:ℝ):ℂ) • (D.reflected ha).hamiltonian ↔ _
  rw [show (1/2:ℝ)*Q D.hamiltonian a + (1/2:ℝ)*Q D.hamiltonian a = Q D.hamiltonian a by ring,
    ← quad_real (D.ham_pos ht),Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    reflected_log,reflect_average,← sub_le_iff_le_add',← smul_sub,perp]

theorem modular_reflection (D : Spectral A) (ha : star a ⬝ᵥ a = 1)
    (hA : A.PosDef) (ht : A.trace = 1) (he : ∀ j, 0 < D.s j)
    (h : quad D.hamiltonian a • perp a ≤ sandwich (perp a) D.hamiltonian)
    {w : ℝ} {p : Bool → ℝ} (hw : w ∈ Set.Ioc (0:ℝ) 1)
    (hp : ∀ x, p x ∈ Set.Ioc (0:ℝ) 1) :
    Tendsto (rate (optimal a (pair A (sandwich (reflection a) A)) w p))
      atTop (𝓝 (Q D.hamiltonian a)) := by
  have heq : pair A (sandwich (reflection a) A) = reflectFamily A a := by
    funext x; cases x <;> rfl
  rw [heq]
  refine modular_exact (reflectData D ha) ?_ ?_ ?_ ha ?_ ((reflect_ground D ha ht).mpr h)
    (fun x => (reflect_D D ha x).le) (fun x _ => (reflect_D D ha x).ge) hw hp
  · intro x
    cases x
    · exact reflection_pd ha hA
    · exact hA
  · intro x
    cases x
    · change (sandwich (reflection a) A).trace = 1
      rw [sandwich,trace_mul_cycle,reflection_invol ha,one_mul,ht]
    · exact ht
  · intro x; cases x <;> exact he
  · constructor
    · intro x; norm_num
    · norm_num [Fintype.sum_bool]

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
