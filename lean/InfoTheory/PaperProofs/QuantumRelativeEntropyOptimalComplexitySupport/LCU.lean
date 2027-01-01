import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Joint

/-! A single qubit for the even and odd transforms, with the relative i phase. -/
noncomputable section
open Matrix Real Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker ComplexConjugate Matrix.Norms.L2Operator
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
open Recovery (Op)
open Batch
open Mixture (coin coin_unitary oracle oracle_unitary first)
variable {K H I : Type} [Fintype K] [DecidableEq K] [Fintype H] [DecidableEq H]
  [Fintype I] [DecidableEq I]

def mix (K : Type) [DecidableEq K] := coin (1/2) ⊗ₖ (1 : Op K)

lemma mix_ok : mix K ∈ unitary _ := by
  have hc := coin_unitary (show (1:ℝ)/2 ∈ Set.Icc 0 1 by constructor <;> norm_num)
  have hs : star (mix K) = star (coin (1/2)) ⊗ₖ (1:Op K) := by
    rw [mix,star_eq_conjTranspose,conjTranspose_kronecker,conjTranspose_one,star_eq_conjTranspose]
  constructor <;> rw [hs,mix,← mul_kronecker_mul] <;>
    simp only [hc.1,hc.2,one_mul,one_kronecker_one]

def imaginary (K : Type) [DecidableEq K] := Complex.I • (1 : Op K)

lemma imag_ok : imaginary K ∈ unitary _ := by
  have h : star (imaginary K) = -Complex.I • (1 : Op K) := by simp [imaginary]
  constructor <;> rw [h,imaginary,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul] <;>
    simp [Complex.I_mul_I]

def lcu (C S : Op K) := star (mix K)*oracle (1/2) (imaginary K*S) C

lemma lcu_cost {m n : ℕ} {C S : (Unit → Op H) → Op K}
    (hc : Circuit Unit H m C) (hs : Circuit Unit H n S) :
    Circuit Unit H (n+m) (fun w => lcu (C w) (S w)) := by
  have hm : Circuit Unit H 0 (fun _ => mix K) := .fixed _ mix_ok
  have hi : Circuit Unit H 0 (fun _ => imaginary K) := .fixed _ imag_ok
  simpa only [lcu,oracle,mix,Nat.zero_add,Nat.add_zero,Bool.false_eq_true,↓reduceIte] using
    hm.adj.seq ((((hi.seq hs).ctrl true).seq (hc.ctrl false)).seq hm)

lemma lcu_ok {C S : Op K} (hc : C ∈ unitary _) (hs : S ∈ unitary _) : lcu C S ∈ unitary _ :=
  (unitary _).mul_mem (by exact ⟨by rw [star_star];exact mix_ok.2,
    by rw [star_star];exact mix_ok.1⟩) (oracle_unitary ((unitary _).mul_mem imag_ok hs) hc
      (by constructor <;> norm_num))

lemma lcu_entry (C S : Op K) (i j : K) :
    lcu C S (false,i) (false,j) = (C i j+Complex.I*S i j)/2 := by
  have hr : (↑(√((1:ℝ)/2)):ℂ)*↑(√((1:ℝ)/2))=1/2 := by
    rw [← Complex.ofReal_mul,mul_self_sqrt (by norm_num)];norm_num
  unfold lcu
  rw [Matrix.mul_apply]
  simp only [star_eq_conjTranspose,conjTranspose_apply,mix,
    kroneckerMap_apply,Matrix.one_apply,Fintype.sum_prod_type,apply_ite star,star_zero,
    mul_ite,mul_zero,ite_mul,zero_mul,mul_one,sum_ite_eq',mem_univ,↓reduceIte,
    Fintype.sum_bool,first]
  simp only [coin,of_apply,imaginary,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_apply,
    smul_eq_mul,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,
    show (1:ℝ)-1/2=1/2 by norm_num,Complex.star_def,Complex.conj_ofReal]
  linear_combination (C i j+Complex.I*S i j)*hr

def inject (e : I ↪ K) : Matrix K I ℂ := Matrix.of fun x y => if x=e y then 1 else 0

lemma inject_ok (e : I ↪ K) : (inject e)ᴴ*inject e=1 := by
  ext i j
  simp [inject,Matrix.mul_apply,Matrix.one_apply,eq_comm,apply_ite star]

lemma compression (e : I ↪ K) (U : Op K) (i j : I) :
    ((inject e)ᴴ * U * inject e) i j = U (e i) (e j) := by
  simp [inject,Matrix.mul_apply,ite_mul,mul_ite,apply_ite star]

def extra (e : I ↪ K) : I ↪ Bool × K :=
  ⟨fun x => (false,e x),fun _ _ h => e.injective (congrArg Prod.snd h)⟩

lemma lcu_diag (e : I ↪ K) (C S : Op K) {c s : I → ℂ}
    (hc : ∀ i j, C (e i) (e j) = if i=j then c i else 0)
    (hs : ∀ i j, S (e i) (e j) = if i=j then s i else 0) :
    (inject (extra e))ᴴ * lcu C S * inject (extra e) =
      diagonal (fun i => (c i+Complex.I*s i)/2) := by
  ext i j
  rw [compression]
  rw [show extra e i=(false,e i) from rfl,show extra e j=(false,e j) from rfl,lcu_entry,hc,hs]
  by_cases h : i=j <;> simp [h,diagonal_apply]

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Jordan
