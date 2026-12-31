module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Coordinates
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Product

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {J X : Type} [Fintype J] [Fintype X] [Nonempty X]
variable {a : J → ℂ} {P : J → ℝ} {L : X → J → ℝ} {R S ε : ℝ} {n : ℕ}

def denomin (L : X → J → ℝ) (i : Fin n → J) := ∑ x, (mass (L x) i)⁻¹

def classicalHM (P : J → ℝ) (L : X → J → ℝ) (n : ℕ) :=
  ∑ i : Fin n → J, mass P i * (denomin L i)⁻¹

omit [Fintype J] in
theorem denomin_pos (hl : ∀ x j, 0 < L x j) (i : Fin n → J) : 0 < denomin L i :=
  sum_pos (fun x _ => inv_pos.mpr (prod_pos fun _ _ => hl x _)) univ_nonempty

omit [Nonempty X] [Fintype J] in
theorem denomin_exp (hl : ∀ x j, 0 < L x j) (i : Fin n → J) :
    denomin L i = ∑ x, exp (total (jointCost L x) i) := by
  refine sum_congr rfl fun x _ => ?_
  rw [mass_lower (L x) (fun k => hl x _),← exp_neg]
  simp [jointCost,total]

theorem harmonic_diagonal [DecidableEq J] (hl : ∀ x j, 0 < L x j) (a : J → ℂ) (n : ℕ) :
    harmonic a (diagR ∘ L) n = classicalHM (weights a) L n := by
  have hh : inverseSum (diagR ∘ L) n = diagR (denomin (n := n) L) := by
    unfold inverseSum
    simp_rw [Function.comp_apply,fun x => diag_inv (hl x),tensor_diagR]
    ext i j
    by_cases he : i = j
    · subst j
      simp [diagR,Matrix.sum_apply,denomin,mass,prod_inv_distrib]
    · simp [diagR,Matrix.sum_apply, he]
  rw [harmonic,hh,diag_inv (denomin_pos hl),Q_diagR]
  simp only [classicalHM,copies_weights]

theorem classicalHM_upper (hp : law P) (hl : ∀ x j, 0 < L x j) {s : X → ℝ} (hs : law s)
    (n : ℕ) :
    classicalHM P L n ≤ partitionSum P (blend (jointCost L) s) 1 ^ n := by
  rw [partitionSum,Fintype.sum_pow]
  refine sum_le_sum fun i _ => ?_
  change mass P i * _ ≤ mass (fun j => P j * exp (-1*blend (jointCost L) s j)) i
  rw [mass_tilted_aux,neg_one_mul,exp_neg]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg hp.1 _)
  apply inv_anti₀ (exp_pos _)
  rw [denomin_exp hl]
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun x => total (jointCost L x) i) univ_nonempty
  apply le_trans _ (single_le_sum (f := fun x => exp (total (jointCost L x) i))
    (fun _ _ => (exp_pos _).le) (mem_univ x))
  apply exp_le_exp.mpr
  simp only [blend,total]
  rw [sum_comm]
  simp_rw [← mul_sum]
  simpa only [total,← sum_mul,hs.2,one_mul] using
    sum_le_sum (s := univ) (fun y _ => mul_le_mul_of_nonneg_left (hx y (mem_univ _)) (hs.1 y))

theorem classicalHM_lower (hp : law P) (hl : ∀ x j, 0 < L x j) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, exp (-n*(jointValue P L + ε)) ≤ classicalHM P L n := by
  have hs : ∀ x, supported P (L x) := fun x j _ => hl x j
  rw [jointValue,full_mask hs hp]
  let E := saddleValue P (jointCost L)
  obtain ⟨q,hq,hu,hh⟩ := (saddle hp.1 (by rw [hp.2]; norm_num) (jointCost L)).2
  let H (x : X) (j : J) := likelihood q P j + jointCost L x j
  refine laplace_lower hq H (fun n i => mass P i * (denomin L i)⁻¹) E 0
    (Fintype.card X) (by positivity) (fun n _ i => ?_) hε
  rw [pow_zero,mul_one]
  have hd := denomin_pos hl i
  have hm := mass_nonneg hp.1 i
  rcases (mass_nonneg hq.1 i).eq_or_lt with hz|hz
  · rw [← hz,zero_mul]; positivity
  rw [change_likelihood hq hu hz,mul_assoc,mul_left_comm (Fintype.card X : ℝ)]
  apply mul_le_mul_of_nonneg_left _ hm
  rw [← div_eq_mul_inv,le_div_iff₀ hd,denomin_exp hl,mul_sum]
  have ht (x : X) :
      exp (total (likelihood q P) i) * exp (-(n*E) - fluct q H i) *
        exp (total (jointCost L x) i) ≤ 1 := by
    rw [← exp_add,← exp_add,exp_le_one_iff]
    have hf := fluct_ge q H x i
    have he : total (H x) i = total (likelihood q P) i + total (jointCost L x) i := by
      simp [H,total,sum_add_distrib]
    have ha : average q (H x) ≤ E := by
      simpa only [H,average,mul_add,sum_add_distrib,likelihood,divergence] using hh x
    rw [he] at hf
    linarith only [hf,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) n)]
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using sum_le_sum (s := univ) fun x _ => ht x

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
