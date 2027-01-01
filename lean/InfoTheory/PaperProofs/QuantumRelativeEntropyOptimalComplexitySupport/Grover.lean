module
public import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Window
public import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Swap

/-! Lemma 1. The QFT output law from the Grover reflection pair,
including the degenerate amplitude endpoints. -/
@[expose] public section
noncomputable section
open Real Finset
open scoped ComplexConjugate
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Grover
open Window
variable {A : Type*} [CStarAlgebra A] {P H G : A} {β : ℝ}

def flip (P : A) := (2:ℂ) • P-1
def step (P H : A) := flip P * -flip H

lemma involution (hp : IsStarProjection P) : flip P*flip P=1 := by
  simp only [flip,sub_mul,mul_sub,one_mul,mul_one,mul_smul_comm,smul_mul_assoc,hp.isIdempotentElem.eq]
  module

lemma flip_star (hp : IsStarProjection P) : star (flip P)=flip P := by
  simp [flip,star_smul,hp.isSelfAdjoint.star_eq]

lemma step_unitary (hp : IsStarProjection P) (hh : IsStarProjection H) :
    step P H ∈ unitary _ := by
  constructor <;>
    simp only [step,star_mul,star_neg,flip_star hp,flip_star hh,mul_neg,neg_mul,neg_neg,mul_assoc]
  · rw [← mul_assoc (flip P),involution hp,one_mul,involution hh]
  rw [← mul_assoc (flip H),involution hh,one_mul,involution hp]

def mean (β : ℝ) (i j : ℕ) :=
  (conj (z β ^i)*z β ^j+conj (conj (z β)^i)*conj (z β)^j)/2

lemma phase (β : ℝ) : z β+conj (z β) = 2*cos β := by
  rw [Complex.add_conj,z,mul_comm Complex.I,Complex.exp_ofReal_mul_I_re]; push_cast; rfl

lemma norm (β : ℝ) : z β*conj (z β)=1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_z]
  simp

lemma recurrence (β : ℝ) (k : ℕ) :
    mean β 0 (k+2)+mean β 0 k = (2*cos β:ℂ)*mean β 0 (k+1) := by
  simp only [mean,pow_zero,map_one,one_mul,pow_succ,← phase]
  linear_combination -(z β^k+conj (z β)^k)/2 * norm β

lemma mean_diag (β : ℝ) (i j : ℕ) : mean β (i+1) (j+1)=mean β i j := by
  simp only [mean,pow_succ,map_mul,starRingEnd_self_apply]
  rw [show conj (z β^i)*conj (z β)*(z β^j*z β) =
    conj (z β^i)*z β^j*(z β*conj (z β)) by ring,
    show conj (conj (z β)^i)*z β*(conj (z β)^j*conj (z β)) =
    conj (conj (z β)^i)*conj (z β)^j*(z β*conj (z β)) by ring,norm, mul_one,mul_one]

lemma init (hp : IsStarProjection P) (hh : IsStarProjection H)
    (ha : P*H*P=((1-cos β:ℂ)/2) • P) :
    (step P H+star (step P H))*P=(2*cos β:ℂ) • P := by
  have he : flip P*P = P := by
    rw [flip,sub_mul,one_mul,smul_mul_assoc,hp.isIdempotentElem.eq]
    module
  rw [step,star_mul,star_neg,flip_star hh,flip_star hp,add_mul,mul_assoc,mul_assoc,he]
  simp only [flip,neg_mul,neg_sub,mul_sub,sub_mul,mul_one,one_mul,mul_smul_comm,smul_mul_assoc,
    hp.isIdempotentElem.eq,mul_assoc,show P*(H*P)=_ from (mul_assoc P H P).symm.trans ha]
  module

lemma compressed (hg : G ∈ unitary _) (hp : IsStarProjection P)
    (hs : P*star G*P=P*G*P) (ha : (G+star G)*P=(2*cos β:ℂ) • P) (k : ℕ) :
    P*G^k*P=mean β 0 k • P := by
  have ht := hp.isIdempotentElem.eq
  induction k using Nat.twoStepInduction with
  | zero =>
    have he : mean β 0 0 = 1 := by norm_num [mean]
    rw [pow_zero,mul_one,ht,he,one_smul]
  | one =>
    have h := congrArg (P*·) ha
    rw [add_mul,mul_add,← mul_assoc,← mul_assoc,mul_smul_comm,ht] at h
    rw [hs] at h
    rw [pow_one,mean]
    simp only [pow_zero,pow_one,map_one,one_mul,phase]
    apply smul_right_injective A (show (2:ℂ) ≠ 0 by norm_num)
    change (2:ℂ) • (P*G*P) = _
    rw [two_smul ℂ,h]
    module
  | more k h₀ h₁ =>
    have h := congrArg (fun x => P*G^(k+1)*x) ha
    simp only [add_mul,mul_add,mul_smul_comm,← mul_assoc] at h
    have hx : P*G^(k+1)*star G=P*G^k := by rw [pow_succ,mul_assoc, mul_assoc,hg.2,mul_one]
    rw [hx,h₀,h₁,mul_assoc P (G^(k+1)),← pow_succ] at h
    rw [← add_left_inj (mean β 0 k • P),h,← add_smul,recurrence]; module

lemma gram (hp : IsStarProjection P) (hh : IsStarProjection H)
    (ha : P*H*P=((1-cos β:ℂ)/2) • P) (i j : ℕ) :
    P*star (step P H ^i)*step P H ^j*P=mean β i j • P := by
  let G := step P H
  have hs : P*star G*P=P*G*P := by
    have he : flip P*P = P := by
      rw [flip,sub_mul,one_mul,smul_mul_assoc,hp.isIdempotentElem.eq]; module
    have h' : P*flip P=P := by
      have ht := congrArg star he
      rwa [star_mul,hp.isSelfAdjoint.star_eq,flip_star hp] at ht
    rw [show G=flip P * -flip H from rfl,star_mul,star_neg,flip_star hh,flip_star hp,
      mul_assoc P _ (flip P) |>.symm,mul_assoc,he,← mul_assoc P (flip P),h']
  have hg := step_unitary hp hh
  have hc := compressed hg hp hs (init hp hh ha)
  induction i generalizing j with
  | zero => rw [pow_zero,star_one,mul_one,hc]
  | succ i ih =>
    cases j with
    | zero =>
      have h := congrArg star (hc (i+1))
      rw [star_mul,star_mul,hp.isSelfAdjoint.star_eq,star_smul,← mul_assoc] at h
      rw [pow_zero,mul_one,h]
      simp [mean,hp.isSelfAdjoint.star_eq]
    | succ j =>
      rw [pow_succ' _ i,pow_succ' _ j,star_mul,← mul_assoc,← mul_assoc,mul_assoc _ (star (step P H)),
        hg.1,mul_one,ih,mean_diag]

/-- Unnormalized inverse-Fourier branch at offset x.
The normalization factor for the effect is N times the window energy. -/
def branch (G : A) (M : ℕ) (b : ℕ → ℝ) (x : ℝ) :=
  ∑ j ∈ range M, ((b j:ℂ)*z x^j) • G^j

def coeff (b : ℕ → ℝ) (x : ℝ) (j : ℕ) := (b j:ℂ)*z x^j

lemma correlation (M : ℕ) (b : ℕ → ℝ) (x y : ℝ) :
    (weight M b (x+y):ℂ) =
    ∑ i ∈ range M, ∑ j ∈ range M,
      conj (coeff b x i)*coeff b x j*(conj (z y ^ i)*z y ^ j) := by
  have h : z (x+y) = z x*z y := by simp [z,mul_add,Complex.exp_add]
  rw [weight,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,mul_comm,poly,h,map_sum,sum_mul]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [coeff,mul_pow,map_mul]
  ring

lemma z_neg (x : ℝ) : z (-x) = conj (z x) := by simp [z,← Complex.exp_conj]

theorem branch_law (hp : IsStarProjection P) (hh : IsStarProjection H)
    (ha : P*H*P=((1-cos β:ℂ)/2) • P) (M : ℕ) (b : ℕ → ℝ) (x : ℝ) :
    P*star (branch (step P H) M b x)*branch (step P H) M b x*P =
      (((weight M b (x+β)+weight M b (x-β))/2:ℝ):ℂ) • P := by
  rw [Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_ofNat,sub_eq_add_neg,
    correlation,correlation]
  simp only [branch,star_sum,star_smul,Finset.mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc,
    gram hp hh ha,z_neg,← sum_add_distrib,Finset.sum_div,Finset.sum_smul,Finset.smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [mean,coeff,Complex.star_def]
  module

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Grover
end
