import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Concentration
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.RareBlock
/-! Fixed first input and variable rare block realizing the log test. -/
noncomputable section
open Matrix Finset Real Function MeasureTheory InfoTheory
open scoped Matrix MatrixOrder ComplexOrder
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
open Recovery (Op Hist power GroupE uniform)
open Lobatto Spectral Toss
variable {d : ℕ} {a κ p : ℝ}

def flagged (x : Fin d → ℝ) (a p κ : ℝ) : Option (Fin d) → ℝ
  | none => 1-(1+a)*(p/κ)
  | some i => p/κ/d*(1+a*x i)

def bias (a p κ : ℝ) :=
  (1-p)*log ((1-p)/(1-(1+a)*(p/κ)))+p*log κ

lemma pair_law (hd : 0 < d) (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : ∑ i, x i=d) (ha : 0 ≤ a) (hp : 0 < p) (hp' : p ≤ 1/2)
    (hk : 2 ≤ κ) (hq : (1+a)*(p/κ) ≤ 1/2) :
    (∑ i, Hinge.a d p i)=1 ∧ (∑ i, flagged x a p κ i)=1 ∧
    (∀ i, 0 < Hinge.a d p i ∧ Hinge.a d p i ≤ κ * flagged x a p κ i) ∧
    ∑ i, Hinge.a d p i * log (Hinge.a d p i / flagged x a p κ i) =
      bias a p κ - p*((∑ i, phi a (x i))/d) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hk' : 0 < κ := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · rw [Fintype.sum_option]
    simp [Hinge.a]
    field_simp
    ring
  · rw [Fintype.sum_option]
    simp only [flagged,← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hs]
    field_simp
    ring
  · intro i
    cases i with
    | none =>
      simp only [Hinge.a,flagged]
      exact ⟨by linarith, by nlinarith⟩
    | some i =>
      simp only [Hinge.a,flagged]
      refine ⟨by positivity,?_⟩
      have h : 1 ≤ 1+a*x i := by linarith [mul_nonneg ha (hx i)]
      calc
        _ = κ * (p/κ/d * 1) := by field_simp
        _ ≤ _ := by gcongr
  rw [Fintype.sum_option]
  simp only [Hinge.a,flagged,bias]
  have he (i : Fin d) :
      p/d * log (p/d/(p/κ/d*(1+a*x i))) = p/d*log κ-p/d*phi a (x i) := by
    have hu : 0 < 1+a*x i := by linarith [mul_nonneg ha (hx i)]
    rw [show p/d/(p/κ/d*(1+a*x i))=κ/(1+a*x i) by field_simp,
      log_div hk'.ne' hu.ne',mul_sub]
    rfl
  simp_rw [he]
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  field_simp
  ring

lemma anchor_form (t z : ℝ) (ht : t < 1) (u : Op (Fin d)) :
    ((1-t:ℝ):ℂ) • fixed d (z/(1-t)) + (t:ℂ) • (pad d*u*(pad d)ᴴ) =
    affix ((1-(z+t):ℝ):ℂ) (((z/d:ℝ):ℂ) • (1:Op (Fin d))+(t:ℂ) • u) := by
  have hu : pad d*u*(pad d)ᴴ=affix 0 u := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [Matrix.mul_apply,pad,affix,eq_comm (a:=(0:Fin (d+1)))]
  rw [hu]
  have he : (1-t)*(1-z/(1-t))=1-(z+t) := by
    rw [mul_sub,mul_div_cancel₀ _ (by linarith : 1-t≠0)];ring
  have he' : (1-t)*(z/(1-t)/d)=z/d := by
    rw [← mul_div_assoc,mul_div_cancel₀ _ (by linarith : 1-t≠0)]
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [fixed,affix,Matrix.of_apply,Fin.cases_zero,Fin.cases_succ,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul,mul_zero,add_zero,← mul_assoc,← Complex.ofReal_mul,he,he']


theorem block_pair (hd : 0 < d) (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : ∑ i, x i=d) (ha : 0 ≤ a) (hp : 0 < p) (hp' : p ≤ 1/2)
    (hk : 2 ≤ κ) (hq : (1+a)*(p/κ) ≤ 1/2) (U : Op (Fin d)) (hu : Uᴴ*U=1) :
    let t := a*(p/κ)
    let ω := U*diagR (fun i => x i/d)*Uᴴ
    ∃ A B : DensityMatrix (d+1), A.mat=fixed d p ∧
      B.mat=((1-t:ℝ):ℂ) • fixed d (p/κ/(1-t))+(t:ℂ) • (pad d*ω*(pad d)ᴴ) ∧
      A.mat ≤ (κ:ℂ) • B.mat ∧ entropyD A B=bias a p κ - p*((∑ i, phi a (x i))/d) := by
  intro t ω
  have hu' := mul_eq_one_comm.mp hu
  have hk' : 0 < κ := by linarith
  have ht : t < 1 := by unfold t;linarith [show 0 < p/κ by positivity]
  let V := affix 1 U
  have hv : Vᴴ*V=1 := by rw [affix_star,affix_mul,hu,star_one,one_mul,affix_one]
  obtain ⟨hA,hB,hh,he⟩ := pair_law hd x hx hs ha hp hp' hk hq
  let e := finSuccEquiv d
  obtain ⟨A,B,h₁,h₂,h₃,h₄⟩ := rotated_pair V hv (Hinge.a d p ∘ e) (flagged x a p κ ∘ e)
    ((Equiv.sum_comp e _).trans hA) ((Equiv.sum_comp e _).trans hB) hk' (fun i => hh (e i))
  refine ⟨A,B,?_,?_,h₃,h₄.trans ((Equiv.sum_comp e
    (fun j => Hinge.a d p j * log (Hinge.a d p j / flagged x a p κ j))).trans he)⟩
  · have hd₀ : diagR (fun _ : Fin d => p/d)=((p/d:ℝ):ℂ) • (1:Op (Fin d)) := by
      ext i j; by_cases h : i=j <;> simp [diagR,Matrix.one_apply,diagonal_apply,h]
    unfold V e at h₁
    rw [h₁,affix_diag,affix_star,affix_mul,affix_mul]
    simp [Hinge.a,hd₀,Matrix.mul_smul,Matrix.smul_mul,hu',fixed]
  have heq : diagR (fun i => flagged x a p κ (some i)) =
      ((p/κ/d:ℝ):ℂ) • (1:Op (Fin d)) + (t:ℂ) • diagR (fun i => x i/d) := by
    ext i j
    by_cases h : i=j
    · subst j; simp [flagged,diagR,t];ring
    simp [flagged,diagR,diagonal_apply,Matrix.one_apply,h]
  unfold V e at h₂
  rw [h₂,anchor_form t _ ht,affix_diag,affix_star,affix_mul,affix_mul,heq]
  simp only [flagged,one_mul,star_one,mul_one,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hu',ω]
  rw [show (1+a)*(p/κ)=p/κ+t by unfold t;ring]

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Hybrid
