module
public import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Grover
public import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Padding

/-! Coherent threshold controls, discrete Fourier readout and the shifted joint law
for Lemma 1. We describe a block-diagonal unitary by its blocks indexed by
the time register. The circuit is fixed before the preparation oracle. -/
@[expose] public section
noncomputable section
open Real Finset
open scoped ComplexConjugate
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Grover
open Window
variable {A : Type*} [CStarAlgebra A] {P H Z U : A} {β : ℝ} {M N L q : ℕ}

inductive Schedule : ℕ → (A → ℕ → A) → Prop
  | start : Schedule 0 (fun _ _ => 1)
  | known {k F} (G : ℕ → A) (hg : ∀ i, G i ∈ unitary _) (h : Schedule k F) :
      Schedule k (fun u i => G i * F u i)
  | ask {k F} (h : Schedule k F) : Schedule (k+1) (fun u i => u * F u i)
  | undo {k F} (h : Schedule k F) : Schedule (k+1) (fun u i => star u * F u i)

def steps (Z H U : A) (t j : ℕ) := step (U*Z*star U) H ^ min t j * U

lemma flip_mem (hz : IsStarProjection Z) : flip Z ∈ unitary A :=
  ⟨by rw [flip_star hz,involution hz], by rw [flip_star hz,involution hz]⟩

lemma rotated (hu : U ∈ unitary A) (Z : A) :
    U * flip Z * star U = flip (U*Z*star U) := by
  rw [flip,flip,mul_sub,mul_one,sub_mul,hu.2,mul_smul_comm,smul_mul_assoc]

theorem compile (hz : IsStarProjection Z) (hh : IsStarProjection H) (t : ℕ) :
    ∃ F : A → ℕ → A, Schedule (2*t+1) F ∧
      ∀ U ∈ unitary A, ∀ j, F U j = steps Z H U t j := by
  induction t with
  | zero =>
    refine ⟨_,Schedule.ask (Schedule.start (A:=A)),?_⟩
    intro U hu j
    simp [steps]
  | succ t ih =>
    obtain ⟨F,hF,h⟩ := ih
    let B : ℕ → A := fun j => if t < j then -flip H else 1
    let C : ℕ → A := fun j => if t < j then flip Z else 1
    have hb : ∀ j, B j ∈ unitary A := by
      intro j
      unfold B
      split
      · constructor <;> simp only [star_neg,neg_mul,mul_neg,neg_neg,flip_star hh,involution hh]
      · exact one_mem _
    have hc : ∀ j, C j ∈ unitary A := by
      intro j
      unfold C
      split
      · exact flip_mem hz
      · exact one_mem _
    rw [show 2*(t+1)+1 = 2*t+1+1+1 by omega]
    refine ⟨_,Schedule.ask (Schedule.known C hc (Schedule.undo (Schedule.known B hb hF))),?_⟩
    intro U hu j
    rw [h U hu j]
    by_cases hj : t < j
    · simp only [B,C,if_pos hj,steps,min_eq_left (show t+1 ≤ j by omega),
        min_eq_left hj.le,pow_succ',step]
      rw [← mul_assoc,← mul_assoc,rotated hu]
      simp only [mul_assoc]
    · simp only [B,C,if_neg hj,steps,min_eq_right (show j ≤ t+1 by omega),
        min_eq_right (le_of_not_gt hj),one_mul,← mul_assoc,hu.2]

def grid (N j : ℕ) : ℝ := 2*π*j/N
def wave (N j i : ℕ) : ℂ := z (grid N j)^i

theorem fourier (hn : 0 < N) {a b : ℕ} (ha : a < N) (hb : b < N) :
    ∑ j ∈ range N, wave N j a * conj (wave N j b) = if a=b then (N:ℂ) else 0 := by
  let w := z (2*π/N)
  have hw : IsPrimitiveRoot w N := by
    have eq : w = Complex.exp (2*π*Complex.I/N) := by
      unfold w z
      push_cast
      congr 1
      ring
    rw [eq]
    exact Complex.isPrimitiveRoot_exp N hn.ne'
  have hu : star w * w = 1 := by rw [mul_comm]; exact norm _
  have hg (j : ℕ) : z (grid N j) = w^j := by
    unfold grid w z
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  simp only [wave,hg]
  exact Padding.phase_sum hw hu ha hb

def prob (N M : ℕ) (b : ℕ → ℝ) (φ α : ℝ) (j : ℕ) :=
  weight M b ((grid N j-α)-φ)/N/energy M b

theorem normalized (hn : 0 < N) (hm : M ≤ N) (b : ℕ → ℝ) (he : 0 < energy M b)
    (φ α : ℝ) : ∑ j ∈ range N, prob N M b φ α j = 1 := by
  have parseval : ∑ j ∈ range N, weight M b ((grid N j-α)-φ) = N*energy M b := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
    have ex (j : ℕ) : ((weight M b ((grid N j-α)-φ)):ℂ) =
        ∑ a ∈ range M, ∑ c ∈ range M, (conj (coeff b (-α-φ) a) * coeff b (-α-φ) c) *
          (wave N j c * conj (wave N j a)) := by
      rw [show grid N j-α-φ = (-α-φ)+grid N j by ring,correlation]
      exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by rw [wave,wave,mul_comm (z _^c)]
    simp_rw [ex]
    rw [sum_comm,energy,Complex.ofReal_sum,Finset.mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [sum_comm]
    simp_rw [← Finset.mul_sum]
    have ha' := (mem_range.mp ha).trans_le hm
    rw [sum_eq_single_of_mem a ha]
    · rw [fourier hn ha' ha',if_pos rfl,coeff,map_mul,Complex.conj_ofReal,
        Complex.ofReal_pow]
      have heq : conj (z (-α-φ)^a)*z (-α-φ)^a = 1 := by
        rw [mul_comm,map_pow,← mul_pow,norm,one_pow]
      linear_combination (N:ℂ)*(b a:ℂ)^2 * heq
    · intro c hc hca
      rw [fourier hn ((mem_range.mp hc).trans_le hm) ha',if_neg hca,mul_zero]
  simp only [prob,← Finset.sum_div,parseval]
  field_simp


def readout (M N : ℕ) (b : ℕ → ℝ) (φ : ℝ) (j : ℕ) (F : ℕ → A) :=
  ∑ i ∈ range M, (conj (wave N j i) * coeff b φ i) • F i

def pmf (N M : ℕ) (b : ℕ → ℝ) (φ β : ℝ) (j : ℕ) :=
  (prob N M b φ β j + prob N M b φ (-β) j)/2

theorem law (hn : 0 < N) (hm : M ≤ N) (b : ℕ → ℝ) (he : 0 < energy M b)
    (φ β : ℝ) : (∀ j, 0 ≤ pmf N M b φ β j) ∧ ∑ j ∈ range N, pmf N M b φ β j = 1 := by
  constructor
  · intro j; unfold pmf prob weight; positivity
  simp only [pmf,← Finset.sum_div,sum_add_distrib,normalized hn hm b he]
  norm_num

lemma assembled (U Z H : A) (N M : ℕ) (b : ℕ → ℝ) (φ : ℝ) (j : ℕ) :
    readout M N b φ j (steps Z H U (M-1)) =
      branch (step (U*Z*star U) H) M b (φ-grid N j) * U := by
  rw [readout,branch,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have h : z (φ-grid N j) = z φ * conj (z (grid N j)) := by
    rw [← z_neg,sub_eq_add_neg]
    simp [z,mul_add,Complex.exp_add]
  rw [steps,min_eq_right (show i ≤ M-1 by omega),smul_mul_assoc,h,mul_pow,wave,map_pow,coeff]
  congr 1
  ring

lemma transport (hu : U ∈ unitary A) (hz : IsStarProjection Z) :
    IsStarProjection (U*Z*star U) := by
  constructor
  · show U * Z * star U * (U * Z * star U) = _
    rw [mul_assoc (U*Z),← mul_assoc (star U),← mul_assoc (star U),hu.1,one_mul,
      ← mul_assoc,mul_assoc U,hz.isIdempotentElem.eq]
  · show star (U*Z*star U) = _
    rw [star_mul,star_star,star_mul,hz.isSelfAdjoint.star_eq,mul_assoc]

/-- The numerator of each physical effect on the initial subspace.
The window and the Fourier matrix have squared norms energy and N respectively. -/
theorem experiment (hz : IsStarProjection Z) (hh : IsStarProjection H)
    (hm : 0 < M) (hn : 0 < N) (b : ℕ → ℝ) (he : 0 < energy M b) :
    ∃ k ≤ 4*M, ∃ F : A → ℕ → A, Schedule k F ∧
      ∀ U ∈ unitary A, ∀ β : ℝ, let P := U*Z*star U
        P*H*P=((1-cos β:ℂ)/2) • P → ∀ φ j,
          let B := readout M N b φ j (F U)
          Z * star B * B * Z = ((↑(pmf N M b φ β j * N * energy M b):ℂ)) • Z := by
  obtain ⟨F,hF,h⟩ := compile hz hh (M-1)
  refine ⟨_,by show 2*(M-1)+1 ≤ 4*M; omega,F,hF,?_⟩
  intro U hu β P ha φ j B
  let W := branch (step P H) M b (φ-grid N j)
  have hb : B = W * U := by
    unfold B
    rw [funext (h U hu),assembled]
  have hL : star U * P = Z * star U := by unfold P; rw [← mul_assoc,← mul_assoc,hu.1,one_mul]
  have hR : P * U = U * Z := by unfold P; rw [mul_assoc,hu.1,mul_one]
  have heq : (weight M b (φ-grid N j+β)+weight M b (φ-grid N j-β))/2 =
      pmf N M b φ β j * N * energy M b := by
    rw [show φ-grid N j+β = -((grid N j-β)-φ) by ring,
        show φ-grid N j-β = -((grid N j- -β)-φ) by ring,even_weight,even_weight]
    unfold pmf prob
    field_simp
  have ha' := branch_law (transport hu hz) hh ha M b (φ-grid N j)
  rw [heq] at ha'
  calc
    _ = star U * (P * star W * W * P) * U := by
      rw [hb,star_mul,← mul_assoc Z (star U),← hL]
      simp only [mul_assoc,hR]
    _ = _ := by
      unfold W P
      rw [ha',mul_smul_comm,smul_mul_assoc,← mul_assoc,← mul_assoc,hu.1,one_mul,
        mul_assoc Z,hu.1,mul_one]

/-- Integrating a periodic observable against one signed phase branch.
This uses the uniform shift density 1/(2π). -/
theorem shifted_law (hn : 0 < N) (M : ℕ) (b : ℕ → ℝ) (α : ℝ) (f : ℝ → ℝ)
    (hf : Function.Periodic f (2*π)) :
    (∑ j ∈ range N, (∫ φ in (0:ℝ)..2*π,
        f ((grid N j-α)-φ) * prob N M b φ α j))/(2*π) =
      (∫ x in -π..π, f x * weight M b x)/(2*π*energy M b) := by
  simp only [prob,grid,← mul_div_assoc,intervalIntegral.integral_div,← Finset.sum_div]
  have h := shifted hn α M b f hf
  simp only [intervalIntegral.integral_div,← Finset.sum_div] at h
  rw [h]
  ring

theorem signed_mean (hn : 0 < N) (M : ℕ) (b : ℕ → ℝ) (α : ℝ)
    (he : 0 < energy M b) (hc : 0 < C M b) :
    (∑ j ∈ range N, (∫ φ in (0:ℝ)..2*π,
        estimate M b (grid N j-φ) * prob N M b φ α j))/(2*π) = (1-cos α)/2 := by
  have h : Function.Periodic (fun x => estimate M b (α+x)) (2*π) := by
    intro x
    simp only [estimate,← add_assoc,cos_add_two_pi]
  have hm := shifted_law hn M b α _ h
  simp only [show ∀ j φ, α + (grid N j - α - φ) = grid N j - φ from fun j φ => by ring,
    unbiased M b α hc] at hm
  rw [hm,mul_div_cancel_right₀ _ (by positivity)]

theorem joint_mean (hn : 0 < N) (M : ℕ) (b : ℕ → ℝ) (β : ℝ)
    (he : 0 < energy M b) (hc : 0 < C M b) :
    (∑ j ∈ range N, (∫ φ in (0:ℝ)..2*π,
        estimate M b (grid N j-φ) * pmf N M b φ β j))/(2*π) = (1-cos β)/2 := by
  have hi (α : ℝ) (j : ℕ) : IntervalIntegrable
      (fun φ => estimate M b (grid N j-φ) * prob N M b φ α j)
      MeasureTheory.volume 0 (2*π) := by
    apply Continuous.intervalIntegrable
    unfold estimate prob weight poly z
    fun_prop
  have hj (j : ℕ) :
      (∫ φ in (0:ℝ)..2*π, estimate M b (grid N j-φ) * pmf N M b φ β j) =
      ((∫ φ in (0:ℝ)..2*π, estimate M b (grid N j-φ) * prob N M b φ β j) +
       (∫ φ in (0:ℝ)..2*π, estimate M b (grid N j-φ) * prob N M b φ (-β) j))/2 := by
    simp only [pmf,← mul_div_assoc,mul_add]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add (hi β j) (hi (-β) j)]
  simp_rw [hj]
  rw [← Finset.sum_div,sum_add_distrib,div_right_comm,add_div,
    signed_mean hn M b β he hc,signed_mean hn M b (-β) he hc,cos_neg]
  ring

theorem bad_mass (hl : 70 ≤ L) (hq : 2 ≤ q) :
    let w := weight (size L q) (boxes L q)
    ((∫ x in -π..-width L, w x) + (∫ x in width L..π, w x)) /
      (2*π*energy (size L q) (boxes L q)) ≤ exp (-(2*q)) := by
  intro w
  have h := intervalIntegral.integral_comp_neg (a:=width L) (b:=π) w
  have hev (x : ℝ) : w (-x) = w x := even_weight _ _ _
  simp_rw [hev] at h
  have he : 0 < energy (size L q) (boxes L q) := energy_pos (by omega) (by omega)
  rw [← h,div_le_iff₀ (by positivity)]
  unfold w
  linarith [width_tail hl hq]

open CStarRing

/-- Coherent one-step OAA for Theorem 4(a). The good subspace P need
not be one-dimensional. The identity keeps the complex phase. -/
theorem amplify (hu : U ∈ unitary A) (hp : IsStarProjection P)
    {α : ℂ} (hc : P*U*P = α • P) :
    -(U*flip P*star U*flip P*U)*P =
      (2*α) • P + (1-4*α*conj α) • (U*P) := by
  have hi := congrArg star hc
  rw [star_mul,star_mul,hp.isSelfAdjoint.star_eq,← mul_assoc,star_smul,Complex.star_def,hp.isSelfAdjoint.star_eq] at hi
  have h₁ : P*(U*P) = α • P := by rw [← mul_assoc,hc]
  have h₂ : U*flip P*star U = (2:ℂ) • (U*P*star U)-1 := by
    rw [flip,mul_sub,mul_one,sub_mul,hu.2,mul_smul_comm,smul_mul_assoc]
  have h₃ : flip P*(U*P) = (2*α) • P-U*P := by
    rw [flip,sub_mul,one_mul,smul_mul_assoc,h₁,smul_smul]
  have h₄ : U*P*star U*P = conj α • (U*P) := by
    rw [mul_assoc,mul_assoc U P,← mul_assoc P,hi,mul_smul_comm]
  have h₅ : U*P*star U*(U*P) = U*P := by
    rw [← mul_assoc,mul_assoc (U*P),hu.1,mul_one,mul_assoc,hp.isIdempotentElem.eq]
  rw [neg_mul,h₂,mul_assoc,mul_assoc,h₃,sub_mul,one_mul,smul_mul_assoc,
    mul_sub,mul_smul_comm,h₄,h₅]
  module

theorem amplification_error [Nontrivial A] (hu : U ∈ unitary A) (hp : IsStarProjection P)
    {α z : ℂ} {ε : ℝ} (hc : P*U*P = α • P) (hz : ‖z‖=1)
    (he : ‖α-z/2‖ ≤ ε) (he' : ε ≤ 1/8) :
    ‖-(U*flip P*star U*flip P*U)*P-z • P‖ ≤ 8*ε := by
  have hε := (norm_nonneg _).trans he
  have heq : ‖z/2‖ = 1/2 := by rw [norm_div,hz,Complex.norm_two]
  have hs := abs_norm_sub_norm_le α (z/2)
  rw [heq] at hs
  have hr := abs_le.mp (hs.trans he)
  have ha : ‖1-4*α*conj α‖ ≤ 9/2*ε := by
    rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      show (1:ℂ)-4*↑(‖α‖^2) = Complex.ofReal (1-4*‖α‖^2) by push_cast; ring,
      Complex.norm_real,Real.norm_eq_abs]
    have ht := mul_le_mul_of_nonneg_right (hs.trans he)
      (show 0 ≤ ‖α‖+1/2 by positivity)
    rw [show 1-4*‖α‖^2 = -(4*(‖α‖-1/2)*(‖α‖+1/2)) by ring,
      abs_neg,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),
      abs_of_nonneg (by positivity : 0 ≤ ‖α‖+1/2)]
    nlinarith only [ht,mul_le_mul_of_nonneg_left (show ‖α‖+1/2 ≤ 9/8 by linarith [hr.2]) hε]
  have hb : ‖2*α-z‖ ≤ 2*ε := by
    rw [show 2*α-z = 2*(α-z/2) by ring,norm_mul,Complex.norm_two]
    linarith
  have hu' : ‖U*P‖ ≤ 1 :=
    (norm_mul_le _ _).trans (by rw [norm_of_mem_unitary hu,one_mul]; exact hp.norm_le)
  rw [amplify hu hp hc,add_sub_right_comm,← sub_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul]
  linarith only [mul_le_mul hb hp.norm_le (norm_nonneg _) (by positivity),
    mul_le_mul ha hu' (norm_nonneg _) (by positivity),hε]
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Grover
end
