module
public import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Twirl
public import Mathlib.Data.Fintype.Perm

/-! The Haar overlap moments in Theorem 6(b). A twirled tensor power
commutes with all matrix powers. Diagonal matrices separate histograms,
and a histogram class has at most m! words. This gives the needed bound
directly without invoking the density of an individual entry. -/

@[expose] public section
noncomputable section
open Matrix Finset MeasureTheory
open scoped Matrix ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Orbit
open Recovery

variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] {m : ℕ}
def count (u : Hist m E) (i : E) := Fintype.card {k // u k=i}
def classOf (u : Hist m E) := univ.filter fun v : Hist m E => count v=count u

lemma perm (u v : Hist m E) (h : count u=count v) :
    ∃ σ : Equiv.Perm (Fin m), v ∘ σ = u := by
  let e (i : E) : {k // u k=i} ≃ {k // v k=i} :=
    Fintype.equivOfCardEq (congrFun h i)
  exact ⟨Equiv.ofFiberEquiv e,funext (Equiv.ofFiberEquiv_map e)⟩

lemma count_bound (u : Hist m E) : (classOf u).card ≤ m.factorial := by
  let f : Equiv.Perm (Fin m) → Hist m E := fun σ => u ∘ σ
  have h : classOf u ⊆ univ.image f := by
    intro v hv
    obtain ⟨σ,hσ⟩ := perm v u (mem_filter.mp hv).2
    exact mem_image.mpr ⟨σ,mem_univ _,hσ⟩
  exact ((card_le_card h).trans card_image_le).trans_eq (by simp [Fintype.card_perm])

lemma tensor_diag (t : E → ℂ) :
    power m (diagonal t) = diagonal (fun u => ∏ i, t (u i)) := by
  ext u v
  by_cases h : u=v
  · subst v; simp [power]
  rw [diagonal_apply,if_neg h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (by simp [hi])

lemma separated (i : E) (u : Hist m E) :
    ∏ j, (if u j=i then (2:ℂ) else 1) = 2^count u i := by
  let f := fun j : E => if j=i then (2:ℂ) else 1
  change ∏ j, f (u j) = _
  rw [← Fintype.prod_fiberwise' u f]
  rw [prod_eq_single i]
  · simp [f,count]
  · intro j _ hj
    simp [f,hj]
  simp

def invariant (A : Op (Hist m E)) := ∀ Y : Op E, A*power m Y=power m Y*A
def symmetric (A : Op (Hist m E)) := ∀ (u v : Hist m E) (σ : Equiv.Perm (Fin m)),
  A u (v ∘ σ) = A u v

lemma unequal {A : Op (Hist m E)} (h : invariant A) (u v : Hist m E)
    (hh : count u ≠ count v) : A u v = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hh
  have he := h (diagonal fun k => if k=i then (2:ℂ) else 1)
  rw [tensor_diag] at he
  have hf := congrFun (congrFun he u) v
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,separated] at hf
  have hn : (2:ℂ)^count v i ≠ 2^count u i := by
    intro hz
    have ht := congrArg Complex.re hz
    have hb : (2:ℝ)^count v i = 2^count u i := by
      exact_mod_cast hz
    exact hi ((pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective hb.symm)
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hn)
  rw [mul_sub,hf,mul_comm (A u v),sub_self]

lemma row_identity {A : Op (Hist m E)} (h : invariant A) (hs : symmetric A)
    (u : Hist m E) :
    (∑ v, A u v) = ((classOf u).card:ℂ) * A u u := by
  calc
    _ = ∑ v ∈ classOf u, A u v := by
      symm
      apply sum_subset (subset_univ _)
      intro v _ hv
      exact unequal h u v (fun he => hv (mem_filter.mpr ⟨mem_univ _,he.symm⟩))
    _ = ∑ _ ∈ classOf u, A u u := by
      apply sum_congr rfl
      intro v hv
      obtain ⟨σ,hσ⟩ := perm v u (mem_filter.mp hv).2
      rw [← hσ,hs]
    _ = _ := by simp

lemma row_common {A : Op (Hist m E)} (h : invariant A) (u v : Hist m E) :
    ∑ i, A u i = ∑ i, A i v := by
  have ht := congrFun (congrFun (h (of fun _ _ => (1:ℂ))) u) v
  simpa [power,Matrix.mul_apply] using ht

lemma row_bound {A : Op (Hist m E)} (h : invariant A) (hs : symmetric A)
    (hn : A.trace = 1) (hpos : ∀ i, 0 ≤ (A i i).re) (u : Hist m E) :
    (Fintype.card E:ℝ)^m * (∑ i, A u i).re ≤ m.factorial := by
  have ht : (∑ i, A i i).re = 1 := congrArg Complex.re hn
  rw [Complex.re_sum] at ht
  calc
    _ = ∑ i : Hist m E, (∑ j, A i j).re := by
      simp_rw [fun i => row_common h i u]
      simp [Hist]
    _ ≤ ∑ i : Hist m E, (m.factorial:ℝ)*(A i i).re := by
      refine sum_le_sum fun i _ => ?_
      rw [row_identity h hs]
      simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast count_bound i) (hpos i)
    _ = _ := by rw [← mul_sum,ht,mul_one]

def mon (x : E → ℂ) (u : Hist m E) := ∏ i, x (u i)
lemma eigen {A : Op (Hist m E)} (h : invariant A) (u : Hist m E) (x : E → ℂ) :
    A *ᵥ mon x = (∑ j, A u j) • mon x := by
  funext i
  have ht := congrFun (congrFun (h (of fun k _ => x k)) i) u
  rw [row_common h u u]
  simpa [power,Matrix.mul_apply,mon,mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul,mul_comm] using ht

attribute [local instance] Recovery.compact_unitaries Recovery.group_measurable Recovery.group_borel
def scalar (m : ℕ) : Hist m Unit := fun _ => ()

def collapse (m : ℕ) (X : Matrix Unit E ℂ) : Op (Hist m E) :=
  Matrix.of fun u v => twirl m X (u,scalar m) (v,scalar m)

lemma collapse_inv (m : ℕ) (X : Matrix Unit E ℂ) : invariant (collapse m X) := by
  intro Y
  have he := power_extend (A:=twirl m X) (fun U hu => twirl_commutes m X ⟨U,hu⟩) Yᵀ
  ext u v
  have h := congrFun (congrFun he (u,scalar m)) (v,scalar m)
  simpa [Matrix.mul_apply,R,Fintype.sum_prod_type,power,collapse,scalar,Matrix.one_apply,
    Subsingleton.elim (α:=Hist m Unit) _ (fun _ => ())] using h

lemma collapse_trace (m : ℕ) (X : Matrix Unit E ℂ) (hx : X*Xᴴ=1) :
    (collapse m X).trace=1 := by
  have h := twirl_marg m X
  rw [hx,power_one] at h
  exact (congrFun (congrFun h (scalar m)) (scalar m)).trans (Matrix.one_apply_eq _)

def random (X : Matrix Unit E ℂ) (u : GroupE E) : E → ℂ :=
  fun i => (X*(u⁻¹).val) () i

lemma collapse_entry (m : ℕ) (X : Matrix Unit E ℂ) (u v : Hist m E) :
    collapse m X u v =
    ∫ g, mon (random X g) u * star (mon (random X g) v) ∂uniform E := by
  let l : Space m Unit E →ₗ[ℝ] ℂ :=
    {toFun := fun A => A (u,scalar m) (v,scalar m)
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl}
  exact (l.toContinuousLinearMap.integral_comp_comm (sample_int m X)).symm

lemma collapse_pos (m : ℕ) (X : Matrix Unit E ℂ) (u : Hist m E) :
    0 ≤ (collapse m X u u).re := by
  rw [collapse_entry]
  have h : 0 ≤ ∫ g, mon (random X g) u * star (mon (random X g) u) ∂uniform E :=
    integral_nonneg (fun _ => mul_star_self_nonneg _)
  exact h.1

lemma collapse_sym (m : ℕ) (X : Matrix Unit E ℂ) : symmetric (collapse m X) := by
  intro u v σ
  rw [collapse_entry,collapse_entry]
  have he (g : GroupE E) : mon (random X g) (v ∘ σ) = mon (random X g) v :=
    Equiv.prod_comp σ (fun i => random X g (v i))
  simp_rw [he]

lemma tensor_dot (m : ℕ) (x y : E → ℂ) :
    star (mon x : Hist m E → ℂ) ⬝ᵥ mon y = (star x ⬝ᵥ y)^m := by
  unfold dotProduct
  rw [show (∑ i, star x i * y i)^m =
    ∏ _ : Fin m, (∑ i, star x i * y i) by simp, Fintype.prod_sum]
  simp [mon,prod_mul_distrib]

def pair (w : E → ℂ) : Space m Unit E →ₗ[ℝ] ℂ where
  toFun A := ∑ u, ∑ v, star (mon w u) * A (u,scalar m) (v,scalar m) * mon w v
  map_add' A B := by simp [mul_add,add_mul,sum_add_distrib]
  map_smul' r A := by
    simp [smul_sum,mul_comm,mul_left_comm,mul_assoc]

lemma pair_sample (m : ℕ) (X : Matrix Unit E ℂ) (w : E → ℂ) (u : GroupE E) :
    pair w (sample m X u) = ((star w ⬝ᵥ random X u) * star (star w ⬝ᵥ random X u))^m := by
  have he : star (star w ⬝ᵥ random X u) = star (random X u) ⬝ᵥ w := by
    simp [dotProduct,star_sum,mul_comm]
  rw [he,mul_pow,← tensor_dot,← tensor_dot]
  unfold dotProduct
  rw [sum_mul]
  simp only [pair,LinearMap.coe_mk,AddHom.coe_mk,sample,Recovery.pure,vecMulVec_apply,vec,power,of_apply,
    Pi.star_apply,mon,random,scalar,Finset.mul_sum,mul_assoc]

theorem haar_moment (m : ℕ) (X : Matrix Unit E ℂ) (hx : X*Xᴴ=1)
    (w : E → ℂ) (hw : star w ⬝ᵥ w = 1) :
    (Fintype.card E:ℝ)^m *
      (∫ u, ((star w ⬝ᵥ random X u) * star (star w ⬝ᵥ random X u))^m ∂uniform E).re
      ≤ m.factorial := by
  let u : Hist m E := fun _ => Classical.arbitrary E
  have h := row_bound (collapse_inv m X) (collapse_sym m X) (collapse_trace m X hx)
    (collapse_pos m X) u
  simp_rw [← pair_sample]
  have hi : (∫ g, pair w (sample m X g) ∂uniform E) = pair w (twirl m X) :=
    (pair w).toContinuousLinearMap.integral_comp_comm (sample_int m X)
  rw [hi]
  have hdot : pair w (twirl m X) =
      star (mon w) ⬝ᵥ ((collapse m X) *ᵥ mon w) := by
    simp [pair,collapse,mulVec,dotProduct,Finset.mul_sum,mul_assoc]
  change (Fintype.card E:ℝ)^m * (pair w (twirl m X)).re ≤ m.factorial
  rw [hdot,eigen (collapse_inv m X) u,dotProduct_smul,tensor_dot,hw,one_pow,smul_eq_mul,mul_one]
  exact h

def Z (X : Matrix Unit E ℂ) (w : E → ℂ) (g : GroupE E) : ℝ :=
  (Fintype.card E:ℝ) * ‖star w ⬝ᵥ random X g‖^2

lemma z_cont (X : Matrix Unit E ℂ) (w : E → ℂ) : Continuous (Z X w) := by
  have hc : Continuous fun u : GroupE E => X*(u⁻¹).val :=
    continuous_const.matrix_mul (continuous_subtype_val.comp continuous_inv)
  unfold Z dotProduct random
  exact continuous_const.mul ((continuous_finsetSum _ fun i _ =>
    continuous_const.mul (hc.matrix_elem () i)).norm.pow _)

lemma z_moment (m : ℕ) (X : Matrix Unit E ℂ) (hx : X*Xᴴ=1)
    (w : E → ℂ) (hw : star w ⬝ᵥ w = 1) :
    (∫ u, (Z X w u)^m ∂uniform E) ≤ m.factorial := by
  have h := haar_moment m X hx w hw
  have he (u : GroupE E) :
      ((star w ⬝ᵥ random X u) * star (star w ⬝ᵥ random X u))^m =
      (((‖star w ⬝ᵥ random X u‖^2)^m:ℝ):ℂ) := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]; push_cast; rfl
  simp_rw [he] at h
  rw [integral_complex_ofReal,Complex.ofReal_re] at h
  simp only [Z,mul_pow,integral_const_mul]
  exact h

theorem centered (m : ℕ) (X : Matrix Unit E ℂ) (hx : X*Xᴴ=1)
    (w : E → ℂ) (hw : star w ⬝ᵥ w = 1) :
    |∫ u, (Z X w u-1)^m ∂uniform E| ≤ 2*m.factorial := by
  have hc := z_cont X w
  have hi : Integrable (fun g => Z X w g ^ m) (uniform E) := (hc.pow m).integrable_of_hasCompactSupport (μ:=uniform E)
    (HasCompactSupport.of_compactSpace _)
  have hi' : Integrable (fun g => (Z X w g-1)^m) (uniform E) := ((hc.sub (continuous_const (y:=(1:ℝ)))).pow m).integrable_of_hasCompactSupport (μ:=uniform E)
    (HasCompactSupport.of_compactSpace _)
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono hi'.norm (hi.add (integrable_const 1)) ?_).trans
  · simp only [Pi.add_apply]
    rw [integral_add hi (integrable_const 1)]
    simp only [integral_const,probReal_univ,one_smul]
    have ht : (1:ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
    linarith [z_moment m X hx w hw]
  intro g
  have hn : 0 ≤ Z X w g := by unfold Z; positivity
  simp only [Pi.add_apply,Pi.pow_apply,Pi.sub_apply,norm_pow,Real.norm_eq_abs]
  rcases le_total 1 (Z X w g) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith : Z X w g-1 ≤ Z X w g) m).trans
      (le_add_of_nonneg_right zero_le_one)
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  exact (pow_le_one₀ (by linarith) (by linarith)).trans (le_add_of_nonneg_left (by positivity))

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Orbit
end
