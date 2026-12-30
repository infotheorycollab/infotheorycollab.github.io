import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Tensor

/-! Identify the quadratic form on arbitrary functions with the finite
conditional-expectation operator, including tangent vectors not normalized
to be likelihood ratios. -/
noncomputable section
open InfoTheory.Bridge
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Tensor

variable {A B : Type*} [Fintype A] [Fintype B] {n : ℕ}

open scoped Classical in
def conditional (P : ProbDist A) (f : A → ℝ) (v : A → B) (b : B) :=
  (∑ a, if v a = b then P.pmf a * f a else 0) / (P.map v).pmf b

theorem conditional_dot (P : ProbDist A) (f : A → ℝ) (v : A → B)
    (hp : full (P.map v)) (g : B → ℝ) :
    dot (P.map v) (conditional P f v) g = dot P f (g ∘ v) := by
  classical
  have he (b : B) : (P.map v).pmf b * conditional P f v b =
      ∑ a, if v a = b then P.pmf a * f a else 0 := mul_div_cancel₀ _ (hp b).ne'
  simp only [dot, ← mul_assoc, he, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem energy_conditional (P : ProbDist A) (f : (Fin n → A) → ℝ) (v : A → Bool)
    (hv : full (P.map v)) :
    energy P (standard P v) f =
    dot (iidDist P n) f (conditional (iidDist P n) f (coord v) ∘ coord v) := by
  have hp : full ((iidDist P n).map (coord v)) := by rw [product_map];exact product_full hv
  rw [← conditional_dot _ _ _ hp, product_map,parseval hv]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hc := conditional_dot (iidDist P n) f (coord v) hp
    (mode (std ((P.map v).pmf true)) s)
  rw [product_map] at hc
  rw [hc]
  rfl

def op (P : ProbDist Pair) (f : Block n → ℝ) (w : Block n) :=
  f w + conditional (iidDist P n) f (coord either) (coord either w) -
    conditional (iidDist P n) f (coord left) (coord left w) -
    conditional (iidDist P n) f (coord right) (coord right w)

variable {D p : ℝ}

theorem hessian_operator (h : Slice D p) (f : Block n → ℝ) :
    hessian h.law f = dot (iidDist h.law n) f (op h.law f) := by
  rw [hessian,energy_conditional _ _ _ h.either_full,energy_conditional _ _ _ h.left_full,
      energy_conditional _ _ _ h.right_full]
  simp only [dot,op,Function.comp_apply,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem rayleigh (h : Slice D p) {f : Block n → ℝ} (hf : tangent h.law f) :
    lower D p n * dot (iidDist h.law n) f f ≤ dot (iidDist h.law n) f (op h.law f) := by
  rw [← hessian_operator]
  exact spectral_gap h hf

theorem positive_definite (h : Slice D p) {f : Block n → ℝ} (hf : tangent h.law f)
    (hne : f ≠ 0) : 0 < dot (iidDist h.law n) f (op h.law f) := by
  have hv : 0 < dot (iidDist h.law n) f f :=
    (dot_nonneg _ _).lt_of_ne fun hz => hne (norm2_zero (product_full h.law_full) hz.symm)
  exact (mul_pos (lower_pos h n) hv).trans_le (rayleigh h hf)

theorem nontrivial (h : Slice D p) (hn : 2 ≤ n) :
    ∃ f : Block n → ℝ, tangent h.law f ∧ dot (iidDist h.law n) f f = 1 := by
  let a := standard h.law left
  let s : Finset (Fin n) := Finset.univ
  let f := mode a s
  have hs : s.card = n := by simp [s]
  have he : s ≠ ∅ := by intro h₀;rw [h₀,Finset.card_empty] at hs;omega
  have hm := orth_mode h.law a a h.frame.ma h.frame.ma h.frame.aa s
  have hh : dot (iidDist h.law n) f f = 1 := by simpa [f] using hm s
  have hm₀ : ∑ w, (iidDist h.law n).pmf w * f w = 0 := by
    simpa [dot,mode,f,he] using hm ∅
  refine ⟨f,⟨hm₀,?_⟩,hh⟩
  intro i g
  let m := ∑ b, h.law.pmf b * g b
  let v b := g b - m
  have hz : centered h.law v := by
    rw [centered]
    simp only [v,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,h.law.sum_one,one_mul]
    exact sub_self _
  have hi : s ≠ {i} := by intro e; rw [e, Finset.card_singleton] at hs; omega
  have ht := orth_mode h.law a v h.frame.ma hz (r := dot h.law a v) rfl s {i}
  rw [if_neg hi] at ht
  have ht' : dot (iidDist h.law n) f (fun w => g (w i)-m) = 0 := by
    simpa [dot,mode,f,v] using ht
  simp only [dot,mul_sub,Finset.sum_sub_distrib] at ht'
  have hc : (∑ w, (iidDist h.law n).pmf w * (f w*m)) = 0 := by
    simp only [← mul_assoc,← Finset.sum_mul,hm₀,zero_mul]
  rw [hc,sub_zero] at ht'
  exact ht'

run_cmd do
  for result in [``conditional_dot, ``hessian_operator, ``rayleigh, ``positive_definite, ``nontrivial] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Tensor
