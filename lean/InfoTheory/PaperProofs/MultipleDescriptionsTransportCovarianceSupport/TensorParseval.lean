import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.TensorLaw

/-! Reconstruction by binary product modes and Parseval for projected perturbations. -/
noncomputable section
open InfoTheory.Bridge Real
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Tensor

variable {n : ℕ}

def bit (b : Bool) : ℝ := if b then 1 else 0
def scale (p : ℝ) := Real.sqrt (p*(1-p))
def std (p : ℝ) (b : Bool) := (bit b - p) / scale p

theorem scale_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1) : 0 < scale p :=
  Real.sqrt_pos.mpr (mul_pos hp (sub_pos.mpr hp'))

theorem scale_sq {p : ℝ} (hp : 0 < p) (hp' : p < 1) : scale p ^ 2 = p*(1-p) :=
  Real.sq_sqrt (mul_pos hp (sub_pos.mpr hp')).le

theorem binary_kernel {P : ProbDist Bool} (h : full P) (a b : Bool) :
    P.pmf a * (1 + std (P.pmf true) a * std (P.pmf true) b) = if a = b then 1 else 0 := by
  have he := P.sum_one
  rw [Fintype.sum_bool] at he
  have ht := h true
  have hf := h false
  have hx : P.pmf true < 1 := by linarith
  have hy : 0 < 1 - P.pmf true := by linarith
  rw [std, std, div_mul_div_comm, ← sq, scale_sq ht hx]
  cases a <;> cases b <;>
    simp [bit,show P.pmf false = 1-P.pmf true by linarith] <;> field_simp <;> ring_nf <;> simp

theorem kernel {P : ProbDist Bool} (h : full P) (w z : Fin n → Bool) :
    (iidDist P n).pmf w *
      (∑ s : Finset (Fin n), mode (std (P.pmf true)) s w * mode (std (P.pmf true)) s z) =
      if w = z then 1 else 0 := by
  classical
  let f i := std (P.pmf true) (w i) * std (P.pmf true) (z i)
  have he : Finset.univ.powerset = (Finset.univ : Finset (Finset (Fin n))) := by ext; simp
  have hv := Finset.prod_one_add (f := f) Finset.univ
  rw [he] at hv
  simp only [mode, ← Finset.prod_mul_distrib, iidDist]
  rw [← hv, ← Finset.prod_mul_distrib]
  simp only [f, binary_kernel h]
  split
  · rename_i e
    subst z; simp
  · rename_i e
    obtain ⟨i,hi⟩ := not_forall.mp (mt funext e)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem reconstruct {P : ProbDist Bool} (h : full P) (f : (Fin n → Bool) → ℝ)
    (z : Fin n → Bool) :
    ∑ s, dot (iidDist P n) f (mode (std (P.pmf true)) s) * mode (std (P.pmf true)) s z = f z := by
  classical
  let a := std (P.pmf true)
  simp only [dot, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ w, f w * ((iidDist P n).pmf w *
        (∑ s : Finset (Fin n), mode a s w * mode a s z)) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [Finset.mul_sum,a]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by simp [a,kernel h]

theorem parseval {P : ProbDist Bool} (h : full P) (f : (Fin n → Bool) → ℝ) :
    dot (iidDist P n) f f = energy P (std (P.pmf true)) f := by
  let v (s : Finset (Fin n)) := mode (std (P.pmf true)) s
  let g s w := dot (iidDist P n) f (v s) * v s w
  have he : (fun w => ∑ s, g s w) = f := funext (reconstruct h f)
  calc
    _ = dot (iidDist P n) f (fun w => ∑ s, g s w) := by rw [he]
    _ = _ := by
      rw [dot_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      change _ = dot (iidDist P n) f (v s) ^ 2
      rw [sq]
      let d := dot (iidDist P n) f (v s)
      change dot _ _ (fun w => d * v s w) = d * dot (iidDist P n) f (v s)
      rw [dot, dot, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => by ring

variable {A : Type*} [Fintype A]

def standard (P : ProbDist A) (v : A → Bool) := std ((P.map v).pmf true) ∘ v

theorem projection_energy {P : ProbDist A} (hp : full P) (Q : ProbDist (Fin n → A))
    (v : A → Bool) (hv : full (P.map v)) :
    let U := iidDist (P.map v) n
    let g := shift U (Q.map (coord v))
    dot U g g = energy P (standard P v) (shift (iidDist P n) Q) := by
  dsimp only
  rw [parseval hv]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hf : full ((iidDist P n).map (coord v)) := by rw [product_map]; exact product_full hv
  have he := shift_dot (product_full hp) Q (coord v) hf (mode (std ((P.map v).pmf true)) s)
  rw [product_map] at he
  rw [he]
  rfl

run_cmd do
  for result in [``kernel, ``reconstruct, ``parseval, ``projection_energy] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Tensor
