module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Block

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J K X : Type} {A Z : Op J}

variable [Fintype J] [DecidableEq J] [Fintype X] {a : J → ℂ} {M : X → Op J} {μ : ℝ}
variable {n : ℕ} {B C : Op J} {l₀ κ s : ℝ}

def ternary (A B C : Op J) : Option Bool → Op J
  | none => A
  | some true => B
  | some false => C

def symmetricTilt (s : ℝ) : Option Bool → ℝ
  | none => s
  | some _ => (1-s)/2

theorem symmetricTilt_law (hs : s ∈ Set.Icc (0:ℝ) 1) : law (symmetricTilt s) := by
  constructor
  · rintro (_|(_|_)) <;> simp [symmetricTilt] <;> linarith [hs.1,hs.2]
  · simp [Fintype.sum_option,symmetricTilt]; ring

theorem symmetric_overlap (hs : s ∈ Set.Icc (0:ℝ) 1) (hκ : 0 < κ) (hl : 0 ≤ l₀)
    {p : Option Bool → ℝ} (h : p none ≤ l₀)
    (hk : p (some true) * p (some false) ≤ κ) :
    overlapCoeff (symmetricTilt s) p ≤ l₀ ^ s * κ ^ ((1-s)/2) := by
  unfold overlapCoeff
  split
  · rename_i hp
    have hh := log_le_log (hp none) h
    have hu := log_le_log (mul_pos (hp (some true)) (hp (some false))) hk
    rw [log_mul (hp _).ne' (hp _).ne'] at hu
    rw [rpow_def_of_pos ((hp none).trans_le h),rpow_def_of_pos hκ,← exp_add,exp_le_exp]
    simp only [average,Fintype.sum_option,Fintype.sum_bool,symmetricTilt,Function.comp_apply]
    linarith only [mul_le_mul_of_nonneg_left hh hs.1,
      mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-s from sub_nonneg.mpr hs.2)]
  · exact mul_nonneg (rpow_nonneg hl _) (rpow_nonneg hκ.le _)

omit [Fintype X] in
theorem Spectral.component_ceiling (D : Spectral A) [DecidableEq X] (b : J → X) (x : X)
    {E : Op J} (hE : E.PosSemidef) (hle : E ≤ D.component b x) (ht : E.trace.re ≤ 1)
    {f : J → ℝ} (hf : ∀ j, 0 ≤ f j) (hl : B ≤ D.functional f)
    (hc : ∀ j k, b j = b k → f j = f k) (i : J) (hi : b i = x) :
    obs B E ≤ f i := by
  have hh : obs B E ≤ obs (D.functional f) E := by
    rw [obs,obs,trace_mul_comm E,trace_mul_comm E]
    exact tr_mono hE hl
  rw [D.component_cost b x hE hle f (f i) (fun j hj => hc j i (hj.trans hi.symm))] at hh
  exact hh.trans (mul_le_of_le_one_right (hf _) ht)

omit [Fintype X] in
theorem joint_constant (D : Spectral B) [DecidableEq X] (b : J → X) (x : X)
    {E : Op J} (hE : E.PosSemidef) (hle : E ≤ D.component b x) (ht : E.trace.re ≤ 1)
    {f : J → ℝ} (hf : ∀ j, 0 ≤ f j) (hl : C ≤ D.functional f)
    (hb : ∀ j k, b j = b k → D.s j = D.s k)
    (hc : ∀ j k, b j = b k → f j = f k)
    (hκ : 0 ≤ κ) (hk : ∀ j, D.s j * f j ≤ κ) :
    obs B E * obs C E ≤ κ := by
  by_cases he : ∃ i, b i = x
  · obtain ⟨i,hi⟩ := he
    have hB : B.PosSemidef := by
      rw [D.eq]; exact (diag_positive D.nonneg).mul_mul_conjTranspose_same _
    rw [mul_comm]
    exact (mul_le_mul (D.component_ceiling b x hE hle ht hf hl hc i hi)
      (D.component_ceiling b x hE hle ht D.nonneg D.eq.le hb i hi)
      (obs_nonneg hB hE) (hf i)).trans (by rw [mul_comm]; exact hk i)
  have hz : D.component b x = 0 := by
    have hh : (fun j => if b j = x then (1:ℝ) else 0) = fun _ => 0 :=
      funext fun j => ite_eq_right (fun h => he ⟨j,h⟩)
    simp [Spectral.component,hh,Spectral.functional_const]
  have hh := le_antisymm (hle.trans_eq hz) hE.nonneg
  simpa [hh,obs] using hκ

theorem Spectral.lift_functional (D : Spectral B) (f : J → ℝ) (n : ℕ) :
    tensor n (D.functional f) = (D.lift n).functional (mass f) := by
  simp only [functional,rotate,tensor_mul,tensor_adjoint,tensor_diagR,lift]

omit [Fintype J] [DecidableEq J] in
theorem mass_product {f g : J → ℝ} (h : ∀ j, f j*g j = κ) (i : Fin n → J) :
    mass f i * mass g i = κ^n := by
  simp [mass,← prod_mul_distrib,h]

omit [Fintype J] [DecidableEq J] in
theorem mass_power {f : J → ℝ} (hf : ∀ j, 0 ≤ f j) (s : ℝ) (i : Fin n → J) :
    mass f i ^ s = ∏ k, f (i k) ^ s := by
  unfold mass
  induction (univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [prod_insert hj,prod_insert hj,mul_rpow (hf _) (prod_nonneg fun _ _ => hf _),ih]

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
