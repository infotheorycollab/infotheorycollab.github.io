module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Schur

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {J K X : Type} {A Z : Op J}

variable [Fintype J] [DecidableEq J] [Fintype X] {a : J → ℂ} {M : X → Op J} {μ : ℝ}
variable {n : ℕ} {B C : Op J} {l₀ κ s : ℝ}

theorem pivot_bound (D : Spectral B) (G : Spectral A) {f : J → ℝ}
    (hf : ∀ j, 0 ≤ f j) (hC : C.PosSemidef) (hl : C ≤ D.functional f)
    (hκ : 0 < κ) (hk : ∀ j, D.s j * f j = κ)
    [DecidableEq X] (b : (Fin n → J) → X)
    (hb : ∀ i j, b i = b j → mass D.s i = mass D.s j)
    (hc : ∀ i j, b i = b j → mass f i = mass f j)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∃ M ∈ fullPOVM (X × (Fin n → J)) (Fin n → J),
      blockCoeff (ternary A B C) n (symmetricTilt s) M ≤
      Fintype.card X * (∑ j, G.s j ^ s)^n * (κ^n:ℝ)^((1-s)/2) := by
  obtain ⟨M,hM,hh⟩ := (D.lift n).refined b (G.lift n)
  refine ⟨M,hM,?_⟩
  have hu : tensor n C ≤ (D.lift n).functional (mass f) :=
    (tensor_mono hC hl).trans_eq (D.lift_functional f n)
  rw [blockCoeff,Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _ : X, ∑ j : Fin n → J, mass G.s j ^ s * (κ^n:ℝ)^((1-s)/2) := by
      refine sum_le_sum fun x _ => sum_le_sum fun j _ => ?_
      obtain ⟨h₁,h₂,h₃⟩ := hh x j
      exact symmetric_overlap hs (pow_pos hκ n) (mass_nonneg G.nonneg j) h₃
        (joint_constant (D.lift n) b x (hM.1 _) h₁ h₂
          (mass_nonneg hf) hu hb hc (pow_nonneg hκ.le n) (fun i => (mass_product hk i).le))
    _ = _ := by
      simp_rw [sum_const,card_univ,nsmul_eq_mul,← sum_mul,← mul_assoc,mass_power G.nonneg s]
      rw [Fintype.sum_pow]

def pivotRate (κ L s : ℝ) := (1-s)/2 * log κ⁻¹ - log L

theorem pivot_decay {L : ℝ} (hκ : 0 < κ) (hl : 0 < L) (s : ℝ) (n : ℕ) :
    L^n * (κ^n:ℝ)^((1-s)/2) = exp (-n*pivotRate κ L s) := by
  rw [rpow_def_of_pos (pow_pos hκ n),log_pow,← exp_log (pow_pos hl n),log_pow,
    ← exp_add,pivotRate,log_inv]
  congr 1; ring

theorem qubit_block {A B C : Op (Fin 2)} (D : Spectral B) (G : Spectral A)
    {f : Fin 2 → ℝ} (hf : ∀ j, 0 ≤ f j) (hC : C.PosSemidef) (hl : C ≤ D.functional f)
    (hκ : 0 < κ) (hk : ∀ j, D.s j * f j = κ) (hs : s ∈ Set.Icc (0:ℝ) 1)
    {L : ℝ} (hl' : 0 < L) (hu : ∑ j, G.s j ^ s ≤ L)
    (hn : 0 < n) :
    pivotRate κ L s - log (n+1:ℝ) / n ∈ blockRates (ternary A B C) n := by
  let b (i : Fin n → Fin 2) := bins i 0
  obtain ⟨M,hM,hm⟩ := pivot_bound D G hf hC hl hκ hk b
    (fun _ _ => equal_qubit _) (fun _ _ => equal_qubit _) hs
  refine ⟨_,inferInstance,M,hM,symmetricTilt s,symmetricTilt_law hs,hm.trans ?_⟩
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one,mul_assoc]
  have ht := pow_le_pow_left₀ (sum_nonneg fun j _ => rpow_nonneg (G.nonneg j) s) hu n
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht
    (rpow_nonneg (pow_pos hκ n).le _)) (by positivity : 0 ≤ (n:ℝ)+1)).trans_eq
  rw [pivot_decay hκ hl',show -(n:ℝ)*(pivotRate κ L s - log (n+1:ℝ)/n) =
    log (n+1:ℝ) + -n*pivotRate κ L s by field_simp; ring,exp_add,exp_log (by positivity)]

theorem pivot_achievable {A B C : Op (Fin 2)} (D : Spectral B) (G : Spectral A)
    {f : Fin 2 → ℝ} (hf : ∀ j, 0 ≤ f j) (hC : C.PosSemidef) (hl : C ≤ D.functional f)
    (hκ : 0 < κ) (hk : ∀ j, D.s j * f j = κ) (hs : s ∈ Set.Icc (0:ℝ) 1)
    {L : ℝ} (hl' : 0 < L) (hu : ∑ j, G.s j ^ s ≤ L)
    {R : ℝ} (hR : R < pivotRate κ L s) :
    R ∈ regularizedRates (ternary A B C) := by
  obtain ⟨n,hn,hn'⟩ := ((poly_small (sub_pos.mpr hR) 1 1).and (eventually_gt_atTop 0)).exists
  rw [one_mul,pow_one] at hn
  have hh := log_le_log (by positivity) hn
  rw [log_exp] at hh
  have he : R ≤ pivotRate κ L s - log (n+1:ℝ) / n := by
    rw [le_sub_comm,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
    linarith
  obtain ⟨Y,i,M,hM,r,hr,hb⟩ := qubit_block D G hf hC hl hκ hk hs hl' hu hn'
  let := i
  exact ⟨n,hn',Y,i,M,hM,r,hr,hb.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left he (by simp)))⟩

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
