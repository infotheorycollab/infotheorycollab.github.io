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

def resolved (P : X → Op J) (a : J → ℂ) : Option X → Op J
  | some x => trim (P x) a
  | none => remainder (fun x => trim (P x) a)

theorem resolved_valid {P : X → Op J} (hp : P ∈ fullPOVM X J) (a : J → ℂ) :
    resolved P a ∈ fullPOVM (Option X) J ∧ Q (resolved P a none) a = 0 := by
  have hv : (fun x => trim (P x) a) ∈ feasible X J :=
    trim_feasible ⟨fun x => (hp.1 x).nonneg,hp.2.le⟩ a
  constructor
  · constructor
    · rintro (_|x)
      · exact ((feasible_iff _).mp hv).1
      · exact trim_pos (hp.1 x) a
    · simp [Fintype.sum_option,resolved,remainder]
  rw [resolved,remainder,Q_sub,Q_sum]
  have ht : ∑ x, Q (trim (P x) a) a = Q 1 a := by
    conv_rhs => rw [← hp.2,Q_sum]
    exact sum_congr rfl fun x _ => congrArg Complex.re (trim_quad (hp.1 x) a)
  rw [ht,sub_self]

theorem dicke_measurement_bound (D : Spectral B) (a : J → ℂ) {f : J → ℝ}
    (hf : ∀ j, 0 ≤ f j) (hl : C = D.functional f)
    (hκ : 0 < κ) (hk : ∀ j, D.s j * f j = κ)
    [DecidableEq X] (b : (Fin n → J) → X)
    (hb : ∀ i j, b i = b j → mass D.s i = mass D.s j)
    (hc : ∀ i j, b i = b j → mass f i = mass f j) :
    let M := resolved ((D.lift n).component b) (copies n a)
    M ∈ fullPOVM (Option X) (Fin n → J) ∧
      blockCoeff (ternary (ket a) B C) n (symmetricTilt 0) M ≤
      Fintype.card X * (κ^n:ℝ)^((1:ℝ)/2) := by
  let P := (D.lift n).component b
  let M := resolved P (copies n a)
  obtain ⟨hM,hh⟩ := resolved_valid ((D.lift n).sectors b) (copies n a)
  refine ⟨hM,?_⟩
  have hu : tensor n C = (D.lift n).functional (mass f) := by rw [hl,D.lift_functional]
  have hz : obs (tensor n (ket a)) (M none) = 0 := by
    rw [tensor_ket,obs,trace_ket]
    exact hh
  have he : overlapCoeff (symmetricTilt 0)
      (fun x => obs (tensor n (ternary (ket a) B C x)) (M none)) = 0 := by
    unfold overlapCoeff
    refine ite_eq_right (fun h => ?_)
    exact hz.not_gt (h none)
  rw [blockCoeff,Fintype.sum_option,he,zero_add]
  have hs (x : X) : overlapCoeff (symmetricTilt 0)
      (fun i => obs (tensor n (ternary (ket a) B C i)) (M (some x))) ≤ (κ^n:ℝ)^((1:ℝ)/2) := by
    obtain ⟨hp,hle⟩ := (D.lift n).component_povm b x
    have hk' := joint_constant (D.lift n) b x (trim_pos hp (copies n a)) (trim_le hp _)
      (trim_trace hp hle _) (mass_nonneg hf) hu.le hb hc (pow_nonneg hκ.le n)
      (fun i => (mass_product hk i).le)
    have ht := symmetric_overlap (p := fun i =>
      obs (tensor n (ternary (ket a) B C i)) (M (some x))) (s := 0) ⟨le_rfl,zero_le_one⟩
      (pow_pos hκ n) (obs_nonneg (tensor_psd (ket_pos a)) (hM.1 (some x))) le_rfl hk'
    simpa only [rpow_zero,one_mul,sub_zero] using ht
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) (fun x _ => hs x)

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
