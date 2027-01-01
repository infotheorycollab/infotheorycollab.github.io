import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.BinaryUpper
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.LocalDual

/-! Dual interpolation for the diagonal-local cost. -/
open scoped Matrix ComplexOrder Topology
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Cavalcante, Núñez-Alarcón, Pellegrino & Rueda (2022) Theorem 4.8,
m=2, p=∞, outer ℓ₁, inner ℓ₂. The complex bilinear norm is the supremum
of the real part on pairs of unimodular vectors by coordinatewise maximization. -/
def MixedLittlewood (α β : Type*) [Fintype α] [Fintype β] : Prop :=
  ∀ (a : α → β → ℂ) (b : ℝ),
    (∀ (u : α → ℂ) (v : β → ℂ), (∀ i, star (u i) * u i = 1) →
      (∀ j, star (v j) * v j = 1) →
      (∑ j, ∑ i, a i j * (u i * v j)).re ≤ b) →
    ∑ j, Real.sqrt (∑ i, ‖a i j‖^2) ≤ 2 / Real.sqrt Real.pi * b

private lemma real_coefficients (f : (α → β → ℂ) →ₗ[ℝ] ℝ) :
    ∃ a : α → β → ℂ, ∀ x, f x = (∑ j, ∑ i, a i j * x i j).re := by
  let e := fun (i : α) (j : β) (z : ℂ) => fun k l => if k = i ∧ l = j then z else 0
  let a := fun i j => (f (e i j 1) : ℂ) - (f (e i j Complex.I) : ℂ) * Complex.I
  refine ⟨a, fun x => ?_⟩
  have hex : x = ∑ j, ∑ i, e i j (x i j) := by
    funext k l
    simp [e,Finset.sum_apply,ite_and]
  conv_lhs => rw [hex]
  simp only [map_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have he : e i j (x i j) = (x i j).re • e i j 1 + (x i j).im • e i j Complex.I := by
    funext k l
    by_cases h : k = i ∧ l = j <;> simp [e,h,Complex.real_smul,Complex.re_add_im]
  rw [he,map_add,map_smul,map_smul]
  simp [a]; ring

private lemma littlewood_transfer (h : MixedLittlewood α β)
    (f : (α → β → ℂ) →ₗ[ℝ] ℝ) (b : ℝ)
    (hf : ∀ (u : α → ℂ) (v : β → ℂ), (∀ i, star (u i) * u i = 1) →
      (∀ j, star (v j) * v j = 1) → f (fun i j => u i * v j) ≤ b)
    (x : α → β → ℂ) (hx : ∀ i j, star (x i j) * x i j = 1) :
    f x ≤ Real.sqrt (Fintype.card α) * (2 / Real.sqrt Real.pi * b) := by
  obtain ⟨a,ha⟩ := real_coefficients f
  have hm := h a b (fun u v hu hv => by simpa only [ha] using hf u v hu hv)
  have hn : ∀ i j, ‖x i j‖ = 1 := by
    intro i j
    have he := congrArg norm (hx i j)
    rw [norm_mul,norm_star,norm_one] at he
    nlinarith [norm_nonneg (x i j)]
  rw [ha,Complex.re_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg _))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun _ : α => (1 : ℝ)) (fun i => ‖a i j‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hcs
  exact ((Complex.re_le_norm _).trans (norm_sum_le _ _)).trans
    (by simpa only [norm_mul,hn,mul_one] using hcs)

private def symChoi (X Y : α → β → ℂ) : ChoiSpace α β :=
  vecOuter (choiVec (diagUnitary X)) (choiVec (diagUnitary Y)) +
    vecOuter (choiVec (diagUnitary Y)) (choiVec (diagUnitary X))

private def polar (f : ChoiSpace α β →L[ℝ] ℝ) (X : α → β → ℂ) :
    (α → β → ℂ) →ₗ[ℝ] ℝ where
  toFun Y := f (symChoi X Y)
  map_add' Y Z := by
    rw [← map_add]
    congr 1
    ext i j
    by_cases hi : i.1.2 = i.1.1 ∧ i.2.2 = i.2.1 <;>
      by_cases hj : j.1.2 = j.1.1 ∧ j.2.2 = j.2.1 <;>
      simp [symChoi,vecOuter,choiVec,diagUnitary,Matrix.diagonal_apply,hi,hj,Complex.real_smul] <;> ring
  map_smul' c Y := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext i j
    by_cases hi : i.1.2 = i.1.1 ∧ i.2.2 = i.2.1 <;>
      by_cases hj : j.1.2 = j.1.1 ∧ j.2.2 = j.2.1 <;>
      simp [symChoi,vecOuter,choiVec,diagUnitary,Matrix.diagonal_apply,hi,hj,Complex.real_smul] <;> ring

private lemma diag_product (u : α → ℂ) (v : β → ℂ) :
    diagUnitary (fun i j => u i * v j) = kron (Matrix.diagonal u) (Matrix.diagonal v) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases hi : i = k <;> by_cases hj : j = l <;>
    simp [diagUnitary,kron,Matrix.diagonal_apply,hi,hj]

private lemma diag_isUnitary {u : α → ℂ} (hu : ∀ i, star (u i) * u i = 1) :
    IsUnitary (Matrix.diagonal u) := by
  unfold IsUnitary
  rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  ext i j; simp only [Matrix.diagonal_apply,Matrix.one_apply,Pi.star_apply,hu]

variable [Nonempty α] [Nonempty β]

/-- Theorem 7(c), with an explicit nonasymptotic constant, relative to
the published complex mixed Littlewood inequality. -/
theorem thm_diagonal_lo (h : MixedLittlewood α β) (x : α → β → ℂ)
    (hx : ∀ i j, star (x i j) * x i j = 1) :
    gammaLO (diagUnitary x) ≤ (8 / Real.pi) * Fintype.card α := by
  let r : ℝ := Fintype.card α
  let t := (8 / Real.pi) * r
  have hr : 0 < r := by unfold r; positivity
  have ht : 0 < t := by unfold t; positivity
  apply lo_support_bound ht
  intro f b hf
  let z := Real.sqrt r
  let c := 2 / Real.sqrt Real.pi
  have hp : ∀ (u : α → ℂ) (v : β → ℂ), (∀ i, star (u i) * u i = 1) →
      (∀ j, star (v j) * v j = 1) →
      polar f x (fun i j => u i * v j) ≤ z * (c * (4 * b / t)) := by
    intro u v hu hv
    let X := fun i j => u i * v j
    change f (symChoi x X) ≤ _
    rw [show symChoi x X = symChoi X x from add_comm _ _]
    apply littlewood_transfer h (polar f X) (4 * b / t) _ x hx
    intro w y hw hy
    obtain ⟨M,N,hm,hn,he⟩ := signed_polarization (diag_isUnitary hu) (diag_isUnitary hv)
      (diag_isUnitary hw) (diag_isUnitary hy)
    change f (symChoi X (fun i j => w i * y j)) ≤ _
    unfold symChoi X
    rw [diag_product,diag_product,he,show (2:ℂ) • (M+N) = (2:ℝ) • (M+N) by norm_cast,
      map_smul,map_add,smul_eq_mul,le_div_iff₀ ht]
    linarith [hf M hm,hf N hn]
  have hres := littlewood_transfer h (polar f x) _ hp x hx
  change f (symChoi x x) ≤ z * (c * (z * (c * (4 * b / t)))) at hres
  rw [show symChoi x x = choiMat (diagUnitary x) + choiMat (diagUnitary x) from rfl,
    map_add] at hres
  have hconst : z * (c * (z * (c * (4 * b / t)))) = 2 * b := by
    unfold z c t
    field_simp
    ring_nf
    simp [Real.sq_sqrt hr.le,Real.sq_sqrt Real.pi_pos.le]
    <;> ring
  linarith

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
