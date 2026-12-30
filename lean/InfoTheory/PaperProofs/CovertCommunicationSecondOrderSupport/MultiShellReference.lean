import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiWardenShift
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.SparseComparison

/-! Theorem 1, Step 1. Relate the actual permutation shell and the active
count vector to the same sparse product approximation and weighted radius. -/

open InfoTheory InfoTheory.Bridge Real Finset Filter
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z]
  {n : ℕ} (Q : Option I → ProbDist Z) (hQ : ∀ z, 0 < (Q none).pmf z)

include hQ in
theorem multiShell_radius (H : Submodule ℝ (EuclideanSpace ℝ Z)) (u : I → H)
    (hu : ∀ i, multiWardenU (Q none) (Q (some i)) = (u i : EuclideanSpace ℝ Z))
    (m : I → ℕ) :
    referenceRadius (Q none) (fun i => Q (some i)) n m =
      ‖mix u (fun i => (m i : ℝ))‖ / √(n:ℝ) := by
  let a := mix u (fun i => (m i : ℝ))
  have he (z : Z) : (a : EuclideanSpace ℝ Z) z =
      √((Q none).pmf z) * ∑ i, (m i:ℝ) * ((Q (some i)).pmf z / (Q none).pmf z - 1) := by
    let ev : H →ₗ[ℝ] ℝ :=
      (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Z => ℝ) z).comp H.subtype
    change ev (∑ i, (m i:ℝ) • u i) = _
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    change (m i:ℝ) * (u i : EuclideanSpace ℝ Z) z = _
    rw [← hu]
    change (m i:ℝ) * (((Q (some i)).pmf z - (Q none).pmf z) / √((Q none).pmf z)) = _
    have hp := hQ z
    have hr := Real.sqrt_pos.mpr hp
    field_simp
    ring_nf
    <;> simp [Real.sq_sqrt hp.le]
    <;> ring
  change _ = ‖(a : EuclideanSpace ℝ Z)‖ / √(n:ℝ)
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_div' _ (Nat.cast_nonneg n)]
  unfold referenceRadius
  congr 1
  rw [sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [he, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hQ z).le, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

theorem multiShell_marginal (hn : 0 < n) (x : Fin n → Option I) (m : I → ℕ)
    (hx : ∀ i, (univ.filter fun j => x j = some i).card = m i)
    (hs : ∀ z, |referenceScore (Q none) (fun i => Q (some i)) n m z| ≤ 1/2) :
    averageRow (fun j => Q (x j)) hn =
      referenceMarginal (Q none) (fun i => Q (some i)) hQ n m hs := by
  have extP {P R : ProbDist Z} (h : P.pmf = R.pmf) : P = R := by
    cases P; cases R; congr
  apply extP
  funext z
  have he : (∑ j, ((Q (x j)).pmf z - (Q none).pmf z)) =
      ∑ i, (m i:ℝ) * ((Q (some i)).pmf z - (Q none).pmf z) := by
    rw [← sum_fiberwise' univ x (fun i => (Q i).pmf z - (Q none).pmf z), Fintype.sum_option]
    simp [hx, nsmul_eq_mul, mul_sub, sum_sub_distrib]
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  have h (i : I) : (Q none).pmf z * ((m i:ℝ) * ((Q (some i)).pmf z / (Q none).pmf z - 1)) =
      (m i:ℝ) * ((Q (some i)).pmf z - (Q none).pmf z) := by
    field_simp [(hQ z).ne']
  simp only [averageRow, referenceMarginal, referenceScore, mul_add, mul_one,
    ← mul_div_assoc, mul_sum, h, ← he]
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  field_simp
  <;> ring

include hQ in
theorem multiShell_reference_kl {D : ℝ} (hD : 0 < D) :
    ∃ K C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (x : Fin n → Option I) (m : I → ℕ),
      (∀ i, (univ.filter fun j => x j = some i).card = m i) →
      (∑ i, (m i:ℝ)) ≤ D * √n →
      |klNats (permutedRows (fun j => Q (x j))) (iidDist (Q none) n) -
        referenceRadius (Q none) (fun i => Q (some i)) n m ^ 2 / 2| ≤
        K / (n:ℝ)^(3/8:ℝ) + C / √n := by
  obtain ⟨_,_,K,hK⟩ := sparse_constant_composition (Q none) Q hQ hD
  obtain ⟨C,_,N,hC⟩ := referenceKL_uniform (Q none) (fun i => Q (some i)) hQ hD
  refine ⟨K,C,?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hn' x m hx hw
  obtain ⟨hs,hr⟩ := hC n hn m (by simpa using hw)
  let A := univ.filter fun j => (x j).isSome
  have ha (j) (hj : j ∉ A) : Q (x j) = Q none := by
    cases h : x j with
    | none => rfl
    | some i => simp [A,h] at hj
  have hw' : (A.card:ℝ) ≤ D * √n := by
    rw [show (A.card:ℝ) = _ from multiWarden_active_count x]
    simpa only [hx] using (show (∑ i, (m i:ℝ)) ≤ D * √n from hw)
  have ht := (hK n hn' (fun j => Q (x j)) A ha (fun j _ => ⟨x j,rfl⟩) hw').2.2.2
  rw [multiShell_marginal Q hQ hn' x m hx hs] at ht
  exact (abs_sub_le _ _ _).trans (add_le_add ht hr)

end
open Lean in
run_cmd do
  for decl in [``multiShell_radius, ``multiShell_marginal, ``multiShell_reference_kl] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
