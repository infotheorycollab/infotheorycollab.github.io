import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellTrueWord
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.Geometry

/-! Theorem 1, Step 3. The warden score in weighted Euclidean coordinates.
The second-moment estimate is uniform without any sparsity condition. -/

open InfoTheory Finset Real
open scoped InnerProductSpace

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {Z I : Type*} [Fintype Z] [Fintype I] {n : ℕ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Refreshing one coordinate from its own row preserves a finite product
law, also for vector expectations and zero row probabilities. -/
private theorem refreshRow (R : Fin n → ProbDist Z) (i : Fin n) (f : (Fin n → Z) → H) :
    (∑ x, (trueWordLaw R).pmf x • f x) =
      ∑ x, (trueWordLaw R).pmf x • ∑ z, (R i).pmf z • f (Function.update x i z) := by
  let swap : ((Fin n → Z) × Z) → ((Fin n → Z) × Z) :=
    fun p => (Function.update p.1 i p.2, p.1 i)
  have hi : Function.Involutive swap := by
    rintro ⟨x,z⟩
    simp [swap, Function.update_idem]
  let P := trueWordLaw R
  have hw (x : Fin n → Z) (z : Z) :
      P.pmf (Function.update x i z) * (R i).pmf (x i) = P.pmf x * (R i).pmf z := by
    let a := fun j => (R j).pmf (x j)
    let b := fun j => (R j).pmf (Function.update x i z j)
    have he : ∏ j ∈ univ.erase i, b j = ∏ j ∈ univ.erase i, a j :=
      prod_congr rfl fun j hj => by simp [a,b,Function.update_of_ne (mem_erase.mp hj).1]
    change (∏ j, b j) * (R i).pmf (x i) = (∏ j, a j) * (R i).pmf z
    rw [← mul_prod_erase univ b (mem_univ i), ← mul_prod_erase univ a (mem_univ i), he]
    simp only [a,b,Function.update_self]
    ring
  have he := Equiv.sum_comp (hi.toPerm swap) (fun p => (P.pmf p.1 * (R i).pmf p.2) • f p.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  change (∑ x, ∑ z, (P.pmf (Function.update x i z) * (R i).pmf (x i)) •
    f (Function.update x i z)) = _ at he
  simp_rw [hw] at he
  simp only [mul_smul, ← smul_sum, ← sum_smul, ProbDist.sum_one, one_smul] at he
  exact he.symm

private theorem rowSpread (P : ProbDist Z) (G : Z → H) {B : ℝ}
    (hB : ∀ z, ‖G z‖^2 ≤ B) :
    (∑ z, P.pmf z * ‖G z - ∑ a, P.pmf a • G a‖^2) ≤ B := by
  let m := ∑ a, P.pmf a • G a
  have h : (∑ z, P.pmf z * ⟪G z,m⟫_ℝ) = ‖m‖^2 := by
    simp_rw [← real_inner_smul_left]
    rw [← sum_inner]
    exact real_inner_self_eq_norm_sq _
  have he (z) : P.pmf z * ‖G z - m‖^2 =
      P.pmf z * ‖G z‖^2 - 2 * (P.pmf z * ⟪G z,m⟫_ℝ) + P.pmf z * ‖m‖^2 := by
    rw [norm_sub_sq_real]
    ring
  have hs : (∑ z, P.pmf z * ‖G z‖^2) ≤ B := by
    refine (sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hB z) (P.nonneg z))).trans_eq ?_
    rw [← sum_mul,P.sum_one,one_mul]
  change (∑ z, P.pmf z * ‖G z - m‖^2) ≤ B
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,h,← sum_mul,P.sum_one]
  linarith only [hs,sq_nonneg ‖m‖]

private theorem productSpread (R : Fin n → ProbDist Z) (G : Z → H) {B : ℝ}
    (hB : ∀ z, ‖G z‖^2 ≤ B) :
    let μ := fun i => ∑ z, (R i).pmf z • G z
    (∑ x, (trueWordLaw R).pmf x * ‖∑ i, (G (x i) - μ i)‖^2) ≤ (n:ℝ)*B := by
  intro μ
  let P := trueWordLaw R
  let g := fun i z => G z - μ i
  have hz (i) : ∑ z, (R i).pmf z • g i z = 0 := by
    simp only [g, smul_sub, sum_sub_distrib, ← sum_smul, ProbDist.sum_one, one_smul, μ, sub_self]
  have hdiag (i : Fin n) : (∑ x, P.pmf x * ‖g i (x i)‖^2) ≤ B := by
    have h := refreshRow R i (fun x => ‖g i (x i)‖^2)
    simp only [Function.update_self, smul_eq_mul, ← sum_mul, ProbDist.sum_one, one_mul] at h
    exact h.trans_le (rowSpread (R i) G hB)
  have hoff (i j : Fin n) (hne : j ≠ i) :
      (∑ x, P.pmf x * ⟪g i (x i),g j (x j)⟫_ℝ) = 0 := by
    have h := refreshRow R i (fun x => ⟪g i (x i),g j (x j)⟫_ℝ)
    have he (x : Fin n → Z) :
        ∑ z, (R i).pmf z • ⟪g i (Function.update x i z i),g j (Function.update x i z j)⟫_ℝ = 0 := by
      simp only [Function.update_self, Function.update_of_ne hne, smul_eq_mul,
        ← real_inner_smul_left, ← sum_inner, hz, inner_zero_left]
    simp_rw [he,smul_zero,sum_const_zero] at h
    exact h
  have he (x : Fin n → Z) : P.pmf x * ‖∑ i, g i (x i)‖^2 =
      ∑ i, ∑ j, P.pmf x * ⟪g i (x i),g j (x j)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, mul_sum]
  change (∑ x, P.pmf x * ‖∑ i, g i (x i)‖^2) ≤ _
  simp_rw [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : Fin n, B := by
      refine sum_le_sum fun i _ => ?_
      rw [sum_comm, sum_eq_single_of_mem i (mem_univ i) (fun j _ h => hoff i j h)]
      simp only [real_inner_self_eq_norm_sq]
      exact hdiag i
    _ = _ := by simp [nsmul_eq_mul]

/-- Normalized sum of any finite Hilbert-valued row statistic. -/
def multiWardenScore (G : Z → H) (x : Fin n → Z) : H :=
  (√(n:ℝ))⁻¹ • ∑ i, G (x i)

theorem multiWardenScore_moments (R : Fin n → ProbDist Z) (G : Z → H)
    (hn : 0 < n) {B : ℝ} (hB : ∀ z, ‖G z‖^2 ≤ B) :
    let y := (√(n:ℝ))⁻¹ • ∑ i, ∑ z, (R i).pmf z • G z
    (∑ x, (trueWordLaw R).pmf x • multiWardenScore G x) = y ∧
    (∑ x, (trueWordLaw R).pmf x * ‖multiWardenScore G x - y‖^2) ≤ B := by
  intro y
  let P := trueWordLaw R
  let μ := fun i => ∑ z, (R i).pmf z • G z
  have hm (i : Fin n) : (∑ x, P.pmf x • G (x i)) = μ i := by
    have h := refreshRow R i (fun x => G (x i))
    simp only [Function.update_self, ← sum_smul, ProbDist.sum_one, one_smul] at h
    exact h
  constructor
  · unfold multiWardenScore y
    simp_rw [smul_comm _ (√(n:ℝ))⁻¹, ← smul_sum]
    congr 1
    simp only [smul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => hm i
  · have hp : (0:ℝ) < n := by exact_mod_cast hn
    have he (x : Fin n → Z) : P.pmf x * ‖multiWardenScore G x - y‖^2 =
        P.pmf x * ‖∑ i, (G (x i) - μ i)‖^2 / (n:ℝ) := by
      unfold multiWardenScore y
      rw [← smul_sub, ← sum_sub_distrib, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), mul_pow, inv_pow, Real.sq_sqrt hp.le]
      unfold μ
      ring
    change (∑ x, P.pmf x * ‖multiWardenScore G x - y‖^2) ≤ B
    simp_rw [he]
    rw [← sum_div, div_le_iff₀ hp, mul_comm B]
    exact productSpread R G hB

/-- Ambient weighted Euclidean coordinates of the Riesz vector at z. -/
def multiWardenEval [DecidableEq Z] (Q : ProbDist Z) (z : Z) : EuclideanSpace ℝ Z :=
  WithLp.toLp 2 (fun a => ((if z = a then (1:ℝ) else 0) - Q.pmf a) / √(Q.pmf a))

/-- Coordinates of the direction P/Q−1. -/
def multiWardenU (Q P : ProbDist Z) : EuclideanSpace ℝ Z :=
  WithLp.toLp 2 (fun a => (P.pmf a - Q.pmf a) / √(Q.pmf a))

variable [DecidableEq Z]

theorem multiWardenEval_inner (Q : ProbDist Z) (hQ : ∀ z, 0 < Q.pmf z)
    (f : Z → ℝ) (z : Z) :
    ⟪(WithLp.toLp 2 (fun a => √(Q.pmf a)*f a) : EuclideanSpace ℝ Z),multiWardenEval Q z⟫_ℝ =
      f z - ∑ a, Q.pmf a * f a := by
  rw [PiLp.inner_apply]
  calc
    _ = ∑ a, ((if z = a then f a else 0) - Q.pmf a * f a) := by
      refine sum_congr rfl fun a _ => ?_
      change (((if z = a then (1:ℝ) else 0) - Q.pmf a) / √(Q.pmf a)) *
        (√(Q.pmf a) * f a) = _
      rw [← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hQ a)).ne', sub_mul]
      split <;> simp
    _ = _ := by rw [sum_sub_distrib]; simp

theorem multiWardenEval_mean (Q P : ProbDist Z) :
    (∑ z, P.pmf z • multiWardenEval Q z) = multiWardenU Q P := by
  apply PiLp.ext
  intro a
  change (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Z => ℝ) a)
    (∑ z, P.pmf z • multiWardenEval Q z) = (P.pmf a - Q.pmf a) / √(Q.pmf a)
  rw [map_sum]
  have he (z : Z) : (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Z => ℝ) a)
      (P.pmf z • multiWardenEval Q z) =
      ((if z = a then P.pmf z else 0) - P.pmf z * Q.pmf a) / √(Q.pmf a) := by
    rw [map_smul]
    change P.pmf z * (((if z = a then (1:ℝ) else 0) - Q.pmf a) / √(Q.pmf a)) = _
    rw [← mul_div_assoc, mul_sub]
    split <;> simp
  simp_rw [he]
  rw [← sum_div,sum_sub_distrib,← sum_mul,P.sum_one]
  simp

/-- Exact conditional mean U m / √n and second moment about that mean.
The same maximizing symbol works for every word and every positive
blocklength. Coordinates are those of the weighted zero-mean subspace. -/
theorem multiWarden_moments [DecidableEq I] (P : Option I → ProbDist Z) :
    let Q := P none
    let G := multiWardenEval Q
    let u := fun i => multiWardenU Q (P (some i))
    ∃ zmax : Z, (∀ z, ‖G z‖^2 ≤ ‖G zmax‖^2) ∧
      ∀ n : ℕ, 0 < n → ∀ x : Fin n → Option I,
        let m := fun i : I => (univ.filter fun j => x j = some i).card
        let y := (√(n:ℝ))⁻¹ • mix u (fun i => (m i:ℝ))
        (∑ z, (trueWordLaw (P ∘ x)).pmf z • multiWardenScore G z) = y ∧
        (∑ z, (trueWordLaw (P ∘ x)).pmf z * ‖multiWardenScore G z - y‖^2) ≤ ‖G zmax‖^2 := by
  intro Q G u
  have hz : (univ : Finset Z).Nonempty := by
    by_contra h
    have hsum := Q.sum_one
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hsum
    exact zero_ne_one hsum
  obtain ⟨a,_,ha⟩ := univ.exists_max_image (fun z => ‖G z‖^2) hz
  have hmax (z) := ha z (mem_univ z)
  refine ⟨a,hmax,?_⟩
  intro n hn x m y
  have h₀ : multiWardenU Q Q = 0 := by
    apply PiLp.ext
    intro z
    change (Q.pmf z - Q.pmf z) / √(Q.pmf z) = 0
    simp
  have hsum : (∑ i, ∑ z, (P (x i)).pmf z • G z) = mix u (fun i => (m i:ℝ)) := by
    unfold G
    simp_rw [multiWardenEval_mean]
    rw [← sum_fiberwise' univ x (fun j => multiWardenU Q (P j)), Fintype.sum_option]
    have hnone : multiWardenU Q (P none) = 0 := h₀
    change _ = ∑ i, (m i:ℝ) • u i
    simp [hnone,m,u,Nat.cast_smul_eq_nsmul]
  have h := multiWardenScore_moments (P ∘ x) G hn hmax
  dsimp only [Function.comp_apply] at h
  rw [hsum] at h
  exact h

end

open Lean in
run_cmd do
  for decl in [``refreshRow, ``rowSpread, ``productSpread, ``multiWardenScore_moments,
      ``multiWardenEval_inner, ``multiWardenEval_mean, ``multiWarden_moments] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
