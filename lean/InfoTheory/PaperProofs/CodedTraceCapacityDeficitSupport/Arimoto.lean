import InfoTheory.Bridge.ChannelCoding
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

/-! A lifted reference output for the finite Arimoto converse.
The latent alphabet can retain the block boundaries and the last input suffix. -/

namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge

variable {X Y M : Type} [Fintype X] [Fintype Y] [Fintype M]

def HasReference (W : DMC X Y) (α A : ℝ) : Prop :=
  ∃ Ω : Type, ∃ _ : Fintype Ω, ∃ (Q : ProbDist Ω) (f : Ω → Y) (L : X → Ω → ℝ),
    (∀ x z, 0 ≤ L x z) ∧
    (∀ x, ∑ z, Q.pmf z * L x z ^ α ≤ A) ∧
    ∀ x (g : Y → ℝ), ∑ y, W.trans x y * g y =
      ∑ z, Q.pmf z * L x z * g (f z)

noncomputable def renyiMoment (W : DMC X Y) (Q : ProbDist Y) (α : ℝ) (x : X) :=
  ∑ y, Q.pmf y * (W.trans x y / Q.pmf y) ^ α

noncomputable def renyiRow (W : DMC X Y) (Q : ProbDist Y) (α : ℝ) (x : X) :=
  log2 (renyiMoment W Q α x) / (α - 1)

theorem weighted_ratio (W : DMC X Y) (Q : ProbDist Y)
    (hs : ∀ x y, 0 < W.trans x y → 0 < Q.pmf y) (x : X) (y : Y) :
    Q.pmf y * (W.trans x y / Q.pmf y) = W.trans x y := by
  by_cases h : W.trans x y = 0
  · simp [h]
  exact mul_div_cancel₀ _ (hs x y ((W.nonneg _ _).lt_of_ne (Ne.symm h))).ne'

theorem renyiMoment_one_le (W : DMC X Y) (Q : ProbDist Y)
    (hs : ∀ x y, 0 < W.trans x y → 0 < Q.pmf y)
    {α : ℝ} (ha : 1 ≤ α) (x : X) : 1 ≤ renyiMoment W Q α x := by
  have h := (convexOn_rpow ha).map_sum_le (t := Finset.univ)
    (w := Q.pmf) (p := fun y => W.trans x y / Q.pmf y)
    (fun y _ => Q.nonneg y) Q.sum_one
    (fun y _ => div_nonneg (W.nonneg _ _) (Q.nonneg _))
  simp only [smul_eq_mul, weighted_ratio W Q hs, W.sum_one, Real.one_rpow] at h
  exact h

theorem two_rpow_log2 {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ log2 x = x := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), log2,
    mul_comm (Real.log 2), div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log hx]

theorem reference_base (W : DMC X Y) (Q : ProbDist Y)
    (hs : ∀ x y, 0 < W.trans x y → 0 < Q.pmf y)
    {α D : ℝ} (ha : 1 < α) (hD : ∀ x, renyiRow W Q α x ≤ D) :
    HasReference W α (2 ^ ((α-1)*D)) := by
  refine ⟨Y, inferInstance, Q, id, fun x y => W.trans x y / Q.pmf y,
    fun x y => div_nonneg (W.nonneg x y) (Q.nonneg y), fun x => ?_, fun x g => ?_⟩
  · have hx := (div_le_iff₀ (sub_pos.mpr ha)).mp (hD x)
    rw [mul_comm] at hx
    have hp := lt_of_lt_of_le zero_lt_one (renyiMoment_one_le W Q hs ha.le x)
    change renyiMoment W Q α x ≤ _
    exact le_trans (two_rpow_log2 hp).symm.le
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hx)
  · simp only [weighted_ratio W Q hs, id_eq]

/-- Reveal the entire suffix. Its cost is the size of its alphabet raised
to α−1, even when its output alphabet is much larger. -/
theorem reference_reveal [Nonempty X] (W : DMC X Y) {α : ℝ} (ha : 1 < α) :
    HasReference W α ((Fintype.card X : ℝ) ^ (α-1)) := by
  classical
  let N := (Fintype.card X : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨X × Y, inferInstance, W.joint ProbDist.uniform, Prod.snd,
    fun x z => if z.1 = x then N else 0, ?_, ?_, ?_⟩
  · intro x z
    exact ite_nonneg hN.le le_rfl
  · intro x
    rw [Fintype.sum_prod_type_right]
    simp only [DMC.joint, ProbDist.uniform, ite_pow, Real.zero_rpow (by linarith : α ≠ 0),
      mul_ite, mul_zero, one_div,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [← Finset.sum_mul, ← Finset.mul_sum, W.sum_one, mul_one]
    rw [Real.rpow_sub hN, Real.rpow_one]
    exact (show N⁻¹ * N ^ α = N ^ α / N by rw [div_eq_inv_mul]).le
  · intro x g
    rw [Fintype.sum_prod_type_right]
    simp only [DMC.joint, ProbDist.uniform, mul_ite, ite_mul, mul_zero, zero_mul,
      one_div, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    apply Finset.sum_congr rfl
    intro y _
    change W.trans x y * g y = N⁻¹ * W.trans x y * N * g y
    field_simp

/-- Jensen under the reference law times the stochastic decoder. -/
theorem reference_success {W : DMC X Y} {α A : ℝ} (ha : 1 < α)
    (h : HasReference W α A) (e : M → X) (D : DMC Y M) :
    (∑ i, ∑ y, W.trans (e i) y * D.trans y i) ^ α ≤ (Fintype.card M : ℝ) * A := by
  obtain ⟨Ω,inst,Q,f,L,hL,hA,hg⟩ := h
  let w (p : M × Ω) := Q.pmf p.2 * D.trans (f p.2) p.1
  have hw : ∑ p, w p = 1 := by
    rw [Fintype.sum_prod_type_right]
    simp only [w, ← Finset.mul_sum, D.sum_one, mul_one, Q.sum_one]
  have hj := (convexOn_rpow ha.le).map_sum_le (t := Finset.univ)
    (w := w) (p := fun p => L (e p.1) p.2)
    (fun p _ => mul_nonneg (Q.nonneg _) (D.nonneg _ _)) hw (fun p _ => hL _ _)
  simp only [smul_eq_mul, Fintype.sum_prod_type, w] at hj
  have he (i : M) : (∑ y, W.trans (e i) y * D.trans y i) =
      ∑ z, Q.pmf z * D.trans (f z) i * L (e i) z := by
    rw [hg (e i) (fun y => D.trans y i)]
    exact Finset.sum_congr rfl fun z _ => by ring
  simp_rw [he]
  refine hj.trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => le_trans ?_ (hA (e i))
  refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (hL _ _) _)
  exact mul_le_of_le_one_right (Q.nonneg z)
    ((Finset.single_le_sum (fun j _ => D.nonneg (f z) j) (Finset.mem_univ i)).trans_eq (D.sum_one _))

theorem reference_product {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    {W : DMC X Y} {F : DMC U A} {G : DMC V B} {α K H : ℝ}
    (hF : HasReference F α K) (hG : HasReference G α H)
    (u : X → U) (v : X → V) (c : A → B → Y)
    (h : ∀ x (g : Y → ℝ), ∑ y, W.trans x y * g y =
      ∑ a, F.trans (u x) a * ∑ b, G.trans (v x) b * g (c a b)) :
    HasReference W α (K * H) := by
  obtain ⟨Ω,iΩ,Q,f,L,hL,hK,hf⟩ := hF
  obtain ⟨Λ,iΛ,R,j,N,hN,hH,hj⟩ := hG
  refine ⟨Ω × Λ, inferInstance, Q.prod R, fun z => c (f z.1) (j z.2),
    fun x z => L (u x) z.1 * N (v x) z.2, fun x z => mul_nonneg (hL _ _) (hN _ _), ?_, ?_⟩
  · intro x
    rw [Fintype.sum_prod_type]
    have hL0 (z) : 0 ≤ Q.pmf z * L (u x) z ^ α :=
      mul_nonneg (Q.nonneg _) (Real.rpow_nonneg (hL _ _) _)
    have hN0 (z) : 0 ≤ R.pmf z * N (v x) z ^ α :=
      mul_nonneg (R.nonneg _) (Real.rpow_nonneg (hN _ _) _)
    refine le_trans ?_ (mul_le_mul (hK (u x)) (hH (v x)) (Finset.sum_nonneg fun z _ => hN0 z)
      ((Finset.sum_nonneg fun z _ => hL0 z).trans (hK (u x))))
    rw [Finset.sum_mul]
    refine le_of_eq (Finset.sum_congr rfl fun z _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [ProbDist.prod, Real.mul_rpow (hL _ _) (hN _ _)]
    ring
  · intro x g
    rw [h, hf (u x) (fun a => ∑ b, G.trans (v x) b * g (c a b)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hj (v x) (fun b => g (c (f z) b)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [ProbDist.prod]
    ring

end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``renyiMoment_one_le, ``reference_base, ``reference_reveal, ``reference_success,
      ``reference_product] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
