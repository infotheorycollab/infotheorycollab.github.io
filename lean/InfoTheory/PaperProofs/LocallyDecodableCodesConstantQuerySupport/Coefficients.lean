import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Parameters
import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Mixed

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {t : ℕ} {r θ : ℝ}

lemma weight_sum (U : Finset (Fin n)) {a b c : ℝ}
    (hn : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c ≤ 1) :
    ∑ S ∈ U.powerset, a^S.card * (b+c)^(U \ S).card ≤ 1 := by
  have he := prod_add (fun _ : Fin n => a) (fun _ => b+c) U
  simp only [prod_const] at he
  rw [← he]
  exact pow_le_one₀ (by positivity) (by linarith)

lemma abs_adjust {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (P : Law (Word n))
    (x : Word n) (j : Fin n) : |adjust b c (level P) x j| ≤ b+c := by
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg hb,abs_bitSign,mul_one]
  · rw [abs_mul,abs_of_nonneg hc]
    exact mul_le_of_le_one_right hc (abs_level P j)

lemma abs_shifted {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (P : Law (Word n))
    (U : Finset (Fin n)) : |shifted b c (level P) P U| ≤ (b+c)^U.card := by
  apply P.bound
  intro y
  rw [abs_prod,← prod_const]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => abs_adjust hb hc P y j)

lemma MixParams.coeff_sum (M : MixParams q t r θ) (P : Law (Word n)) (U : Finset (Fin n)) :
    ∑ S ∈ U.powerset, |coeff M.a M.b M.c (level P) P U S| ≤ 2 := by
  have h := weight_sum U M.an M.bn M.cn M.total
  have h' := weight_sum U M.bn M.an M.cn (by rw [add_comm M.b]; exact M.total)
  refine le_trans ?_ ((add_le_add h h').trans (by norm_num))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro S _
  unfold coeff
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (pow_nonneg M.an _)]
    exact mul_le_mul_of_nonneg_left (abs_shifted M.bn M.cn _ _) (pow_nonneg M.an _)
  · rw [abs_mul,abs_of_nonneg (pow_nonneg M.bn _)]
    exact mul_le_mul_of_nonneg_left (abs_shifted M.an M.cn _ _) (pow_nonneg M.bn _)

lemma shifted_single (b c : ℝ) (P : Law (Word n)) (i : Fin n) :
    shifted b c (level P) P {i} = (b-c)*level P i := by
  simp only [shifted,prod_singleton,adjust,Law.sub,Law.scale,Law.const,level,coord]
  rw [sub_mul]; rfl

lemma MixParams.largeCoeff (M : MixParams q t r θ) (P : Law (Word n))
    (U S : Finset (Fin n)) (hu : U.card ≤ q) (hs : S ⊆ U) (hd : t < S.card) :
    coeff M.a M.b M.c (level P) P U S =
      if S = U then multiplier M.x M.y U.card else 0 := by
  split
  · rename_i h
    subst S
    rw [M.high _ hd hu]
    simp [coeff,shifted,Law.const]
  · rename_i h
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,h⟩)
    have h1 : (U \ S).card = 1 := by rw [card_sdiff_of_subset hs]; have := M.levels; omega
    obtain ⟨i,hi⟩ := card_eq_one.mp h1
    rw [coeff,hi,shifted_single,shifted_single,← mul_assoc,← mul_assoc,← sub_mul,
      M.kill _ hd (hlt.trans_le hu),zero_mul]

open Lean in
run_cmd do
  for nm in #[``weight_sum, ``abs_adjust, ``abs_shifted, ``MixParams.coeff_sum, ``shifted_single, ``MixParams.largeCoeff] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
