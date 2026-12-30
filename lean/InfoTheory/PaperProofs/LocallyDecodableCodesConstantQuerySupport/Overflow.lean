import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Drift

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

variable {t : ℕ} {r θ η δ p lam : ℝ} {A : Finset (Word k)} {i : Fin k}

lemma conditional_ge (H : Balanced A i) (C : Code k n) (b : Bool)
    {f : Word n → ℝ} {u : ℝ} (h : ∀ x, x i = b → u ≤ f (C x)) :
    u ≤ (conditional H C b).avg f := by
  have hd : (0:ℝ) < (side A i b).card := Nat.cast_pos.mpr (H.pos b).card_pos
  rw [conditional,Law.map,Law.uniform]
  apply (le_div_iff₀ hd).mpr
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (fun x hx => h x (mem_filter.mp hx).2)

lemma pointwise_overflow (C : Code k n) (D : RandAdaptiveDecoder k n q)
    (h : Guarantees C D i δ p) (hp : p ≤ 1) (J : Finset (Fin n))
    (hj : (J.card:ℝ) < η*n) (hd : r + 3*η ≤ δ) {u : ℝ} (hu : u ≤ (r+η)*n)
    (x : Word k) (z : Word n) :
    p - D.successProb i (masked J false z) (x i) ≤ (errors (C x) z-u)^2 / (η*n)^2 := by
  by_cases hy : (hammingDist (masked J false z) (C x):ℝ) ≤ δ*n
  · exact (sub_nonpos.mpr (h x _ hy)).trans (by positivity)
  · have hn : (0:ℝ) < η*n := lt_of_le_of_lt (Nat.cast_nonneg _) hj
    have hs : η*n ≤ errors (C x) z - u := by
      linarith [mask_le J (C x) z,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n)]
    have he := one_le_div (sq_pos_of_pos hn) |>.mpr (pow_le_pow_left₀ hn.le hs 2)
    exact le_trans (by linarith [D.successProb_nonneg i (masked J false z) (x i)]) he

theorem MixParams.repair (M : MixParams q t r θ) (hr : r ≤ 1/4)
    (hn : 0 < n) (he : 0 < η) (he' : η ≤ 1/3)
    (C : Code k n) (D : RandAdaptiveDecoder k n q) (H : Balanced A i) (b : Bool)
    (h : Guarantees C D i δ p) (hp : p ≤ 1) (J : Finset (Fin n))
    (hj : (J.card:ℝ) < η*n) (hd : r + 3*η ≤ δ)
    (Q : Law (Word n)) (hP : Thin (conditional H C b) ((n:ℝ)^2*Real.sqrt lam))
    (hQ : Thin Q ((n:ℝ)^2*Real.sqrt lam)) (hs : Small t η (conditional H C b) Q J) :
    let P := conditional H C b
    p - (1/n + Real.sqrt lam)/η^2 ≤
      (M.noise (midpoint P Q) P Q J).avg (fun z => D.successProb i z b) := by
  intro P
  let R := midpoint P Q
  let u := P.avg (fun x => Q.avg (M.costAt R x))
  have hu : u ≤ (r+η)*n := M.budget_mean hr he.le he' P Q J hj hs
  let B := fun x y => (M.raw R x y).avg (fun z => (errors x z-u)^2)
  let S := fun x y => (M.channel R J x y).avg (fun z => D.successProb i z b)
  have h1 : p ≤ P.avg (fun x => Q.avg (fun y => S x y + B x y/(η*n)^2)) := by
    apply conditional_ge
    intro x hx
    apply Q.ge
    intro y
    unfold S B
    change p ≤ (M.raw R (C x) y).avg (fun z => D.successProb i (masked J false z) b) + _
    rw [← Law.div,← Law.add]
    apply Law.ge
    intro z
    have hy := pointwise_overflow C D h hp J hj hd hu x z
    rw [hx] at hy
    linarith
  have h2 : P.avg (fun x => Q.avg (B x)) ≤ n + (n:ℝ)^2*Real.sqrt lam :=
    M.raw_centered hr R P Q hP hQ
  simp only [Law.add,Law.div] at h1
  have h3 : P.avg (fun x => Q.avg (B x)) / (η*n)^2 ≤ (1/n+Real.sqrt lam)/η^2 := by
    refine (div_le_div_of_nonneg_right h2 (sq_nonneg _)).trans_eq ?_
    field_simp
    <;> ring
  change p - _ ≤ P.avg (fun x => Q.avg (S x))
  linarith

open Lean in
run_cmd do
  for nm in #[``conditional_ge, ``pointwise_overflow, ``MixParams.repair] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
