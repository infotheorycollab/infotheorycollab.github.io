import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.OuterCount

/-! List tuples and ambient words, counted directly over finite alphabets. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Outer
open Finset
open scoped Classical
variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq I] [Nonempty A]
    {ℓ g : ℕ}

def frac (q N ℓ g : ℕ) : ℝ := (2:ℝ)^N*((ℓ:ℝ)/q)^g

lemma fixed_agree (U : I → Finset A) (h : ∀ i, (U i).card ≤ ℓ) (J : Finset I) :
    count (fun x : I → A => ∀ i ∈ J, x i ∈ U i) ≤
    (Fintype.card (I → A):ℝ)*((ℓ:ℝ)/Fintype.card A)^J.card := by
  let V (i : I) := if i ∈ J then U i else univ
  have he (x : I → A) : (∀ i ∈ J, x i ∈ U i) ↔ x ∈ Fintype.piFinset V := by
    simp only [Fintype.mem_piFinset]
    exact forall_congr' fun i => by by_cases hi : i ∈ J <;> simp [V,hi]
  rw [count_set _ _ he,Fintype.card_piFinset,Nat.cast_prod]
  let q : ℝ := Fintype.card A
  have hq : 0 < q := by unfold q;positivity
  calc
    _ ≤ ∏ i, q * (if i ∈ J then (ℓ:ℝ)/q else 1) := by
      refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
      by_cases hi : i ∈ J
      · rw [if_pos hi,mul_div_cancel₀ _ hq.ne']
        simpa only [V,if_pos hi] using (Nat.cast_le.mpr (h i) : ((U i).card:ℝ) ≤ ℓ)
      · simp [V,q,hi]
    _ = _ := by
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.prod_ite_mem,prod_const,
        Fintype.card_fun,Nat.cast_pow]

theorem ambient (U : I → Finset A) (h : ∀ i, (U i).card ≤ ℓ) (g : ℕ) :
    count (fun x : I → A => g ≤ Pass.agree x U) / Fintype.card (I → A) ≤
      frac (Fintype.card A) (Fintype.card I) ℓ g := by
  let P (J : Finset I) (x : I → A) := J.card = g ∧ ∀ i ∈ J, x i ∈ U i
  have hs (x : I → A) (hx : g ≤ Pass.agree x U) : ∃ J, P J x := by
    obtain ⟨J,hJ,hc⟩ := exists_subset_card_eq hx
    exact ⟨J,hc,fun i hi => (mem_filter.mp (hJ hi)).2⟩
  let b := (Fintype.card (I → A):ℝ)*((ℓ:ℝ)/Fintype.card A)^g
  have hb (J : Finset I) : count (P J) ≤ b := by
    by_cases hj : J.card = g
    · have hh := fixed_agree U h J
      rw [hj] at hh
      exact (count_mono (Q:=fun x : I → A => ∀ i ∈ J, x i ∈ U i)
        (fun x hx => hx.2)).trans hh
    · simp [count,P,hj,b];positivity
  have hu := ((count_mono hs).trans (count_union P)).trans (sum_le_sum (s:=univ) (fun J _ => hb J))
  rw [sum_const,card_univ,Fintype.card_finset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hu
  rw [div_le_iff₀ (by positivity)]
  exact hu.trans_eq (by unfold b frac;ring)

open Lean in
run_cmd do
  for n in #[``frac, ``fixed_agree, ``ambient] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Outer
end
