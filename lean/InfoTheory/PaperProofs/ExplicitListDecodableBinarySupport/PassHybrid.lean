import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassSharp

/-! Exact certified hard and soft pass families specialize the weighted
converses. Both conclusions are finite, with uniform slack in rate. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
open Real Set

variable {m N D : ℕ} {p r R ρ lam κ : ℝ} {A C H S : Type}
    [Fintype A] [Nonempty A] [Fintype C] [Nonempty C] [Fintype H] [Fintype S]
    {φ : Fin N → A → Bits m} {X : C → Fin N → A}

theorem hybrid (he : Expensive lam p R κ m N) (hR : 0 < R) (hn : 0 < N) (hm : 0 < m)
    (hX : Uniform X ⌊lam*N⌋₊) (ha : Fintype.card A ≤ 2^m)
    (B : H → Hard (Fin N) A (Bits m)) (L : H → ℕ)
    (hb : ∀ t, (B t).ℓ ≤ Fintype.card A ∧ (B t).g ≤ N ∧ admissible X (B t).ℓ (B t).g (L t) ∧
      0 < L t ∧ R*N*(m*log 2) ≤ log (Fintype.card C)-log (L t))
    (M : S → Soft (Fin N) A (Bits m)) (hd : 0 < D)
    (hc : R*N ≤ bits m (Fintype.card A)*D)
    (h : ∀ x y, (distance φ (X x) y:ℝ) ≤ p*m*N →
      (∃ t, (B t).g ≤ agree (X x) (fun i => (B t).lists i (y i))) ∨
      (∃ t, KV.Certified D ((M t).mult y) (X x))) :
    κ*m*N < log (Fintype.card H+Fintype.card S : ℕ) := by
  let Z := Sum.elim (fun t => (B t).rule) (fun t => (M t).rule D)
  rw [← Fintype.card_sum]
  apply he φ X Z hX
  · rintro (t|t)
    · obtain ⟨hl,hg,ho,hL,hw⟩ := hb t
      exact (B t).eligible hR hn hm ha hl hg ho hL hw
    · exact (M t).eligible hR hn hm ha D hc
  · intro x y hy
    rcases h x y hy with ⟨t,ht⟩ | ⟨t,ht⟩
    · exact ⟨.inl t,((B t).hits _ _).mpr ht⟩
    · exact ⟨.inr t,(M t).hits hd ht⟩

theorem soft_only (he : FixedObstruction p R r ρ lam κ m N) (hR : 0 < R)
    (hn : 0 < N) (hm : 0 < m) (hX : Uniform X ⌊lam*N⌋₊) (ha : Fintype.card A ≤ 2^m)
    (M : S → Soft (Fin N) A (Bits m)) (hd : 0 < D)
    (hc : R*N ≤ bits m (Fintype.card A)*D) (hr : |bits m (Fintype.card A)-r| ≤ ρ)
    (h : ∀ x y, (distance φ (X x) y:ℝ) ≤ p*m*N →
      ∃ t, KV.Certified D ((M t).mult y) (X x)) :
    κ*m*N < log (Fintype.card S) := by
  apply (he φ X).2 hX (fun t => (M t).rule D)
  · exact fun t => ⟨(M t).eligible hR hn hm ha D hc,by simpa [effective,Soft.rule,bits] using hr⟩
  · intro x y hy
    obtain ⟨t,ht⟩ := h x y hy
    exact ⟨t,(M t).hits hd ht⟩

open Lean in
run_cmd do
  for n in #[``hybrid, ``soft_only] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
end
