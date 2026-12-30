import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassCommon
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassEligibility

/-! Fixed-effective-rate converses with uniform neighborhoods.
Both statements allow positive slack in rate and in the effective rate. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
open Real Set

def FixedObstruction (p R₀ r ρ lam κ : ℝ) (m N : ℕ) : Prop :=
  ∀ {A C : Type} [Fintype A] [Nonempty A] [Fintype C] [Nonempty C]
    (φ : Fin N → A → Bits m) (X : C → Fin N → A),
     (Uniform X 1 → ∀ Z, Near r R₀ ρ Z → Fails p φ X Z) ∧
     (Uniform X ⌊lam*N⌋₊ → ∀ {T : Type} [Fintype T] (Z : T → Rule (Fin N) A (Bits m)),
       (∀ t, Near r R₀ ρ (Z t)) → Radius φ X Z p → κ*m*N < log (Fintype.card T))

theorem fixed_converse {p r R lam : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) (hR : R ∈ Ioc 0 r)
    (hp : u r*(1-R/r) < p) (hl : 0 < lam) :
    ∃ R₀ ∈ Ioo (0:ℝ) R, ∃ ρ > (0:ℝ), ∃ κ > (0:ℝ), ∃ n : ℕ,
      ∀ m N, n ≤ m → n ≤ N → FixedObstruction p R₀ r ρ lam κ m N := by
  obtain ⟨α,ξ,η,γ,h⟩ := fixed_exists hr hR hp hl
  have he := half_pos h.noise.gap
  obtain ⟨n,hn⟩ := large_eventually h.noise.pos he h.width
  have hs := mul_pos (add_pos hr.1 he) (show 0 < 1-α+3*γ by linarith [h.frac.2,h.width])
  refine ⟨_,⟨hs,h.slack⟩,_,he,_,expo_pos h.width he,n,?_⟩
  intro m N hm hN A C _ _ _ _ φ X
  have hw := hn m N hm hN
  exact ⟨fun hx Z => h.single hw φ X Z hx,fun hx _ _ Z => h.family hw φ X Z hx⟩

lemma rate_le_effective {A : Type} [Fintype A] {m N : ℕ} {Z : Rule (Fin N) A (Bits m)}
    {R : ℝ} (h : Eligible R Z) (hc : Z.cut ≤ N) (hn : 0 < N) : R ≤ effective m Z :=
  le_of_mul_le_mul_right (h.2.2.trans (mul_le_mul_of_nonneg_left hc h.2.1.1.le))
    (Nat.cast_pos.mpr hn)

theorem hard_cut {m N L : ℕ} {A C : Type} [Fintype A] [Nonempty A] [Fintype C] [Nonempty C]
    {R : ℝ} (hR : 0 < R) (hn : 0 < N) (hm : 0 < m)
    {X : C → Fin N → A} (ha : Fintype.card A ≤ 2^m)
    (H : Hard (Fin N) A (Bits m)) (hl : H.ℓ ≤ Fintype.card A)
    (hg : H.g ≤ N) (ho : admissible X H.ℓ H.g L) (hL : 0 < L)
    (hc : R*N*(m*log 2) ≤ log (Fintype.card C)-log L) :
    R ≤ effective m H.rule :=
  rate_le_effective (H.eligible hR hn hm ha hl hg ho hL hc) (Nat.cast_le.mpr hg) hn

open Lean in
run_cmd do
  for n in #[``FixedObstruction, ``fixed_converse, ``rate_le_effective, ``hard_cut] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
end
