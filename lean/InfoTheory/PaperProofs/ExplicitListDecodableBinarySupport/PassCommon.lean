import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.PassFixed

/-! Uniform converses near an arbitrary limiting effective rate. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
open Real Set

variable {r R p lam α ξ η γ : ℝ} {m N : ℕ} {A C T : Type}
    [Fintype A] [Nonempty A] [Fintype C] [Nonempty C] [Fintype T]

def Near (r R ρ : ℝ) (Z : Rule (Fin N) A (Bits m)) :=
  Eligible R Z ∧ |effective m Z-r| ≤ ρ

def Fails (p : ℝ) (φ : Fin N → A → Bits m) (X : C → Fin N → A)
    (Z : Rule (Fin N) A (Bits m)) :=
  ∃ x y, (distance φ (X x) y:ℝ) ≤ p*m*N ∧ ¬Hits Z (X x) y

variable (h : Fixed r R p lam α ξ η γ) (hl : Large ξ (η/2) γ m N)
include h hl

lemma Fixed.rarity (φ : Fin N → A → Bits m) :
    ∃ W : Channel (Fin N) A (Bits m),
      (∀ x y, 0 < W.prob x y → (distance φ x y:ℝ) ≤ p*m*N) ∧
      ∀ Z, Near r ((r+η/2)*(1-α+3*γ)) (η/2) Z →
        Sparse W Z (delta m (η/2)) γ ⌊γ*N⌋₊ := by
  obtain ⟨B,hb,hb'⟩ := block_subset (Fin N) h.frac
  refine ⟨shell φ (blockPlan B h.noise hl.shift),?_,?_⟩
  · intro x y hy
    rw [shell_distance φ _ hy]
    have hi := block_budget B h.noise hl.shift hb
    rw [Fintype.card_fin] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h.budget (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  · rintro Z ⟨⟨hz,hx,hc⟩,hw⟩
    rw [abs_le] at hw
    apply common_sparse (α:=α) B h.noise hl.shift hl.width h.x φ Z hz (by linarith [hw.1])
    · rw [Fintype.card_fin]
      apply le_of_mul_le_mul_left _ hx.1
      have hi := mul_le_mul_of_nonneg_right
        (show effective m Z ≤ r+η/2 by linarith [hw.2])
        (show 0 ≤ (1-α+3*γ)*N from mul_nonneg
          (by linarith [h.frac.2,h.width]) (Nat.cast_nonneg _))
      rw [← mul_assoc (r+η/2)] at hi; exact hi.trans hc
    · exact hb'
    · rw [Fintype.card_fin];linarith [hl.few]
    · rw [Fintype.card_fin];exact Nat.floor_le (mul_nonneg h.width.le (Nat.cast_nonneg _))

lemma Fixed.single (φ : Fin N → A → Bits m) (X : C → Fin N → A) (Z : Rule (Fin N) A (Bits m))
    (hx : Uniform X 1) (hz : Near r ((r+η/2)*(1-α+3*γ)) (η/2) Z) :
    Fails p φ X Z := by
  obtain ⟨W,hs,hr⟩ := h.rarity hl φ
  obtain ⟨G,hG,hc⟩ := hr Z hz
  by_contra hbad
  unfold Fails at hbad
  push Not at hbad
  have hu := first_moment (W:=W) (Z:=Z)
    (fun x y hy => hbad x y (hs _ _ hy)) hx G (delta_pos _ _).le hG
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hl.blocks
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr hl.width
  have he := h.noise.gap
  have hd : delta m (η/2) < γ := by
    rw [← log_lt_log_iff (delta_pos _ _) h.width]
    have hi : 0 < (m:ℝ)*log 2*(η/2)/2 := by have := ln2;positivity
    linarith only [hi,hl.scale]
  rw [Fintype.card_fin] at hc hu
  linarith only [hc,hu,mul_lt_mul_of_pos_left hd hn,
    Nat.cast_nonneg ⌊γ*N⌋₊ (α:=ℝ)]

lemma Fixed.family (φ : Fin N → A → Bits m) (X : C → Fin N → A) (Z : T → Rule (Fin N) A (Bits m))
    (hx : Uniform X ⌊lam*N⌋₊) (hz : ∀ t, Near r ((r+η/2)*(1-α+3*γ)) (η/2) (Z t))
    (hc : Radius φ X Z p) : expo γ (η/2)*m*N < log (Fintype.card T) := by
  obtain ⟨W,hs,hr⟩ := h.rarity hl φ
  have hi : Uniform X ⌊γ*N⌋₊ := fun J hj =>
    hx J (hj.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right h.indep (Nat.cast_nonneg _))))
  have hw : Covered W X Z := fun x y hy => hc x y (hs _ _ hy)
  have hu := counting hw hi h.width.le (delta_pos _ _).le (fun t => hr _ (hz t))
  rw [Fintype.card_fin] at hu
  by_contra! ha
  have hd : γ*N/2 ≤ (⌊γ*N⌋₊:ℝ) := by
    linarith [Nat.lt_floor_add_one (γ*N),hl.few]
  exact (exp_contradiction h.width (half_pos h.noise.gap) hd hl.factor hl.scale hl.blocks ha).not_ge hu

open Lean in
run_cmd do
  for n in #[``Near, ``Fails, ``Fixed.rarity, ``Fixed.single, ``Fixed.family] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
end
