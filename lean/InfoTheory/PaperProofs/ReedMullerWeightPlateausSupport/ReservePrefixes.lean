import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.PrefixBlocks

/-! Allocating whole prefix blocks outside the two correction cylinders. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open CssStabilizerGvBarriers Finset

/-- Prefixes whose first and second halves are both different from the
all-one word. These are exactly the blocks outside the two cylinders. -/
noncomputable def outsideTwoCylinders (s : ℕ) : Finset (BitVector (s+s)) := by
  classical
  let Half : Finset (BitVector s) := Finset.univ.erase 1
  exact (Half ×ˢ Half).map (Fin.appendEquiv s s).toEmbedding

theorem append_mem_outsideTwoCylinders_iff {s : ℕ} (a b : BitVector s) :
    Fin.append a b ∈ outsideTwoCylinders s ↔ a ≠ 1 ∧ b ≠ 1 := by
  classical
  let Half : Finset (BitVector s) := Finset.univ.erase 1
  change (Fin.appendEquiv s s).toEmbedding (a,b) ∈
    (Half ×ˢ Half).map (Fin.appendEquiv s s).toEmbedding ↔ a ≠ 1 ∧ b ≠ 1
  rw [Finset.mem_map']
  simp [Half]

theorem outsideTwoCylinders_card (s : ℕ) :
    (outsideTwoCylinders s).card = (2^s-1)^2 := by
  classical
  unfold outsideTwoCylinders
  rw [Finset.card_map,Finset.card_product,Finset.card_erase_of_mem (Finset.mem_univ _)]
  have h : Fintype.card (BitVector s) = 2^s := by simp [BitVector,ZMod.card]
  rw [Finset.card_univ,h,pow_two]

private theorem reserve_prefix_capacity {s : ℕ} (hs : 4 ≤ s) :
    9*2^s ≤ (2^s-1)^2 := by
  let a := (2:ℕ)^s
  have ha : 16 ≤ a := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hs
  have haZ : (16:ℤ) ≤ a := by exact_mod_cast ha
  have hnonneg : 0 ≤ ((a:ℤ)-16)*((a:ℤ)+5) :=
    mul_nonneg (sub_nonneg.2 haZ) (by positivity)
  have hZ : (9:ℤ)*a ≤ ((a:ℤ)-1)^2 := by nlinarith
  have hsCast : ((a-1:ℕ):ℤ) = (a:ℤ)-1 := by
    simpa using Int.ofNat_sub (by omega : 1 ≤ a)
  rw [← hsCast] at hZ
  exact_mod_cast hZ

/-- Allocate two disjoint reserves of the sizes used in the exact-weight
construction. The unallocated blocks outside the cylinders are the main blocks. -/
theorem exists_three_prefix_regions {s : ℕ} (hs : 4 ≤ s) :
    ∃ V W M : Finset (BitVector (s+s)),
      V ⊆ outsideTwoCylinders s ∧ W ⊆ outsideTwoCylinders s \ V ∧
      M = (outsideTwoCylinders s \ V) \ W ∧
      V.card = 2^s ∧ W.card = 8*2^s ∧ M.card + 9*2^s = (2^s-1)^2 := by
  classical
  let A := outsideTwoCylinders s
  have hA : 9*2^s ≤ A.card := by
    change 9*2^s ≤ (outsideTwoCylinders s).card
    rw [outsideTwoCylinders_card]
    exact reserve_prefix_capacity hs
  obtain ⟨V,hV,hVc⟩ := Finset.exists_subset_card_eq (s := A) (n := 2^s) (by omega)
  have hWV : 8*2^s ≤ (A \ V).card := by
    rw [Finset.card_sdiff_of_subset hV,hVc]
    omega
  obtain ⟨W,hW,hWc⟩ := Finset.exists_subset_card_eq hWV
  refine ⟨V,W,(A \ V) \ W,hV,hW,rfl,hVc,hWc,?_⟩
  rw [Finset.card_sdiff_of_subset hW,Finset.card_sdiff_of_subset hV,hVc,hWc]
  have hAc : A.card = (2^s-1)^2 := outsideTwoCylinders_card s
  omega

/-- Fraction of prefix blocks left after removing the two cylinders
and the two dedicated reserves. -/
noncomputable def mainBlockFraction (ε : ℝ) : ℝ := 1 - 11*ε + ε^2

theorem mainBlockFraction_eq_card_ratio {s L : ℕ}
    (hL : L + 9*2^s = (2^s-1)^2) :
    (L:ℝ)/((2:ℝ)^s)^2 = mainBlockFraction (1/(2:ℝ)^s) := by
  let a := (2:ℕ)^s
  have ha : 1 ≤ a := Nat.succ_le_of_lt (by dsimp [a]; positivity)
  have haR : (a:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast := congrArg (fun n : ℕ => (n:ℝ)) hL
  change ((L+9*a:ℕ):ℝ) = (((a-1)^2:ℕ):ℝ) at hcast
  have h : (L:ℝ)+9*(a:ℝ) = ((a:ℝ)-1)^2 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_sub ha,
      Nat.cast_one] using hcast
  have hpow : (a:ℝ) = (2:ℝ)^s := by
    simp only [a,Nat.cast_pow,Nat.cast_ofNat]
  rw [← hpow]
  unfold mainBlockFraction
  field_simp [haR]
  nlinarith only [h]

theorem mainBlockFraction_range {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/16) :
    0 < mainBlockFraction ε ∧ mainBlockFraction ε < 1 := by
  have hm := mul_le_mul_of_nonneg_left (show ε ≤ 1 by linarith) hε.le
  unfold mainBlockFraction
  constructor <;> nlinarith [sq_nonneg ε]

/-- The annular main-block choices leave a positive deficit, bounded by
the available fill capacity with room for all valuation gadgets. -/
theorem relative_deficit_bounds {ε x w b : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/16)
    (hx : 0 < x) (hx' : x ≤ 1/2) (hw : |w-x| ≤ ε*x/2)
    (hl : mainBlockFraction ε*(x-ε) ≤ b) (hu : b ≤ mainBlockFraction ε*x) :
    10*ε*x ≤ w-b ∧ w-b < 7*ε := by
  have hclose := abs_le.1 hw
  have hεx : 0 ≤ ε*x := mul_nonneg hε.le hx.le
  have hsq : ε^2*x ≤ ε*x/2 := by
    have h := mul_le_mul_of_nonneg_right (show ε ≤ 1/2 by linarith) hεx
    nlinarith only [h]
  constructor
  · unfold mainBlockFraction at hu
    nlinarith only [hclose.1,hu,hsq]
  · have h₁ : (1-mainBlockFraction ε)*x ≤ 11*ε/2 := by
      have hf : 1-mainBlockFraction ε ≤ 11*ε := by
        unfold mainBlockFraction
        nlinarith [sq_nonneg ε]
      have ha := mul_le_mul_of_nonneg_right hf hx.le
      have hb := mul_le_mul_of_nonneg_left hx' (by positivity : 0 ≤ 11*ε)
      nlinarith only [ha,hb]
    have h₂ : mainBlockFraction ε*ε ≤ ε := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (mainBlockFraction_range hε hε').2.le hε.le
    have h₃ : ε*x/2 ≤ ε/4 := by
      linarith [mul_le_mul_of_nonneg_left hx' hε.le]
    nlinarith only [hclose.2,hl,h₁,h₂,h₃,hε]

open Lean in
run_cmd do
  for name in #[``append_mem_outsideTwoCylinders_iff, ``outsideTwoCylinders_card,
      ``exists_three_prefix_regions, ``mainBlockFraction_eq_card_ratio,
      ``mainBlockFraction_range, ``relative_deficit_bounds] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
