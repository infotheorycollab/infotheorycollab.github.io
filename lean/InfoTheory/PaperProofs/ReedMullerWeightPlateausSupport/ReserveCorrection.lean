import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.AnnularPrefix
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ReserveGadgets

/-! Exact correction of a lattice-compatible deficit by the Reed–Muller reserves. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open CssStabilizerGvBarriers ReedMullerGeneralDmc Finset
open scoped BigOperators

/-- The concrete reserves correct every deficit between the valuation
budget and the fill capacity, provided it belongs to the full code's
weight lattice. The resulting correction vanishes on the main blocks. -/
theorem reserve_corrects_deficit {s r d Δ : ℕ}
    {V W M : Finset (BitVector (s+s))} {a : BitVector (s+s)}
    (hV : V ⊆ outsideTwoCylinders s) (ha : a ∈ V) (hW : W ⊆ outsideTwoCylinders s \ V)
    (hM : M = (outsideTwoCylinders s \ V) \ W) (hs : 4 ≤ s)
    (hm : 100 ≤ (s+s)+(r+d)) (hr : 49*((s+s)+(r+d)) ≤ 100*(r+(s+s)))
    (hL : 100*(s+s+Nat.clog 2 ((s+s)+(r+d))) ≤ (s+s)+(r+d))
    (hStart : reserveCorrectionStart ((s+s)+(r+d)) (r+(s+s)) ≤ d)
    (hΔ : 2^(reserveCorrectionStart ((s+s)+(r+d)) (r+(s+s))) ∣ Δ)
    (hMin : 3*(((s+s)+(r+d):ℕ):ℝ)/(2:ℝ)^((((s+s)+(r+d):ℕ):ℝ)/7) ≤
      (Δ:ℝ)/(2:ℝ)^((s+s)+(r+d)))
    (hMax : Δ ≤ 2^d*(fillPrefixPool (r := r) W).card) :
    ∃ z ∈ reedMullerCode ((s+s)+(r+d)) (r+(s+s)), rmWordWeight z = Δ ∧
      ∀ x ∈ prefixBlockRegion M, z x = 0 := by
  classical
  let m := (s+s)+(r+d)
  let R := r+(s+s)
  let j := reserveCorrectionStart m R
  obtain ⟨g,hgC,hgV,hgW,hgS,hgDis⟩ := exists_reserve_gadget_family (hV ha) hs hm hr hL
  have hD : (s+s)+(r+d)-(r+(s+s)) = d := by omega
  simp only [hD] at hgC hgV hgW hgS hgDis
  have hsum : (∑ i ∈ Ico j d, rmWordWeight (g i)) ≤ Δ := by
    have hsR := valuation_total_fraction_le (m := m) (g := fun i => rmWordWeight (g i))
      (show d ≤ m by dsimp [m]; omega) hgW
    have h := (div_le_div_iff_of_pos_right (by positivity : 0 < (2:ℝ)^m)).1 (hsR.trans hMin)
    exact_mod_cast h
  have prefix_in_main {x : BitVector m} (hx : x ∈ prefixBlockRegion M) :
      reservePrefix (show s+s ≤ m by dsimp [m]; omega) x ∈ M := by
    obtain ⟨b,hb,y,rfl⟩ := hx
    rwa [reservePrefix_append]
  have prefix_outside {b : BitVector (s+s)} (hb : b ∈ M) :
      b ∈ outsideTwoCylinders s ∧ b ≠ a ∧ b ∉ W := by
    rw [hM] at hb
    obtain ⟨hbV,hbW⟩ := Finset.mem_sdiff.1 hb
    exact ⟨(Finset.mem_sdiff.1 hbV).1,
      fun he => (Finset.mem_sdiff.1 hbV).2 (he.symm ▸ ha),hbW⟩
  have fill_outside {b : BitVector (s+s) × BitVector r} (hb : b ∈ fillPrefixPool W) :
      b.1 ∈ outsideTwoCylinders s ∧ b.1 ≠ a := by
    have hbW : b.1 ∈ W := (Finset.mem_product.1 hb).1
    obtain ⟨hbA,hbV⟩ := Finset.mem_sdiff.1 (hW hbW)
    exact ⟨hbA,fun he => hbV (he.symm ▸ ha)⟩
  refine fill_exact_disjoint_reserve (reedMullerCode m R) (prefixBlockRegion M)
    g (fillPrefixAtom (d := d)) (fillPrefixPool W) hStart hΔ hsum hMax hgC
    (fun b _ => (fillPrefixAtom_mem_and_weight b).1) hgV
    (fun b _ => (fillPrefixAtom_mem_and_weight b).2) ?_ ?_ hgDis
    (fun _ _ _ _ h x => fillPrefixAtoms_disjoint h x) ?_
  · intro i hi x hx
    obtain ⟨hA,hne,_⟩ := prefix_outside (prefix_in_main hx)
    exact hgS i hi x hA hne
  · intro b hb x hx
    have hbW : b.1 ∈ W := (Finset.mem_product.1 hb).1
    have hxW := (prefix_outside (prefix_in_main hx)).2.2
    exact fillPrefixAtom_zero_of_reservePrefix_ne b x (fun he => hxW (he.symm ▸ hbW))
  · intro i hi b hb x
    by_cases he : reservePrefix (show s+s ≤ m by dsimp [m]; omega) x = b.1
    · obtain ⟨hA,hne⟩ := fill_outside hb
      exact Or.inl (hgS i hi x (he.symm ▸ hA) (he.symm ▸ hne))
    · exact Or.inr (fillPrefixAtom_zero_of_reservePrefix_ne b x he)

open Lean in
run_cmd do
  for ax in ← collectAxioms ``reserve_corrects_deficit do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in reserve correction"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
