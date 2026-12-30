import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.BiasFactors
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.GadgetAdjustment
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ReserveAtoms

/-! The exact weight of the three independent monomials in a valuation gadget. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open CssStabilizerGvBarriers ReedMullerGeneralDmc Finset
open scoped BigOperators

private abbrev GadgetInputs (u v w k : ℕ) :=
  BitVector u × (BitVector v × (BitVector w × BitVector k))

/-- The three monomials use the first three independent bit blocks. The
last block contains the free coordinates left unused by the gadget. -/
noncomputable def mixedTripleWord {u v w k : ℕ} (x : GadgetInputs u v w k) : ZMod 2 :=
  (∏ i, x.1 i) + ((∏ i, x.2.1 i) + (∏ i, x.2.2.1 i))

private theorem zero_word_bias (k : ℕ) :
    booleanBias (fun _ : BitVector k => (0:ZMod 2)) = 1 := by
  have hz : (Fintype.card (BitVector k) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (BitVector k) ≠ 0)
  unfold booleanBias
  simp only [signChar_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,div_self hz]

theorem mixedTripleWord_bias (u v w k : ℕ) :
    booleanBias (mixedTripleWord (u := u) (v := v) (w := w) (k := k)) =
      (1-2/(2:ℝ)^u)*((1-2/(2:ℝ)^v)*(1-2/(2:ℝ)^w)) := by
  have hadd : mixedTripleWord (u := u) (v := v) (w := w) (k := k) =
      fun p : GadgetInputs u v w k =>
        (∏ i, p.1 i) + ((∏ i, p.2.1 i) + ((∏ i, p.2.2.1 i) + (0:ZMod 2))) := by
    funext p; simp [mixedTripleWord]
  rw [hadd,
    booleanBias_product (fun x : BitVector u => ∏ i, x i)
      (fun q : BitVector v × (BitVector w × BitVector k) => (∏ i, q.1 i) + ((∏ i, q.2.1 i) + (0:ZMod 2))),
    booleanBias_product (fun x : BitVector v => ∏ i, x i)
      (fun q : BitVector w × BitVector k => (∏ i, q.1 i) + (0:ZMod 2)),
    booleanBias_product (fun x : BitVector w => ∏ i, x i) (fun _ : BitVector k => (0:ZMod 2)),
    all_bit_product_bias,all_bit_product_bias,all_bit_product_bias,zero_word_bias,mul_one]

/-- The XOR weight factors into the multiplicity of the unused cube and
the integer bracket determining its exact two-adic valuation. -/
theorem mixedTripleWord_weight (u v w k : ℕ) :
    (((Finset.univ : Finset (GadgetInputs u v w k)).filter
      fun x => mixedTripleWord x = 1).card : ℤ) =
      (2:ℤ)^k * tripleMonomialWeight u v w := by
  classical
  let N := ((2:ℝ)^u)*(((2:ℝ)^v)*(((2:ℝ)^w)*((2:ℝ)^k)))
  let c := ((Finset.univ : Finset (GadgetInputs u v w k)).filter
    fun x => mixedTripleWord x = 1).card
  let B := (1-2/(2:ℝ)^u)*((1-2/(2:ℝ)^v)*(1-2/(2:ℝ)^w))
  have hCard (n : ℕ) : Fintype.card (BitVector n) = 2^n := by
    simp [BitVector,ZMod.card]
  have hSize : (Fintype.card (GadgetInputs u v w k) : ℝ) = N := by
    simp only [GadgetInputs,Fintype.card_prod,hCard,N,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hb := mixedTripleWord_bias u v w k
  rw [booleanBias_eq_one_sub_fraction,hSize] at hb
  change 1 - 2*(c:ℝ)/N = B at hb
  rw [mul_div_assoc] at hb
  have hc : (c:ℝ) = ((1-B)/2)*N := by
    have hN : N ≠ 0 := by dsimp [N]; positivity
    exact (div_eq_iff hN).1 (by linarith)
  have he : (c:ℝ) = (2:ℝ)^k *
      ((2:ℝ)^(u+v) + (2:ℝ)^(v+w) + (2:ℝ)^(w+u)
        - 2*((2:ℝ)^u + (2:ℝ)^v + (2:ℝ)^w) + 4) := by
    rw [hc]
    dsimp [B,N]
    simp only [pow_add]
    field_simp <;> ring
  change (c:ℤ) = (2:ℤ)^k * tripleMonomialWeight u v w
  unfold tripleMonomialWeight
  exact_mod_cast he

private def gadgetBlockOne (u v w k : ℕ) : Fin u ↪ Fin (u+(v+(w+k))) :=
  Fin.castAddEmb (v+(w+k))

private def gadgetBlockTwo (u v w k : ℕ) : Fin v ↪ Fin (u+(v+(w+k))) :=
  (Fin.castAddEmb (w+k)).trans (Fin.natAddEmb u)

private def gadgetBlockThree (u v w k : ℕ) : Fin w ↪ Fin (u+(v+(w+k))) :=
  ((Fin.castAddEmb k).trans (Fin.natAddEmb v)).trans (Fin.natAddEmb u)

/-- The mixed triple on the actual Reed–Muller evaluation cube. -/
noncomputable def tripleGadgetWord (u v w k : ℕ) (x : BitVector (u+(v+(w+k)))) : ZMod 2 :=
  (∏ i, x (gadgetBlockOne u v w k i)) +
    ((∏ i, x (gadgetBlockTwo u v w k i)) + (∏ i, x (gadgetBlockThree u v w k i)))

theorem tripleGadgetWord_mem {u v w k r : ℕ} (hu : u ≤ r) (hv : v ≤ r) (hw : w ≤ r) :
    tripleGadgetWord u v w k ∈ reedMullerCode (u+(v+(w+k))) r := by
  classical
  let N := u+(v+(w+k))
  have hmon {d : ℕ} (e : Fin d ↪ Fin N) (hd : d ≤ r) :
      (fun x : BitVector N => ∏ i, x (e i)) ∈ reedMullerCode N r := by
    apply Submodule.subset_span
    refine ⟨Finset.univ.map e,by simpa using hd,?_⟩
    funext x
    simp only [rmMonomial,Finset.prod_map]
  exact Submodule.add_mem _ (hmon (gadgetBlockOne u v w k) hu)
    (Submodule.add_mem _ (hmon (gadgetBlockTwo u v w k) hv)
      (hmon (gadgetBlockThree u v w k) hw))

private def gadgetInputEquiv (u v w k : ℕ) :
    GadgetInputs u v w k ≃ BitVector (u+(v+(w+k))) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _)
    (Fin.appendEquiv w k)).trans (Fin.appendEquiv v (w+k)))).trans (Fin.appendEquiv u (v+(w+k)))

private theorem tripleGadgetWord_reindex {u v w k : ℕ} (p : GadgetInputs u v w k) :
    tripleGadgetWord u v w k (gadgetInputEquiv u v w k p) = mixedTripleWord p := by
  change tripleGadgetWord u v w k
    (Fin.append p.1 (Fin.append p.2.1 (Fin.append p.2.2.1 p.2.2.2))) = _
  unfold tripleGadgetWord mixedTripleWord
  simp only [gadgetBlockOne,gadgetBlockTwo,gadgetBlockThree,Function.Embedding.trans_apply,
    Fin.coe_castAddEmb,Fin.natAddEmb_apply,Fin.append_left,Fin.append_right]

theorem tripleGadgetWord_weight (u v w k : ℕ) :
    (rmWordWeight (tripleGadgetWord u v w k) : ℤ) =
      (2:ℤ)^k * tripleMonomialWeight u v w := by
  classical
  let e := (gadgetInputEquiv u v w k).subtypeEquiv
    (p := fun x => mixedTripleWord x = 1)
    (q := fun x => tripleGadgetWord u v w k x = 1)
    (fun p => by rw [tripleGadgetWord_reindex])
  have h := Fintype.card_congr e
  rw [Fintype.card_subtype,Fintype.card_subtype] at h
  unfold rmWordWeight
  rw [← h]
  exact mixedTripleWord_weight u v w k

/-- With at least three bits in every monomial block, the weight has
exactly k+2 factors of two. -/
theorem tripleGadgetWord_weight_valuation {u v w k : ℕ}
    (hu : 3 ≤ u) (hv : 3 ≤ v) (hw : 3 ≤ w) :
    2^(k+2) ∣ rmWordWeight (tripleGadgetWord u v w k) ∧
      ¬ 2^(k+3) ∣ rmWordWeight (tripleGadgetWord u v w k) := by
  obtain ⟨h4,h8⟩ := tripleMonomialWeight_exact_two hu hv hw
  constructor
  · have h : (2:ℤ)^(k+2) ∣ (rmWordWeight (tripleGadgetWord u v w k) : ℤ) := by
      rw [tripleGadgetWord_weight,pow_add,show (2:ℤ)^2 = 4 by norm_num]
      exact mul_dvd_mul_left _ h4
    exact_mod_cast h
  · intro h
    have hZ : (2:ℤ)^(k+3) ∣ (rmWordWeight (tripleGadgetWord u v w k) : ℤ) := by
      exact_mod_cast h
    rw [tripleGadgetWord_weight,pow_add,show (2:ℤ)^3 = 8 by norm_num] at hZ
    exact h8 ((mul_dvd_mul_iff_left (by positivity : (2:ℤ)^k ≠ 0)).1 hZ)

theorem tripleGadgetWord_weight_upper (u v w k : ℕ) :
    rmWordWeight (tripleGadgetWord u v w k) ≤
      2^k*(2^(u+v)+2^(v+w)+2^(w+u)) := by
  have hpos (n : ℕ) : (1:ℤ) ≤ 2^n := by
    have hp : (0:ℤ) < 2^n := by positivity
    omega
  have hsum : tripleMonomialWeight u v w ≤
      (2:ℤ)^(u+v)+2^(v+w)+2^(w+u) := by
    unfold tripleMonomialWeight
    linarith [hpos u,hpos v,hpos w]
  have h := mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℤ) ≤ 2^k)
  rw [← tripleGadgetWord_weight] at h
  exact_mod_cast h

/-- Prefixing the triple gadget fixes its subblock without changing its
weight valuation, and charges precisely the prefix length to the order. -/
theorem prefixedTripleGadget_mem_weight_valuation {t u v w k r : ℕ} (a : BitVector t)
    (hu : 3 ≤ u) (hv : 3 ≤ v) (hw : 3 ≤ w) (hur : u ≤ r) (hvr : v ≤ r) (hwr : w ≤ r) :
    prefixWord a (tripleGadgetWord u v w k) ∈ reedMullerCode (t+(u+(v+(w+k)))) (r+t) ∧
      2^(k+2) ∣ rmWordWeight (prefixWord a (tripleGadgetWord u v w k)) ∧
      ¬ 2^(k+3) ∣ rmWordWeight (prefixWord a (tripleGadgetWord u v w k)) := by
  refine ⟨prefixWord_mem a (tripleGadgetWord_mem hur hvr hwr),?_⟩
  rw [prefixWord_weight]
  exact tripleGadgetWord_weight_valuation hu hv hw

open Lean in
run_cmd do
  for name in #[``mixedTripleWord_bias, ``mixedTripleWord_weight, ``tripleGadgetWord_mem,
      ``tripleGadgetWord_weight, ``tripleGadgetWord_weight_valuation,
      ``tripleGadgetWord_weight_upper, ``prefixedTripleGadget_mem_weight_valuation] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
