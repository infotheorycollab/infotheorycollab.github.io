import InfoTheory.PaperProofs.ZeroErrorMacAdderSupport.Pentagon
import InfoTheory.PaperProofs.ZeroErrorMacAdderSmallLength

/-!
# Six-bit certificate for the pentagon construction

Checks the induced pentagon and isolated vertices of the twelve-word seed,
and derives the exact finite-length counts.
-/

open InfoTheory

namespace InfoTheory.PaperProofs.ZeroErrorMacAdder

section SixBitCertificate

open ZeroErrorMacAdderSmallLength

/-- The isolated vertices of the six-bit construction. -/
def pentagonSeedK : Finset (Fin 6 → Fin 2) :=
  ({0, 13, 14, 19, 22, 25, 31, 32, 38, 41, 44, 45, 46, 49, 50, 51, 54, 57} : Finset ℕ).image bits

private def pentagonSeedMap (i : ZMod 5) : Fin 6 → Fin 2 :=
  bits (![23, 27, 29, 15, 30] (i : Fin 5))

/-- The five vertices, in cyclic order. -/
def pentagonSeedP : ZMod 5 ↪ (Fin 6 → Fin 2) :=
  ⟨pentagonSeedMap, by decide +kernel⟩

theorem pentagonSeedK_card : pentagonSeedK.card = 18 := by decide +kernel

theorem pentagonSeed_disjoint : Disjoint pentagonSeedK (Finset.univ.map pentagonSeedP) := by
  decide +kernel

private def seedAdjacent (x y : Fin 6 → Fin 2) : Prop :=
  x ≠ y ∧ ∃ a ∈ codeA, ∃ a' ∈ codeA, ∀ i : Fin 6,
    (a i).val + (x i).val = (a' i).val + (y i).val

private instance (x y : Fin 6 → Fin 2) : Decidable (seedAdjacent x y) := by
  unfold seedAdjacent
  infer_instance

private def seedWordValue (x : Fin 6 → Fin 2) : ℤ :=
  signature (x, fun _ => 0)

private theorem seedWordValue_add (x y : Fin 6 → Fin 2) :
    seedWordValue x + seedWordValue y = (signature (x, y) : ℤ) := by
  simp only [seedWordValue, signature, Fin.val_zero, Nat.add_zero, Nat.cast_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

private def firstUserDifferences : Finset ℤ :=
  (codeA ×ˢ codeA).image fun p => seedWordValue p.1 - seedWordValue p.2

private def isolatedDifferences : Finset ℤ :=
  ((pentagonSeedK ×ˢ (pentagonSeedK ∪ Finset.univ.map pentagonSeedP)).filter
    fun p => p.1 ≠ p.2).image fun p => seedWordValue p.2 - seedWordValue p.1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem seedDifferences_disjoint : Disjoint firstUserDifferences isolatedDifferences := by
  decide +kernel

theorem pentagonSeed_isolated :
    ∀ x ∈ pentagonSeedK, ∀ y ∈ pentagonSeedK ∪ Finset.univ.map pentagonSeedP,
      ¬ (collisionGraph codeA).Adj x y := by
  intro x hx y hy ⟨hne, a, ha, a', ha', hsum⟩
  have hs : signature (a, x) = signature (a', y) := by
    unfold signature
    exact Finset.sum_congr rfl fun i _ => congrArg (fun n : ℕ => n * 3 ^ i.val) (hsum i)
  have hv : seedWordValue a + seedWordValue x = seedWordValue a' + seedWordValue y := by
    rw [seedWordValue_add a x, seedWordValue_add a' y, hs]
  have hd : seedWordValue a - seedWordValue a' = seedWordValue y - seedWordValue x := by omega
  have haDiff : seedWordValue a - seedWordValue a' ∈ firstUserDifferences :=
    Finset.mem_image.mpr ⟨(a, a'), Finset.mem_product.mpr ⟨ha, ha'⟩, rfl⟩
  have hxyDiff : seedWordValue a - seedWordValue a' ∈ isolatedDifferences :=
    Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne⟩,
      hd.symm⟩
  exact Finset.disjoint_left.mp seedDifferences_disjoint haDiff hxyDiff

private def seedCycle : Prop :=
  ∀ x y, seedAdjacent (pentagonSeedP x) (pentagonSeedP y) ↔ (cycleGraph 5).Adj x y

private instance : Decidable seedCycle := by
  unfold seedCycle
  refine @Fintype.decidableForallFintype _ _ (fun x => ?_) inferInstance
  refine @Fintype.decidableForallFintype _ _ (fun y => ?_) inferInstance
  letI : Decidable ((cycleGraph 5).Adj x y) := Known.cycleGraph_decAdj 5 x y
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem pentagonSeed_cycle :
    ∀ x y, (collisionGraph codeA).Adj (pentagonSeedP x) (pentagonSeedP y) ↔
      (cycleGraph 5).Adj x y := by
  change seedCycle
  decide +kernel

/-- The exact logarithmic asymptotic lower bound in the six-bit specialization. -/
theorem pentagonSeed_sum_capacity_lower :
    log2 (12 * (18 + Real.sqrt 5)) / 6 ≤ zeroErrorAdderMACSumCapacity := by
  have hA : codeA.Nonempty := Finset.card_pos.mp (by rw [codeA_card]; decide)
  simpa only [codeA_card, pentagonSeedK_card, Nat.cast_ofNat] using
    pentagon_sum_capacity_lower (d := 6) (by decide) codeA pentagonSeedK hA pentagonSeedP
      pentagonSeed_disjoint pentagonSeed_isolated pentagonSeed_cycle

/-- The twelve-use code pair has exactly 144 and 401 words. -/
theorem pentagonSeed_length_twelve :
    ∃ B : Finset (Fin 12 → Fin 2),
      IsAdderMACCode 12 (adderBlockPower codeA 2) B ∧
      (adderBlockPower codeA 2).card = 144 ∧ B.card = 401 ∧
      (adderBlockPower codeA 2).card * B.card = 57744 ∧
      240 ^ 2 < (adderBlockPower codeA 2).card * B.card := by
  obtain ⟨B, hB, hcard, _⟩ := pentagon_ud_count codeA pentagonSeedK pentagonSeedP
    pentagonSeed_disjoint pentagonSeed_isolated pentagonSeed_cycle 2
  have hA : (adderBlockPower codeA 2).card = 144 := by
    norm_num [adderBlockPower_card, codeA_card]
  have hBc : B.card = 401 := by
    rw [hcard, pentagonSeedK_card]
    decide +kernel
  refine ⟨B, hB, hA, hBc, ?_⟩
  rw [hA, hBc]
  decide +kernel

/-- The exact second-user word count used in the length-84 rate certificate. -/
theorem pentagonSeed_length_eighty_four :
    ∃ B : Finset (Fin 84 → Fin 2),
      IsAdderMACCode 84 (adderBlockPower codeA 14) B ∧
      (adderBlockPower codeA 14).card = 12 ^ 14 ∧ B.card = 1832089192310293313 := by
  obtain ⟨B, hB, hcard, _⟩ := pentagon_ud_count codeA pentagonSeedK pentagonSeedP
    pentagonSeed_disjoint pentagonSeed_isolated pentagonSeed_cycle 14
  refine ⟨B, hB, by rw [adderBlockPower_card, codeA_card], ?_⟩
  rw [hcard, pentagonSeedK_card]
  decide +kernel

end SixBitCertificate

end InfoTheory.PaperProofs.ZeroErrorMacAdder
