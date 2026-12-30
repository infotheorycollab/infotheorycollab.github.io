import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.CitedInputs
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-!
# Isometric inclusion of Hamming space into a Johnson layer
-/

namespace InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open InfoTheory InfoTheory.Known

/-- Map a word to one point in each of the (k) disjoint alphabet blocks. -/
theorem exists_hamming_johnson_isometric (r k q : ℕ) (hq : 1 ≤ q) (hkq_le : k * q ≤ r) :
    ∃ e : (Fin k → Fin q) → JohnsonVertex r k, Function.Injective e ∧
      ∀ x y, k - ((e x).1 ∩ (e y).1).card = hammingDist x y := by
  classical
  -- Embedding: x : Fin k → Fin q ↦ { ⟨i * q + (x i).1, ...⟩ | i : Fin k }
  let elem : (Fin k → Fin q) → Fin k → Fin r := fun x i =>
    ⟨i.1 * q + (x i).1, by
      have h1 : i.1 * q + (x i).1 < (i.1 + 1) * q := by
        rw [Nat.add_mul, one_mul]; omega
      have h2 : (i.1 + 1) * q ≤ k * q := Nat.mul_le_mul_right q i.2
      omega⟩
  have helem_inj : ∀ x : Fin k → Fin q, Function.Injective (elem x) := by
    intro x i j h
    have hval : i.1 * q + (x i).1 = j.1 * q + (x j).1 := congrArg Fin.val h
    have hdiv1 : (i.1 * q + (x i).1) / q = i.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < q), Nat.div_eq_of_lt (x i).2, zero_add]
    have hdiv2 : (j.1 * q + (x j).1) / q = j.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < q), Nat.div_eq_of_lt (x j).2, zero_add]
    exact Fin.ext (by rw [← hdiv1, hval, hdiv2])
  let emb : (Fin k → Fin q) → JohnsonVertex r k := fun x =>
    ⟨Finset.univ.image (elem x), by
      rw [Finset.card_image_of_injective _ (helem_inj x), Finset.card_univ, Fintype.card_fin]⟩
  have hemb_inj : Function.Injective emb := by
    intro x y h
    have hset : Finset.univ.image (elem x) = Finset.univ.image (elem y) := congrArg Subtype.val h
    ext i
    have hmem : elem x i ∈ Finset.univ.image (elem y) := hset ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
    have hval : j.1 * q + (y j).1 = i.1 * q + (x i).1 := congrArg Fin.val hj
    have hdiv1 : (j.1 * q + (y j).1) / q = j.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < q), Nat.div_eq_of_lt (y j).2, zero_add]
    have hdiv2 : (i.1 * q + (x i).1) / q = i.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < q), Nat.div_eq_of_lt (x i).2, zero_add]
    have hij : j = i := Fin.ext (by rw [← hdiv1, hval, hdiv2])
    subst hij
    omega
  have hemb_dist : ∀ x y : Fin k → Fin q,
      k - ((emb x).1 ∩ (emb y).1).card = hammingDist x y := by
    intro x y
    have hinter : (emb x).1 ∩ (emb y).1 = (Finset.univ.filter (fun i : Fin k => x i = y i)).image (elem x) := by
      ext z
      simp only [emb, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
        have hval : j.1 * q + (y j).1 = i.1 * q + (x i).1 := congrArg Fin.val hj
        have hdiv1 : (j.1 * q + (y j).1) / q = j.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < q), Nat.div_eq_of_lt (y j).2, zero_add]
        have hdiv2 : (i.1 * q + (x i).1) / q = i.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < q), Nat.div_eq_of_lt (x i).2, zero_add]
        have hij : j = i := Fin.ext (by rw [← hdiv1, hval, hdiv2])
        subst hij
        exact ⟨j, Fin.ext (by omega), rfl⟩
      · rintro ⟨i, hxy, rfl⟩
        exact ⟨⟨i, rfl⟩, ⟨i, Fin.ext (by simp [elem, hxy])⟩⟩
    rw [hinter, Finset.card_image_of_injective _ (helem_inj x)]
    unfold hammingDist
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun i : Fin k => x i = y i)
    simp only [Finset.card_univ, Fintype.card_fin, ← ne_eq] at hcomp
    omega
  exact ⟨emb, hemb_inj, hemb_dist⟩

/-- The complement theta transfer follows from the isometric inclusion and the two
vertex-transitive theta products. -/
theorem random_embedding_transfer (hLovasz : LovaszComplementBounds)
    (k q : ℕ) (D : Finset ℕ) (hq : 2 ≤ q) :
    lovaszTheta (johnsonGraph (k * q) k D)ᶜ ≤
      ((Nat.choose (k * q) k : ℝ) / ((q : ℝ) ^ k)) * lovaszTheta (hammingGraph k q D)ᶜ := by
  let H := hammingGraph k q D
  let J := johnsonGraph (k * q) k D
  let : Nonempty (Fin k → Fin q) := ⟨fun _ => ⟨0, by omega⟩⟩
  obtain ⟨e, he, hDist⟩ := exists_hamming_johnson_isometric (k * q) k q (by omega) le_rfl
  let : Nonempty (JohnsonVertex (k * q) k) := ⟨e (Classical.arbitrary (Fin k → Fin q))⟩
  have hTheta : lovaszTheta H ≤ lovaszTheta J := by
    apply lovaszTheta_le_of_embedding e he
    intro x y hH hJ
    exact hH ⟨fun h => hJ.1 (congrArg e h), by rw [← hDist x y]; exact hJ.2⟩
  have hJc : 0 ≤ lovaszTheta Jᶜ :=
    (Nat.cast_nonneg _).trans (indepNumber_le_lovaszTheta Jᶜ)
  have hHc : 0 ≤ lovaszTheta Hᶜ :=
    (Nat.cast_nonneg _).trans (indepNumber_le_lovaszTheta Hᶜ)
  have hProdH : lovaszTheta H * lovaszTheta Hᶜ = (q : ℝ) ^ k := hLovasz.hamming_vt k q D
  have hProdJ : lovaszTheta J * lovaszTheta Jᶜ = (Nat.choose (k * q) k : ℝ) :=
    hLovasz.johnson_vt (k * q) k D
  have hqPow : 0 < (q : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (by omega)) k
  change lovaszTheta Jᶜ ≤ ((Nat.choose (k * q) k : ℝ) / (q : ℝ) ^ k) * lovaszTheta Hᶜ
  rw [div_mul_eq_mul_div, le_div_iff₀ hqPow, ← hProdH]
  calc
    _ = (lovaszTheta H * lovaszTheta Jᶜ) * lovaszTheta Hᶜ := by ring
    _ ≤ (lovaszTheta J * lovaszTheta Jᶜ) * lovaszTheta Hᶜ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTheta hJc) hHc
    _ = _ := by rw [hProdJ]

end InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open Lean InfoTheory.PaperProofs.ShannonCapacityComplementProduct in
run_cmd do
  for decl in [``exists_hamming_johnson_isometric, ``random_embedding_transfer] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
