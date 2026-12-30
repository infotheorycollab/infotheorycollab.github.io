import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.Doubling
import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.MultiplicityRigid

/-!
# Coordinate doubling at small radius, and minimal length at `R = 3`

* `doubled_radius_small`: for a full-support binary linear code with `R ≤ 2`,
  `R(Dᵢ(C)) = min(R + 1, ⌈N⁽ⁱ⁾(C)/2⌉)` and both twins are acceptable in `Dᵢ(C)`.
* `doubled_length_R3`: if `R(Dᵢ(C)) = 3` (e.g. `R(C) = R(Dᵢ(C)) = 3`) and the twins are unacceptable in `Dᵢ(C)`,
  then `n ≥ 12` (Theorem 1(a) and 1(d) applied to `Dᵢ(C)`).
-/

namespace InfoTheory.PaperProofs.NormalityBinaryLinearCodes

open InfoTheory InfoTheory.Problems.NormalityBinaryLinearCodes
open InfoTheory.Known.Certificates.NormalityBinaryLinearCodes

variable {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n)

theorem fullSupport_doubled (hC : FullSupport C) : FullSupport (doubled C i) := by
  intro k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · obtain ⟨c, hc, hci⟩ := hC i
    exact ⟨dbl i c, Submodule.mem_map_of_mem hc, by rw [dbl_last]; exact hci⟩
  · obtain ⟨c, hc, hcj⟩ := hC j
    exact ⟨dbl i c, Submodule.mem_map_of_mem hc, by rw [dbl_castSucc]; exact hcj⟩

/-- In `Dᵢ(C)` the twins `i` and `n + 1` lie in one repetition class, so `t ≥ 2`. -/
theorem two_le_card_repClass_doubled :
    2 ≤ (repClass (doubled C i) (Fin.castSucc i)).card := by
  classical
  have hsub : ({Fin.castSucc i, Fin.last n} : Finset (Fin (n + 1))) ⊆
      repClass (doubled C i) (Fin.castSucc i) := by
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact self_mem_repClass _ _
    · rw [Finset.mem_singleton.1 hk]
      refine mem_repClass.2 fun Y hY => ?_
      obtain ⟨c, -, rfl⟩ := Submodule.mem_map.1 hY
      rw [dbl_last, dbl_castSucc]
  have hne : Fin.castSucc i ≠ Fin.last n := (Fin.castSucc_lt_last i).ne
  have h2 : ({Fin.castSucc i, Fin.last n} : Finset (Fin (n + 1))).card = 2 :=
    Finset.card_pair hne
  exact h2 ▸ Finset.card_le_card hsub

theorem normAt_le_three_nat {m : ℕ} (D : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hD : FullSupport D) (k : Fin m) {M : ℕ} (hM : normAt D k = M) :
    M ≤ max (2 * coveringRadius D + 1) (3 * coveringRadius D + 1 - (repClass D k).card) := by
  have h := normAt_le_three D hD k
  rw [hM] at h
  exact_mod_cast h

/-- **Coordinate doubling for `R ≤ 2`.**  Every full-support binary linear code with `R ≤ 2`
satisfies `R(Dᵢ(C)) = min(R + 1, ⌈N⁽ⁱ⁾(C)/2⌉)`, and both twins are acceptable in `Dᵢ(C)`. -/
theorem doubled_radius_small (hC : FullSupport C) (hR : coveringRadius C ≤ 2) (N : ℕ)
    (hN : normAt C i = N) :
    coveringRadius (doubled C i) = min (coveringRadius C + 1) ((N + 1) / 2) ∧
      Acceptable (doubled C i) (Fin.castSucc i) ∧ Acceptable (doubled C i) (Fin.last n) := by
  have hD := fullSupport_doubled C i hC
  have ht' := two_le_card_repClass_doubled C i
  have ht : 1 ≤ (repClass C i).card := Finset.card_pos.2 ⟨i, self_mem_repClass C i⟩
  obtain ⟨h1, h2, h3⟩ := coveringRadius_doubled C i hC N hN
  have hlow : 2 * coveringRadius C ≤ N := by
    have := two_mul_coveringRadius_le_normAt C i
    rw [hN] at this
    exact_mod_cast this
  have hup := normAt_le_three_nat C hC i hN
  have hNd : normAt (doubled C i) (Fin.castSucc i) = ((N + 1 : ℕ) : ℕ∞) := by
    rw [normAt_doubled C i hC (Or.inl rfl), hN]; push_cast; rfl
  have hupD := normAt_le_three_nat (doubled C i) hD (Fin.castSucc i) hNd
  have hacc : N ≤ 2 * coveringRadius (doubled C i) := by omega
  refine ⟨by omega, (acceptable_doubled_iff C i hC N hN (Or.inl rfl)).2 hacc,
    (acceptable_doubled_iff C i hC N hN (Or.inr rfl)).2 hacc⟩

/-- **Minimal length at `R = 3`.**  If doubling coordinate `i` of a full-support binary linear
code gives `R(Dᵢ(C)) = 3` (in particular when `R(C) = 3` is preserved) and makes the twins
unacceptable, then `n ≥ 12`: the twin class of `Dᵢ(C)` has multiplicity exactly `2 = R - 1` (Theorem 1(a)), so
Theorem 1(d) gives `n + 1 ≥ 3R + 4 = 13`. -/
theorem doubled_length_R3 (hC : FullSupport C)
    (hRD : coveringRadius (doubled C i) = 3)
    (hbad : ¬ Acceptable (doubled C i) (Fin.castSucc i)) : 12 ≤ n := by
  have hD := fullSupport_doubled C i hC
  have ht' := two_le_card_repClass_doubled C i
  have hle := normAt_le_three (doubled C i) hD (Fin.castSucc i)
  have ht2 : (repClass (doubled C i) (Fin.castSucc i)).card ≤ 2 := by
    by_contra hgt
    apply hbad
    unfold Acceptable
    refine hle.trans ?_
    rw [hRD]
    have : max (2 * 3 + 1) (3 * 3 + 1 - (repClass (doubled C i) (Fin.castSucc i)).card) =
        2 * 3 + 1 := by omega
    rw [this]; push_cast; rfl
  have hcard : (repClass (doubled C i) (Fin.castSucc i)).card + 1 =
      coveringRadius (doubled C i) := by omega
  have := (rigidity (doubled C i) hD (Fin.castSucc i) hcard hbad).2.1
  omega

end InfoTheory.PaperProofs.NormalityBinaryLinearCodes
