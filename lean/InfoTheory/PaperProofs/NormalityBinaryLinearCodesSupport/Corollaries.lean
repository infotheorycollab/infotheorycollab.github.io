import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.Distance2
import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.CitedInputs

/-!
# Theorem 4(c), "in particular" clauses

* every nonzero even binary linear code with `d ≥ 2R - 2` is normal;
* every nonzero self-orthogonal binary linear code with `R ≤ 4` is normal.

Identically zero coordinates are deleted one at a time (Graham–Sloane 1985, Theorem 5(i),
proved in the certificate as `isNormal_of_isNormal_puncture`); the full-support case uses
Theorem 4 for `R ≥ 3` and the cited input `LowRadiusNormal` for `R ≤ 3`.
-/

namespace InfoTheory.PaperProofs.NormalityBinaryLinearCodes

open InfoTheory InfoTheory.Problems.NormalityBinaryLinearCodes
open InfoTheory.Known.Certificates.NormalityBinaryLinearCodes
open InfoTheory.PaperProofs.NormalityConstantBlock InfoTheory.PaperProofs.NormalityHalfFlip

/-- Puncturing an identically zero coordinate lowers the covering radius. -/
theorem coveringRadius_puncture_lt {m : ℕ} {C : Submodule (ZMod 2) (Fin (m + 1) → ZMod 2)}
    {j : Fin (m + 1)} (hj : ∀ c ∈ C, c j = 0) :
    coveringRadius (C.map (puncture j)) + 1 ≤ coveringRadius C := by
  set C' := C.map (puncture j)
  obtain ⟨x', hx'⟩ := exists_far C'
  refine le_coveringRadius_of (x := Fin.insertNth j 1 x') fun c hc => ?_
  have hpc : puncture j c ∈ C' := Submodule.mem_map_of_mem hc
  have hpx : puncture j (Fin.insertNth j 1 x') = x' := by
    funext k; simp [puncture_apply]
  have h1 : (if (1 : ZMod 2) ≠ 0 then 1 else 0 : ℕ) = 1 := by decide
  rw [dist_eq_puncture j, hpx, Fin.insertNth_apply_same, hj c hc, h1]
  have := hx' _ hpc
  omega

theorem weight_puncture {m : ℕ} (j : Fin (m + 1)) {c : Fin (m + 1) → ZMod 2} (hc : c j = 0) :
    weight (puncture j c) = weight c := by
  rw [weight_eq_dist_zero, weight_eq_dist_zero, dist_eq_puncture j 0 c, hc]
  simp only [ne_eq, Pi.zero_apply, not_true_eq_false, if_false, zero_add]
  rfl

theorem puncture_ne_zero {m : ℕ} (j : Fin (m + 1)) {c : Fin (m + 1) → ZMod 2} (hc : c j = 0)
    (hc0 : c ≠ 0) : puncture j c ≠ 0 := by
  intro h; apply hc0
  funext k
  by_cases hk : k = j
  · subst hk; exact hc
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
    exact congrFun h l

theorem map_puncture_ne_bot {m : ℕ} {C : Submodule (ZMod 2) (Fin (m + 1) → ZMod 2)}
    {j : Fin (m + 1)} (hj : ∀ c ∈ C, c j = 0) (hC : C ≠ ⊥) : C.map (puncture j) ≠ ⊥ := by
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  intro hbot
  have : puncture j c ∈ C.map (puncture j) := Submodule.mem_map_of_mem hc
  rw [hbot, Submodule.mem_bot] at this
  exact puncture_ne_zero j (hj c hc) hc0 this

/-- Reduction to full support for a property of codes stable under zero-coordinate deletion. -/
theorem isNormal_of_reduction (P : ∀ n : ℕ, Submodule (ZMod 2) (Fin n → ZMod 2) → Prop)
    (hP : ∀ (m : ℕ) (C : Submodule (ZMod 2) (Fin (m + 1) → ZMod 2)) (j : Fin (m + 1)),
      (∀ c ∈ C, c j = 0) → P (m + 1) C → P m (C.map (puncture j)))
    (hfull : ∀ (n : ℕ) (C : Submodule (ZMod 2) (Fin n → ZMod 2)), 0 < n → FullSupport C →
      P n C → IsNormal C) :
    ∀ (n : ℕ) (C : Submodule (ZMod 2) (Fin n → ZMod 2)), C ≠ ⊥ → P n C → IsNormal C := by
  intro n
  induction n with
  | zero =>
    intro C hC _
    exact absurd Submodule.eq_bot_of_subsingleton hC
  | succ m ih =>
    intro C hC hPC
    by_cases hz : ∀ i : Fin (m + 1), ∃ c ∈ C, c i ≠ 0
    · exact hfull (m + 1) C (Nat.succ_pos m) hz hPC
    · push Not at hz
      obtain ⟨j, hj⟩ := hz
      exact isNormal_of_isNormal_puncture hj (ih _ (map_puncture_ne_bot hj hC) (hP m C j hj hPC))

theorem fullSupport_pos {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (hn : 0 < n)
    (hC : FullSupport C) (hR : 3 ≤ coveringRadius C)
    (hd : ∀ c ∈ C, c ≠ 0 → 2 * coveringRadius C ≤ weight c + 2)
    (hno : ∀ c ∈ C, weight c + 1 ≠ 2 * coveringRadius C) : IsNormal C :=
  isNormal_of_dist C hC hR hd hno

/-- **Theorem 4(c), first corollary.**  Every nonzero even binary linear code with
`d ≥ 2R - 2` is normal (given the cited `R ≤ 3` input). -/
theorem isNormal_of_even (hcite : LowRadiusNormal) (n : ℕ)
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : C ≠ ⊥)
    (hev : ∀ c ∈ C, Even (weight c))
    (hd : ∀ c ∈ C, c ≠ 0 → 2 * coveringRadius C ≤ weight c + 2) : IsNormal C := by
  refine isNormal_of_reduction (fun n C => (∀ c ∈ C, Even (weight c)) ∧
      ∀ c ∈ C, c ≠ 0 → 2 * coveringRadius C ≤ weight c + 2) ?_ ?_ n C hC ⟨hev, hd⟩
  · intro m C j hj ⟨hev, hd⟩
    have hR := coveringRadius_puncture_lt hj
    refine ⟨fun c' hc' => ?_, fun c' hc' hc0 => ?_⟩
    · obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hc'
      rw [weight_puncture j (hj c hc)]; exact hev c hc
    · obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hc'
      rw [weight_puncture j (hj c hc)]
      have := hd c hc (fun h => hc0 (by rw [h, map_zero]))
      omega
  · intro n C hn hfs ⟨hev, hd⟩
    by_cases hR : coveringRadius C ≤ 3
    · exact hcite n C hn hfs hR
    · refine isNormal_of_dist C hfs (by omega) hd fun c hc h => ?_
      obtain ⟨k, hk⟩ := hev c hc
      omega

theorem selfOrth_even {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (hSO : SelfOrth C)
    {c : Fin n → ZMod 2} (hc : c ∈ C) : Even (weight c) := by
  have h := hSO c hc c hc
  have e : ∀ k, c k * c k = c k := fun k => by generalize c k = a; revert a; decide
  simp only [e] at h
  rw [sum_eq_weight] at h
  exact ZMod.natCast_eq_zero_iff_even.1 h

/-- **Theorem 4(c), second corollary.**  Every nonzero self-orthogonal binary linear code with
`R ≤ 4` is normal (given the cited `R ≤ 3` input). -/
theorem isNormal_of_selfOrth (hcite : LowRadiusNormal) (n : ℕ)
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : C ≠ ⊥) (hSO : SelfOrth C)
    (hR : coveringRadius C ≤ 4) : IsNormal C := by
  refine isNormal_of_reduction (fun n C => SelfOrth C ∧ coveringRadius C ≤ 4) ?_ ?_ n C hC
    ⟨hSO, hR⟩
  · intro m C j hj ⟨hSO, hR⟩
    have hR' := coveringRadius_puncture_lt hj
    refine ⟨fun a ha b hb => ?_, by omega⟩
    obtain ⟨a, ha', rfl⟩ := Submodule.mem_map.1 ha
    obtain ⟨b, hb', rfl⟩ := Submodule.mem_map.1 hb
    have h := hSO a ha' b hb'
    rw [Fin.sum_univ_succAbove _ j, hj a ha', zero_mul, zero_add] at h
    simpa [puncture_apply] using h
  · intro n C hn hfs ⟨hSO, hR⟩
    by_cases hR3 : coveringRadius C ≤ 3
    · exact hcite n C hn hfs hR3
    by_cases hlight : ∃ c ∈ C, c ≠ 0 ∧ weight c ≤ 4
    · obtain ⟨c, hc, hc0, hcw⟩ := hlight
      exact isNormal_of_weight_le_four C hc hc0 hcw
    push Not at hlight
    have hR4 : coveringRadius C = 4 := by omega
    have hd : ∀ c ∈ C, c ≠ 0 → 2 * coveringRadius C ≤ weight c + 2 := by
      intro c hc hc0
      have h5 := hlight c hc hc0
      obtain ⟨k, hk⟩ := selfOrth_even hSO hc
      omega
    have hno : ∀ c ∈ C, weight c + 1 ≠ 2 * coveringRadius C := by
      intro c hc h
      obtain ⟨k, hk⟩ := selfOrth_even hSO hc
      omega
    exact ⟨⟨0, hn⟩, acceptable_of_selfOrth C hfs (by omega) hd hno hSO
      ⟨2, by omega⟩ ⟨0, hn⟩⟩

end InfoTheory.PaperProofs.NormalityBinaryLinearCodes
