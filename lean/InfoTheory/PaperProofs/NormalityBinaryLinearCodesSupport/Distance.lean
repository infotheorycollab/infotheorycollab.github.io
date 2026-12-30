import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.DistanceStruct

/-!
# Theorem 4: at most one unacceptable coordinate at `d ≥ 2R - 2`

`C` full support, `R ≥ 3`, all nonzero weights `≥ 2R - 2`, no codeword of weight `2R - 1`.

* (a) at most one coordinate is unacceptable; `C` is normal;
* (b) an unacceptable `i` forces `d = 2R - 2`, `n ≥ 3R`, `(R - 1) ∣ (n - 1)`, the leader
  partition with `m = (n - 1)/(R - 1) ≥ 4` blocks, `1 + e_i ∈ C` if `m` is even, and if `m` is odd
  `1 + C` has minimum weight `R` and its minimum-weight words all contain `i`, two of them meeting
  only in `i`;
* (c) `(R - 1) ∤ (n - 1)`, or self-orthogonality with `R` even, gives strong normality.
-/

namespace InfoTheory.PaperProofs.NormalityBinaryLinearCodes

open InfoTheory InfoTheory.Problems.NormalityBinaryLinearCodes
open InfoTheory.Known.Certificates.NormalityBinaryLinearCodes
open InfoTheory.PaperProofs.NormalityConstantBlock InfoTheory.PaperProofs.NormalityHalfFlip

variable {n : ℕ}

/-- The word `1 + e_i`. -/
noncomputable def onesBut (i : Fin n) : Fin n → ZMod 2 := ind (Finset.univ.erase i)

theorem nz_sum_of_unique (F : Finset (Fin n → ZMod 2)) (k : Fin n)
    (h : ∀ e ∈ F, ∀ e' ∈ F, e k ≠ 0 → e' k ≠ 0 → e = e') :
    nz ((∑ e ∈ F, e) k) = ∑ e ∈ F, nz (e k) := by
  classical
  rw [Finset.sum_apply]
  by_cases hex : ∃ e ∈ F, e k ≠ 0
  · obtain ⟨e₀, he₀, hk⟩ := hex
    rw [Finset.sum_eq_single e₀, Finset.sum_eq_single e₀]
    · intro e he hne
      by_contra hk'
      exact hne (h e he e₀ he₀ (by simpa [nz] using hk') hk)
    · intro h'; exact absurd he₀ h'
    · intro e he hne
      by_contra hk'
      exact hne (h e he e₀ he₀ hk' hk)
    · intro h'; exact absurd he₀ h'
  · push Not at hex
    rw [Finset.sum_eq_zero hex, Finset.sum_eq_zero fun e he => by simp [nz, hex e he]]
    simp [nz]

/-- Basic consequences of the leader data. -/
theorem LeaderData.disj_pt {C : Submodule (ZMod 2) (Fin n → ZMod 2)} {i : Fin n}
    (D : LeaderData C i) {e e' : Fin n → ZMod 2} (he : e ∈ D.E) (he' : e' ∈ D.E) {k : Fin n}
    (hk : e k ≠ 0) (hk' : e' k ≠ 0) : e = e' := by
  by_contra hne
  have := D.disj e he e' he' hne
  have := ov_pos hk hk'
  omega

theorem LeaderData.sum_eq {C : Submodule (ZMod 2) (Fin n → ZMod 2)} {i : Fin n}
    (D : LeaderData C i) : ∑ e ∈ D.E, e = onesBut i := by
  classical
  funext k
  rw [Finset.sum_apply]
  by_cases hk : k = i
  · subst hk
    rw [Finset.sum_eq_zero fun e he => D.at_i e he]
    simp [onesBut, ind]
  · obtain ⟨e₀, he₀, hk₀⟩ := D.cover k hk
    rw [Finset.sum_eq_single e₀]
    · rw [zmod2_eq_one_of_ne_zero hk₀]; simp [onesBut, ind, hk]
    · intro e he hne
      by_contra hk'
      exact hne (D.disj_pt he he₀ hk' hk₀)
    · intro h'; exact absurd he₀ h'

theorem weight_onesBut (i : Fin n) : weight (onesBut i) = n - 1 := by
  rw [onesBut, weight_ind, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]

/-- The sum of the leader weights: `m(R - 1) = n - 1`. -/
theorem LeaderData.card_mul {C : Submodule (ZMod 2) (Fin n → ZMod 2)} {i : Fin n}
    (D : LeaderData C i) : D.E.card * (coveringRadius C - 1) = n - 1 := by
  classical
  have h1 : weight (∑ e ∈ D.E, e) = ∑ e ∈ D.E, weight e := by
    rw [weight_eq_sum]
    simp_rw [weight_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact nz_sum_of_unique D.E k fun e he e' he' hk hk' => D.disj_pt he he' hk hk'
  rw [D.sum_eq, weight_onesBut] at h1
  rw [h1, Finset.sum_congr rfl fun e he => (show weight e = coveringRadius C - 1 by
    have := D.weight_eq e he; omega), Finset.sum_const, smul_eq_mul]

/-- Sums of leaders lie in `C` or in `v + C` according to parity. -/
theorem LeaderData.sum_mem {C : Submodule (ZMod 2) (Fin n → ZMod 2)} {i : Fin n}
    (D : LeaderData C i) (F : Finset (Fin n → ZMod 2)) (hF : F ⊆ D.E) :
    (∑ e ∈ F, e) + (if Even F.card then 0 else D.v) ∈ C := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [C.zero_mem]
  | insert a F haF ih =>
    have hF' : F ⊆ D.E := (Finset.subset_insert a F).trans hF
    have ha : a + D.v ∈ C := D.mem_coset a (hF (Finset.mem_insert_self a F))
    have ih := ih hF'
    rw [Finset.sum_insert haF, Finset.card_insert_of_notMem haF]
    by_cases hev : Even F.card
    · have hodd : ¬ Even (F.card + 1) := by rw [Nat.even_add_one]; exact not_not.2 hev
      rw [if_pos hev, add_zero] at ih
      rw [if_neg hodd]
      have := C.add_mem ha ih
      refine mem_of_eq' this ?_; abel
    · have hev' : Even (F.card + 1) := by rw [Nat.even_add_one]; exact hev
      rw [if_neg hev] at ih
      rw [if_pos hev', add_zero]
      have := C.add_mem ha ih
      refine mem_of_eq' this ?_
      funext k; simp only [Pi.add_apply]
      exact (z2_a _ _ _).symm

theorem weight_add_onesBut (x : Fin n → ZMod 2) (i : Fin n) (hx : x i = 1) :
    weight x + weight (x + onesBut i) = n + 1 := by
  classical
  rw [weight_eq_sum, weight_eq_sum, ← Finset.sum_add_distrib]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have : ∀ k ∈ Finset.univ.erase i, nz (x k) + nz ((x + onesBut i) k) = 1 := by
    intro k hk
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    simp only [Pi.add_apply, onesBut, ind, Finset.mem_erase, ne_eq, hki, not_false_eq_true,
      Finset.mem_univ, and_self, if_true]
    generalize x k = p; revert p; decide
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  simp only [Pi.add_apply, hx, onesBut, ind, Finset.mem_erase, ne_eq, not_true_eq_false,
    false_and, if_false, add_zero]
  have : n ≥ 1 := Fin.pos i
  simp [nz]; omega

/-- **`n ≥ 3R`.** -/
theorem LeaderData.three_le {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (hC : FullSupport C)
    {i : Fin n} (D : LeaderData C i)
    (hd : ∀ c ∈ C, c ≠ 0 → 2 * coveringRadius C ≤ weight c + 2) :
    3 * coveringRadius C ≤ n := by
  classical
  set R := coveringRadius C with hRdef
  obtain ⟨a, ha, hai⟩ := exists_one hC i
  -- even unions: `a + ΣF ∈ C`, nonzero, so weight `≥ 2R - 2`
  have hev : ∀ F ⊆ D.E, Even F.card → 2 * R ≤ weight (a + ∑ e ∈ F, e) + 2 := by
    intro F hF hFe
    have hm := D.sum_mem F hF
    rw [if_pos hFe, add_zero] at hm
    refine hd _ (C.add_mem ha hm) fun h0 => ?_
    have := congrFun h0 i
    simp only [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero fun e he => D.at_i e (hF he),
      hai, add_zero, Pi.zero_apply] at this
    exact one_ne_zero this
  -- odd unions: weight `≥ R + 3`
  have hodd : ∀ F ⊆ D.E, ¬ Even F.card → R + 3 ≤ weight (a + ∑ e ∈ F, e) := by
    intro F hF hFo
    obtain ⟨e₀, he₀⟩ : D.E.Nonempty := Finset.card_pos.1 (by have := D.two_le; omega)
    have hm := D.sum_mem F hF
    rw [if_neg hFo] at hm
    have hc : a + (∑ e ∈ F, e) + e₀ ∈ C := by
      have := C.add_mem (C.add_mem ha hm) (D.mem_coset e₀ he₀)
      refine mem_of_eq' this ?_
      funext k; simp only [Pi.add_apply]
      exact (z2_b _ _ _ _).symm
    have hsi : (∑ e ∈ F, e) i = 0 := by
      rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun e he => D.at_i e (hF he)
    have hci : (a + (∑ e ∈ F, e) + e₀) i = 1 := by
      rw [Pi.add_apply, Pi.add_apply, hsi, hai, D.at_i e₀ he₀, add_zero, add_zero]
    have hfar := D.far e₀ he₀ _ hc hci
    rw [dist_eq_weight] at hfar
    have e1 : ind {i} + e₀ + (a + (∑ e ∈ F, e) + e₀) = ind {i} + (a + ∑ e ∈ F, e) := by
      funext k; simp only [Pi.add_apply]
      generalize (ind {i} : Fin n → ZMod 2) k = p; generalize a k = q
      generalize (∑ e ∈ F, e) k = r; generalize e₀ k = s; revert p q r s; decide
    rw [e1] at hfar
    have hxi : (a + ∑ e ∈ F, e) i = 1 := by rw [Pi.add_apply, hsi, hai, add_zero]
    have hflip := dist_flip (a + ∑ e ∈ F, e) 0 i
    rw [if_neg (by rw [hxi, Pi.zero_apply]; decide)] at hflip
    have hw : ∀ y : Fin n → ZMod 2, hammingDistVec y 0 = weight y := fun y => by
      rw [hd_comm, ← weight_eq_dist_zero]
    rw [hw, hw] at hflip
    have e2 : ind {i} + (a + ∑ e ∈ F, e) = a + (∑ e ∈ F, e) + ind {i} := by abel
    rw [e2] at hfar
    omega
  have hsumi : (a + ∑ e ∈ D.E, e) i = 1 := by
    simp [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero fun e he => D.at_i e he, hai]
  have htot := weight_add_onesBut a i hai
  rw [← D.sum_eq] at htot
  by_cases hm : Even D.E.card
  · obtain ⟨e₀, he₀⟩ : D.E.Nonempty := Finset.card_pos.1 (by have := D.two_le; omega)
    have h1 := hev ∅ (Finset.empty_subset _) (by simp)
    have h2 := hev D.E subset_rfl hm
    have h3 := hodd {e₀} (by simpa using he₀) (by simp)
    have h4 := hodd (D.E.erase e₀) (Finset.erase_subset _ _) (by
      rw [Finset.card_erase_of_mem he₀]
      rintro ⟨j, hj⟩
      obtain ⟨k, hk⟩ := hm
      have := D.two_le
      omega)
    have hsplit : ∑ e ∈ D.E, e = e₀ + ∑ e ∈ D.E.erase e₀, e := (Finset.add_sum_erase _ _ he₀).symm
    have htot2 := weight_add_onesBut (a + e₀) i (by simp [Pi.add_apply, hai, D.at_i e₀ he₀])
    rw [← D.sum_eq, hsplit] at htot2
    have ee : a + e₀ + (e₀ + ∑ e ∈ D.E.erase e₀, e) = a + ∑ e ∈ D.E.erase e₀, e := by
      funext k; simp only [Pi.add_apply]
      generalize a k = p; generalize e₀ k = q; generalize (∑ e ∈ D.E.erase e₀, e) k = r
      revert p q r; decide
    rw [ee] at htot2
    simp only [Finset.sum_singleton, Finset.sum_empty, add_zero] at h1 h3
    omega
  · have h1 := hev ∅ (Finset.empty_subset _) (by simp)
    have h2 := hodd D.E subset_rfl hm
    simp only [Finset.sum_empty, add_zero] at h1
    omega

end InfoTheory.PaperProofs.NormalityBinaryLinearCodes
