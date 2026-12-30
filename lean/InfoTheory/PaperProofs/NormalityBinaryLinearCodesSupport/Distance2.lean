import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.Distance

/-!
# Theorem 4 (a)–(c)
-/

namespace InfoTheory.PaperProofs.NormalityBinaryLinearCodes

open InfoTheory InfoTheory.Problems.NormalityBinaryLinearCodes
open InfoTheory.Known.Certificates.NormalityBinaryLinearCodes
open InfoTheory.PaperProofs.NormalityConstantBlock InfoTheory.PaperProofs.NormalityHalfFlip

variable {n : ℕ}

/-- The all-ones word. -/
def allOnes (n : ℕ) : Fin n → ZMod 2 := fun _ => 1

theorem onesBut_eq (i : Fin n) : onesBut i = allOnes n + ind {i} := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [onesBut, ind, allOnes]; decide
  · simp [onesBut, ind, allOnes, hk]

theorem LeaderData.four_le {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (hC : FullSupport C)
    (hR : 3 ≤ coveringRadius C) {i : Fin n} (D : LeaderData C i)
    (hd : ∀ c ∈ C, c ≠ 0 → 2 * coveringRadius C ≤ weight c + 2) : 4 ≤ D.E.card := by
  have h3 := D.three_le hC hd
  have hcm := D.card_mul
  by_contra h4
  push Not at h4
  have : D.E.card * (coveringRadius C - 1) ≤ 3 * (coveringRadius C - 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- The odd case: `1 + C` is the coset `u + C`. -/
theorem LeaderData.odd_case {C : Submodule (ZMod 2) (Fin n → ZMod 2)} {i : Fin n}
    (D : LeaderData C i) (hodd : ¬ Even D.E.card) :
    (∀ y, y + allOnes n ∈ C → coveringRadius C ≤ weight y) ∧
    (∀ y, y + allOnes n ∈ C → weight y = coveringRadius C → y i ≠ 0) ∧
    (∀ e ∈ D.E, ind {i} + e + allOnes n ∈ C ∧ weight (ind {i} + e) = coveringRadius C) := by
  classical
  have hm := D.sum_mem D.E subset_rfl
  rw [if_neg hodd, D.sum_eq, onesBut_eq] at hm
  -- `1 + u ∈ C` where `u = v + e_i`
  have hu1 : ∀ y, y + allOnes n ∈ C → y + (D.v + ind {i}) ∈ C := by
    intro y hy
    have := C.add_mem hy hm
    refine mem_of_eq' this ?_
    funext k; simp only [Pi.add_apply]
    generalize y k = p; generalize allOnes n k = q; generalize (ind {i} : Fin n → ZMod 2) k = r
    generalize D.v k = s; exact z2_c _ _ _ _
  have hwd : ∀ y, weight y = hammingDistVec (D.v + ind {i}) (y + (D.v + ind {i})) := by
    intro y; rw [dist_eq_weight]; congr 1
    funext k; simp only [Pi.add_apply]
    generalize y k = p; generalize (ind {i} : Fin n → ZMod 2) k = r
    generalize D.v k = s; revert p r s; decide
  refine ⟨fun y hy => ?_, fun y hy hwy => ?_, fun e he => ⟨?_, ?_⟩⟩
  · rw [hwd y]; exact D.coset_min _ (hu1 y hy)
  · have hc := hu1 y hy
    have := D.coset_leader _ hc (by rw [← hwd y]; exact hwy)
    have hi0 := D.at_i _ this
    have e1 : D.v + (y + (D.v + ind {i})) = y + ind {i} := by
      funext k; simp only [Pi.add_apply]
      generalize y k = p; generalize (ind {i} : Fin n → ZMod 2) k = r
      generalize D.v k = s; revert p r s; decide
    rw [e1, Pi.add_apply] at hi0
    simp only [ind, Finset.mem_singleton, if_true] at hi0
    intro h0; rw [h0] at hi0; exact absurd hi0 (by decide)
  · have := C.add_mem (D.mem_coset e he) hm
    refine mem_of_eq' this ?_
    funext k; simp only [Pi.add_apply]
    generalize e k = p; generalize allOnes n k = q; generalize (ind {i} : Fin n → ZMod 2) k = r
    generalize D.v k = s; exact z2_d _ _ _ _
  · have h1 := weight_add_add_ov (ind {i}) e
    have h2 : ov (ind {i}) e = 0 := by
      rw [ov]; refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = i
      · subst hk; simp [nz, D.at_i e he]
      · simp [nz, ind, hk]
    rw [h2, weight_ind_singleton] at h1
    have := D.weight_eq e he
    omega

/-- **Theorem 4(a).**  At most one coordinate is unacceptable. -/
theorem unacceptable_unique (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : FullSupport C)
    (hR : 3 ≤ coveringRadius C) (hd : ∀ c ∈ C, c ≠ 0 → 2 * coveringRadius C ≤ weight c + 2)
    (hno : ∀ c ∈ C, weight c + 1 ≠ 2 * coveringRadius C) {i j : Fin n}
    (hi : ¬ Acceptable C i) (hj : ¬ Acceptable C j) : i = j := by
  classical
  obtain ⟨Di⟩ := exists_leaderData C hC hd hno i hi
  obtain ⟨Dj⟩ := exists_leaderData C hC hd hno j hj
  by_contra hij
  have hm : Di.E.card = Dj.E.card := by
    have h1 := Di.card_mul; have h2 := Dj.card_mul
    exact Nat.eq_of_mul_eq_mul_right (by omega) (h1.trans h2.symm)
  by_cases hev : Even Di.E.card
  · have h1 := Di.sum_mem Di.E subset_rfl
    have h2 := Dj.sum_mem Dj.E subset_rfl
    rw [if_pos hev, add_zero, Di.sum_eq] at h1
    rw [if_pos (hm ▸ hev), add_zero, Dj.sum_eq] at h2
    have h3 := C.add_mem h1 h2
    have e1 : onesBut i + onesBut j = (ind {i, j} : Fin n → ZMod 2) := by
      rw [onesBut_eq, onesBut_eq]
      funext k; simp only [Pi.add_apply, ind, Finset.mem_insert, Finset.mem_singleton]
      by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all [allOnes] <;> decide
    rw [e1] at h3
    have := hd _ h3 (fun h0 => by
      have := congrFun h0 i; simp [ind] at this)
    rw [weight_ind, Finset.card_pair hij] at this
    omega
  · obtain ⟨hmin, hcont, hlead⟩ := Dj.odd_case (hm ▸ hev)
    obtain ⟨hmin', -, hlead'⟩ := Di.odd_case hev
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ : ∃ e₁ ∈ Di.E, ∃ e₂ ∈ Di.E, e₁ ≠ e₂ :=
      Finset.one_lt_card.1 (by have := Di.two_le; omega)
    have hj1 : ∀ e ∈ Di.E, e j ≠ 0 := by
      intro e he
      obtain ⟨hc, hw⟩ := hlead' e he
      have := hcont _ hc hw
      simpa [Pi.add_apply, ind, Ne.symm hij] using this
    exact hne (Di.disj_pt he₁ he₂ (hj1 e₁ he₁) (hj1 e₂ he₂))

/-- **Theorem 4(a), normality.** -/
theorem isNormal_of_dist (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : FullSupport C)
    (hR : 3 ≤ coveringRadius C) (hd : ∀ c ∈ C, c ≠ 0 → 2 * coveringRadius C ≤ weight c + 2)
    (hno : ∀ c ∈ C, weight c + 1 ≠ 2 * coveringRadius C) : IsNormal C := by
  have hn : 2 ≤ n := by
    have := coveringRadius_le_of (C := C) (r := n) fun x => ⟨0, C.zero_mem, dist_le_length x 0⟩
    omega
  by_contra hN
  have h0 : ¬ Acceptable C ⟨0, by omega⟩ := fun h => hN ⟨_, h⟩
  have h1 : ¬ Acceptable C ⟨1, by omega⟩ := fun h => hN ⟨_, h⟩
  have := unacceptable_unique C hC hR hd hno h0 h1
  simp [Fin.ext_iff] at this

/-- **Theorem 4(b).** -/
theorem unacceptable_structure (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : FullSupport C)
    (hR : 3 ≤ coveringRadius C) (hd : ∀ c ∈ C, c ≠ 0 → 2 * coveringRadius C ≤ weight c + 2)
    (hno : ∀ c ∈ C, weight c + 1 ≠ 2 * coveringRadius C) {i : Fin n}
    (hi : ¬ Acceptable C i) :
    (∃ c ∈ C, c ≠ 0 ∧ weight c + 2 = 2 * coveringRadius C) ∧ 3 * coveringRadius C ≤ n ∧
    (coveringRadius C - 1) ∣ (n - 1) ∧
    ∃ (v : Fin n → ZMod 2) (E : Finset (Fin n → ZMod 2)),
      (∀ y, y ∈ E ↔ y + v ∈ C ∧ weight y + 1 = coveringRadius C) ∧
      (∀ c ∈ C, coveringRadius C ≤ weight (v + c) + 1) ∧
      (∀ e ∈ E, e i = 0) ∧ (∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ∀ k, e k = 0 ∨ e' k = 0) ∧
      (∀ h, h ≠ i → ∃ e ∈ E, e h ≠ 0) ∧
      E.card * (coveringRadius C - 1) = n - 1 ∧ 4 ≤ E.card ∧
      (Even E.card → onesBut i ∈ C) ∧
      (¬ Even E.card →
        (∀ y, y + allOnes n ∈ C → coveringRadius C ≤ weight y) ∧
        (∀ y, y + allOnes n ∈ C → weight y = coveringRadius C → y i ≠ 0) ∧
        ∃ y y', y + allOnes n ∈ C ∧ y' + allOnes n ∈ C ∧ weight y = coveringRadius C ∧
          weight y' = coveringRadius C ∧ ∀ k, y k ≠ 0 → y' k ≠ 0 → k = i) := by
  classical
  obtain ⟨D⟩ := exists_leaderData C hC hd hno i hi
  have h3 := D.three_le hC hd
  have hcm := D.card_mul
  refine ⟨D.dist_eq, h3, ⟨D.E.card, by rw [← hcm, mul_comm]⟩, D.v, D.E, ?_, D.coset_min_v,
    D.at_i, ?_, D.cover, hcm, ?_, ?_, ?_⟩
  · intro y
    constructor
    · intro hy; exact ⟨D.mem_coset y hy, D.weight_eq y hy⟩
    · rintro ⟨h1, h2⟩; exact D.leaders_all y h1 h2
  · intro e he e' he' hne k
    by_contra h; push Not at h
    exact hne (D.disj_pt he he' h.1 h.2)
  · exact D.four_le hC hR hd
  · intro hev
    have := D.sum_mem D.E subset_rfl
    rwa [if_pos hev, add_zero, D.sum_eq] at this
  · intro hodd
    obtain ⟨hmin, hcont, hlead⟩ := D.odd_case hodd
    refine ⟨hmin, hcont, ?_⟩
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ : ∃ e₁ ∈ D.E, ∃ e₂ ∈ D.E, e₁ ≠ e₂ :=
      Finset.one_lt_card.1 (by have := D.two_le; omega)
    refine ⟨ind {i} + e₁, ind {i} + e₂, (hlead e₁ he₁).1, (hlead e₂ he₂).1, (hlead e₁ he₁).2,
      (hlead e₂ he₂).2, fun k hk1 hk2 => ?_⟩
    by_contra hki
    simp only [Pi.add_apply, ind, Finset.mem_singleton, hki, if_false, zero_add] at hk1 hk2
    exact hne (D.disj_pt he₁ he₂ hk1 hk2)

/-- Self-orthogonality. -/
def SelfOrth (C : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  ∀ c ∈ C, ∀ c' ∈ C, ∑ k, c k * c' k = 0

theorem sum_eq_weight (x : Fin n → ZMod 2) : ∑ k, x k = ((weight x : ℕ) : ZMod 2) := by
  rw [weight_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  generalize x k = a; revert a; decide

/-- **Theorem 4(c).**  `(R - 1) ∤ (n - 1)` gives strong normality. -/
theorem acceptable_of_not_dvd (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : FullSupport C)
    (hR : 3 ≤ coveringRadius C) (hd : ∀ c ∈ C, c ≠ 0 → 2 * coveringRadius C ≤ weight c + 2)
    (hno : ∀ c ∈ C, weight c + 1 ≠ 2 * coveringRadius C)
    (hdvd : ¬ (coveringRadius C - 1) ∣ (n - 1)) (i : Fin n) : Acceptable C i := by
  by_contra hi
  exact hdvd (unacceptable_structure C hC hR hd hno hi).2.2.1

/-- **Theorem 4(c).**  Self-orthogonal codes with `R` even are strongly normal. -/
theorem acceptable_of_selfOrth (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : FullSupport C)
    (hR : 3 ≤ coveringRadius C) (hd : ∀ c ∈ C, c ≠ 0 → 2 * coveringRadius C ≤ weight c + 2)
    (hno : ∀ c ∈ C, weight c + 1 ≠ 2 * coveringRadius C) (hSO : SelfOrth C)
    (hRe : Even (coveringRadius C)) (i : Fin n) : Acceptable C i := by
  classical
  by_contra hi
  obtain ⟨D⟩ := exists_leaderData C hC hd hno i hi
  have h4' : 2 < D.E.card := by have := D.four_le hC hR hd; omega
  obtain ⟨e₁, e₂, e₃, he₁, he₂, he₃, h12, h13, h23⟩ := Finset.two_lt_card_iff.1 h4'
  have hc12 : e₁ + e₂ ∈ C := by
    have := C.add_mem (D.mem_coset e₁ he₁) (D.mem_coset e₂ he₂)
    refine mem_of_eq' this ?_; funext k; simp only [Pi.add_apply]
    generalize e₁ k = p; generalize e₂ k = q; generalize D.v k = r; exact z2_e _ _ _
  have hc13 : e₁ + e₃ ∈ C := by
    have := C.add_mem (D.mem_coset e₁ he₁) (D.mem_coset e₃ he₃)
    refine mem_of_eq' this ?_; funext k; simp only [Pi.add_apply]
    generalize e₁ k = p; generalize e₃ k = q; generalize D.v k = r; exact z2_e _ _ _
  have hip := hSO _ hc12 _ hc13
  have hpt : ∀ k, (e₁ + e₂) k * (e₁ + e₃) k = e₁ k := by
    intro k
    simp only [Pi.add_apply]
    by_cases h1 : e₁ k = 0
    · by_cases h2 : e₂ k = 0
      · rw [h1, h2]; ring
      · have h3 : e₃ k = 0 := by
          by_contra h3; exact h23 (D.disj_pt he₂ he₃ h2 h3)
        rw [h1, h3]; ring
    · have h2 : e₂ k = 0 := by by_contra h2; exact h12 (D.disj_pt he₁ he₂ h1 h2)
      have h3 : e₃ k = 0 := by by_contra h3; exact h13 (D.disj_pt he₁ he₃ h1 h3)
      rw [h2, h3, zmod2_eq_one_of_ne_zero h1]; ring
  rw [Finset.sum_congr rfl fun k _ => hpt k, sum_eq_weight] at hip
  have hw := D.weight_eq e₁ he₁
  obtain ⟨r, hr⟩ := hRe
  have : weight e₁ = 2 * r - 1 := by omega
  rw [this] at hip
  have hr1 : 1 ≤ r := by omega
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [show 2 * (s + 1) - 1 = 2 * s + 1 by omega] at hip
  push_cast at hip
  rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add] at hip
  exact one_ne_zero hip

end InfoTheory.PaperProofs.NormalityBinaryLinearCodes
