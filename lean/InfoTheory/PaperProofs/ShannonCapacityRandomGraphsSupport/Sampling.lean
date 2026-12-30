import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.Overlap
import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.Exclusion
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Random rows of a code

Sampling without replacement is realised by a uniformly random permutation of the code.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityRandomGraphs

section perm
variable {α : Type*} [Fintype α] [DecidableEq α]

lemma perm_avg {r : ℕ} (f : (Fin r → α) → ℝ) (τ₀ : Fin r ↪ α) :
    (Fintype.card (Fin r ↪ α) : ℝ) * ∑ π : Equiv.Perm α, f (fun i => π (τ₀ i)) =
      Fintype.card (Equiv.Perm α) * ∑ τ : Fin r ↪ α, f τ := by
  have h1 : ∀ τ : Fin r ↪ α, ∑ π : Equiv.Perm α, f (fun i => π (τ i)) =
      ∑ π : Equiv.Perm α, f (fun i => π (τ₀ i)) := by
    intro τ
    haveI := Equiv.Perm.isMultiplyPretransitive α r
    obtain ⟨ρ, hρ⟩ := MulAction.exists_smul_eq (Equiv.Perm α) τ₀ τ
    refine (Fintype.sum_equiv (Equiv.mulRight ρ) _ _ fun π => ?_)
    congr 1
    funext i
    rw [← hρ]; rfl
  have h2 : ∀ π : Equiv.Perm α, ∑ τ : Fin r ↪ α, f (fun i => π (τ i)) =
      ∑ τ : Fin r ↪ α, f τ := by
    intro π
    refine Fintype.sum_equiv (MulAction.toPerm π) _ _ fun τ => ?_
    congr 1
  calc _ = ∑ τ : Fin r ↪ α, ∑ π : Equiv.Perm α, f (fun i => π (τ i)) := by
        rw [Finset.sum_congr rfl fun τ _ => h1 τ, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
    _ = ∑ π : Equiv.Perm α, ∑ τ : Fin r ↪ α, f (fun i => π (τ i)) := Finset.sum_comm
    _ = _ := by
        rw [Finset.sum_congr rfl fun π _ => h2 π, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]

lemma perm_avg_three (hM : 19 ≤ Fintype.card α) (f : α → α → α → ℝ) (hf : ∀ x y z, 0 ≤ f x y z)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Fintype.card α : ℝ) ^ 3 * ∑ π : Equiv.Perm α, f (π a) (π b) (π c) ≤
      Fintype.card (Equiv.Perm α) * (2 * ∑ x, ∑ y, ∑ z, f x y z) := by
  let τ₀ : Fin 3 ↪ α := ⟨![a, b, c], by
    intro i j; fin_cases i <;> fin_cases j <;> simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]⟩
  have h := perm_avg (fun τ : Fin 3 → α => f (τ 0) (τ 1) (τ 2)) τ₀
  have h1 : ∑ τ : Fin 3 ↪ α, f (τ 0) (τ 1) (τ 2) ≤ ∑ x, ∑ y, ∑ z, f x y z := by
    let e : (Fin 3 ↪ α) → α × α × α := fun τ => (τ 0, τ 1, τ 2)
    have he : Function.Injective e := by
      intro τ τ' hh
      simp only [e, Prod.mk.injEq] at hh
      ext i; fin_cases i
      · exact hh.1
      · exact hh.2.1
      · exact hh.2.2
    calc _ = ∑ v ∈ Finset.univ.image e, f v.1 v.2.1 v.2.2 :=
          (Finset.sum_image fun x _ y _ hxy => he hxy).symm
      _ ≤ ∑ v : α × α × α, f v.1 v.2.1 v.2.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hf _ _ _
      _ = _ := by simp only [Fintype.sum_prod_type]
  have hcard : (Fintype.card α : ℝ) ^ 3 ≤ 2 * (Fintype.card (Fin 3 ↪ α) : ℝ) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    obtain ⟨j, hj⟩ : ∃ j, Fintype.card α = j + 19 := ⟨_, (Nat.sub_add_cancel hM).symm⟩
    rw [hj]
    have : (j + 19) ^ 3 ≤ 2 * (j + 19).descFactorial 3 := by
      simp only [Nat.descFactorial]
      rw [show j + 19 - 2 = j + 17 by omega, show j + 19 - 1 = j + 18 by omega,
        show j + 19 - 0 = j + 19 by omega]
      nlinarith [Nat.zero_le j, Nat.zero_le (j ^ 2), Nat.zero_le (j ^ 3)]
    exact_mod_cast this
  have hS : 0 ≤ ∑ π : Equiv.Perm α, f (π a) (π b) (π c) := Finset.sum_nonneg fun _ _ => hf _ _ _
  calc _ ≤ 2 * (Fintype.card (Fin 3 ↪ α) : ℝ) * ∑ π : Equiv.Perm α, f (π a) (π b) (π c) :=
        mul_le_mul_of_nonneg_right hcard hS
    _ = 2 * (Fintype.card (Equiv.Perm α) * ∑ τ : Fin 3 ↪ α, f (τ 0) (τ 1) (τ 2)) := by
        rw [← h, mul_assoc]; rfl
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ)
          (Fintype.card (Equiv.Perm α)))
        linarith

lemma perm_avg_four (hM : 19 ≤ Fintype.card α) (f : α → α → α → α → ℝ)
    (hf : ∀ x y z w, 0 ≤ f x y z w) {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (Fintype.card α : ℝ) ^ 4 * ∑ π : Equiv.Perm α, f (π a) (π b) (π c) (π d) ≤
      Fintype.card (Equiv.Perm α) * (2 * ∑ x, ∑ y, ∑ z, ∑ w, f x y z w) := by
  let τ₀ : Fin 4 ↪ α := ⟨![a, b, c, d], by
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm,
        hcd.symm]⟩
  have h := perm_avg (fun τ : Fin 4 → α => f (τ 0) (τ 1) (τ 2) (τ 3)) τ₀
  have h1 : ∑ τ : Fin 4 ↪ α, f (τ 0) (τ 1) (τ 2) (τ 3) ≤ ∑ x, ∑ y, ∑ z, ∑ w, f x y z w := by
    let e : (Fin 4 ↪ α) → α × α × α × α := fun τ => (τ 0, τ 1, τ 2, τ 3)
    have he : Function.Injective e := by
      intro τ τ' hh
      simp only [e, Prod.mk.injEq] at hh
      ext i; fin_cases i
      · exact hh.1
      · exact hh.2.1
      · exact hh.2.2.1
      · exact hh.2.2.2
    calc _ = ∑ v ∈ Finset.univ.image e, f v.1 v.2.1 v.2.2.1 v.2.2.2 :=
          (Finset.sum_image fun x _ y _ hxy => he hxy).symm
      _ ≤ ∑ v : α × α × α × α, f v.1 v.2.1 v.2.2.1 v.2.2.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hf _ _ _ _
      _ = _ := by simp only [Fintype.sum_prod_type]
  have hcard : (Fintype.card α : ℝ) ^ 4 ≤ 2 * (Fintype.card (Fin 4 ↪ α) : ℝ) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
    obtain ⟨j, hj⟩ : ∃ j, Fintype.card α = j + 19 := ⟨_, (Nat.sub_add_cancel hM).symm⟩
    rw [hj]
    have : (j + 19) ^ 4 ≤ 2 * (j + 19).descFactorial 4 := by
      simp only [Nat.descFactorial]
      rw [show j + 19 - 3 = j + 16 by omega, show j + 19 - 2 = j + 17 by omega,
        show j + 19 - 1 = j + 18 by omega, show j + 19 - 0 = j + 19 by omega]
      nlinarith [Nat.zero_le j, Nat.zero_le (j ^ 2), Nat.zero_le (j ^ 3), Nat.zero_le (j ^ 4)]
    exact_mod_cast this
  have hS : 0 ≤ ∑ π : Equiv.Perm α, f (π a) (π b) (π c) (π d) :=
    Finset.sum_nonneg fun _ _ => hf _ _ _ _
  calc _ ≤ 2 * (Fintype.card (Fin 4 ↪ α) : ℝ) * ∑ π : Equiv.Perm α, f (π a) (π b) (π c) (π d) :=
        mul_le_mul_of_nonneg_right hcard hS
    _ = 2 * (Fintype.card (Equiv.Perm α) * ∑ τ : Fin 4 ↪ α, f (τ 0) (τ 1) (τ 2) (τ 3)) := by
        rw [← h, mul_assoc]; rfl
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ)
          (Fintype.card (Equiv.Perm α)))
        linarith

end perm

/-- Row pairs other than `a` that share a row with `a`. -/
def sharing {m : ℕ} (a : Fin m × Fin m) : Finset (Fin m × Fin m) :=
  (rowPairs m).filter fun b => a ≠ b ∧ (a.1 = b.1 ∨ a.1 = b.2 ∨ a.2 = b.1 ∨ a.2 = b.2)

lemma card_sharing_le {m : ℕ} (a : Fin m × Fin m) : ((sharing a).card : ℝ) ≤ 2 * m := by
  have h : sharing a ⊆ (({a.1, a.2} : Finset (Fin m)) ×ˢ Finset.univ).image
      fun c => if c.1 < c.2 then (c.1, c.2) else (c.2, c.1) := by
    intro b hb
    obtain ⟨hb1, -, hb2⟩ := Finset.mem_filter.1 hb
    have hlt : b.1 < b.2 := by simpa [rowPairs] using hb1
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_univ, and_true, Prod.exists]
    rcases hb2 with h | h | h | h
    · exact ⟨a.1, b.2, Or.inl rfl, by rw [h, ite_eq_left hlt]⟩
    · exact ⟨a.1, b.1, Or.inl rfl, by rw [h, ite_eq_right (lt_asymm hlt)]⟩
    · exact ⟨a.2, b.2, Or.inr rfl, by rw [h, ite_eq_left hlt]⟩
    · exact ⟨a.2, b.1, Or.inr rfl, by rw [h, ite_eq_right (lt_asymm hlt)]⟩
  have h2 := (Finset.card_le_card h).trans Finset.card_image_le
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h2
  have h3 : (sharing a).card ≤ 2 * m := h2.trans (Nat.mul_le_mul_right _ Finset.card_le_two)
  exact_mod_cast h3

variable {n k : ℕ}

/-- If the averaged overlap budget is at most one, some `m` distinct codewords form a low-overlap
array. -/
theorem exists_low_overlap {p : ℝ} (hp0 : 0 < p) {C : Finset (Fin k → Fin n)} {m : ℕ}
    (hM : 19 ≤ C.card) (hm : m ≤ C.card) {S3 S4 : ℝ}
    (h3 : ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, phi p⁻¹ x y x z ≤ (C.card : ℝ) ^ 3 * S3)
    (h4 : ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, ∑ w ∈ C, phi p⁻¹ x y z w ≤ (C.card : ℝ) ^ 4 * S4)
    (hS3 : 0 ≤ S3) (hS4 : 0 ≤ S4)
    (hbudget : p ^ k * (4 * m * S3 + m ^ 2 * S4) ≤ 1) :
    ∃ U : Fin m → Fin k → Fin n, Function.Injective U ∧ (∀ i, U i ∈ C) ∧
      deltaJ p U ≤ muJ p k m := by
  classical
  have hMpos : (0 : ℝ) < C.card := by exact_mod_cast (by omega : 0 < C.card)
  have hcC : Fintype.card C = C.card := Fintype.card_coe C
  have hemb : Nonempty (Fin m ↪ C) := by
    rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin, hcC]; exact hm
  obtain ⟨ι₀⟩ := hemb
  set U : Equiv.Perm C → Fin m → Fin k → Fin n := fun π i => (π (ι₀ i)).1 with hU
  have hq : (0 : ℝ) ≤ p⁻¹ := (inv_pos.2 hp0).le
  set NP : ℝ := (Fintype.card (Equiv.Perm C) : ℝ) with hNP
  have hNP0 : 0 ≤ NP := Nat.cast_nonneg _
  have hsh : ∀ i j l : Fin m, i ≠ j → i ≠ l → j ≠ l →
      ∑ π, phi p⁻¹ (U π i) (U π j) (U π i) (U π l) ≤ NP * (2 * S3) := by
    intro i j l hij hil hjl
    have h := perm_avg_three (α := C) (by rw [hcC]; exact hM)
      (fun x y z => phi p⁻¹ x.1 y.1 x.1 z.1) (fun _ _ _ => phi_nonneg hq _ _ _ _)
      (ι₀.injective.ne hij) (ι₀.injective.ne hil) (ι₀.injective.ne hjl)
    have hs : ∑ x : C, ∑ y : C, ∑ z : C, phi p⁻¹ x.1 y.1 x.1 z.1 =
        ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, phi p⁻¹ x y x z := by
      rw [← Finset.sum_coe_sort C]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_coe_sort C]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_coe_sort C (fun z => phi p⁻¹ x.1 y.1 x.1 z)
    rw [hs, hcC] at h
    have h5 : (C.card : ℝ) ^ 3 * ∑ π, phi p⁻¹ (U π i) (U π j) (U π i) (U π l) ≤
        (C.card : ℝ) ^ 3 * (NP * (2 * S3)) := by
      refine h.trans ?_
      have := mul_le_mul_of_nonneg_left h3 hNP0
      calc _ = 2 * (NP * ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, phi p⁻¹ x y x z) := by ring
        _ ≤ 2 * (NP * ((C.card : ℝ) ^ 3 * S3)) := by linarith
        _ = _ := by ring
    exact le_of_mul_le_mul_left h5 (by positivity)
  have hdi : ∀ i j l o : Fin m, i ≠ j → i ≠ l → i ≠ o → j ≠ l → j ≠ o → l ≠ o →
      ∑ π, phi p⁻¹ (U π i) (U π j) (U π l) (U π o) ≤ NP * (2 * S4) := by
    intro i j l o hij hil hio hjl hjo hlo
    have h := perm_avg_four (α := C) (by rw [hcC]; exact hM)
      (fun x y z w => phi p⁻¹ x.1 y.1 z.1 w.1) (fun _ _ _ _ => phi_nonneg hq _ _ _ _)
      (ι₀.injective.ne hij) (ι₀.injective.ne hil) (ι₀.injective.ne hio) (ι₀.injective.ne hjl)
      (ι₀.injective.ne hjo) (ι₀.injective.ne hlo)
    have hs : ∑ x : C, ∑ y : C, ∑ z : C, ∑ w : C, phi p⁻¹ x.1 y.1 z.1 w.1 =
        ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, ∑ w ∈ C, phi p⁻¹ x y z w := by
      rw [← Finset.sum_coe_sort C]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_coe_sort C]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_coe_sort C]
      exact Finset.sum_congr rfl fun z _ => Finset.sum_coe_sort C (fun w => phi p⁻¹ x.1 y.1 z.1 w)
    rw [hs, hcC] at h
    have h5 : (C.card : ℝ) ^ 4 * ∑ π, phi p⁻¹ (U π i) (U π j) (U π l) (U π o) ≤
        (C.card : ℝ) ^ 4 * (NP * (2 * S4)) := by
      refine h.trans ?_
      have := mul_le_mul_of_nonneg_left h4 hNP0
      calc _ = 2 * (NP * ∑ x ∈ C, ∑ y ∈ C, ∑ z ∈ C, ∑ w ∈ C, phi p⁻¹ x y z w) := by ring
        _ ≤ 2 * (NP * ((C.card : ℝ) ^ 4 * S4)) := by linarith
        _ = _ := by ring
    exact le_of_mul_le_mul_left h5 (by positivity)
  -- the contribution of one ordered pair of row pairs
  set T : Equiv.Perm C → Fin m × Fin m → Fin m × Fin m → ℝ := fun π a b =>
    ind (a ≠ b ∧ 0 < overlap (U π) a b) * p ^ (2 * k - overlap (U π) a b) with hT
  have hTphi : ∀ π a b, T π a b ≤
      p ^ (2 * k) * phi p⁻¹ (U π a.1) (U π a.2) (U π b.1) (U π b.2) := by
    intro π a b
    have hle := overlap_le (U π) a b
    have hpw : p ^ (2 * k - overlap (U π) a b) = p ^ (2 * k) * p⁻¹ ^ overlap (U π) a b := by
      rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_pos hp0 _).ne', ← pow_add,
        Nat.sub_add_cancel (by omega)]
    simp only [hT, hpw]
    unfold phi
    rw [show (query (U π a.1) (U π a.2) ∩ query (U π b.1) (U π b.2)).card = overlap (U π) a b
      from rfl]
    have h1 : ind (a ≠ b ∧ 0 < overlap (U π) a b) ≤ ind (0 < overlap (U π) a b) :=
      ind_mono fun h => h.2
    calc _ ≤ ind (0 < overlap (U π) a b) * (p ^ (2 * k) * p⁻¹ ^ overlap (U π) a b) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have hp2k : 0 ≤ p ^ (2 * k) := by positivity
  have hab : ∀ a ∈ rowPairs m, ∀ b ∈ rowPairs m, ∑ π, T π a b ≤
      p ^ (2 * k) * NP * ((if b ∈ sharing a then 2 * S3 else 0) + 2 * S4) := by
    intro a ha b hb
    have ha' : a.1 < a.2 := by simpa [rowPairs] using ha
    have hb' : b.1 < b.2 := by simpa [rowPairs] using hb
    by_cases hne : a = b
    · have : ∑ π, T π a b = 0 := Finset.sum_eq_zero fun π _ => by
        simp only [hT]; rw [ind_false fun h => h.1 hne, zero_mul]
      rw [this]
      have : (0 : ℝ) ≤ if b ∈ sharing a then 2 * S3 else 0 := by split_ifs <;> positivity
      positivity
    refine (Finset.sum_le_sum fun π _ => hTphi π a b).trans ?_
    rw [← Finset.mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hp2k
    by_cases hs : b ∈ sharing a
    · rw [ite_eq_left hs]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (by positivity : 0 ≤ 2 * S4)) hNP0)
      have hs' := (Finset.mem_filter.1 hs).2.2
      rcases hs' with h | h | h | h
      · have h2 : a.2 ≠ b.2 := fun h' => hne (Prod.ext h h')
        have := hsh a.1 a.2 b.2 ha'.ne (h ▸ hb'.ne) h2
        simpa only [← h] using this
      · have h2 : a.2 ≠ b.1 := by rw [h] at ha'; exact (hb'.trans ha').ne'
        have := hsh a.1 a.2 b.1 ha'.ne (h ▸ hb'.ne') h2
        simp only [← h]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun π _ => ?_)) this
        rw [phi_comm_right]
      · have h2 : a.1 ≠ b.2 := by rw [h] at ha'; exact (ha'.trans hb').ne
        have := hsh a.2 a.1 b.2 ha'.ne' (h ▸ hb'.ne) h2
        simp only [← h]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun π _ => ?_)) this
        rw [phi_comm_left]
      · have h2 : a.1 ≠ b.1 := fun h' => hne (Prod.ext h' h)
        have := hsh a.2 a.1 b.1 ha'.ne' (h ▸ hb'.ne') h2
        simp only [← h]
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun π _ => ?_)) this
        rw [phi_comm_left, phi_comm_right]
    · rw [ite_eq_right hs, zero_add]
      have hs' : ¬ (a.1 = b.1 ∨ a.1 = b.2 ∨ a.2 = b.1 ∨ a.2 = b.2) := fun h =>
        hs (Finset.mem_filter.2 ⟨hb, hne, h⟩)
      push Not at hs'
      exact hdi a.1 a.2 b.1 b.2 ha'.ne hs'.1 hs'.2.1 hs'.2.2.1 hs'.2.2.2 hb'.ne
  have hPcard : ((rowPairs m).card : ℝ) ≤ m ^ 2 / 2 := by
    rw [card_rowPairs]; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have htotal : ∑ π, deltaJ p (U π) ≤ ∑ _π : Equiv.Perm C, muJ p k m := by
    have e1 : ∑ π, deltaJ p (U π) = ∑ a ∈ rowPairs m, ∑ b ∈ rowPairs m, ∑ π, T π a b := by
      unfold deltaJ
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [e1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hrow : ∀ a ∈ rowPairs m, ∑ b ∈ rowPairs m, ∑ π, T π a b ≤
        p ^ (2 * k) * NP * (4 * m * S3 + m ^ 2 * S4) := by
      intro a ha
      refine (Finset.sum_le_sum fun b hb => hab a ha b hb).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul]
      have hfs : ((rowPairs m).filter fun b => b ∈ sharing a) = sharing a := by
        ext b; simp only [Finset.mem_filter, sharing]; tauto
      rw [hfs]
      have h1 := mul_le_mul_of_nonneg_right (card_sharing_le a) (by positivity : 0 ≤ 2 * S3)
      have h2 := mul_le_mul_of_nonneg_right hPcard (by positivity : 0 ≤ 2 * S4)
      linarith
    refine (Finset.sum_le_sum hrow).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, card_rowPairs_choose]
    unfold muJ
    have h5 : p ^ (2 * k) = p ^ k * p ^ k := by rw [two_mul, pow_add]
    calc (m.choose 2 : ℝ) * (p ^ (2 * k) * NP * (4 * m * S3 + m ^ 2 * S4))
        = NP * (m.choose 2 : ℝ) * p ^ k * (p ^ k * (4 * m * S3 + m ^ 2 * S4)) := by
          rw [h5]; ring
      _ ≤ NP * (m.choose 2 : ℝ) * p ^ k * 1 := mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = _ := by rw [hNP]; ring
  obtain ⟨π, -, hπ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty htotal
  exact ⟨U π, fun i j hij => ι₀.injective (π.injective (Subtype.ext hij)),
    fun i => (π (ι₀ i)).2, hπ⟩

end InfoTheory.PaperProofs.ShannonCapacityRandomGraphs
